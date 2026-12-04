module

public import PaperLib.Computability.Halting.Completeness
public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.NumberTheory.Dioph

import PaperLib.NumberTheory.Diophantine.BoundedQuantifier
import Mathlib.Data.Nat.Choose.Lucas
import TauCeti.Computability.RE

/-!
# The Matiyasevich–Robinson–Davis–Putnam Theorem and Hilbert's Tenth Problem

This module proves the **Matiyasevich–Robinson–Davis–Putnam (MRDP) Theorem** directly via
structural induction on `Nat.Primrec`, Gödel's `Nat.beta` sequence coding, and Davis's bounded
universal quantifier elimination (`PaperLib.NumberTheory.Diophantine.BoundedQuantifier`),
together with Putnam's polynomial-range characterization and the strong one-one completeness and
undecidability of **Hilbert's Tenth Problem** for explicit primitive-codable Diophantine equations.

## Main declarations

- `Dioph.pair_dioph`, `Dioph.unpair_left_dioph`, `Dioph.unpair_right_dioph`, `Dioph.beta_dioph`,
  `Dioph.bitSubset_dioph`: universe-polymorphic Diophantine definability of Cantor pairing,
  unpairing projections, Gödel's $\beta$-function, and binary bitwise subset (via Lucas's theorem).
- `Dioph.bounded_forall_dioph`, `Dioph.bounded_forall_le_dioph`: universe-polymorphic bounded
  universal quantifier elimination for strict (`<`) and non-strict (`≤`) Diophantine bounds.
- `Dioph.diophFn_of_natPrimrec`, `Dioph.diophFn_comp_natPrimrec`, `Dioph.diophPFun_of_natPartrec`,
  `Dioph.dioph_of_rePred`, `Dioph.rePred_of_dioph`, `Dioph.rePred_iff_dioph`,
  `Dioph.natPartrec_iff_diophPFun`, `Dioph.computable_iff_diophFn`: direct MRDP characterizations
  of primitive recursive functions, partial recursive functions, total computable functions, and
  computably enumerable predicates over `ℕ`.
- `Dioph.rePred_iff_exists_poly_nonneg_range`: Putnam's polynomial nonnegative-range
  characterization of computably enumerable subsets of `ℕ`.
- `Dioph.Monomial`, `Dioph.DiophEq`, `Dioph.Monomial.instPrimcodable`,
  `Dioph.DiophEq.instPrimcodable`, `Dioph.DiophEq.IsSolution`, `Dioph.DiophEq.HasSolution`,
  `Dioph.exists_diophEq_of_dioph`: explicit primitive-codable multivariate Diophantine equations
  over `ℕ` presented as pairs of finite sums of monomials, together with compilation from `Dioph`.
- `Dioph.dioph_diagonalHaltingSet`, `Dioph.rePred_hasSolution`,
  `Dioph.isOneOneComplete_hasSolution`, `Dioph.isManyOneComplete_hasSolution`,
  `Dioph.oneOneEquiv_hasSolution_diagonalHaltingSet`, `Dioph.not_computablePred_hasSolution`,
  `Dioph.not_rePred_noSolution`, `Dioph.exists_hasSolution`, `Dioph.exists_not_hasSolution`:
  one-one completeness of Diophantine solvability over `ℕ`, negative solution to Hilbert's Tenth
  Problem, non-enumerability of unsolvable Diophantine equations, and concrete solvability and
  unsolvability witnesses.
-/

public section

open scoped Dioph
open Encodable

namespace Dioph

universe u

/-! ### 1. Universe Lifting, Pairing, Gödel's β-Function, Lucas Bit-Subset, and Bounded ∀ -/

private theorem dioph_ulift {α : Type} {S : Set (α → ℕ)} (hS : Dioph S) :
    Dioph {v : ULift.{u} α → ℕ | v ∘ ULift.up ∈ S} := by
  obtain ⟨β, p, hp⟩ := hS
  refine ⟨ULift.{u} β, p.map (Sum.elim (Sum.inl ∘ ULift.up) (Sum.inr ∘ ULift.up)), fun v ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hp (v ∘ ULift.up)]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t ∘ ULift.down, ?_⟩
    simp only [Poly.map_apply]
    have hEq : Sum.elim v (t ∘ ULift.down) ∘
        Sum.elim (Sum.inl ∘ ULift.up) (Sum.inr ∘ ULift.up) =
        Sum.elim (v ∘ ULift.up) t := by
      ext s; rcases s with a | b <;> rfl
    rwa [hEq]
  · rintro ⟨t, ht⟩
    refine ⟨t ∘ ULift.up, ?_⟩
    simp only [Poly.map_apply] at ht
    have hEq : Sum.elim v t ∘ Sum.elim (Sum.inl ∘ ULift.up) (Sum.inr ∘ ULift.up) =
        Sum.elim (v ∘ ULift.up) (t ∘ ULift.up) := by
      ext s; rcases s with a | b <;> rfl
    rwa [hEq] at ht

private theorem dioph_comp2_univ {α : Type u} (R : ℕ → ℕ → Prop)
    (hR : Dioph {v : Fin 2 → ℕ | R (v 0) (v 1)}) {f g : (α → ℕ) → ℕ}
    (df : DiophFn f) (dg : DiophFn g) :
    Dioph {v : α → ℕ | R (f v) (g v)} := by
  let ι : ULift.{u} (Fin 2) → Option (Option α) :=
    fun i ↦ if i.down = 0 then none else some none
  have h0 : Dioph {w : Option (Option α) → ℕ | R (w none) (w (some none))} := by
    refine Dioph.ext (Dioph.reindex_dioph (Option (Option α)) ι (dioph_ulift.{u} hR)) fun w ↦ ?_
    simp [ι]
  have h1 : Dioph {w : Option α → ℕ | R (f (w ∘ some)) (w none)} := by
    refine Dioph.ext (Dioph.diophFn_comp1 h0 (Dioph.reindex_diophFn some df)) fun w ↦ ?_
    simp
  refine Dioph.ext (Dioph.diophFn_comp1 h1 dg) fun v ↦ ?_
  have hcomp : Option.elim' (g v) v ∘ some = v := rfl
  simp [hcomp]

private theorem dioph_comp3_univ {α : Type u} (R : ℕ → ℕ → ℕ → Prop)
    (hR : Dioph {v : Fin 3 → ℕ | R (v 0) (v 1) (v 2)}) {f g h : (α → ℕ) → ℕ}
    (df : DiophFn f) (dg : DiophFn g) (dh : DiophFn h) :
    Dioph {v : α → ℕ | R (f v) (g v) (h v)} := by
  let ι : ULift.{u} (Fin 3) → Option (Option (Option α)) := fun i ↦
    match i.down with
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some none
    | ⟨2, _⟩ => some (some none)
  have h0 : Dioph {w : Option (Option (Option α)) → ℕ |
      R (w none) (w (some none)) (w (some (some none)))} := by
    refine Dioph.ext (Dioph.reindex_dioph (Option (Option (Option α))) ι (dioph_ulift.{u} hR))
      fun w ↦ ?_
    simp [ι]
  have h1 : Dioph {w : Option (Option α) → ℕ |
      R (f ((w ∘ some) ∘ some)) (w none) (w (some none))} := by
    have df' : DiophFn fun w : Option (Option α) → ℕ ↦ f ((w ∘ some) ∘ some) :=
      Dioph.reindex_diophFn some (Dioph.reindex_diophFn some df)
    refine Dioph.ext (Dioph.diophFn_comp1 h0 df') fun w ↦ ?_
    simp
  have h2 : Dioph {w : Option α → ℕ | R (f (w ∘ some)) (g (w ∘ some)) (w none)} := by
    refine Dioph.ext (Dioph.diophFn_comp1 h1 (Dioph.reindex_diophFn some dg)) fun w ↦ ?_
    have hc : Option.elim' (g (w ∘ some)) w ∘ some = w := rfl
    simp [hc]
  refine Dioph.ext (Dioph.diophFn_comp1 h2 dh) fun v ↦ ?_
  have hc : Option.elim' (h v) v ∘ some = v := rfl
  simp [hc]

private theorem diophFn_comp1_univ {α : Type u} (h : ℕ → ℕ)
    (dh : Dioph {v : Fin 2 → ℕ | h (v 0) = v 1}) {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v ↦ h (f v) :=
  dioph_comp2_univ (fun x y ↦ h x = y) dh (Dioph.reindex_diophFn some df) (Dioph.proj_dioph none)

private theorem diophFn_comp2_univ {α : Type u} (h : ℕ → ℕ → ℕ)
    (dh : Dioph {v : Fin 3 → ℕ | h (v 0) (v 1) = v 2}) {f g : (α → ℕ) → ℕ}
    (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v ↦ h (f v) (g v) :=
  dioph_comp3_univ (fun x y z ↦ h x y = z) dh
    (Dioph.reindex_diophFn some df) (Dioph.reindex_diophFn some dg) (Dioph.proj_dioph none)

private theorem add_one_dioph_univ {α : Type u} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v ↦ f v + 1 :=
  diophFn_comp1_univ (fun x ↦ x + 1)
    ((Dioph.proj_dioph (0 : Fin 2) D+ D.1) D= Dioph.proj_dioph 1) df

private theorem dioph_natPair_fin3 :
    Dioph {v : Fin 3 → ℕ | Nat.pair (v 0) (v 1) = v 2} := by
  have p0 : DiophFn fun v : Fin 3 → ℕ ↦ v 0 := Dioph.proj_dioph 0
  have p1 : DiophFn fun v : Fin 3 → ℕ ↦ v 1 := Dioph.proj_dioph 1
  have p2 : DiophFn fun v : Fin 3 → ℕ ↦ v 2 := Dioph.proj_dioph 2
  have hS : Dioph {v : Fin 3 → ℕ |
      (v 0 < v 1 ∧ v 1 * v 1 + v 0 = v 2) ∨ (v 1 ≤ v 0 ∧ v 0 * v 0 + v 0 + v 1 = v 2)} :=
    ((p0 D< p1) D∧ ((p1 D* p1 D+ p0) D= p2)) D∨
      ((p1 D≤ p0) D∧ (((p0 D* p0 D+ p0) D+ p1) D= p2))
  refine Dioph.ext hS fun v ↦ ?_
  change ((v 0 < v 1 ∧ v 1 * v 1 + v 0 = v 2) ∨ (v 1 ≤ v 0 ∧ v 0 * v 0 + v 0 + v 1 = v 2)) ↔
    Nat.pair (v 0) (v 1) = v 2
  rw [Nat.pair]
  split_ifs with h
  · constructor
    · rintro (⟨_, heq⟩ | ⟨hle, _⟩)
      · exact heq
      · omega
    · exact fun heq ↦ Or.inl ⟨h, heq⟩
  · constructor
    · rintro (⟨hlt, _⟩ | ⟨_, heq⟩)
      · exact (h hlt).elim
      · exact heq
    · exact fun heq ↦ Or.inr ⟨Nat.le_of_not_lt h, heq⟩

/-- Cantor's pairing function `Nat.pair` preserves `DiophFn` at any universe level. -/
theorem pair_dioph {α : Type u} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v ↦ Nat.pair (f v) (g v) :=
  diophFn_comp2_univ Nat.pair dioph_natPair_fin3 df dg

/-- The left Cantor unpairing projection `fun n ↦ n.unpair.1` preserves `DiophFn` at any
universe level. -/
theorem unpair_left_dioph {α : Type u} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v ↦ (f v).unpair.1 := by
  have hfin : Dioph {v : Fin 2 → ℕ | (v 0).unpair.1 = v 1} := by
    have hPair : Dioph {w : Option (Fin 2) → ℕ | Nat.pair (w (some 1)) (w none) = w (some 0)} :=
      pair_dioph (Dioph.proj_dioph (some 1)) (Dioph.proj_dioph none) D=
        Dioph.proj_dioph (some 0)
    refine Dioph.ext (Dioph.ex1_dioph hPair) fun v ↦ ?_
    simp only [Set.mem_ofPred_eq, Option.elim'_some, Option.elim'_none]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, Nat.unpair_pair],
      fun h ↦ ⟨(v 0).unpair.2, by rw [← h, Nat.pair_unpair]⟩⟩
  exact diophFn_comp1_univ (fun x ↦ x.unpair.1) hfin df

/-- The right Cantor unpairing projection `fun n ↦ n.unpair.2` preserves `DiophFn` at any
universe level. -/
theorem unpair_right_dioph {α : Type u} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v ↦ (f v).unpair.2 := by
  have hfin : Dioph {v : Fin 2 → ℕ | (v 0).unpair.2 = v 1} := by
    have hPair : Dioph {w : Option (Fin 2) → ℕ | Nat.pair (w none) (w (some 1)) = w (some 0)} :=
      pair_dioph (Dioph.proj_dioph none) (Dioph.proj_dioph (some 1)) D=
        Dioph.proj_dioph (some 0)
    refine Dioph.ext (Dioph.ex1_dioph hPair) fun v ↦ ?_
    simp only [Set.mem_ofPred_eq, Option.elim'_some, Option.elim'_none]
    exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Nat.unpair_pair],
      fun h ↦ ⟨(v 0).unpair.1, by rw [← h, Nat.pair_unpair]⟩⟩
  exact diophFn_comp1_univ (fun x ↦ x.unpair.2) hfin df

/-- Gödel's sequence-decoding function `Nat.beta` preserves `DiophFn` at any universe level. -/
theorem beta_dioph {α : Type u} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v ↦ Nat.beta (f v) (g v) := by
  have hfin : Dioph {v : Fin 3 → ℕ | Nat.beta (v 0) (v 1) = v 2} := by
    have hmod : DiophFn fun v : Fin 3 → ℕ ↦
        (v 0).unpair.1 % ((v 1 + 1) * (v 0).unpair.2 + 1) :=
      unpair_left_dioph (Dioph.proj_dioph 0) D%
        (((Dioph.proj_dioph 1 D+ D.1) D* unpair_right_dioph (Dioph.proj_dioph 0)) D+ D.1)
    exact Dioph.ext (hmod D= Dioph.proj_dioph 2) fun _ ↦ Iff.rfl
  exact diophFn_comp2_univ Nat.beta hfin df dg

private theorem choose_mod_two_eq_one_iff (n k : ℕ) :
    n.choose k % 2 = 1 ↔ ∀ i : ℕ, k.testBit i = true → n.testBit i = true := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a : ℕ := max n k + 1
  have hn : n < 2 ^ a := lt_of_le_of_lt (le_max_left n k) (lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := a))))
  have hk : k < 2 ^ a := lt_of_le_of_lt (le_max_right n k) (lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := a))))
  let fac : ℕ → ℕ := fun i ↦ (n / 2 ^ i % 2).choose (k / 2 ^ i % 2)
  have hlucas : n.choose k % 2 = (∏ i ∈ Finset.range a, fac i) % 2 :=
    Choose.choose_modEq_prod_range_choose_nat (p := 2) hn hk
  have hbit : ∀ m i : ℕ, m.testBit i = true ↔ m / 2 ^ i % 2 = 1 := fun m i ↦ by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hlt : m / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (m / 2 ^ i % 2) <;> decide
  have hfac : ∀ i : ℕ, fac i = 0 ∨ fac i = 1 := fun i ↦ by
    dsimp only [fac]
    have h1 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : k / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (n / 2 ^ i % 2) <;> interval_cases (k / 2 ^ i % 2) <;> decide
  have hfac1 : ∀ i : ℕ, fac i = 1 ↔ (k / 2 ^ i % 2 = 1 → n / 2 ^ i % 2 = 1) := fun i ↦ by
    dsimp only [fac]
    have h1 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : k / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (n / 2 ^ i % 2) <;> interval_cases (k / 2 ^ i % 2) <;> decide
  have hprod : (∏ i ∈ Finset.range a, fac i) = 1 ↔ ∀ i ∈ Finset.range a, fac i = 1 := by
    refine ⟨fun h i hi ↦ ?_, fun h ↦ Finset.prod_eq_one h⟩
    rcases hfac i with h0 | h1
    · exfalso
      have hzero : ∏ j ∈ Finset.range a, fac j = 0 := Finset.prod_eq_zero hi h0
      omega
    · exact h1
  have hprod_val : (∏ i ∈ Finset.range a, fac i) % 2 = 1 ↔
      ∏ i ∈ Finset.range a, fac i = 1 := by
    by_cases hall : ∀ i ∈ Finset.range a, fac i = 1
    · simp [Finset.prod_eq_one hall]
    · push Not at hall
      obtain ⟨i, hi, hne⟩ := hall
      have h0 : fac i = 0 := (hfac i).resolve_right hne
      have hzero : ∏ j ∈ Finset.range a, fac j = 0 := Finset.prod_eq_zero hi h0
      simp [hzero]
  rw [hlucas, hprod_val, hprod]
  constructor
  · intro h i hki
    have hki' : k / 2 ^ i % 2 = 1 := (hbit k i).1 hki
    by_cases hia : i < a
    · exact (hbit n i).2 ((hfac1 i).1 (h i (Finset.mem_range.2 hia)) hki')
    · exfalso
      have hle : 2 ^ a ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hia)
      have hdiv : k / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hk hle)
      omega
  · intro h i _
    exact (hfac1 i).2 fun hki ↦ (hbit n i).1 (h i ((hbit k i).2 hki))

/-- Binary bitwise subset `{v | ∀ i, (f v).testBit i = true → (g v).testBit i = true}` is
Diophantine at any universe level, by Lucas's theorem modulo `2`. -/
theorem bitSubset_dioph {α : Type u} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    Dioph {v : α → ℕ | ∀ i : ℕ, (f v).testBit i = true → (g v).testBit i = true} := by
  have hfin : Dioph {v : Fin 2 → ℕ | ∀ i : ℕ, (v 0).testBit i = true → (v 1).testBit i = true} := by
    have hmod : Dioph {v : Fin 2 → ℕ | (v 1).choose (v 0) % 2 = 1} :=
      (Dioph.choose_dioph (Dioph.proj_dioph 1) (Dioph.proj_dioph 0) D% D.2) D= D.1
    exact Dioph.ext hmod fun v ↦ choose_mod_two_eq_one_iff (v 1) (v 0)
  exact dioph_comp2_univ (fun a b ↦ ∀ i : ℕ, a.testBit i = true → b.testBit i = true) hfin df dg

private theorem poly_finite_support {γ : Type u} (p : Poly γ) :
    ∃ (S : Finset γ) (q : Poly S), ∀ v : γ → ℕ, p v = q (fun s ↦ v s.1) := by
  classical
  refine Poly.induction (C := fun p : Poly γ ↦
      ∃ (S : Finset γ) (q : Poly S), ∀ v : γ → ℕ, p v = q (fun s ↦ v s.1))
    (fun i ↦ ⟨{i}, Poly.proj ⟨i, Finset.mem_singleton_self i⟩, fun _ ↦ rfl⟩)
    (fun c ↦ ⟨∅, Poly.const c, fun _ ↦ rfl⟩)
    (fun f g ⟨Sf, qf, hqf⟩ ⟨Sg, qg, hqg⟩ ↦ by
      let ιf : Sf → ↥(Sf ∪ Sg) := fun s ↦ ⟨s.1, Finset.mem_union_left Sg s.2⟩
      let ιg : Sg → ↥(Sf ∪ Sg) := fun s ↦ ⟨s.1, Finset.mem_union_right Sf s.2⟩
      refine ⟨Sf ∪ Sg, qf.map ιf - qg.map ιg, fun v ↦ ?_⟩
      simp only [sub_apply, Poly.map_apply, hqf v, hqg v]; rfl)
    (fun f g ⟨Sf, qf, hqf⟩ ⟨Sg, qg, hqg⟩ ↦ by
      let ιf : Sf → ↥(Sf ∪ Sg) := fun s ↦ ⟨s.1, Finset.mem_union_left Sg s.2⟩
      let ιg : Sg → ↥(Sf ∪ Sg) := fun s ↦ ⟨s.1, Finset.mem_union_right Sf s.2⟩
      refine ⟨Sf ∪ Sg, qf.map ιf * qg.map ιg, fun v ↦ ?_⟩
      simp only [mul_apply, Poly.map_apply, hqf v, hqg v]; rfl) p

private theorem exists_fin_dioph_option {α : Type u} {S : Set (Option α → ℕ)} (hS : Dioph S) :
    ∃ (k : ℕ) (g : Fin k → α) (S₀ : Set (Option (Fin k) → ℕ)),
      Dioph S₀ ∧ ∀ (v : α → ℕ) (y : ℕ), Option.elim' y v ∈ S ↔ Option.elim' y (v ∘ g) ∈ S₀ := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨U, q, hq⟩ := poly_finite_support p
  let A : Finset α := U.biUnion fun s ↦ match s with
    | Sum.inl (some a) => {a}
    | _ => ∅
  let B : Finset β := U.biUnion fun s ↦ match s with
    | Sum.inr b => {b}
    | _ => ∅
  let eA : A ≃ Fin A.card := A.equivFin
  let eB : B ≃ Fin B.card := B.equivFin
  let g : Fin A.card → α := fun i ↦ (eA.symm i).1
  let ι : U → Option (Fin A.card) ⊕ Fin B.card := fun s ↦
    match h : s.1 with
    | Sum.inl none => Sum.inl none
    | Sum.inl (some a) =>
      Sum.inl (some (eA ⟨a, Finset.mem_biUnion.2 ⟨s.1, s.2, by simp [h]⟩⟩))
    | Sum.inr b =>
      Sum.inr (eB ⟨b, Finset.mem_biUnion.2 ⟨s.1, s.2, by simp [h]⟩⟩)
  let q₀ : Poly (Option (Fin A.card) ⊕ Fin B.card) := q.map ι
  let S₀ : Set (Option (Fin A.card) → ℕ) := {u | ∃ t : Fin B.card → ℕ, q₀ (Sum.elim u t) = 0}
  refine ⟨A.card, g, S₀, ⟨Fin B.card, q₀, fun _ ↦ Iff.rfl⟩, fun v y ↦ ?_⟩
  rw [hp (Option.elim' y v)]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j ↦ t (eB.symm j).1, ?_⟩
    rw [hq] at ht
    simp only [q₀, Poly.map_apply]
    have hEq : (Sum.elim (Option.elim' y (v ∘ g)) fun j ↦ t (eB.symm j).1) ∘ ι =
        fun s : U ↦ Sum.elim (Option.elim' y v) t s.1 := by
      ext ⟨s, hs⟩
      rcases s with (_ | a) | b <;> simp [ι, g]
    rwa [hEq]
  · rintro ⟨t, ht⟩
    let t' : β → ℕ := fun b ↦ if hb : b ∈ B then t (eB ⟨b, hb⟩) else 0
    refine ⟨t', ?_⟩
    rw [hq]
    simp only [q₀, Poly.map_apply] at ht
    have hEq : (fun s : U ↦ Sum.elim (Option.elim' y v) t' s.1) =
        (Sum.elim (Option.elim' y (v ∘ g)) t) ∘ ι := by
      ext ⟨s, hs⟩
      rcases s with (_ | a) | b
      · simp [ι]
      · simp [ι, g]
      · have hb : b ∈ B := Finset.mem_biUnion.2 ⟨Sum.inr b, hs, by simp⟩
        simp [ι, t', hb]
    rwa [hEq]

/-- **Davis–Putnam–Robinson Bounded Universal Quantifier Elimination (strict bound)**:
if `S : Set (Option α → ℕ)` is Diophantine and `b : (α → ℕ) → ℕ` is a Diophantine function,
then `{v : α → ℕ | ∀ i < b v, Option.elim' i v ∈ S}` is Diophantine at any universe level. -/
theorem bounded_forall_dioph {α : Type u} {S : Set (Option α → ℕ)} (hS : Dioph S)
    {b : (α → ℕ) → ℕ} (hb : DiophFn b) :
    Dioph {v : α → ℕ | ∀ i < b v, Option.elim' i v ∈ S} := by
  obtain ⟨k, g, S₀, hS₀, hiff⟩ := exists_fin_dioph_option hS
  have hS₀' : Dioph {w : Option (Option (Fin k)) → ℕ |
      Option.elim' (w none) (w ∘ some ∘ some) ∈ S₀} := by
    refine Dioph.ext
      (Dioph.reindex_dioph (Option (Option (Fin k)))
        (Option.elim' none (some ∘ some)) hS₀) fun w ↦ ?_
    have hEq : w ∘ Option.elim' none (some ∘ some) = Option.elim' (w none) (w ∘ some ∘ some) := by
      ext x; cases x <;> rfl
    simp [hEq]
  have hForall0 : Dioph {u : Option (Fin k) → ℕ |
      ∀ i < u none, Option.elim' i (u ∘ some) ∈ S₀} := by
    refine Dioph.ext (Dioph.forall_lt hS₀' (Dioph.proj_dioph none)) fun u ↦ ?_
    simp only [Set.mem_ofPred_eq, Option.elim'_none]
    refine forall₂_congr fun i _ ↦ ?_
    exact Iff.rfl
  have hLift : Dioph {w : Option α → ℕ |
      ∀ i < w none, Option.elim' i ((w ∘ some) ∘ g) ∈ S₀} := by
    refine Dioph.ext
      (Dioph.reindex_dioph (Option α) (fun x : ULift.{u} (Option (Fin k)) ↦ Option.map g x.down)
        (dioph_ulift.{u} hForall0)) fun w ↦ ?_
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Option.map_none]
    refine forall₂_congr fun i _ ↦ ?_
    exact Iff.rfl
  refine Dioph.ext (Dioph.diophFn_comp1 hLift hb) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Option.elim'_none]
  have hcomp : Option.elim' (b v) v ∘ some = v := rfl
  rw [hcomp]
  exact forall₂_congr fun i _ ↦ (hiff v i).symm

/-- **Davis–Putnam–Robinson Bounded Universal Quantifier Elimination (non-strict bound)**:
if `S : Set (Option α → ℕ)` is Diophantine and `b : (α → ℕ) → ℕ` is a Diophantine function,
then `{v : α → ℕ | ∀ i ≤ b v, Option.elim' i v ∈ S}` is Diophantine at any universe level. -/
theorem bounded_forall_le_dioph {α : Type u} {S : Set (Option α → ℕ)} (hS : Dioph S)
    {b : (α → ℕ) → ℕ} (hb : DiophFn b) :
    Dioph {v : α → ℕ | ∀ i ≤ b v, Option.elim' i v ∈ S} := by
  refine Dioph.ext (bounded_forall_dioph hS (add_one_dioph_univ hb)) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun i ↦
    ⟨fun h hi ↦ h (Nat.lt_succ_of_le hi), fun h hi ↦ h (Nat.le_of_lt_succ hi)⟩

/-! ### 2. Direct MRDP Proof for `Nat.Primrec`, `Nat.Partrec`, and `REPred` -/

/-- Every primitive recursive function `f : ℕ → ℕ` is Diophantine, proved directly by structural
induction on `Nat.Primrec` using Gödel's `Nat.beta` sequence coding and bounded universal
quantifier elimination. -/
theorem diophFn_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    DiophFn fun v : Fin 1 → ℕ ↦ f (v 0) := by
  induction hf with
  | zero =>
    exact Dioph.const_dioph 0
  | succ =>
    exact Dioph.proj_dioph (0 : Fin 1) D+ D.1
  | left =>
    exact unpair_left_dioph (Dioph.proj_dioph (0 : Fin 1))
  | right =>
    exact unpair_right_dioph (Dioph.proj_dioph (0 : Fin 1))
  | pair _ _ ihf ihg =>
    exact pair_dioph ihf ihg
  | @comp f g _ _ ihf ihg =>
    have hfin : Dioph {v : Fin 2 → ℕ | f (v 0) = v 1} := by
      refine Dioph.ext (Dioph.reindex_dioph (Fin 2)
        (Option.elim' (1 : Fin 2) fun _ : Fin 1 ↦ (0 : Fin 2)) ihf) fun v ↦ ?_
      simp [Function.comp_def]
    exact diophFn_comp1_univ f hfin ihg
  | @prec f g _ _ ihf ihg =>
    have hfinF : Dioph {v : Fin 2 → ℕ | f (v 0) = v 1} := by
      refine Dioph.ext (Dioph.reindex_dioph (Fin 2)
        (Option.elim' (1 : Fin 2) fun _ : Fin 1 ↦ (0 : Fin 2)) ihf) fun v ↦ ?_
      simp [Function.comp_def]
    have hfinG : Dioph {v : Fin 2 → ℕ | g (v 0) = v 1} := by
      refine Dioph.ext (Dioph.reindex_dioph (Fin 2)
        (Option.elim' (1 : Fin 2) fun _ : Fin 1 ↦ (0 : Fin 2)) ihg) fun v ↦ ?_
      simp [Function.comp_def]
    let dW : DiophFn fun u : Option (Option (Fin 1)) → ℕ ↦ u none := Dioph.proj_dioph none
    let dR : DiophFn fun u : Option (Option (Fin 1)) → ℕ ↦ u (some none) :=
      Dioph.proj_dioph (some none)
    let dX : DiophFn fun u : Option (Option (Fin 1)) → ℕ ↦ u (some (some 0)) :=
      Dioph.proj_dioph (some (some 0))
    let dZ : DiophFn fun u : Option (Option (Fin 1)) → ℕ ↦ (u (some (some 0))).unpair.1 :=
      unpair_left_dioph dX
    let dN : DiophFn fun u : Option (Option (Fin 1)) → ℕ ↦ (u (some (some 0))).unpair.2 :=
      unpair_right_dioph dX
    have hBase : Dioph {u : Option (Option (Fin 1)) → ℕ |
        Nat.beta (u none) 0 = f (u (some (some 0))).unpair.1} :=
      beta_dioph dW (Dioph.const_dioph 0) D= diophFn_comp1_univ f hfinF dZ
    have hEnd : Dioph {u : Option (Option (Fin 1)) → ℕ |
        Nat.beta (u none) (u (some (some 0))).unpair.2 = u (some none)} :=
      beta_dioph dW dN D= dR
    have hStepBody : Dioph {s : Option (Option (Option (Fin 1))) → ℕ |
        Nat.beta (s (some none)) (s none + 1) =
          g (Nat.pair (s (some (some (some 0)))).unpair.1
            (Nat.pair (s none) (Nat.beta (s (some none)) (s none))))} := by
      let sY : DiophFn fun s : Option (Option (Option (Fin 1))) → ℕ ↦ s none :=
        Dioph.proj_dioph none
      let sW : DiophFn fun s : Option (Option (Option (Fin 1))) → ℕ ↦ s (some none) :=
        Dioph.proj_dioph (some none)
      let sZ : DiophFn fun s : Option (Option (Option (Fin 1))) → ℕ ↦
          (s (some (some (some 0)))).unpair.1 :=
        unpair_left_dioph (Dioph.proj_dioph (some (some (some 0))))
      exact beta_dioph sW (sY D+ D.1) D=
        diophFn_comp1_univ g hfinG (pair_dioph sZ (pair_dioph sY (beta_dioph sW sY)))
    have hStep : Dioph {u : Option (Option (Fin 1)) → ℕ |
        ∀ y < (u (some (some 0))).unpair.2,
          Nat.beta (u none) (y + 1) =
            g (Nat.pair (u (some (some 0))).unpair.1 (Nat.pair y (Nat.beta (u none) y)))} := by
      refine Dioph.ext (bounded_forall_dioph hStepBody dN) fun u ↦ ?_
      simp
    refine Dioph.ext (Dioph.ex1_dioph ((hBase D∧ hEnd) D∧ hStep)) fun v ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Option.elim'_none, Option.elim'_some,
      Function.comp_apply, Nat.unpaired]
    set z : ℕ := (v (some 0)).unpair.1
    set n : ℕ := (v (some 0)).unpair.2
    set seq : ℕ → ℕ := fun m ↦ m.rec (f z) fun y IH ↦ g (Nat.pair z (Nat.pair y IH))
    constructor
    · rintro ⟨w, ⟨hw0, hwn⟩, hwstep⟩
      have hrec : ∀ k ≤ n, Nat.beta w k = seq k := by
        intro k hk
        induction k with
        | zero => exact hw0
        | succ k ih =>
          have hlt : k < n := Nat.lt_of_succ_le hk
          rw [hwstep k hlt, ih (Nat.le_of_lt hlt)]
      exact (hrec n (le_refl n)).symm.trans hwn
    · intro hval
      let L : List ℕ := List.ofFn fun i : Fin (n + 1) ↦ seq i.1
      have hbeta : ∀ k (hk : k < n + 1), Nat.beta (Nat.unbeta L) k = seq k := fun k hk ↦ by
        have hlen : k < L.length := by rw [List.length_ofFn]; exact hk
        have hb : Nat.beta (Nat.unbeta L) k = L[k]'hlen := Nat.beta_unbeta_coe L ⟨k, hlen⟩
        have hget : L[k]'hlen = seq k := List.getElem_ofFn (h := hlen)
        exact hb.trans hget
      refine ⟨Nat.unbeta L, ⟨hbeta 0 (Nat.succ_pos n), (hbeta n (Nat.lt_succ_self n)).trans hval⟩,
        fun y hy ↦ ?_⟩
      rw [hbeta (y + 1) (by omega), hbeta y (by omega)]

/-- Composing any `DiophFn` with a `Nat.Primrec` function preserves `DiophFn` at any
universe level. -/
theorem diophFn_comp_natPrimrec {α : Type u} {f : ℕ → ℕ} (hf : Nat.Primrec f)
    {g : (α → ℕ) → ℕ} (dg : DiophFn g) :
    DiophFn fun v ↦ f (g v) := by
  have hfin : Dioph {v : Fin 2 → ℕ | f (v 0) = v 1} := by
    refine Dioph.ext (Dioph.reindex_dioph (Fin 2)
      (Option.elim' (1 : Fin 2) fun _ : Fin 1 ↦ (0 : Fin 2)) (diophFn_of_natPrimrec hf)) fun v ↦ ?_
    simp [Function.comp_def]
  exact diophFn_comp1_univ f hfin dg

/-- Every partial recursive function `f : ℕ →. ℕ` has a Diophantine graph (`DiophPFun`). -/
theorem diophPFun_of_natPartrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    DiophPFun fun v : Fin 1 → ℕ ↦ f (v 0) := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.1 hf
  let evalEnc : ℕ → ℕ := fun m ↦ encode (c.evaln m.unpair.1 m.unpair.2)
  have hevalEnc : Nat.Primrec evalEnc := by
    have hprim : Primrec evalEnc := Primrec.encode.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.fst.comp Primrec.unpair).pair (Primrec.const c)).pair
          (Primrec.snd.comp Primrec.unpair)
    exact Primrec.nat_iff.1 hprim
  have hBody : Dioph {u : Option (Option (Fin 1)) → ℕ |
      evalEnc (Nat.pair (u none) (u (some (some 0)))) = u (some none) + 1} :=
    diophFn_comp_natPrimrec hevalEnc
      (pair_dioph (Dioph.proj_dioph none) (Dioph.proj_dioph (some (some 0)))) D=
      (Dioph.proj_dioph (some none) D+ D.1)
  refine Dioph.ext (Dioph.ex1_dioph hBody) fun v ↦ ?_
  change (∃ k : ℕ, evalEnc (Nat.pair k (v (some 0))) = v none + 1) ↔ v none ∈ c.eval (v (some 0))
  rw [Nat.Partrec.Code.evaln_complete]
  refine exists_congr fun k ↦ ?_
  dsimp only [evalEnc]
  rw [Nat.unpair_pair]
  cases h : c.evaln k (v (some 0)) with
  | none => simp
  | some y => simp

/-- **MRDP Theorem (`REPred → Dioph`)**: every computably enumerable predicate on `ℕ` is
Diophantine. -/
theorem dioph_of_rePred {p : ℕ → Prop} (hp : REPred p) :
    Dioph {v : Fin 1 → ℕ | p (v 0)} := by
  obtain ⟨c, hc⟩ := (Nat.Partrec.Code.rePred_iff_exists_domSet (W := {n : ℕ | p n})).1 hp
  have hpf : DiophPFun fun v : Fin 1 → ℕ ↦ c.eval (v 0) :=
    diophPFun_of_natPartrec (Nat.Partrec.Code.exists_code.2 ⟨c, rfl⟩)
  refine Dioph.ext (Dioph.dom_dioph hpf) fun v ↦ ?_
  have hmem := Set.ext_iff.1 hc (v 0)
  simpa [PFun.Dom, Nat.Partrec.Code.mem_domSet] using hmem

/-! ### 3. Explicit Primitive-Codable Diophantine Equations Over `ℕ` -/

/-- A multivariate monomial `coeff * ∏ i ∈ vars, x i` over `ℕ`, where repeated variable indices
in `vars` encode higher powers. -/
@[ext]
structure Monomial where
  /-- Natural-number coefficient multiplying the variable product. -/
  coeff : ℕ
  /-- List of variable indices whose values are multiplied together. -/
  vars : List ℕ
  deriving DecidableEq, Repr

namespace Monomial

/-- Equivalence identifying `Monomial` with `ℕ × List ℕ`. -/
def equiv : Monomial ≃ ℕ × List ℕ where
  toFun m := (m.coeff, m.vars)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Monomial.equiv`. -/
theorem equiv_def :
    equiv = ⟨fun m ↦ (m.coeff, m.vars), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  (rfl)

/-- Forward evaluation of `Monomial.equiv`. -/
@[simp, grind =]
theorem equiv_apply (m : Monomial) : equiv m = (m.coeff, m.vars) :=
  (rfl)

/-- Inverse evaluation of `Monomial.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (p : ℕ × List ℕ) : equiv.symm p = ⟨p.1, p.2⟩ :=
  (rfl)

/-- Canonical `Primcodable` encoding of `Monomial` induced by `Monomial.equiv`. -/
instance instPrimcodable : Primcodable Monomial :=
  Primcodable.ofEquiv (ℕ × List ℕ) equiv

/-- Evaluate a monomial `m` at a variable assignment `x : ℕ → ℕ`. -/
def eval (m : Monomial) (x : ℕ → ℕ) : ℕ :=
  m.coeff * (m.vars.map x).prod

/-- Definitional unfolding of `Monomial.eval`. -/
theorem eval_def (m : Monomial) (x : ℕ → ℕ) :
    m.eval x = m.coeff * (m.vars.map x).prod :=
  (rfl)

/-- Evaluation of an explicitly constructed monomial `⟨c, vs⟩`. -/
@[simp, grind =]
theorem eval_mk (c : ℕ) (vs : List ℕ) (x : ℕ → ℕ) :
    (Monomial.mk c vs).eval x = c * (vs.map x).prod :=
  (rfl)

/-- The constant monomial with value `c : ℕ`. -/
def const (c : ℕ) : Monomial :=
  ⟨c, []⟩

/-- Definitional unfolding of `Monomial.const`. -/
theorem const_def (c : ℕ) : const c = ⟨c, []⟩ :=
  (rfl)

/-- Evaluating `Monomial.const c` always returns `c`. -/
@[simp, grind =]
theorem eval_const (c : ℕ) (x : ℕ → ℕ) : (const c).eval x = c := by
  simp [const, eval]

/-- `Monomial.const` is injective. -/
@[simp, grind =]
theorem const_inj {c₁ c₂ : ℕ} : const c₁ = const c₂ ↔ c₁ = c₂ := by
  simp [const]

/-- `Monomial.const` is primitive recursive. -/
theorem primrec_const : Primrec const :=
  (Primrec.of_equiv_symm (e := equiv)).comp (Primrec.id.pair (Primrec.const []))

/-- The variable monomial `x_i`. -/
def var (i : ℕ) : Monomial :=
  ⟨1, [i]⟩

/-- Definitional unfolding of `Monomial.var`. -/
theorem var_def (i : ℕ) : var i = ⟨1, [i]⟩ :=
  (rfl)

/-- Evaluating `Monomial.var i` returns `x i`. -/
@[simp, grind =]
theorem eval_var (i : ℕ) (x : ℕ → ℕ) : (var i).eval x = x i := by
  simp [var, eval]

/-- Product of two monomials obtained by multiplying coefficients and concatenating variable
lists. -/
def mul (m₁ m₂ : Monomial) : Monomial :=
  ⟨m₁.coeff * m₂.coeff, m₁.vars ++ m₂.vars⟩

/-- Definitional unfolding of `Monomial.mul`. -/
theorem mul_def (m₁ m₂ : Monomial) :
    m₁.mul m₂ = ⟨m₁.coeff * m₂.coeff, m₁.vars ++ m₂.vars⟩ :=
  (rfl)

/-- Evaluation of a monomial product equals the product of the evaluations. -/
@[simp, grind =]
theorem eval_mul (m₁ m₂ : Monomial) (x : ℕ → ℕ) :
    (m₁.mul m₂).eval x = m₁.eval x * m₂.eval x := by
  simp only [mul, eval, List.map_append, List.prod_append]
  ring

/-- Substitute the numeral `e` for variable `0` in `m` and shift all remaining variable indices
down by one (`j + 1 ↦ j`). -/
def subst0 (e : ℕ) (m : Monomial) : Monomial :=
  m.vars.foldr
    (fun i acc ↦ match i with
      | 0 => ⟨acc.coeff * e, acc.vars⟩
      | j + 1 => ⟨acc.coeff, j :: acc.vars⟩)
    ⟨m.coeff, []⟩

/-- Definitional unfolding of `Monomial.subst0`. -/
theorem subst0_def (e : ℕ) (m : Monomial) :
    m.subst0 e =
      m.vars.foldr
        (fun i acc ↦ match i with
          | 0 => ⟨acc.coeff * e, acc.vars⟩
          | j + 1 => ⟨acc.coeff, j :: acc.vars⟩)
        ⟨m.coeff, []⟩ :=
  (rfl)

/-- Evaluating `m.subst0 e` at `w` equals evaluating `m` at `Nat.casesOn · e w`. -/
@[simp, grind =]
theorem eval_subst0 (e : ℕ) (m : Monomial) (w : ℕ → ℕ) :
    (m.subst0 e).eval w = m.eval (fun i ↦ Nat.casesOn i e w) := by
  rcases m with ⟨c, vs⟩
  let step : ℕ → Monomial → Monomial := fun i acc ↦
    match i with
    | 0 => ⟨acc.coeff * e, acc.vars⟩
    | j + 1 => ⟨acc.coeff, j :: acc.vars⟩
  change (vs.foldr step ⟨c, []⟩).eval w = c * (vs.map fun i ↦ Nat.casesOn i e w).prod
  induction vs with
  | nil => simp [eval]
  | cons i vs ih =>
    set acc : Monomial := vs.foldr step ⟨c, []⟩
    cases i with
    | zero =>
      simp only [List.foldr_cons, step, eval, List.map_cons, List.prod_cons]
      have h1 : acc.coeff * e * (acc.vars.map w).prod = e * acc.eval w := by
        simp only [eval]; ring
      rw [h1, ih]
      exact mul_left_comm e c _
    | succ j =>
      simp only [List.foldr_cons, step, eval, List.map_cons, List.prod_cons]
      have h1 : acc.coeff * (w j * (acc.vars.map w).prod) = w j * acc.eval w := by
        simp only [eval]; ring
      rw [h1, ih]
      exact mul_left_comm (w j) c _

private theorem primrec_coeff : Primrec Monomial.coeff :=
  Primrec.fst.comp (Primrec.of_equiv (e := equiv))

private theorem primrec_vars : Primrec Monomial.vars :=
  Primrec.snd.comp (Primrec.of_equiv (e := equiv))

private theorem primrec₂_mk : Primrec₂ Monomial.mk :=
  (Primrec.of_equiv_symm (e := equiv)).comp (Primrec.fst.pair Primrec.snd)

/-- Substituting a numeral for variable `0` in a monomial is primitive recursive in both
arguments. -/
theorem primrec₂_subst0 : Primrec₂ subst0 := by
  have hstep : Primrec₂ fun (p : ℕ × Monomial) (q : ℕ × Monomial) ↦
      match q.1 with
      | 0 => Monomial.mk (q.2.coeff * p.1) q.2.vars
      | j + 1 => Monomial.mk q.2.coeff (j :: q.2.vars) := by
    have h0 : Primrec fun r : (ℕ × Monomial) × (ℕ × Monomial) ↦
        Monomial.mk (r.2.2.coeff * r.1.1) r.2.2.vars :=
      primrec₂_mk.comp
        (Primrec.nat_mul.comp (primrec_coeff.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (primrec_vars.comp (Primrec.snd.comp Primrec.snd))
    have hS : Primrec₂ fun (r : (ℕ × Monomial) × (ℕ × Monomial)) (j : ℕ) ↦
        Monomial.mk r.2.2.coeff (j :: r.2.2.vars) :=
      (primrec₂_mk.comp
        (primrec_coeff.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_cons.comp Primrec.snd
          (primrec_vars.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
    exact (Primrec.nat_casesOn (Primrec.fst.comp Primrec.snd) h0 hS).of_eq fun r ↦ by
      cases h : r.2.1 <;> simp [h]
  exact (Primrec.list_foldr (primrec_vars.comp Primrec.snd)
    (primrec₂_mk.comp (primrec_coeff.comp Primrec.snd) (Primrec.const [])) hstep).to₂

/-- Evaluating a monomial on a list-backed variable assignment `xs.getD · 0` is primitive
recursive in both the monomial and the assignment list. -/
theorem primrec₂_eval_getD :
    Primrec₂ fun (m : Monomial) (xs : List ℕ) ↦ m.eval (fun i ↦ xs.getD i 0) := by
  have hfold : Primrec fun p : Monomial × List ℕ ↦
      p.1.vars.foldr (fun i acc ↦ p.2.getD i 0 * acc) 1 := by
    have hget : Primrec fun r : (Monomial × List ℕ) × (ℕ × ℕ) ↦ r.1.2.getD r.2.1 0 :=
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const (0 : ℕ))).of_eq fun r ↦ by simp [List.getD_eq_getElem?_getD]
    exact Primrec.list_foldr (primrec_vars.comp Primrec.fst)
      (Primrec.const (α := Monomial × List ℕ) (1 : ℕ))
      (Primrec.nat_mul.comp hget (Primrec.snd.comp Primrec.snd)).to₂
  have hprod : ∀ (vs xs : List ℕ),
      vs.foldr (fun i acc ↦ xs.getD i 0 * acc) 1 = (vs.map fun i ↦ xs.getD i 0).prod := by
    intro vs xs
    induction vs with
    | nil => rfl
    | cons i vs ih => simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih]
  refine (Primrec.nat_mul.comp (primrec_coeff.comp Primrec.fst) hfold).of_eq fun p ↦ ?_
  dsimp only
  rw [eval_def, hprod]

end Monomial

/-- An explicit multivariate Diophantine equation over `ℕ` of the form
`∑ m ∈ lhs, m(x) = ∑ m ∈ rhs, m(x)`, presented as a pair of finite lists of natural-number
monomials. -/
@[ext]
structure DiophEq where
  /-- Finite list of monomials summed on the left-hand side. -/
  lhs : List Monomial
  /-- Finite list of monomials summed on the right-hand side. -/
  rhs : List Monomial
  deriving DecidableEq, Repr

namespace DiophEq

/-- Equivalence identifying `DiophEq` with `List Monomial × List Monomial`. -/
def equiv : DiophEq ≃ List Monomial × List Monomial where
  toFun eq := (eq.lhs, eq.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `DiophEq.equiv`. -/
theorem equiv_def :
    equiv = ⟨fun eq ↦ (eq.lhs, eq.rhs), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  (rfl)

/-- Forward evaluation of `DiophEq.equiv`. -/
@[simp, grind =]
theorem equiv_apply (eq : DiophEq) : equiv eq = (eq.lhs, eq.rhs) :=
  (rfl)

/-- Inverse evaluation of `DiophEq.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (p : List Monomial × List Monomial) : equiv.symm p = ⟨p.1, p.2⟩ :=
  (rfl)

/-- Canonical `Primcodable` encoding of `DiophEq` induced by `DiophEq.equiv`. -/
instance instPrimcodable : Primcodable DiophEq :=
  Primcodable.ofEquiv (List Monomial × List Monomial) equiv

/-- Evaluate one side (a finite sum of monomials) of a Diophantine equation at `x : ℕ → ℕ`. -/
def evalSide (ms : List Monomial) (x : ℕ → ℕ) : ℕ :=
  (ms.map (·.eval x)).sum

/-- Definitional unfolding of `DiophEq.evalSide`. -/
theorem evalSide_def (ms : List Monomial) (x : ℕ → ℕ) :
    evalSide ms x = (ms.map (·.eval x)).sum :=
  (rfl)

/-- The empty sum of monomials evaluates to `0`. -/
@[simp, grind =]
theorem evalSide_nil (x : ℕ → ℕ) : evalSide [] x = 0 :=
  (rfl)

/-- Consing a monomial onto a side adds its value to the sum. -/
@[simp, grind =]
theorem evalSide_cons (m : Monomial) (ms : List Monomial) (x : ℕ → ℕ) :
    evalSide (m :: ms) x = m.eval x + evalSide ms x :=
  (rfl)

/-- Concatenating two sides adds their evaluated sums. -/
@[simp, grind =]
theorem evalSide_append (ms₁ ms₂ : List Monomial) (x : ℕ → ℕ) :
    evalSide (ms₁ ++ ms₂) x = evalSide ms₁ x + evalSide ms₂ x := by
  simp [evalSide]

/-- An assignment `x : ℕ → ℕ` is a solution of `eq` if the left-hand and right-hand monomial sums
agree at `x`. -/
def IsSolution (eq : DiophEq) (x : ℕ → ℕ) : Prop :=
  evalSide eq.lhs x = evalSide eq.rhs x

/-- Definitional unfolding of `DiophEq.IsSolution`. -/
theorem isSolution_def (eq : DiophEq) (x : ℕ → ℕ) :
    eq.IsSolution x = (evalSide eq.lhs x = evalSide eq.rhs x) :=
  (rfl)

/-- Characterization of `DiophEq.IsSolution`. -/
@[simp, grind =]
theorem isSolution_iff (eq : DiophEq) (x : ℕ → ℕ) :
    eq.IsSolution x ↔ evalSide eq.lhs x = evalSide eq.rhs x :=
  Iff.rfl

/-- A Diophantine equation `eq` has a solution over `ℕ` if some assignment `x : ℕ → ℕ` satisfies
`eq.IsSolution x`. -/
def HasSolution (eq : DiophEq) : Prop :=
  ∃ x : ℕ → ℕ, eq.IsSolution x

/-- Definitional unfolding of `DiophEq.HasSolution`. -/
theorem hasSolution_def (eq : DiophEq) :
    eq.HasSolution = ∃ x : ℕ → ℕ, eq.IsSolution x :=
  (rfl)

/-- Characterization of `DiophEq.HasSolution`. -/
@[simp]
theorem hasSolution_iff (eq : DiophEq) :
    eq.HasSolution ↔ ∃ x : ℕ → ℕ, evalSide eq.lhs x = evalSide eq.rhs x :=
  Iff.rfl

/-- Substitute the numeral `e` for variable `0` throughout both sides of `eq` and shift remaining
variable indices down by one. -/
def subst0 (e : ℕ) (eq : DiophEq) : DiophEq :=
  ⟨eq.lhs.map (Monomial.subst0 e), eq.rhs.map (Monomial.subst0 e)⟩

/-- Definitional unfolding of `DiophEq.subst0`. -/
theorem subst0_def (e : ℕ) (eq : DiophEq) :
    eq.subst0 e = ⟨eq.lhs.map (Monomial.subst0 e), eq.rhs.map (Monomial.subst0 e)⟩ :=
  (rfl)

/-- Left-hand side of `eq.subst0 e`. -/
@[simp, grind =]
theorem subst0_lhs (e : ℕ) (eq : DiophEq) :
    (eq.subst0 e).lhs = eq.lhs.map (Monomial.subst0 e) :=
  (rfl)

/-- Right-hand side of `eq.subst0 e`. -/
@[simp, grind =]
theorem subst0_rhs (e : ℕ) (eq : DiophEq) :
    (eq.subst0 e).rhs = eq.rhs.map (Monomial.subst0 e) :=
  (rfl)

/-- Evaluating a substituted monomial list at `w` equals evaluating the original list at
`Nat.casesOn · e w`. -/
@[simp, grind =]
theorem evalSide_map_subst0 (e : ℕ) (ms : List Monomial) (w : ℕ → ℕ) :
    evalSide (ms.map (Monomial.subst0 e)) w = evalSide ms (fun i ↦ Nat.casesOn i e w) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [ih]

/-- `w` solves `eq.subst0 e` if and only if `Nat.casesOn · e w` solves `eq`. -/
theorem isSolution_subst0_iff (e : ℕ) (eq : DiophEq) (w : ℕ → ℕ) :
    (eq.subst0 e).IsSolution w ↔ eq.IsSolution (fun i ↦ Nat.casesOn i e w) := by
  simp

private theorem primrec_lhs : Primrec DiophEq.lhs :=
  Primrec.fst.comp (Primrec.of_equiv (e := equiv))

private theorem primrec_rhs : Primrec DiophEq.rhs :=
  Primrec.snd.comp (Primrec.of_equiv (e := equiv))

private theorem primrec₂_mk : Primrec₂ DiophEq.mk :=
  (Primrec.of_equiv_symm (e := equiv)).comp (Primrec.fst.pair Primrec.snd)

/-- Numeral substitution `DiophEq.subst0` is primitive recursive in both arguments. -/
theorem primrec₂_subst0 : Primrec₂ subst0 := by
  have hmapL : Primrec fun p : ℕ × DiophEq ↦ p.2.lhs.map (Monomial.subst0 p.1) :=
    Primrec.list_map (primrec_lhs.comp Primrec.snd)
      (Monomial.primrec₂_subst0.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hmapR : Primrec fun p : ℕ × DiophEq ↦ p.2.rhs.map (Monomial.subst0 p.1) :=
    Primrec.list_map (primrec_rhs.comp Primrec.snd)
      (Monomial.primrec₂_subst0.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (primrec₂_mk.comp hmapL hmapR).to₂

/-- Evaluating a list of monomials on a list-backed assignment `xs.getD · 0` is primitive
recursive. -/
theorem primrec₂_evalSide_getD :
    Primrec₂ fun (ms : List Monomial) (xs : List ℕ) ↦ evalSide ms (fun i ↦ xs.getD i 0) := by
  have hfold : Primrec fun p : List Monomial × List ℕ ↦
      p.1.foldr (fun m acc ↦ m.eval (fun i ↦ p.2.getD i 0) + acc) 0 :=
    Primrec.list_foldr Primrec.fst (Primrec.const (α := List Monomial × List ℕ) (0 : ℕ))
      (Primrec.nat_add.comp
        (Monomial.primrec₂_eval_getD.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hsum : ∀ (ms : List Monomial) (xs : List ℕ),
      ms.foldr (fun m acc ↦ m.eval (fun i ↦ xs.getD i 0) + acc) 0 =
        evalSide ms (fun i ↦ xs.getD i 0) := fun ms xs ↦ by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp only [List.foldr_cons, evalSide_cons, ih]
  exact hfold.of_eq fun p ↦ hsum p.1 p.2

private theorem evalSide_congr_of_lt {ms : List Monomial} {x y : ℕ → ℕ} {N : ℕ}
    (hN : ∀ m ∈ ms, ∀ i ∈ m.vars, i < N) (hxy : ∀ i < N, x i = y i) :
    evalSide ms x = evalSide ms y := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [evalSide_cons]
    have hm : m.eval x = m.eval y := by
      simp only [Monomial.eval_def]
      congr 1
      have hmap : m.vars.map x = m.vars.map y :=
        List.map_congr_left fun i hi ↦ hxy i (hN m List.mem_cons_self i hi)
      rw [hmap]
    rw [hm, ih fun m' hm' ↦ hN m' (List.mem_cons_of_mem m hm')]

/-- A Diophantine equation admits a solution `x : ℕ → ℕ` if and only if it admits a finite-list
solution `fun i ↦ xs.getD i 0`. -/
theorem hasSolution_iff_exists_list (eq : DiophEq) :
    eq.HasSolution ↔ ∃ xs : List ℕ, eq.IsSolution (fun i ↦ xs.getD i 0) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨xs, hxs⟩ ↦ ⟨fun i ↦ xs.getD i 0, hxs⟩⟩
  let allVars : List ℕ := (eq.lhs ++ eq.rhs).flatMap Monomial.vars
  let N : ℕ := allVars.foldr max 0 + 1
  have hlt : ∀ i ∈ allVars, i < N := by
    have hle : ∀ (l : List ℕ) (i : ℕ), i ∈ l → i ≤ l.foldr max 0 := fun l i ↦ by
      induction l with
      | nil => simp
      | cons a l ih =>
        intro hi
        rcases List.mem_cons.1 hi with rfl | hi'
        · exact le_max_left _ _
        · exact (ih hi').trans (le_max_right _ _)
    intro i hi
    exact Nat.lt_succ_of_le (hle allVars i hi)
  let xs : List ℕ := List.ofFn fun i : Fin N ↦ x i.1
  have hget : ∀ i < N, xs.getD i 0 = x i := fun i hi ↦ by
    have hlen : i < xs.length := by rw [List.length_ofFn]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact List.getElem_ofFn (h := hlen)
  refine ⟨xs, ?_⟩
  rw [isSolution_iff] at hx ⊢
  have hL := evalSide_congr_of_lt (ms := eq.lhs) (x := fun i ↦ xs.getD i 0) (y := x)
    (fun m hm i hi ↦ hlt i (List.mem_flatMap.2 ⟨m, List.mem_append_left _ hm, hi⟩)) hget
  have hR := evalSide_congr_of_lt (ms := eq.rhs) (x := fun i ↦ xs.getD i 0) (y := x)
    (fun m hm i hi ↦ hlt i (List.mem_flatMap.2 ⟨m, List.mem_append_right _ hm, hi⟩)) hget
  rw [hL, hR, hx]

end DiophEq

/-! ### 4. Compiling `Poly` to `DiophEq`, MRDP Equivalence, and Putnam's Range Theorem -/

private def mulSide (ms₁ ms₂ : List Monomial) : List Monomial :=
  ms₁.flatMap fun m₁ ↦ ms₂.map (m₁.mul ·)

private theorem evalSide_mulSide (ms₁ ms₂ : List Monomial) (x : ℕ → ℕ) :
    DiophEq.evalSide (mulSide ms₁ ms₂) x =
      DiophEq.evalSide ms₁ x * DiophEq.evalSide ms₂ x := by
  induction ms₁ with
  | nil => simp [mulSide]
  | cons m₁ ms₁ ih =>
    have hmap : ∀ l : List Monomial,
        DiophEq.evalSide (l.map (m₁.mul ·)) x = m₁.eval x * DiophEq.evalSide l x := fun l ↦ by
      induction l with
      | nil => simp
      | cons m₂ l ihl =>
        simp only [List.map_cons, DiophEq.evalSide_cons, Monomial.eval_mul, ihl]
        ring
    simp only [mulSide, List.flatMap_cons, DiophEq.evalSide_append, hmap, DiophEq.evalSide_cons]
    rw [show DiophEq.evalSide (ms₁.flatMap fun m ↦ ms₂.map (m.mul ·)) x =
        DiophEq.evalSide ms₁ x * DiophEq.evalSide ms₂ x from ih]
    ring

private theorem exists_monomial_diff_of_poly_fin {m : ℕ} (p : Poly (Fin 1 ⊕ Fin m)) :
    ∃ eq : DiophEq, ∀ (n : ℕ) (w : ℕ → ℕ),
      p (Sum.elim ![n] fun j : Fin m ↦ w j.1) =
        (DiophEq.evalSide eq.lhs (fun i ↦ Nat.casesOn i n w) : ℤ) -
          (DiophEq.evalSide eq.rhs (fun i ↦ Nat.casesOn i n w) : ℤ) := by
  refine Poly.induction (C := fun p : Poly (Fin 1 ⊕ Fin m) ↦
      ∃ eq : DiophEq, ∀ (n : ℕ) (w : ℕ → ℕ),
        p (Sum.elim ![n] fun j : Fin m ↦ w j.1) =
          (DiophEq.evalSide eq.lhs (fun i ↦ Nat.casesOn i n w) : ℤ) -
            (DiophEq.evalSide eq.rhs (fun i ↦ Nat.casesOn i n w) : ℤ))
    (fun s ↦ by
      rcases s with i | j
      · fin_cases i
        refine ⟨⟨[Monomial.var 0], []⟩, fun n w ↦ ?_⟩
        simp
      · refine ⟨⟨[Monomial.var (j.1 + 1)], []⟩, fun n w ↦ ?_⟩
        simp)
    (fun c ↦ by
      cases c with
      | ofNat k =>
        refine ⟨⟨[Monomial.const k], []⟩, fun n w ↦ ?_⟩
        simp
      | negSucc k =>
        refine ⟨⟨[], [Monomial.const (k + 1)]⟩, fun n w ↦ ?_⟩
        simp [Int.negSucc_eq])
    (fun f g ⟨ef, hf⟩ ⟨eg, hg⟩ ↦ by
      refine ⟨⟨ef.lhs ++ eg.rhs, ef.rhs ++ eg.lhs⟩, fun n w ↦ ?_⟩
      simp only [sub_apply, hf n w, hg n w, DiophEq.evalSide_append, Nat.cast_add]
      ring)
    (fun f g ⟨ef, hf⟩ ⟨eg, hg⟩ ↦ by
      refine ⟨⟨mulSide ef.lhs eg.lhs ++ mulSide ef.rhs eg.rhs,
        mulSide ef.lhs eg.rhs ++ mulSide ef.rhs eg.lhs⟩, fun n w ↦ ?_⟩
      simp only [mul_apply, hf n w, hg n w, DiophEq.evalSide_append, evalSide_mulSide,
        Nat.cast_add, Nat.cast_mul]
      ring) p

private theorem exists_fin_poly_of_dioph_fin1 {p : ℕ → Prop}
    (hp : Dioph {v : Fin 1 → ℕ | p (v 0)}) :
    ∃ (m : ℕ) (q : Poly (Fin 1 ⊕ Fin m)),
      ∀ n : ℕ, p n ↔ ∃ t : Fin m → ℕ, q (Sum.elim ![n] t) = 0 := by
  classical
  obtain ⟨β, P, hP⟩ := hp
  obtain ⟨U, qU, hqU⟩ := poly_finite_support P
  let B : Finset β := U.biUnion fun s ↦ match s with
    | Sum.inr b => {b}
    | _ => ∅
  let eB : B ≃ Fin B.card := B.equivFin
  let ι : U → Fin 1 ⊕ Fin B.card := fun s ↦
    match h : s.1 with
    | Sum.inl i => Sum.inl i
    | Sum.inr b => Sum.inr (eB ⟨b, Finset.mem_biUnion.2 ⟨s.1, s.2, by simp [h]⟩⟩)
  refine ⟨B.card, qU.map ι, fun n ↦ ?_⟩
  have hmem := hP ![n]
  simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero] at hmem
  rw [hmem]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun j ↦ t (eB.symm j).1, ?_⟩
    rw [hqU] at ht
    simp only [Poly.map_apply]
    have hEq : Sum.elim ![n] (fun j ↦ t (eB.symm j).1) ∘ ι =
        fun s : U ↦ Sum.elim ![n] t s.1 := by
      ext ⟨s, hs⟩
      rcases s with i | b <;> simp [ι]
    rwa [hEq]
  · rintro ⟨t, ht⟩
    let t' : β → ℕ := fun b ↦ if hb : b ∈ B then t (eB ⟨b, hb⟩) else 0
    refine ⟨t', ?_⟩
    rw [hqU]
    simp only [Poly.map_apply] at ht
    have hEq : (fun s : U ↦ Sum.elim ![n] t' s.1) = Sum.elim ![n] t ∘ ι := by
      ext ⟨s, hs⟩
      rcases s with i | b
      · simp [ι]
      · have hb : b ∈ B := Finset.mem_biUnion.2 ⟨Sum.inr b, hs, by simp⟩
        simp [ι, t', hb]
    rwa [hEq]

/-- Every unary Diophantine predicate `p : ℕ → Prop` compiles to a single explicit `DiophEq`
whose numeral specialization `eq.subst0 n` is solvable if and only if `p n` holds. -/
theorem exists_diophEq_of_dioph {p : ℕ → Prop} (hp : Dioph {v : Fin 1 → ℕ | p (v 0)}) :
    ∃ eq : DiophEq, ∀ n : ℕ, p n ↔ (eq.subst0 n).HasSolution := by
  obtain ⟨m, q, hq⟩ := exists_fin_poly_of_dioph_fin1 hp
  obtain ⟨eq, heq⟩ := exists_monomial_diff_of_poly_fin q
  refine ⟨eq, fun n ↦ (hq n).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    let w : ℕ → ℕ := fun i ↦ if hi : i < m then t ⟨i, hi⟩ else 0
    refine ⟨w, ?_⟩
    have hfun : (fun j : Fin m ↦ w j.1) = t := by
      ext j; simp [w]
    have hdiff := heq n w
    rw [hfun, ht] at hdiff
    have hnat : DiophEq.evalSide eq.lhs (fun i ↦ Nat.casesOn i n w) =
        DiophEq.evalSide eq.rhs (fun i ↦ Nat.casesOn i n w) :=
      Int.ofNat.inj (sub_eq_zero.1 hdiff.symm)
    simpa [DiophEq.subst0_lhs, DiophEq.subst0_rhs] using hnat
  · rintro ⟨w, hw⟩
    refine ⟨fun j : Fin m ↦ w j.1, ?_⟩
    rw [heq n w]
    rw [DiophEq.isSolution_subst0_iff, DiophEq.isSolution_iff] at hw
    rw [hw, sub_self]

/-- Solvability of explicit Diophantine equations over `ℕ` is computably enumerable (`REPred`). -/
theorem rePred_hasSolution : REPred DiophEq.HasSolution := by
  have hdec : ComputablePred fun r : (DiophEq × ℕ) × List ℕ ↦
      DiophEq.evalSide r.1.1.lhs (fun i ↦ r.2.getD i 0) =
        DiophEq.evalSide r.1.1.rhs (fun i ↦ r.2.getD i 0) := by
    have hprim : Primrec fun r : (DiophEq × ℕ) × List ℕ ↦
        decide (DiophEq.evalSide r.1.1.lhs (fun i ↦ r.2.getD i 0) =
          DiophEq.evalSide r.1.1.rhs (fun i ↦ r.2.getD i 0)) :=
      Primrec.eq.decide.comp
        (DiophEq.primrec₂_evalSide_getD.comp
          (DiophEq.primrec_lhs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (DiophEq.primrec₂_evalSide_getD.comp
          (DiophEq.primrec_rhs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    exact Computable.computablePred hprim.to_comp
  have hre : REPred fun eq : DiophEq ↦
      ∃ n : ℕ, ∃ xs : List ℕ, decode (α := List ℕ) n = some xs ∧
        DiophEq.evalSide eq.lhs (fun i ↦ xs.getD i 0) =
          DiophEq.evalSide eq.rhs (fun i ↦ xs.getD i 0) :=
    ComputablePred.rePred_exists
      (ComputablePred.exists_eq_some_and (Computable.decode.comp Computable.snd) hdec)
  refine hre.of_eq fun eq ↦ ?_
  rw [DiophEq.hasSolution_iff_exists_list]
  exact ⟨fun ⟨_, xs, _, hxs⟩ ↦ ⟨xs, hxs⟩, fun ⟨xs, hxs⟩ ↦ ⟨encode xs, xs, encodek xs, hxs⟩⟩

/-- **MRDP Converse (`Dioph → REPred`)**: every unary Diophantine predicate on `ℕ` is computably
enumerable. -/
theorem rePred_of_dioph {p : ℕ → Prop} (hp : Dioph {v : Fin 1 → ℕ | p (v 0)}) : REPred p := by
  obtain ⟨eq, heq⟩ := exists_diophEq_of_dioph hp
  have hred : Primrec fun n : ℕ ↦ eq.subst0 n :=
    DiophEq.primrec₂_subst0.comp Primrec.id (Primrec.const eq)
  exact REPred.of_manyOneReducible ⟨fun n ↦ eq.subst0 n, hred.to_comp, heq⟩ rePred_hasSolution

/-- **Matiyasevich–Robinson–Davis–Putnam (MRDP) Theorem**: a predicate `p : ℕ → Prop` is
computably enumerable (`REPred`) if and only if it is Diophantine (`Dioph`). -/
theorem rePred_iff_dioph {p : ℕ → Prop} :
    REPred p ↔ Dioph {v : Fin 1 → ℕ | p (v 0)} :=
  ⟨dioph_of_rePred, rePred_of_dioph⟩

/-- **MRDP Theorem for Partial Recursive Functions**: a partial function `f : ℕ →. ℕ` is partial
recursive (`Nat.Partrec`) if and only if it is Diophantine (`DiophPFun`). -/
theorem natPartrec_iff_diophPFun {f : ℕ →. ℕ} :
    Nat.Partrec f ↔ DiophPFun fun v : Fin 1 → ℕ ↦ f (v 0) := by
  refine ⟨diophPFun_of_natPartrec, fun hf ↦ ?_⟩
  have hgraphDioph : Dioph {v : Fin 1 → ℕ | (v 0).unpair.2 ∈ f (v 0).unpair.1} := by
    have h0 : Dioph {u : Option (Option (Fin 1)) → ℕ | u none ∈ f (u (some none))} := by
      refine Dioph.ext (Dioph.reindex_dioph (Option (Option (Fin 1)))
        (Option.elim' none fun _ : Fin 1 ↦ some none) hf) fun u ↦ ?_
      exact Iff.rfl
    have h1 : Dioph {w : Option (Fin 1) → ℕ | (w (some 0)).unpair.2 ∈ f (w none)} := by
      refine Dioph.ext
        (Dioph.diophFn_comp1 h0 (unpair_right_dioph (Dioph.proj_dioph (some 0)))) fun w ↦ ?_
      simp
    refine Dioph.ext (Dioph.diophFn_comp1 h1 (unpair_left_dioph (Dioph.proj_dioph 0))) fun v ↦ ?_
    simp
  have hgraphRE : REPred fun m : ℕ ↦ m.unpair.2 ∈ f m.unpair.1 := rePred_of_dioph hgraphDioph
  obtain ⟨c, hc⟩ :=
    (Nat.Partrec.Code.rePred_iff_exists_domSet (W := {m : ℕ | m.unpair.2 ∈ f m.unpair.1})).1
      hgraphRE
  have htest : Primrec₂ fun (x w : ℕ) ↦ (c.evaln w.unpair.1 (Nat.pair x w.unpair.2)).isSome := by
    refine (Primrec.option_isSome.comp <|
      Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          (Primrec₂.natPair.comp Primrec.fst
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂
  have hg : Partrec fun x : ℕ ↦
      (Nat.rfind fun w ↦ Part.some (c.evaln w.unpair.1 (Nat.pair x w.unpair.2)).isSome).map
        fun w ↦ w.unpair.2 :=
    (Partrec.rfind htest.to_comp.partrec₂).map
      (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  refine (Partrec.nat_iff.1 hg).of_eq fun x ↦ Part.ext fun y ↦ ?_
  have hciff : ∀ a b : ℕ, (c.eval (Nat.pair a b)).Dom ↔ b ∈ f a := fun a b ↦ by
    have h := Set.ext_iff.1 hc (Nat.pair a b)
    simpa [Nat.Partrec.Code.mem_domSet, Nat.unpair_pair] using h
  constructor
  · intro hy
    rw [Part.mem_map_iff] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hspec : (c.evaln w.unpair.1 (Nat.pair x w.unpair.2)).isSome = true :=
      (Part.mem_some_iff.1 (Nat.rfind_spec hw)).symm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hspec
    have hdom : (c.eval (Nat.pair x w.unpair.2)).Dom :=
      Part.dom_iff_mem.2 ⟨z, Nat.Partrec.Code.evaln_sound hz⟩
    exact (hciff x w.unpair.2).1 hdom
  · intro hy
    have hdomc : (c.eval (Nat.pair x y)).Dom := (hciff x y).2 hy
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.1 hdomc
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hz
    have hrdom : (Nat.rfind (p := fun w ↦
        Part.some (c.evaln w.unpair.1 (Nat.pair x w.unpair.2)).isSome)).Dom :=
      Nat.rfind_dom.2 ⟨Nat.pair k y, by
        simp only [Part.mem_some_iff, Nat.unpair_pair]
        exact (Option.isSome_iff_exists.2 ⟨z, Option.mem_def.1 hk⟩).symm, fun _ ↦ trivial⟩
    obtain ⟨w₀, hw₀⟩ := Part.dom_iff_mem.1 hrdom
    have hspec : (c.evaln w₀.unpair.1 (Nat.pair x w₀.unpair.2)).isSome = true :=
      (Part.mem_some_iff.1 (Nat.rfind_spec hw₀)).symm
    obtain ⟨z₀, hz₀⟩ := Option.isSome_iff_exists.1 hspec
    have hw₀f : w₀.unpair.2 ∈ f x :=
      (hciff x w₀.unpair.2).1 (Part.dom_iff_mem.2 ⟨z₀, Nat.Partrec.Code.evaln_sound hz₀⟩)
    have hyeq : w₀.unpair.2 = y := Part.mem_unique hw₀f hy
    exact (Part.mem_map_iff _).2 ⟨w₀, hw₀, hyeq⟩

/-- **MRDP Theorem for Total Computable Functions**: a total function `f : ℕ → ℕ` is computable
(`Computable`) if and only if it is Diophantine (`DiophFn`). -/
theorem computable_iff_diophFn {f : ℕ → ℕ} :
    Computable f ↔ DiophFn fun v : Fin 1 → ℕ ↦ f (v 0) := by
  have h1 : Computable f ↔ DiophPFun fun v : Fin 1 → ℕ ↦ (f : ℕ →. ℕ) (v 0) :=
    Partrec.nat_iff.trans natPartrec_iff_diophPFun
  have h2 : DiophFn (fun v : Fin 1 → ℕ ↦ f (v 0)) =
      DiophPFun (fun v : Fin 1 → ℕ ↦ (f : ℕ →. ℕ) (v 0)) :=
    Dioph.diophFn_iff_pFun (fun v : Fin 1 → ℕ ↦ f (v 0))
  exact h1.trans (iff_of_eq h2.symm)

/-- **Putnam's Polynomial-Range Theorem**: a predicate `p : ℕ → Prop` is computably enumerable
(`REPred`) if and only if it is the set of nonnegative values attained by some multivariate
integer polynomial `q : Poly (Fin m)` on `ℕ^m`. -/
theorem rePred_iff_exists_poly_nonneg_range {p : ℕ → Prop} :
    REPred p ↔
      ∃ (m : ℕ) (q : Poly (Fin m)), ∀ n : ℕ, p n ↔ ∃ w : Fin m → ℕ, q w = (n : ℤ) := by
  constructor
  · intro hp
    obtain ⟨m, P, hP⟩ := exists_fin_poly_of_dioph_fin1 (dioph_of_rePred hp)
    let ι : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ ↦ 0) Fin.succ
    let P₁ : Poly (Fin (m + 1)) := P.map ι
    let q : Poly (Fin (m + 1)) := (Poly.proj 0 + 1) * (1 - P₁ * P₁) - 1
    refine ⟨m + 1, q, fun n ↦ (hP n).trans ?_⟩
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Fin.cons n t, ?_⟩
      have hEq : Fin.cons n t ∘ ι = Sum.elim ![n] t := by
        ext s; rcases s with i | j
        · fin_cases i; rfl
        · rfl
      have hP₁ : P₁ (Fin.cons n t) = 0 := by
        simp [P₁, hEq, ht]
      simp [q, hP₁]
    · rintro ⟨w, hw⟩
      have hmul : ((w 0 : ℤ) + 1) * (1 - P₁ w * P₁ w) = (n : ℤ) + 1 := by
        simp only [q, sub_apply, mul_apply, add_apply, Poly.proj_apply,
          one_apply] at hw
        linarith
      have hpos : (0 : ℤ) < (w 0 : ℤ) + 1 := by positivity
      have hsq : P₁ w * P₁ w = 0 := by
        have hnonneg : (0 : ℤ) ≤ P₁ w * P₁ w := mul_self_nonneg (P₁ w)
        have hlt1 : 1 - P₁ w * P₁ w > 0 := by nlinarith
        nlinarith
      have hP₁ : P₁ w = 0 := mul_self_eq_zero.1 hsq
      have hw0 : w 0 = n := by
        have : (w 0 : ℤ) + 1 = (n : ℤ) + 1 := by simpa [hsq] using hmul
        omega
      refine ⟨w ∘ Fin.succ, ?_⟩
      have hEq : w ∘ ι = Sum.elim ![n] (w ∘ Fin.succ) := by
        ext s; rcases s with i | j
        · fin_cases i; simp [ι, hw0]
        · rfl
      simpa [P₁, hEq] using hP₁
  · rintro ⟨m, q, hq⟩
    refine rePred_of_dioph ⟨Fin m, q.map Sum.inr - Poly.proj (Sum.inl 0), fun v ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, sub_apply, Poly.map_apply, Poly.proj_apply,
      Sum.elim_inl, sub_eq_zero]
    have hEq (t : Fin m → ℕ) : Sum.elim v t ∘ Sum.inr = t := rfl
    simp_rw [hEq]
    exact hq (v 0)

/-! ### 5. One-One Completeness and Undecidability of Hilbert's Tenth Problem -/

/-- The classical diagonal halting set `Nat.Partrec.diagonalHaltingSet` is Diophantine. -/
theorem dioph_diagonalHaltingSet :
    Dioph {v : Fin 1 → ℕ | v 0 ∈ Nat.Partrec.diagonalHaltingSet} :=
  dioph_of_rePred Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

/-- **Hilbert's Tenth Problem (One-One Completeness)**: solvability of explicit multivariate
Diophantine equations over `ℕ` (`DiophEq.HasSolution`) is one-one complete among all computably
enumerable predicates. -/
theorem isOneOneComplete_hasSolution : REPred.IsOneOneComplete DiophEq.HasSolution := by
  refine REPred.isOneOneComplete_iff.2 ⟨rePred_hasSolution, fun p hp ↦ ?_⟩
  obtain ⟨eq, heq⟩ := exists_diophEq_of_dioph (dioph_of_rePred hp)
  let red : ℕ → DiophEq := fun n ↦
    ⟨Monomial.const n :: (eq.subst0 n).lhs, Monomial.const n :: (eq.subst0 n).rhs⟩
  have hprim : Primrec red :=
    DiophEq.primrec₂_mk.comp
      (Primrec.list_cons.comp Monomial.primrec_const
        (DiophEq.primrec_lhs.comp (DiophEq.primrec₂_subst0.comp Primrec.id (Primrec.const eq))))
      (Primrec.list_cons.comp Monomial.primrec_const
        (DiophEq.primrec_rhs.comp (DiophEq.primrec₂_subst0.comp Primrec.id (Primrec.const eq))))
  refine ⟨red, hprim.to_comp, fun n₁ n₂ h ↦ ?_, fun n ↦ (heq n).trans ?_⟩
  · have hlhs : (red n₁).lhs = (red n₂).lhs := congrArg DiophEq.lhs h
    simp only [red, List.cons.injEq] at hlhs
    exact Monomial.const_inj.1 hlhs.1
  · simp only [DiophEq.hasSolution_iff, red, DiophEq.evalSide_cons, Monomial.eval_const,
      Nat.add_left_cancel_iff]

/-- Solvability of explicit multivariate Diophantine equations over `ℕ` is many-one complete. -/
theorem isManyOneComplete_hasSolution : REPred.IsManyOneComplete DiophEq.HasSolution :=
  isOneOneComplete_hasSolution.isManyOneComplete

/-- Solvability of explicit multivariate Diophantine equations over `ℕ` is one-one equivalent to
the diagonal halting set `Nat.Partrec.diagonalHaltingSet`. -/
theorem oneOneEquiv_hasSolution_diagonalHaltingSet :
    OneOneEquiv DiophEq.HasSolution (· ∈ Nat.Partrec.diagonalHaltingSet) :=
  isOneOneComplete_hasSolution.oneOneEquiv Nat.Partrec.isOneOneComplete_diagonalHaltingSet

/-- **Negative Solution to Hilbert's Tenth Problem**: solvability of explicit Diophantine
equations over `ℕ` is not a computable predicate (`¬ ComputablePred`). -/
theorem not_computablePred_hasSolution : ¬ ComputablePred DiophEq.HasSolution :=
  isManyOneComplete_hasSolution.not_computablePred

/-- Unsolvability of explicit Diophantine equations over `ℕ` is not computably enumerable
(`¬ REPred`). -/
theorem not_rePred_noSolution : ¬ REPred fun eq : DiophEq ↦ ¬ eq.HasSolution :=
  isManyOneComplete_hasSolution.not_rePred_not

/-- Concrete non-vacuity witness: the nontrivial equation `x_0^2 + x_1^2 = 5` admits the
natural-number solution `(1, 2, 0, ...)`. -/
theorem exists_hasSolution : ∃ eq : DiophEq, eq.HasSolution := by
  refine ⟨⟨[⟨1, [0, 0]⟩, ⟨1, [1, 1]⟩], [Monomial.const 5]⟩, fun i ↦ match i with
    | 0 => 1
    | 1 => 2
    | _ + 2 => 0, ?_⟩
  simp

/-- Concrete non-tautology witness: the constant equation `1 = 0` admits no solution over `ℕ`. -/
theorem exists_not_hasSolution : ∃ eq : DiophEq, ¬ eq.HasSolution := by
  refine ⟨⟨[Monomial.const 1], []⟩, ?_⟩
  simp

end Dioph

end
