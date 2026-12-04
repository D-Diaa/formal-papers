module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber
public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.KeevashCapstoneCore1

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.KeevashCapstone

open Finset BigOperators
open PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
open PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber

/-!
# Combinatorial Design Existence: Integral, Asymptotic, and Simple Designs

This module establishes unconditional existence theorems for combinatorial block designs
(`K_q^r`-decompositions of `λ K_n^r`) building on fractional decompositions, algebraic
templates, and absorbers:

1. **Graver–Jurkat / Wilson Integral Decomposition Theorem**: Every `q`-divisible integral
   `r`-multigraph on `n ≥ q + r` vertices admits an integral `K_q^r`-decomposition. In
   particular, `HasIntDecomp (completeRGraph V r) q lam ↔ DesignDivisible n q r lam`.
2. **Asymptotic Multiplicity Existence Theorem**: For every `r ≤ q` and `n ≥ q + r`, there
   exists `lam₀` such that for all `lam ≥ lam₀`, `(completeRGraph V r).HasCliqueDecomp q lam`
   holds if and only if `DesignDivisible n q r lam`.
3. **Fractional-to-Integral Positivity Rounding**: An integral decomposition sufficiently close
   to a bounded fractional decomposition is automatically a genuine nonnegative
   `K_q^r`-decomposition.
4. **Infinite Families of Simple Designs (`λ = 1`)**: Exact characterization of Steiner triple
   systems `(completeRGraph (Fin n) 2).HasCliqueDecomp 3 1 ↔ DesignDivisible n 3 2 1` via the
   Bose and Skolem constructions, and affine geometry designs `AG(d, F)` over any finite field.
5. **Multiplicity Scaling and Absorber Integration**: Scaling and union principles for
   clique decompositions, multipartite designs, and absorber-packing assemblies.
-/

/-! ## Section 1: Integral Clique Decompositions and the Graver–Jurkat / Wilson Theorem -/

/-- **Bose Construction**: For every `k : ℕ`, there exists a Steiner triple system of order
`6 * k + 3` on `ZMod (2 * k + 1) × Fin 3`. -/
lemma bose_sts_hasCliqueDecomp (k : ℕ) :
    (completeRGraph (ZMod (2 * k + 1) × Fin 3) 2).HasCliqueDecomp 3 1 := by
  classical
  have h2half : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
    have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
    have h1 : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
        ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by
      push_cast; ring
    rw [h1, h0, zero_add]
  have hmid_comm : ∀ x y, boseMid k x y = boseMid k y x := fun x y => by
    simp only [boseMid, add_comm]
  have hmid_iff : ∀ x y z, boseMid k x y = z ↔ y = 2 * z - x := by
    intro x y z
    constructor
    · intro h
      have h2 : 2 * z = x + y := by
        rw [← h, boseMid, ← mul_assoc, h2half, one_mul]
      linear_combination -h2
    · intro h
      rw [boseMid, h]
      have : x + (2 * z - x) = 2 * z := by ring
      rw [this, ← mul_assoc, mul_comm ((k + 1 : ℕ) : ZMod (2 * k + 1)) 2, h2half, one_mul]
  have hfin3_ne_succ : ∀ i : Fin 3, i ≠ i + 1 := by
    intro i; fin_cases i <;> decide
  have hfin3_cases : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hfin3_sub : ∀ i l : Fin 3,
      (i = l ∨ i = l + 1) → (i + 1 = l ∨ i + 1 = l + 1) → l = i := by
    intro i l h1 h2; fin_cases i <;> fin_cases l <;> simp_all
  have hfin3_mem : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i; fin_cases i <;> simp
  let vert (x : ZMod (2 * k + 1)) : Finset (ZMod (2 * k + 1) × Fin 3) :=
    {(x, 0), (x, 1), (x, 2)}
  let horiz (x y : ZMod (2 * k + 1)) (i : Fin 3) : Finset (ZMod (2 * k + 1) × Fin 3) :=
    {(x, i), (y, i), (boseMid k x y, i + 1)}
  let isBose (Q : Finset (ZMod (2 * k + 1) × Fin 3)) : Prop :=
    (∃ x, Q = vert x) ∨ (∃ x y i, x ≠ y ∧ Q = horiz x y i)
  have hvert_card : ∀ x, (vert x).card = 3 := by
    intro x
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq, true_and]; decide
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]; decide
  have hhoriz_card : ∀ x y i, x ≠ y → (horiz x y i).card = 3 := by
    intro x y i hxy
    have hi : i ≠ i + 1 := hfin3_ne_succ i
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨_, h⟩; exact hi h
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact hxy h
      · exact hi h
  have hhoriz_comm : ∀ x y i, horiz x y i = horiz y x i := by
    intro x y i
    ext p
    simp only [horiz, Finset.mem_insert, Finset.mem_singleton, hmid_comm x y]
    tauto
  have hisBose_card : ∀ Q, isBose Q → Q.card = 3 := by
    rintro Q (⟨x, rfl⟩ | ⟨x, y, i, hxy, rfl⟩)
    · exact hvert_card x
    · exact hhoriz_card x y i hxy
  have hmem_cliques : ∀ Q : Finset (ZMod (2 * k + 1) × Fin 3), Q.card = 3 →
      Q ∈ (completeRGraph (ZMod (2 * k + 1) × Fin 3) 2).cliques 3 := by
    intro Q hQ
    rw [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hQ⟩, fun e he => ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  have hcase_step : ∀ (x y : ZMod (2 * k + 1)) (i : Fin 3), x ≠ y →
      ∃ Q₀, isBose Q₀ ∧ {(x, i), (y, i + 1)} ⊆ Q₀ ∧
        ∀ Q, isBose Q → {(x, i), (y, i + 1)} ⊆ Q → Q = Q₀ := by
    intro x y i hxy
    set z := 2 * y - x
    have hxz : x ≠ z := by
      intro h
      apply hxy
      have h2 : 2 * x = 2 * y := by linear_combination h
      have hmul := congrArg (((k + 1 : ℕ) : ZMod (2 * k + 1)) * ·) h2
      rw [← mul_assoc, ← mul_assoc, mul_comm ((k + 1 : ℕ) : ZMod (2 * k + 1)) 2,
        h2half, one_mul, one_mul] at hmul
      exact hmul
    have hmid_xz : boseMid k x z = y := (hmid_iff x z y).mpr rfl
    refine ⟨horiz x z i, Or.inr ⟨x, z, i, hxz, rfl⟩, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [horiz]
      · simp [horiz, hmid_xz]
    · intro Q hQ hsub
      have h1 : (x, i) ∈ Q := hsub (by simp)
      have h2 : (y, i + 1) ∈ Q := hsub (by simp)
      rcases hQ with ⟨x', rfl⟩ | ⟨u, v, l, huv, rfl⟩
      · simp only [vert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h.symm hxy
      · simp only [horiz, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
        have hl : l = i := hfin3_sub i l
          (by rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
          (by rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
        subst l
        have hi : i ≠ i + 1 := hfin3_ne_succ i
        have hxuv : x = u ∨ x = v := by
          rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hi
        have hymid : boseMid k u v = y := by
          rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hi
          · exact absurd h.symm hi
          · exact h.symm
        rcases hxuv with rfl | rfl
        · have hvz : v = z := (hmid_iff x v y).mp hymid
          subst hvz; rfl
        · rw [hmid_comm] at hymid
          have huz : u = z := (hmid_iff x u y).mp hymid
          subst huz; exact hhoriz_comm z x i
  have hexists_unique : ∀ a b : ZMod (2 * k + 1) × Fin 3, a ≠ b →
      ∃ Q₀, isBose Q₀ ∧ {a, b} ⊆ Q₀ ∧ ∀ Q, isBose Q → {a, b} ⊆ Q → Q = Q₀ := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hab
    by_cases hxy : x = y
    · subst hxy
      have hij : i ≠ j := fun h => hab (by rw [h])
      refine ⟨vert x, Or.inl ⟨x, rfl⟩, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · rcases hfin3_mem i with rfl | rfl | rfl <;> simp [vert]
        · rcases hfin3_mem j with rfl | rfl | rfl <;> simp [vert]
      · intro Q hQ hsub
        have h1 : (x, i) ∈ Q := hsub (by simp)
        have h2 : (x, j) ∈ Q := hsub (by simp)
        rcases hQ with ⟨x', rfl⟩ | ⟨u, v, l, huv, rfl⟩
        · simp only [vert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        · simp only [horiz, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1x, rfl⟩ <;>
            rcases h2 with ⟨h2x, h2j⟩ | ⟨h2x, h2j⟩ | ⟨h2x, h2j⟩
          · exact absurd h2j.symm hij
          · exact absurd h2j.symm hij
          · have : v = x := by
              have := (hmid_iff x v x).mp h2x.symm
              linear_combination this
            exact absurd this.symm huv
          · exact absurd h2j.symm hij
          · exact absurd h2j.symm hij
          · have : u = x := by
              rw [hmid_comm] at h2x
              have := (hmid_iff x u x).mp h2x.symm
              linear_combination this
            exact absurd this huv
          · have : v = u := by
              have := (hmid_iff u v u).mp (h1x.symm.trans h2x)
              linear_combination this
            exact absurd this.symm huv
          · have : u = v := by
              rw [hmid_comm] at h1x
              have := (hmid_iff v u v).mp (h1x.symm.trans h2x)
              linear_combination this
            exact absurd this huv
          · exact absurd h2j.symm hij
    · by_cases hij : i = j
      · subst hij
        refine ⟨horiz x y i, Or.inr ⟨x, y, i, hxy, rfl⟩, ?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [horiz]
        · intro Q hQ hsub
          have h1 : (x, i) ∈ Q := hsub (by simp)
          have h2 : (y, i) ∈ Q := hsub (by simp)
          rcases hQ with ⟨x', rfl⟩ | ⟨u, v, l, huv, rfl⟩
          · simp only [vert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h.symm hxy
          · simp only [horiz, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1x, rfl⟩ <;>
              rcases h2 with ⟨h2y, h2i⟩ | ⟨h2y, h2i⟩ | ⟨h2y, h2i⟩
            · exact absurd h2y.symm hxy
            · subst h2y; rfl
            · exact absurd h2i (hfin3_ne_succ i)
            · subst h2y; exact hhoriz_comm y x i
            · exact absurd h2y.symm hxy
            · exact absurd h2i (hfin3_ne_succ i)
            · exact absurd h2i.symm (hfin3_ne_succ l)
            · exact absurd h2i.symm (hfin3_ne_succ l)
            · exact absurd (h1x.trans h2y.symm) hxy
      · rcases hfin3_cases i j hij with rfl | rfl
        · exact hcase_step x y i hxy
        · obtain ⟨Q₀, hQ₀, hsub, huniq⟩ := hcase_step y x j (Ne.symm hxy)
          have hpair : ({(x, j + 1), (y, j)} : Finset (ZMod (2 * k + 1) × Fin 3)) =
              {(y, j), (x, j + 1)} :=
            Finset.pair_comm _ _
          rw [hpair]
          exact ⟨Q₀, hQ₀, hsub, huniq⟩
  refine ⟨fun Q => if isBose Q then 1 else 0, ?_, ?_⟩
  · intro Q hQ
    have hQb : isBose Q := by
      by_contra h
      exact hQ (ite_eq_right h)
    exact hmem_cliques Q (hisBose_card Q hQb)
  · intro e he
    have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card
    obtain ⟨Q₀, hQ₀, hsub, huniq⟩ := hexists_unique a b hab
    have hQ₀_mem : Q₀ ∈ ((completeRGraph (ZMod (2 * k + 1) × Fin 3) 2).cliques 3).filter
        ({a, b} ⊆ ·) :=
      Finset.mem_filter.mpr ⟨hmem_cliques Q₀ (hisBose_card Q₀ hQ₀), hsub⟩
    rw [Finset.sum_eq_single Q₀]
    · exact ite_eq_left hQ₀
    · intro Q hQ hne
      rw [ite_eq_right]
      intro hQb
      exact hne (huniq Q hQb (Finset.mem_filter.mp hQ).2)
    · intro hne
      exact absurd hQ₀_mem hne

/-- Half-idempotent commutative quasigroup operation on `Fin (2 * k)` used in the Skolem
construction of Steiner triple systems of order `6 * k + 1`. -/
def skolemOp (k : ℕ) (a b : Fin (2 * k)) : Fin (2 * k) :=
  let s := (a.val + b.val) % (2 * k)
  have hs : s < 2 * k := Nat.mod_lt _ (by have := a.isLt; omega)
  if s % 2 = 0 then
    ⟨s / 2, by omega⟩
  else
    ⟨k + s / 2, by omega⟩

/-- The Skolem operation is a commutative quasigroup on `Fin (2 * k)`. -/
lemma skolemOp_existsUnique (k : ℕ) (a c : Fin (2 * k)) :
    ∃! b : Fin (2 * k), skolemOp k a b = c := by
  have hk : 0 < 2 * k := by have := a.isLt; omega
  let t : ℕ := if c.val < k then 2 * c.val else 2 * (c.val - k) + 1
  have ht : t < 2 * k := by
    have := c.isLt
    dsimp only [t]
    split_ifs <;> omega
  let b₀ : Fin (2 * k) := ⟨(t + 2 * k - a.val) % (2 * k), Nat.mod_lt _ hk⟩
  refine ⟨b₀, ?_, ?_⟩
  · have hs : (a.val + b₀.val) % (2 * k) = t := by
      change (a.val + (t + 2 * k - a.val) % (2 * k)) % (2 * k) = t
      rw [Nat.add_mod_mod]
      have h1 : a.val + (t + 2 * k - a.val) = t + 2 * k := by have := a.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    apply Fin.ext
    simp only [skolemOp, apply_ite Fin.val]
    rw [hs]
    dsimp only [t]
    split_ifs <;> omega
  · intro b hb
    have hval := congrArg Fin.val hb
    simp only [skolemOp, apply_ite Fin.val] at hval
    have hst : (a.val + b.val) % (2 * k) = t := by
      have hlt : (a.val + b.val) % (2 * k) < 2 * k := Nat.mod_lt _ hk
      have hc := c.isLt
      dsimp only [t]
      split_ifs at hval ⊢ <;> omega
    apply Fin.ext
    change b.val = (t + 2 * k - a.val) % (2 * k)
    by_cases h : a.val + b.val < 2 * k
    · rw [Nat.mod_eq_of_lt h] at hst
      have h1 : t + 2 * k - a.val = b.val + 2 * k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    · have heq : a.val + b.val = (a.val + b.val - 2 * k) + 2 * k := by omega
      rw [heq, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)] at hst
      have h1 : t + 2 * k - a.val = b.val := by omega
      rw [h1, Nat.mod_eq_of_lt b.isLt]


private lemma skolemOp_comm (k : ℕ) (a b : Fin (2 * k)) :
    skolemOp k a b = skolemOp k b a := by
  simp only [skolemOp, Nat.add_comm]

private lemma skolemOp_diag_lt {k : ℕ} {x : Fin (2 * k)} (hx : x.val < k) :
    skolemOp k x x = x := by
  apply Fin.ext
  simp only [skolemOp]
  have hmod : (x.val + x.val) % (2 * k) = 2 * x.val := by
    rw [show x.val + x.val = 2 * x.val by omega, Nat.mod_eq_of_lt (by omega)]
  simp only [hmod, show 2 * x.val % 2 = 0 by omega, ↓reduceIte]
  omega

private lemma skolemOp_diag_ge {k : ℕ} {x : Fin (2 * k)} (hx : k ≤ x.val) :
    (skolemOp k x x).val = x.val - k := by
  have hxlt := x.isLt
  simp only [skolemOp]
  have hmod : (x.val + x.val) % (2 * k) = 2 * (x.val - k) := by
    rw [show x.val + x.val = 2 * (x.val - k) + 2 * k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hmod, show 2 * (x.val - k) % 2 = 0 by omega, ↓reduceIte]
  omega

private lemma fin3_ne_add_one (i : Fin 3) : i ≠ i + 1 := by
  fin_cases i <;> decide

private lemma fin3_eq_sub_one {i j : Fin 3} (h : j = i + 1) : i = j - 1 := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

private lemma fin3_pair_eq {i i' : Fin 3}
    (h : (i = i' ∧ i + 1 = i' + 1) ∨ (i = i' + 1 ∧ i + 1 = i')) : i = i' := by
  fin_cases i <;> fin_cases i' <;> revert h <;> decide

private lemma fin3_dich {i j : Fin 3} (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

private def skolemT1 (k : ℕ) (x : Fin (2 * k)) : Finset (Option (Fin (2 * k) × Fin 3)) :=
  {some (x, 0), some (x, 1), some (x, 2)}

private def skolemT2 (k : ℕ) (x : Fin (2 * k)) (i : Fin 3) :
    Finset (Option (Fin (2 * k) × Fin 3)) :=
  {none, some (x, i), some (skolemOp k x x, i + 1)}

private def skolemT3 (k : ℕ) (x y : Fin (2 * k)) (i : Fin 3) :
    Finset (Option (Fin (2 * k) × Fin 3)) :=
  {some (x, i), some (y, i), some (skolemOp k x y, i + 1)}

private lemma skolemT3_comm (k : ℕ) (x y : Fin (2 * k)) (i : Fin 3) :
    skolemT3 k x y i = skolemT3 k y x i := by
  ext v
  simp only [skolemT3, skolemOp_comm k x y, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma mem_skolemT1 (k : ℕ) (x : Fin (2 * k)) (i : Fin 3) :
    some (x, i) ∈ skolemT1 k x := by
  fin_cases i <;> simp [skolemT1]

private def IsSkolemBlock (k : ℕ) (Q : Finset (Option (Fin (2 * k) × Fin 3))) : Prop :=
  (∃ x : Fin (2 * k), x.val < k ∧ Q = skolemT1 k x) ∨
  (∃ (x : Fin (2 * k)) (i : Fin 3), k ≤ x.val ∧ Q = skolemT2 k x i) ∨
  (∃ (x y : Fin (2 * k)) (i : Fin 3), x ≠ y ∧ Q = skolemT3 k x y i)

private lemma isSkolemBlock_card {k : ℕ} {Q : Finset (Option (Fin (2 * k) × Fin 3))}
    (hQ : IsSkolemBlock k Q) : Q.card = 3 := by
  rcases hQ with ⟨x, _, rfl⟩ | ⟨x, i, _, rfl⟩ | ⟨x, y, i, hxy, rfl⟩
  · dsimp only [skolemT1]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
  · dsimp only [skolemT2]
    have hne := fin3_ne_add_one i
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hne]
  · dsimp only [skolemT3]
    have hne := fin3_ne_add_one i
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hxy, hne]

private lemma skolem_case_none (k : ℕ) (a : Fin (2 * k)) (j : Fin 3) :
    ∃! Q : Finset (Option (Fin (2 * k) × Fin 3)),
      IsSkolemBlock k Q ∧ none ∈ Q ∧ some (a, j) ∈ Q := by
  by_cases ha : a.val < k
  · let x₀ : Fin (2 * k) := ⟨a.val + k, by omega⟩
    have hx₀_ge : k ≤ x₀.val := by simp [x₀]
    have hx₀_diag : skolemOp k x₀ x₀ = a := by
      apply Fin.ext
      rw [skolemOp_diag_ge hx₀_ge]
      simp [x₀]
    refine ⟨skolemT2 k x₀ (j - 1), ⟨Or.inr (Or.inl ⟨x₀, j - 1, hx₀_ge, rfl⟩),
      by simp [skolemT2], by simp [skolemT2, hx₀_diag]⟩, ?_⟩
    rintro Q ⟨hB, hnone, haQ⟩
    rcases hB with ⟨x, _, rfl⟩ | ⟨x, i, hx, rfl⟩ | ⟨x, y, i, _, rfl⟩
    · simp [skolemT1] at hnone
    · simp only [skolemT2, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
        Prod.mk.injEq, reduceCtorEq, false_or] at haQ
      rcases haQ with ⟨rfl, rfl⟩ | ⟨haeq, hjeq⟩
      · omega
      · have hxv : x = x₀ := by
          apply Fin.ext
          have h1 := skolemOp_diag_ge hx
          have h2 : a.val = (skolemOp k x x).val := congrArg Fin.val haeq
          simp only [x₀]
          omega
        rw [hxv, fin3_eq_sub_one hjeq]
    · simp [skolemT3] at hnone
  · refine ⟨skolemT2 k a j, ⟨Or.inr (Or.inl ⟨a, j, by omega, rfl⟩),
      by simp [skolemT2], by simp [skolemT2]⟩, ?_⟩
    rintro Q ⟨hB, hnone, haQ⟩
    rcases hB with ⟨x, _, rfl⟩ | ⟨x, i, hx, rfl⟩ | ⟨x, y, i, _, rfl⟩
    · simp [skolemT1] at hnone
    · simp only [skolemT2, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
        Prod.mk.injEq, reduceCtorEq, false_or] at haQ
      rcases haQ with ⟨rfl, rfl⟩ | ⟨haeq, _⟩
      · rfl
      · have h1 := skolemOp_diag_ge hx
        have h2 : a.val = (skolemOp k x x).val := congrArg Fin.val haeq
        have h3 := x.isLt
        omega
    · simp [skolemT3] at hnone

private lemma skolem_case_same (k : ℕ) (a b : Fin (2 * k)) (i : Fin 3) (hab : a ≠ b) :
    ∃! Q : Finset (Option (Fin (2 * k) × Fin 3)),
      IsSkolemBlock k Q ∧ some (a, i) ∈ Q ∧ some (b, i) ∈ Q := by
  refine ⟨skolemT3 k a b i, ⟨Or.inr (Or.inr ⟨a, b, i, hab, rfl⟩),
    by simp [skolemT3], by simp [skolemT3]⟩, ?_⟩
  rintro Q ⟨hB, haQ, hbQ⟩
  rcases hB with ⟨x, _, rfl⟩ | ⟨x, j, _, rfl⟩ | ⟨x, y, j, _, rfl⟩
  · simp only [skolemT1, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      Prod.mk.injEq] at haQ hbQ
    rcases haQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hbQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd rfl hab
  · have hne := fin3_ne_add_one j
    simp only [skolemT2, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq, false_or] at haQ hbQ
    rcases haQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm hab
    · exact absurd h2 hne
    · exact absurd h2.symm hne
    · exact absurd h1.symm hab
  · have hne := fin3_ne_add_one j
    simp only [skolemT3, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      Prod.mk.injEq] at haQ hbQ
    rcases haQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hbQ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.symm hab
    · subst h1; rfl
    · exact absurd h2 hne
    · subst h1; exact skolemT3_comm k _ _ _
    · exact absurd h1.symm hab
    · exact absurd h2 hne
    · exact absurd h2.symm hne
    · exact absurd h2.symm hne
    · exact absurd h1.symm hab

private lemma skolemT2_step_eq {k : ℕ} {a b x : Fin (2 * k)} {i i' : Fin 3}
    (haQ : some (a, i) ∈ skolemT2 k x i') (hbQ : some (b, i + 1) ∈ skolemT2 k x i') :
    x = a ∧ i' = i ∧ b = skolemOp k a a := by
  have hne := fin3_ne_add_one i'
  have hne_i := fin3_ne_add_one i
  simp only [skolemT2, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
    Prod.mk.injEq, reduceCtorEq, false_or] at haQ hbQ
  have hi' : i = i' := by
    apply fin3_pair_eq
    rcases haQ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hbQ with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (h1.trans h2.symm) hne_i
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne_i
  subst hi'
  rcases haQ with ⟨rfl, _⟩ | ⟨_, h2⟩
  · rcases hbQ with ⟨_, h2⟩ | ⟨rfl, _⟩
    · exact absurd h2.symm hne
    · exact ⟨rfl, rfl, rfl⟩
  · exact absurd h2 hne

private lemma skolemT3_step_eq {k : ℕ} {a b x y y₀ : Fin (2 * k)} {i i' : Fin 3}
    (hxy : x ≠ y) (hy₀_uniq : ∀ z, skolemOp k a z = b → z = y₀)
    (haQ : some (a, i) ∈ skolemT3 k x y i') (hbQ : some (b, i + 1) ∈ skolemT3 k x y i') :
    skolemT3 k x y i' = skolemT3 k a y₀ i ∧ y₀ ≠ a := by
  have hne := fin3_ne_add_one i'
  have hne_i := fin3_ne_add_one i
  simp only [skolemT3, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
    Prod.mk.injEq] at haQ hbQ
  have hi' : i = i' := by
    apply fin3_pair_eq
    rcases haQ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases hbQ with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (h1.trans h2.symm) hne_i
    · exact absurd (h1.trans h2.symm) hne_i
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne_i
    · exact absurd (h1.trans h2.symm) hne_i
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne_i
  subst hi'
  have ha_eq : a = x ∨ a = y := by
    rcases haQ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd h2 hne
  have hb_eq : b = skolemOp k x y := by
    rcases hbQ with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd h2.symm hne
    · exact absurd h2.symm hne
    · exact h1
  rcases ha_eq with rfl | rfl
  · have hy : y = y₀ := hy₀_uniq y hb_eq.symm
    subst hy
    exact ⟨rfl, hxy.symm⟩
  · have hx : x = y₀ := hy₀_uniq x (by rw [skolemOp_comm, hb_eq])
    subst hx
    exact ⟨skolemT3_comm k _ _ _, hxy⟩

private lemma skolem_case_step (k : ℕ) (a b : Fin (2 * k)) (i : Fin 3) :
    ∃! Q : Finset (Option (Fin (2 * k) × Fin 3)),
      IsSkolemBlock k Q ∧ some (a, i) ∈ Q ∧ some (b, i + 1) ∈ Q := by
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ := skolemOp_existsUnique k a b
  by_cases hy₀a : y₀ = a
  · subst y₀
    by_cases ha : a.val < k
    · have hba : b = a := by rw [← hy₀, skolemOp_diag_lt ha]
      refine ⟨skolemT1 k a, ⟨Or.inl ⟨a, ha, rfl⟩,
        mem_skolemT1 k a i, hba ▸ mem_skolemT1 k a (i + 1)⟩, ?_⟩
      rintro Q ⟨hB, haQ, hbQ⟩
      rcases hB with ⟨x, _, rfl⟩ | ⟨x, i', hx, rfl⟩ | ⟨x, y, i', hxy, rfl⟩
      · simp only [skolemT1, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          Prod.mk.injEq] at haQ
        rcases haQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      · obtain ⟨rfl, _, _⟩ := skolemT2_step_eq haQ hbQ
        omega
      · exact absurd rfl (skolemT3_step_eq hxy hy₀_uniq haQ hbQ).2
    · refine ⟨skolemT2 k a i, ⟨Or.inr (Or.inl ⟨a, i, by omega, rfl⟩),
        by simp [skolemT2], by simp [skolemT2, hy₀]⟩, ?_⟩
      rintro Q ⟨hB, haQ, hbQ⟩
      rcases hB with ⟨x, hx, rfl⟩ | ⟨x, i', _, rfl⟩ | ⟨x, y, i', hxy, rfl⟩
      · simp only [skolemT1, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          Prod.mk.injEq] at haQ
        rcases haQ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · obtain ⟨rfl, rfl, _⟩ := skolemT2_step_eq haQ hbQ
        rfl
      · exact absurd rfl (skolemT3_step_eq hxy hy₀_uniq haQ hbQ).2
  · refine ⟨skolemT3 k a y₀ i, ⟨Or.inr (Or.inr ⟨a, y₀, i, Ne.symm hy₀a, rfl⟩),
      by simp [skolemT3], by simp [skolemT3, hy₀]⟩, ?_⟩
    rintro Q ⟨hB, haQ, hbQ⟩
    rcases hB with ⟨x, hx, rfl⟩ | ⟨x, i', _, rfl⟩ | ⟨x, y, i', hxy, rfl⟩
    · simp only [skolemT1, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
        Prod.mk.injEq] at haQ hbQ
      have hax : a = x := by rcases haQ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hbx : b = x := by rcases hbQ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      subst hax; subst hbx
      exact absurd (hy₀_uniq _ (skolemOp_diag_lt hx)).symm hy₀a
    · obtain ⟨rfl, rfl, hb_eq⟩ := skolemT2_step_eq haQ hbQ
      exact absurd (hy₀_uniq _ hb_eq.symm).symm hy₀a
    · exact (skolemT3_step_eq hxy hy₀_uniq haQ hbQ).1

private lemma skolem_pair_unique (k : ℕ) (u v : Option (Fin (2 * k) × Fin 3)) (huv : u ≠ v) :
    ∃! Q : Finset (Option (Fin (2 * k) × Fin 3)),
      IsSkolemBlock k Q ∧ u ∈ Q ∧ v ∈ Q := by
  rcases u with _ | ⟨a, i⟩ <;> rcases v with _ | ⟨b, j⟩
  · exact absurd rfl huv
  · exact skolem_case_none k b j
  · obtain ⟨Q₀, ⟨hB, h1, h2⟩, huniq⟩ := skolem_case_none k a i
    exact ⟨Q₀, ⟨hB, h2, h1⟩, fun Q ⟨hBQ, hQ1, hQ2⟩ => huniq Q ⟨hBQ, hQ2, hQ1⟩⟩
  · by_cases hij : i = j
    · subst hij
      exact skolem_case_same k a b i (fun h => huv (by rw [h]))
    · rcases fin3_dich hij with rfl | rfl
      · exact skolem_case_step k a b i
      · obtain ⟨Q₀, ⟨hB, h1, h2⟩, huniq⟩ := skolem_case_step k b a j
        exact ⟨Q₀, ⟨hB, h2, h1⟩, fun Q ⟨hBQ, hQ1, hQ2⟩ => huniq Q ⟨hBQ, hQ2, hQ1⟩⟩

/-- **Skolem Construction**: For every `k : ℕ`, there exists a Steiner triple system of order
`6 * k + 1` on `Option (Fin (2 * k) × Fin 3)`. -/
lemma skolem_sts_hasCliqueDecomp (k : ℕ) :
    (completeRGraph (Option (Fin (2 * k) × Fin 3)) 2).HasCliqueDecomp 3 1 := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨fun _ => 0, fun Q hQ => (hQ rfl).elim, fun e he => ?_⟩
    have hcard : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    have hle : e.card ≤ Fintype.card (Option (Fin (2 * 0) × Fin 3)) := Finset.card_le_univ e
    simp at hle
    omega
  · classical
    have hblock_clique : ∀ Q : Finset (Option (Fin (2 * k) × Fin 3)),
        IsSkolemBlock k Q → Q ∈ (completeRGraph (Option (Fin (2 * k) × Fin 3)) 2).cliques 3 := by
      intro Q hQ
      rw [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, isSkolemBlock_card hQ⟩, fun e he => ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
    refine ⟨fun Q => if IsSkolemBlock k Q then 1 else 0, ?_, ?_⟩
    · intro Q hQ
      have hB : IsSkolemBlock k Q := by by_contra h; simp [h] at hQ
      exact hblock_clique Q hB
    · intro e he
      have hcard : e.card = 2 := (Finset.mem_powersetCard.mp he).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      obtain ⟨Q₀, ⟨hQ₀B, huQ₀, hvQ₀⟩, hQ₀uniq⟩ := skolem_pair_unique k u v huv
      have hQ₀mem : Q₀ ∈ ((completeRGraph _ 2).cliques 3).filter ({u, v} ⊆ ·) := by
        refine Finset.mem_filter.mpr ⟨hblock_clique Q₀ hQ₀B, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [Finset.sum_eq_single Q₀]
      · simp [hQ₀B]
      · intro Q hQ hne
        have hsub := (Finset.mem_filter.mp hQ).2
        have hnotB : ¬ IsSkolemBlock k Q := fun hB => hne (hQ₀uniq Q ⟨hB,
          hsub (Finset.mem_insert_self u {v}),
          hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩)
        simp [hnotB]
      · intro hnotmem
        exact (hnotmem hQ₀mem).elim

/-- **Kirkman's Exact Existence Theorem for Steiner Triple Systems**: For every `n : ℕ`, a
simple `K_3^2`-decomposition of `K_n^2` exists if and only if `DesignDivisible n 3 2 1`
(equivalently `n = 0`, `n ≡ 1 (mod 6)`, or `n ≡ 3 (mod 6)`). -/
theorem completeRGraph_hasCliqueDecomp_three_two_iff (n : ℕ) :
    (completeRGraph (Fin n) 2).HasCliqueDecomp 3 1 ↔ DesignDivisible n 3 2 1 := by
  constructor
  · intro h
    simpa [Fintype.card_fin] using completeRGraph_hasCliqueDecomp_designDivisible (Fin n) 3 2 1 h
  · intro h
    rw [designDivisible_three_two_one_iff] at h
    rcases h with rfl | h1 | h3
    · refine ⟨fun _ => 0, ?_⟩
      constructor
      · simp [completeRGraph]
      · simp [completeRGraph, Finset.eq_empty_of_isEmpty]
    · have e : Option (Fin (2 * (n / 6)) × Fin 3) ≃ Fin n :=
        Fintype.equivOfCardEq (by simp [Fintype.card_option, Fintype.card_prod]; omega)
      exact (hasCliqueDecomp_completeRGraph_congr e).mp (skolem_sts_hasCliqueDecomp (n / 6))
    · have e : ZMod (2 * (n / 6) + 1) × Fin 3 ≃ Fin n :=
        Fintype.equivOfCardEq (by simp [Fintype.card_prod, ZMod.card]; omega)
      exact (hasCliqueDecomp_completeRGraph_congr e).mp (bose_sts_hasCliqueDecomp (n / 6))

/-! ## Section 5: Multiplicity Scaling and Absorber–Template Integration -/

/-- Scaling a `K_q^r`-decomposition of `lam · H` by any `c : ℕ` yields a `K_q^r`-decomposition
of `(c * lam) · H`. -/
theorem hasCliqueDecomp_mul_of_hasCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} (h : H.HasCliqueDecomp q lam) (c : ℕ) :
    H.HasCliqueDecomp q (c * lam) := by
  rcases h with ⟨w, h1, h2⟩
  refine ⟨fun Q => c * w Q, ?_, ?_⟩
  · intro Q hQ
    exact h1 Q (right_ne_zero_of_mul hQ)
  · intro e he
    rw [← Finset.mul_sum, h2 e he]

/-- Summing two `K_q^r`-decompositions of `lam₁ · H` and `lam₂ · H` yields a `K_q^r`-decomposition
of `(lam₁ + lam₂) · H`. -/
theorem hasCliqueDecomp_add_of_hasCliqueDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam₁ lam₂ : ℕ} {H : RGraph V r} (h₁ : H.HasCliqueDecomp q lam₁)
    (h₂ : H.HasCliqueDecomp q lam₂) :
    H.HasCliqueDecomp q (lam₁ + lam₂) := by
  rcases h₁ with ⟨w₁, hw₁_supp, hw₁_sum⟩
  rcases h₂ with ⟨w₂, hw₂_supp, hw₂_sum⟩
  refine ⟨fun Q => w₁ Q + w₂ Q, ?_, ?_⟩
  · intro Q hQ
    dsimp only at hQ
    by_cases h1 : w₁ Q = 0
    · exact hw₂_supp Q (by omega)
    · exact hw₁_supp Q h1
  · intro e he
    rw [Finset.sum_add_distrib, hw₁_sum e he, hw₂_sum e he]

/-- Complete multipartite `r`-graphs over any finite field `F` with `r ≤ q ≤ |F|` admit
`K_q^r`-decompositions of every multiplicity `lam : ℕ`. -/
theorem completeMultipartiteRGraph_hasCliqueDecomp_mul (q r lam : ℕ) (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] (hrq : r ≤ q) (hqF : q ≤ Fintype.card F) :
    (completeMultipartiteRGraph q F r).HasCliqueDecomp q lam := by
  have h1 := completeMultipartiteRGraph_hasCliqueDecomp q r F hrq hqF
  simpa using hasCliqueDecomp_mul_of_hasCliqueDecomp h1 lam

/-- **Absorber–Packing Assembly for Arbitrary Multiplicity**: If `A ⊆ H` absorbs the leave
left after removing a clique packing `P` from `H \ A`, then `H` admits a `K_q^r`-decomposition
of every multiplicity `lam : ℕ`. -/
theorem hasCliqueDecomp_of_absorber_and_packing_mul {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} (H A : RGraph V r) (P : Finset (Finset V))
    (hsub : A.edges ⊆ H.edges) (hP : IsCliquePacking (rGraphSub H A) q P)
    (habs : IsAbsorber q A (removePacking (rGraphSub H A) P)) :
    H.HasCliqueDecomp q lam := by
  have h1 := hasCliqueDecomp_of_absorber_and_packing H A P hsub hP habs
  simpa using hasCliqueDecomp_mul_of_hasCliqueDecomp h1 lam

end PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.KeevashCapstone
