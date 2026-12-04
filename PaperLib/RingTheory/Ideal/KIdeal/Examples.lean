module

public import PaperLib.RingTheory.Ideal.KIdeal.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.ModularLattice

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.OrderIsoNat

/-!
# Concrete Semiring Constructions and Separation Witnesses for $k$-Ideals

Building on `PaperLib.RingTheory.Ideal.KIdeal.Basic`, this module constructs concrete commutative
semirings and separation witnesses illustrating the divergence between ordinary ideal theory
$\mathcal{I}(R)$ and $k$-ideal theory $\mathcal{I}_k(R)$:

1. **Join-semilattice idealization (`PaperLib.Ideal.SemidirectJoinSemiring`)**: for any bounded
   join-semilattice `N`, the semiring $\mathbb{B} \ltimes N$ (and in particular the $10$-element
   semirings `R₁` and `R₂`):
   * `PaperLib.Ideal.KIdeal PaperLib.Ideal.KIdealWitnessR1` fails modularity
     (`PaperLib.Ideal.not_isModularLattice_kIdeal_R1`) and distributivity
     (`PaperLib.Ideal.not_distrib_kIdeal_R1`), and contains a $k$-irreducible ideal that is not
     $k$-strongly irreducible (`PaperLib.Ideal.exists_kIrreducible_not_kStronglyIrreducible_R1`).
   * In `PaperLib.Ideal.KIdealWitnessR2`, $k$-closure fails to commute with binary intersection
     (`PaperLib.Ideal.kClosure_inf_lt_inf_kClosure_R2`), and `(⊥ : KIdeal KIdealWitnessR2)` is
     $k$-strongly irreducible (`PaperLib.Ideal.bot_kStronglyIrreducible_R2`) despite nonzero ideals
     intersecting to `⊥`.
2. **Truncated natural-number semirings (`PaperLib.Ideal.TruncatedNatSemiring`)**: for `n : ℕ`, the
   semiring $\{0, \dots, n\}$ under truncated addition and multiplication satisfies
   `KIdeal (TruncatedNatSemiring n) = {⊥, ⊤}` (`PaperLib.Ideal.eq_bot_or_top_kIdeal_truncatedNat`),
   hence is totally ordered and distributive, whereas `Ideal (TruncatedNatSemiring 6)` is neither
   modular nor distributive (`PaperLib.Ideal.not_isModularLattice_ideal_T6`,
   `PaperLib.Ideal.not_isDistribLattice_ideal_T6`).
3. **Natural numbers (`ℕ`)**: `KIdeal ℕ` consists precisely of the principal ideals `nℕ`
   (`PaperLib.Ideal.nat_kIdeal_eq_span`) with meet `lcm` (`PaperLib.Ideal.nat_kIdeal_inf_span`) and
   join `gcd` (`PaperLib.Ideal.nat_kIdeal_sup_span`), forming a distributive lattice
   (`PaperLib.Ideal.natKIdealDistribLattice`), while `Ideal ℕ` is neither modular nor distributive
   (`PaperLib.Ideal.nat_not_isModularLattice_ideal`,
   `PaperLib.Ideal.nat_not_isDistribLattice_ideal`).
4. **Polynomial semirings `ℕ[X, Y]` and `𝔹[X]`**:
   * In `MvPolynomial (Fin 2) ℕ`, the evaluation kernel at `(1, -1)` is a $k$-ideal whose square
     is not a $k$-ideal (`PaperLib.Ideal.mvPolynomial_nat_sq_not_isKIdeal`).
   * Over any two-element additively idempotent commutative semiring `B` (instantiated at
     `PaperLib.Ideal.SemidirectJoinSemiring PUnit`), every $k$-ideal of `B[X]` is `⊥` or `(X ^ m)`
     (`PaperLib.Ideal.polynomial_bool_kIdeal_eq_bot_or_span_X_pow`), so `KIdeal B[X]` satisfies ACC
     (`PaperLib.Ideal.polynomial_bool_kIdeal_wellFoundedGT`), whereas `Ideal B[X]` admits a
     strictly ascending chain (`PaperLib.Ideal.polynomial_bool_ideal_not_wellFoundedGT`).

## Main declarations

* `PaperLib.Ideal.SemidirectJoinSemiring`, `PaperLib.Ideal.SemidirectJoinSemiring.downIdeal`,
  `PaperLib.Ideal.WitnessJoinLattice1`, `PaperLib.Ideal.WitnessJoinLattice2`,
  `PaperLib.Ideal.KIdealWitnessR1`, `PaperLib.Ideal.KIdealWitnessR2`,
  `PaperLib.Ideal.not_isModularLattice_kIdeal_R1`, `PaperLib.Ideal.not_distrib_kIdeal_R1`,
  `PaperLib.Ideal.exists_kIrreducible_not_kStronglyIrreducible_R1`,
  `PaperLib.Ideal.kClosure_inf_lt_inf_kClosure_R2`, `PaperLib.Ideal.bot_kStronglyIrreducible_R2`.
* `PaperLib.Ideal.TruncatedNatSemiring`, `PaperLib.Ideal.eq_bot_or_top_kIdeal_truncatedNat`,
  `PaperLib.Ideal.truncatedNat_kIdeal_le_total`, `PaperLib.Ideal.truncatedNatKIdealDistribLattice`,
  `PaperLib.Ideal.eq_bot_or_top_kIdeal_T6`, `PaperLib.Ideal.not_isModularLattice_ideal_T6`,
  `PaperLib.Ideal.not_isDistribLattice_ideal_T6`.
* `PaperLib.Ideal.nat_isKIdeal_span_singleton`, `PaperLib.Ideal.natSpanKIdeal`,
  `PaperLib.Ideal.nat_kIdeal_eq_span`, `PaperLib.Ideal.nat_kIdeal_inf_span`,
  `PaperLib.Ideal.nat_kIdeal_sup_span`, `PaperLib.Ideal.nat_gcd_lcm`,
  `PaperLib.Ideal.nat_kIdeal_isDistribLattice`, `PaperLib.Ideal.natKIdealDistribLattice`,
  `PaperLib.Ideal.nat_not_isModularLattice_ideal`,
  `PaperLib.Ideal.nat_not_isDistribLattice_ideal`.
* `PaperLib.Ideal.mvPolynomialNatEvalOneNegOne`, `PaperLib.Ideal.mvPolynomial_nat_ker_isKIdeal`,
  `PaperLib.Ideal.mvPolynomial_nat_sq_not_isKIdeal`.
* `PaperLib.Ideal.polynomial_bool_isKIdeal_span_X_pow`,
  `PaperLib.Ideal.polynomial_bool_kIdeal_eq_bot_or_span_X_pow`,
  `PaperLib.Ideal.polynomial_bool_kIdeal_wellFoundedGT`,
  `PaperLib.Ideal.polynomial_bool_ideal_not_wellFoundedGT`,
  `PaperLib.Ideal.boolSemiring_polynomial_kIdeal_wellFoundedGT`,
  `PaperLib.Ideal.boolSemiring_polynomial_ideal_not_wellFoundedGT`.
-/

public section

namespace PaperLib

namespace Ideal

/-! ### 1. Join-Semilattice Idealization $\mathbb{B} \ltimes N$ and the Semirings $R_1, R_2$ -/

/-- The semidirect-product (idealization) commutative semiring $\mathbb{B} \ltimes N$ associated
to a bounded join-semilattice `N`, with addition `(c₁ || c₂, u₁ ⊔ u₂)` and multiplication
`(c₁ && c₂, (if c₁ then u₂ else ⊥) ⊔ (if c₂ then u₁ else ⊥))`. -/
@[ext]
structure SemidirectJoinSemiring (N : Type*) where
  /-- Scalar Boolean coordinate in `{false, true}`. -/
  fst : Bool
  /-- Join-semilattice coordinate in `N`. -/
  snd : N
  deriving DecidableEq

namespace SemidirectJoinSemiring

section Semilattice

variable {N : Type*} [SemilatticeSup N]

/-- Addition on `SemidirectJoinSemiring N` via Boolean `||` and join `⊔`. -/
instance instAdd : Add (SemidirectJoinSemiring N) := ⟨fun x y ↦ ⟨x.fst || y.fst, x.snd ⊔ y.snd⟩⟩

@[simp] theorem add_fst (x y : SemidirectJoinSemiring N) : (x + y).fst = (x.fst || y.fst) := rfl
@[simp] theorem add_snd (x y : SemidirectJoinSemiring N) : (x + y).snd = x.snd ⊔ y.snd := rfl

/-- Addition in `SemidirectJoinSemiring N` is idempotent. -/
@[simp] theorem add_idem (x : SemidirectJoinSemiring N) : x + x = x := by ext <;> simp

end Semilattice

section Bounded

variable {N : Type*} [SemilatticeSup N] [OrderBot N]

/-- Zero element `(false, ⊥)` of `SemidirectJoinSemiring N`. -/
instance instZero : Zero (SemidirectJoinSemiring N) := ⟨⟨false, ⊥⟩⟩
/-- Multiplicative unit `(true, ⊥)` of `SemidirectJoinSemiring N`. -/
instance instOne : One (SemidirectJoinSemiring N) := ⟨⟨true, ⊥⟩⟩
/-- Semidirect multiplication on `SemidirectJoinSemiring N`. -/
instance instMul : Mul (SemidirectJoinSemiring N) :=
  ⟨fun x y ↦ ⟨x.fst && y.fst, (if x.fst then y.snd else ⊥) ⊔ (if y.fst then x.snd else ⊥)⟩⟩
/-- Natural number cast into `SemidirectJoinSemiring N`. -/
instance instNatCast : NatCast (SemidirectJoinSemiring N) :=
  ⟨fun n ↦ if n = 0 then ⟨false, ⊥⟩ else ⟨true, ⊥⟩⟩

@[simp] theorem zero_fst : (0 : SemidirectJoinSemiring N).fst = false := rfl
@[simp] theorem zero_snd : (0 : SemidirectJoinSemiring N).snd = ⊥ := rfl
@[simp] theorem one_fst : (1 : SemidirectJoinSemiring N).fst = true := rfl
@[simp] theorem one_snd : (1 : SemidirectJoinSemiring N).snd = ⊥ := rfl
@[simp] theorem mul_fst (x y : SemidirectJoinSemiring N) : (x * y).fst = (x.fst && y.fst) := rfl
@[simp] theorem mul_snd (x y : SemidirectJoinSemiring N) :
    (x * y).snd = (if x.fst then y.snd else ⊥) ⊔ (if y.fst then x.snd else ⊥) := rfl

@[simp] theorem natCast_fst (n : ℕ) : (n : SemidirectJoinSemiring N).fst = decide (n ≠ 0) := by
  change (if n = 0 then (⟨false, ⊥⟩ : SemidirectJoinSemiring N) else ⟨true, ⊥⟩).fst = _
  by_cases hn : n = 0 <;> simp [hn]

@[simp] theorem natCast_snd (n : ℕ) : (n : SemidirectJoinSemiring N).snd = ⊥ := by
  change (if n = 0 then (⟨false, ⊥⟩ : SemidirectJoinSemiring N) else ⟨true, ⊥⟩).snd = _
  by_cases hn : n = 0 <;> simp [hn]

/-- `Fintype` instance on `SemidirectJoinSemiring N` for finite `N`. -/
instance instFintype [Fintype N] : Fintype (SemidirectJoinSemiring N) :=
  Fintype.ofEquiv (Bool × N)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.fst, x.snd), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- `SemidirectJoinSemiring N` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial (SemidirectJoinSemiring N) :=
  ⟨⟨0, 1, fun h ↦ by cases congrArg fst h⟩⟩

/-- `CommSemiring` structure on the idealization `SemidirectJoinSemiring N`. -/
instance instCommSemiring : CommSemiring (SemidirectJoinSemiring N) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [Bool.or_assoc, sup_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [Bool.or_comm, sup_comm]
  mul := (· * ·)
  left_distrib a b c := by
    ext <;> rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> rcases c with ⟨_ | _, _⟩ <;>
      simp [sup_left_comm, sup_comm]
  right_distrib a b c := by
    ext <;> rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> rcases c with ⟨_ | _, _⟩ <;>
      simp [sup_left_comm, sup_comm]
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by
    ext <;> rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> rcases c with ⟨_ | _, _⟩ <;>
      simp [sup_left_comm, sup_comm]
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow := npowRec
  mul_comm a b := by ext <;> simp [Bool.and_comm, sup_comm]
  natCast := NatCast.natCast
  natCast_zero := by ext <;> simp
  natCast_succ n := by rcases n with _ | n <;> ext <;> simp

/-- The principal downward $k$-ideal `{x | x.fst = false ∧ x.snd ≤ u}` in
`SemidirectJoinSemiring N` for `u : N`. -/
@[expose]
def downIdeal (u : N) : KIdeal (SemidirectJoinSemiring N) where
  toIdeal :=
    { carrier := {x | x.fst = false ∧ x.snd ≤ u}
      zero_mem' := ⟨rfl, bot_le⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], sup_le hx.2 hy.2⟩
      smul_mem' := fun c _ hx ↦
        ⟨by simp [hx.1], by rcases hc : c.fst with _ | _ <;> simp [hc, hx.1, hx.2]⟩ }
  isKIdeal' := fun _ _ hx hxy ↦ ⟨by simpa [hx.1] using hxy.1, le_sup_right.trans hxy.2⟩

@[simp]
theorem mem_downIdeal (u : N) (x : SemidirectJoinSemiring N) :
    x ∈ downIdeal u ↔ x.fst = false ∧ x.snd ≤ u :=
  Iff.rfl

end Bounded

end SemidirectJoinSemiring

/-- The `5`-element join-subsemilattice `{∅, {0}, {0, 1}, {1, 2}, {0, 1, 2}}` of
`Finset (Fin 3)` used to build `KIdealWitnessR1`. -/
@[ext]
structure WitnessJoinLattice1 where
  /-- Underlying subset of `Fin 3`. -/
  val : Finset (Fin 3)
  /-- Proof that `val` lies in `{∅, {0}, {0, 1}, {1, 2}, {0, 1, 2}}`. -/
  mem_carrier : val ∈ ({∅, {0}, {0, 1}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3)))
  deriving DecidableEq

namespace WitnessJoinLattice1

/-- `PartialOrder` on `WitnessJoinLattice1` given by subset inclusion. -/
instance instPartialOrder : PartialOrder WitnessJoinLattice1 where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h1 h2 := WitnessJoinLattice1.ext (Finset.Subset.antisymm h1 h2)

/-- Bottom element `⊥ = ∅` of `WitnessJoinLattice1`. -/
instance instOrderBot : OrderBot WitnessJoinLattice1 where
  bot := ⟨∅, by decide⟩
  bot_le _ := Finset.empty_subset _

/-- `SemilatticeSup` on `WitnessJoinLattice1` via set union. -/
instance instSemilatticeSup : SemilatticeSup WitnessJoinLattice1 where
  sup a b := ⟨a.val ∪ b.val, by
    have ha := a.mem_carrier
    have hb := b.mem_carrier
    generalize a.val = x at ha ⊢; generalize b.val = y at hb ⊢; revert x y ha hb; decide⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

@[simp] theorem le_iff_subset (a b : WitnessJoinLattice1) : a ≤ b ↔ a.val ⊆ b.val := Iff.rfl
@[simp] theorem bot_val : (⊥ : WitnessJoinLattice1).val = ∅ := rfl
@[simp] theorem sup_val (a b : WitnessJoinLattice1) : (a ⊔ b).val = a.val ∪ b.val := rfl

end WitnessJoinLattice1

/-- The `10`-element commutative semiring `R₁ = 𝔹 ⋉ N₁`
(`N₁ = {∅, {0}, {0, 1}, {1, 2}, {0, 1, 2}}`). -/
abbrev KIdealWitnessR1 : Type := SemidirectJoinSemiring WitnessJoinLattice1

private def n1Elem0 : WitnessJoinLattice1 := ⟨{0}, by decide⟩
private def n1Elem01 : WitnessJoinLattice1 := ⟨{0, 1}, by decide⟩
private def n1Elem12 : WitnessJoinLattice1 := ⟨{1, 2}, by decide⟩
private def n1Elem012 : WitnessJoinLattice1 := ⟨{0, 1, 2}, by decide⟩

private lemma n1_cases (u : WitnessJoinLattice1) :
    u = ⊥ ∨ u = n1Elem0 ∨ u = n1Elem01 ∨ u = n1Elem12 ∨ u = n1Elem012 := by
  have hu := u.mem_carrier
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h <;> simp [WitnessJoinLattice1.ext_iff, n1Elem0, n1Elem01,
    n1Elem12, n1Elem012, h]

private lemma n1_inf_le_bot {u : WitnessJoinLattice1} (h1 : u ≤ n1Elem01) (h2 : u ≤ n1Elem12) :
    u = ⊥ := by
  rcases n1_cases u with h | h | h | h | h
  · exact h
  all_goals exfalso; rw [h, WitnessJoinLattice1.le_iff_subset] at h1 h2; revert h1 h2; decide

/-- The $k$-ideal lattice `KIdeal KIdealWitnessR1` is not modular. -/
theorem not_isModularLattice_kIdeal_R1 : ¬ IsModularLattice (KIdeal KIdealWitnessR1) := by
  intro hmod
  let A : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem0
  let B : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem01
  let C : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem12
  have hAB : A ≤ B := fun x hx ↦ ⟨hx.1, hx.2.trans (by decide : n1Elem0.val ⊆ n1Elem01.val)⟩
  have hBC : B ⊓ C = ⊥ := le_bot_iff.mp fun x ⟨⟨hf, h1⟩, ⟨_, h2⟩⟩ ↦
    SemidirectJoinSemiring.ext hf (n1_inf_le_bot h1 h2)
  have heq : (A ⊔ C) ⊓ B = A := by
    have h := sup_inf_assoc_of_le C hAB
    rwa [inf_comm C B, hBC, sup_bot_eq] at h
  let p : KIdealWitnessR1 := ⟨false, n1Elem01⟩
  have hpAC : p ∈ A ⊔ C := by
    rw [← KIdeal.mem_toIdeal, KIdeal.toIdeal_sup, mem_kClosure_iff]
    have h0 : (⟨false, n1Elem0⟩ : KIdealWitnessR1) ∈ A.toIdeal ⊔ C.toIdeal :=
      Submodule.mem_sup_left ⟨rfl, le_rfl⟩
    have h12 : (⟨false, n1Elem12⟩ : KIdealWitnessR1) ∈ A.toIdeal ⊔ C.toIdeal :=
      Submodule.mem_sup_right ⟨rfl, le_rfl⟩
    have h012 : (⟨false, n1Elem0⟩ : KIdealWitnessR1) + ⟨false, n1Elem12⟩ = ⟨false, n1Elem012⟩ :=
      SemidirectJoinSemiring.ext rfl (WitnessJoinLattice1.ext (by decide))
    have hp012 : p + ⟨false, n1Elem012⟩ = ⟨false, n1Elem012⟩ :=
      SemidirectJoinSemiring.ext rfl (WitnessJoinLattice1.ext (by decide))
    refine ⟨⟨false, n1Elem012⟩, h012 ▸ Submodule.add_mem _ h0 h12, ?_⟩
    rw [hp012, ← h012]
    exact Submodule.add_mem _ h0 h12
  have hpA : p ∈ A := heq ▸ ⟨hpAC, ⟨rfl, le_rfl⟩⟩
  have hp0 : p.snd ≤ n1Elem0 := hpA.2
  rw [WitnessJoinLattice1.le_iff_subset] at hp0
  exact absurd hp0 (by decide)

/-- The $k$-ideal lattice `KIdeal KIdealWitnessR1` is not distributive. -/
theorem not_distrib_kIdeal_R1 :
    ¬ ∀ A B C : KIdeal KIdealWitnessR1, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
  intro hdist
  apply not_isModularLattice_kIdeal_R1
  refine ⟨fun {a} b {c} hac ↦ ?_⟩
  have h := hdist a b c
  rw [sup_eq_right.mpr hac] at h
  exact h.ge

/-- In `KIdeal KIdealWitnessR1`, there exists a $k$-irreducible ideal `A` that is not
$k$-strongly irreducible. -/
theorem exists_kIrreducible_not_kStronglyIrreducible_R1 :
    ∃ A : KIdeal KIdealWitnessR1,
      A ≠ ⊤ ∧ (∀ X Y : KIdeal KIdealWitnessR1, A = X ⊓ Y → A = X ∨ A = Y) ∧
        ∃ B C : KIdeal KIdealWitnessR1, B ⊓ C ≤ A ∧ ¬ B ≤ A ∧ ¬ C ≤ A := by
  let A : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem0
  let B : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem01
  let C : KIdeal KIdealWitnessR1 := SemidirectJoinSemiring.downIdeal n1Elem12
  let p : KIdealWitnessR1 := ⟨false, n1Elem01⟩
  have hp_mem : ∀ J : KIdeal KIdealWitnessR1, A < J → p ∈ J := by
    intro J hAJ
    obtain ⟨x, hxJ, hxA⟩ : ∃ x ∈ J, x ∉ A := by
      by_contra hall; push Not at hall; exact hAJ.ne (le_antisymm hAJ.le hall)
    rcases hx_fst : x.fst with _ | _
    · rcases n1_cases x.snd with h | h | h | h | h
      · exact False.elim (hxA ⟨hx_fst, by simp [h]⟩)
      · exact False.elim (hxA ⟨hx_fst, by simp [h]⟩)
      · have hxp : x = p := SemidirectJoinSemiring.ext hx_fst h
        exact hxp ▸ hxJ
      · have h0 : (⟨false, n1Elem0⟩ : KIdealWitnessR1) ∈ J := hAJ.le ⟨rfl, le_rfl⟩
        have hsum012 : (⟨false, n1Elem0⟩ : KIdealWitnessR1) + x = ⟨false, n1Elem012⟩ := by
          refine SemidirectJoinSemiring.ext (by simp [hx_fst]) (WitnessJoinLattice1.ext ?_)
          simp only [SemidirectJoinSemiring.add_snd, WitnessJoinLattice1.sup_val]
          rw [h]
          decide
        have h012 : (⟨false, n1Elem012⟩ : KIdealWitnessR1) ∈ J := hsum012 ▸ J.add_mem h0 hxJ
        have hsump : p + ⟨false, n1Elem012⟩ = ⟨false, n1Elem012⟩ :=
          SemidirectJoinSemiring.ext rfl (WitnessJoinLattice1.ext (by decide))
        exact J.mem_of_add_mem_right h012 (by rwa [hsump])
      · have hsump : p + x = x :=
          SemidirectJoinSemiring.ext (by simp [p, hx_fst])
            (WitnessJoinLattice1.ext (by simp [h, p, n1Elem01, n1Elem012]))
        exact J.mem_of_add_mem_right hxJ (by rwa [hsump])
    · have hmul : p * x = p := by ext <;> simp [hx_fst, p]
      exact hmul ▸ J.mul_mem_left p hxJ
  refine ⟨A, fun htop ↦ absurd (htop ▸ KIdeal.mem_top 1).1 (by decide), ?_, B, C, ?_, ?_, ?_⟩
  · intro X Y hXY
    by_contra hne; push Not at hne
    have hpA : p ∈ A := hXY ▸ ⟨hp_mem X (lt_of_le_of_ne (hXY ▸ inf_le_left) hne.1),
      hp_mem Y (lt_of_le_of_ne (hXY ▸ inf_le_right) hne.2)⟩
    have hp0 : p.snd ≤ n1Elem0 := hpA.2
    rw [WitnessJoinLattice1.le_iff_subset] at hp0
    exact absurd hp0 (by decide)
  · intro x ⟨⟨hf, h1⟩, ⟨_, h2⟩⟩
    exact ⟨hf, (n1_inf_le_bot h1 h2) ▸ bot_le⟩
  · intro hBA
    have hpB : p ∈ B := ⟨rfl, le_rfl⟩
    have hp0 : p.snd ≤ n1Elem0 := (hBA hpB).2
    rw [WitnessJoinLattice1.le_iff_subset] at hp0
    exact absurd hp0 (by decide)
  · intro hCA
    have hqC : (⟨false, n1Elem12⟩ : KIdealWitnessR1) ∈ C := ⟨rfl, le_rfl⟩
    have hq0 : n1Elem12 ≤ n1Elem0 := (hCA hqC).2
    rw [WitnessJoinLattice1.le_iff_subset] at hq0
    exact absurd hq0 (by decide)

/-- The `5`-element join-subsemilattice `{∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}` of
`Finset (Fin 3)` used to build `KIdealWitnessR2`. -/
@[ext]
structure WitnessJoinLattice2 where
  /-- Underlying subset of `Fin 3`. -/
  val : Finset (Fin 3)
  /-- Proof that `val` lies in `{∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}`. -/
  mem_carrier : val ∈ ({∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}} : Finset (Finset (Fin 3)))
  deriving DecidableEq

namespace WitnessJoinLattice2

/-- `PartialOrder` on `WitnessJoinLattice2` given by subset inclusion. -/
instance instPartialOrder : PartialOrder WitnessJoinLattice2 where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h1 h2 := WitnessJoinLattice2.ext (Finset.Subset.antisymm h1 h2)

/-- Bottom element `⊥ = ∅` of `WitnessJoinLattice2`. -/
instance instOrderBot : OrderBot WitnessJoinLattice2 where
  bot := ⟨∅, by decide⟩
  bot_le _ := Finset.empty_subset _

/-- `SemilatticeSup` on `WitnessJoinLattice2` via set union. -/
instance instSemilatticeSup : SemilatticeSup WitnessJoinLattice2 where
  sup a b := ⟨a.val ∪ b.val, by
    have ha := a.mem_carrier
    have hb := b.mem_carrier
    generalize a.val = x at ha ⊢; generalize b.val = y at hb ⊢; revert x y ha hb; decide⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ := Finset.union_subset

@[simp] theorem le_iff_subset (a b : WitnessJoinLattice2) : a ≤ b ↔ a.val ⊆ b.val := Iff.rfl
@[simp] theorem bot_val : (⊥ : WitnessJoinLattice2).val = ∅ := rfl
@[simp] theorem sup_val (a b : WitnessJoinLattice2) : (a ⊔ b).val = a.val ∪ b.val := rfl

end WitnessJoinLattice2

/-- The `10`-element commutative semiring `R₂ = 𝔹 ⋉ N₂`
(`N₂ = {∅, {0}, {0, 1}, {0, 2}, {0, 1, 2}}`). -/
abbrev KIdealWitnessR2 : Type := SemidirectJoinSemiring WitnessJoinLattice2

private def n2Elem0 : WitnessJoinLattice2 := ⟨{0}, by decide⟩
private def n2Elem01 : WitnessJoinLattice2 := ⟨{0, 1}, by decide⟩
private def n2Elem02 : WitnessJoinLattice2 := ⟨{0, 2}, by decide⟩
private def n2Elem012 : WitnessJoinLattice2 := ⟨{0, 1, 2}, by decide⟩

private lemma n2_cases (u : WitnessJoinLattice2) :
    u = ⊥ ∨ u = n2Elem0 ∨ u = n2Elem01 ∨ u = n2Elem02 ∨ u = n2Elem012 := by
  have hu := u.mem_carrier
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h <;> simp [WitnessJoinLattice2.ext_iff, n2Elem0, n2Elem01,
    n2Elem02, n2Elem012, h]

private def r2TwoElemIdeal (u : WitnessJoinLattice2) : _root_.Ideal KIdealWitnessR2 where
  carrier := {x | x.fst = false ∧ (x.snd = ⊥ ∨ x.snd = u)}
  zero_mem' := ⟨rfl, Or.inl rfl⟩
  add_mem' := by
    rintro x y ⟨hx1, hx2 | hx2⟩ ⟨hy1, hy2 | hy2⟩ <;>
      refine ⟨by simp [hx1, hy1], ?_⟩ <;> simp [hx2, hy2]
  smul_mem' := by
    rintro c x ⟨hx1, hx2 | hx2⟩ <;> refine ⟨by simp [hx1], ?_⟩
    · left; rcases hc : c.fst with _ | _ <;> simp [hc, hx1, hx2]
    · rcases hc : c.fst with _ | _
      · exact Or.inl (by simp [hc, hx1])
      · exact Or.inr (by simp [hc, hx1, hx2])

/-- In `KIdealWitnessR2`, `kClosure` does not commute with binary intersection: there exist
principal ideals `I, J` with `kClosure (I ⊓ J) < kClosure I ⊓ kClosure J`. -/
theorem kClosure_inf_lt_inf_kClosure_R2 :
    ∃ I J : _root_.Ideal KIdealWitnessR2,
      I ≠ ⊥ ∧ J ≠ ⊥ ∧ I ⊓ J = ⊥ ∧ kClosure (I ⊓ J) < kClosure I ⊓ kClosure J := by
  let a : KIdealWitnessR2 := ⟨false, n2Elem01⟩
  let b : KIdealWitnessR2 := ⟨false, n2Elem02⟩
  let I : _root_.Ideal KIdealWitnessR2 := _root_.Ideal.span {a}
  let J : _root_.Ideal KIdealWitnessR2 := _root_.Ideal.span {b}
  have hIJ : I ⊓ J = ⊥ := by
    refine le_bot_iff.mp fun x ⟨hxI, hxJ⟩ ↦ ?_
    have hI : I ≤ r2TwoElemIdeal n2Elem01 := _root_.Ideal.span_le.mpr (by
      rintro _ rfl; exact ⟨rfl, Or.inr rfl⟩)
    have hJ : J ≤ r2TwoElemIdeal n2Elem02 := _root_.Ideal.span_le.mpr (by
      rintro _ rfl; exact ⟨rfl, Or.inr rfl⟩)
    obtain ⟨hf, h1 | h1⟩ := hI hxI
    · exact SemidirectJoinSemiring.ext hf h1
    · obtain ⟨_, h2 | h2⟩ := hJ hxJ
      · exact SemidirectJoinSemiring.ext hf h2
      · exact False.elim (absurd (congrArg WitnessJoinLattice2.val (h1.symm.trans h2)) (by decide))
  refine ⟨I, J, ?_, ?_, hIJ, ?_⟩
  · intro hbot
    have ha : a ∈ (⊥ : _root_.Ideal KIdealWitnessR2) :=
      hbot ▸ _root_.Ideal.subset_span (Set.mem_singleton a)
    exact absurd (congrArg SemidirectJoinSemiring.snd ha) (by decide)
  · intro hbot
    have hb : b ∈ (⊥ : _root_.Ideal KIdealWitnessR2) :=
      hbot ▸ _root_.Ideal.subset_span (Set.mem_singleton b)
    exact absurd (congrArg SemidirectJoinSemiring.snd hb) (by decide)
  · rw [hIJ, kClosure_bot]
    refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    let c : KIdealWitnessR2 := ⟨false, n2Elem0⟩
    have hcI : c ∈ kClosure I := ⟨a, _root_.Ideal.subset_span (Set.mem_singleton a), by
      have hsum : c + a = a := SemidirectJoinSemiring.ext rfl (WitnessJoinLattice2.ext (by decide))
      exact hsum ▸ _root_.Ideal.subset_span (Set.mem_singleton a)⟩
    have hcJ : c ∈ kClosure J := ⟨b, _root_.Ideal.subset_span (Set.mem_singleton b), by
      have hsum : c + b = b := SemidirectJoinSemiring.ext rfl (WitnessJoinLattice2.ext (by decide))
      exact hsum ▸ _root_.Ideal.subset_span (Set.mem_singleton b)⟩
    have hc0 : c ∈ (⊥ : _root_.Ideal KIdealWitnessR2) := hbot ▸ ⟨hcI, hcJ⟩
    exact absurd (congrArg SemidirectJoinSemiring.snd hc0) (by decide)

/-- In `KIdealWitnessR2`, the zero ideal `(⊥ : KIdeal KIdealWitnessR2)` is $k$-strongly
irreducible. -/
theorem bot_kStronglyIrreducible_R2 :
    (⊥ : KIdeal KIdealWitnessR2) ≠ ⊤ ∧
      ∀ X Y : KIdeal KIdealWitnessR2, X ⊓ Y ≤ ⊥ → X ≤ ⊥ ∨ Y ≤ ⊥ := by
  let c : KIdealWitnessR2 := ⟨false, n2Elem0⟩
  have hc_mem : ∀ K : KIdeal KIdealWitnessR2, ¬ K ≤ ⊥ → c ∈ K := by
    intro K hK
    obtain ⟨x, hxK, hx0⟩ : ∃ x ∈ K, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hK fun y hy ↦ KIdeal.mem_bot.mpr (hall y hy)
    rcases hf : x.fst with _ | _
    · have hsnd : x.snd ≠ ⊥ := fun hs ↦ hx0 (SemidirectJoinSemiring.ext hf hs)
      have hsum : c + x = x := by
        rcases n2_cases x.snd with h | h | h | h | h
        · exact False.elim (hsnd h)
        all_goals
          exact SemidirectJoinSemiring.ext (by simp [c, hf])
            (WitnessJoinLattice2.ext (by simp [h, c, n2Elem0, n2Elem01, n2Elem02, n2Elem012]))
      exact K.mem_of_add_mem_right hxK (by rwa [hsum])
    · have hmul : c * x = c := by ext <;> simp [hf, c]
      exact hmul ▸ K.mul_mem_left c hxK
  refine ⟨fun hbot ↦ absurd (congrArg SemidirectJoinSemiring.fst
      (hbot ▸ KIdeal.mem_top 1)) (by decide), fun X Y hXY ↦ ?_⟩
  by_cases hX : X ≤ ⊥
  · exact Or.inl hX
  · by_cases hY : Y ≤ ⊥
    · exact Or.inr hY
    · exact False.elim (absurd (congrArg SemidirectJoinSemiring.snd
        (hXY ⟨hc_mem X hX, hc_mem Y hY⟩)) (by decide))

/-! ### 2. Truncated Natural-Number Semirings $T_n$ and $T_6$ -/

/-- The truncated natural-number commutative semiring $T_n = \{0, \dots, n\}$ with addition
`min (a + b) n` and multiplication `min (a * b) n`. -/
@[ext]
structure TruncatedNatSemiring (n : ℕ) where
  /-- Underlying element of `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq

namespace TruncatedNatSemiring

section Operations

variable {n : ℕ}

/-- Zero element `0` of `TruncatedNatSemiring n`. -/
instance instZero : Zero (TruncatedNatSemiring n) := ⟨⟨⟨0, Nat.zero_lt_succ n⟩⟩⟩
/-- Multiplicative unit `min 1 n` of `TruncatedNatSemiring n`. -/
instance instOne : One (TruncatedNatSemiring n) :=
  ⟨⟨⟨min 1 n, Nat.lt_succ_of_le (Nat.min_le_right 1 n)⟩⟩⟩
/-- Truncated addition `min (a + b) n` on `TruncatedNatSemiring n`. -/
instance instAdd : Add (TruncatedNatSemiring n) :=
  ⟨fun a b ↦ ⟨⟨min (a.val.val + b.val.val) n, Nat.lt_succ_of_le (Nat.min_le_right _ n)⟩⟩⟩
/-- Truncated multiplication `min (a * b) n` on `TruncatedNatSemiring n`. -/
instance instMul : Mul (TruncatedNatSemiring n) :=
  ⟨fun a b ↦ ⟨⟨min (a.val.val * b.val.val) n, Nat.lt_succ_of_le (Nat.min_le_right _ n)⟩⟩⟩
/-- Natural number cast `min k n` into `TruncatedNatSemiring n`. -/
instance instNatCast : NatCast (TruncatedNatSemiring n) :=
  ⟨fun k ↦ ⟨⟨min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩⟩⟩

@[simp] theorem zero_val : ((0 : TruncatedNatSemiring n).val : ℕ) = 0 := rfl
@[simp] theorem one_val : ((1 : TruncatedNatSemiring n).val : ℕ) = min 1 n := rfl
@[simp] theorem add_val (a b : TruncatedNatSemiring n) :
    ((a + b).val : ℕ) = min (a.val.val + b.val.val) n := rfl
@[simp] theorem mul_val (a b : TruncatedNatSemiring n) :
    ((a * b).val : ℕ) = min (a.val.val * b.val.val) n := rfl
@[simp] theorem natCast_val (k : ℕ) : ((k : TruncatedNatSemiring n).val : ℕ) = min k n := rfl

/-- Injectivity of the underlying natural number `(·.val : ℕ)` on `TruncatedNatSemiring n`. -/
theorem val_inj {a b : TruncatedNatSemiring n} (h : (a.val : ℕ) = (b.val : ℕ)) : a = b :=
  TruncatedNatSemiring.ext (Fin.ext h)

private lemma mul_min_eq_min_mul (a b n : ℕ) (ha : 1 ≤ a) :
    min (a * min b n) n = min (a * b) n := by
  by_cases hb : b ≤ n
  · simp [hb]
  · have hnb : n < b := Nat.lt_of_not_le hb
    have han : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    have hab : n ≤ a * b := han.trans (Nat.mul_le_mul_left a hnb.le)
    simp [hnb.le, han, hab]

/-- `Fintype` instance on `TruncatedNatSemiring n`. -/
instance instFintype : Fintype (TruncatedNatSemiring n) :=
  Fintype.ofEquiv (Fin (n + 1)) ⟨fun x ↦ ⟨x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- `TruncatedNatSemiring n` is nontrivial whenever `n ≠ 0`. -/
instance instNontrivial [NeZero n] : Nontrivial (TruncatedNatSemiring n) :=
  ⟨⟨0, 1, fun h ↦ by
    have h01 := congrArg (fun x : TruncatedNatSemiring n ↦ (x.val : ℕ)) h
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    change (0 : ℕ) = min 1 n at h01
    omega⟩⟩

/-- `CommSemiring` structure on `TruncatedNatSemiring n`. -/
instance instCommSemiring : CommSemiring (TruncatedNatSemiring n) where
  add := (· + ·)
  add_assoc a b c := val_inj (by simp only [add_val]; omega)
  zero := 0
  zero_add a := val_inj (by have := a.val.isLt; simp only [add_val, zero_val]; omega)
  add_zero a := val_inj (by have := a.val.isLt; simp only [add_val, zero_val]; omega)
  nsmul := nsmulRec
  add_comm a b := val_inj (by simp only [add_val]; omega)
  mul := (· * ·)
  left_distrib a b c := val_inj (by
    simp only [mul_val, add_val]
    rcases Nat.eq_zero_or_pos (a.val : ℕ) with ha0 | hapos
    · simp [ha0]
    · rw [mul_min_eq_min_mul _ _ _ hapos]
      by_cases h1 : (a.val : ℕ) * (b.val : ℕ) ≤ n <;>
        by_cases h2 : (a.val : ℕ) * (c.val : ℕ) ≤ n <;> simp [h1, h2, Nat.mul_add] <;> omega)
  right_distrib a b c := val_inj (by
    simp only [mul_val, add_val]
    rcases Nat.eq_zero_or_pos (c.val : ℕ) with hc0 | hcpos
    · simp [hc0]
    · simp only [mul_comm _ (c.val : ℕ)]
      rw [mul_min_eq_min_mul _ _ _ hcpos]
      by_cases h1 : (c.val : ℕ) * (a.val : ℕ) ≤ n <;>
        by_cases h2 : (c.val : ℕ) * (b.val : ℕ) ≤ n <;> simp [h1, h2, Nat.mul_add] <;> omega)
  zero_mul a := val_inj (by simp)
  mul_zero a := val_inj (by simp)
  mul_assoc a b c := val_inj (by
    simp only [mul_val]
    rcases Nat.eq_zero_or_pos (a.val : ℕ) with ha0 | hapos
    · simp [ha0]
    · rcases Nat.eq_zero_or_pos (c.val : ℕ) with hc0 | hcpos
      · simp [hc0]
      · rw [mul_comm (min ((a.val : ℕ) * (b.val : ℕ)) n) (c.val : ℕ),
          mul_min_eq_min_mul _ _ _ hcpos, mul_min_eq_min_mul _ _ _ hapos]
        simp [mul_left_comm, mul_comm])
  one := 1
  one_mul a := val_inj (by
    have ha := Nat.le_of_lt_succ a.val.isLt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [mul_val, one_val]; omega
    · have h1n : min 1 n = 1 := min_eq_left hn
      simp only [mul_val, one_val, h1n, one_mul, min_eq_left ha])
  mul_one a := val_inj (by
    have ha := Nat.le_of_lt_succ a.val.isLt
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [mul_val, one_val]; omega
    · have h1n : min 1 n = 1 := min_eq_left hn
      simp only [mul_val, one_val, h1n, mul_one, min_eq_left ha])
  npow := npowRec
  mul_comm a b := val_inj (by simp only [mul_val, mul_comm])
  natCast := NatCast.natCast
  natCast_zero := val_inj (by simp)
  natCast_succ k := val_inj (by simp only [natCast_val, add_val, one_val]; omega)

end Operations

end TruncatedNatSemiring

/-- Every $k$-ideal of `TruncatedNatSemiring n` is either `⊥` or `⊤`. -/
theorem eq_bot_or_top_kIdeal_truncatedNat {n : ℕ} (I : KIdeal (TruncatedNatSemiring n)) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (le_antisymm (fun y hy ↦ KIdeal.mem_bot.mpr (hall y hy)) bot_le)
    have ha_pos : 1 ≤ (a.val : ℕ) := by
      have ha0' : (a.val : ℕ) ≠ 0 := fun h ↦ ha0 (TruncatedNatSemiring.val_inj h)
      omega
    let topEl : TruncatedNatSemiring n := ⟨⟨n, Nat.lt_succ_self n⟩⟩
    have hmul : topEl * a = topEl := TruncatedNatSemiring.val_inj
      (min_eq_right (Nat.le_mul_of_pos_right n ha_pos))
    have htopEl : topEl ∈ I := hmul ▸ I.mul_mem_left topEl haI
    have hsum : x + topEl = topEl :=
      TruncatedNatSemiring.val_inj (min_eq_right (Nat.le_add_left n _))
    exact I.mem_of_add_mem_right htopEl (by rwa [hsum])

/-- `KIdeal (TruncatedNatSemiring n)` is totally ordered. -/
theorem truncatedNat_kIdeal_le_total (n : ℕ) (I J : KIdeal (TruncatedNatSemiring n)) :
    I ≤ J ∨ J ≤ I := by
  rcases eq_bot_or_top_kIdeal_truncatedNat I with rfl | rfl
  · exact Or.inl bot_le
  · exact Or.inr le_top

/-- `KIdeal (TruncatedNatSemiring n)` forms a distributive lattice. -/
@[expose, instance_reducible]
def truncatedNatKIdealDistribLattice (n : ℕ) :
    DistribLattice (KIdeal (TruncatedNatSemiring n)) where
  __ := KIdeal.instCompleteLattice.toLattice
  le_sup_inf I J K := by
    rcases eq_bot_or_top_kIdeal_truncatedNat I with rfl | rfl <;> simp

/-- Every $k$-ideal of `TruncatedNatSemiring 6` is either `⊥` or `⊤`. -/
theorem eq_bot_or_top_kIdeal_T6 (I : KIdeal (TruncatedNatSemiring 6)) :
    I = ⊥ ∨ I = ⊤ :=
  eq_bot_or_top_kIdeal_truncatedNat I

private def t6IdealOf (S : Finset ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, min (a + b) 6 ∈ S)
    (hmul : ∀ c : Fin 7, ∀ x ∈ S, min (c.val * x) 6 ∈ S) :
    _root_.Ideal (TruncatedNatSemiring 6) where
  carrier := {x | (x.val : ℕ) ∈ S}
  zero_mem' := h0
  add_mem' ha hb := hadd _ ha _ hb
  smul_mem' {c x} hx := hmul c.val x.val hx

private def t6IdealA : _root_.Ideal (TruncatedNatSemiring 6) :=
  t6IdealOf {0, 3, 6} (by decide) (by decide) (by decide)
private def t6IdealB : _root_.Ideal (TruncatedNatSemiring 6) :=
  t6IdealOf {0, 3, 5, 6} (by decide) (by decide) (by decide)
private def t6IdealC : _root_.Ideal (TruncatedNatSemiring 6) :=
  t6IdealOf {0, 2, 4, 6} (by decide) (by decide) (by decide)

private lemma t6_witness_mem_and_not_mem :
    t6IdealA ≤ t6IdealB ∧
      (5 : TruncatedNatSemiring 6) ∈ t6IdealB ⊓ (t6IdealA ⊔ t6IdealC) ∧
      (5 : TruncatedNatSemiring 6) ∉ t6IdealA ⊔ (t6IdealB ⊓ t6IdealC) := by
  have hAB : t6IdealA ≤ t6IdealB := fun ⟨v⟩ hx ↦
    (by decide : ∀ y : Fin 7, y.val ∈ ({0, 3, 6} : Finset ℕ) →
      y.val ∈ ({0, 3, 5, 6} : Finset ℕ)) v hx
  have hBC_le : t6IdealB ⊓ t6IdealC ≤ t6IdealA := fun ⟨v⟩ ⟨hxB, hxC⟩ ↦
    (by decide : ∀ y : Fin 7, y.val ∈ ({0, 3, 5, 6} : Finset ℕ) →
      y.val ∈ ({0, 2, 4, 6} : Finset ℕ) → y.val ∈ ({0, 3, 6} : Finset ℕ)) v hxB hxC
  have h5_left : (5 : TruncatedNatSemiring 6) ∈ t6IdealB ⊓ (t6IdealA ⊔ t6IdealC) :=
    ⟨by change ((5 : TruncatedNatSemiring 6).val : ℕ) ∈ ({0, 3, 5, 6} : Finset ℕ); decide,
     (by decide : (3 : TruncatedNatSemiring 6) + 2 = 5) ▸ Submodule.add_mem _
       (Submodule.mem_sup_left (by
         change ((3 : TruncatedNatSemiring 6).val : ℕ) ∈ ({0, 3, 6} : Finset ℕ); decide))
       (Submodule.mem_sup_right (by
         change ((2 : TruncatedNatSemiring 6).val : ℕ) ∈ ({0, 2, 4, 6} : Finset ℕ); decide))⟩
  have h5_not_right : (5 : TruncatedNatSemiring 6) ∉ t6IdealA ⊔ (t6IdealB ⊓ t6IdealC) := by
    rw [sup_eq_left.mpr hBC_le]
    change ((5 : TruncatedNatSemiring 6).val : ℕ) ∉ ({0, 3, 6} : Finset ℕ); decide
  exact ⟨hAB, h5_left, h5_not_right⟩

/-- The ordinary ideal lattice `_root_.Ideal (TruncatedNatSemiring 6)` is not modular. -/
theorem not_isModularLattice_ideal_T6 :
    ¬ IsModularLattice (_root_.Ideal (TruncatedNatSemiring 6)) := by
  intro hmod
  obtain ⟨hAB, h5_left, h5_not_right⟩ := t6_witness_mem_and_not_mem
  have heq := sup_inf_assoc_of_le t6IdealC hAB
  rw [inf_comm (t6IdealA ⊔ t6IdealC) t6IdealB, inf_comm t6IdealC t6IdealB] at heq
  exact h5_not_right (heq ▸ h5_left)

/-- The ordinary ideal lattice `_root_.Ideal (TruncatedNatSemiring 6)` is not distributive. -/
theorem not_isDistribLattice_ideal_T6 :
    ¬ ∀ A B C : _root_.Ideal (TruncatedNatSemiring 6), A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  intro hdist
  obtain ⟨hAB, h5_left, h5_not_right⟩ := t6_witness_mem_and_not_mem
  have h := hdist t6IdealB t6IdealA t6IdealC
  rw [inf_eq_right.mpr hAB] at h
  exact h5_not_right (h ▸ h5_left)

/-! ### 3. Natural Numbers $\mathbb{N}$: Distributive $k$-Ideal Lattice vs. Non-Modular Ideals -/

/-- Every principal ideal `_root_.Ideal.span {n}` of `ℕ` is a $k$-ideal. -/
theorem nat_isKIdeal_span_singleton (n : ℕ) : IsKIdeal (_root_.Ideal.span {n}) := by
  intro x y hx hxy
  rw [_root_.Ideal.mem_span_singleton] at hx hxy ⊢
  exact (Nat.dvd_add_right hx).mp hxy

/-- The bundled principal $k$-ideal `nℕ` in `KIdeal ℕ`. -/
@[expose]
def natSpanKIdeal (n : ℕ) : KIdeal ℕ :=
  ⟨_root_.Ideal.span {n}, nat_isKIdeal_span_singleton n⟩

@[simp]
theorem toIdeal_natSpanKIdeal (n : ℕ) : (natSpanKIdeal n).toIdeal = _root_.Ideal.span {n} :=
  rfl

@[simp, grind =]
theorem mem_natSpanKIdeal {n x : ℕ} : x ∈ natSpanKIdeal n ↔ n ∣ x :=
  _root_.Ideal.mem_span_singleton

@[simp] theorem natSpanKIdeal_zero : natSpanKIdeal 0 = ⊥ := KIdeal.toIdeal_injective (by simp)
@[simp] theorem natSpanKIdeal_one : natSpanKIdeal 1 = ⊤ := KIdeal.toIdeal_injective (by simp)

@[simp]
theorem natSpanKIdeal_le_iff {a b : ℕ} : natSpanKIdeal a ≤ natSpanKIdeal b ↔ b ∣ a :=
  ⟨fun h ↦ mem_natSpanKIdeal.mp (h (mem_natSpanKIdeal.mpr dvd_rfl)),
    fun h _ hx ↦ mem_natSpanKIdeal.mpr (h.trans (mem_natSpanKIdeal.mp hx))⟩

/-- Every $k$-ideal of `ℕ` is of the form `natSpanKIdeal n` for some `n : ℕ`. -/
theorem nat_kIdeal_eq_span (I : KIdeal ℕ) : ∃ n : ℕ, I = natSpanKIdeal n := by
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, by simp [hI]⟩
  · have hex : ∃ m : ℕ, m ∈ I ∧ m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (le_antisymm (fun x hx ↦ KIdeal.mem_bot.mpr (hall x hx)) bot_le)
    let n : ℕ := Nat.find hex
    have hnI : n ∈ I := (Nat.find_spec hex).1
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.find_spec hex).2
    refine ⟨n, KIdeal.ext fun x ↦ ⟨fun hxI ↦ ?_, fun hxn ↦ ?_⟩⟩
    · have hmod_in : x % n ∈ I := by
        have hmul : (x / n) * n ∈ I := I.mul_mem_left (x / n) hnI
        have hdiv : (x / n) * n + x % n = x := by rw [mul_comm]; exact Nat.div_add_mod x n
        exact I.mem_of_add_mem_left hmul (hdiv.symm ▸ hxI)
      have hmod_zero : x % n = 0 := by
        by_contra hne
        exact Nat.find_min hex (Nat.mod_lt x hn_pos) ⟨hmod_in, hne⟩
      exact mem_natSpanKIdeal.mpr (Nat.dvd_of_mod_eq_zero hmod_zero)
    · obtain ⟨k, rfl⟩ := mem_natSpanKIdeal.mp hxn
      rw [mul_comm]
      exact I.mul_mem_left k hnI

/-- Meet in `KIdeal ℕ` corresponds to `Nat.lcm`. -/
theorem nat_kIdeal_inf_span (a b : ℕ) :
    natSpanKIdeal a ⊓ natSpanKIdeal b = natSpanKIdeal (Nat.lcm a b) := by
  ext x; simp [Nat.lcm_dvd_iff]

/-- Join in `KIdeal ℕ` corresponds to `Nat.gcd`. -/
theorem nat_kIdeal_sup_span (a b : ℕ) :
    natSpanKIdeal a ⊔ natSpanKIdeal b = natSpanKIdeal (Nat.gcd a b) := by
  obtain ⟨d, hd⟩ := nat_kIdeal_eq_span (natSpanKIdeal a ⊔ natSpanKIdeal b)
  rw [hd]
  have hd_gcd : d ∣ Nat.gcd a b := Nat.dvd_gcd
    (natSpanKIdeal_le_iff.mp (hd ▸ le_sup_left))
    (natSpanKIdeal_le_iff.mp (hd ▸ le_sup_right))
  have hgcd_d : Nat.gcd a b ∣ d := natSpanKIdeal_le_iff.mp (hd ▸ sup_le
    (natSpanKIdeal_le_iff.mpr (Nat.gcd_dvd_left a b))
    (natSpanKIdeal_le_iff.mpr (Nat.gcd_dvd_right a b)))
  exact congrArg natSpanKIdeal (Nat.dvd_antisymm hd_gcd hgcd_d)

/-- Distributivity of `Nat.gcd` over `Nat.lcm`. -/
theorem nat_gcd_lcm (a b c : ℕ) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_left a c)]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_left a b)]
  have ha1 : ∀ k, Nat.gcd a k ≠ 0 := fun k h ↦ ha (Nat.gcd_eq_zero_iff.mp h).1
  apply Nat.factorization_inj (ha1 _) (Nat.lcm_ne_zero (ha1 b) (ha1 c))
  rw [Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc), Nat.factorization_lcm hb hc,
    Nat.factorization_lcm (ha1 b) (ha1 c), Nat.factorization_gcd ha hb,
    Nat.factorization_gcd ha hc]
  ext p
  simp [inf_sup_left]

/-- Distributivity of joins over meets in `KIdeal ℕ`. -/
theorem nat_kIdeal_isDistribLattice :
    ∀ A B C : KIdeal ℕ, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
  intro A B C
  obtain ⟨a, rfl⟩ := nat_kIdeal_eq_span A
  obtain ⟨b, rfl⟩ := nat_kIdeal_eq_span B
  obtain ⟨c, rfl⟩ := nat_kIdeal_eq_span C
  simp only [nat_kIdeal_inf_span, nat_kIdeal_sup_span, nat_gcd_lcm]

/-- `KIdeal ℕ` forms a `DistribLattice`. -/
@[expose, instance_reducible]
def natKIdealDistribLattice : DistribLattice (KIdeal ℕ) where
  __ := KIdeal.instCompleteLattice.toLattice
  le_sup_inf A B C := (nat_kIdeal_isDistribLattice A B C).ge

private def natTwoStepIdeal (a b : ℕ) (h1 : b ≤ a + a) : _root_.Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ n = a ∨ b ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hxa | hx) (rfl | hya | hy)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [hya]))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by simp [hxa]))
    · exact Or.inr (Or.inr (by rw [hxa, hya]; exact h1))
    all_goals exact Or.inr (Or.inr (by omega))
  smul_mem' := by
    rintro c x (rfl | hxa | hx)
    · exact Or.inl (mul_zero c)
    · rcases c with _ | _ | c
      · exact Or.inl (zero_mul x)
      · exact Or.inr (Or.inl (by simp [hxa]))
      · exact Or.inr (Or.inr (le_trans h1 (by rw [hxa]; simp [smul_eq_mul]; nlinarith)))
    · rcases c with _ | c <;> [exact Or.inl (zero_mul x);
        exact Or.inr (Or.inr (le_trans hx (Nat.le_mul_of_pos_left x (Nat.succ_pos c))))]

/-- The ordinary ideal lattice `_root_.Ideal ℕ` is not modular. -/
theorem nat_not_isModularLattice_ideal : ¬ IsModularLattice (_root_.Ideal ℕ) := by
  intro hmod
  let A : _root_.Ideal ℕ := _root_.Ideal.span {3}
  let B : _root_.Ideal ℕ := _root_.Ideal.span {3, 5}
  let C : _root_.Ideal ℕ := _root_.Ideal.span {2}
  let bound36 := natTwoStepIdeal 3 6 (by omega)
  let bound35 := natTwoStepIdeal 3 5 (by omega)
  have hAB : A ≤ B := _root_.Ideal.span_mono (by simp)
  have h5_left : (5 : ℕ) ∈ B ⊓ (A ⊔ C) := ⟨_root_.Ideal.subset_span (by simp),
    Submodule.add_mem _ (Submodule.mem_sup_left (_root_.Ideal.subset_span (Set.mem_singleton 3)))
      (Submodule.mem_sup_right (_root_.Ideal.subset_span (Set.mem_singleton 2)))⟩
  have hB_bound : B ≤ bound35 := _root_.Ideal.span_le.mpr (by
    rintro x (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr le_rfl))
  have hBC_bound : B ⊓ C ≤ bound36 := by
    intro x ⟨hxB, hxC⟩
    have hx2 : 2 ∣ x := _root_.Ideal.mem_span_singleton.mp hxC
    rcases hB_bound hxB with rfl | rfl | hx5
    · exact Or.inl rfl
    · omega
    · exact Or.inr (Or.inr (by omega))
  have hA_bound : A ≤ bound36 :=
    _root_.Ideal.span_le.mpr (by rintro _ rfl; exact Or.inr (Or.inl rfl))
  have heq := sup_inf_assoc_of_le C hAB
  rw [inf_comm (A ⊔ C) B, inf_comm C B] at heq
  rcases (sup_le hA_bound hBC_bound) (heq ▸ h5_left) with h | h | h <;> omega

/-- The ordinary ideal lattice `_root_.Ideal ℕ` is not distributive. -/
theorem nat_not_isDistribLattice_ideal :
    ¬ ∀ A B C : _root_.Ideal ℕ, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  intro hdist
  let A : _root_.Ideal ℕ := _root_.Ideal.span {2}
  let B : _root_.Ideal ℕ := _root_.Ideal.span {3}
  let C : _root_.Ideal ℕ := _root_.Ideal.span {5}
  let bound610 := natTwoStepIdeal 6 10 (by omega)
  have h8_left : (8 : ℕ) ∈ A ⊓ (B ⊔ C) := ⟨_root_.Ideal.mem_span_singleton.mpr (by decide),
    Submodule.add_mem _ (Submodule.mem_sup_left (_root_.Ideal.subset_span (Set.mem_singleton 3)))
      (Submodule.mem_sup_right (_root_.Ideal.subset_span (Set.mem_singleton 5)))⟩
  have hAB : A ⊓ B ≤ bound610 := by
    intro x ⟨hx2, hx3⟩
    have h6 : 6 ∣ x :=
      Nat.lcm_dvd (_root_.Ideal.mem_span_singleton.mp hx2) (_root_.Ideal.mem_span_singleton.mp hx3)
    obtain ⟨k, rfl⟩ := h6
    rcases k with _ | _ | k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by omega))
  have hAC : A ⊓ C ≤ bound610 := by
    intro x ⟨hx2, hx5⟩
    have h10 : 10 ∣ x :=
      Nat.lcm_dvd (_root_.Ideal.mem_span_singleton.mp hx2) (_root_.Ideal.mem_span_singleton.mp hx5)
    obtain ⟨k, rfl⟩ := h10
    rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by omega))
  rcases (sup_le hAB hAC) (hdist A B C ▸ h8_left) with h | h | h <;> omega

/-! ### 4. Polynomial Witness in $\mathbb{N}[X, Y]$: Squares of $k$-Ideals Need Not Be $k$-Ideals -/

/-- Evaluation of `MvPolynomial (Fin 2) ℕ` at `(1, -1) : ℤ × ℤ`. -/
noncomputable def mvPolynomialNatEvalOneNegOne : MvPolynomial (Fin 2) ℕ →+* ℤ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom ℤ) ![1, -1]

/-- The kernel `_root_.RingHom.ker mvPolynomialNatEvalOneNegOne` in `ℕ[X, Y]` is a $k$-ideal. -/
theorem mvPolynomial_nat_ker_isKIdeal :
    IsKIdeal (_root_.RingHom.ker mvPolynomialNatEvalOneNegOne) :=
  PaperLib.RingHom.isKIdeal_ker mvPolynomialNatEvalOneNegOne

private lemma eval_one_negOne_eq (f : MvPolynomial (Fin 2) ℕ) :
    mvPolynomialNatEvalOneNegOne f =
      ∑ m ∈ f.support, (f.coeff m : ℤ) * (-1 : ℤ) ^ (m 1) := by
  classical
  simp only [mvPolynomialNatEvalOneNegOne, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_eq', Nat.coe_castRingHom]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.univ_fin2, Finset.prod_pair (by decide)]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma sum_even_eq_sum_odd_of_ker {f : MvPolynomial (Fin 2) ℕ}
    (hf : f ∈ _root_.RingHom.ker mvPolynomialNatEvalOneNegOne) :
    ∑ m ∈ f.support with Even (m 1), f.coeff m =
      ∑ m ∈ f.support with Odd (m 1), f.coeff m := by
  classical
  have hev : mvPolynomialNatEvalOneNegOne f = 0 := hf
  rw [eval_one_negOne_eq] at hev
  have hsplit := Finset.sum_filter_add_sum_filter_not f.support (fun m ↦ Even (m 1))
    (fun m ↦ (f.coeff m : ℤ) * (-1 : ℤ) ^ (m 1))
  have heven_sum : ∑ m ∈ f.support with Even (m 1), (f.coeff m : ℤ) * (-1 : ℤ) ^ (m 1) =
      ∑ m ∈ f.support with Even (m 1), (f.coeff m : ℤ) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2.neg_one_pow, mul_one]
  have hodd_sum : ∑ m ∈ f.support with ¬ Even (m 1), (f.coeff m : ℤ) * (-1 : ℤ) ^ (m 1) =
      - ∑ m ∈ f.support with Odd (m 1), (f.coeff m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (by ext m; simp [Nat.not_even_iff_odd]) fun m hm ↦ ?_
    rw [(Finset.mem_filter.mp hm).2.neg_one_pow, mul_neg_one]
  rw [heven_sum, hodd_sum, hev] at hsplit
  have hint : (∑ m ∈ f.support with Even (m 1), (f.coeff m : ℤ)) =
      ∑ m ∈ f.support with Odd (m 1), (f.coeff m : ℤ) :=
    eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsplit)
  exact_mod_cast hint

private noncomputable def m40 : Fin 2 →₀ ℕ := Finsupp.single 0 4
private noncomputable def m31 : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1

private noncomputable def nonDeg4Mass (g : MvPolynomial (Fin 2) ℕ) : ℕ :=
  ∑ m ∈ g.support, if m 0 + m 1 = 4 then 0 else g.coeff m

private noncomputable def goodMass (g : MvPolynomial (Fin 2) ℕ) : ℕ :=
  g.coeff m31 + nonDeg4Mass g

private lemma mvPoly_coeff_add (g₁ g₂ : MvPolynomial (Fin 2) ℕ) (m : Fin 2 →₀ ℕ) :
    (g₁ + g₂).coeff m = g₁.coeff m + g₂.coeff m :=
  congrArg (fun f : (Fin 2 →₀ ℕ) →₀ ℕ ↦ f m) (AddMonoidAlgebra.coeff_add g₁ g₂)

private lemma nonDeg4Mass_add (g₁ g₂ : MvPolynomial (Fin 2) ℕ) :
    nonDeg4Mass (g₁ + g₂) = nonDeg4Mass g₁ + nonDeg4Mass g₂ := by
  classical
  let s := g₁.support ∪ g₂.support
  have hs : ∀ g : MvPolynomial (Fin 2) ℕ, g.support ⊆ s →
      nonDeg4Mass g = ∑ m ∈ s, if m 0 + m 1 = 4 then 0 else g.coeff m := by
    intro g hgs
    dsimp only [nonDeg4Mass]
    exact (Finset.sum_subset (f := fun m : Fin 2 →₀ ℕ ↦ if m 0 + m 1 = 4 then 0 else g.coeff m)
      hgs fun m _ hnotin ↦ by rw [MvPolynomial.notMem_support_iff.mp hnotin, ite_self])
  rw [hs g₁ Finset.subset_union_left, hs g₂ Finset.subset_union_right,
    hs (g₁ + g₂) MvPolynomial.support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hdeg : m 0 + m 1 = 4
  · simp [hdeg]
  · rw [ite_eq_right hdeg, ite_eq_right hdeg, ite_eq_right hdeg, mvPoly_coeff_add]

private lemma goodMass_add (g₁ g₂ : MvPolynomial (Fin 2) ℕ) :
    goodMass (g₁ + g₂) = goodMass g₁ + goodMass g₂ := by
  simp only [goodMass, mvPoly_coeff_add, nonDeg4Mass_add]; omega

private lemma monom_target_of_odd {u₀ v : Fin 2 →₀ ℕ} (hu0 : 2 ≤ u₀ 0) (hu1 : u₀ 1 = 0)
    (hv : Odd (v 1)) : u₀ + v = m31 ∨ (u₀ + v) 0 + (u₀ + v) 1 ≠ 4 := by
  by_cases hdeg : (u₀ + v) 0 + (u₀ + v) 1 = 4
  · left; ext i
    have hv1 : 1 ≤ v 1 := Nat.one_le_iff_ne_zero.mpr (by rintro h0; simp [h0] at hv)
    have hsum_deg : u₀ 0 + v 0 + (u₀ 1 + v 1) = 4 := by simpa using hdeg
    have hv_eq1 : v 1 = 1 := by obtain ⟨k, hk⟩ := hv; omega
    have hv0 : u₀ 0 + v 0 = 3 := by omega
    fin_cases i <;> simp [m31, hv0, hu1, hv_eq1]
  · exact Or.inr hdeg

private lemma sum_insert_le_nat {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; exact Nat.le_add_left _ _
  · rw [Finset.sum_insert ha]

private lemma coeff_mul_le_goodMass_of_ker {a b : MvPolynomial (Fin 2) ℕ}
    (hb : b ∈ _root_.RingHom.ker mvPolynomialNatEvalOneNegOne) {u₀ v₀ : Fin 2 →₀ ℕ}
    (hu0 : 2 ≤ u₀ 0) (hu1 : u₀ 1 = 0) (hv1 : Even (v₀ 1)) :
    a.coeff u₀ * b.coeff v₀ ≤ goodMass (a * b) := by
  classical
  have hb_le_even : b.coeff v₀ ≤ ∑ v ∈ b.support with Even (v 1), b.coeff v := by
    by_cases hmem : v₀ ∈ b.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hmem, hv1⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; exact Nat.zero_le _
  have hb_le_odd : b.coeff v₀ ≤ ∑ v ∈ b.support with Odd (v 1), b.coeff v :=
    hb_le_even.trans_eq (sum_even_eq_sum_odd_of_ker hb)
  let sOdd := (b.support.filter (fun v ↦ Odd (v 1))).filter (fun v ↦ (a * b).coeff (u₀ + v) ≠ 0)
  have himg : ∑ m ∈ sOdd.image (fun v ↦ u₀ + v), (a * b).coeff m =
      ∑ v ∈ sOdd, (a * b).coeff (u₀ + v) :=
    Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h
  let target : Finset (Fin 2 →₀ ℕ) := insert m31 ((a * b).support.erase m31)
  have hsub_sum : ∑ m ∈ sOdd.image (fun v ↦ u₀ + v), (a * b).coeff m ≤
      ∑ m ∈ target, if m 0 + m 1 = 4 ∧ m ≠ m31 then 0 else (a * b).coeff m := by
    have hcongr : ∑ m ∈ sOdd.image (fun v ↦ u₀ + v), (a * b).coeff m =
        ∑ m ∈ sOdd.image (fun v ↦ u₀ + v),
          if m 0 + m 1 = 4 ∧ m ≠ m31 then 0 else (a * b).coeff m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
      have hodd : Odd (v 1) := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      rcases monom_target_of_odd hu0 hu1 hodd with heq | hdeg
      · simp [heq]
      · have hdeg' : u₀ 0 + v 0 + (u₀ 1 + v 1) ≠ 4 := by simpa using hdeg
        exact (ite_eq_right (fun h ↦ hdeg' h.1)).symm
    rw [hcongr]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
    rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
    have hsupp := MvPolynomial.mem_support_iff.mpr (Finset.mem_filter.mp hv).2
    by_cases hmeq : u₀ + v = m31
    · exact hmeq ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hmeq, hsupp⟩)
  calc
    a.coeff u₀ * b.coeff v₀
        ≤ a.coeff u₀ * ∑ v ∈ b.support with Odd (v 1), b.coeff v :=
      Nat.mul_le_mul_left _ hb_le_odd
    _ = ∑ v ∈ b.support with Odd (v 1), a.coeff u₀ * b.coeff v := Finset.mul_sum _ _ _
    _ ≤ ∑ v ∈ b.support with Odd (v 1), (a * b).coeff (u₀ + v) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      have hmem : (u₀, v) ∈ Finset.antidiagonal (u₀ + v) := Finset.mem_antidiagonal.mpr rfl
      exact Finset.single_le_sum (f := fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦
        a.coeff x.1 * b.coeff x.2) (fun _ _ ↦ Nat.zero_le _) hmem
    _ = ∑ v ∈ sOdd, (a * b).coeff (u₀ + v) := (Finset.sum_filter_of_ne fun v _ hnz ↦ hnz).symm
    _ = ∑ m ∈ sOdd.image (fun v ↦ u₀ + v), (a * b).coeff m := himg.symm
    _ ≤ ∑ m ∈ target, if m 0 + m 1 = 4 ∧ m ≠ m31 then 0 else (a * b).coeff m := hsub_sum
    _ ≤ (a * b).coeff m31 + nonDeg4Mass (a * b) := by
      dsimp only [target]
      rw [Finset.sum_insert (Finset.notMem_erase m31 _)]
      have hm31 : (if m31 0 + m31 1 = 4 ∧ m31 ≠ m31 then 0 else (a * b).coeff m31) =
          (a * b).coeff m31 := by simp
      rw [hm31]
      refine Nat.add_le_add_left ?_ _
      calc
        ∑ m ∈ (a * b).support.erase m31,
            (if m 0 + m 1 = 4 ∧ m ≠ m31 then 0 else (a * b).coeff m)
            = ∑ m ∈ (a * b).support.erase m31,
                (if m 0 + m 1 = 4 then 0 else (a * b).coeff m) :=
          Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
        _ ≤ nonDeg4Mass (a * b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ Nat.zero_le _

private lemma coeff_m40_mul_le_five_goodMass {a b : MvPolynomial (Fin 2) ℕ}
    (ha : a ∈ _root_.RingHom.ker mvPolynomialNatEvalOneNegOne)
    (hb : b ∈ _root_.RingHom.ker mvPolynomialNatEvalOneNegOne) :
    (a * b).coeff m40 ≤ 5 * goodMass (a * b) := by
  classical
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m30 : Fin 2 →₀ ℕ := Finsupp.single 0 3
  let s : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    {(0, m40), (m10, m30), (m20, m20), (m30, m10), (m40, 0)}
  have mkeq : ∀ (k : ℕ) (f : Fin 2 →₀ ℕ), f 0 = k → f 1 = 0 → f = Finsupp.single 0 k := by
    intro k f hf0 hf1; ext i; fin_cases i <;> simp [hf0, hf1]
  have hanti : Finset.antidiagonal m40 ⊆ s := by
    rintro ⟨u, v⟩ huv
    have huv' : u + v = m40 := Finset.mem_antidiagonal.mp huv
    have h0 : u 0 + v 0 = 4 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv'; simpa [m40] using this
    have h1 : u 1 + v 1 = 0 := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv'; simpa [m40] using this
    have hu1 : u 1 = 0 := by omega
    have hv1 : v 1 = 0 := by omega
    rcases (by omega : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 ∨ u 0 = 3 ∨ u 0 = 4) with
        h | h | h | h | h
    · have hu : u = 0 := by ext i; fin_cases i <;> simp [h, hu1]
      have hv : v = m40 := by simpa [hu] using huv'
      simp [s, hu, hv]
    · simp [s, mkeq 1 u h hu1, mkeq 3 v (by omega) hv1, m10, m30]
    · simp [s, mkeq 2 u h hu1, mkeq 2 v (by omega) hv1, m20]
    · simp [s, mkeq 3 u h hu1, mkeq 1 v (by omega) hv1, m30, m10]
    · have hu : u = m40 := mkeq 4 u h hu1
      have hv : v = 0 := by ext i; fin_cases i <;> simp [hv1]; omega
      simp [s, hu, hv]
  have hsum_s : ∑ x ∈ s, a.coeff x.1 * b.coeff x.2 ≤
      a.coeff 0 * b.coeff m40 + a.coeff m10 * b.coeff m30 + a.coeff m20 * b.coeff m20 +
        a.coeff m30 * b.coeff m10 + a.coeff m40 * b.coeff 0 := by
    let f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → ℕ := fun x ↦ a.coeff x.1 * b.coeff x.2
    have h1 := sum_insert_le_nat (0, m40) {(m10, m30), (m20, m20), (m30, m10), (m40, 0)} f
    have h2 := sum_insert_le_nat (m10, m30) {(m20, m20), (m30, m10), (m40, 0)} f
    have h3 := sum_insert_le_nat (m20, m20) {(m30, m10), (m40, 0)} f
    have h4 := sum_insert_le_nat (m30, m10) {(m40, 0)} f
    rw [Finset.sum_singleton] at h4
    dsimp only [s]
    change ∑ x ∈ {(0, m40), (m10, m30), (m20, m20), (m30, m10), (m40, 0)}, f x ≤
      f (0, m40) + f (m10, m30) + f (m20, m20) + f (m30, m10) + f (m40, 0)
    omega
  have hbound : (a * b).coeff m40 ≤
      a.coeff 0 * b.coeff m40 + a.coeff m10 * b.coeff m30 + a.coeff m20 * b.coeff m20 +
        a.coeff m30 * b.coeff m10 + a.coeff m40 * b.coeff 0 :=
    (MvPolynomial.coeff_mul a b m40).symm ▸ (Finset.sum_le_sum_of_subset hanti).trans hsum_s
  have t1 : a.coeff 0 * b.coeff m40 ≤ goodMass (a * b) := by
    rw [mul_comm, mul_comm a b]
    exact coeff_mul_le_goodMass_of_ker ha (by simp [m40]) (by simp [m40]) (by simp)
  have t2 : a.coeff m10 * b.coeff m30 ≤ goodMass (a * b) := by
    rw [mul_comm, mul_comm a b]
    exact coeff_mul_le_goodMass_of_ker ha (by simp [m30]) (by simp [m30]) (by simp [m10])
  have t3 : a.coeff m20 * b.coeff m20 ≤ goodMass (a * b) :=
    coeff_mul_le_goodMass_of_ker hb (by simp [m20]) (by simp [m20]) (by simp [m20])
  have t4 : a.coeff m30 * b.coeff m10 ≤ goodMass (a * b) :=
    coeff_mul_le_goodMass_of_ker hb (by simp [m30]) (by simp [m30]) (by simp [m10])
  have t5 : a.coeff m40 * b.coeff 0 ≤ goodMass (a * b) :=
    coeff_mul_le_goodMass_of_ker hb (by simp [m40]) (by simp [m40]) (by simp)
  omega

/-- In `MvPolynomial (Fin 2) ℕ`, the square `I ^ 2` of the $k$-ideal
`I = _root_.RingHom.ker mvPolynomialNatEvalOneNegOne` is not a $k$-ideal: the polynomial
`X₀ ^ 4 + 4 * X₀ * X₁ ^ 3 + 3 * X₁ ^ 4` lies in `kClosure (I ^ 2)` but not in `I ^ 2`. -/
theorem mvPolynomial_nat_sq_not_isKIdeal :
    let I := _root_.RingHom.ker mvPolynomialNatEvalOneNegOne
    let X₀ : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) ℕ := MvPolynomial.X 1
    let p : MvPolynomial (Fin 2) ℕ := X₀ ^ 4 + 4 * X₀ * X₁ ^ 3 + 3 * X₁ ^ 4
    p ∈ kClosure (I ^ 2) ∧ p ∉ I ^ 2 ∧ ¬ IsKIdeal (I ^ 2) := by
  classical
  intro I X₀ X₁ p
  have hX01 : X₀ + X₁ ∈ I := by
    change mvPolynomialNatEvalOneNegOne (X₀ + X₁) = 0
    simp [mvPolynomialNatEvalOneNegOne, X₀, X₁]
  have hsq : (X₀ + X₁) ^ 2 ∈ I ^ 2 := by
    rw [pow_two, pow_two]; exact _root_.Ideal.mul_mem_mul hX01 hX01
  have hmem_k : p ∈ kClosure (I ^ 2) := by
    refine ⟨2 * X₀ * X₁ * (X₀ + X₁) ^ 2, (I ^ 2).mul_mem_left _ hsq, ?_⟩
    have hid : p + 2 * X₀ * X₁ * (X₀ + X₁) ^ 2 = (X₀ ^ 2 + 3 * X₁ ^ 2) * (X₀ + X₁) ^ 2 := by
      dsimp [p]; ring
    rw [hid]; exact (I ^ 2).mul_mem_left _ hsq
  have hnot_mem : p ∉ I ^ 2 := by
    intro hp
    rw [pow_two] at hp
    have hle : p.coeff m40 ≤ 5 * goodMass p :=
      Submodule.mul_induction_on hp (fun _ ha _ hb ↦ coeff_m40_mul_le_five_goodMass ha hb)
        fun x y hx hy ↦ by rw [mvPoly_coeff_add, goodMass_add]; omega
    let m13 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 3
    let m04 : Fin 2 →₀ ℕ := Finsupp.single 1 4
    have hp_eq : p = MvPolynomial.monomial m40 1 + MvPolynomial.monomial m13 4 +
        MvPolynomial.monomial m04 3 := by
      dsimp [p, X₀, X₁]
      have h4 : (4 : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 =
          MvPolynomial.monomial m13 4 := by
        rw [show (4 : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C 4 from rfl,
          MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
        simp [m13]
      have h3 : (3 : MvPolynomial (Fin 2) ℕ) * MvPolynomial.X 1 ^ 4 =
          MvPolynomial.monomial m04 3 := by
        rw [show (3 : MvPolynomial (Fin 2) ℕ) = MvPolynomial.C 3 from rfl,
          MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
        simp [m04]
      rw [MvPolynomial.X_pow_eq_monomial, h4, h3]; rfl
    have hne : ∀ (a b : Fin 2 →₀ ℕ) (i : Fin 2), a i ≠ b i → a ≠ b :=
      fun _ _ i h heq ↦ h (congrArg (· i) heq)
    have hm40 : p.coeff m40 = 1 := by
      rw [hp_eq, mvPoly_coeff_add, mvPoly_coeff_add]
      simp [MvPolynomial.coeff_monomial, (hne m40 m13 0 (by simp [m40, m13])).symm,
        (hne m40 m04 0 (by simp [m40, m04])).symm]
    have hm31 : p.coeff m31 = 0 := by
      rw [hp_eq, mvPoly_coeff_add, mvPoly_coeff_add]
      simp [MvPolynomial.coeff_monomial, (hne m31 m40 1 (by simp [m31, m40])).symm,
        (hne m31 m13 0 (by simp [m31, m13])).symm, (hne m31 m04 0 (by simp [m31, m04])).symm]
    have hnd4 : nonDeg4Mass p = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hp_eq] at hm
      have hsub : (MvPolynomial.monomial m40 (1 : ℕ) + MvPolynomial.monomial m13 4 +
          MvPolynomial.monomial m04 3).support ⊆ {m40, m13, m04} := by
        intro x hx
        rcases Finset.mem_union.mp (MvPolynomial.support_add hx) with hx12 | hx3
        · rcases Finset.mem_union.mp (MvPolynomial.support_add hx12) with hx1 | hx2
          · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx1)]
          · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx2)]
        · simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hx3)]
      rcases (by simpa using hsub hm : m = m40 ∨ m = m13 ∨ m = m04) with rfl | rfl | rfl <;>
        simp [m40, m13, m04]
    have hgood0 : goodMass p = 0 := by simp [goodMass, hm31, hnd4]
    omega
  exact ⟨hmem_k, hnot_mem, fun hk ↦ hnot_mem (IsKIdeal.kClosure_eq hk ▸ hmem_k)⟩

/-! ### 5. Polynomial Witness over $\mathbb{B}$: Weakly Noetherian Without Ideal ACC -/

section BooleanPolynomial

section Base

variable {B : Type*} [CommSemiring B]

private lemma bool_one_add_any (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) (x : B) :
    1 + x = 1 := by
  rcases hB x with rfl | rfl
  · exact add_zero 1
  · exact hadd

private lemma bool_add_one_any (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) (x : B) :
    x + 1 = 1 := by
  rw [add_comm]; exact bool_one_add_any hB hadd x

private lemma bool_sum_eq_one_of_mem (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1)
    {ι : Type*} (s : Finset ι) (f : ι → B) {i : ι} (hi : i ∈ s) (hfi : f i = 1) :
    ∑ j ∈ s, f j = 1 := by
  classical
  rw [← Finset.add_sum_erase s f hi, hfi]
  exact bool_one_add_any hB hadd _

/-- Over any commutative semiring `B`, every principal ideal `_root_.Ideal.span {Polynomial.X ^ m}`
in `B[X]` is a $k$-ideal. -/
theorem polynomial_bool_isKIdeal_span_X_pow (m : ℕ) :
    IsKIdeal (_root_.Ideal.span {(Polynomial.X ^ m : Polynomial B)}) := by
  have hmem_iff : ∀ f : Polynomial B,
      f ∈ _root_.Ideal.span {(Polynomial.X ^ m : Polynomial B)} ↔ ∀ d < m, f.coeff d = 0 := by
    intro f
    rw [_root_.Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩ d hd
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hd)]
    · intro h
      classical
      refine ⟨∑ d ∈ f.support with m ≤ d, Polynomial.C (f.coeff d) * Polynomial.X ^ (d - m), ?_⟩
      ext k
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hmk
      · rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul_X_pow]
        have hsum : ∑ d ∈ f.support with m ≤ d,
            (if k - m = d - m then f.coeff d else 0) = f.coeff k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro d hd _
            have hmd := (Finset.mem_filter.mp hd).2
            exact ite_eq_right (by omega)
          · intro hk_not
            rw [ite_eq_left rfl]
            by_contra hnz
            exact hk_not (Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, hmk⟩)
        exact hsum.symm
      · exact h k (lt_of_not_ge hmk)
  intro x y hx hxy
  rw [hmem_iff] at hx hxy ⊢
  intro d hd
  have hy := hxy d hd
  rwa [Polynomial.coeff_add, hx d hd, zero_add] at hy

/-- Every $k$-ideal of `Polynomial B` over a two-element additively idempotent commutative semiring
`B` is either `⊥` or `_root_.Ideal.span {Polynomial.X ^ m}` for some `m : ℕ`. -/
theorem polynomial_bool_kIdeal_eq_bot_or_span_X_pow
    (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) (I : KIdeal (Polynomial B)) :
    I = ⊥ ∨ ∃ m : ℕ, I.toIdeal = _root_.Ideal.span {Polynomial.X ^ m} := by
  classical
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨f0, hf0I, hf0ne⟩ : ∃ f ∈ I, f ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI (le_antisymm (fun x hx ↦ KIdeal.mem_bot.mpr (hall x hx)) bot_le)
    have hXpow_mem : ∀ f ∈ I, ∀ d ∈ f.support, (Polynomial.X ^ d : Polynomial B) ∈ I := by
      intro f hfI d hd
      have hfd : f.coeff d = 1 :=
        (hB (f.coeff d)).resolve_left (Polynomial.mem_support_iff.mp hd)
      have hsum : Polynomial.X ^ d + f = f := by
        ext k
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        split_ifs with hkd
        · subst hkd; rw [hfd, hadd]
        · exact zero_add _
      exact I.mem_of_add_mem_right hfI (by rwa [hsum])
    have hex : ∃ d : ℕ, (Polynomial.X ^ d : Polynomial B) ∈ I := by
      obtain ⟨d, hd⟩ := Polynomial.support_nonempty.mpr hf0ne
      exact ⟨d, hXpow_mem f0 hf0I d hd⟩
    let m : ℕ := Nat.find hex
    have hm_mem : (Polynomial.X ^ m : Polynomial B) ∈ I := Nat.find_spec hex
    refine ⟨m, le_antisymm ?_ (_root_.Ideal.span_le.mpr (by rintro _ rfl; exact hm_mem))⟩
    intro g hg
    have hg_eq : g = ∑ d ∈ g.support, Polynomial.X ^ d := by
      ext k
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases hk : k ∈ g.support
      · rw [Finset.sum_eq_single k (fun _ _ hne ↦ ite_eq_right hne.symm)
            (fun h ↦ False.elim (h hk)), ite_eq_left rfl]
        exact (hB (g.coeff k)).resolve_left (Polynomial.mem_support_iff.mp hk)
      · rw [Finset.sum_eq_zero (fun d hd ↦ ite_eq_right (fun heq : k = d ↦ hk (heq ▸ hd)))]
        exact Polynomial.notMem_support_iff.mp hk
    rw [hg_eq]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hmd : m ≤ d := Nat.find_min' hex (hXpow_mem g hg d hd)
    have hmul : Polynomial.X ^ (d - m) * Polynomial.X ^ m = (Polynomial.X ^ d : Polynomial B) := by
      rw [← pow_add, Nat.sub_add_cancel hmd]
    rw [← hmul]
    exact _root_.Ideal.mul_mem_left _ _ (_root_.Ideal.subset_span (Set.mem_singleton _))

/-- Over any two-element additively idempotent commutative semiring `B`, `KIdeal (Polynomial B)`
satisfies the ascending chain condition (`WellFoundedGT`). -/
theorem polynomial_bool_kIdeal_wellFoundedGT
    (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) :
    WellFoundedGT (KIdeal (Polynomial B)) := by
  classical
  rcases subsingleton_or_nontrivial B with hsub | hnontriv
  · have hsubK : Subsingleton (KIdeal (Polynomial B)) :=
      ⟨fun I J ↦ KIdeal.ext fun p ↦ by
        rw [Subsingleton.elim p 0]
        exact ⟨fun _ ↦ J.zero_mem, fun _ ↦ I.zero_mem⟩⟩
    exact ⟨fun a ↦ Acc.intro a fun b hb ↦ False.elim (lt_irrefl a (Subsingleton.elim b a ▸ hb))⟩
  · let rank : KIdeal (Polynomial B) → WithTop ℕ := fun I ↦
      if h : ∃ m : ℕ, I.toIdeal = _root_.Ideal.span {Polynomial.X ^ m} then (Nat.find h : ℕ) else ⊤
    have hrank_lt : ∀ {I J : KIdeal (Polynomial B)}, I < J → rank J < rank I := by
      intro I J hIJ
      have hJne : J ≠ ⊥ := fun hbot ↦ absurd (hbot ▸ hIJ) not_lt_bot
      obtain rfl | ⟨m₂, hm₂⟩ := polynomial_bool_kIdeal_eq_bot_or_span_X_pow hB hadd J
      · exact False.elim (hJne rfl)
      have hexJ : ∃ m : ℕ, J.toIdeal = _root_.Ideal.span {Polynomial.X ^ m} := ⟨m₂, hm₂⟩
      have hmJ_eq : J.toIdeal = _root_.Ideal.span {Polynomial.X ^ Nat.find hexJ} :=
        Nat.find_spec hexJ
      have hrJ : rank J = (Nat.find hexJ : WithTop ℕ) := by dsimp only [rank]; split_ifs; rfl
      rcases polynomial_bool_kIdeal_eq_bot_or_span_X_pow hB hadd I with rfl | ⟨m₁, hm₁⟩
      · have hex_bot : ¬ ∃ m : ℕ, (⊥ : KIdeal (Polynomial B)).toIdeal =
            _root_.Ideal.span {Polynomial.X ^ m} := by
          rintro ⟨m, hm⟩
          have hXm : (Polynomial.X ^ m : Polynomial B) ∈ (⊥ : KIdeal (Polynomial B)).toIdeal := by
            rw [hm]; exact _root_.Ideal.subset_span (Set.mem_singleton _)
          change (Polynomial.X ^ m : Polynomial B) ∈ (⊥ : KIdeal (Polynomial B)) at hXm
          rw [KIdeal.mem_bot] at hXm
          have h1 : (1 : B) = 0 := by simpa using congrArg (fun p : Polynomial B ↦ p.coeff m) hXm
          exact zero_ne_one h1.symm
        have hrI : rank (⊥ : KIdeal (Polynomial B)) = ⊤ := by dsimp only [rank]; split_ifs; rfl
        rw [hrJ, hrI]; exact WithTop.coe_lt_top _
      · have hexI : ∃ m : ℕ, I.toIdeal = _root_.Ideal.span {Polynomial.X ^ m} := ⟨m₁, hm₁⟩
        have hmI_eq : I.toIdeal = _root_.Ideal.span {Polynomial.X ^ Nat.find hexI} :=
          Nat.find_spec hexI
        have hle_deg : Nat.find hexJ ≤ Nat.find hexI := by
          have hXmI : (Polynomial.X ^ Nat.find hexI : Polynomial B) ∈ J.toIdeal := by
            have hmemI : (Polynomial.X ^ Nat.find hexI : Polynomial B) ∈ I.toIdeal := by
              nth_rw 1 [hmI_eq]; exact _root_.Ideal.subset_span (Set.mem_singleton _)
            exact hIJ.le hmemI
          rw [hmJ_eq, _root_.Ideal.mem_span_singleton] at hXmI
          obtain ⟨q, hq⟩ := hXmI
          by_contra hlt
          have h0 :
              (Polynomial.X ^ Nat.find hexI : Polynomial B).coeff (Nat.find hexI) = 0 := by
            rw [hq, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt (not_le.mp hlt))]
          simp only [Polynomial.coeff_X_pow_self] at h0
          exact one_ne_zero h0
        have hne_deg : Nat.find hexJ ≠ Nat.find hexI := fun heq ↦
          hIJ.ne (KIdeal.toIdeal_injective (by rw [hmI_eq, hmJ_eq, heq]))
        have hrI : rank I = (Nat.find hexI : WithTop ℕ) := by dsimp only [rank]; split_ifs; rfl
        rw [hrJ, hrI]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle_deg hne_deg)
    exact Subrelation.wf (fun {I J} (h : I > J) ↦ hrank_lt h) (InvImage.wf rank wellFounded_lt)

end Base

section NontrivialBase

variable {B : Type*} [CommSemiring B] [Nontrivial B]

private def boolPolyGoodIdeal (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) (n : ℕ) :
    _root_.Ideal (Polynomial B) where
  carrier := {f | f.coeff 0 = 1 → ∃ k < n, f.coeff (k + 2) = 1}
  zero_mem' := fun h ↦ False.elim (by simp at h)
  add_mem' := by
    intro f g hf hg hfg
    rw [Polynomial.coeff_add] at hfg
    rcases hB (f.coeff 0) with hf0 | hf0 <;> rcases hB (g.coeff 0) with hg0 | hg0
    · rw [hf0, hg0, zero_add] at hfg; exact False.elim (zero_ne_one hfg)
    · obtain ⟨k, hk, hgk⟩ := hg hg0
      exact ⟨k, hk, by rw [Polynomial.coeff_add, hgk, bool_add_one_any hB hadd]⟩
    · obtain ⟨k, hk, hfk⟩ := hf hf0
      exact ⟨k, hk, by rw [Polynomial.coeff_add, hfk, bool_one_add_any hB hadd]⟩
    · obtain ⟨k, hk, hfk⟩ := hf hf0
      exact ⟨k, hk, by rw [Polynomial.coeff_add, hfk, bool_one_add_any hB hadd]⟩
  smul_mem' := by
    intro q f hf hqf
    change (q * f).coeff 0 = 1 at hqf
    rw [Polynomial.mul_coeff_zero] at hqf
    have hq0 : q.coeff 0 = 1 := by
      rcases hB (q.coeff 0) with h | h
      · rw [h, zero_mul] at hqf; exact False.elim (zero_ne_one hqf)
      · exact h
    have hf0 : f.coeff 0 = 1 := by
      rcases hB (f.coeff 0) with h | h
      · rw [h, mul_zero] at hqf; exact False.elim (zero_ne_one hqf)
      · exact h
    obtain ⟨k, hk, hfk⟩ := hf hf0
    refine ⟨k, hk, ?_⟩
    change (q * f).coeff (k + 2) = 1
    rw [Polynomial.coeff_mul]
    have hmem : (0, k + 2) ∈ Finset.antidiagonal (k + 2) :=
      Finset.mem_antidiagonal.mpr (zero_add (k + 2))
    refine bool_sum_eq_one_of_mem hB hadd _ _ hmem ?_
    rw [hq0, hfk, one_mul]

/-- Over any two-element additively idempotent commutative semiring `B`,
`_root_.Ideal (Polynomial B)` fails ACC (`¬ WellFoundedGT (_root_.Ideal (Polynomial B))`). -/
theorem polynomial_bool_ideal_not_wellFoundedGT
    (hB : ∀ b : B, b = 0 ∨ b = 1) (hadd : (1 : B) + 1 = 1) :
    ¬ WellFoundedGT (_root_.Ideal (Polynomial B)) := by
  classical
  let J : ℕ →o _root_.Ideal (Polynomial B) :=
    { toFun := fun n ↦
        _root_.Ideal.span
          ((Finset.range n).image fun k ↦ (1 : Polynomial B) + Polynomial.X ^ (k + 2))
      monotone' := fun m n hmn ↦ _root_.Ideal.span_mono
        (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono hmn))) }
  intro hwf
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition J
  have hmem_succ : (1 : Polynomial B) + Polynomial.X ^ (n + 2) ∈ J (n + 1) := by
    refine _root_.Ideal.subset_span ?_
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    exact ⟨n, Nat.lt_succ_self n, rfl⟩
  have hmem_n : (1 : Polynomial B) + Polynomial.X ^ (n + 2) ∈ J n :=
    (hn (n + 1) (Nat.le_succ n)) ▸ hmem_succ
  have hle : J n ≤ boolPolyGoodIdeal hB hadd n := by
    change _root_.Ideal.span _ ≤ boolPolyGoodIdeal hB hadd n
    rw [_root_.Ideal.span_le]
    rintro p hp
    rcases (by simpa using hp : ∃ k < n, (1 : Polynomial B) + Polynomial.X ^ (k + 2) = p) with
      ⟨k, hk, rfl⟩
    intro _
    refine ⟨k, hk, ?_⟩
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega),
      Polynomial.coeff_X_pow, ite_eq_left rfl, zero_add]
  have hgood := hle hmem_n
  have hcoeff0 : ((1 : Polynomial B) + Polynomial.X ^ (n + 2)).coeff 0 = 1 := by
    simp [Polynomial.coeff_X_pow]
  obtain ⟨k, hk, hk1⟩ := (hgood : _ → _) hcoeff0
  have hne : k + 2 ≠ n + 2 := by omega
  have hzero : ((1 : Polynomial B) + Polynomial.X ^ (n + 2)).coeff (k + 2) = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right (by omega),
      Polynomial.coeff_X_pow, ite_eq_right hne, zero_add]
  exact zero_ne_one (hzero.symm.trans hk1)

end NontrivialBase

/-- In `SemidirectJoinSemiring PUnit` (the two-element Boolean semifield $\mathbb{B}$), every
element equals `0` or `1`. -/
theorem boolSemiring_eq_zero_or_eq_one (b : SemidirectJoinSemiring PUnit) : b = 0 ∨ b = 1 := by
  rcases b with ⟨c, u⟩
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `SemidirectJoinSemiring PUnit`, `1 + 1 = 1`. -/
theorem boolSemiring_one_add_one : (1 : SemidirectJoinSemiring PUnit) + 1 = 1 :=
  SemidirectJoinSemiring.add_idem 1

/-- In `(SemidirectJoinSemiring PUnit)[X]`, `KIdeal` satisfies ACC (`WellFoundedGT`). -/
theorem boolSemiring_polynomial_kIdeal_wellFoundedGT :
    WellFoundedGT (KIdeal (Polynomial (SemidirectJoinSemiring PUnit))) :=
  polynomial_bool_kIdeal_wellFoundedGT
    boolSemiring_eq_zero_or_eq_one boolSemiring_one_add_one

/-- In `(SemidirectJoinSemiring PUnit)[X]`, `Ideal` does not satisfy ACC (`¬ WellFoundedGT`). -/
theorem boolSemiring_polynomial_ideal_not_wellFoundedGT :
    ¬ WellFoundedGT (_root_.Ideal (Polynomial (SemidirectJoinSemiring PUnit))) :=
  polynomial_bool_ideal_not_wellFoundedGT
    boolSemiring_eq_zero_or_eq_one boolSemiring_one_add_one

end BooleanPolynomial

end Ideal

end PaperLib
