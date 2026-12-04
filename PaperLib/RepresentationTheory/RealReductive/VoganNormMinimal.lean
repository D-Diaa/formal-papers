module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal $K$-Types and the Vogan Norm Classification on Real Unitary Groups $U(p, q)$

This module develops David Vogan's minimal $K$-type norm theory and fine $\theta$-stable parabolic
parameter pinning for $G = U(p, q)$ relative to the maximal compact subgroup $K = U(p) \times U(q)$.

## Mathematical overview
1. **Compact torus weights, dominance, and contragredient duality**: `UnitaryKWeight`,
   `IsDominantKWeight`, `IsStrictlyDominantKWeight`, `centralCharge`, and `contragredientWeight`.
2. **Doubled compact half-sum $2\rho_c$, Killing pairing, and Weyl dimension**: `twoRhoCompact`,
   `rhoCompact`, `killingPairing`, `weightPairing`, and `weylDimension`.
3. **Compact Weyl group $S_p \times S_q$ invariance and chamber minimization**: `weylAct`,
   `weightPairing_weylAct_le_of_dominant`, and `weightPairing_weylAct_lt_of_strict`.
4. **The Vogan norm $\|\mu\|_V = \langle \mu + 2\rho_c, \mu + 2\rho_c \rangle$**: `voganNorm`,
   $\rho_c$-expansion, contragredient symmetry, and dominant floor $\|2\rho_c\|^2$.
5. **Fine $\theta$-stable parabolics $\mathfrak{q}(\mu + 2\rho_c)$ and root-cone growth**:
   `ThetaStableParabolic`, `voganParabolic`, Levi split-rank bound $\le \min(p, q)$, and strict
   norm growth along nonzero $\mathfrak{u}(\mu + 2\rho_c) \cap \mathfrak{p}$ root combinations.
6. **Minimal $K$-types, Vogan multiplicity one, and Langlands parameter pinning**:
   `LanglandsVoganParameter`, `AdmissibleKSpectrum`, `minimalKTypes`, and Vogan's multiplicity-one
   and parameter-pinning theorems under parabolic and triangular bottom-layer filtrations.
7. **Ground realizations on $U(2, 2)$ and $U(3, 2)$ and sharpness counterexamples**: explicit
   $\mathbb{Q}$-evaluations and four sharpness theorems.

## References
* D. A. Vogan Jr., *The algebraic structure of the representations of semisimple Lie groups I*,
  Ann. of Math. (2) **109** (1979), 1–60, Theorem 1.1.
* D. A. Vogan Jr., *Representations of Real Reductive Lie Groups*, Progress in Mathematics 15,
  Birkhäuser, Boston, 1981, Theorem 5.4.19.
* D. A. Vogan Jr., *Unitarizability of certain series of representations*, Ann. of Math. (2)
  **120** (1984), 141–187.
* A. W. Knapp and D. A. Vogan Jr., *Cohomological Induction and Unitary Representations*,
  Princeton Mathematical Series 45, Princeton University Press, 1995, Chapter IX.
-/

@[expose] public section
open scoped BigOperators

namespace RepresentationTheory.RealReductive.VoganNormMinimal

/-! ### 1. Compact Torus Weights, Dominance, and Contragredient Involution -/
/-- Integral weight $\mu = (\mu^+, \mu^-)$ of the compact maximal torus
$T = U(1)^p \times U(1)^q$ inside $K = U(p) \times U(q) \le U(p, q)$. -/
structure UnitaryKWeight (p q : ℕ) where
  /-- Coordinate weights on the positive-definite $U(p)$ torus block. -/
  posWeight : Fin p → ℤ
  /-- Coordinate weights on the negative-definite $U(q)$ torus block. -/
  negWeight : Fin q → ℤ
/-- Extensionality for compact $U(p) \times U(q)$ torus weights. -/
@[scoped ext] theorem unitaryKWeight_ext {p q : ℕ} {μ ν : UnitaryKWeight p q}
    (hpos : μ.posWeight = ν.posWeight) (hneg : μ.negWeight = ν.negWeight) : μ = ν := by
  cases μ
  cases ν
  congr
/-- Additive commutative group structure on `UnitaryKWeight p q` by pointwise addition. -/
scoped instance instAddCommGroupUnitaryKWeight (p q : ℕ) : AddCommGroup (UnitaryKWeight p q) where
  zero := ⟨0, 0⟩
  add μ ν := ⟨μ.posWeight + ν.posWeight, μ.negWeight + ν.negWeight⟩
  neg μ := ⟨-μ.posWeight, -μ.negWeight⟩
  sub μ ν := ⟨μ.posWeight - ν.posWeight, μ.negWeight - ν.negWeight⟩
  nsmul n μ := ⟨n • μ.posWeight, n • μ.negWeight⟩
  zsmul z μ := ⟨z • μ.posWeight, z • μ.negWeight⟩
  add_assoc _ _ _ := unitaryKWeight_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := unitaryKWeight_ext (zero_add _) (zero_add _)
  add_zero _ := unitaryKWeight_ext (add_zero _) (add_zero _)
  nsmul_zero _ := unitaryKWeight_ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := unitaryKWeight_ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := unitaryKWeight_ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := unitaryKWeight_ext (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := unitaryKWeight_ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  sub_eq_add_neg _ _ := unitaryKWeight_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := unitaryKWeight_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := unitaryKWeight_ext (add_comm _ _) (add_comm _ _)
/-- Decidable equality on `UnitaryKWeight p q`. -/
scoped instance instDecidableEqUnitaryKWeight (p q : ℕ) : DecidableEq (UnitaryKWeight p q) :=
  fun μ ν =>
    if hpos : μ.posWeight = ν.posWeight then
      if hneg : μ.negWeight = ν.negWeight then isTrue (unitaryKWeight_ext hpos hneg)
      else isFalse (fun h => hneg (congrArg UnitaryKWeight.negWeight h))
    else isFalse (fun h => hpos (congrArg UnitaryKWeight.posWeight h))
@[scoped simp] theorem posWeight_zero {p q : ℕ} : (0 : UnitaryKWeight p q).posWeight = 0 := rfl
@[scoped simp] theorem negWeight_zero {p q : ℕ} : (0 : UnitaryKWeight p q).negWeight = 0 := rfl
@[scoped simp] theorem posWeight_add {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    (μ + ν).posWeight = μ.posWeight + ν.posWeight := rfl
@[scoped simp] theorem negWeight_add {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    (μ + ν).negWeight = μ.negWeight + ν.negWeight := rfl
@[scoped simp] theorem posWeight_neg {p q : ℕ} (μ : UnitaryKWeight p q) :
    (-μ).posWeight = -μ.posWeight := rfl
@[scoped simp] theorem negWeight_neg {p q : ℕ} (μ : UnitaryKWeight p q) :
    (-μ).negWeight = -μ.negWeight := rfl
@[scoped simp] theorem posWeight_sub {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    (μ - ν).posWeight = μ.posWeight - ν.posWeight := rfl
@[scoped simp] theorem negWeight_sub {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    (μ - ν).negWeight = μ.negWeight - ν.negWeight := rfl
@[scoped simp] theorem posWeight_zsmul {p q : ℕ} (z : ℤ) (μ : UnitaryKWeight p q) :
    (z • μ).posWeight = z • μ.posWeight := rfl
@[scoped simp] theorem negWeight_zsmul {p q : ℕ} (z : ℤ) (μ : UnitaryKWeight p q) :
    (z • μ).negWeight = z • μ.negWeight := rfl
/-- Compact chamber dominance on the $U(p)$ and $U(q)$ torus blocks. -/
def IsDominantKWeight {p q : ℕ} (μ : UnitaryKWeight p q) : Prop :=
  Antitone μ.posWeight ∧ Antitone μ.negWeight
/-- Strict compact regularity on the $U(p)$ and $U(q)$ torus blocks. -/
def IsStrictlyDominantKWeight {p q : ℕ} (μ : UnitaryKWeight p q) : Prop :=
  StrictAnti μ.posWeight ∧ StrictAnti μ.negWeight
/-- Strict block dominance implies compact chamber dominance. -/
theorem isDominantKWeight_of_strict {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsStrictlyDominantKWeight μ) : IsDominantKWeight μ := ⟨hμ.1.antitone, hμ.2.antitone⟩
/-- Sum of two dominant $K$-weights remains dominant. -/
theorem isDominantKWeight_add {p q : ℕ} {μ ν : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) (hν : IsDominantKWeight ν) : IsDominantKWeight (μ + ν) :=
  ⟨fun _ _ hij => add_le_add (hμ.1 hij) (hν.1 hij),
   fun _ _ hij => add_le_add (hμ.2 hij) (hν.2 hij)⟩
/-- Total central $U(1)$ charge $\sum_i \mu^+_i + \sum_j \mu^-_j$ of a compact weight. -/
def centralCharge {p q : ℕ} (μ : UnitaryKWeight p q) : ℤ :=
  (∑ i : Fin p, μ.posWeight i) + (∑ j : Fin q, μ.negWeight j)
@[scoped simp] theorem centralCharge_zero {p q : ℕ} :
    centralCharge (0 : UnitaryKWeight p q) = 0 := by simp [centralCharge]
theorem centralCharge_add {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    centralCharge (μ + ν) = centralCharge μ + centralCharge ν := by
  simp only [centralCharge, posWeight_add, negWeight_add, Pi.add_apply, Finset.sum_add_distrib]
  ring
@[scoped simp] theorem centralCharge_neg {p q : ℕ} (μ : UnitaryKWeight p q) :
    centralCharge (-μ) = -centralCharge μ := by
  simp only [centralCharge, posWeight_neg, negWeight_neg, Pi.neg_apply, Finset.sum_neg_distrib]
  ring
/-- Contragredient highest weight $\mu^\vee = (-\mu^+_{\mathrm{rev}}, -\mu^-_{\mathrm{rev}})$. -/
def contragredientWeight {p q : ℕ} (μ : UnitaryKWeight p q) : UnitaryKWeight p q :=
  ⟨fun i => -μ.posWeight i.rev, fun j => -μ.negWeight j.rev⟩
@[scoped simp] theorem contragredientWeight_involutive {p q : ℕ} (μ : UnitaryKWeight p q) :
    contragredientWeight (contragredientWeight μ) = μ :=
  unitaryKWeight_ext (funext fun i => by simp [contragredientWeight])
    (funext fun j => by simp [contragredientWeight])
theorem contragredientWeight_add {p q : ℕ} (μ ν : UnitaryKWeight p q) :
    contragredientWeight (μ + ν) = contragredientWeight μ + contragredientWeight ν :=
  unitaryKWeight_ext (funext fun _ => by
    simp only [contragredientWeight, posWeight_add, Pi.add_apply]
    ring) (funext fun _ => by
    simp only [contragredientWeight, negWeight_add, Pi.add_apply]
    ring)
theorem centralCharge_contragredient {p q : ℕ} (μ : UnitaryKWeight p q) :
    centralCharge (contragredientWeight μ) = -centralCharge μ := by
  simp only [centralCharge, contragredientWeight, Finset.sum_neg_distrib]
  have hp : (∑ x : Fin p, μ.posWeight x.rev) = ∑ x : Fin p, μ.posWeight x :=
    Equiv.sum_comp Fin.revPerm μ.posWeight
  have hq : (∑ x : Fin q, μ.negWeight x.rev) = ∑ x : Fin q, μ.negWeight x :=
    Equiv.sum_comp Fin.revPerm μ.negWeight
  rw [hp, hq]
  ring
/-- Contragredient duality preserves the dominant chamber of $U(p) \times U(q)$. -/
theorem isDominantKWeight_contragredient_iff {p q : ℕ} (μ : UnitaryKWeight p q) :
    IsDominantKWeight (contragredientWeight μ) ↔ IsDominantKWeight μ := by
  refine ⟨fun h => ?_, fun h =>
    ⟨fun _ _ hij => neg_le_neg (h.1 (Fin.rev_le_rev.mpr hij)),
     fun _ _ hij => neg_le_neg (h.2 (Fin.rev_le_rev.mpr hij))⟩⟩
  have h1 : IsDominantKWeight (contragredientWeight (contragredientWeight μ)) :=
    ⟨fun _ _ hij => neg_le_neg (h.1 (Fin.rev_le_rev.mpr hij)),
     fun _ _ hij => neg_le_neg (h.2 (Fin.rev_le_rev.mpr hij))⟩
  simpa using h1

/-! ### 2. Compact Positive Roots, Half-Sum $2\rho_c$, Killing Pairing, and Weyl Dimension -/
/-- Compact root vector $e^+_i - e^+_{i'}$ inside the $U(p)$ block. -/
def compactPosRoot (p q : ℕ) (i i' : Fin p) : UnitaryKWeight p q :=
  ⟨fun k => (if k = i then 1 else 0) - (if k = i' then 1 else 0), fun _ => 0⟩
/-- Compact root vector $e^-_j - e^-_{j'}$ inside the $U(q)$ block. -/
def compactNegRoot (p q : ℕ) (j j' : Fin q) : UnitaryKWeight p q :=
  ⟨fun _ => 0, fun k => (if k = j then 1 else 0) - (if k = j' then 1 else 0)⟩
/-- Doubled half-sum $2\rho_c$ of positive compact roots of $K = U(p) \times U(q)$,
with integer coordinates $(p - 1 - 2i)_{0 \le i < p}$ and $(q - 1 - 2j)_{0 \le j < q}$. -/
def twoRhoCompact (p q : ℕ) : UnitaryKWeight p q :=
  ⟨fun i => (p : ℤ) - 1 - 2 * (i : ℤ), fun j => (q : ℤ) - 1 - 2 * (j : ℤ)⟩
private theorem sum_fin_int (n : ℕ) : 2 * (∑ i : Fin n, (i : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith
private theorem sum_fin_sq_int (n : ℕ) :
    6 * (∑ i : Fin n, (i : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith
private theorem sum_twoRho_block_eq_zero (n : ℕ) :
    (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ))) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  linarith [sum_fin_int n]
private theorem sum_twoRho_block_sq (n : ℕ) :
    3 * (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) ^ 2) = (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  have hexp : ∀ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) ^ 2 =
      ((n : ℤ) - 1) ^ 2 - 4 * ((n : ℤ) - 1) * (i : ℤ) + 4 * (i : ℤ) ^ 2 := fun _ => by ring
  have h6 : 6 * (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) ^ 2) =
      2 * ((n : ℤ) * ((n : ℤ) ^ 2 - 1)) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have key : 6 * ((n : ℤ) * ((n : ℤ) - 1) ^ 2 - 4 * ((n : ℤ) - 1) * (∑ i : Fin n, (i : ℤ)) +
        4 * (∑ i : Fin n, (i : ℤ) ^ 2)) =
        6 * ((n : ℤ) * ((n : ℤ) - 1) ^ 2) - 12 * ((n : ℤ) - 1) * (2 * ∑ i : Fin n, (i : ℤ)) +
        4 * (6 * ∑ i : Fin n, (i : ℤ) ^ 2) := by ring
    rw [key, sum_fin_int n, sum_fin_sq_int n]
    ring
  linarith
private theorem sum_compact_root_coord (m : ℕ) (k : Fin m) :
    (∑ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun x => x.1 < x.2),
      ((if k = ij.1 then (1 : ℤ) else 0) - (if k = ij.2 then 1 else 0))) =
    (m : ℤ) - 1 - 2 * (k : ℤ) := by
  have hlt_card : ((Finset.univ.filter (fun i : Fin m => i < k)).card : ℤ) = (k : ℤ) := by
    have hbij : (Finset.univ.filter (fun i : Fin m => i < k)).card =
        (Finset.univ : Finset (Fin k.val)).card :=
      Finset.card_bij (fun i hi => (⟨i.val, Fin.lt_def.mp (Finset.mem_filter.mp hi).2⟩ : Fin k.val))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨(⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ : Fin m),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr j.isLt⟩, Fin.ext rfl⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hbij
    exact_mod_cast hbij
  have hgt_card :
      ((Finset.univ.filter (fun i : Fin m => k < i)).card : ℤ) = (m : ℤ) - 1 - (k : ℤ) := by
    have hpart : (Finset.univ : Finset (Fin m)).card =
        (Finset.univ.filter (fun i : Fin m => i < k)).card +
        (insert k (Finset.univ.filter (fun i : Fin m => k < i))).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hi1 hi2 => by
        rcases Finset.mem_insert.mp hi2 with rfl | hi2'
        · exact lt_irrefl _ (Finset.mem_filter.mp hi1).2
        · exact lt_asymm (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2').2)]
      congr 1
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        true_and, true_iff, Fin.lt_def, Fin.ext_iff]
      omega
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ, Fintype.card_fin] at hpart
    omega
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc1 : ((Finset.univ.filter (fun x : Fin m × Fin m => x.1 < x.2)).filter
      (fun x => k = x.1)).card = (Finset.univ.filter (fun i' : Fin m => k < i')).card :=
    Finset.card_bij (fun ij _ => ij.2)
      (fun ij hij => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
        exact hij.2 ▸ hij.1)
      (fun _ h₁ _ h₂ h => Prod.ext ((Finset.mem_filter.mp h₁).2.symm.trans
        (Finset.mem_filter.mp h₂).2) h)
      (fun i' hi' => ⟨(k, i'), by simpa using hi', rfl⟩)
  have hc2 : ((Finset.univ.filter (fun x : Fin m × Fin m => x.1 < x.2)).filter
      (fun x => k = x.2)).card = (Finset.univ.filter (fun i : Fin m => i < k)).card :=
    Finset.card_bij (fun ij _ => ij.1)
      (fun ij hij => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
        exact hij.2 ▸ hij.1)
      (fun _ h₁ _ h₂ h => Prod.ext h ((Finset.mem_filter.mp h₁).2.symm.trans
        (Finset.mem_filter.mp h₂).2))
      (fun i hi => ⟨(i, k), by simpa using hi, rfl⟩)
  rw [hc1, hc2, hgt_card, hlt_card]
  ring
private theorem posWeight_finset_sum {r s : ℕ} {α : Type*} (S : Finset α)
    (f : α → UnitaryKWeight r s) (k : Fin r) :
    (∑ x ∈ S, f x).posWeight k = ∑ x ∈ S, (f x).posWeight k := by
  induction S using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]
private theorem negWeight_finset_sum {r s : ℕ} {α : Type*} (S : Finset α)
    (f : α → UnitaryKWeight r s) (k : Fin s) :
    (∑ x ∈ S, f x).negWeight k = ∑ x ∈ S, (f x).negWeight k := by
  induction S using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]
/-- Coordinate identity expressing `twoRhoCompact p q` as the sum over all positive compact roots
$e^+_i - e^+_{i'}$ ($i < i'$) and $e^-_j - e^-_{j'}$ ($j < j'$). -/
theorem twoRhoCompact_eq_sum_compactRoots (p q : ℕ) :
    twoRhoCompact p q =
      (∑ ij ∈ (Finset.univ : Finset (Fin p × Fin p)).filter (fun x => x.1 < x.2),
        compactPosRoot p q ij.1 ij.2) +
      (∑ jk ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun y => y.1 < y.2),
        compactNegRoot p q jk.1 jk.2) := by
  ext k
  · rw [posWeight_add, Pi.add_apply, posWeight_finset_sum, posWeight_finset_sum]
    simp only [compactPosRoot, compactNegRoot, Finset.sum_const_zero, add_zero, twoRhoCompact]
    exact (sum_compact_root_coord p k).symm
  · rw [negWeight_add, Pi.add_apply, negWeight_finset_sum, negWeight_finset_sum]
    simp only [compactPosRoot, compactNegRoot, Finset.sum_const_zero, zero_add, twoRhoCompact]
    exact (sum_compact_root_coord q k).symm
/-- The coordinates of $2\rho_c^+$ sum to zero. -/
@[scoped simp] theorem sum_posWeight_twoRhoCompact (p q : ℕ) :
    (∑ i : Fin p, (twoRhoCompact p q).posWeight i) = 0 := sum_twoRho_block_eq_zero p
/-- The coordinates of $2\rho_c^-$ sum to zero. -/
@[scoped simp] theorem sum_negWeight_twoRhoCompact (p q : ℕ) :
    (∑ j : Fin q, (twoRhoCompact p q).negWeight j) = 0 := sum_twoRho_block_eq_zero q
/-- The doubled compact half-sum $2\rho_c$ has zero total central charge. -/
@[scoped simp] theorem centralCharge_twoRhoCompact (p q : ℕ) :
    centralCharge (twoRhoCompact p q) = 0 := by simp [centralCharge]
/-- Reversal antisymmetry of $2\rho_c$ on the positive block. -/
theorem posWeight_twoRhoCompact_rev {p q : ℕ} (i : Fin p) :
    (twoRhoCompact p q).posWeight i.rev = -(twoRhoCompact p q).posWeight i := by
  simp only [twoRhoCompact, Fin.val_rev]
  have hi : i.val + 1 ≤ p := i.isLt
  omega
/-- Reversal antisymmetry of $2\rho_c$ on the negative block. -/
theorem negWeight_twoRhoCompact_rev {p q : ℕ} (j : Fin q) :
    (twoRhoCompact p q).negWeight j.rev = -(twoRhoCompact p q).negWeight j := by
  simp only [twoRhoCompact, Fin.val_rev]
  have hj : j.val + 1 ≤ q := j.isLt
  omega
/-- The doubled compact half-sum $2\rho_c$ is self-contragredient: $(2\rho_c)^\vee = 2\rho_c$. -/
@[scoped simp] theorem contragredientWeight_twoRhoCompact (p q : ℕ) :
    contragredientWeight (twoRhoCompact p q) = twoRhoCompact p q :=
  unitaryKWeight_ext (funext fun i => by simp [contragredientWeight, posWeight_twoRhoCompact_rev])
    (funext fun j => by simp [contragredientWeight, negWeight_twoRhoCompact_rev])
/-- The doubled compact half-sum $2\rho_c$ is strictly dominant on each block. -/
theorem isStrictlyDominantKWeight_twoRhoCompact (p q : ℕ) :
    IsStrictlyDominantKWeight (twoRhoCompact p q) :=
  ⟨fun i₁ i₂ hij => by
    simp only [twoRhoCompact]
    linarith [show (i₁ : ℤ) < (i₂ : ℤ) by exact_mod_cast hij],
   fun j₁ j₂ hij => by
    simp only [twoRhoCompact]
    linarith [show (j₁ : ℤ) < (j₂ : ℤ) by exact_mod_cast hij]⟩
/-- Vogan-shifted integral weight $\lambda(\mu) = \mu + 2\rho_c$. -/
def voganShiftedWeight {p q : ℕ} (μ : UnitaryKWeight p q) : UnitaryKWeight p q :=
  μ + twoRhoCompact p q
/-- Shifting by $2\rho_c$ is injective on $K$-weights. -/
theorem voganShiftedWeight_injective {p q : ℕ} :
    Function.Injective (@voganShiftedWeight p q) := fun _ _ h => add_right_cancel h
/-- Shifting by $2\rho_c$ commutes with contragredient duality. -/
@[scoped simp] theorem contragredientWeight_voganShifted {p q : ℕ} (μ : UnitaryKWeight p q) :
    contragredientWeight (voganShiftedWeight μ) =
      voganShiftedWeight (contragredientWeight μ) := by
  rw [voganShiftedWeight, contragredientWeight_add, contragredientWeight_twoRhoCompact,
    voganShiftedWeight]
/-- For every dominant $K$-weight $\mu$, $\mu + 2\rho_c$ is strictly dominant on each block. -/
theorem isStrictlyDominantKWeight_voganShifted {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) : IsStrictlyDominantKWeight (voganShiftedWeight μ) := by
  have h2 := isStrictlyDominantKWeight_twoRhoCompact p q
  exact ⟨fun _ _ hij => add_lt_add_of_le_of_lt (hμ.1 hij.le) (h2.1 hij),
         fun _ _ hij => add_lt_add_of_le_of_lt (hμ.2 hij.le) (h2.2 hij)⟩
/-- Scalar Killing-trace bilinear form on $(C^p) \times (C^q)$. -/
def killingPairing (C : Type*) [CommRing C] {p q : ℕ} (x y : (Fin p → C) × (Fin q → C)) : C :=
  (∑ i : Fin p, x.1 i * y.1 i) + (∑ j : Fin q, x.2 j * y.2 j)
/-- Canonical scalar embedding of an integral compact weight into $(C^p) \times (C^q)$. -/
def embedKWeight (C : Type*) [CommRing C] {p q : ℕ}
    (μ : UnitaryKWeight p q) : (Fin p → C) × (Fin q → C) :=
  (fun i => (μ.posWeight i : C), fun j => (μ.negWeight j : C))
/-- Integral Killing-trace pairing $\langle \mu, \nu \rangle_C$ valued in a commutative ring $C$. -/
def weightPairing (C : Type*) [CommRing C] {p q : ℕ} (μ ν : UnitaryKWeight p q) : C :=
  killingPairing C (embedKWeight C μ) (embedKWeight C ν)
/-- Exact compact half-sum $\rho_c = \tfrac{1}{2}(2\rho_c)$ over `[Field C] [CharZero C]`. -/
def rhoCompact (C : Type*) [Field C] [CharZero C] (p q : ℕ) : (Fin p → C) × (Fin q → C) :=
  (fun i => ⅟(2 : C) * ((twoRhoCompact p q).posWeight i : C),
   fun j => ⅟(2 : C) * ((twoRhoCompact p q).negWeight j : C))
theorem weightPairing_comm (C : Type*) [CommRing C] {p q : ℕ}
    (μ ν : UnitaryKWeight p q) : weightPairing C μ ν = weightPairing C ν μ := by
  simp only [weightPairing, killingPairing, mul_comm]
@[scoped simp] theorem weightPairing_intCast (C : Type*) [CommRing C] {p q : ℕ}
    (μ ν : UnitaryKWeight p q) : ((weightPairing ℤ μ ν : ℤ) : C) = weightPairing C μ ν := by
  simp [weightPairing, killingPairing, embedKWeight]
theorem weightPairing_add_left (C : Type*) [CommRing C] {p q : ℕ}
    (μ₁ μ₂ ν : UnitaryKWeight p q) :
    weightPairing C (μ₁ + μ₂) ν = weightPairing C μ₁ ν + weightPairing C μ₂ ν := by
  simp only [weightPairing, killingPairing, embedKWeight, posWeight_add, negWeight_add,
    Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring
theorem weightPairing_add_right (C : Type*) [CommRing C] {p q : ℕ}
    (μ ν₁ ν₂ : UnitaryKWeight p q) :
    weightPairing C μ (ν₁ + ν₂) = weightPairing C μ ν₁ + weightPairing C μ ν₂ := by
  rw [weightPairing_comm, weightPairing_add_left, weightPairing_comm C ν₁, weightPairing_comm C ν₂]
/-- Contragredient involution is an orthogonal isometry for `weightPairing`. -/
@[scoped simp] theorem weightPairing_contragredient (C : Type*) [CommRing C] {p q : ℕ}
    (μ ν : UnitaryKWeight p q) :
    weightPairing C (contragredientWeight μ) (contragredientWeight ν) = weightPairing C μ ν := by
  simp only [weightPairing, killingPairing, embedKWeight, contragredientWeight,
    Int.cast_neg, neg_mul_neg]
  have hp : (∑ x : Fin p, (μ.posWeight x.rev : C) * (ν.posWeight x.rev : C)) =
      ∑ i : Fin p, (μ.posWeight i : C) * (ν.posWeight i : C) :=
    Equiv.sum_comp Fin.revPerm (fun i => (μ.posWeight i : C) * (ν.posWeight i : C))
  have hq : (∑ x : Fin q, (μ.negWeight x.rev : C) * (ν.negWeight x.rev : C)) =
      ∑ j : Fin q, (μ.negWeight j : C) * (ν.negWeight j : C) :=
    Equiv.sum_comp Fin.revPerm (fun j => (μ.negWeight j : C) * (ν.negWeight j : C))
  rw [hp, hq]
/-- Doubling `rhoCompact C p q` recovers the embedded integer vector `twoRhoCompact p q`. -/
theorem two_mul_rhoCompact_coord (C : Type*) [Field C] [CharZero C] (p q : ℕ) :
    ((fun i => (2 : C) * (rhoCompact C p q).1 i),
     (fun j => (2 : C) * (rhoCompact C p q).2 j)) = embedKWeight C (twoRhoCompact p q) := by
  ext i
  · simp [rhoCompact, embedKWeight]
  · simp [rhoCompact, embedKWeight]
/-- Exact closed polynomial formula
$\|2\rho_c\|^2 = \tfrac{1}{3}\bigl(p(p^2 - 1) + q(q^2 - 1)\bigr)$ over `[Field C] [CharZero C]`. -/
theorem weightPairing_twoRhoCompact_closed (C : Type*) [Field C] [CharZero C] (p q : ℕ) :
    weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) =
      ⅟(3 : C) * ((p : C) * ((p : C) ^ 2 - 1) + (q : C) * ((q : C) ^ 2 - 1)) := by
  have hint : 3 * weightPairing ℤ (twoRhoCompact p q) (twoRhoCompact p q) =
      (p : ℤ) * ((p : ℤ) ^ 2 - 1) + (q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
    simp only [weightPairing, killingPairing, embedKWeight, twoRhoCompact, Int.cast_id, ← sq]
    linarith [sum_twoRho_block_sq p, sum_twoRho_block_sq q]
  have hcast : (3 : C) * weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) =
      (p : C) * ((p : C) ^ 2 - 1) + (q : C) * ((q : C) ^ 2 - 1) := by
    rw [← weightPairing_intCast C]
    exact_mod_cast hint
  calc
    weightPairing C (twoRhoCompact p q) (twoRhoCompact p q)
      = ⅟(3 : C) * ((3 : C) * weightPairing C (twoRhoCompact p q) (twoRhoCompact p q)) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(3 : C) * ((p : C) * ((p : C) ^ 2 - 1) + (q : C) * ((q : C) ^ 2 - 1)) := by rw [hcast]
private theorem weightPairing_sum_right {p q : ℕ} {α : Type*} (μ : UnitaryKWeight p q)
    (S : Finset α) (f : α → UnitaryKWeight p q) :
    weightPairing ℤ μ (∑ x ∈ S, f x) = ∑ x ∈ S, weightPairing ℤ μ (f x) := by
  induction S using Finset.cons_induction with
  | empty => simp [weightPairing, killingPairing, embedKWeight]
  | cons _ _ _ ih => rw [Finset.sum_cons, weightPairing_add_right, ih, Finset.sum_cons]
/-- Every dominant $K$-weight pairs nonnegatively with $2\rho_c$. -/
theorem weightPairing_twoRhoCompact_nonneg {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) : 0 ≤ weightPairing ℤ μ (twoRhoCompact p q) := by
  rw [twoRhoCompact_eq_sum_compactRoots, weightPairing_add_right,
    weightPairing_sum_right, weightPairing_sum_right]
  refine add_nonneg (Finset.sum_nonneg fun ij hij => ?_) (Finset.sum_nonneg fun jk hjk => ?_)
  · simp only [weightPairing, killingPairing, embedKWeight, compactPosRoot, Int.cast_id,
      mul_zero, Finset.sum_const_zero, add_zero, mul_sub, mul_ite, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sub_nonneg.mpr (hμ.1 (Finset.mem_filter.mp hij).2.le)
  · simp only [weightPairing, killingPairing, embedKWeight, compactNegRoot, Int.cast_id,
      mul_zero, Finset.sum_const_zero, zero_add, mul_sub, mul_ite, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact sub_nonneg.mpr (hμ.2 (Finset.mem_filter.mp hjk).2.le)
/-- Single positive-root Weyl factor $\frac{(\mu_i - \mu_j) + (j - i)}{j - i}$ for $i < j$
(and $1$ otherwise), constructed via `Units.mk0` without unguarded division. -/
def weylRootFactor (C : Type*) [Field C] [CharZero C] {n : ℕ}
    (w : Fin n → ℤ) (ij : Fin n × Fin n) : C :=
  if h : ij.1 < ij.2 then
    (((w ij.1 - w ij.2 : ℤ) : C) + (((ij.2 : ℤ) - (ij.1 : ℤ) : ℤ) : C)) *
      (Units.mk0 (((ij.2 : ℤ) - (ij.1 : ℤ) : ℤ) : C)
        (Int.cast_ne_zero.mpr (ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp h)))))).inv
  else 1
/-- Every positive-root Weyl factor of the zero weight evaluates to $1$. -/
@[scoped simp] theorem weylRootFactor_zero (C : Type*) [Field C] [CharZero C] {n : ℕ}
    (ij : Fin n × Fin n) : weylRootFactor C (0 : Fin n → ℤ) ij = 1 := by
  simp only [weylRootFactor, Pi.zero_apply, sub_zero, Int.cast_zero, zero_add]
  split_ifs with h
  · exact (Units.mk0 _ _).val_inv
  · rfl
/-- Weyl dimension $\dim V_\mu$ of the irreducible $K = U(p) \times U(q)$-representation of
highest weight $\mu$, evaluated in any characteristic-zero field $C$. -/
def weylDimension (C : Type*) [Field C] [CharZero C] {p q : ℕ} (μ : UnitaryKWeight p q) : C :=
  (∏ ij : Fin p × Fin p, weylRootFactor C μ.posWeight ij) *
    (∏ jk : Fin q × Fin q, weylRootFactor C μ.negWeight jk)
/-- The trivial $K$-weight $0$ has Weyl dimension $1$. -/
@[scoped simp] theorem weylDimension_zero (C : Type*) [Field C] [CharZero C] (p q : ℕ) :
    weylDimension C (0 : UnitaryKWeight p q) = 1 := by simp [weylDimension]
/-- Contragredient duality preserves the Weyl dimension: $\dim V_{\mu^\vee} = \dim V_\mu$. -/
theorem weylDimension_contragredient (C : Type*) [Field C] [CharZero C] {p q : ℕ}
    (μ : UnitaryKWeight p q) : weylDimension C (contragredientWeight μ) = weylDimension C μ := by
  have block_eq : ∀ {n : ℕ} (w : Fin n → ℤ),
      (∏ ij : Fin n × Fin n, weylRootFactor C (fun i => -w i.rev) ij) =
      (∏ ij : Fin n × Fin n, weylRootFactor C w ij) := by
    intro n w
    let e := (Equiv.prodComm (Fin n) (Fin n)).trans (Fin.revPerm.prodCongr Fin.revPerm)
    rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun ij _ => ?_
    change weylRootFactor C (fun i => -w i.rev) (ij.2.rev, ij.1.rev) = weylRootFactor C w ij
    by_cases h : ij.1 < ij.2
    · have hrev : ij.2.rev < ij.1.rev := Fin.rev_lt_rev.mpr h
      simp only [weylRootFactor, h, hrev, ↓reduceDIte, Fin.rev_rev]
      have hgap : ((ij.1.rev : ℤ) - (ij.2.rev : ℤ)) = ((ij.2 : ℤ) - (ij.1 : ℤ)) := by
        simp only [Fin.val_rev]
        have h1 := ij.1.isLt
        have h2 := ij.2.isLt
        omega
      have hu : (Units.mk0 (((ij.1.rev : ℤ) - (ij.2.rev : ℤ) : ℤ) : C)
            (Int.cast_ne_zero.mpr (ne_of_gt (sub_pos.mpr
              (Nat.cast_lt.mpr (Fin.lt_def.mp hrev)))))).inv =
          (Units.mk0 (((ij.2 : ℤ) - (ij.1 : ℤ) : ℤ) : C)
            (Int.cast_ne_zero.mpr (ne_of_gt (sub_pos.mpr
              (Nat.cast_lt.mpr (Fin.lt_def.mp h)))))).inv :=
        congrArg Units.inv (Units.ext (congrArg (Int.cast (R := C)) hgap))
      rw [show -w ij.2 - -w ij.1 = w ij.1 - w ij.2 by ring, hu]
      push_cast [hgap]
      rfl
    · simp [weylRootFactor, h, show ¬ ij.2.rev < ij.1.rev from fun hr => h (Fin.rev_lt_rev.mp hr)]
  simp only [weylDimension, contragredientWeight, block_eq]
private theorem one_le_finset_prod {C : Type*} [Field C] [LinearOrder C] [IsStrictOrderedRing C]
    {α : Type*} (S : Finset α) (f : α → C) (hf : ∀ x ∈ S, 1 ≤ f x) : 1 ≤ ∏ x ∈ S, f x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a T _ ih =>
    rw [Finset.prod_cons, ← one_mul (1 : C)]
    exact mul_le_mul (hf a (Finset.mem_cons_self a T))
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb)) zero_le_one
      (zero_le_one.trans (hf a (Finset.mem_cons_self a T)))
/-- Over an ordered field, every dominant $K$-weight has Weyl dimension at least $1$. -/
theorem one_le_weylDimension_of_dominant (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) : 1 ≤ weylDimension C μ := by
  have fac_ge_one : ∀ {n : ℕ} {w : Fin n → ℤ} (_ : Antitone w) (ij : Fin n × Fin n),
      1 ≤ weylRootFactor C w ij := by
    intro n w hw ij
    simp only [weylRootFactor]
    split_ifs with h
    · let g : C := (((ij.2 : ℤ) - (ij.1 : ℤ) : ℤ) : C)
      have hgpos : 0 < g := Int.cast_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp h)))
      let u : Cˣ := Units.mk0 g
        (Int.cast_ne_zero.mpr (ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp h)))))
      have huinv_pos : 0 < u.inv := by
        by_contra hle
        have hmul : g * u.inv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hgpos.le (not_lt.mp hle)
        have hval : g * u.inv = 1 := u.val_inv
        exact not_lt_of_ge (hval ▸ hmul) zero_lt_one
      have hdiff : 0 ≤ (((w ij.1 - w ij.2 : ℤ) : C)) :=
        Int.cast_nonneg (sub_nonneg.mpr (hw h.le))
      exact u.val_inv.symm.trans_le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hdiff) huinv_pos.le)
    · exact le_rfl
  have hp := one_le_finset_prod Finset.univ _ (fun ij _ => fac_ge_one hμ.1 ij)
  have hq := one_le_finset_prod Finset.univ _ (fun jk _ => fac_ge_one hμ.2 jk)
  rw [weylDimension, ← one_mul (1 : C)]
  exact mul_le_mul hp hq zero_le_one (zero_le_one.trans hp)

/-! ### 3. Compact Weyl Group $S_p \times S_q$, Invariance, and Chamber Minimization -/
/-- Left action of the compact Weyl group $W_K = S_p \times S_q$ on `UnitaryKWeight p q`. -/
def weylAct {p q : ℕ} (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (μ : UnitaryKWeight p q) : UnitaryKWeight p q :=
  ⟨fun i => μ.posWeight (w.1.symm i), fun j => μ.negWeight (w.2.symm j)⟩
@[scoped simp] theorem weylAct_one {p q : ℕ} (μ : UnitaryKWeight p q) :
    weylAct (1 : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) μ = μ := unitaryKWeight_ext rfl rfl
theorem weylAct_mul {p q : ℕ}
    (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (μ : UnitaryKWeight p q) :
    weylAct (w₁ * w₂) μ = weylAct w₁ (weylAct w₂ μ) := unitaryKWeight_ext rfl rfl
@[scoped simp] theorem centralCharge_weylAct {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (μ : UnitaryKWeight p q) :
    centralCharge (weylAct w μ) = centralCharge μ := by
  simp only [centralCharge, weylAct]
  rw [Equiv.sum_comp w.1.symm μ.posWeight, Equiv.sum_comp w.2.symm μ.negWeight]
/-- Compact Weyl group orthogonal invariance of `weightPairing`. -/
@[scoped simp] theorem weightPairing_weylAct (C : Type*) [CommRing C] {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (μ ν : UnitaryKWeight p q) :
    weightPairing C (weylAct w μ) (weylAct w ν) = weightPairing C μ ν := by
  simp only [weightPairing, killingPairing, embedKWeight, weylAct]
  rw [Equiv.sum_comp w.1.symm (fun i => (μ.posWeight i : C) * (ν.posWeight i : C)),
      Equiv.sum_comp w.2.symm (fun j => (μ.negWeight j : C) * (ν.negWeight j : C))]
private theorem antitone_monovary {n : ℕ} {f g : Fin n → ℤ}
    (hf : Antitone f) (hg : Antitone g) : Monovary f g := fun _ _ hij =>
  hf (le_of_lt (lt_of_not_ge fun hle => not_le_of_gt hij (hg hle)))
private theorem antitone_comp_perm_eq_self {n : ℕ} {f : Fin n → ℤ}
    {σ : Equiv.Perm (Fin n)} (hf : Antitone f) (hfσ : Antitone (f ∘ σ)) : f ∘ σ = f := by
  have step : ∀ {g : Fin n → ℤ} {τ : Equiv.Perm (Fin n)},
      Antitone g → Antitone (g ∘ τ) → ∀ i : Fin n, g i ≤ g (τ i) := by
    intro g τ hg hgτ i
    by_contra hlt
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => g i ≤ g k)
    let S₂ : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => g i ≤ g (τ k))
    let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k ≤ i)
    have hcard : S₂.card = S₁.card :=
      Finset.card_bij (fun k _ => τ k) (fun _ hk => by simpa [S₂, S₁] using hk)
        (fun _ _ _ _ h => τ.injective h)
        (fun m hm => ⟨τ.symm m, by simpa [S₁, S₂] using hm, τ.apply_symm_apply m⟩)
    have hT_sub : T ⊆ S₁ := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hg (Finset.mem_filter.mp hk).2⟩
    have hS₂_ssub : S₂ ⊂ T := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k hk => by
        simp only [S₂, T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hgt
        have hle : g (τ k) ≤ g (τ i) := hgτ (not_le.mp hgt).le
        linarith [not_le.mp hlt],
       fun heq => by
        have hiT : i ∈ S₂ := heq.symm ▸ (by simp [T] : i ∈ T)
        linarith [(Finset.mem_filter.mp hiT).2, not_le.mp hlt]⟩
    have hlt_card := lt_of_lt_of_le (Finset.card_lt_card hS₂_ssub) (Finset.card_le_card hT_sub)
    omega
  ext i
  have h1 : f i ≤ f (σ i) := step hf hfσ i
  have hf_back : Antitone ((f ∘ σ) ∘ σ.symm) := fun a b hab => by
    simpa only [Function.comp_apply, σ.apply_symm_apply] using hf hab
  have h2 : f (σ i) ≤ f (σ (σ.symm i)) := step hfσ hf_back i
  rw [σ.apply_symm_apply] at h2
  exact le_antisymm h2 h1
/-- **Dominant-chamber rearrangement inequality**: for dominant $K$-weights $\nu, \mu$ and any
$w \in S_p \times S_q$, one has $\langle w\nu, \mu \rangle \le \langle \nu, \mu \rangle$. -/
theorem weightPairing_weylAct_le_of_dominant (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {ν μ : UnitaryKWeight p q}
    (hν : IsDominantKWeight ν) (hμ : IsDominantKWeight μ) :
    weightPairing C (weylAct w ν) μ ≤ weightPairing C ν μ := by
  have hint : weightPairing ℤ (weylAct w ν) μ ≤ weightPairing ℤ ν μ := by
    simp only [weightPairing, killingPairing, embedKWeight, weylAct, Int.cast_id]
    exact add_le_add
      ((antitone_monovary hν.1 hμ.1).sum_comp_perm_mul_le_sum_mul (σ := w.1.symm))
      ((antitone_monovary hν.2 hμ.2).sum_comp_perm_mul_le_sum_mul (σ := w.2.symm))
  rw [← weightPairing_intCast C, ← weightPairing_intCast C]
  exact_mod_cast hint
/-- **Strict chamber maximization**: if $\nu$ is dominant, $\mu$ is strictly dominant on each block,
and $w\nu \ne \nu$, then $\langle w\nu, \mu \rangle < \langle \nu, \mu \rangle$. -/
theorem weightPairing_weylAct_lt_of_strict (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {ν μ : UnitaryKWeight p q}
    (hν : IsDominantKWeight ν) (hμ : IsStrictlyDominantKWeight μ) (hne : weylAct w ν ≠ ν) :
    weightPairing C (weylAct w ν) μ < weightPairing C ν μ := by
  have block_lt : ∀ {n : ℕ} {f g : Fin n → ℤ} {σ : Equiv.Perm (Fin n)},
      Antitone f → StrictAnti g → f ∘ σ ≠ f →
      (∑ i : Fin n, f (σ i) * g i) < ∑ i : Fin n, f i * g i := by
    intro n f g σ hf hg hneq
    rw [(antitone_monovary hf hg.antitone).sum_comp_perm_mul_lt_sum_mul_iff]
    refine fun hmono => hneq (antitone_comp_perm_eq_self hf (fun i j hij => ?_))
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hmono (hg hlt)
  have hpos_le :=
    (antitone_monovary hν.1 hμ.1.antitone).sum_comp_perm_mul_le_sum_mul (σ := w.1.symm)
  have hneg_le :=
    (antitone_monovary hν.2 hμ.2.antitone).sum_comp_perm_mul_le_sum_mul (σ := w.2.symm)
  have hint : weightPairing ℤ (weylAct w ν) μ < weightPairing ℤ ν μ := by
    simp only [weightPairing, killingPairing, embedKWeight, weylAct, Int.cast_id]
    by_cases hp : ν.posWeight ∘ w.1.symm = ν.posWeight
    · exact add_lt_add_of_le_of_lt hpos_le
        (block_lt hν.2 hμ.2 (fun hq => hne (unitaryKWeight_ext hp hq)))
    · exact add_lt_add_of_lt_of_le (block_lt hν.1 hμ.1 hp) hneg_le
  rw [← weightPairing_intCast C, ← weightPairing_intCast C]
  exact_mod_cast hint

/-! ### 4. The Vogan Norm $\|\mu\|_V = \langle \mu + 2\rho_c, \mu + 2\rho_c \rangle$ -/
/-- Integer Vogan norm $\|\mu\|_V = \langle \mu + 2\rho_c, \mu + 2\rho_c \rangle$. -/
def intVoganNorm {p q : ℕ} (μ : UnitaryKWeight p q) : ℤ :=
  weightPairing ℤ (voganShiftedWeight μ) (voganShiftedWeight μ)
/-- Scalar Vogan norm $\|\mu\|_{V, C} = \langle \mu + 2\rho_c, \mu + 2\rho_c \rangle_C$. -/
def voganNorm (C : Type*) [CommRing C] {p q : ℕ} (μ : UnitaryKWeight p q) : C :=
  weightPairing C (voganShiftedWeight μ) (voganShiftedWeight μ)
@[scoped simp] theorem voganNorm_eq_intCast (C : Type*) [CommRing C] {p q : ℕ}
    (μ : UnitaryKWeight p q) : voganNorm C μ = (intVoganNorm μ : C) :=
  (weightPairing_intCast C (voganShiftedWeight μ) (voganShiftedWeight μ)).symm
/-- Exact expansion $\|\mu\|_V = \|\mu\|^2 + 4\langle \mu, \rho_c \rangle + 4\|\rho_c\|^2$. -/
theorem voganNorm_eq_expansion (C : Type*) [Field C] [CharZero C] {p q : ℕ}
    (μ : UnitaryKWeight p q) :
    voganNorm C μ = weightPairing C μ μ +
      4 * killingPairing C (embedKWeight C μ) (rhoCompact C p q) +
      4 * killingPairing C (rhoCompact C p q) (rhoCompact C p q) := by
  simp only [voganNorm, voganShiftedWeight]
  rw [weightPairing_add_left, weightPairing_add_right, weightPairing_add_right,
    weightPairing_comm C (twoRhoCompact p q) μ]
  have h4 : ∀ a z : C, (4 : C) * (a * (⅟(2 : C) * z)) = 2 * (a * z) := fun a z => by
    rw [show (4 : C) * (a * (⅟(2 : C) * z)) = 2 * (a * ((2 * ⅟(2 : C)) * z)) by ring,
      mul_invOf_self, one_mul]
  have hq4 : ∀ z : C, (4 : C) * ((⅟(2 : C) * z) * (⅟(2 : C) * z)) = z * z := fun z => by
    rw [show (4 : C) = 2 * 2 by norm_num,
      show (2 * 2 : C) * ((⅟(2 : C) * z) * (⅟(2 : C) * z)) =
        ((2 * ⅟(2 : C)) * z) * ((2 * ⅟(2 : C)) * z) by ring, mul_invOf_self, one_mul]
  have hmid : 2 * weightPairing C μ (twoRhoCompact p q) =
      4 * killingPairing C (embedKWeight C μ) (rhoCompact C p q) := by
    simp only [weightPairing, killingPairing, embedKWeight, rhoCompact]
    rw [mul_add (4 : C), Finset.mul_sum, Finset.mul_sum, mul_add (2 : C),
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [h4]
  have hrho : weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) =
      4 * killingPairing C (rhoCompact C p q) (rhoCompact C p q) := by
    simp only [weightPairing, killingPairing, embedKWeight, rhoCompact]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hq4]
  calc
    (weightPairing C μ μ + weightPairing C μ (twoRhoCompact p q)) +
        (weightPairing C μ (twoRhoCompact p q) +
          weightPairing C (twoRhoCompact p q) (twoRhoCompact p q))
      = weightPairing C μ μ + 2 * weightPairing C μ (twoRhoCompact p q) +
          weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) := by ring
    _ = weightPairing C μ μ +
          4 * killingPairing C (embedKWeight C μ) (rhoCompact C p q) +
          4 * killingPairing C (rhoCompact C p q) (rhoCompact C p q) := by rw [hmid, hrho]
/-- Contragredient invariance of the Vogan norm: $\|\mu^\vee\|_V = \|\mu\|_V$. -/
@[scoped simp] theorem voganNorm_contragredient (C : Type*) [CommRing C] {p q : ℕ}
    (μ : UnitaryKWeight p q) : voganNorm C (contragredientWeight μ) = voganNorm C μ := by
  rw [voganNorm, ← contragredientWeight_voganShifted, weightPairing_contragredient, voganNorm]
theorem weightPairing_self_nonneg {p q : ℕ} (μ : UnitaryKWeight p q) :
    0 ≤ weightPairing ℤ μ μ := by
  simp only [weightPairing, killingPairing, embedKWeight, Int.cast_id]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (μ.posWeight i))
    (Finset.sum_nonneg fun j _ => mul_self_nonneg (μ.negWeight j))
theorem weightPairing_self_eq_zero_iff {p q : ℕ} (μ : UnitaryKWeight p q) :
    weightPairing ℤ μ μ = 0 ↔ μ = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, weightPairing, killingPairing, embedKWeight]⟩
  simp only [weightPairing, killingPairing, embedKWeight, Int.cast_id] at h
  have hp_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (μ.posWeight i)
  have hq_nn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (μ.negWeight j)
  have hall_p := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (μ.posWeight i))).mp (by linarith)
  have hall_q := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (μ.negWeight j))).mp (by linarith)
  exact unitaryKWeight_ext (funext fun i => mul_self_eq_zero.mp (hall_p i (Finset.mem_univ i)))
    (funext fun j => mul_self_eq_zero.mp (hall_q j (Finset.mem_univ j)))
/-- Nonnegativity of the Vogan norm over any ordered field $C$. -/
theorem voganNorm_nonneg (C : Type*) [Field C] [LinearOrder C] [IsStrictOrderedRing C]
    {p q : ℕ} (μ : UnitaryKWeight p q) : 0 ≤ voganNorm C μ := by
  rw [voganNorm_eq_intCast]
  exact_mod_cast weightPairing_self_nonneg (voganShiftedWeight μ)
/-- Within the compact Weyl orbit of a dominant weight $\mu$, the dominant representative $\mu$
maximizes $\|w\mu + 2\rho_c\|^2$. -/
theorem voganNorm_weylAct_le_of_dominant (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ}
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) : voganNorm C (weylAct w μ) ≤ voganNorm C μ := by
  have expand : ∀ ν : UnitaryKWeight p q, voganNorm C ν =
      weightPairing C ν ν + 2 * weightPairing C ν (twoRhoCompact p q) +
      weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) := fun ν => by
    simp only [voganNorm, voganShiftedWeight]
    rw [weightPairing_add_left, weightPairing_add_right, weightPairing_add_right,
      weightPairing_comm C (twoRhoCompact p q) ν]
    ring
  rw [expand, expand, weightPairing_weylAct]
  linarith [weightPairing_weylAct_le_of_dominant C w hμ
    (isDominantKWeight_of_strict (isStrictlyDominantKWeight_twoRhoCompact p q))]
/-- **Dominant-chamber Vogan norm floor characterization**: for every dominant $K$-weight $\mu$,
$\|2\rho_c\|^2 < \|\mu\|_V$ holds if and only if $\mu \ne 0$. -/
theorem voganNorm_gt_twoRho_sq_iff_ne_zero (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) :
    weightPairing C (twoRhoCompact p q) (twoRhoCompact p q) < voganNorm C μ ↔ μ ≠ 0 := by
  have hexp : intVoganNorm μ - weightPairing ℤ (twoRhoCompact p q) (twoRhoCompact p q) =
      weightPairing ℤ μ μ + 2 * weightPairing ℤ μ (twoRhoCompact p q) := by
    simp only [intVoganNorm, voganShiftedWeight]
    rw [weightPairing_add_left, weightPairing_add_right, weightPairing_add_right,
      weightPairing_comm ℤ (twoRhoCompact p q) μ]
    ring
  have hsq_nn := weightPairing_self_nonneg μ
  have hpair_nn := weightPairing_twoRhoCompact_nonneg hμ
  rw [voganNorm_eq_intCast, ← weightPairing_intCast C]
  norm_cast
  refine ⟨fun hlt h0 => ?_, fun hne => ?_⟩
  · subst h0
    simp [intVoganNorm, voganShiftedWeight] at hlt
  · have hsq_pos : 0 < weightPairing ℤ μ μ :=
      lt_of_le_of_ne hsq_nn (fun h => hne ((weightPairing_self_eq_zero_iff μ).mp h.symm))
    linarith

/-! ### 5. Fine $\theta$-Stable Parabolics $\mathfrak{q}(\mu + 2\rho_c)$ and Root-Cone Growth -/
/-- Holomorphic noncompact root $\beta^+_{i, j} = e^+_i - e^-_j$ in $\mathfrak{p}^+$. -/
def holomorphicNoncompactRoot (p q : ℕ) (i : Fin p) (j : Fin q) : UnitaryKWeight p q :=
  ⟨fun k => if k = i then 1 else 0, fun l => if l = j then -1 else 0⟩
/-- Antiholomorphic noncompact root $\beta^-_{i, j} = -e^+_i + e^-_j$ in $\mathfrak{p}^-$. -/
def antiholomorphicNoncompactRoot (p q : ℕ) (i : Fin p) (j : Fin q) : UnitaryKWeight p q :=
  ⟨fun k => if k = i then -1 else 0, fun l => if l = j then 1 else 0⟩
@[scoped simp] theorem antiholomorphicRoot_eq_neg (p q : ℕ) (i : Fin p) (j : Fin q) :
    antiholomorphicNoncompactRoot p q i j = -holomorphicNoncompactRoot p q i j :=
  unitaryKWeight_ext
    (funext fun _ => by
      simp [antiholomorphicNoncompactRoot, holomorphicNoncompactRoot, apply_ite Neg.neg])
    (funext fun _ => by
      simp [antiholomorphicNoncompactRoot, holomorphicNoncompactRoot, apply_ite Neg.neg])
@[scoped simp] theorem centralCharge_holomorphicRoot (p q : ℕ) (i : Fin p) (j : Fin q) :
    centralCharge (holomorphicNoncompactRoot p q i j) = 0 := by
  simp [centralCharge, holomorphicNoncompactRoot]
@[scoped simp] theorem weightPairing_holomorphicRoot_self (C : Type*) [CommRing C] {p q : ℕ}
    (i : Fin p) (j : Fin q) :
    weightPairing C (holomorphicNoncompactRoot p q i j)
      (holomorphicNoncompactRoot p q i j) = 2 := by
  simp only [weightPairing, killingPairing, embedKWeight, holomorphicNoncompactRoot,
    apply_ite Int.cast, Int.cast_one, Int.cast_zero, Int.cast_neg, ite_mul, one_mul, zero_mul,
    neg_mul, neg_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num
theorem weightPairing_holomorphicRoot_right {p q : ℕ}
    (μ : UnitaryKWeight p q) (i : Fin p) (j : Fin q) :
    weightPairing ℤ μ (holomorphicNoncompactRoot p q i j) = μ.posWeight i - μ.negWeight j := by
  simp only [weightPairing, killingPairing, embedKWeight, holomorphicNoncompactRoot, Int.cast_id,
    mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring
theorem weightPairing_antiholomorphicRoot_right {p q : ℕ}
    (μ : UnitaryKWeight p q) (i : Fin p) (j : Fin q) :
    weightPairing ℤ μ (antiholomorphicNoncompactRoot p q i j) = μ.negWeight j - μ.posWeight i := by
  simp only [weightPairing, killingPairing, embedKWeight, antiholomorphicNoncompactRoot,
    Int.cast_id, mul_ite, mul_one, mul_zero, mul_neg, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring
/-- Fine $\theta$-stable parabolic root decomposition $\mathfrak{q} = \mathfrak{l} \oplus
\mathfrak{u}$ on $U(p, q)$. -/
structure ThetaStableParabolic (p q : ℕ) where
  /-- Index pairs $(i, j)$ of holomorphic noncompact roots $\beta^+_{i, j} \in \mathfrak{u}$. -/
  holomorphicURoots : Finset (Fin p × Fin q)
  /-- Index pairs $(i, j)$ of antiholomorphic noncompact roots $\beta^-_{i, j} \in \mathfrak{u}$. -/
  antiholomorphicURoots : Finset (Fin p × Fin q)
  /-- Matched index pairs $(i, j)$ of quasisplit $U(1, 1)$ Levi blocks in $\mathfrak{l}$. -/
  leviSplitPairs : Finset (Fin p × Fin q)
/-- Extensionality for $\theta$-stable parabolic root decompositions. -/
@[scoped ext] theorem thetaStableParabolic_ext {p q : ℕ} {Q₁ Q₂ : ThetaStableParabolic p q}
    (h1 : Q₁.holomorphicURoots = Q₂.holomorphicURoots)
    (h2 : Q₁.antiholomorphicURoots = Q₂.antiholomorphicURoots)
    (h3 : Q₁.leviSplitPairs = Q₂.leviSplitPairs) : Q₁ = Q₂ := by
  cases Q₁
  cases Q₂
  congr
/-- Decidable equality on `ThetaStableParabolic p q`. -/
scoped instance instDecidableEqThetaStableParabolic (p q : ℕ) :
    DecidableEq (ThetaStableParabolic p q) := fun Q₁ Q₂ =>
  if h1 : Q₁.holomorphicURoots = Q₂.holomorphicURoots then
    if h2 : Q₁.antiholomorphicURoots = Q₂.antiholomorphicURoots then
      if h3 : Q₁.leviSplitPairs = Q₂.leviSplitPairs then isTrue (thetaStableParabolic_ext h1 h2 h3)
      else isFalse (fun h => h3 (congrArg ThetaStableParabolic.leviSplitPairs h))
    else isFalse (fun h => h2 (congrArg ThetaStableParabolic.antiholomorphicURoots h))
  else isFalse (fun h => h1 (congrArg ThetaStableParabolic.holomorphicURoots h))
/-- The $\theta$-stable parabolic $\mathfrak{q}(\lambda)$ determined by $\mathrm{ad}(\lambda)$. -/
def parabolicOfShiftedWeight {p q : ℕ} (lam : UnitaryKWeight p q) : ThetaStableParabolic p q :=
  ⟨Finset.univ.filter (fun ij : Fin p × Fin q => lam.negWeight ij.2 < lam.posWeight ij.1),
   Finset.univ.filter (fun ij : Fin p × Fin q => lam.posWeight ij.1 < lam.negWeight ij.2),
   Finset.univ.filter (fun ij : Fin p × Fin q => lam.posWeight ij.1 = lam.negWeight ij.2)⟩
/-- Fine $\theta$-stable parabolic $\mathfrak{q}(\mu + 2\rho_c)$ attached to a $K$-type $\mu$. -/
def voganParabolic {p q : ℕ} (μ : UnitaryKWeight p q) : ThetaStableParabolic p q :=
  parabolicOfShiftedWeight (voganShiftedWeight μ)
/-- Exact trichotomy partition of the $p q$ noncompact root pairs across
$\mathfrak{u} \cap \mathfrak{p}^+$, $\mathfrak{u} \cap \mathfrak{p}^-$, and
$\mathfrak{l} \cap \mathfrak{p}$. -/
theorem card_parabolicOfShifted_partition {p q : ℕ} (lam : UnitaryKWeight p q) :
    (parabolicOfShiftedWeight lam).holomorphicURoots.card +
      (parabolicOfShiftedWeight lam).antiholomorphicURoots.card +
      (parabolicOfShiftedWeight lam).leviSplitPairs.card = p * q := by
  set Q := parabolicOfShiftedWeight lam
  have hd12 : Disjoint Q.holomorphicURoots Q.antiholomorphicURoots :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd123 : Disjoint (Q.holomorphicURoots ∪ Q.antiholomorphicURoots) Q.leviSplitPairs := by
    rw [Finset.disjoint_left]
    intro ij hij h3
    simp only [Q, parabolicOfShiftedWeight, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hij h3
    rcases hij with h1 | h2
    · omega
    · omega
  have hunion :
      (Q.holomorphicURoots ∪ Q.antiholomorphicURoots) ∪ Q.leviSplitPairs = Finset.univ := by
    ext ij
    simp only [Q, parabolicOfShiftedWeight, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123,
    hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- **Quasisplit Levi split-rank bound**: for every dominant $K$-weight $\mu$, the Levi factor
$L(\mu + 2\rho_c)$ has at most $\min(p, q)$ matched $U(1, 1)$ root pairs. -/
theorem card_leviSplitPairs_le_min {p q : ℕ} {μ : UnitaryKWeight p q}
    (hμ : IsDominantKWeight μ) : (voganParabolic μ).leviSplitPairs.card ≤ min p q := by
  have hstrict := isStrictlyDominantKWeight_voganShifted hμ
  refine le_min ?_ ?_
  · have hinj : Set.InjOn Prod.fst ((voganParabolic μ).leviSplitPairs : Set (Fin p × Fin q)) := by
      intro ij₁ h₁ ij₂ h₂ hfst
      simp only [Finset.mem_coe, voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter,
        Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext hfst (hstrict.2.injective (by rw [← h₁, ← h₂, hfst]))
    simpa using Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
  · have hinj : Set.InjOn Prod.snd ((voganParabolic μ).leviSplitPairs : Set (Fin p × Fin q)) := by
      intro ij₁ h₁ ij₂ h₂ hsnd
      simp only [Finset.mem_coe, voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter,
        Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (hstrict.1.injective (by rw [h₁, h₂, hsnd])) hsnd
    simpa using Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) hinj
/-- Two $K$-types $\mu_1, \mu_2$ determine the same fine $\theta$-stable parabolic
$\mathfrak{q}(\mu + 2\rho_c)$ if and only if the relative eigenvalue order between the $U(p)$ and
$U(q)$ blocks of $\mu + 2\rho_c$ coincides for every pair $(i, j)$. -/
theorem voganParabolic_eq_iff_eigenOrder {p q : ℕ} (μ₁ μ₂ : UnitaryKWeight p q) :
    voganParabolic μ₁ = voganParabolic μ₂ ↔
      ∀ (i : Fin p) (j : Fin q),
        ((voganShiftedWeight μ₁).negWeight j < (voganShiftedWeight μ₁).posWeight i ↔
          (voganShiftedWeight μ₂).negWeight j < (voganShiftedWeight μ₂).posWeight i) ∧
        ((voganShiftedWeight μ₁).posWeight i < (voganShiftedWeight μ₁).negWeight j ↔
          (voganShiftedWeight μ₂).posWeight i < (voganShiftedWeight μ₂).negWeight j) := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun Q => (i, j) ∈ Q.holomorphicURoots) h
    have h2 := congrArg (fun Q => (i, j) ∈ Q.antiholomorphicURoots) h
    simp only [voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact ⟨eq_iff_iff.mp h1, eq_iff_iff.mp h2⟩
  · ext ij
    · simp only [voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact (h ij.1 ij.2).1
    · simp only [voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact (h ij.1 ij.2).2
    · simp only [voganParabolic, parabolicOfShiftedWeight, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hlt := (h ij.1 ij.2).1
      have hgt := (h ij.1 ij.2).2
      omega
/-- Sum $2\rho(\mathfrak{u} \cap \mathfrak{p})$ of all noncompact roots belonging to the unipotent
radical $\mathfrak{u}$ of a $\theta$-stable parabolic `Q`. -/
def unipotentNoncompactSum {p q : ℕ} (Q : ThetaStableParabolic p q) : UnitaryKWeight p q :=
  (∑ ij ∈ Q.holomorphicURoots, holomorphicNoncompactRoot p q ij.1 ij.2) +
    (∑ ij ∈ Q.antiholomorphicURoots, antiholomorphicNoncompactRoot p q ij.1 ij.2)
private theorem centralCharge_sum_zero {p q : ℕ} {α : Type*} (S : Finset α)
    (f : α → UnitaryKWeight p q) (hf : ∀ x ∈ S, centralCharge (f x) = 0) :
    centralCharge (∑ x ∈ S, f x) = 0 := by
  induction S using Finset.cons_induction with | empty => simp | cons a T _ ih =>
    rw [Finset.sum_cons, centralCharge_add, hf a (Finset.mem_cons_self a T),
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)), add_zero]
/-- Unipotent noncompact root sum $2\rho(\mathfrak{u} \cap \mathfrak{p})$ has central charge $0$. -/
@[scoped simp] theorem centralCharge_unipotentNoncompactSum {p q : ℕ}
    (Q : ThetaStableParabolic p q) : centralCharge (unipotentNoncompactSum Q) = 0 := by
  rw [unipotentNoncompactSum, centralCharge_add,
    centralCharge_sum_zero _ _ (fun ij _ => centralCharge_holomorphicRoot p q ij.1 ij.2),
    centralCharge_sum_zero _ _ (fun ij _ => by simp), add_zero]
/-- Nonnegative integer root-cone combination of noncompact roots. -/
def parabolicConeShift {p q : ℕ} (mPos mNeg : Fin p × Fin q → ℕ) : UnitaryKWeight p q :=
  (∑ ij : Fin p × Fin q, (mPos ij : ℤ) • holomorphicNoncompactRoot p q ij.1 ij.2) +
    (∑ ij : Fin p × Fin q, (mNeg ij : ℤ) • antiholomorphicNoncompactRoot p q ij.1 ij.2)
/-- Every noncompact root-cone shift has zero central charge. -/
@[scoped simp] theorem centralCharge_parabolicConeShift {p q : ℕ}
    (mPos mNeg : Fin p × Fin q → ℕ) : centralCharge (parabolicConeShift mPos mNeg) = 0 := by
  have zcc : ∀ (z : ℤ) (ν : UnitaryKWeight p q),
      centralCharge ν = 0 → centralCharge (z • ν) = 0 := fun z ν hν => by
    simp only [centralCharge, posWeight_zsmul, negWeight_zsmul, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, ← mul_add]
    simp only [centralCharge] at hν
    rw [hν, mul_zero]
  rw [parabolicConeShift, centralCharge_add,
    centralCharge_sum_zero _ _ (fun ij _ => zcc _ _ (centralCharge_holomorphicRoot p q ij.1 ij.2)),
    centralCharge_sum_zero _ _ (fun ij _ => by
      rw [antiholomorphicRoot_eq_neg]
      exact zcc _ _ (by simp)), add_zero]
/-- Predicate for nonzero nonnegative integer $\mathfrak{u} \cap \mathfrak{p}$ root shifts. -/
def IsNoncompactConeShift {p q : ℕ} (Q : ThetaStableParabolic p q)
    (γ : UnitaryKWeight p q) : Prop :=
  ∃ mPos mNeg : Fin p × Fin q → ℕ,
    (∀ ij, mPos ij ≠ 0 → ij ∈ Q.holomorphicURoots) ∧
    (∀ ij, mNeg ij ≠ 0 → ij ∈ Q.antiholomorphicURoots) ∧
    0 < (∑ ij : Fin p × Fin q, mPos ij) + (∑ ij : Fin p × Fin q, mNeg ij) ∧
    γ = parabolicConeShift mPos mNeg
/-- **Quantitative parabolic root-cone norm jump**: adding any nonzero nonnegative integer
combination $\gamma$ of roots in $\Delta(\mathfrak{u}(\mu + 2\rho_c) \cap \mathfrak{p})$ increases
the integer Vogan norm by at least $3$. -/
theorem intVoganNorm_add_three_le_of_coneShift {p q : ℕ} {μ γ : UnitaryKWeight p q}
    (hγ : IsNoncompactConeShift (voganParabolic μ) γ) :
    intVoganNorm μ + 3 ≤ intVoganNorm (μ + γ) := by
  obtain ⟨mPos, mNeg, hmPos, hmNeg, hdeg, rfl⟩ := hγ
  set lam := voganShiftedWeight μ
  have hshift : voganShiftedWeight (μ + parabolicConeShift mPos mNeg) =
      lam + parabolicConeShift mPos mNeg :=
    add_right_comm μ (parabolicConeShift mPos mNeg) (twoRhoCompact p q)
  have hexpand : intVoganNorm (μ + parabolicConeShift mPos mNeg) =
      intVoganNorm μ + 2 * weightPairing ℤ lam (parabolicConeShift mPos mNeg) +
      weightPairing ℤ (parabolicConeShift mPos mNeg) (parabolicConeShift mPos mNeg) := by
    simp only [intVoganNorm, hshift, lam]
    rw [weightPairing_add_left, weightPairing_add_right, weightPairing_add_right,
      weightPairing_comm ℤ (parabolicConeShift mPos mNeg) (voganShiftedWeight μ)]
    ring
  have zsmul_pair : ∀ (z : ℤ) (ν : UnitaryKWeight p q),
      weightPairing ℤ lam (z • ν) = z * weightPairing ℤ lam ν := fun z ν => by
    simp only [weightPairing, killingPairing, embedKWeight, posWeight_zsmul, negWeight_zsmul,
      Pi.smul_apply, smul_eq_mul, Int.cast_id]
    simp_rw [show ∀ a b : ℤ, a * (z * b) = z * (a * b) from fun _ _ => by ring,
      ← Finset.mul_sum, ← mul_add]
  have hpair_ge : ((∑ ij, mPos ij : ℕ) : ℤ) + ((∑ ij, mNeg ij : ℕ) : ℤ) ≤
      weightPairing ℤ lam (parabolicConeShift mPos mNeg) := by
    rw [parabolicConeShift, weightPairing_add_right, weightPairing_sum_right,
      weightPairing_sum_right]
    simp_rw [zsmul_pair, weightPairing_holomorphicRoot_right,
      weightPairing_antiholomorphicRoot_right, Nat.cast_sum]
    refine add_le_add (Finset.sum_le_sum fun ij _ => ?_) (Finset.sum_le_sum fun ij _ => ?_)
    · by_cases h0 : mPos ij = 0
      · simp [h0]
      · have hmem := (Finset.mem_filter.mp (hmPos ij h0)).2
        dsimp only [lam]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
    · by_cases h0 : mNeg ij = 0
      · simp [h0]
      · have hmem := (Finset.mem_filter.mp (hmNeg ij h0)).2
        dsimp only [lam]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)
  have hpair_one : 1 ≤ weightPairing ℤ lam (parabolicConeShift mPos mNeg) := by
    have hdeg_int : (1 : ℤ) ≤ ((∑ ij, mPos ij : ℕ) : ℤ) + ((∑ ij, mNeg ij : ℕ) : ℤ) := by
      exact_mod_cast hdeg
    linarith
  have hne : parabolicConeShift mPos mNeg ≠ 0 := fun h0 => by
    rw [h0] at hpair_one
    simp [weightPairing, killingPairing, embedKWeight] at hpair_one
  have hsq_pos : 0 < weightPairing ℤ (parabolicConeShift mPos mNeg)
      (parabolicConeShift mPos mNeg) :=
    lt_of_le_of_ne (weightPairing_self_nonneg _)
      (fun h => hne ((weightPairing_self_eq_zero_iff _).mp h.symm))
  omega
/-- **Strict parabolic root-cone growth**: over any ordered field $C$, shifting $\mu$ by any
nonzero cone combination $\gamma$ of $\mathfrak{u}(\mu + 2\rho_c) \cap \mathfrak{p}$ roots
strictly increases the Vogan norm: $\|\mu\|_V < \|\mu + \gamma\|_V$. -/
theorem voganNorm_lt_of_coneShift (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {μ γ : UnitaryKWeight p q}
    (hγ : IsNoncompactConeShift (voganParabolic μ) γ) :
    voganNorm C μ < voganNorm C (μ + γ) := by
  rw [voganNorm_eq_intCast, voganNorm_eq_intCast]
  have h := intVoganNorm_add_three_le_of_coneShift hγ
  exact_mod_cast (by omega : intVoganNorm μ < intVoganNorm (μ + γ))
/-- Subset-sum specialization: for any nonempty subset
$S \subseteq \Delta(\mathfrak{u}(\mu + 2\rho_c) \cap \mathfrak{p}^+)$, one has
$\|\mu\|_V < \|\mu + \sum_{\beta \in S} \beta\|_V$. -/
theorem voganNorm_lt_add_holomorphicSubset (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {μ : UnitaryKWeight p q}
    {S : Finset (Fin p × Fin q)} (hS_sub : S ⊆ (voganParabolic μ).holomorphicURoots)
    (hS_ne : S.Nonempty) :
    voganNorm C μ < voganNorm C (μ + ∑ ij ∈ S, holomorphicNoncompactRoot p q ij.1 ij.2) := by
  refine voganNorm_lt_of_coneShift C ⟨fun ij => if ij ∈ S then 1 else 0, fun _ => 0, ?_,
    fun _ hij => False.elim (hij rfl), ?_, ?_⟩
  · intro ij hij
    by_cases hmem : ij ∈ S
    · exact hS_sub hmem
    · simp [hmem] at hij
  · simp only [Finset.sum_boole, Finset.sum_const_zero, add_zero, Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.card_pos.mpr hS_ne
  · simp only [parabolicConeShift, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul,
      one_smul, zero_smul, Finset.sum_const_zero, add_zero, ← Finset.sum_filter]
    congr 1
    ext ij
    simp

/-! ### 6. Minimal $K$-Types, Multiplicity One, and Langlands Parameter Pinning -/
/-- Discrete / limit Langlands–Vogan cohomological induction parameter on $U(p, q)$. -/
structure LanglandsVoganParameter (p q : ℕ) where
  /-- Inducing weight $\lambda_L = \mu - 2\rho(\mathfrak{u} \cap \mathfrak{p})$ on $L \cap K$. -/
  leviInducingWeight : UnitaryKWeight p q
  /-- Doubled canonical parameter $2(\mu + 2\rho_c) - 2\rho(\mathfrak{u} \cap \mathfrak{p})$. -/
  canonicalDoubledParam : UnitaryKWeight p q
  /-- Associated fine $\theta$-stable parabolic subalgebra $\mathfrak{q}(\mu + 2\rho_c)$. -/
  parabolic : ThetaStableParabolic p q
/-- Extensionality for `LanglandsVoganParameter p q`. -/
@[scoped ext] theorem langlandsVoganParameter_ext {p q : ℕ} {P₁ P₂ : LanglandsVoganParameter p q}
    (h1 : P₁.leviInducingWeight = P₂.leviInducingWeight)
    (h2 : P₁.canonicalDoubledParam = P₂.canonicalDoubledParam)
    (h3 : P₁.parabolic = P₂.parabolic) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Doubled canonical Vogan parameter $2(\mu + 2\rho_c) - 2\rho(\mathfrak{u} \cap \mathfrak{p})$. -/
def doubledCanonicalVoganParam {p q : ℕ} (μ : UnitaryKWeight p q) : UnitaryKWeight p q :=
  (2 : ℤ) • voganShiftedWeight μ - unipotentNoncompactSum (voganParabolic μ)
/-- Canonical Langlands–Vogan cohomological induction parameter attached to a $K$-type $\mu$. -/
def langlandsParameterOfKType {p q : ℕ} (μ : UnitaryKWeight p q) : LanglandsVoganParameter p q :=
  ⟨μ - unipotentNoncompactSum (voganParabolic μ), doubledCanonicalVoganParam μ, voganParabolic μ⟩
/-- Bottom-layer reconstruction map recovering the minimal $K$-type from its parameter. -/
def recoverKTypeFromLanglands {p q : ℕ} (P : LanglandsVoganParameter p q) : UnitaryKWeight p q :=
  P.leviInducingWeight + unipotentNoncompactSum P.parabolic
@[scoped simp] theorem recoverKTypeFromLanglands_ofKType {p q : ℕ} (μ : UnitaryKWeight p q) :
    recoverKTypeFromLanglands (langlandsParameterOfKType μ) = μ := by
  simp [recoverKTypeFromLanglands, langlandsParameterOfKType]
/-- The discrete Langlands–Vogan parameter assignment `langlandsParameterOfKType` is injective. -/
theorem langlandsParameterOfKType_injective {p q : ℕ} :
    Function.Injective (@langlandsParameterOfKType p q) := fun _ _ h => by
  simpa using congrArg recoverKTypeFromLanglands h
/-- Finite Harish-Chandra $K$-spectrum configuration on $U(p) \times U(q)$. -/
structure AdmissibleKSpectrum (p q : ℕ) where
  /-- Finite set of candidate $K$-types in the Harish-Chandra filtration window. -/
  supportWindow : Finset (UnitaryKWeight p q)
  /-- Multiplicity $m(\mu) \in \mathbb{N}$ of each $K$-type $V_\mu$. -/
  multiplicity : UnitaryKWeight p q → ℕ
/-- Extensionality for `AdmissibleKSpectrum p q`. -/
@[scoped ext] theorem admissibleKSpectrum_ext {p q : ℕ} {X Y : AdmissibleKSpectrum p q}
    (hw : X.supportWindow = Y.supportWindow) (hm : X.multiplicity = Y.multiplicity) : X = Y := by
  cases X
  cases Y
  congr
/-- Active $K$-type support $\{\mu \in \mathrm{supportWindow}(X) \mid m(\mu) > 0\}$. -/
def activeSupport {p q : ℕ} (X : AdmissibleKSpectrum p q) : Finset (UnitaryKWeight p q) :=
  X.supportWindow.filter (fun μ => 0 < X.multiplicity μ)
/-- Direct-sum $K$-spectrum $X \oplus Y$ adding multiplicities pointwise. -/
def directSumSpectrum {p q : ℕ} (X Y : AdmissibleKSpectrum p q) : AdmissibleKSpectrum p q :=
  ⟨X.supportWindow ∪ Y.supportWindow, fun μ => X.multiplicity μ + Y.multiplicity μ⟩
/-- Minimal $K$-type subset consisting of all active $K$-types minimizing the Vogan norm. -/
def minimalKTypes (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} (X : AdmissibleKSpectrum p q) : Finset (UnitaryKWeight p q) :=
  (activeSupport X).filter (fun μ => ∀ ν ∈ activeSupport X, voganNorm C μ ≤ voganNorm C ν)
@[scoped simp] theorem mem_minimalKTypes_iff (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} {X : AdmissibleKSpectrum p q} {μ : UnitaryKWeight p q} :
    μ ∈ minimalKTypes C X ↔
      μ ∈ activeSupport X ∧ ∀ ν ∈ activeSupport X, voganNorm C μ ≤ voganNorm C ν := by
  simp [minimalKTypes]
/-- Self-direct sum $X \oplus X$ preserves `minimalKTypes` while doubling multiplicities. -/
@[scoped simp] theorem minimalKTypes_self_directSum (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} (X : AdmissibleKSpectrum p q) :
    minimalKTypes C (directSumSpectrum X X) = minimalKTypes C X := by
  have hact : activeSupport (directSumSpectrum X X) = activeSupport X := by
    ext μ
    simp only [activeSupport, directSumSpectrum, Finset.mem_filter, Finset.union_idempotent]
    exact and_congr_right fun _ => by omega
  simp only [minimalKTypes, hact]
/-- Every minimal $K$-type occurs with strictly positive multiplicity. -/
theorem multiplicity_pos_of_mem_minimal (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} {X : AdmissibleKSpectrum p q}
    {μ : UnitaryKWeight p q} (hμ : μ ∈ minimalKTypes C X) : 0 < X.multiplicity μ :=
  (Finset.mem_filter.mp ((mem_minimalKTypes_iff C).mp hμ).1).2
/-- All minimal $K$-types of $X$ share the exact same Vogan norm. -/
theorem voganNorm_eq_of_mem_minimal (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} {X : AdmissibleKSpectrum p q}
    {μ₁ μ₂ : UnitaryKWeight p q} (h₁ : μ₁ ∈ minimalKTypes C X) (h₂ : μ₂ ∈ minimalKTypes C X) :
    voganNorm C μ₁ = voganNorm C μ₂ := by
  rw [mem_minimalKTypes_iff] at h₁ h₂
  exact le_antisymm (h₁.2 μ₂ h₂.1) (h₂.2 μ₁ h₁.1)
/-- **Existence of minimal $K$-types**: nonempty active support implies nonempty `minimalKTypes`. -/
theorem minimalKTypes_nonempty (C : Type*) [Field C] [LinearOrder C]
    {p q : ℕ} {X : AdmissibleKSpectrum p q} (hne : (activeSupport X).Nonempty) :
    (minimalKTypes C X).Nonempty := by
  obtain ⟨μ, hμ_mem, hμ_min⟩ := Finset.exists_min_image (activeSupport X) (voganNorm C) hne
  exact ⟨μ, (mem_minimalKTypes_iff C).mpr ⟨hμ_mem, hμ_min⟩⟩
/-- **Field independence of minimal $K$-types**: `minimalKTypes C X = minimalKTypes ℚ X`. -/
theorem minimalKTypes_eq_rat (C : Type*) [Field C] [LinearOrder C] [IsStrictOrderedRing C]
    {p q : ℕ} (X : AdmissibleKSpectrum p q) : minimalKTypes C X = minimalKTypes ℚ X := by
  ext μ
  simp only [mem_minimalKTypes_iff, voganNorm_eq_intCast, Int.cast_le]
/-- Cohomologically induced parabolic bottom-layer condition anchored at a dominant $K$-type
$\mu_0$: $\mu_0$ is active with bottom-layer multiplicity at most $1$, and every other active
$K$-type $\nu \ne \mu_0$ arises by a nonzero $\mathfrak{u}(\mu_0 + 2\rho_c) \cap \mathfrak{p}$
root-cone shift $\nu - \mu_0$. -/
def IsParabolicBottomLayerSpectrum {p q : ℕ} (X : AdmissibleKSpectrum p q)
    (μ₀ : UnitaryKWeight p q) : Prop :=
  IsDominantKWeight μ₀ ∧ μ₀ ∈ activeSupport X ∧ X.multiplicity μ₀ ≤ 1 ∧
    ∀ ν ∈ activeSupport X, ν ≠ μ₀ → IsNoncompactConeShift (voganParabolic μ₀) (ν - μ₀)
/-- General Vogan triangular bottom-layer condition for canonical parameter $\Lambda_0$, allowing
multiple Knapp–Stein sister minimal $K$-types on a quasisplit Levi bottom layer $B$. -/
def IsVoganTriangularSpectrum {p q : ℕ} (X : AdmissibleKSpectrum p q)
    (Λ₀ : UnitaryKWeight p q) : Prop :=
  ∃ B : Finset (UnitaryKWeight p q),
    B.Nonempty ∧ B ⊆ activeSupport X ∧
    (∀ μ ∈ B, X.multiplicity μ ≤ 1 ∧ doubledCanonicalVoganParam μ = Λ₀) ∧
    (∀ μ₁ ∈ B, ∀ μ₂ ∈ B, intVoganNorm μ₁ = intVoganNorm μ₂) ∧
    (∀ ν ∈ activeSupport X, ν ∉ B → ∃ μ ∈ B, IsNoncompactConeShift (voganParabolic μ) (ν - μ))
/-- **Vogan's unique minimal $K$-type and multiplicity-one theorem for parabolic bottom-layer
spectra** (Vogan 1979 Thm. 1.1, 1981 Thm. 5.4.19, and Knapp–Vogan 1995 Thm. 5.80):
the minimal $K$-type set is the singleton $\{\mu_0\}$, $m(\mu_0) = 1$, and every minimal $K$-type
uniquely determines $\mathfrak{q}(\mu_0 + 2\rho_c)$ and its Langlands–Vogan parameter. -/
theorem vogan_bottomLayer_unique_and_mult_one (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {X : AdmissibleKSpectrum p q}
    {μ₀ : UnitaryKWeight p q} (hX : IsParabolicBottomLayerSpectrum X μ₀) :
    minimalKTypes C X = {μ₀} ∧ X.multiplicity μ₀ = 1 ∧
      ∀ μ ∈ minimalKTypes C X,
        voganParabolic μ = voganParabolic μ₀ ∧
          langlandsParameterOfKType μ = langlandsParameterOfKType μ₀ := by
  obtain ⟨_, hμ₀_act, hμ₀_le, hcone⟩ := hX
  have hlt_other : ∀ ν ∈ activeSupport X, ν ≠ μ₀ → voganNorm C μ₀ < voganNorm C ν := by
    intro ν hν hne
    have hshift := voganNorm_lt_of_coneShift C (hcone ν hν hne)
    rwa [add_sub_cancel μ₀ ν] at hshift
  have hmin_eq : minimalKTypes C X = {μ₀} := by
    ext μ
    simp only [mem_minimalKTypes_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hμ_act, hμ_le⟩ => ?_, ?_⟩
    · by_contra hne
      exact not_lt_of_ge (hμ_le μ₀ hμ₀_act) (hlt_other μ hμ_act hne)
    · intro hμeq
      subst μ
      refine ⟨hμ₀_act, fun ν hν => ?_⟩
      by_cases hne : ν = μ₀
      · subst ν
        exact le_rfl
      · exact (hlt_other ν hν hne).le
  have hpos : 0 < X.multiplicity μ₀ := (Finset.mem_filter.mp hμ₀_act).2
  refine ⟨hmin_eq, by omega, fun μ hμ => ?_⟩
  rw [hmin_eq, Finset.mem_singleton] at hμ
  subst hμ
  exact ⟨rfl, rfl⟩
/-- **Langlands and $\theta$-stable parabolic parameter pinning**: two parabolic bottom-layer
spectra with the same minimal $K$-type set have identical anchor $K$-types, identical fine
$\theta$-stable parabolics, and identical discrete Langlands–Vogan parameters. -/
theorem vogan_bottomLayer_parameter_pinning (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {X₁ X₂ : AdmissibleKSpectrum p q}
    {μ₁ μ₂ : UnitaryKWeight p q} (h₁ : IsParabolicBottomLayerSpectrum X₁ μ₁)
    (h₂ : IsParabolicBottomLayerSpectrum X₂ μ₂) (hmin : minimalKTypes C X₁ = minimalKTypes C X₂) :
    μ₁ = μ₂ ∧ voganParabolic μ₁ = voganParabolic μ₂ ∧
      langlandsParameterOfKType μ₁ = langlandsParameterOfKType μ₂ := by
  rw [(vogan_bottomLayer_unique_and_mult_one C h₁).1,
      (vogan_bottomLayer_unique_and_mult_one C h₂).1] at hmin
  have hμ : μ₁ = μ₂ := Finset.singleton_injective hmin
  subst hμ
  exact ⟨rfl, rfl, rfl⟩
/-- **Vogan's general triangular multiplicity-one and canonical parameter pinning theorem**:
for any triangular bottom-layer spectrum $X$ with canonical parameter $\Lambda_0$,
$\mathcal{M}_C(X)$ is nonempty, every minimal $K$-type occurs with strict multiplicity $m(\mu) = 1$,
and every minimal $K$-type pins the exact same canonical parameter $\Lambda_0$. -/
theorem vogan_triangular_mult_one_and_pinning (C : Type*) [Field C] [LinearOrder C]
    [IsStrictOrderedRing C] {p q : ℕ} {X : AdmissibleKSpectrum p q}
    {Λ₀ : UnitaryKWeight p q} (hX : IsVoganTriangularSpectrum X Λ₀) :
    (minimalKTypes C X).Nonempty ∧
      ∀ μ ∈ minimalKTypes C X, X.multiplicity μ = 1 ∧ doubledCanonicalVoganParam μ = Λ₀ := by
  obtain ⟨B, hB_ne, hB_sub, hB_mult, hB_eq, hB_cone⟩ := hX
  have hmin_eq_B : minimalKTypes C X = B := by
    ext μ
    simp only [mem_minimalKTypes_iff]
    refine ⟨fun ⟨hμ_act, hμ_le⟩ => ?_, fun hμ_B => ⟨hB_sub hμ_B, fun ν hν => ?_⟩⟩
    · by_contra hnotB
      obtain ⟨μ₀, hμ₀_B, hcone⟩ := hB_cone μ hμ_act hnotB
      have hlt := voganNorm_lt_of_coneShift C hcone
      rw [add_sub_cancel μ₀ μ] at hlt
      exact not_lt_of_ge (hμ_le μ₀ (hB_sub hμ₀_B)) hlt
    · by_cases hνB : ν ∈ B
      · rw [voganNorm_eq_intCast, voganNorm_eq_intCast, hB_eq μ hμ_B ν hνB]
      · obtain ⟨μ₀, hμ₀_B, hcone⟩ := hB_cone ν hν hνB
        have hlt := voganNorm_lt_of_coneShift C hcone
        rw [add_sub_cancel μ₀ ν] at hlt
        have heq : voganNorm C μ = voganNorm C μ₀ := by
          rw [voganNorm_eq_intCast, voganNorm_eq_intCast, hB_eq μ hμ_B μ₀ hμ₀_B]
        exact (heq.trans_lt hlt).le
  rw [hmin_eq_B]
  refine ⟨hB_ne, fun μ hμ_B => ?_⟩
  have hpos := (Finset.mem_filter.mp (hB_sub hμ_B)).2
  have hle := (hB_mult μ hμ_B).1
  exact ⟨by omega, (hB_mult μ hμ_B).2⟩

/-! ### 7. Ground Realizations on $U(2, 2)$ and $U(3, 2)$ and Sharpness Counterexamples -/
/-- Holomorphic discrete-series minimal $K$-type $\mu_0 = ((3, 2), (-1, -2))$ on $U(2, 2)$. -/
def holomorphicGroundWeight22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 3 else 2, fun j => if j = 0 then -1 else -2⟩
/-- First-layer excited $K$-type $\mu_1 = ((4, 2), (-1, -3))$ on $U(2, 2)$. -/
def holomorphicExcitedOne22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 4 else 2, fun j => if j = 0 then -1 else -3⟩
/-- Second-layer excited $K$-type $\mu_2 = ((4, 3), (-2, -3))$ on $U(2, 2)$ ($m = 2$). -/
def holomorphicExcitedTwo22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 4 else 3, fun j => if j = 0 then -2 else -3⟩
/-- Mixed quasisplit ground $K$-weight $((2, 0), (2, -2))$ on $U(2, 2)$. -/
def mixedGroundWeight22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 2 else 0, fun j => if j = 0 then 2 else -2⟩
/-- Mixed quasisplit ground $K$-weight $((3, 2, 0), (1, -2))$ on $U(3, 2)$. -/
def mixedGroundWeight32 : UnitaryKWeight 3 2 :=
  ⟨fun i => if i = 0 then 3 else if i = 1 then 2 else 0, fun j => if j = 0 then 1 else -2⟩
/-- Anchor minimal $K$-type $\mu_A = ((5, 4, 3), (1, 0))$ on $U(3, 2)$. -/
def shiftTestBase32 : UnitaryKWeight 3 2 :=
  ⟨fun i => if i = 0 then 5 else if i = 1 then 4 else 3, fun j => if j = 0 then 1 else 0⟩
/-- First-layer excitation $\mu_B = ((5, 4, 2), (2, 0))$ on $U(3, 2)$. -/
def shiftTestExcited32 : UnitaryKWeight 3 2 :=
  ⟨fun i => if i = 0 then 5 else if i = 1 then 4 else 2, fun j => if j = 0 then 2 else 0⟩
/-- Sister minimal $K$-type $\mu_+ = ((3, 2), (-1, -3))$ on $U(2, 2)$. -/
def sisterPlusWeight22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 3 else 2, fun j => if j = 0 then -1 else -3⟩
/-- Reflected sister minimal $K$-type $\mu_- = ((3, 1), (0, -3))$ on $U(2, 2)$. -/
def sisterMinusWeight22 : UnitaryKWeight 2 2 :=
  ⟨fun i => if i = 0 then 3 else 1, fun j => if j = 0 then 0 else -3⟩
/-- Closed ground $\theta$-stable parabolic realization on $U(2, 2)$. -/
def groundParabolic22 : ThetaStableParabolic 2 2 := voganParabolic mixedGroundWeight22
/-- Closed ground $\theta$-stable parabolic realization on $U(3, 2)$. -/
def groundParabolic32 : ThetaStableParabolic 3 2 := voganParabolic mixedGroundWeight32
/-- Closed ground Langlands–Vogan parameter realization on $U(2, 2)$. -/
def groundLanglandsParam22 : LanglandsVoganParameter 2 2 :=
  langlandsParameterOfKType mixedGroundWeight22
/-- Closed ground Langlands–Vogan parameter realization on $U(3, 2)$. -/
def groundLanglandsParam32 : LanglandsVoganParameter 3 2 :=
  langlandsParameterOfKType mixedGroundWeight32
/-- Closed holomorphic discrete-series $K$-spectrum truncation on $U(2, 2)$. -/
def holomorphicSpectrum22 : AdmissibleKSpectrum 2 2 :=
  ⟨{holomorphicGroundWeight22, holomorphicExcitedOne22, holomorphicExcitedTwo22}, fun μ =>
    if μ = holomorphicGroundWeight22 then 1 else if μ = holomorphicExcitedOne22 then 1
    else if μ = holomorphicExcitedTwo22 then 2 else 0⟩
/-- Closed cohomologically induced $K$-spectrum truncation on $U(3, 2)$. -/
def shiftTestSpectrum32 : AdmissibleKSpectrum 3 2 :=
  ⟨{shiftTestBase32, shiftTestExcited32},
   fun μ => if μ = shiftTestBase32 then 1 else if μ = shiftTestExcited32 then 2 else 0⟩
/-- Reducible direct-sum spectrum $X \oplus X$ on $U(2, 2)$ violating multiplicity one ($m = 2$). -/
def reducibleDirectSum22 : AdmissibleKSpectrum 2 2 :=
  directSumSpectrum holomorphicSpectrum22 holomorphicSpectrum22
/-- Quasisplit principal-series spectrum on $U(2, 2)$ with two sister minimal $K$-types. -/
def sisterPairSpectrum22 : AdmissibleKSpectrum 2 2 :=
  ⟨{sisterPlusWeight22, sisterMinusWeight22, holomorphicExcitedTwo22},
   fun μ => if μ = sisterPlusWeight22 then 1 else if μ = sisterMinusWeight22 then 1 else 0⟩
/-- Ground dominance witness for `holomorphicGroundWeight22`. -/
theorem isDominantKWeight_holomorphic22 : IsDominantKWeight holomorphicGroundWeight22 := by
  change (∀ i₁ i₂ : Fin 2, i₁ ≤ i₂ → holomorphicGroundWeight22.posWeight i₂ ≤
      holomorphicGroundWeight22.posWeight i₁) ∧ (∀ j₁ j₂ : Fin 2, j₁ ≤ j₂ →
      holomorphicGroundWeight22.negWeight j₂ ≤ holomorphicGroundWeight22.negWeight j₁)
  decide
/-- Ground strict-dominance witness for `shiftTestBase32`. -/
theorem isStrictlyDominant_shiftBase32 : IsStrictlyDominantKWeight shiftTestBase32 := by
  change (∀ i₁ i₂ : Fin 3, i₁ < i₂ → shiftTestBase32.posWeight i₂ < shiftTestBase32.posWeight i₁) ∧
    (∀ j₁ j₂ : Fin 2, j₁ < j₂ → shiftTestBase32.negWeight j₂ < shiftTestBase32.negWeight j₁)
  decide
/-- Ground noncompact root-cone shift witness on $U(2, 2)$. -/
theorem isNoncompactConeShift_holoOne22 :
    IsNoncompactConeShift (voganParabolic holomorphicGroundWeight22)
      (holomorphicExcitedOne22 - holomorphicGroundWeight22) :=
  ⟨fun ij => if ij = (0, 1) then 1 else 0, fun _ => 0,
    by decide, by decide, by decide, unitaryKWeight_ext (by decide) (by decide)⟩
/-- Explicit active support of `holomorphicSpectrum22`. -/
theorem activeSupport_holomorphic22 :
    activeSupport holomorphicSpectrum22 =
      {holomorphicGroundWeight22, holomorphicExcitedOne22, holomorphicExcitedTwo22} := by decide
/-- Ground parabolic bottom-layer witness for `holomorphicSpectrum22` on $U(2, 2)$. -/
theorem isParabolicBottomLayer_holo22 :
    IsParabolicBottomLayerSpectrum holomorphicSpectrum22 holomorphicGroundWeight22 := by
  refine ⟨isDominantKWeight_holomorphic22, by decide, by decide, fun ν hν hne => ?_⟩
  rw [activeSupport_holomorphic22, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hν
  rcases hν with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · exact isNoncompactConeShift_holoOne22
  · exact ⟨fun ij => if ij = (0, 0) ∨ ij = (1, 1) then 1 else 0, fun _ => 0,
      by decide, by decide, by decide, unitaryKWeight_ext (by decide) (by decide)⟩
/-- Ground parabolic bottom-layer witness for `shiftTestSpectrum32` on $U(3, 2)$. -/
theorem isParabolicBottomLayer_shift32 :
    IsParabolicBottomLayerSpectrum shiftTestSpectrum32 shiftTestBase32 := by
  refine ⟨isDominantKWeight_of_strict isStrictlyDominant_shiftBase32, by decide, by decide,
    fun ν hν hne => ?_⟩
  have hact : activeSupport shiftTestSpectrum32 = {shiftTestBase32, shiftTestExcited32} := by
    decide
  rw [hact, Finset.mem_insert, Finset.mem_singleton] at hν
  rcases hν with rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨fun _ => 0, fun ij => if ij = (2, 0) then 1 else 0,
      by decide, by decide, by decide, unitaryKWeight_ext (by decide) (by decide)⟩
/-- Ground triangular bottom-layer witness for `sisterPairSpectrum22` on $U(2, 2)$. -/
theorem isVoganTriangular_sister22 :
    IsVoganTriangularSpectrum sisterPairSpectrum22
      (doubledCanonicalVoganParam sisterPlusWeight22) := by
  have hact : activeSupport sisterPairSpectrum22 =
      {sisterPlusWeight22, sisterMinusWeight22} := by decide
  refine ⟨{sisterPlusWeight22, sisterMinusWeight22}, by decide, by decide, ?_, by decide, ?_⟩
  · intro μ hμ
    rw [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl
    · exact ⟨by decide, rfl⟩
    · exact ⟨by decide, unitaryKWeight_ext (by decide) (by decide)⟩
  · intro ν hν hnotB
    rw [hact] at hν
    exact False.elim (hnotB hν)
/-- Closed $\mathbb{Q}$-evaluation of Vogan norm, Weyl dimension ($2 \cdot 2 = 4$), and structure
fields on $U(2, 2)$ and $U(3, 2)$ ground realizations. -/
theorem ground_evaluations_rat :
    voganNorm ℚ holomorphicGroundWeight22 = 26 ∧
      weylDimension ℚ holomorphicGroundWeight22 = 4 ∧
      (groundParabolic22.holomorphicURoots.card = 2 ∧
        groundParabolic22.antiholomorphicURoots.card = 1 ∧
        groundParabolic22.leviSplitPairs.card = 1) ∧
      (groundParabolic32.holomorphicURoots.card = 4 ∧
        groundParabolic32.antiholomorphicURoots.card = 1 ∧
        groundParabolic32.leviSplitPairs.card = 1) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [voganNorm_eq_intCast]
    exact_mod_cast (by decide : intVoganNorm holomorphicGroundWeight22 = 26)
  · simp only [weylDimension, Fintype.prod_prod_type, Fin.prod_univ_two, weylRootFactor,
      holomorphicGroundWeight22]
    norm_num
/-- Closed ground field-recovery identities for `groundLanglandsParam22` and
`groundLanglandsParam32`. -/
theorem ground_langlands_param_evaluations :
    recoverKTypeFromLanglands groundLanglandsParam22 = mixedGroundWeight22 ∧
      recoverKTypeFromLanglands groundLanglandsParam32 = mixedGroundWeight32 ∧
      (groundLanglandsParam22.parabolic = groundParabolic22 ∧
        groundLanglandsParam22.leviInducingWeight.posWeight 0 +
          groundLanglandsParam22.canonicalDoubledParam.negWeight 1 = -3) ∧
      (groundLanglandsParam32.parabolic = groundParabolic32 ∧
        groundLanglandsParam32.leviInducingWeight.negWeight 0 +
          groundLanglandsParam32.canonicalDoubledParam.posWeight 0 = 9) :=
  ⟨recoverKTypeFromLanglands_ofKType mixedGroundWeight22,
   recoverKTypeFromLanglands_ofKType mixedGroundWeight32,
   ⟨thetaStableParabolic_ext (by decide) (by decide) (by decide), by decide⟩,
   ⟨thetaStableParabolic_ext (by decide) (by decide) (by decide), by decide⟩⟩
/-- **Sharpness Counterexample 1 (Dropping the $+2\rho_c$ shift)**: in `shiftTestSpectrum32` on
$U(3, 2)$, the unique minimal $K$-type is `shiftTestBase32` ($\|\mu_A\|_V = 71 < 75 = \|\mu_B\|_V$),
whereas the unshifted squared norm $\|\cdot\|^2$ strictly reverses the inequality ($49 < 51$). -/
theorem sharpness_dropping_twoRho_shift_32 :
    minimalKTypes ℚ shiftTestSpectrum32 = {shiftTestBase32} ∧
      voganNorm ℚ shiftTestBase32 = 71 ∧ voganNorm ℚ shiftTestExcited32 = 75 ∧
      weightPairing ℚ shiftTestExcited32 shiftTestExcited32 <
        weightPairing ℚ shiftTestBase32 shiftTestBase32 := by
  refine ⟨(vogan_bottomLayer_unique_and_mult_one ℚ isParabolicBottomLayer_shift32).1, ?_, ?_, ?_⟩
  · rw [voganNorm_eq_intCast]
    exact_mod_cast (by decide : intVoganNorm shiftTestBase32 = 71)
  · rw [voganNorm_eq_intCast]
    exact_mod_cast (by decide : intVoganNorm shiftTestExcited32 = 75)
  · rw [← weightPairing_intCast ℚ, ← weightPairing_intCast ℚ]
    have h1 : weightPairing ℤ shiftTestExcited32 shiftTestExcited32 = 49 := by decide
    have h2 : weightPairing ℤ shiftTestBase32 shiftTestBase32 = 51 := by decide
    rw [h1, h2]
    norm_num
/-- **Sharpness Counterexample 2 (Reducible direct sum violates multiplicity one)**: for the
reducible direct-sum spectrum $X \oplus X$ on $U(2, 2)$, `holomorphicGroundWeight22` remains the
unique minimal $K$-type, yet its multiplicity is $2 \ne 1$. -/
theorem sharpness_reducible_directSum_mult_two :
    minimalKTypes ℚ reducibleDirectSum22 = {holomorphicGroundWeight22} ∧
      reducibleDirectSum22.supportWindow.card = 3 ∧
      reducibleDirectSum22.multiplicity holomorphicGroundWeight22 = 2 := by
  rw [reducibleDirectSum22, minimalKTypes_self_directSum,
    (vogan_bottomLayer_unique_and_mult_one ℚ isParabolicBottomLayer_holo22).1]
  exact ⟨rfl, by decide, by decide⟩
/-- **Sharpness Counterexample 3 (Higher excited $K$-types fail multiplicity one)**: in the
holomorphic discrete-series bottom-layer spectrum `holomorphicSpectrum22` on $U(2, 2)$, the unique
minimal $K$-type has multiplicity $1$, while the active degree-$2$ excited $K$-type
`holomorphicExcitedTwo22` occurs with multiplicity $2 > 1$. -/
theorem sharpness_excited_multiplicity_gt_one :
    minimalKTypes ℚ holomorphicSpectrum22 = {holomorphicGroundWeight22} ∧
      holomorphicSpectrum22.supportWindow.card = 3 ∧
      holomorphicSpectrum22.multiplicity holomorphicGroundWeight22 = 1 ∧
      holomorphicSpectrum22.multiplicity holomorphicExcitedTwo22 = 2 := by
  have hv := vogan_bottomLayer_unique_and_mult_one ℚ isParabolicBottomLayer_holo22
  exact ⟨hv.1, by decide, hv.2.1, by decide⟩
/-- **Sharpness Counterexample 4 (Multiple sister minimal $K$-types on quasisplit Levi)**: in
`sisterPairSpectrum22` on $U(2, 2)$, the minimal $K$-type set has cardinality $2$, while Vogan's
multiplicity-one law $m(\mu) = 1$ and canonical parameter pinning still hold on both minimal
$K$-types. -/
theorem sharpness_sister_minimal_card_two :
    (minimalKTypes ℚ sisterPairSpectrum22).card = 2 ∧
      sisterPairSpectrum22.multiplicity sisterPlusWeight22 = 1 ∧
      sisterPairSpectrum22.multiplicity sisterMinusWeight22 = 1 ∧
      doubledCanonicalVoganParam sisterMinusWeight22 =
        doubledCanonicalVoganParam sisterPlusWeight22 := by
  have hv := vogan_triangular_mult_one_and_pinning ℚ isVoganTriangular_sister22
  have hact : activeSupport sisterPairSpectrum22 =
      {sisterPlusWeight22, sisterMinusWeight22} := by decide
  have hmin : minimalKTypes ℚ sisterPairSpectrum22 =
      {sisterPlusWeight22, sisterMinusWeight22} := by
    ext μ
    simp only [mem_minimalKTypes_iff, hact, voganNorm_eq_intCast, Int.cast_le]
    refine ⟨fun h => h.1, fun hμ => ⟨hμ, fun ν hν => ?_⟩⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hμ hν
    rcases hμ with rfl | rfl
    · rcases hν with rfl | rfl
      · exact le_rfl
      · decide
    · rcases hν with rfl | rfl
      · decide
      · exact le_rfl
  have hminus_mem : sisterMinusWeight22 ∈ minimalKTypes ℚ sisterPairSpectrum22 := by simp [hmin]
  have hcard : (minimalKTypes ℚ sisterPairSpectrum22).card = 2 := by
    rw [hmin]
    decide
  exact ⟨hcard, by decide, by decide, (hv.2 sisterMinusWeight22 hminus_mem).2⟩

end RepresentationTheory.RealReductive.VoganNormMinimal
