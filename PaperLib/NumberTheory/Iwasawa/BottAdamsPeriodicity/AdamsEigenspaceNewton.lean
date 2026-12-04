/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Kratzer--Hiller--Soulé Adams Operations, Newton Chern Relations, and Eigenspace Projectors

Under standard Lean axioms, this module formalizes Kratzer--Hiller--Soulé Adams operations
$\psi^k$ satisfying $\psi^1 = \mathrm{id}$ and $\psi^k \circ \psi^\ell = \psi^{k\ell}$, proves
Newton's polynomial Chern relation $c_i(\psi^k x) = k^i c_i(x)$ modulo lower-weight Chern classes
and filtration obstructions controlled by $\prod_{j=1}^{i-1}(k^i - k^j)$, constructs both the sharp
Kratzer--Hiller integral GCD projector annihilating non-weight-$i$ obstructions with scalar
$\prod_{j=1}^{i-1} \gcd_k(k^i - k^j)$ (yielding $i! \cdot \prod_{j=1}^{i-1} \gcd_k(k^i - k^j)$ with
Chern/Bott denominators) and the Lagrange--Vandermonde integral projector scaling weight $i$ by
$(2i)!$ while killing all weights $j \in \{1, \dots, 2i\} \setminus \{i\}$, and establishes closed
concrete ground realizations across $i \in \{3, 4, 5\}$ and $r \in \{3, 5, 7\}$.

## Main definitions

- `AdamsPsiAction`, `IsAdamsMonoidAction`, `adamsEigenspace`, `adamsShiftEndo`,
  `adamsSingleEliminator`, `adamsSingleFactorProd`: Adams endomorphism systems, weight-$i$
  eigenspaces, and single-multiplier elimination operators $\prod_{j=1}^{i-1}(\psi^k - k^j)$.
- `NewtonChernRing`, `IsNewtonChernCompatible`, `FilteredAdamsChern`,
  `IsFilteredAdamsChern`: Newton power-sum / Chern polynomial systems and weight-filtered
  cohomological Adams--Chern towers.
- `adamsDiffGcd`, `adamsObstructionProd`, `kratzerHillerBound`, `kratzerHillerStepEndo`,
  `kratzerHillerProjector`: universal greatest common divisor $\gcd_{k \ge 1}(k^i - k^j)$,
  Kratzer--Hiller bound $i! \cdot \prod_{j=1}^{i-1}\gcd_k(k^i - k^j)$, and integral Bézout Adams
  projector.
- `lagrangeScaledPoly`, `vandermondeWeight`, `vandermondeProjector`: degree-$2i$ integral
  Lagrange--Vandermonde polynomials, projector weights, and $(2i)!$ eigenspace projector.
- `gradedZModAdams`, `gradedZModFilteredChern`, `modSquareNewtonSystem`: concrete ground Adams,
  filtered Chern, and Newton ring realizations.

## Main results

- `isAdamsMonoidAction_iff`, `psi_comm`, `mem_adamsEigenspace_iff`, `adamsShiftEndo_apply`,
  `adamsShiftEndo_comm_psi`, `adamsSingleEliminator_zero`, `adamsSingleEliminator_succ`,
  `adamsSingleEliminator_on_eigenspace`: commutativity and eigenvalue annihilation/scaling laws.
- `isNewtonChernCompatible_iff`, `newton_chern_psi_relation`, `isFilteredAdamsChern_iff`,
  `filtered_single_eliminator_lifts_eigenspace`: Newton polynomial Chern identity modulo lower
  Chern classes and single-multiplier filtered eigenspace projection.
- `adamsDiffGcd_universal`, `kratzerHillerProjector_zero`, `kratzerHillerProjector_succ`,
  `kratzerHillerProjector_lifts_and_annihilates`, `coprime_kratzerHillerBound_of_gt`: universal
  divisibility of `adamsDiffGcd`, Kratzer--Hiller obstruction annihilation, and prime-$r > i$
  coprimality.
- `vandermondeWeight_orthogonality`, `vandermondeProjector_annihilates_and_scales`,
  `bott_adams_eigenspace_lift`, `ground_adams_eigenspace_newton_realized`: Vandermonde $(2i)!$
  orthogonality, mod-$r^m$ eigenspace lifting into
  $K_{2i-2}(\mathcal{O}_F; \mathbb{Z}/r^m\mathbb{Z})$, and ground verifications for $i = 3, 4, 5$
  and $r = 3, 5, 7$.

## References

* [C. Kratzer, *$\lambda$-structure en $K$-théorie algébrique*], J. Pure Appl. Algebra **18**
  (1980), 201--219.
* [H. Hiller, *$\lambda$-rings and algebraic $K$-theory*], J. Pure Appl. Algebra **20** (1981),
  241--266.
* [C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*],
  Invent. Math. **55** (1979), 251--295, Sections II.3--III.1.
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace PaperLib.NumberTheory.Iwasawa.BottAdamsPeriodicity.AdamsEigenspaceNewton

/-- Predicate that an additive abelian group $M$ has exponent dividing $r^m$
(`\label{def:bap-mbe-bott-symbol}`). -/
def IsModPowTorsion (r m : ℕ) (M : Type*) [AddCommGroup M] : Prop :=
  ∀ y : M, (r ^ m) • y = 0

/-- Equivalence characterization of `IsModPowTorsion` (`\label{def:bap-mbe-bott-symbol}`). -/
theorem isModPowTorsion_iff (r m : ℕ) (M : Type*) [AddCommGroup M] :
    IsModPowTorsion r m M ↔ ∀ y : M, (r ^ m) • y = 0 := by
  rfl


/-- Bézout range descent on mod-$r^m$ torsion groups: if $\gcd(N, r) = 1$ and $N \cdot y \in
\mathrm{im}(f)$, then $y \in \mathrm{im}(f)$ (`\label{thm:bap-mbe-cartan-factorial}`). -/
theorem bezout_mem_range_of_coprime_torsion {r m N : ℕ} {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (hTors : IsModPowTorsion r m B)
    (hcop : Nat.Coprime N r) {f : A →+ B} {y : B} (hNy : N • y ∈ f.range) :
    y ∈ f.range := by
  have hy0 : (r ^ m) • y = 0 := (isModPowTorsion_iff r m B).mp hTors y
  have hcop_pow : Nat.Coprime N (r ^ m) := hcop.pow_right m
  have hbez : (1 : ℤ) = (N : ℤ) * Nat.gcdA N (r ^ m) + (r ^ m : ℤ) * Nat.gcdB N (r ^ m) := by
    have hg := Nat.gcd_eq_gcd_ab N (r ^ m)
    rw [hcop_pow.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  have hy_eq : y = Nat.gcdA N (r ^ m) • (N • y) := by
    calc
      y = (1 : ℤ) • y := (one_smul ℤ y).symm
      _ = ((N : ℤ) * Nat.gcdA N (r ^ m) + (r ^ m : ℤ) * Nat.gcdB N (r ^ m)) • y := by rw [← hbez]
      _ = (Nat.gcdA N (r ^ m) * (N : ℤ)) • y + (Nat.gcdB N (r ^ m) * (r ^ m : ℤ)) • y := by
        rw [add_smul, mul_comm (N : ℤ), mul_comm (r ^ m : ℤ)]
      _ = Nat.gcdA N (r ^ m) • ((N : ℤ) • y) + Nat.gcdB N (r ^ m) • ((r ^ m : ℤ) • y) := by
        rw [mul_smul, mul_smul]
      _ = Nat.gcdA N (r ^ m) • (N • y) + 0 := by
        rw [← Int.natCast_pow, natCast_zsmul, natCast_zsmul, hy0, smul_zero]
      _ = Nat.gcdA N (r ^ m) • (N • y) := add_zero _
  rw [hy_eq]
  exact f.range.zsmul_mem hNy _



/-! ### 1. Kratzer--Hiller--Soulé Adams Operations and Commuting Elimination Operators -/

/-- Family of additive Adams operations $\psi^k : K \to+ K$ ($k \in \mathbb{N}$) on an algebraic
$K$-group (`\label{def:bap-aen-adams-ops}`). -/
structure AdamsPsiAction (KGroup : Type*) [AddCommGroup KGroup] where
  /-- The $k$-th Adams endomorphism $\psi^k : K \to+ K$. -/
  psi : ℕ → (KGroup →+ KGroup)

/-- Multiplicative monoid action axioms $\psi^1 = \mathrm{id}$ and $\psi^k \circ \psi^\ell =
\psi^{k\ell}$ for `AdamsPsiAction` (`\label{def:bap-aen-adams-ops}`). -/
def IsAdamsMonoidAction {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) : Prop :=
  A.psi 1 = AddMonoidHom.id KGroup ∧
    ∀ k ℓ : ℕ, (A.psi k).comp (A.psi ℓ) = A.psi (k * ℓ)

/-- Equivalence characterization of `IsAdamsMonoidAction` (`\label{def:bap-aen-adams-ops}`). -/
theorem isAdamsMonoidAction_iff {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) :
    IsAdamsMonoidAction A ↔
      A.psi 1 = AddMonoidHom.id KGroup ∧
        ∀ k ℓ : ℕ, (A.psi k).comp (A.psi ℓ) = A.psi (k * ℓ) := by
  rfl

/-- Pairwise commutativity $\psi^k \circ \psi^\ell = \psi^\ell \circ \psi^k$ under
`IsAdamsMonoidAction` (`\label{thm:bap-aen-single-elim}`). -/
theorem psi_comm {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} (hA : IsAdamsMonoidAction A) (k ℓ : ℕ) :
    (A.psi k).comp (A.psi ℓ) = (A.psi ℓ).comp (A.psi k) := by
  obtain ⟨_, hmul⟩ := (isAdamsMonoidAction_iff A).mp hA
  rw [hmul k ℓ, hmul ℓ k, mul_comm]

/-- Weight-$i$ Adams eigenspace $\{x \in K \mid \forall k \ge 1,\; \psi^k(x) = k^i \cdot x\}$
(`\label{def:bap-aen-adams-ops}`). -/
def adamsEigenspace {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i : ℕ) : AddSubgroup KGroup where
  carrier := {x : KGroup | ∀ k : ℕ, 1 ≤ k → A.psi k x = (k ^ i) • x}
  zero_mem' _ _ := by rw [map_zero, smul_zero]
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  neg_mem' {x} hx k hk := by rw [map_neg, hx k hk, smul_neg]

/-- Membership criterion for `adamsEigenspace` (`\label{def:bap-aen-adams-ops}`). -/
theorem mem_adamsEigenspace_iff {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i : ℕ) (x : KGroup) :
    x ∈ adamsEigenspace A i ↔ ∀ k : ℕ, 1 ≤ k → A.psi k x = (k ^ i) • x := by
  rfl

/-- Elementary Adams shift endomorphism $\psi^k - k^j \cdot \mathrm{id}_K$ killing weight $j$
(`\label{def:bap-aen-adams-ops}`). -/
def adamsShiftEndo {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (k j : ℕ) : KGroup →+ KGroup :=
  A.psi k - (k ^ j) • AddMonoidHom.id KGroup

/-- Pointwise evaluation of `adamsShiftEndo` (`\label{def:bap-aen-adams-ops}`). -/
@[simp]
theorem adamsShiftEndo_apply {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (k j : ℕ) (x : KGroup) :
    adamsShiftEndo A k j x = A.psi k x - (k ^ j) • x := by
  rfl

/-- `adamsShiftEndo A k j` commutes with every $\psi^\ell$ under `IsAdamsMonoidAction`
(`\label{thm:bap-aen-single-elim}`). -/
theorem adamsShiftEndo_comm_psi {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} (hA : IsAdamsMonoidAction A) (k j ℓ : ℕ) :
    (adamsShiftEndo A k j).comp (A.psi ℓ) = (A.psi ℓ).comp (adamsShiftEndo A k j) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  have hc := DFunLike.congr_fun (psi_comm hA k ℓ) x
  simp only [AddMonoidHom.comp_apply, adamsShiftEndo_apply, map_sub, map_nsmul] at hc ⊢
  rw [hc]

/-- Iterated single-multiplier Adams eliminator $\prod_{j = 1}^m (\psi^k - k^j \cdot \mathrm{id})$
(`\label{def:bap-aen-adams-ops}`). -/
def adamsSingleEliminator {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (k : ℕ) : ℕ → (KGroup →+ KGroup)
  | 0 => AddMonoidHom.id KGroup
  | n + 1 => (adamsShiftEndo A k (n + 1)).comp (adamsSingleEliminator A k n)

/-- Base evaluation of `adamsSingleEliminator` at $m = 0$ (`\label{def:bap-aen-adams-ops}`). -/
@[simp]
theorem adamsSingleEliminator_zero {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (k : ℕ) :
    adamsSingleEliminator A k 0 = AddMonoidHom.id KGroup := by
  rfl

/-- Step evaluation of `adamsSingleEliminator` at $n + 1$ (`\label{def:bap-aen-adams-ops}`). -/
@[simp]
theorem adamsSingleEliminator_succ {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (k n : ℕ) :
    adamsSingleEliminator A k (n + 1) =
      (adamsShiftEndo A k (n + 1)).comp (adamsSingleEliminator A k n) := by
  rfl

/-- Single-multiplier eigenvalue factor $\prod_{j = 1}^{i - 1} (k^i - k^j) \in \mathbb{Z}$
(`\label{def:bap-aen-adams-ops}`). -/
def adamsSingleFactorProd (k i : ℕ) : ℤ :=
  ∏ j ∈ Finset.Ico 1 i, ((k : ℤ) ^ i - (k : ℤ) ^ j)

private theorem endo_preserves_eigenspace {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} {φ : KGroup →+ KGroup}
    (hcomm : ∀ ℓ : ℕ, 1 ≤ ℓ → φ.comp (A.psi ℓ) = (A.psi ℓ).comp φ)
    {w : ℕ} {x : KGroup} (hx : x ∈ adamsEigenspace A w) :
    φ x ∈ adamsEigenspace A w := by
  rw [mem_adamsEigenspace_iff] at hx ⊢
  intro ℓ hℓ
  have hc := DFunLike.congr_fun (hcomm ℓ hℓ) x
  simp only [AddMonoidHom.comp_apply] at hc
  rw [← hc, hx ℓ hℓ, map_nsmul]

private theorem adamsSingleEliminator_comm_psi {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} (hA : IsAdamsMonoidAction A) (k m ℓ : ℕ) :
    (adamsSingleEliminator A k m).comp (A.psi ℓ) =
      (A.psi ℓ).comp (adamsSingleEliminator A k m) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [adamsSingleEliminator_succ, AddMonoidHom.comp_assoc, ih, ← AddMonoidHom.comp_assoc,
      adamsShiftEndo_comm_psi hA k (n + 1) ℓ, AddMonoidHom.comp_assoc]

/-- Action of `adamsSingleEliminator A k (i - 1)` on Adams eigenspaces: annihilates every lower
eigenspace $1 \le j < i$ and multiplies weight $i$ by $\prod_{j=1}^{i-1}(k^i - k^j)$
(`\label{thm:bap-aen-single-elim}`). -/
theorem adamsSingleEliminator_on_eigenspace {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} (hA : IsAdamsMonoidAction A) {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    (∀ {j : ℕ} {x : KGroup}, 1 ≤ j → j < i → x ∈ adamsEigenspace A j →
      adamsSingleEliminator A k (i - 1) x = 0) ∧
    (∀ {x : KGroup}, x ∈ adamsEigenspace A i →
      adamsSingleEliminator A k (i - 1) x = adamsSingleFactorProd k i • x) := by
  have hkill : ∀ (m j : ℕ) (x : KGroup), 1 ≤ j → j ≤ m → x ∈ adamsEigenspace A j →
      adamsSingleEliminator A k m x = 0 := by
    intro m
    induction m with
    | zero =>
      intro j _ hj1 hj0 _
      omega
    | succ n ih =>
      intro j x hj1 hjn hx
      rw [adamsSingleEliminator_succ, AddMonoidHom.comp_apply]
      rcases Nat.eq_or_lt_of_le hjn with rfl | hlt
      · have heig : adamsSingleEliminator A k n x ∈ adamsEigenspace A (n + 1) :=
          endo_preserves_eigenspace (fun ℓ _ ↦ adamsSingleEliminator_comm_psi hA k n ℓ) hx
        rw [adamsShiftEndo_apply, (mem_adamsEigenspace_iff A (n + 1) _).mp heig k hk, sub_self]
      · rw [ih j x hj1 (by omega) hx, map_zero]
  have hscale : ∀ (m : ℕ) (x : KGroup), x ∈ adamsEigenspace A i →
      adamsSingleEliminator A k m x =
        (∏ j ∈ Finset.Ico 1 (m + 1), ((k : ℤ) ^ i - (k : ℤ) ^ j)) • x := by
    intro m
    induction m with
    | zero =>
      intro x _
      simp only [adamsSingleEliminator_zero, AddMonoidHom.id_apply, Finset.Ico_self,
        Finset.prod_empty, one_smul]
    | succ n ih =>
      intro x hx
      have heig : adamsSingleEliminator A k n x ∈ adamsEigenspace A i :=
        endo_preserves_eigenspace (fun ℓ _ ↦ adamsSingleEliminator_comm_psi hA k n ℓ) hx
      rw [adamsSingleEliminator_succ, AddMonoidHom.comp_apply, adamsShiftEndo_apply,
        (mem_adamsEigenspace_iff A i _).mp heig k hk, ih x hx,
        ← natCast_zsmul _ (k ^ i), ← natCast_zsmul _ (k ^ (n + 1)), ← sub_smul, smul_smul,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1)]
      congr 1
      push_cast
      ring
  refine ⟨fun {j x} hj1 hji hx ↦ hkill (i - 1) j x hj1 (by omega) hx, fun {x} hx ↦ ?_⟩
  have hs := hscale (i - 1) x hx
  have htop : (i - 1) + 1 = i := by omega
  rw [htop] at hs
  exact hs

/-! ### 2. Newton-Polynomial Chern Relation and Filtered Cohomological Obstructions -/

/-- Newton power-sum and Chern polynomial system valued in a commutative ring $R$
(`\label{def:bap-aen-newton-filtered}`). -/
structure NewtonChernRing (KGroup R : Type*) [AddCommGroup KGroup] [CommRing R] where
  /-- Underlying Adams endomorphisms on `KGroup`. -/
  adams : AdamsPsiAction KGroup
  /-- Total Chern class components $c_w : K \to R$ ($w \ge 1$). -/
  chernPoly : ℕ → (KGroup → R)
  /-- Additive Newton power-sum components $s_w : K \to+ R$ ($w \ge 1$). -/
  powerSum : ℕ → (KGroup →+ R)

/-- Compatibility axioms for `NewtonChernRing`: monoid Adams action, power-sum scaling
$s_w(\psi^k x) = k^w s_w(x)$, Newton's symmetric-polynomial recurrence
$s_w + \sum_{t=1}^{w-1}(-1)^t c_t s_{w-t} + (-1)^w w c_w = 0$, and preservation of lower Chern
vanishing under $\psi^k$ (`\label{def:bap-aen-newton-filtered}`). -/
def IsNewtonChernCompatible {KGroup R : Type*} [AddCommGroup KGroup] [CommRing R]
    (N : NewtonChernRing KGroup R) : Prop :=
  IsAdamsMonoidAction N.adams ∧
    (∀ (w k : ℕ) (x : KGroup), 1 ≤ w → 1 ≤ k →
      N.powerSum w (N.adams.psi k x) = (k ^ w) • N.powerSum w x) ∧
    (∀ (w : ℕ) (x : KGroup), 1 ≤ w →
      N.powerSum w x +
        (∑ t ∈ Finset.Ico 1 w, (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (w - t) x)) +
        ((-1 : ℤ) ^ w * (w : ℤ)) • N.chernPoly w x = 0) ∧
    (∀ (i k : ℕ) (x : KGroup), 1 ≤ k →
      (∀ t : ℕ, 1 ≤ t → t < i → N.chernPoly t x = 0) →
      (∀ t : ℕ, 1 ≤ t → t < i → N.chernPoly t (N.adams.psi k x) = 0))

/-- Equivalence characterization of `IsNewtonChernCompatible`
(`\label{def:bap-aen-newton-filtered}`). -/
theorem isNewtonChernCompatible_iff {KGroup R : Type*} [AddCommGroup KGroup] [CommRing R]
    (N : NewtonChernRing KGroup R) :
    IsNewtonChernCompatible N ↔
      IsAdamsMonoidAction N.adams ∧
        (∀ (w k : ℕ) (x : KGroup), 1 ≤ w → 1 ≤ k →
          N.powerSum w (N.adams.psi k x) = (k ^ w) • N.powerSum w x) ∧
        (∀ (w : ℕ) (x : KGroup), 1 ≤ w →
          N.powerSum w x +
            (∑ t ∈ Finset.Ico 1 w, (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (w - t) x)) +
            ((-1 : ℤ) ^ w * (w : ℤ)) • N.chernPoly w x = 0) ∧
        (∀ (i k : ℕ) (x : KGroup), 1 ≤ k →
          (∀ t : ℕ, 1 ≤ t → t < i → N.chernPoly t x = 0) →
          (∀ t : ℕ, 1 ≤ t → t < i → N.chernPoly t (N.adams.psi k x) = 0)) := by
  rfl

/-- **Newton-Polynomial Chern Relation Modulo Lower-Weight Chern Classes**: under
`IsNewtonChernCompatible`, $(-1)^i i \cdot (c_i(\psi^k x) - k^i c_i(x))$ is an explicit combination
of lower-weight Chern classes $c_1, \dots, c_{i-1}$, so when $c_1(x) = \dots = c_{i-1}(x) = 0$ we
have $s_i(x) = (-1)^{i-1} i \cdot c_i(x)$ and $i \cdot c_i(\psi^k x) = i \cdot (k^i c_i(x))$
(`\label{thm:bap-aen-newton-relation}`). -/
theorem newton_chern_psi_relation {KGroup R : Type*} [AddCommGroup KGroup] [CommRing R]
    {N : NewtonChernRing KGroup R} (hN : IsNewtonChernCompatible N)
    {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (x : KGroup) :
    (((-1 : ℤ) ^ i * (i : ℤ)) • (N.chernPoly i (N.adams.psi k x) - (k ^ i) • N.chernPoly i x) =
      -(∑ t ∈ Finset.Ico 1 i,
          (-1 : ℤ) ^ t • (N.chernPoly t (N.adams.psi k x) *
            N.powerSum (i - t) (N.adams.psi k x))) +
        (k ^ i) • (∑ t ∈ Finset.Ico 1 i,
          (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x))) ∧
    ((∀ t : ℕ, 1 ≤ t → t < i → N.chernPoly t x = 0) →
      N.powerSum i x = ((-1 : ℤ) ^ (i - 1) * (i : ℤ)) • N.chernPoly i x ∧
        (i : ℤ) • N.chernPoly i (N.adams.psi k x) = (i : ℤ) • ((k ^ i) • N.chernPoly i x)) := by
  obtain ⟨_, hpow, hrec, hlow⟩ := (isNewtonChernCompatible_iff N).mp hN
  have hrec_x := hrec i x hi
  have hrec_psi := hrec i (N.adams.psi k x) hi
  rw [hpow i k x hi hk] at hrec_psi
  have hscale_x : (k ^ i) • N.powerSum i x +
      (k ^ i) • (∑ t ∈ Finset.Ico 1 i, (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x)) +
      ((-1 : ℤ) ^ i * (i : ℤ)) • ((k ^ i) • N.chernPoly i x) = 0 := by
    have hns := congrArg (fun r : R ↦ (k ^ i) • r) hrec_x
    simp only [smul_add, smul_zero] at hns
    have hcomm_smul : (k ^ i) • (((-1 : ℤ) ^ i * (i : ℤ)) • N.chernPoly i x) =
        ((-1 : ℤ) ^ i * (i : ℤ)) • ((k ^ i) • N.chernPoly i x) := by
      rw [← natCast_zsmul _ (k ^ i), ← natCast_zsmul _ (k ^ i), smul_smul, smul_smul, mul_comm]
    rwa [hcomm_smul] at hns
  have hdiff : ((-1 : ℤ) ^ i * (i : ℤ)) •
      (N.chernPoly i (N.adams.psi k x) - (k ^ i) • N.chernPoly i x) =
      -(∑ t ∈ Finset.Ico 1 i,
          (-1 : ℤ) ^ t • (N.chernPoly t (N.adams.psi k x) *
            N.powerSum (i - t) (N.adams.psi k x))) +
        (k ^ i) • (∑ t ∈ Finset.Ico 1 i,
          (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x)) := by
    rw [smul_sub]
    apply sub_eq_zero.mp
    calc
      (((-1 : ℤ) ^ i * (i : ℤ)) • N.chernPoly i (N.adams.psi k x) -
          ((-1 : ℤ) ^ i * (i : ℤ)) • (k ^ i) • N.chernPoly i x) -
        (-(∑ t ∈ Finset.Ico 1 i,
            (-1 : ℤ) ^ t • (N.chernPoly t (N.adams.psi k x) *
              N.powerSum (i - t) (N.adams.psi k x))) +
          (k ^ i) • (∑ t ∈ Finset.Ico 1 i,
            (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x))) =
        ((k ^ i) • N.powerSum i x +
          (∑ t ∈ Finset.Ico 1 i,
            (-1 : ℤ) ^ t • (N.chernPoly t (N.adams.psi k x) *
              N.powerSum (i - t) (N.adams.psi k x))) +
          ((-1 : ℤ) ^ i * (i : ℤ)) • N.chernPoly i (N.adams.psi k x)) -
        ((k ^ i) • N.powerSum i x +
          (k ^ i) • (∑ t ∈ Finset.Ico 1 i,
            (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x)) +
          ((-1 : ℤ) ^ i * (i : ℤ)) • ((k ^ i) • N.chernPoly i x)) := by abel
      _ = 0 := sub_eq_zero.mpr (hrec_psi.trans hscale_x.symm)
  refine ⟨hdiff, fun hvan ↦ ?_⟩
  have hsum0 : (∑ t ∈ Finset.Ico 1 i,
      (-1 : ℤ) ^ t • (N.chernPoly t x * N.powerSum (i - t) x)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [hvan t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2, zero_mul, smul_zero]
  have hvan_psi := hlow i k x hk hvan
  have hsum_psi0 : (∑ t ∈ Finset.Ico 1 i,
      (-1 : ℤ) ^ t • (N.chernPoly t (N.adams.psi k x) *
        N.powerSum (i - t) (N.adams.psi k x))) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [hvan_psi t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2, zero_mul, smul_zero]
  have hpow_eq : N.powerSum i x = ((-1 : ℤ) ^ (i - 1) * (i : ℤ)) • N.chernPoly i x := by
    rw [hsum0, add_zero] at hrec_x
    have hpow_neg : (-1 : ℤ) ^ i = -((-1 : ℤ) ^ (i - 1)) := by
      have hi1 : i = (i - 1) + 1 := by omega
      conv_lhs => rw [hi1, pow_succ]
      ring
    rw [hpow_neg, neg_mul, neg_smul, ← sub_eq_add_neg] at hrec_x
    exact eq_of_sub_eq_zero hrec_x
  rw [hsum_psi0, hsum0, neg_zero, smul_zero, add_zero] at hdiff
  have hsgn_sq : ((-1 : ℤ) ^ i) * ((-1 : ℤ) ^ i * (i : ℤ)) = (i : ℤ) := by
    rw [← mul_assoc, ← pow_add, show i + i = 2 * i by omega, pow_mul]
    norm_num
  have himul := congrArg (fun r : R ↦ ((-1 : ℤ) ^ i) • r) hdiff
  rw [smul_zero, smul_smul, hsgn_sq, smul_sub] at himul
  exact ⟨hpow_eq, sub_eq_zero.mp himul⟩

/-- Weight-filtered Adams--Chern tower $K = F^1 K \supseteq \dots \supseteq F^i K \supseteq
F^{i+1} K = 0$ with top cohomological Chern map $c_i : K \to+ H$
(`\label{def:bap-aen-newton-filtered}`). -/
structure FilteredAdamsChern (KGroup H : Type*) [AddCommGroup KGroup] [AddCommGroup H] where
  /-- Adams operations $\psi^k$ on `KGroup`. -/
  adams : AdamsPsiAction KGroup
  /-- Decreasing $\gamma$/Chern weight filtration $F^j K \le K$. -/
  filt : ℕ → AddSubgroup KGroup
  /-- Cohomological weight-$i$ Chern homomorphism $c_i : K \to+ H$. -/
  chernTop : KGroup →+ H

/-- Coherence predicate for `FilteredAdamsChern` at weight $i$: monoid Adams action,
$F^1 K = \top$, $F^{i+1} K = \bot$, graded Adams congruence $\psi^k x - k^j x \in F^{j+1} K$ for
$x \in F^j K$, and $c_i(\psi^k x) = k^i c_i(x)$ on $F^i K$
(`\label{def:bap-aen-newton-filtered}`). -/
def IsFilteredAdamsChern {KGroup H : Type*} [AddCommGroup KGroup] [AddCommGroup H]
    (F : FilteredAdamsChern KGroup H) (i : ℕ) : Prop :=
  IsAdamsMonoidAction F.adams ∧
    F.filt 1 = ⊤ ∧
    F.filt (i + 1) = ⊥ ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ i → F.filt (j + 1) ≤ F.filt j) ∧
    (∀ (j k : ℕ) (x : KGroup), 1 ≤ j → j ≤ i → 1 ≤ k → x ∈ F.filt j →
      adamsShiftEndo F.adams k j x ∈ F.filt (j + 1)) ∧
    (∀ (k : ℕ) (x : KGroup), 1 ≤ k → x ∈ F.filt i →
      F.chernTop (F.adams.psi k x) = (k ^ i) • F.chernTop x)

/-- Equivalence characterization of `IsFilteredAdamsChern`
(`\label{def:bap-aen-newton-filtered}`). -/
theorem isFilteredAdamsChern_iff {KGroup H : Type*} [AddCommGroup KGroup] [AddCommGroup H]
    (F : FilteredAdamsChern KGroup H) (i : ℕ) :
    IsFilteredAdamsChern F i ↔
      IsAdamsMonoidAction F.adams ∧
        F.filt 1 = ⊤ ∧
        F.filt (i + 1) = ⊥ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ i → F.filt (j + 1) ≤ F.filt j) ∧
        (∀ (j k : ℕ) (x : KGroup), 1 ≤ j → j ≤ i → 1 ≤ k → x ∈ F.filt j →
          adamsShiftEndo F.adams k j x ∈ F.filt (j + 1)) ∧
        (∀ (k : ℕ) (x : KGroup), 1 ≤ k → x ∈ F.filt i →
          F.chernTop (F.adams.psi k x) = (k ^ i) • F.chernTop x) := by
  rfl

private theorem filt_top_subset_adamsEigenspace {KGroup H : Type*}
    [AddCommGroup KGroup] [AddCommGroup H] {F : FilteredAdamsChern KGroup H} {i : ℕ}
    (hF : IsFilteredAdamsChern F i) (hi : 1 ≤ i) {x : KGroup} (hx : x ∈ F.filt i) :
    x ∈ adamsEigenspace F.adams i := by
  obtain ⟨_, _, hbot, _, hstep, _⟩ := (isFilteredAdamsChern_iff F i).mp hF
  rw [mem_adamsEigenspace_iff]
  intro k hk
  have hmem := hstep i k x hi le_rfl hk hx
  rw [hbot, AddSubgroup.mem_bot, adamsShiftEndo_apply] at hmem
  exact sub_eq_zero.mp hmem

/-- Single-multiplier filtered elimination: `adamsSingleEliminator F.adams k (i - 1)` projects all
of `KGroup` into $F^i K \subseteq K^{(i)}$ and multiplies $c_i$ on $F^i K$ by
$\prod_{j=1}^{i-1}(k^i - k^j)$ (`\label{thm:bap-aen-newton-relation}`). -/
theorem filtered_single_eliminator_lifts_eigenspace {KGroup H : Type*}
    [AddCommGroup KGroup] [AddCommGroup H] {F : FilteredAdamsChern KGroup H} {i k : ℕ}
    (hF : IsFilteredAdamsChern F i) (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (∀ x : KGroup, adamsSingleEliminator F.adams k (i - 1) x ∈ F.filt i ∧
      adamsSingleEliminator F.adams k (i - 1) x ∈ adamsEigenspace F.adams i) ∧
    (∀ x ∈ F.filt i, F.chernTop (adamsSingleEliminator F.adams k (i - 1) x) =
      adamsSingleFactorProd k i • F.chernTop x) := by
  obtain ⟨hA, htop1, _, _, hstep, _⟩ := (isFilteredAdamsChern_iff F i).mp hF
  have hclimb : ∀ (m : ℕ), m ≤ i - 1 → ∀ x : KGroup,
      adamsSingleEliminator F.adams k m x ∈ F.filt (m + 1) := by
    intro m hm x
    induction m with
    | zero =>
      rw [adamsSingleEliminator_zero, zero_add, htop1]
      exact AddSubgroup.mem_top x
    | succ n ih =>
      rw [adamsSingleEliminator_succ, AddMonoidHom.comp_apply]
      exact hstep (n + 1) k _ (by omega) (by omega) hk (ih (by omega))
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hmem : adamsSingleEliminator F.adams k (i - 1) x ∈ F.filt i := by
      have hm := hclimb (i - 1) le_rfl x
      rwa [show (i - 1) + 1 = i by omega] at hm
    exact ⟨hmem, filt_top_subset_adamsEigenspace hF hi hmem⟩
  · have heig := filt_top_subset_adamsEigenspace hF hi hx
    rw [(adamsSingleEliminator_on_eigenspace hA hk hi).2 heig, map_zsmul]

/-! ### 3. Sharp Kratzer--Hiller GCD Bound and Vandermonde $(2i)!$ Projector -/

/-- Universal Adams eigenvalue difference greatest common divisor
$g(i, j) = \gcd_{1 \le k \le 2^i - 2^j} (k^i - k^j) = \gcd_{k \ge 1}(k^i - k^j)$
(`\label{def:bap-aen-kratzer-hiller}`). -/
def adamsDiffGcd (i j : ℕ) : ℕ :=
  (Finset.Icc 1 (2 ^ i - 2 ^ j)).gcd (fun k ↦ k ^ i - k ^ j)

/-- Product $\prod_{j = 1}^{i - 1} \gcd_k(k^i - k^j)$ of lower-weight Adams obstruction factors
(`\label{def:bap-aen-kratzer-hiller}`). -/
def adamsObstructionProd (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico 1 i, adamsDiffGcd i j

/-- Sharp Kratzer--Hiller bound $i! \cdot \prod_{j = 1}^{i - 1} \gcd_k(k^i - k^j)$
(`\label{def:bap-aen-kratzer-hiller}`). -/
def kratzerHillerBound (i : ℕ) : ℕ :=
  i.factorial * adamsObstructionProd i

private theorem nat_pow_ge_of_le {k j i : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i) : k ^ j ≤ k ^ i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_pow (by omega : j ≠ 0), zero_pow (by omega : i ≠ 0), le_rfl]
  · exact Nat.pow_le_pow_right hk hji

/-- **Universal Divisibility of `adamsDiffGcd`**: for $1 \le j < i$, `0 < adamsDiffGcd i j`,
`adamsDiffGcd i j ∣ k^i - k^j` for *every* $k \in \mathbb{N}$, and `adamsDiffGcd i j` is the
greatest such common divisor (`\label{thm:bap-aen-kh-projector}`). -/
theorem adamsDiffGcd_universal {i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) :
    0 < adamsDiffGcd i j ∧
      (∀ k : ℕ, adamsDiffGcd i j ∣ k ^ i - k ^ j) ∧
      (∀ d : ℕ, (∀ k : ℕ, 1 ≤ k → d ∣ k ^ i - k ^ j) → d ∣ adamsDiffGcd i j) := by
  set M := 2 ^ i - 2 ^ j
  have hM_ge2 : 2 ≤ M := by
    have h2j : 2 ≤ 2 ^ j := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
    have h2i : 2 * 2 ^ j ≤ 2 ^ i := by
      calc
        2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hji
    dsimp only [M]
    omega
  have h2_mem : 2 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, hM_ge2⟩
  have hdvd_M : adamsDiffGcd i j ∣ M :=
    Finset.gcd_dvd (s := Finset.Icc 1 M) (f := fun k ↦ k ^ i - k ^ j) h2_mem
  have hpos : 0 < adamsDiffGcd i j := Nat.pos_of_dvd_of_pos hdvd_M (by omega)
  refine ⟨hpos, fun k ↦ ?_, fun d hd ↦ Finset.dvd_gcd fun k hk ↦ hd k (Finset.mem_Icc.mp hk).1⟩
  set q := k % M
  have hq_lt : q < M := Nat.mod_lt k (by omega)
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have hMk : M ∣ k := Nat.dvd_of_mod_eq_zero hq0
    have hMki : M ∣ k ^ i := dvd_pow hMk (by omega : i ≠ 0)
    have hMkj : M ∣ k ^ j := dvd_pow hMk (by omega : j ≠ 0)
    exact dvd_trans hdvd_M (Nat.dvd_sub hMki hMkj)
  · have hq_mem : q ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hq_pos, by omega⟩
    have hdvd_q : adamsDiffGcd i j ∣ q ^ i - q ^ j :=
      Finset.gcd_dvd (s := Finset.Icc 1 M) (f := fun x ↦ x ^ i - x ^ j) hq_mem
    rw [← Int.ofNat_dvd] at hdvd_M hdvd_q ⊢
    rw [Nat.cast_sub (nat_pow_ge_of_le hj1 (by omega : j ≤ i)), Nat.cast_pow, Nat.cast_pow]
      at hdvd_q ⊢
    have hk_eq : (k : ℤ) - (q : ℤ) = (M : ℤ) * ((k / M : ℕ) : ℤ) := by
      have hdiv := (Nat.div_add_mod k M).symm
      have hcast : (k : ℤ) = (M : ℤ) * ((k / M : ℕ) : ℤ) + (q : ℤ) := by
        dsimp only [q]
        exact_mod_cast hdiv
      linarith
    have hdvd_kq : (adamsDiffGcd i j : ℤ) ∣ (k : ℤ) - (q : ℤ) :=
      dvd_trans hdvd_M ⟨(k / M : ℕ), hk_eq⟩
    have hdi : (adamsDiffGcd i j : ℤ) ∣ (k : ℤ) ^ i - (q : ℤ) ^ i :=
      dvd_trans hdvd_kq (sub_dvd_pow_sub_pow (k : ℤ) (q : ℤ) i)
    have hdj : (adamsDiffGcd i j : ℤ) ∣ (k : ℤ) ^ j - (q : ℤ) ^ j :=
      dvd_trans hdvd_kq (sub_dvd_pow_sub_pow (k : ℤ) (q : ℤ) j)
    have hdiff : ((k : ℤ) ^ i - (k : ℤ) ^ j) =
        (((k : ℤ) ^ i - (q : ℤ) ^ i) - ((k : ℤ) ^ j - (q : ℤ) ^ j)) +
          ((q : ℤ) ^ i - (q : ℤ) ^ j) := by
      ring
    rw [hdiff]
    exact dvd_add (dvd_sub hdi hdj) hdvd_q

private theorem finset_gcd_bezout (s : Finset ℕ) (f : ℕ → ℕ) :
    ∃ c : ℕ → ℤ, ((s.gcd f : ℕ) : ℤ) = ∑ x ∈ s, c x * (f x : ℤ) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun _ ↦ 0, ?_⟩
    simp only [Finset.gcd_empty, Finset.sum_empty]
    rfl
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    have hbez := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
    let A := Nat.gcdA (f a) (s.gcd f)
    let B := Nat.gcdB (f a) (s.gcd f)
    refine ⟨fun x ↦ if x = a then A else B * c x, ?_⟩
    change ((Nat.gcd (f a) (s.gcd f) : ℕ) : ℤ) = _
    simp only [Finset.sum_insert ha, ↓reduceIte]
    have hsum : (∑ x ∈ s, (if x = a then A else B * c x) * (f x : ℤ)) =
        B * ∑ x ∈ s, c x * (f x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [ite_eq_right hne, mul_assoc]
    rw [hsum, ← hc, hbez]
    ring

private theorem addMonoidHom_sum_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (s : Finset ℕ) (F : ℕ → (A →+ B)) (x : A) :
    (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, AddMonoidHom.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]

/-- Bézout step Adams endomorphism $\Phi_{i, j}(\psi) = \sum_{k=1}^{2^i - 2^j} c_{i, j}(k)
(\psi^k - k^j \cdot \mathrm{id})$ killing weight $j$ and scaling weight $i$ by `adamsDiffGcd i j`
(`\label{def:bap-aen-kratzer-hiller}`). -/
def kratzerHillerStepEndo {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i j : ℕ) : KGroup →+ KGroup :=
  let s := Finset.Icc 1 (2 ^ i - 2 ^ j)
  let coeff := Classical.choose (finset_gcd_bezout s (fun k ↦ k ^ i - k ^ j))
  ∑ k ∈ s, coeff k • adamsShiftEndo A k j

/-- Iterated Kratzer--Hiller Adams projector $\Pi_{i, m}^{\mathrm{KH}}(\psi) =
\Phi_{i, m}(\psi) \circ \dots \circ \Phi_{i, 1}(\psi)$ (full projector at $m = i - 1$)
(`\label{def:bap-aen-kratzer-hiller}`). -/
def kratzerHillerProjector {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i : ℕ) : ℕ → (KGroup →+ KGroup)
  | 0 => AddMonoidHom.id KGroup
  | n + 1 => (kratzerHillerStepEndo A i (n + 1)).comp (kratzerHillerProjector A i n)

/-- Base evaluation of `kratzerHillerProjector` at $m = 0$
(`\label{def:bap-aen-kratzer-hiller}`). -/
@[simp]
theorem kratzerHillerProjector_zero {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i : ℕ) :
    kratzerHillerProjector A i 0 = AddMonoidHom.id KGroup := by
  rfl

/-- Step evaluation of `kratzerHillerProjector` at $n + 1$
(`\label{def:bap-aen-kratzer-hiller}`). -/
@[simp]
theorem kratzerHillerProjector_succ {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i n : ℕ) :
    kratzerHillerProjector A i (n + 1) =
      (kratzerHillerStepEndo A i (n + 1)).comp (kratzerHillerProjector A i n) := by
  rfl

/-- **Kratzer--Hiller Projector Obstruction Annihilation and Weight-$i$ Scaling**: under
`IsFilteredAdamsChern F i` ($1 \le i$), `kratzerHillerProjector F.adams i (i - 1)` projects all of
`KGroup` into $F^i K \subseteq K^{(i)}$ and multiplies every $x \in F^i K$ (and $c_i(x)$) by
`adamsObstructionProd i` $= \prod_{j=1}^{i-1}\gcd_k(k^i - k^j)$
(`\label{thm:bap-aen-kh-projector}`). -/
theorem kratzerHillerProjector_lifts_and_annihilates {KGroup H : Type*}
    [AddCommGroup KGroup] [AddCommGroup H] {F : FilteredAdamsChern KGroup H} {i : ℕ}
    (hF : IsFilteredAdamsChern F i) (hi : 1 ≤ i) :
    (∀ x : KGroup, kratzerHillerProjector F.adams i (i - 1) x ∈ F.filt i ∧
      kratzerHillerProjector F.adams i (i - 1) x ∈ adamsEigenspace F.adams i) ∧
    (∀ x ∈ F.filt i, kratzerHillerProjector F.adams i (i - 1) x = adamsObstructionProd i • x ∧
      F.chernTop (kratzerHillerProjector F.adams i (i - 1) x) =
        adamsObstructionProd i • F.chernTop x) := by
  obtain ⟨_, htop1, _, _, hstep, _⟩ := (isFilteredAdamsChern_iff F i).mp hF
  have hstep_filt : ∀ (j : ℕ), 1 ≤ j → j < i → ∀ x ∈ F.filt j,
      kratzerHillerStepEndo F.adams i j x ∈ F.filt (j + 1) := by
    intro j hj1 hji x hx
    dsimp only [kratzerHillerStepEndo]
    rw [addMonoidHom_sum_apply]
    refine AddSubgroup.sum_mem (F.filt (j + 1)) fun k hk ↦ ?_
    rw [AddMonoidHom.zsmul_apply]
    exact AddSubgroup.zsmul_mem (F.filt (j + 1))
      (hstep j k x hj1 (by omega) (Finset.mem_Icc.mp hk).1 hx) _
  have hstep_top : ∀ (j : ℕ), 1 ≤ j → j < i → ∀ x ∈ F.filt i,
      kratzerHillerStepEndo F.adams i j x = adamsDiffGcd i j • x := by
    intro j hj1 hji x hx
    have heig := filt_top_subset_adamsEigenspace hF hi hx
    set s := Finset.Icc 1 (2 ^ i - 2 ^ j)
    let f : ℕ → ℕ := fun k ↦ k ^ i - k ^ j
    have hbez := Classical.choose_spec (finset_gcd_bezout s f)
    let coeff := Classical.choose (finset_gcd_bezout s f)
    change (∑ k ∈ s, coeff k • adamsShiftEndo F.adams k j) x = adamsDiffGcd i j • x
    rw [addMonoidHom_sum_apply]
    have hterm : ∀ k ∈ s, (coeff k • adamsShiftEndo F.adams k j) x =
        (coeff k * (f k : ℤ)) • x := by
      intro k hk
      rw [AddMonoidHom.zsmul_apply, adamsShiftEndo_apply,
        (mem_adamsEigenspace_iff F.adams i x).mp heig k (Finset.mem_Icc.mp hk).1,
        ← natCast_zsmul _ (k ^ i), ← natCast_zsmul _ (k ^ j), ← sub_smul, smul_smul]
      congr 2
      dsimp only [f]
      rw [Nat.cast_sub (nat_pow_ge_of_le hj1 (by omega : j ≤ i))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← hbez]
    exact natCast_zsmul x (adamsDiffGcd i j)
  have hclimb : ∀ (m : ℕ), m ≤ i - 1 → ∀ x : KGroup,
      kratzerHillerProjector F.adams i m x ∈ F.filt (m + 1) := by
    intro m hm x
    induction m with
    | zero =>
      rw [kratzerHillerProjector_zero, zero_add, htop1]
      exact AddSubgroup.mem_top x
    | succ n ih =>
      rw [kratzerHillerProjector_succ, AddMonoidHom.comp_apply]
      exact hstep_filt (n + 1) (by omega) (by omega) _ (ih (by omega))
  have hscale : ∀ (m : ℕ), m ≤ i - 1 → ∀ x ∈ F.filt i,
      kratzerHillerProjector F.adams i m x =
        (∏ j ∈ Finset.Ico 1 (m + 1), adamsDiffGcd i j) • x := by
    intro m hm x hx
    induction m with
    | zero =>
      simp only [kratzerHillerProjector_zero, AddMonoidHom.id_apply, Finset.Ico_self,
        Finset.prod_empty, one_smul]
    | succ n ih =>
      rw [kratzerHillerProjector_succ, AddMonoidHom.comp_apply, ih (by omega),
        map_nsmul, hstep_top (n + 1) (by omega) (by omega) x hx, ← mul_smul,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), mul_comm]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hm : kratzerHillerProjector F.adams i (i - 1) x ∈ F.filt i := by
      have hc := hclimb (i - 1) le_rfl x
      rwa [show (i - 1) + 1 = i by omega] at hc
    exact ⟨hm, filt_top_subset_adamsEigenspace hF hi hm⟩
  · have hs := hscale (i - 1) le_rfl x hx
    rw [show (i - 1) + 1 = i by omega] at hs
    change kratzerHillerProjector F.adams i (i - 1) x = adamsObstructionProd i • x at hs
    exact ⟨hs, by rw [hs, map_nsmul]⟩

private theorem coprime_kratzerHillerBound_of_gt_aux {r i : ℕ} [Fact (Nat.Prime r)]
    (_hi : 1 ≤ i) (hir : i < r) :
    Nat.Coprime (kratzerHillerBound i) r := by
  have hr : Nat.Prime r := Fact.out
  have hcop_fact : ∀ n : ℕ, n < r → Nat.Coprime n.factorial r := by
    intro n hn
    induction n with
    | zero => exact Nat.coprime_one_left r
    | succ m ih =>
      rw [Nat.factorial_succ]
      have hndvd : ¬ r ∣ m + 1 := fun hdvd ↦ by
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact ((hr.coprime_iff_not_dvd.mpr hndvd).symm).mul_left (ih (by omega))
  have hcop_each : ∀ j ∈ Finset.Ico 1 i, Nat.Coprime (adamsDiffGcd i j) r := by
    intro j hj
    obtain ⟨hj1, hji⟩ := Finset.mem_Ico.mp hj
    let P : Polynomial (ZMod r) := Polynomial.X ^ i - Polynomial.X ^ j
    have hP_coeff : P.coeff i = 1 := by
      dsimp only [P]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.coeff_X_pow,
        ite_eq_right (by omega : i ≠ j), sub_zero]
    have hP_ne : P ≠ 0 := fun h0 ↦ one_ne_zero (hP_coeff.symm.trans (by
      rw [h0]
      rfl))
    have hP_deg : P.natDegree ≤ i := by
      dsimp only [P]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le i
      · exact le_trans (Polynomial.natDegree_X_pow_le j) (by omega)
    have hex_nonroot : ∃ c : ZMod r, P.eval c ≠ 0 := by
      by_contra hall
      have hall' : ∀ c : ZMod r, P.eval c = 0 := fun c ↦
        Decidable.byContradiction fun hne ↦ hall ⟨c, hne⟩
      have hsub : (Finset.univ : Finset (ZMod r)).val ⊆ P.roots := fun c _ ↦
        (Polynomial.mem_roots hP_ne).mpr (hall' c)
      have hcard := Polynomial.card_le_degree_of_subset_roots hsub
      rw [Finset.card_univ, ZMod.card r] at hcard
      omega
    obtain ⟨c, hc⟩ := hex_nonroot
    let k : ℕ := if c.val = 0 then r else c.val
    have hk_cast : (k : ZMod r) = c := by
      dsimp only [k]
      split_ifs with h0
      · rw [ZMod.natCast_self]
        exact (ZMod.val_eq_zero c).mp h0 |>.symm
      · exact ZMod.natCast_zmod_val c
    have hnot_dvd_k : ¬ r ∣ k ^ i - k ^ j := by
      intro hdvd
      apply hc
      dsimp only [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
        ← hk_cast, ← Nat.cast_pow, ← Nat.cast_pow,
        ← Nat.cast_sub (nat_pow_ge_of_le hj1 (by omega : j ≤ i))]
      exact (ZMod.natCast_eq_zero_iff (k ^ i - k ^ j) r).mpr hdvd
    have hnot_dvd_gcd : ¬ r ∣ adamsDiffGcd i j := fun hg ↦
      hnot_dvd_k (dvd_trans hg ((adamsDiffGcd_universal hj1 hji).2.1 k))
    exact (hr.coprime_iff_not_dvd.mpr hnot_dvd_gcd).symm
  have hcop_prod : Nat.Coprime (adamsObstructionProd i) r :=
    Finset.prod_induction (fun j ↦ adamsDiffGcd i j) (fun n ↦ Nat.Coprime n r)
      (fun _ _ ha hb ↦ ha.mul_left hb) (Nat.coprime_one_left r) hcop_each
  exact (hcop_fact i hir).mul_left hcop_prod

/-- **Prime-$r > i$ Coprimality of `kratzerHillerBound`**: for every prime $r > i$ ($1 \le i$),
$\gcd(i! \cdot \prod_{j=1}^{i-1}\gcd_k(k^i - k^j), r) = 1$, upgrading Kratzer--Hiller lifting to
invertible scalars modulo $r^m$ (`\label{thm:bap-aen-kh-projector}`). -/
theorem coprime_kratzerHillerBound_of_gt {r i : ℕ} (hr : Nat.Prime r) (hi : 1 ≤ i) (hir : i < r) :
    Nat.Coprime (kratzerHillerBound i) r :=
  @coprime_kratzerHillerBound_of_gt_aux r i ⟨hr⟩ hi hir

/-- Scaled Lagrange interpolation polynomial $L_{N, m}(X) = (-1)^{N - m}\binom{N}{m}
\prod_{s \in \{0, \dots, N\} \setminus \{m\}}(X - s) \in \mathbb{Z}[X]$
(`\label{def:bap-aen-vandermonde}`). -/
def lagrangeScaledPoly (N m : ℕ) : Polynomial ℤ :=
  ((-1 : ℤ) ^ (N - m) * (Nat.choose N m : ℤ)) •
    ∏ s ∈ (Finset.range (N + 1)).erase m, (Polynomial.X - Polynomial.C (s : ℤ))

/-- Coefficient $w_{2i, i}(m) \in \mathbb{Z}$ of $X^i$ in $L_{2i, m}(X)$ defining the $(2i)!$
Vandermonde projector (`\label{def:bap-aen-vandermonde}`). -/
def vandermondeWeight (i m : ℕ) : ℤ :=
  (lagrangeScaledPoly (2 * i) m).coeff i

private theorem prod_sub_left_range :
    ∀ m : ℕ, (∏ s ∈ Finset.range m, ((m : ℤ) - (s : ℤ))) = (m.factorial : ℤ)
  | 0 => by simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one]
  | k + 1 => by
    have hshift : (∏ s ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℤ) - (s : ℤ))) =
        (((k + 1 : ℕ) : ℤ) - 0) *
          ∏ s ∈ Finset.range k, ((k : ℤ) - (s : ℤ)) := by
      rw [Finset.prod_range_succ']
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      push_cast
      ring
    rw [hshift, sub_zero, prod_sub_left_range k, Nat.factorial_succ, Nat.cast_mul]

private theorem prod_sub_right_Ico (m : ℕ) :
    ∀ d : ℕ, (∏ s ∈ Finset.Ico (m + 1) (m + 1 + d), ((m : ℤ) - (s : ℤ))) =
      (-1 : ℤ) ^ d * (d.factorial : ℤ)
  | 0 => by
    simp only [add_zero, Finset.Ico_self, Finset.prod_empty, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one]
  | d + 1 => by
    have htop : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [htop, Finset.prod_Ico_succ_top (by omega : m + 1 ≤ m + 1 + d), prod_sub_right_Ico m d,
      pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private theorem eval_lagrangeScaledPoly {N m t : ℕ} (hm : m ≤ N) (ht : t ≤ N) :
    (lagrangeScaledPoly N m).eval (t : ℤ) = if t = m then (N.factorial : ℤ) else 0 := by
  dsimp only [lagrangeScaledPoly]
  rw [Polynomial.eval_smul, Polynomial.eval_prod]
  by_cases htm : t = m
  · subst htm
    rw [ite_eq_left rfl]
    have hsplit : (Finset.range (N + 1)).erase t =
        Finset.range t ∪ Finset.Ico (t + 1) (N + 1) := by
      ext s
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico (t + 1) (N + 1)) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := Finset.mem_range.mp hs1
      have h2 := (Finset.mem_Ico.mp hs2).1
      omega
    have heval_lin : ∀ s : ℕ,
        (Polynomial.X - Polynomial.C (s : ℤ)).eval (t : ℤ) = (t : ℤ) - (s : ℤ) := fun s ↦ by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [heval_lin]
    rw [hsplit, Finset.prod_union hdisj, prod_sub_left_range t]
    have hN_eq : N + 1 = t + 1 + (N - t) := by omega
    rw [hN_eq, prod_sub_right_Ico t (N - t)]
    have hchoose : (Nat.choose N t : ℤ) * (t.factorial : ℤ) * ((N - t).factorial : ℤ) =
        (N.factorial : ℤ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht
    have hsgn : (-1 : ℤ) ^ (N - t) * (-1 : ℤ) ^ (N - t) = 1 := by
      rw [← pow_add, show (N - t) + (N - t) = 2 * (N - t) by omega, pow_mul]
      norm_num
    change ((-1 : ℤ) ^ (N - t) * (Nat.choose N t : ℤ)) *
        ((t.factorial : ℤ) * ((-1 : ℤ) ^ (N - t) * ((N - t).factorial : ℤ))) = _
    calc
      ((-1 : ℤ) ^ (N - t) * (Nat.choose N t : ℤ)) *
          ((t.factorial : ℤ) * ((-1 : ℤ) ^ (N - t) * ((N - t).factorial : ℤ))) =
          ((-1 : ℤ) ^ (N - t) * (-1 : ℤ) ^ (N - t)) *
            ((Nat.choose N t : ℤ) * (t.factorial : ℤ) * ((N - t).factorial : ℤ)) := by ring
      _ = (N.factorial : ℤ) := by rw [hsgn, one_mul, hchoose]
  · rw [ite_eq_right htm]
    have ht_mem : t ∈ (Finset.range (N + 1)).erase m :=
      Finset.mem_erase.mpr ⟨htm, Finset.mem_range.mpr (by omega)⟩
    have hzero : (∏ x ∈ (Finset.range (N + 1)).erase m,
        (Polynomial.X - Polynomial.C (x : ℤ)).eval (t : ℤ)) = 0 :=
      Finset.prod_eq_zero ht_mem (by rw [Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self])
    rw [hzero, smul_zero]

private theorem natDegree_lagrangeScaledPoly_le {N m : ℕ} (hm : m ≤ N) :
    (lagrangeScaledPoly N m).natDegree ≤ N := by
  dsimp only [lagrangeScaledPoly]
  refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le ((Finset.range (N + 1)).erase m)
    (fun s : ℕ ↦ Polynomial.X - Polynomial.C (s : ℤ))) ?_
  have hle1 : (∑ s ∈ (Finset.range (N + 1)).erase m,
      (Polynomial.X - Polynomial.C (s : ℤ)).natDegree) ≤
      ∑ _s ∈ (Finset.range (N + 1)).erase m, 1 := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C]
      omega
  refine le_trans hle1 ?_
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm_mem, Finset.card_range]
  omega

private theorem poly_eval_sum (s : Finset ℕ) (F : ℕ → Polynomial ℤ) (x : ℤ) :
    (∑ m ∈ s, F m).eval x = ∑ m ∈ s, (F m).eval x := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Polynomial.eval_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem poly_coeff_sum (s : Finset ℕ) (F : ℕ → Polynomial ℤ) (i : ℕ) :
    (∑ m ∈ s, F m).coeff i = ∑ m ∈ s, (F m).coeff i := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- **Vandermonde--Lagrange $(2i)!$ Orthogonality Identity**: for $1 \le i$ and $1 \le j \le 2i$,
$\sum_{m=1}^{2i} w_{2i, i}(m) \cdot m^j$ equals $(2i)!$ if $j = i$ and $0$ if $j \ne i$
(`\label{thm:bap-aen-vandermonde-lift}`). -/
theorem vandermondeWeight_orthogonality {i j : ℕ} (hi : 1 ≤ i) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * i) :
    (∑ m ∈ Finset.Icc 1 (2 * i), vandermondeWeight i m * (m : ℤ) ^ j) =
      if j = i then ((2 * i).factorial : ℤ) else 0 := by
  set N := 2 * i
  let P : Polynomial ℤ :=
    (∑ m ∈ Finset.range (N + 1), Polynomial.C ((m : ℤ) ^ j) * lagrangeScaledPoly N m) -
      (Polynomial.C (N.factorial : ℤ) * Polynomial.X ^ j)
  have hP_deg : P.natDegree ≤ N := by
    dsimp only [P]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact natDegree_lagrangeScaledPoly_le (by
        have := Finset.mem_range.mp hm
        omega)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact le_trans (Polynomial.natDegree_X_pow_le j) hj2
  have hP_eval : ∀ t ∈ Finset.range (N + 1), P.eval (t : ℤ) = 0 := by
    intro t ht
    have ht_le : t ≤ N := by
      have := Finset.mem_range.mp ht
      omega
    dsimp only [P]
    rw [Polynomial.eval_sub, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : (∑ m ∈ Finset.range (N + 1),
        (Polynomial.C ((m : ℤ) ^ j) * lagrangeScaledPoly N m).eval (t : ℤ)) =
        (t : ℤ) ^ j * (N.factorial : ℤ) := by
      calc
        (∑ m ∈ Finset.range (N + 1),
            (Polynomial.C ((m : ℤ) ^ j) * lagrangeScaledPoly N m).eval (t : ℤ)) =
            ∑ m ∈ Finset.range (N + 1),
              if m = t then (m : ℤ) ^ j * (N.factorial : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C,
            eval_lagrangeScaledPoly (by
              have := Finset.mem_range.mp hm
              omega) ht_le]
          by_cases hmt : m = t
          · subst hmt
            rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right (Ne.symm hmt), ite_eq_right hmt, mul_zero]
        _ = (t : ℤ) ^ j * (N.factorial : ℤ) := by
          rw [Finset.sum_ite_eq' (Finset.range (N + 1)) t, ite_eq_left ht]
    rw [hsum, mul_comm ((N.factorial : ℤ)), sub_self]
  have hP_zero : P = 0 := by
    by_contra hne
    let Z : Finset ℤ := (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)
    have hZ_sub : Z.val ⊆ P.roots := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
      exact (Polynomial.mem_roots hne).mpr (hP_eval t ht)
    have hcard := Polynomial.card_le_degree_of_subset_roots hZ_sub
    have hZ_card : Z.card = N + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  have hcoeff := congrArg (fun q : Polynomial ℤ ↦ q.coeff i) hP_zero
  dsimp only [P] at hcoeff
  rw [Polynomial.coeff_zero, Polynomial.coeff_sub, poly_coeff_sum,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  have hsplit_sum : (∑ m ∈ Finset.range (N + 1),
      (Polynomial.C ((m : ℤ) ^ j) * lagrangeScaledPoly N m).coeff i) =
      ∑ m ∈ Finset.Icc 1 N, vandermondeWeight i m * (m : ℤ) ^ j := by
    have hunion : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hunion, Finset.sum_insert (by
      simp only [Finset.mem_Icc]
      omega)]
    rw [Polynomial.coeff_C_mul, Nat.cast_zero, zero_pow (by omega : j ≠ 0), zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_C_mul, mul_comm]
    rfl
  rw [hsplit_sum] at hcoeff
  have hrhs := sub_eq_zero.mp hcoeff
  rw [hrhs]
  by_cases hij : j = i
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]

/-- Integral Vandermonde--Lagrange Adams projector $\Pi_{2i, i}^{\mathrm{Vand}}(\psi) =
\sum_{m=1}^{2i} w_{2i, i}(m) \cdot \psi^m$ (`\label{def:bap-aen-vandermonde}`). -/
def vandermondeProjector {KGroup : Type*} [AddCommGroup KGroup]
    (A : AdamsPsiAction KGroup) (i : ℕ) : KGroup →+ KGroup :=
  ∑ m ∈ Finset.Icc 1 (2 * i), vandermondeWeight i m • A.psi m

/-- **Vandermonde $(2i)!$ Projector Eigenvalue Action**: `vandermondeProjector A i` commutes with
all $\psi^\ell$, annihilates every non-weight-$i$ Adams eigenspace $j \in \{1, \dots, 2i\}
\setminus \{i\}$, and multiplies weight $i$ by $(2i)!$ (`\label{thm:bap-aen-vandermonde-lift}`). -/
theorem vandermondeProjector_annihilates_and_scales {KGroup : Type*} [AddCommGroup KGroup]
    {A : AdamsPsiAction KGroup} (hA : IsAdamsMonoidAction A) {i : ℕ} (hi : 1 ≤ i) :
    (∀ ℓ : ℕ, (vandermondeProjector A i).comp (A.psi ℓ) =
      (A.psi ℓ).comp (vandermondeProjector A i)) ∧
    (∀ {j : ℕ} {x : KGroup}, 1 ≤ j → j ≤ 2 * i → j ≠ i → x ∈ adamsEigenspace A j →
      vandermondeProjector A i x = 0) ∧
    (∀ {x : KGroup}, x ∈ adamsEigenspace A i →
      vandermondeProjector A i x = (2 * i).factorial • x) := by
  have heval_eig : ∀ {j : ℕ} {x : KGroup}, 1 ≤ j → j ≤ 2 * i → x ∈ adamsEigenspace A j →
      vandermondeProjector A i x =
        (∑ m ∈ Finset.Icc 1 (2 * i), vandermondeWeight i m * (m : ℤ) ^ j) • x := by
    intro j x _ _ hx
    dsimp only [vandermondeProjector]
    rw [addMonoidHom_sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [AddMonoidHom.zsmul_apply, (mem_adamsEigenspace_iff A j x).mp hx m (Finset.mem_Icc.mp hm).1,
      ← natCast_zsmul _ (m ^ j), smul_smul, Nat.cast_pow]
  refine ⟨fun ℓ ↦ ?_, fun {j x} hj1 hj2 hne hx ↦ ?_, fun {x} hx ↦ ?_⟩
  · refine AddMonoidHom.ext fun x ↦ ?_
    dsimp only [vandermondeProjector]
    rw [AddMonoidHom.comp_apply, addMonoidHom_sum_apply, AddMonoidHom.comp_apply,
      addMonoidHom_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply, map_zsmul]
    have hc := DFunLike.congr_fun (psi_comm hA m ℓ) x
    simp only [AddMonoidHom.comp_apply] at hc
    rw [hc]
  · rw [heval_eig hj1 hj2 hx, vandermondeWeight_orthogonality hi hj1 hj2, ite_eq_right hne,
      zero_smul]
  · rw [heval_eig hi (by omega) hx, vandermondeWeight_orthogonality hi hi (by omega),
      ite_eq_left rfl, natCast_zsmul]

/-- **Bott--Adams Eigenspace Lifting into $K_{2i-2}(\mathcal{O}_F; \mathbb{Z}/r^m\mathbb{Z})$**:
given a filtered Adams--Chern system on $K = K_{2i-2}(\mathcal{O}_F; \mathbb{Z}/r^m\mathbb{Z})$
where every cohomology target $y \in H$ admits a Bott/Newton $i!$-multiple preimage in $F^i K$
contaminated by arbitrary lower-weight obstructions in $K$, applying `kratzerHillerProjector`
produces a genuine weight-$i$ Adams eigenclass $\xi \in K^{(i)}$ with $c_i(\xi) =
\mathrm{kratzerHillerBound}(i) \cdot y$, and when $r > i$ is prime (`IsModPowTorsion r m H`), lifts
$y$ on the nose (`\label{thm:bap-aen-vandermonde-lift}`). -/
theorem bott_adams_eigenspace_lift {KGroup H : Type*}
    [AddCommGroup KGroup] [AddCommGroup H] {F : FilteredAdamsChern KGroup H} {i : ℕ}
    (hF : IsFilteredAdamsChern F i) (hi : 1 ≤ i)
    (hRawLift : ∀ y : H, ∃ u_top ∈ F.filt i, ∃ u_low : KGroup,
      F.chernTop u_top = i.factorial • y ∧
        kratzerHillerProjector F.adams i (i - 1) u_low = 0) :
    (∀ y : H, ∃ ξ ∈ adamsEigenspace F.adams i,
      F.chernTop ξ = kratzerHillerBound i • y) ∧
    (∀ {r m : ℕ}, Nat.Prime r → i < r → IsModPowTorsion r m H →
      ∀ y : H, ∃ ξ₀ ∈ adamsEigenspace F.adams i, F.chernTop ξ₀ = y) := by
  obtain ⟨hLiftAll, hScaleTop⟩ := kratzerHillerProjector_lifts_and_annihilates hF hi
  have hkh : ∀ y : H, ∃ ξ ∈ adamsEigenspace F.adams i,
      F.chernTop ξ = kratzerHillerBound i • y := by
    intro y
    obtain ⟨u_top, htop, u_low, hch, hlow0⟩ := hRawLift y
    let ξ := kratzerHillerProjector F.adams i (i - 1) (u_top + u_low)
    have hξ_eig : ξ ∈ adamsEigenspace F.adams i := (hLiftAll (u_top + u_low)).2
    have hξ_val : ξ = adamsObstructionProd i • u_top := by
      dsimp only [ξ]
      rw [map_add, hlow0, add_zero, (hScaleTop u_top htop).1]
    refine ⟨ξ, hξ_eig, ?_⟩
    rw [hξ_val, map_nsmul, hch, ← mul_smul, mul_comm]
    rfl
  refine ⟨hkh, fun {r m} hr hir hTors y ↦ ?_⟩
  let chEig : ↥(adamsEigenspace F.adams i) →+ H :=
    F.chernTop.comp (adamsEigenspace F.adams i).subtype
  have hmem_kh : kratzerHillerBound i • y ∈ chEig.range := by
    obtain ⟨ξ, hξ, hchξ⟩ := hkh y
    exact ⟨⟨ξ, hξ⟩, hchξ⟩
  have hcop := coprime_kratzerHillerBound_of_gt hr hi hir
  obtain ⟨⟨ξ₀, hξ₀⟩, hch₀⟩ := bezout_mem_range_of_coprime_torsion hTors hcop hmem_kh
  exact ⟨ξ₀, hξ₀, hch₀⟩

/-! ### 4. Closed Concrete Ground Instantiations for $i = 3, 4, 5$ and $r = 3, 5, 7$ -/

/-- Concrete multi-weight Adams system on `Fin N → ZMod (r ^ m)` where coordinate $t$ carries Adams
weight $t + 1$ (`\label{prop:bap-aen-ground}`). -/
def gradedZModAdams (N r m : ℕ) : AdamsPsiAction (Fin N → ZMod (r ^ m)) where
  psi k :=
    { toFun := fun f t ↦ (k ^ (t.1 + 1)) • f t
      map_zero' := by
        ext
        exact smul_zero _
      map_add' := fun a b ↦ by
        ext
        exact smul_add _ _ _ }

/-- Concrete filtered Adams--Chern system on `Fin i → ZMod (r ^ m)` with decreasing coordinate
filtration and weight-$i$ top projection (`\label{prop:bap-aen-ground}`). -/
def gradedZModFilteredChern (i r m : ℕ) (hi : 1 ≤ i) :
    FilteredAdamsChern (Fin i → ZMod (r ^ m)) (ZMod (r ^ m)) where
  adams := gradedZModAdams i r m
  filt j :=
    { carrier := {f | ∀ t : Fin i, t.1 + 1 < j → f t = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {a b} ha hb t ht ↦ by
        change a t + b t = 0
        rw [ha t ht, hb t ht, add_zero]
      neg_mem' := fun {a} ha t ht ↦ by
        change -a t = 0
        rw [ha t ht, neg_zero] }
  chernTop :=
    { toFun := fun f ↦ f ⟨i - 1, by omega⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Concrete weight-$n$ square-zero Newton Chern ring system on $\mathbb{Z}$ valued in
$\mathbb{Z}/r^2\mathbb{Z}$ with $c_n(x) = r x$ and $s_n(x) = (-1)^{n-1} n r x$
(`\label{prop:bap-aen-ground}`). -/
def modSquareNewtonSystem (n r : ℕ) : NewtonChernRing ℤ (ZMod (r ^ 2)) where
  adams := { psi := fun k ↦ AddMonoidHom.mulLeft ((k : ℤ) ^ n) }
  chernPoly w x := if w = n then ((r : ℤ) * x : ZMod (r ^ 2)) else 0
  powerSum w :=
    if w = n then
      { toFun := fun x ↦ (((-1 : ℤ) ^ (n - 1) * (n : ℤ) * (r : ℤ) * x : ℤ) : ZMod (r ^ 2))
        map_zero' := by simp only [mul_zero, Int.cast_zero]
        map_add' := fun a b ↦ by
          push_cast
          ring }
    else 0

/-- **Master Ground Realization across $i \in \{3, 4, 5\}$ and $r \in \{3, 5, 7\}$**: verifies
exact Kratzer--Hiller bounds ($72, 1152, 345600$), `IsNewtonChernCompatible` for
`modSquareNewtonSystem i r`, `IsFilteredAdamsChern` across all $(i, r, m)$, lower-weight
obstruction annihilation by `kratzerHillerProjector`, and exact mod-$r^2$ weight-$i$ eigenspace
surjectivity for all five pairs $r > i$: $(3, 5), (3, 7), (4, 5), (4, 7), (5, 7)$
(`\label{prop:bap-aen-ground}`). -/
theorem ground_adams_eigenspace_newton_realized :
    (adamsObstructionProd 3 = 12 ∧ kratzerHillerBound 3 = 72) ∧
    (adamsObstructionProd 4 = 48 ∧ kratzerHillerBound 4 = 1152) ∧
    (adamsObstructionProd 5 = 2880 ∧ kratzerHillerBound 5 = 345600) ∧
    (∀ (n r : ℕ), 1 ≤ n → IsNewtonChernCompatible (modSquareNewtonSystem n r) ∧
      (modSquareNewtonSystem 3 5).chernPoly 3 1 ≠ 0) ∧
    (∀ (i r m : ℕ) (hi : 1 ≤ i), IsFilteredAdamsChern (gradedZModFilteredChern i r m hi) i) ∧
    (∀ (i r : ℕ) (hi : 1 ≤ i), i ∈ ({3, 4, 5} : Finset ℕ) → r ∈ ({3, 5, 7} : Finset ℕ) →
      let F := gradedZModFilteredChern i r 2 hi
      let ξ := kratzerHillerProjector F.adams i (i - 1) (fun _ ↦ 1)
      ξ ∈ adamsEigenspace F.adams i ∧
        (∀ t : Fin i, t.1 + 1 < i → ξ t = 0) ∧
        F.chernTop ξ = (adamsObstructionProd i : ZMod (r ^ 2))) ∧
    (∀ (i r : ℕ) (hi : 1 ≤ i),
      (i = 3 ∧ r = 5 ∨ i = 3 ∧ r = 7 ∨ i = 4 ∧ r = 5 ∨ i = 4 ∧ r = 7 ∨ i = 5 ∧ r = 7) →
      ∀ y : ZMod (r ^ 2), ∃ ξ ∈ adamsEigenspace (gradedZModAdams i r 2) i,
        (gradedZModFilteredChern i r 2 hi).chernTop ξ = y) := by
  have hmod_dvd : ∀ (d : ℕ) {i j : ℕ}, 0 < d → 1 ≤ j → j ≤ i →
      (∀ r : ℕ, r < d → d ∣ r ^ i - r ^ j) → ∀ k : ℕ, d ∣ k ^ i - k ^ j := by
    intro d i j hd hj1 hji hrem k
    have hsub : (d : ℤ) ∣ (k : ℤ) - ((k % d : ℕ) : ℤ) := ⟨(k / d : ℕ), by
      have := (Nat.div_add_mod k d).symm
      omega⟩
    have hdiff : (d : ℤ) ∣
        ((k : ℤ) ^ i - (k : ℤ) ^ j) - (((k % d : ℕ) : ℤ) ^ i - ((k % d : ℕ) : ℤ) ^ j) := by
      rw [show ((k : ℤ) ^ i - (k : ℤ) ^ j) - (((k % d : ℕ) : ℤ) ^ i - ((k % d : ℕ) : ℤ) ^ j) =
        ((k : ℤ) ^ i - ((k % d : ℕ) : ℤ) ^ i) - ((k : ℤ) ^ j - ((k % d : ℕ) : ℤ) ^ j) by ring]
      exact dvd_sub (dvd_trans hsub (sub_dvd_pow_sub_pow _ _ i))
        (dvd_trans hsub (sub_dvd_pow_sub_pow _ _ j))
    have hr : (d : ℤ) ∣ ((k % d : ℕ) : ℤ) ^ i - ((k % d : ℕ) : ℤ) ^ j := by
      have hcast := Int.ofNat_dvd.mpr (hrem (k % d) (Nat.mod_lt k hd))
      rwa [Nat.cast_sub (nat_pow_ge_of_le hj1 hji), Nat.cast_pow, Nat.cast_pow] at hcast
    have htot := dvd_add hdiff hr
    rw [sub_add_cancel, ← Nat.cast_pow, ← Nat.cast_pow,
      ← Nat.cast_sub (nat_pow_ge_of_le hj1 hji)] at htot
    exact Int.ofNat_dvd.mp htot
  have hdvd_eq : ∀ {i j g : ℕ}, 1 ≤ j → j < i →
      Nat.gcd (2 ^ i - 2 ^ j) (3 ^ i - 3 ^ j) = g →
      (∀ k : ℕ, g ∣ k ^ i - k ^ j) → adamsDiffGcd i j = g := fun hj1 hji hgcd hall ↦
    let ⟨_, hdvd_all, hgr⟩ := adamsDiffGcd_universal hj1 hji
    Nat.dvd_antisymm (hgcd ▸ Nat.dvd_gcd (hdvd_all 2) (hdvd_all 3)) (hgr _ fun k _ ↦ hall k)
  have hrem01 : ∀ {d i j r : ℕ}, 1 ≤ j → j ≤ i → r ≤ 1 → d ∣ r ^ i - r ^ j := by
    intro d i j r hj1 hji hr1
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · rw [zero_pow (by omega), zero_pow (by omega)]
      exact dvd_zero d
    · norm_num
  have hd2 : ∀ {i j : ℕ}, 1 ≤ j → j ≤ i → ∀ k : ℕ, 2 ∣ k ^ i - k ^ j := fun hj1 hji ↦
    hmod_dvd 2 (by omega) hj1 hji (fun _ hr ↦ hrem01 hj1 hji (by omega))
  have hd3_even : ∀ {i j : ℕ}, (i = 3 ∧ j = 1 ∨ i = 4 ∧ j = 2 ∨ i = 5 ∧ j = 1 ∨ i = 5 ∧ j = 3) →
      ∀ k : ℕ, 3 ∣ k ^ i - k ^ j := fun hij ↦
    hmod_dvd 3 (by omega) (by omega) (by omega) fun r hr ↦
      (le_or_gt r 1).elim (hrem01 (by omega) (by omega)) fun hgt ↦ by
        obtain rfl : r = 2 := by omega
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · norm_num
        · norm_num
        · norm_num
        · norm_num
  have hg2_all : ∀ {i j : ℕ}, 1 ≤ j → j < i → Nat.gcd (2 ^ i - 2 ^ j) (3 ^ i - 3 ^ j) = 2 →
      adamsDiffGcd i j = 2 := fun hj1 hji hgcd ↦ hdvd_eq hj1 hji hgcd (hd2 hj1 (le_of_lt hji))
  have hg31 : adamsDiffGcd 3 1 = 6 := hdvd_eq (by omega) (by omega) (by norm_num) fun k ↦
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
      (hd2 (by omega) (by omega) k) (hd3_even (Or.inl ⟨rfl, rfl⟩) k)
  have hg32 : adamsDiffGcd 3 2 = 2 := hg2_all (by omega) (by omega) (by norm_num)
  have hg41 : adamsDiffGcd 4 1 = 2 := hg2_all (by omega) (by omega) (by norm_num)
  have hg42 : adamsDiffGcd 4 2 = 12 := hdvd_eq (by omega) (by omega) (by norm_num) fun k ↦
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3)
      (hmod_dvd 4 (by omega) (by omega) (by omega) (fun r hr ↦ by
        rcases (by omega : r ≤ 1 ∨ r = 2 ∨ r = 3) with hr1 | rfl | rfl
        · exact hrem01 (by omega) (by omega) hr1
        · norm_num
        · norm_num) k) (hd3_even (Or.inr (Or.inl ⟨rfl, rfl⟩)) k)
  have hg43 : adamsDiffGcd 4 3 = 2 := hg2_all (by omega) (by omega) (by norm_num)
  have hg51 : adamsDiffGcd 5 1 = 30 := hdvd_eq (by omega) (by omega) (by norm_num) fun k ↦
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 6 5)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3)
        (hd2 (by omega) (by omega) k) (hd3_even (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) k))
      (hmod_dvd 5 (by omega) (by omega) (by omega) (fun r hr ↦ by
        rcases (by omega : r ≤ 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with hr1 | rfl | rfl | rfl
        · exact hrem01 (by omega) (by omega) hr1
        · norm_num
        · norm_num
        · norm_num) k)
  have hg52 : adamsDiffGcd 5 2 = 2 := hg2_all (by omega) (by omega) (by norm_num)
  have hg53 : adamsDiffGcd 5 3 = 24 := hdvd_eq (by omega) (by omega) (by norm_num) fun k ↦
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 3)
      (hmod_dvd 8 (by omega) (by omega) (by omega) (fun r hr ↦ by
        rcases (by omega : r ≤ 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
          hr1 | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrem01 (by omega) (by omega) hr1
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num) k) (hd3_even (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) k)
  have hg54 : adamsDiffGcd 5 4 = 2 := hg2_all (by omega) (by omega) (by norm_num)
  have hp3 : adamsObstructionProd 3 = 12 := by
    rw [adamsObstructionProd, show Finset.Ico 1 3 = {1, 2} by rfl]
    norm_num [hg31, hg32]
  have hp4 : adamsObstructionProd 4 = 48 := by
    rw [adamsObstructionProd, show Finset.Ico 1 4 = {1, 2, 3} by rfl]
    norm_num [hg41, hg42, hg43]
  have hp5 : adamsObstructionProd 5 = 2880 := by
    rw [adamsObstructionProd, show Finset.Ico 1 5 = {1, 2, 3, 4} by rfl]
    norm_num [hg51, hg52, hg53, hg54]
  have hkh_mul : ∀ {i p b : ℕ}, adamsObstructionProd i = p → Nat.factorial i * p = b →
      adamsObstructionProd i = p ∧ kratzerHillerBound i = b := fun {i _ _} hp hb ↦
    ⟨hp, (congrArg (Nat.factorial i * ·) hp).trans hb⟩
  have hkh3 : adamsObstructionProd 3 = 12 ∧ kratzerHillerBound 3 = 72 :=
    hkh_mul hp3 (by norm_num [Nat.factorial])
  have hkh4 : adamsObstructionProd 4 = 48 ∧ kratzerHillerBound 4 = 1152 :=
    hkh_mul hp4 (by norm_num [Nat.factorial])
  have hkh5 : adamsObstructionProd 5 = 2880 ∧ kratzerHillerBound 5 = 345600 :=
    hkh_mul hp5 (by norm_num [Nat.factorial])
  have hnewt : ∀ (n r : ℕ), 1 ≤ n → IsNewtonChernCompatible (modSquareNewtonSystem n r) ∧
      (modSquareNewtonSystem 3 5).chernPoly 3 1 ≠ 0 := by
    intro n r hn
    refine ⟨(isNewtonChernCompatible_iff (modSquareNewtonSystem n r)).mpr
      ⟨⟨?_, fun k ℓ ↦ ?_⟩, fun w k x _ _ ↦ ?_, fun w x _ ↦ ?_,
        fun i k x _ hvan t ht1 hti ↦ ?_⟩, ?_⟩
    · refine AddMonoidHom.ext fun x ↦ ?_
      dsimp only [modSquareNewtonSystem]
      change (1 : ℤ) ^ n * x = x
      rw [one_pow, one_mul]
    · refine AddMonoidHom.ext fun x ↦ ?_
      dsimp only [modSquareNewtonSystem]
      change (k : ℤ) ^ n * ((ℓ : ℤ) ^ n * x) = ((k * ℓ : ℕ) : ℤ) ^ n * x
      rw [Nat.cast_mul, mul_pow, mul_assoc]
    · dsimp only [modSquareNewtonSystem]
      split_ifs with hwn
      · subst hwn
        change (((-1 : ℤ) ^ (w - 1) * (w : ℤ) * (r : ℤ) * ((k : ℤ) ^ w * x) : ℤ) : ZMod (r ^ 2)) =
          (k ^ w) • (((-1 : ℤ) ^ (w - 1) * (w : ℤ) * (r : ℤ) * x : ℤ) : ZMod (r ^ 2))
        rw [nsmul_eq_mul]
        push_cast
        ring
      · simp only [AddMonoidHom.zero_apply, smul_zero]
    · have hprod0 : ∀ t ∈ Finset.Ico 1 w,
          (-1 : ℤ) ^ t • ((modSquareNewtonSystem n r).chernPoly t x *
            (modSquareNewtonSystem n r).powerSum (w - t) x) = 0 := by
        intro t _
        dsimp only [modSquareNewtonSystem]
        split_ifs with htn hwtn
        · change (-1 : ℤ) ^ t •
            (((r : ℤ) * x : ZMod (r ^ 2)) *
              (((-1 : ℤ) ^ (n - 1) * (n : ℤ) * (r : ℤ) * x : ℤ) : ZMod (r ^ 2))) = 0
          have hsq : (r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)) = 0 := by
            rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
          have hmul0 : ((r : ℤ) * x : ZMod (r ^ 2)) *
              (((-1 : ℤ) ^ (n - 1) * (n : ℤ) * (r : ℤ) * x : ℤ) : ZMod (r ^ 2)) = 0 := by
            push_cast
            calc
              ((r : ZMod (r ^ 2)) * (x : ZMod (r ^ 2))) *
                  ((-1 : ZMod (r ^ 2)) ^ (n - 1) * (n : ZMod (r ^ 2)) *
                    (r : ZMod (r ^ 2)) * (x : ZMod (r ^ 2))) =
                ((r : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) *
                  ((x : ZMod (r ^ 2)) * (-1 : ZMod (r ^ 2)) ^ (n - 1) *
                    (n : ZMod (r ^ 2)) * (x : ZMod (r ^ 2))) := by ring
              _ = 0 := by rw [hsq, zero_mul]
          rw [hmul0, smul_zero]
        · simp only [AddMonoidHom.zero_apply, mul_zero, smul_zero]
        · simp only [zero_mul, smul_zero]
        · simp only [zero_mul, smul_zero]
      rw [Finset.sum_eq_zero hprod0, add_zero]
      dsimp only [modSquareNewtonSystem]
      split_ifs with hwn
      · subst hwn
        change (((-1 : ℤ) ^ (w - 1) * (w : ℤ) * (r : ℤ) * x : ℤ) : ZMod (r ^ 2)) +
          ((-1 : ℤ) ^ w * (w : ℤ)) • ((r : ℤ) * x : ZMod (r ^ 2)) = 0
        rw [zsmul_eq_mul]
        have hpow_neg : (-1 : ℤ) ^ w = -((-1 : ℤ) ^ (w - 1)) := by
          have hw1 : w = (w - 1) + 1 := by omega
          conv_lhs => rw [hw1, pow_succ]
          ring
        push_cast [hpow_neg]
        ring
      · simp only [AddMonoidHom.zero_apply, smul_zero, add_zero]
    · have hv := hvan t ht1 hti
      dsimp only [modSquareNewtonSystem] at hv ⊢
      split_ifs with htn
      · rw [ite_eq_left htn] at hv
        have hmul_def : (AddMonoidHom.mulLeft ((k : ℤ) ^ n)) x = (k : ℤ) ^ n * x := rfl
        rw [hmul_def, Int.cast_mul, ← mul_assoc,
          mul_comm ((r : ℤ) : ZMod (r ^ 2)) (((k : ℤ) ^ n : ℤ) : ZMod (r ^ 2)),
          mul_assoc, hv, mul_zero]
      · rfl
    · change ((5 : ℤ) * (1 : ℤ) : ZMod 25) ≠ 0
      intro h50
      have hv : (((5 : ℤ) * (1 : ℤ) : ZMod 25)).val = (0 : ZMod 25).val := congrArg ZMod.val h50
      change 5 = 0 at hv
      omega
  have hfilt : ∀ (i r m : ℕ) (hi : 1 ≤ i),
      IsFilteredAdamsChern (gradedZModFilteredChern i r m hi) i := by
    intro i r m hi
    refine (isFilteredAdamsChern_iff _ i).mpr
      ⟨⟨?_, fun k ℓ ↦ ?_⟩, ?_, ?_, fun j _ _ f hf t ht ↦ hf t (by omega),
        fun j k f _ _ _ hf t ht ↦ ?_, fun k f _ _ ↦ ?_⟩
    · refine AddMonoidHom.ext fun f ↦ funext fun t ↦ ?_
      change (1 ^ (t.1 + 1)) • f t = f t
      rw [one_pow, one_smul]
    · refine AddMonoidHom.ext fun f ↦ funext fun t ↦ ?_
      change (k ^ (t.1 + 1)) • ((ℓ ^ (t.1 + 1)) • f t) = ((k * ℓ) ^ (t.1 + 1)) • f t
      rw [← mul_smul, mul_pow]
    · ext f
      simp only [AddSubgroup.mem_top, iff_true]
      intro t ht
      omega
    · ext f
      simp only [AddSubgroup.mem_bot]
      refine ⟨fun hf ↦ funext fun t ↦ hf t (by omega), fun hf ↦ ?_⟩
      rw [hf]
      intro _ _
      rfl
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | heq
      · change (k ^ (t.1 + 1)) • f t - (k ^ j) • f t = 0
        rw [hf t hlt, smul_zero, smul_zero, sub_self]
      · change (k ^ (t.1 + 1)) • f t - (k ^ j) • f t = 0
        rw [heq, sub_self]
    · change (k ^ ((⟨i - 1, _⟩ : Fin i).1 + 1)) • f ⟨i - 1, _⟩ = (k ^ i) • f ⟨i - 1, _⟩
      have hidx : (⟨i - 1, by omega⟩ : Fin i).1 + 1 = i := by
        change (i - 1) + 1 = i
        omega
      rw [hidx]
  have hgrid : ∀ (i r : ℕ) (hi : 1 ≤ i),
      i ∈ ({3, 4, 5} : Finset ℕ) → r ∈ ({3, 5, 7} : Finset ℕ) →
      let F := gradedZModFilteredChern i r 2 hi
      let ξ := kratzerHillerProjector F.adams i (i - 1) (fun _ ↦ 1)
      ξ ∈ adamsEigenspace F.adams i ∧
        (∀ t : Fin i, t.1 + 1 < i → ξ t = 0) ∧
        F.chernTop ξ = (adamsObstructionProd i : ZMod (r ^ 2)) := by
    intro i r hi _ _
    let F := gradedZModFilteredChern i r 2 hi
    have hF := hfilt i r 2 hi
    obtain ⟨hLiftAll, hScaleTop⟩ := kratzerHillerProjector_lifts_and_annihilates hF hi
    let u_top : Fin i → ZMod (r ^ 2) := fun t ↦ if t.1 + 1 = i then 1 else 0
    let u_low : Fin i → ZMod (r ^ 2) := fun t ↦ if t.1 + 1 = i then 0 else 1
    have hsum_u : (fun _ : Fin i ↦ (1 : ZMod (r ^ 2))) = u_top + u_low := by
      funext t
      change (1 : ZMod (r ^ 2)) = u_top t + u_low t
      dsimp only [u_top, u_low]
      split_ifs
      · simp only [add_zero]
      · simp only [zero_add]
    have htop_mem : u_top ∈ F.filt i := by
      intro t ht
      dsimp only [u_top]
      exact ite_eq_right (by omega)
    have hlow_zero : kratzerHillerProjector F.adams i (i - 1) u_low = 0 := by
      have hmem_low := (hLiftAll u_low).1
      funext t
      rcases lt_or_ge (t.1 + 1) i with hlt | hge
      · exact hmem_low t hlt
      · have heq : t.1 + 1 = i := by omega
        have hpi_sum : ∀ (s : Finset ℕ)
            (G : ℕ → (Fin i → ZMod (r ^ 2))) (u : Fin i),
            (∑ k ∈ s, G k) u = ∑ k ∈ s, G k u := by
          intro s G u
          induction s using Finset.induction with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]
        have hcoord : ∀ (m : ℕ) (g : Fin i → ZMod (r ^ 2)),
            g t = 0 → kratzerHillerProjector F.adams i m g t = 0 := by
          intro m
          induction m with
          | zero =>
            intro g hg
            exact hg
          | succ q ih =>
            intro g hg
            rw [kratzerHillerProjector_succ, AddMonoidHom.comp_apply]
            dsimp only [kratzerHillerStepEndo]
            rw [addMonoidHom_sum_apply, hpi_sum (Finset.Icc 1 (2 ^ i - 2 ^ (q + 1)))
              (fun k ↦ (Classical.choose (finset_gcd_bezout
                (Finset.Icc 1 (2 ^ i - 2 ^ (q + 1))) (fun m ↦ m ^ i - m ^ (q + 1))) k •
                adamsShiftEndo F.adams k (q + 1)) (kratzerHillerProjector F.adams i q g)) t]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [AddMonoidHom.zsmul_apply, Pi.smul_apply]
            have hih := ih g hg
            have hsh : adamsShiftEndo F.adams k (q + 1)
                (kratzerHillerProjector F.adams i q g) t = 0 := by
              change (k ^ (t.1 + 1)) • kratzerHillerProjector F.adams i q g t -
                (k ^ (q + 1)) • kratzerHillerProjector F.adams i q g t = 0
              rw [hih, smul_zero, smul_zero, sub_self]
            rw [hsh, smul_zero]
        exact hcoord (i - 1) u_low (by
          dsimp only [u_low]
          exact ite_eq_left heq)
    let ξ := kratzerHillerProjector F.adams i (i - 1) (fun _ ↦ 1)
    have hξ_eq : ξ = adamsObstructionProd i • u_top := by
      dsimp only [ξ]
      rw [hsum_u, map_add, hlow_zero, add_zero, (hScaleTop u_top htop_mem).1]
    refine ⟨(hLiftAll (fun _ ↦ 1)).2, fun t ht ↦ (hLiftAll (fun _ ↦ 1)).1 t ht, ?_⟩
    change F.chernTop ξ = (adamsObstructionProd i : ZMod (r ^ 2))
    rw [hξ_eq, map_nsmul]
    have hch1 : F.chernTop u_top = 1 := by
      change u_top ⟨i - 1, by omega⟩ = 1
      dsimp only [u_top]
      exact ite_eq_left (by omega)
    rw [hch1, nsmul_one]
  refine ⟨hkh3, hkh4, hkh5, hnewt, hfilt, hgrid, ?_⟩
  intro i r hi hcases y
  have hpr_lt : Nat.Prime r ∧ i < r := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by norm_num, by omega⟩
    · exact ⟨by norm_num, by omega⟩
    · exact ⟨by norm_num, by omega⟩
    · exact ⟨by norm_num, by omega⟩
    · exact ⟨by norm_num, by omega⟩
  have hTors : IsModPowTorsion r 2 (ZMod (r ^ 2)) :=
    (isModPowTorsion_iff r 2 _).mpr fun z ↦ by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let F := gradedZModFilteredChern i r 2 hi
  have hRaw : ∀ z : ZMod (r ^ 2), ∃ u_top ∈ F.filt i, ∃ u_low : Fin i → ZMod (r ^ 2),
      F.chernTop u_top = i.factorial • z ∧
        kratzerHillerProjector F.adams i (i - 1) u_low = 0 := by
    intro z
    refine ⟨fun t ↦ if t.1 + 1 = i then i.factorial • z else 0,
      fun t ht ↦ ite_eq_right (by omega), 0, ?_, map_zero _⟩
    change (if (i - 1) + 1 = i then i.factorial • z else 0) = i.factorial • z
    exact ite_eq_left (by omega)
  exact (bott_adams_eigenspace_lift (hfilt i r 2 hi) hi hRaw).2 hpr_lt.1 hpr_lt.2 hTors y

end PaperLib.NumberTheory.Iwasawa.BottAdamsPeriodicity.AdamsEigenspaceNewton
