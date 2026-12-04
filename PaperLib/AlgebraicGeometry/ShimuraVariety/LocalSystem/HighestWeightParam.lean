module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import TauCeti.RepresentationTheory.ExteriorPower

/-!
# Highest Weights and Regular Algebraic Cohomological Parameters

This module formalizes the combinatorial and representation-theoretic dictionary between
dominant highest weights for the unitary similitude group
`G_ℂ ≅ 𝔾_m × ∏_{τ ∈ ι} GL_n(ℂ)` and strictly monotone regular Hodge–Tate / Harish-Chandra
parameters, building directly on the canonical `TauCeti` carriers `TauCeti.DominantWeight`,
`TauCeti.DominantWeight.dual`, `TauCeti.weylDimension`, `TauCeti.detPowerRep`,
`TauCeti.extPowerRep`, `TauCeti.weightChar`, and `Representation.ofLinearCharacter`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `UnitarySimilitudeWeight`: dominant highest weights `(a₀, (a_τ)_{τ ∈ ι})` with
  `UnitarySimilitudeWeight.archDominantWeight` into canonical `TauCeti.DominantWeight n`,
  `AddCommMonoid` structure, contragredient involution `UnitarySimilitudeWeight.dual`
  built from `TauCeti.DominantWeight.dual`, similitude and determinant twists
  `similitudeTwist` and `detTwist`, Weil purity weight `UnitarySimilitudeWeight.purityWeight`,
  conjugate self-duality predicate `IsConjugateSelfDualWeight`, and central diagonal
  character `centralDiagonalChar`.
- `hodgeTateShiftAsc`, `hodgeTateUnshiftAsc`, `hodgeTateShiftDesc`, `hodgeTateUnshiftDesc`,
  `dominantToStrictMonoEquiv`, `dominantToStrictAntiEquiv`, `unitaryWeightToHodgeTateEquiv`:
  exact shift bijections between canonical `TauCeti.DominantWeight n` and strictly monotone /
  strictly antitone Hodge–Tate weight tuples.
- `harishChandraParam`: half-integral `ρ`-shifted Harish-Chandra parameters.
- `fundamentalGap`: fundamental-weight multiplicities of `TauCeti.DominantWeight n`.
- `stdExtHighestWeightVec`, `unitarySimilitudeDetChar`, `unitarySimilitudeDetRep`,
  `torusWeightChar`: explicit highest-weight exterior vector, determinant character
  representations, and maximal-torus weight characters over any commutative ring.

## Main results

- `antitone_iff_forall_succ`: adjacent-step characterization of dominant `GL_n` weights.
- `UnitarySimilitudeWeight.purityWeight_add`, `UnitarySimilitudeWeight.purityWeight_dual`,
  `UnitarySimilitudeWeight.purityWeight_similitudeTwist`,
  `UnitarySimilitudeWeight.purityWeight_detTwist`,
  `centralDiagonalChar_eq_zpow_neg_purityWeight`: functoriality of Weil purity weights.
- `strictMono_hodgeTateShiftAsc`, `antitone_hodgeTateUnshiftAsc`,
  `hodgeTateShiftAsc_dual`, `sum_hodgeTateShiftAsc`, `harishChandraParam_dual`,
  `sum_harishChandraParam`: regularity, duality, and trace identities for Hodge–Tate and
  Harish-Chandra parameters.
- `weight_eq_last_add_sum_fundamentalGap`: exact telescoping decomposition of
  `TauCeti.DominantWeight n` into fundamental-weight gaps.
- `stdExtHighestWeightVec_ne_zero`, `extPowerRep_diagGL_stdExtHighestWeightVec`,
  `torusWeightChar_diag_eq_zpow_neg_purityWeight`: nonvanishing and torus-action formulas on
  canonical `TauCeti.extPowerRep` and `TauCeti.weightChar`.
- `weylDimension_eq_hodgeTateDesc_ratio`, `weylDimension_archDominantWeight_dual`: bridge
  theorems on canonical `TauCeti.weylDimension`, together with instantiated `n = 3` witnesses.

## References

- W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics 129, Springer, 2004, DOI `10.1007/978-1-4612-0979-9`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, DOI `10.1515/9781400883974`.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000,
  DOI `10.1090/surv/067`.
- R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. Amer. Math. Soc.
  5 (1992), 373–444, DOI `10.1090/s0894-0347-1992-1124982-1`.
- S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) 173 (2011), 1645–1741, DOI `10.4007/annals.2011.173.3.9`.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem

/-! ### Section 1: Dominant highest weights for `G_ℂ ≅ 𝔾_m × ∏_τ GL_n(ℂ)` -/

/-- A weight tuple `a : Fin n → ℤ` is dominant (`Antitone`) if and only if every adjacent step
is non-increasing: `a (i + 1) ≤ a i` for all `i + 1 < n`. -/
theorem antitone_iff_forall_succ {n : ℕ} {a : Fin n → ℤ} :
    Antitone a ↔
      ∀ (i : Fin n) (h : i.val + 1 < n), a ⟨i.val + 1, h⟩ ≤ a i := by
  constructor
  · intro ha i h
    exact ha (show i ≤ ⟨i.val + 1, h⟩ by exact Nat.le_succ i.val)
  · intro h i j hij
    have hstep : ∀ d : ℕ, ∀ (k : Fin n) (hk : k.val + d < n),
        a ⟨k.val + d, hk⟩ ≤ a k := by
      intro d
      induction d with
      | zero =>
        intro k _
        exact le_rfl
      | succ d ih =>
        intro k hk
        have hk' : k.val + d < n := by omega
        have h1 : a ⟨(k.val + d) + 1, hk⟩ ≤ a ⟨k.val + d, hk'⟩ := h ⟨k.val + d, hk'⟩ hk
        exact le_trans h1 (ih k hk')
    have hdiff : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    have hjlt : i.val + (j.val - i.val) < n := by omega
    have heq : (⟨i.val + (j.val - i.val), hjlt⟩ : Fin n) = j := Fin.ext hdiff
    simpa [heq] using hstep (j.val - i.val) i hjlt

/-- A dominant highest weight for `G_ℂ ≅ 𝔾_m × ∏_{τ ∈ ι} GL_n(ℂ)`, consisting of a
similitude character `a₀ ∈ ℤ` and a family of dominant `GL_n`-weights `a_τ`. -/
@[ext]
structure UnitarySimilitudeWeight (ι : Type*) (n : ℕ) where
  /-- The similitude factor weight `a₀ ∈ ℤ`. -/
  similitude : ℤ
  /-- For each archimedean place `τ ∈ ι`, the `GL_n` highest weight tuple `a_τ`. -/
  archWeight : ι → Fin n → ℤ
  /-- Dominance condition: each `a_τ` is non-increasing. -/
  dominant : ∀ τ, Antitone (archWeight τ)

namespace UnitarySimilitudeWeight

variable {ι : Type*} {n : ℕ}

/-- The archimedean `GL_n` component at `τ` viewed as a canonical `TauCeti.DominantWeight n`. -/
def archDominantWeight (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    TauCeti.DominantWeight n :=
  ⟨a.archWeight τ, a.dominant τ⟩

theorem archDominantWeight_def (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    a.archDominantWeight τ = ⟨a.archWeight τ, a.dominant τ⟩ := by
  rfl

@[simp]
theorem archDominantWeight_val (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    (a.archDominantWeight τ).1 = a.archWeight τ := by
  rfl

instance instZero : Zero (UnitarySimilitudeWeight ι n) where
  zero :=
    { similitude := 0
      archWeight := fun _ => 0
      dominant := fun _ _ _ _ => le_rfl }

instance instAdd : Add (UnitarySimilitudeWeight ι n) where
  add a b :=
    { similitude := a.similitude + b.similitude
      archWeight := fun τ => a.archWeight τ + b.archWeight τ
      dominant := fun τ _ _ hij => add_le_add (a.dominant τ hij) (b.dominant τ hij) }

@[simp]
theorem zero_similitude : (0 : UnitarySimilitudeWeight ι n).similitude = 0 := by
  rfl

@[simp]
theorem zero_archWeight (τ : ι) : (0 : UnitarySimilitudeWeight ι n).archWeight τ = 0 := by
  rfl

@[simp]
theorem add_similitude (a b : UnitarySimilitudeWeight ι n) :
    (a + b).similitude = a.similitude + b.similitude := by
  rfl

@[simp]
theorem add_archWeight (a b : UnitarySimilitudeWeight ι n) (τ : ι) :
    (a + b).archWeight τ = a.archWeight τ + b.archWeight τ := by
  rfl

instance instAddCommMonoid : AddCommMonoid (UnitarySimilitudeWeight ι n) where
  add_assoc a b c := by
    ext τ j
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
  zero_add a := by
    ext τ j
    · exact zero_add _
    · exact zero_add _
  add_zero a := by
    ext τ j
    · exact add_zero _
    · exact add_zero _
  add_comm a b := by
    ext τ j
    · exact add_comm _ _
    · exact add_comm _ _
  nsmul := nsmulRec

/-- The contragredient (dual) unitary similitude weight, defined at each archimedean place
using canonical `TauCeti.DominantWeight.dual`. -/
def dual (a : UnitarySimilitudeWeight ι n) : UnitarySimilitudeWeight ι n where
  similitude := -a.similitude
  archWeight := fun τ => (a.archDominantWeight τ).dual.1
  dominant := fun τ => (a.archDominantWeight τ).dual.antitone

@[simp]
theorem dual_similitude (a : UnitarySimilitudeWeight ι n) :
    a.dual.similitude = -a.similitude := by
  rfl

@[simp]
theorem dual_archWeight (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    a.dual.archWeight τ = (a.archDominantWeight τ).dual.1 := by
  rfl

@[simp]
theorem archDominantWeight_dual (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    a.dual.archDominantWeight τ = (a.archDominantWeight τ).dual := by
  rfl

@[simp]
theorem dual_dual (a : UnitarySimilitudeWeight ι n) :
    a.dual.dual = a := by
  ext τ j
  · simp [dual_similitude]
  · simp [dual_archWeight]

@[simp]
theorem dual_zero :
    (0 : UnitarySimilitudeWeight ι n).dual = 0 := by
  ext τ j
  · simp [dual_similitude]
  · simp [dual_archWeight, TauCeti.DominantWeight.dual_apply]

@[simp]
theorem dual_add (a b : UnitarySimilitudeWeight ι n) :
    (a + b).dual = a.dual + b.dual := by
  ext τ j
  · simp only [dual_similitude, add_similitude]
    ring
  · simp only [dual_archWeight, add_archWeight, TauCeti.DominantWeight.dual_apply,
      archDominantWeight_val, Pi.add_apply]
    ring

/-- Twisting a unitary similitude weight by `m` on the similitude factor `𝔾_m`. -/
def similitudeTwist (a : UnitarySimilitudeWeight ι n) (m : ℤ) :
    UnitarySimilitudeWeight ι n where
  similitude := a.similitude + m
  archWeight := a.archWeight
  dominant := a.dominant

@[simp]
theorem similitudeTwist_similitude (a : UnitarySimilitudeWeight ι n) (m : ℤ) :
    (a.similitudeTwist m).similitude = a.similitude + m := by
  rfl

@[simp]
theorem similitudeTwist_archWeight (a : UnitarySimilitudeWeight ι n) (m : ℤ) (τ : ι) :
    (a.similitudeTwist m).archWeight τ = a.archWeight τ := by
  rfl

/-- Twisting every archimedean `GL_n`-factor by `det^k`, shifting every coordinate by `k`. -/
def detTwist (a : UnitarySimilitudeWeight ι n) (k : ℤ) :
    UnitarySimilitudeWeight ι n where
  similitude := a.similitude
  archWeight := fun τ j => a.archWeight τ j + k
  dominant := fun τ _ _ hij => add_le_add (a.dominant τ hij) le_rfl

@[simp]
theorem detTwist_similitude (a : UnitarySimilitudeWeight ι n) (k : ℤ) :
    (a.detTwist k).similitude = a.similitude := by
  rfl

@[simp]
theorem detTwist_archWeight (a : UnitarySimilitudeWeight ι n) (k : ℤ) (τ : ι) (j : Fin n) :
    (a.detTwist k).archWeight τ j = a.archWeight τ j + k := by
  rfl

@[simp]
theorem archDominantWeight_detTwist (a : UnitarySimilitudeWeight ι n) (k : ℤ) (τ : ι) :
    (a.detTwist k).archDominantWeight τ = (a.archDominantWeight τ).shift k := by
  rfl

/-- The central-character Weil purity weight associated to `a`, given by
`-a₀ - ∑_{τ ∈ ι} ∑_{j : Fin n} a_{τ, j}`. -/
def purityWeight [Fintype ι] (a : UnitarySimilitudeWeight ι n) : ℤ :=
  -a.similitude - ∑ τ : ι, ∑ j : Fin n, a.archWeight τ j

theorem purityWeight_def [Fintype ι] (a : UnitarySimilitudeWeight ι n) :
    a.purityWeight = -a.similitude - ∑ τ : ι, ∑ j : Fin n, a.archWeight τ j := by
  rfl

@[simp]
theorem purityWeight_zero [Fintype ι] :
    (0 : UnitarySimilitudeWeight ι n).purityWeight = 0 := by
  simp [purityWeight_def]

@[simp]
theorem purityWeight_add [Fintype ι] (a b : UnitarySimilitudeWeight ι n) :
    (a + b).purityWeight = a.purityWeight + b.purityWeight := by
  simp only [purityWeight_def, add_similitude, add_archWeight, Pi.add_apply,
    Finset.sum_add_distrib]
  ring

@[simp]
theorem purityWeight_dual [Fintype ι] (a : UnitarySimilitudeWeight ι n) :
    a.dual.purityWeight = -a.purityWeight := by
  simp only [purityWeight_def, dual_similitude, dual_archWeight]
  have hsum : ∀ τ : ι,
      ∑ j : Fin n, (a.archDominantWeight τ).dual.1 j = -∑ j : Fin n, a.archWeight τ j := by
    intro τ
    simpa [archDominantWeight_val] using TauCeti.DominantWeight.sum_dual (a.archDominantWeight τ)
  simp only [hsum, Finset.sum_neg_distrib]
  ring

theorem purityWeight_similitudeTwist [Fintype ι] (a : UnitarySimilitudeWeight ι n) (m : ℤ) :
    (a.similitudeTwist m).purityWeight = a.purityWeight - m := by
  simp only [purityWeight_def, similitudeTwist_similitude, similitudeTwist_archWeight]
  ring

theorem purityWeight_detTwist [Fintype ι] (a : UnitarySimilitudeWeight ι n) (k : ℤ) :
    (a.detTwist k).purityWeight = a.purityWeight - (Fintype.card ι : ℤ) * (n : ℤ) * k := by
  simp only [purityWeight_def, detTwist_similitude, detTwist_archWeight, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end UnitarySimilitudeWeight

/-- A unitary similitude weight `a` is conjugate self-dual of weight `c ∈ ℤ` if for every
archimedean place `τ` and index `j`, `a_{τ, j} + a_{τ, j.rev} = c`. -/
def IsConjugateSelfDualWeight {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (c : ℤ) : Prop :=
  ∀ τ j, a.archWeight τ j + a.archWeight τ j.rev = c

theorem isConjugateSelfDualWeight_def {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (c : ℤ) :
    IsConjugateSelfDualWeight a c =
      (∀ τ j, a.archWeight τ j + a.archWeight τ j.rev = c) := by
  rfl

theorem isConjugateSelfDualWeight_zero_iff {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) :
    IsConjugateSelfDualWeight a 0 ↔ a.archWeight = a.dual.archWeight := by
  rw [isConjugateSelfDualWeight_def]
  constructor
  · intro h
    funext τ j
    have hj := h τ j
    simp only [UnitarySimilitudeWeight.dual_archWeight, TauCeti.DominantWeight.dual_apply,
      UnitarySimilitudeWeight.archDominantWeight_val]
    omega
  · intro h τ j
    have hj : a.archWeight τ j = -a.archWeight τ j.rev := by
      have hτ := congrFun (congrFun h τ) j
      simpa [UnitarySimilitudeWeight.dual_archWeight, TauCeti.DominantWeight.dual_apply,
        UnitarySimilitudeWeight.archDominantWeight_val] using hτ
    omega

/-- The central diagonal character `z ↦ z ^ (a₀ + ∑_{τ, j} a_{τ, j})` on `ℚˣ`. -/
def centralDiagonalChar {ι : Type*} [Fintype ι] {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) : ℚˣ →* ℚˣ where
  toFun z := z ^ (a.similitude + ∑ τ : ι, ∑ j : Fin n, a.archWeight τ j)
  map_one' := one_zpow _
  map_mul' x y := mul_zpow x y _

@[simp]
theorem centralDiagonalChar_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (z : ℚˣ) :
    centralDiagonalChar a z =
      z ^ (a.similitude + ∑ τ : ι, ∑ j : Fin n, a.archWeight τ j) := by
  rfl

theorem centralDiagonalChar_eq_zpow_neg_purityWeight {ι : Type*} [Fintype ι] {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (z : ℚˣ) :
    centralDiagonalChar a z = z ^ (-a.purityWeight) := by
  rw [centralDiagonalChar_apply, UnitarySimilitudeWeight.purityWeight_def]
  congr 1
  ring

/-! ### Section 2: Exact shift bijections (dominant ↔ regular Hodge–Tate / Harish-Chandra) -/

/-- The ascending Hodge–Tate shift sending a dominant `GL_n`-weight `a` to the strictly
increasing tuple `j ↦ a (j.rev) + j`. -/
def hodgeTateShiftAsc {n : ℕ} (a : Fin n → ℤ) : Fin n → ℤ :=
  fun j => a j.rev + (j : ℤ)

theorem hodgeTateShiftAsc_def {n : ℕ} (a : Fin n → ℤ) :
    hodgeTateShiftAsc a = fun j : Fin n => a j.rev + (j : ℤ) := by
  rfl

@[simp]
theorem hodgeTateShiftAsc_apply {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    hodgeTateShiftAsc a j = a j.rev + (j : ℤ) := by
  rfl

/-- The inverse of `hodgeTateShiftAsc`, recovering a dominant `GL_n`-weight from a strictly
increasing Hodge–Tate tuple via `j ↦ l (j.rev) - j.rev`. -/
def hodgeTateUnshiftAsc {n : ℕ} (l : Fin n → ℤ) : Fin n → ℤ :=
  fun j => l j.rev - (j.rev : ℤ)

theorem hodgeTateUnshiftAsc_def {n : ℕ} (l : Fin n → ℤ) :
    hodgeTateUnshiftAsc l = fun j : Fin n => l j.rev - (j.rev : ℤ) := by
  rfl

@[simp]
theorem hodgeTateUnshiftAsc_apply {n : ℕ} (l : Fin n → ℤ) (j : Fin n) :
    hodgeTateUnshiftAsc l j = l j.rev - (j.rev : ℤ) := by
  rfl

@[simp]
theorem hodgeTateUnshiftAsc_hodgeTateShiftAsc {n : ℕ} (a : Fin n → ℤ) :
    hodgeTateUnshiftAsc (hodgeTateShiftAsc a) = a := by
  funext j
  simp [hodgeTateUnshiftAsc_apply, hodgeTateShiftAsc_apply]

@[simp]
theorem hodgeTateShiftAsc_hodgeTateUnshiftAsc {n : ℕ} (l : Fin n → ℤ) :
    hodgeTateShiftAsc (hodgeTateUnshiftAsc l) = l := by
  funext j
  simp [hodgeTateUnshiftAsc_apply, hodgeTateShiftAsc_apply]

theorem strictMono_hodgeTateShiftAsc {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a) :
    StrictMono (hodgeTateShiftAsc a) := by
  intro i j hij
  simp only [hodgeTateShiftAsc_apply]
  have hrev : a i.rev ≤ a j.rev := ha (Fin.rev_le_rev.mpr (le_of_lt hij))
  have hij' : (i : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr hij
  linarith

private theorem strictMono_fin_gap {n : ℕ} {l : Fin n → ℤ} (hl : StrictMono l)
    {i j : Fin n} (hij : i ≤ j) :
    (j : ℤ) - (i : ℤ) ≤ l j - l i := by
  have hstep : ∀ d : ℕ, ∀ (k : Fin n) (hk : k.val + d < n),
      (d : ℤ) ≤ l ⟨k.val + d, hk⟩ - l k := by
    intro d
    induction d with
    | zero =>
      intro k _
      simp
    | succ d ih =>
      intro k hk
      have hk' : k.val + d < n := by omega
      have hlt : l ⟨k.val + d, hk'⟩ < l ⟨k.val + (d + 1), hk⟩ :=
        hl (show (⟨k.val + d, hk'⟩ : Fin n) < ⟨k.val + (d + 1), hk⟩ from Nat.lt_succ_self _)
      have hd := ih k hk'
      push_cast
      linarith
  have hdiff : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hjlt : i.val + (j.val - i.val) < n := by omega
  have heq : (⟨i.val + (j.val - i.val), hjlt⟩ : Fin n) = j := Fin.ext hdiff
  have h := hstep (j.val - i.val) i hjlt
  rw [heq] at h
  have hcast : ((j.val - i.val : ℕ) : ℤ) = (j : ℤ) - (i : ℤ) := Int.ofNat_sub hij
  linarith

theorem antitone_hodgeTateUnshiftAsc {n : ℕ} {l : Fin n → ℤ} (hl : StrictMono l) :
    Antitone (hodgeTateUnshiftAsc l) := by
  intro i j hij
  simp only [hodgeTateUnshiftAsc_apply]
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
  have hgap := strictMono_fin_gap hl hrev
  linarith

/-- Exact bijection between canonical `TauCeti.DominantWeight n` and strictly increasing
Hodge–Tate tuples. -/
def dominantToStrictMonoEquiv (n : ℕ) :
    TauCeti.DominantWeight n ≃ { l : Fin n → ℤ // StrictMono l } where
  toFun a := ⟨hodgeTateShiftAsc a.1, strictMono_hodgeTateShiftAsc a.2⟩
  invFun l := ⟨hodgeTateUnshiftAsc l.1, antitone_hodgeTateUnshiftAsc l.2⟩
  left_inv a := Subtype.ext (hodgeTateUnshiftAsc_hodgeTateShiftAsc a.1)
  right_inv l := Subtype.ext (hodgeTateShiftAsc_hodgeTateUnshiftAsc l.1)

@[simp]
theorem dominantToStrictMonoEquiv_apply_val (n : ℕ) (a : TauCeti.DominantWeight n) :
    (dominantToStrictMonoEquiv n a).1 = hodgeTateShiftAsc a.1 := by
  rfl

@[simp]
theorem dominantToStrictMonoEquiv_symm_apply_val (n : ℕ)
    (l : { l : Fin n → ℤ // StrictMono l }) :
    ((dominantToStrictMonoEquiv n).symm l).1 = hodgeTateUnshiftAsc l.1 := by
  rfl

/-- The descending Hodge–Tate shift sending a dominant `GL_n`-weight `a` to the strictly
decreasing tuple `j ↦ a j + (n - 1 - j)`. -/
def hodgeTateShiftDesc {n : ℕ} (a : Fin n → ℤ) : Fin n → ℤ :=
  fun j => a j + ((n - 1 - j.val : ℕ) : ℤ)

theorem hodgeTateShiftDesc_def {n : ℕ} (a : Fin n → ℤ) :
    hodgeTateShiftDesc a = fun j : Fin n => a j + ((n - 1 - j.val : ℕ) : ℤ) := by
  rfl

@[simp]
theorem hodgeTateShiftDesc_apply {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    hodgeTateShiftDesc a j = a j + ((n - 1 - j.val : ℕ) : ℤ) := by
  rfl

/-- Difference identity for descending Hodge–Tate weights:
`hodgeTateShiftDesc a i - hodgeTateShiftDesc a j = a i - a j + (j - i)`. -/
theorem hodgeTateShiftDesc_sub {n : ℕ} (a : Fin n → ℤ) (i j : Fin n) :
    hodgeTateShiftDesc a i - hodgeTateShiftDesc a j =
      a i - a j + ((j : ℤ) - (i : ℤ)) := by
  simp only [hodgeTateShiftDesc_apply]
  have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  have hj : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.isLt
  omega

/-- The inverse of `hodgeTateShiftDesc`. -/
def hodgeTateUnshiftDesc {n : ℕ} (l : Fin n → ℤ) : Fin n → ℤ :=
  fun j => l j - ((n - 1 - j.val : ℕ) : ℤ)

theorem hodgeTateUnshiftDesc_def {n : ℕ} (l : Fin n → ℤ) :
    hodgeTateUnshiftDesc l = fun j : Fin n => l j - ((n - 1 - j.val : ℕ) : ℤ) := by
  rfl

@[simp]
theorem hodgeTateUnshiftDesc_apply {n : ℕ} (l : Fin n → ℤ) (j : Fin n) :
    hodgeTateUnshiftDesc l j = l j - ((n - 1 - j.val : ℕ) : ℤ) := by
  rfl

theorem hodgeTateShiftDesc_eq_hodgeTateShiftAsc_rev {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    hodgeTateShiftDesc a j = hodgeTateShiftAsc a j.rev := by
  simp only [hodgeTateShiftDesc_apply, hodgeTateShiftAsc_apply, Fin.rev_rev, Fin.val_rev]
  have hj : j.val + 1 ≤ n := j.isLt
  have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
  rw [hsub]

@[simp]
theorem hodgeTateUnshiftDesc_hodgeTateShiftDesc {n : ℕ} (a : Fin n → ℤ) :
    hodgeTateUnshiftDesc (hodgeTateShiftDesc a) = a := by
  funext j
  simp [hodgeTateUnshiftDesc_apply, hodgeTateShiftDesc_apply]

@[simp]
theorem hodgeTateShiftDesc_hodgeTateUnshiftDesc {n : ℕ} (l : Fin n → ℤ) :
    hodgeTateShiftDesc (hodgeTateUnshiftDesc l) = l := by
  funext j
  simp [hodgeTateUnshiftDesc_apply, hodgeTateShiftDesc_apply]

theorem strictAnti_hodgeTateShiftDesc {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a) :
    StrictAnti (hodgeTateShiftDesc a) := by
  intro i j hij
  rw [hodgeTateShiftDesc_eq_hodgeTateShiftAsc_rev, hodgeTateShiftDesc_eq_hodgeTateShiftAsc_rev]
  exact strictMono_hodgeTateShiftAsc ha (Fin.rev_lt_rev.mpr hij)

theorem antitone_hodgeTateUnshiftDesc {n : ℕ} {l : Fin n → ℤ} (hl : StrictAnti l) :
    Antitone (hodgeTateUnshiftDesc l) := by
  have hl' : StrictMono (fun j : Fin n => l j.rev) := fun i j hij =>
    hl (Fin.rev_lt_rev.mpr hij)
  have heq : hodgeTateUnshiftDesc l = hodgeTateUnshiftAsc (fun j : Fin n => l j.rev) := by
    funext j
    simp only [hodgeTateUnshiftDesc_apply, hodgeTateUnshiftAsc_apply, Fin.rev_rev, Fin.val_rev]
    have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
    rw [hsub]
  rw [heq]
  exact antitone_hodgeTateUnshiftAsc hl'

/-- Exact bijection between canonical `TauCeti.DominantWeight n` and strictly decreasing
Hodge–Tate tuples. -/
def dominantToStrictAntiEquiv (n : ℕ) :
    TauCeti.DominantWeight n ≃ { l : Fin n → ℤ // StrictAnti l } where
  toFun a := ⟨hodgeTateShiftDesc a.1, strictAnti_hodgeTateShiftDesc a.2⟩
  invFun l := ⟨hodgeTateUnshiftDesc l.1, antitone_hodgeTateUnshiftDesc l.2⟩
  left_inv a := Subtype.ext (hodgeTateUnshiftDesc_hodgeTateShiftDesc a.1)
  right_inv l := Subtype.ext (hodgeTateShiftDesc_hodgeTateUnshiftDesc l.1)

@[simp]
theorem dominantToStrictAntiEquiv_apply_val (n : ℕ) (a : TauCeti.DominantWeight n) :
    (dominantToStrictAntiEquiv n a).1 = hodgeTateShiftDesc a.1 := by
  rfl

@[simp]
theorem dominantToStrictAntiEquiv_symm_apply_val (n : ℕ)
    (l : { l : Fin n → ℤ // StrictAnti l }) :
    ((dominantToStrictAntiEquiv n).symm l).1 = hodgeTateUnshiftDesc l.1 := by
  rfl

/-- Regularity gap identity for adjacent indices under `hodgeTateShiftAsc`. -/
theorem hodgeTateShiftAsc_succ_sub {n : ℕ} (a : Fin n → ℤ) (j : Fin n) (hj : j.val + 1 < n) :
    hodgeTateShiftAsc a ⟨j.val + 1, hj⟩ - hodgeTateShiftAsc a j =
      (a (⟨j.val + 1, hj⟩ : Fin n).rev - a j.rev) + 1 := by
  simp only [hodgeTateShiftAsc_apply]
  push_cast
  ring

/-- Regularity lower bound: adjacent Hodge–Tate weights of a dominant weight differ by at
least `1`. -/
theorem one_le_hodgeTateShiftAsc_succ_sub {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a)
    (j : Fin n) (hj : j.val + 1 < n) :
    1 ≤ hodgeTateShiftAsc a ⟨j.val + 1, hj⟩ - hodgeTateShiftAsc a j := by
  rw [hodgeTateShiftAsc_succ_sub]
  have hrev : (⟨j.val + 1, hj⟩ : Fin n).rev ≤ j.rev :=
    Fin.rev_le_rev.mpr (show j ≤ ⟨j.val + 1, hj⟩ by exact Nat.le_succ j.val)
  have hle : a j.rev ≤ a (⟨j.val + 1, hj⟩ : Fin n).rev := ha hrev
  linarith

/-- Contragredient symmetry for the ascending Hodge–Tate shift on `TauCeti.DominantWeight n`:
`hodgeTateShiftAsc l.dual.1 j = (n - 1) - hodgeTateShiftAsc l.1 j.rev`. -/
theorem hodgeTateShiftAsc_dual {n : ℕ} (l : TauCeti.DominantWeight n) (j : Fin n) :
    hodgeTateShiftAsc l.dual.1 j = (n - 1 : ℤ) - hodgeTateShiftAsc l.1 j.rev := by
  simp only [hodgeTateShiftAsc_apply, TauCeti.DominantWeight.dual_apply, Fin.rev_rev, Fin.val_rev]
  have hadd : (j.val : ℤ) + ((n - (j.val + 1) : ℕ) : ℤ) = (n : ℤ) - 1 := by
    have hj : j.val + 1 ≤ n := j.isLt
    omega
  linarith

private theorem two_mul_sum_fin_val (n : ℕ) :
    2 * ∑ j : Fin n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add, ih]
    push_cast
    ring

/-- Twice the sum of ascending Hodge–Tate weights equals twice the sum of the dominant
weight plus `n * (n - 1)`. -/
theorem two_mul_sum_hodgeTateShiftAsc {n : ℕ} (a : Fin n → ℤ) :
    2 * ∑ j : Fin n, hodgeTateShiftAsc a j =
      2 * ∑ j : Fin n, a j + (n : ℤ) * ((n : ℤ) - 1) := by
  simp only [hodgeTateShiftAsc_apply, Finset.sum_add_distrib, mul_add]
  have hrev : ∑ j : Fin n, a j.rev = ∑ j : Fin n, a j :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  rw [hrev, two_mul_sum_fin_val]

/-- Exact sum identity for the ascending Hodge–Tate shift. -/
theorem sum_hodgeTateShiftAsc {n : ℕ} (a : Fin n → ℤ) :
    ∑ j : Fin n, hodgeTateShiftAsc a j =
      (∑ j : Fin n, a j) + ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have h2 := two_mul_sum_hodgeTateShiftAsc a
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      ring
  have hnat : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  have hint : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero => simp
    | succ k =>
      have hcast : ((k + 1) * k : ℕ) = (k + 1) * ((k + 1) - 1) := by simp
      have hnat' : 2 * ((k + 1) * k / 2) = (k + 1) * k := by simpa [hcast] using hnat
      have h1 : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = (((k + 1) * k : ℕ) : ℤ) := by
        exact_mod_cast hnat'
      simpa using h1.trans (by push_cast; ring)
  linarith

/-- The half-integral `ρ`-shifted Harish-Chandra parameter
`j ↦ a (j.rev) + j - (n - 1) / 2`. -/
def harishChandraParam {n : ℕ} (a : Fin n → ℤ) : Fin n → ℚ :=
  fun j => (a j.rev : ℚ) + (j : ℚ) - ((n - 1 : ℚ) / 2)

theorem harishChandraParam_def {n : ℕ} (a : Fin n → ℤ) :
    harishChandraParam a = fun j : Fin n => (a j.rev : ℚ) + (j : ℚ) - ((n - 1 : ℚ) / 2) := by
  rfl

@[simp]
theorem harishChandraParam_apply {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    harishChandraParam a j = (a j.rev : ℚ) + (j : ℚ) - ((n - 1 : ℚ) / 2) := by
  rfl

theorem strictMono_harishChandraParam {n : ℕ} {a : Fin n → ℤ} (ha : Antitone a) :
    StrictMono (harishChandraParam a) := by
  intro i j hij
  simp only [harishChandraParam_apply]
  have hshift : (hodgeTateShiftAsc a i : ℚ) < (hodgeTateShiftAsc a j : ℚ) := by
    exact_mod_cast strictMono_hodgeTateShiftAsc ha hij
  simp only [hodgeTateShiftAsc_apply, Int.cast_add, Int.cast_natCast] at hshift
  linarith

/-- Exact negation-reversal symmetry of Harish-Chandra parameters under contragredient duals
on canonical `TauCeti.DominantWeight n`. -/
theorem harishChandraParam_dual {n : ℕ} (l : TauCeti.DominantWeight n) (j : Fin n) :
    harishChandraParam l.dual.1 j = -harishChandraParam l.1 j.rev := by
  simp only [harishChandraParam_apply, TauCeti.DominantWeight.dual_apply, Fin.rev_rev,
    Fin.val_rev, Int.cast_neg]
  have hj : j.val + 1 ≤ n := j.isLt
  have hadd : (j.val : ℚ) + ((n - (j.val + 1) : ℕ) : ℚ) = (n : ℚ) - 1 := by
    have hnat : j.val + (n - (j.val + 1)) + 1 = n := by omega
    have hq : (j.val : ℚ) + ((n - (j.val + 1) : ℕ) : ℚ) + 1 = (n : ℚ) := by
      exact_mod_cast hnat
    linarith
  linarith

/-- The sum of Harish-Chandra parameters equals the sum of the original `GL_n`-weight. -/
theorem sum_harishChandraParam {n : ℕ} (a : Fin n → ℤ) :
    ∑ j : Fin n, harishChandraParam a j = ∑ j : Fin n, (a j : ℚ) := by
  simp only [harishChandraParam_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrev : ∑ j : Fin n, (a j.rev : ℚ) = ∑ j : Fin n, (a j : ℚ) :=
    Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
  have h2 : (2 : ℚ) * ∑ j : Fin n, (j : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    have h2z := two_mul_sum_fin_val n
    exact_mod_cast h2z
  rw [hrev]
  linarith

/-- Bijection between `UnitarySimilitudeWeight ι n` and pairs of a similitude integer together
with a family of strictly increasing Hodge–Tate weight tuples indexed by `ι`. -/
def unitaryWeightToHodgeTateEquiv (ι : Type*) (n : ℕ) :
    UnitarySimilitudeWeight ι n ≃ ℤ × (ι → { l : Fin n → ℤ // StrictMono l }) where
  toFun a := (a.similitude, fun τ => dominantToStrictMonoEquiv n (a.archDominantWeight τ))
  invFun p :=
    { similitude := p.1
      archWeight := fun τ => ((dominantToStrictMonoEquiv n).symm (p.2 τ)).1
      dominant := fun τ => ((dominantToStrictMonoEquiv n).symm (p.2 τ)).2 }
  left_inv a := by
    ext τ j
    · rfl
    · simp
  right_inv p := by
    ext τ j
    · rfl
    · simp

@[simp]
theorem unitaryWeightToHodgeTateEquiv_fst {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) :
    (unitaryWeightToHodgeTateEquiv ι n a).1 = a.similitude := by
  rfl

@[simp]
theorem unitaryWeightToHodgeTateEquiv_snd_val {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    ((unitaryWeightToHodgeTateEquiv ι n a).2 τ).1 = hodgeTateShiftAsc (a.archWeight τ) := by
  rfl

/-! ### Section 3: Fundamental gaps, canonical algebraic representations, and Weyl dimension -/

/-- The `k`-th fundamental-weight multiplicity `l_k - l_{k + 1} ∈ ℕ` of a canonical dominant
weight `l : TauCeti.DominantWeight n`. -/
def fundamentalGap {n : ℕ} (l : TauCeti.DominantWeight n) (k : Fin (n - 1)) : ℕ :=
  Int.toNat (l.1 ⟨k.val, by omega⟩ - l.1 ⟨k.val + 1, by omega⟩)

theorem fundamentalGap_def {n : ℕ} (l : TauCeti.DominantWeight n) (k : Fin (n - 1)) :
    fundamentalGap l k = Int.toNat (l.1 ⟨k.val, by omega⟩ - l.1 ⟨k.val + 1, by omega⟩) := by
  rfl

@[simp]
theorem coe_fundamentalGap {n : ℕ} (l : TauCeti.DominantWeight n) (k : Fin (n - 1)) :
    (fundamentalGap l k : ℤ) = l.1 ⟨k.val, by omega⟩ - l.1 ⟨k.val + 1, by omega⟩ := by
  rw [fundamentalGap_def]
  have hle : l.1 ⟨k.val + 1, by omega⟩ ≤ l.1 ⟨k.val, by omega⟩ :=
    l.antitone (show (⟨k.val, by omega⟩ : Fin n) ≤ ⟨k.val + 1, by omega⟩ by exact Nat.le_succ k.val)
  exact Int.toNat_of_nonneg (sub_nonneg.mpr hle)

/-- Telescoping fundamental-weight reconstruction: every entry `l.1 j` of a dominant weight for
`n ≥ 1` equals the last entry `l.1 (n - 1)` plus the sum of fundamental gaps `k ≥ j`. -/
theorem weight_eq_last_add_sum_fundamentalGap {n : ℕ} (hn : 0 < n)
    (l : TauCeti.DominantWeight n) (j : Fin n) :
    l.1 j = l.1 ⟨n - 1, by omega⟩ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => j.val ≤ k.val),
        (fundamentalGap l k : ℤ) := by
  have haux : ∀ d : ℕ, ∀ (j : Fin n), j.val + d = n - 1 →
      l.1 j = l.1 ⟨n - 1, by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) => j.val ≤ k.val),
          (fundamentalGap l k : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjval : j.val = n - 1 := by omega
      have hfin : j = ⟨n - 1, by omega⟩ := Fin.ext hjval
      have hempty : Finset.univ.filter (fun k : Fin (n - 1) => j.val ≤ k.val) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _
        omega
      rw [hempty, Finset.sum_empty, add_zero, hfin]
    | succ d ih =>
      intro j hj
      have hjlt : j.val < n - 1 := by omega
      let j1 : Fin n := ⟨j.val + 1, by omega⟩
      let k0 : Fin (n - 1) := ⟨j.val, hjlt⟩
      have hsplit :
          Finset.univ.filter (fun k : Fin (n - 1) => j.val ≤ k.val) =
            insert k0 (Finset.univ.filter (fun k : Fin (n - 1) => j1.val ≤ k.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k0, j1]
        omega
      have hk0_notMem :
          k0 ∉ Finset.univ.filter (fun k : Fin (n - 1) => j1.val ≤ k.val) := by
        simp [k0, j1]
      rw [hsplit, Finset.sum_insert hk0_notMem, coe_fundamentalGap]
      have hih := ih j1 (by simp [j1]; omega)
      have hkj : (⟨k0.val, by omega⟩ : Fin n) = j := Fin.ext rfl
      have hkj1 : (⟨k0.val + 1, by omega⟩ : Fin n) = j1 := Fin.ext rfl
      rw [hkj, hkj1]
      linarith
  exact haux (n - 1 - j.val) j (by omega)

/-- The canonical highest-weight basis vector `e_0 ∧ ⋯ ∧ e_{k-1}` in the `k`-th exterior power
`⋀[K]^k (Fin n → K)` for `k ≤ n`, realizing the `k`-th fundamental weight inside
`TauCeti.extPowerRep K n k`. -/
def stdExtHighestWeightVec (K : Type*) [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    ⋀[K]^k (Fin n → K) :=
  exteriorPower.ιMulti K k (fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : K))

theorem stdExtHighestWeightVec_def (K : Type*) [CommRing K] {n k : ℕ} (hk : k ≤ n) :
    stdExtHighestWeightVec K hk =
      exteriorPower.ιMulti K k (fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : K)) := by
  rfl

/-- Over any nontrivial commutative ring `K`, the canonical highest-weight exterior vector
`e_0 ∧ ⋯ ∧ e_{k-1}` is nonzero whenever `k ≤ n`. -/
theorem stdExtHighestWeightVec_ne_zero (K : Type*) [CommRing K] [Nontrivial K]
    {n k : ℕ} (hk : k ≤ n) :
    stdExtHighestWeightVec K hk ≠ 0 := by
  intro hzero
  let s : Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)
  let φ : Module.Dual K (⋀[K]^k (Fin n → K)) :=
    exteriorPower.ιMultiDual K k (Pi.basisFun K (Fin n)) s
  have hval : φ (stdExtHighestWeightVec K hk) = 1 := by
    rw [stdExtHighestWeightVec_def]
    simp only [φ, exteriorPower.ιMultiDual_apply_ιMulti, s, Equiv.symm_apply_apply]
    have hmat :
        Matrix.of (fun i j : Fin k =>
          (Pi.basisFun K (Fin n)).coord (Fin.castLEOrderEmb hk j)
            (Pi.single (Fin.castLE hk i) (1 : K))) = (1 : Matrix (Fin k) (Fin k) K) := by
      ext i j
      simp only [Matrix.of_apply, Module.Basis.coord_apply, Pi.basisFun_repr,
        Fin.castLEOrderEmb_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : Fin.castLE hk j ≠ Fin.castLE hk i := by
          intro h
          exact hij (Fin.ext (congrArg Fin.val h).symm)
        simp [Pi.single_eq_of_ne hne, Matrix.one_apply_ne hij]
    rw [hmat, Matrix.det_one]
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

/-- Diagonal torus action on `stdExtHighestWeightVec` inside canonical `TauCeti.extPowerRep`:
`TauCeti.diagGL t` scales `e_0 ∧ ⋯ ∧ e_{k-1}` by the `k`-th fundamental weight
`∏_{i : Fin k} t_i`. -/
theorem extPowerRep_diagGL_stdExtHighestWeightVec (K : Type*) [CommRing K]
    {n k : ℕ} (hk : k ≤ n) (t : Fin n → Kˣ) :
    TauCeti.extPowerRep K n k (TauCeti.diagGL t) (stdExtHighestWeightVec K hk) =
      (∏ i : Fin k, (t (Fin.castLE hk i) : K)) • stdExtHighestWeightVec K hk := by
  rw [stdExtHighestWeightVec_def, Representation.exteriorPower_apply_ιMulti]
  have hcomp :
      (TauCeti.stdRep K n (TauCeti.diagGL t) ∘
        fun i : Fin k => Pi.single (Fin.castLE hk i) (1 : K)) =
        fun i : Fin k => (t (Fin.castLE hk i) : K) • Pi.single (Fin.castLE hk i) (1 : K) := by
    funext i
    have hb : (Pi.basisFun K (Fin n) (Fin.castLE hk i) : Fin n → K) =
        Pi.single (Fin.castLE hk i) (1 : K) := by
      simp [Pi.basisFun_apply]
    rw [Function.comp_apply, ← hb, TauCeti.stdRep_diagGL_apply_basisFun]
  rw [hcomp, AlternatingMap.map_smul_univ]

/-- The algebraic character `(c, g) ↦ c ^ a₀ * ∏_τ (det g_τ) ^ (m τ)` on
`Kˣ × (ι → GL (Fin n) K)` over any commutative ring `K`. -/
def unitarySimilitudeDetChar (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] (n : ℕ)
    (a₀ : ℤ) (m : ι → ℤ) :
    (Kˣ × (ι → GL (Fin n) K)) →* Kˣ :=
  (((MonoidHom.id Kˣ) ^ a₀).comp (MonoidHom.fst Kˣ (ι → GL (Fin n) K))) *
    ∏ τ : ι,
      (((Matrix.GeneralLinearGroup.det : GL (Fin n) K →* Kˣ) ^ m τ).comp
        ((Pi.evalMonoidHom (fun _ : ι => GL (Fin n) K) τ).comp
          (MonoidHom.snd Kˣ (ι → GL (Fin n) K))))

@[simp]
theorem unitarySimilitudeDetChar_apply (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] (n : ℕ)
    (a₀ : ℤ) (m : ι → ℤ) (x : Kˣ × (ι → GL (Fin n) K)) :
    unitarySimilitudeDetChar K n a₀ m x =
      x.1 ^ a₀ * ∏ τ : ι, (Matrix.GeneralLinearGroup.det (x.2 τ)) ^ (m τ) := by
  simp [unitarySimilitudeDetChar]

/-- One-dimensional algebraic character representation of `Kˣ × (ι → GL (Fin n) K)` over any
commutative ring `K`, built via `Representation.ofLinearCharacter` combining the similitude
character on `Kˣ` with `TauCeti.detPowerRep` on each `GL (Fin n) K` factor. -/
def unitarySimilitudeDetRep (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] (n : ℕ)
    (a₀ : ℤ) (m : ι → ℤ) :
    Representation K (Kˣ × (ι → GL (Fin n) K)) K :=
  Representation.ofLinearCharacter (unitarySimilitudeDetChar K n a₀ m)

theorem unitarySimilitudeDetRep_def (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] (n : ℕ)
    (a₀ : ℤ) (m : ι → ℤ) :
    unitarySimilitudeDetRep K n a₀ m =
      Representation.ofLinearCharacter (unitarySimilitudeDetChar K n a₀ m) := by
  rfl

@[simp]
theorem unitarySimilitudeDetRep_apply (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] (n : ℕ)
    (a₀ : ℤ) (m : ι → ℤ) (x : Kˣ × (ι → GL (Fin n) K)) (v : K) :
    unitarySimilitudeDetRep K n a₀ m x v =
      (((x.1 ^ a₀ : Kˣ) : K) *
        ∏ τ : ι, (((Matrix.GeneralLinearGroup.det (x.2 τ)) ^ (m τ) : Kˣ) : K)) * v := by
  rw [unitarySimilitudeDetRep_def, Representation.ofLinearCharacter_apply,
    unitarySimilitudeDetChar_apply, Units.val_mul]
  congr 2
  exact map_prod (Units.coeHom K) _ Finset.univ

/-- Restricting `unitarySimilitudeDetRep` to the similitude factor `Kˣ` recovers the
similitude character representation `Representation.ofLinearCharacter ((MonoidHom.id Kˣ) ^ a₀)`. -/
theorem unitarySimilitudeDetRep_comp_inl (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]
    (n : ℕ) (a₀ : ℤ) (m : ι → ℤ) :
    (unitarySimilitudeDetRep K n a₀ m).comp (MonoidHom.inl Kˣ (ι → GL (Fin n) K)) =
      Representation.ofLinearCharacter ((MonoidHom.id Kˣ) ^ a₀) := by
  rw [unitarySimilitudeDetRep_def, Representation.ofLinearCharacter_comp]
  congr 1
  ext c
  simp [unitarySimilitudeDetChar_apply]

/-- Evaluating `unitarySimilitudeDetRep` on the `τ`-th `GL (Fin n) K` factor recovers
canonical `TauCeti.detPowerRep K n (m τ)`. -/
theorem unitarySimilitudeDetRep_apply_mulSingle (K : Type*) [CommRing K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (a₀ : ℤ) (m : ι → ℤ)
    (τ : ι) (g : GL (Fin n) K) (v : K) :
    unitarySimilitudeDetRep K n a₀ m (1, Pi.mulSingle τ g) v =
      TauCeti.detPowerRep K n (m τ) g v := by
  rw [unitarySimilitudeDetRep_apply, TauCeti.detPowerRep_apply, one_zpow, Units.val_one, one_mul]
  congr 1
  rw [Finset.prod_eq_single τ]
  · simp
  · intro σ _ hστ
    simp [Pi.mulSingle_eq_of_ne hστ]
  · intro h
    exact absurd (Finset.mem_univ τ) h

/-- Factorization of `unitarySimilitudeDetRep` as the product of the similitude character
representation `Representation.ofLinearCharacter ((MonoidHom.id Kˣ) ^ a₀)` and the
determinant-power representations `TauCeti.detPowerRep K n (m τ)`. -/
theorem unitarySimilitudeDetRep_apply_eq_similitude_mul_detPowerRep (K : Type*) [CommRing K]
    {ι : Type*} [Fintype ι] (n : ℕ) (a₀ : ℤ) (m : ι → ℤ)
    (x : Kˣ × (ι → GL (Fin n) K)) (v : K) :
    unitarySimilitudeDetRep K n a₀ m x v =
      (Representation.ofLinearCharacter ((MonoidHom.id Kˣ) ^ a₀) x.1 1 *
        ∏ τ : ι, TauCeti.detPowerRep K n (m τ) (x.2 τ) 1) * v := by
  simp [unitarySimilitudeDetRep_apply, Representation.ofLinearCharacter_apply,
    TauCeti.detPowerRep_apply]

/-- The algebraic character on the maximal torus `Rˣ × (ι → Fin n → Rˣ)` associated to a
unitary similitude weight `a`, assembled over any commutative ring `R` from the similitude
character and canonical `TauCeti.weightChar R (a.archWeight τ)`. -/
def torusWeightChar (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) :
    (Rˣ × (ι → Fin n → Rˣ)) →* Rˣ where
  toFun t := t.1 ^ a.similitude * ∏ τ : ι, TauCeti.weightChar R (a.archWeight τ) (t.2 τ)
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_zpow, map_mul,
      Finset.prod_mul_distrib]
    ac_rfl

@[simp]
theorem torusWeightChar_apply (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (t : Rˣ × (ι → Fin n → Rˣ)) :
    torusWeightChar R a t =
      t.1 ^ a.similitude * ∏ τ : ι, TauCeti.weightChar R (a.archWeight τ) (t.2 τ) := by
  rfl

/-- On the central diagonal embedding `z ↦ (z, fun _ _ => z)`, the torus weight character
equals `z ^ (-a.purityWeight)` over any commutative ring `R`. -/
theorem torusWeightChar_diag_eq_zpow_neg_purityWeight (R : Type*) [CommRing R]
    {ι : Type*} [Fintype ι] {n : ℕ} (a : UnitarySimilitudeWeight ι n) (z : Rˣ) :
    torusWeightChar R a (z, fun _ _ => z) = z ^ (-a.purityWeight) := by
  rw [torusWeightChar_apply, UnitarySimilitudeWeight.purityWeight_def]
  have hinner : ∀ τ : ι,
      TauCeti.weightChar R (a.archWeight τ) (fun _ => z) =
        z ^ (∑ j : Fin n, a.archWeight τ j) := by
    intro τ
    rw [TauCeti.weightChar_apply]
    have hz : (fun _ : Fin n => z) = (fun _ : Fin n => z ^ (1 : ℤ)) := by
      funext _
      simp
    rw [hz, TauCeti.torusCharacter_zpow]
    simp
  have houter :
      ∏ τ : ι, z ^ (∑ j : Fin n, a.archWeight τ j) =
        z ^ (∑ τ : ι, ∑ j : Fin n, a.archWeight τ j) := by
    have h := TauCeti.torusCharacter_zpow (R := R) (κ := ι) z
      (fun _ => (1 : ℤ)) (fun τ => ∑ j : Fin n, a.archWeight τ j)
    simpa [TauCeti.torusCharacter_def] using h
  simp only [hinner]
  rw [houter, ← zpow_add]
  congr 1
  ring

/-- Bridge between canonical `TauCeti.weylDimension` and the ratio of differences of descending
Hodge–Tate weights. -/
theorem weylDimension_eq_hodgeTateDesc_ratio {n : ℕ} (l : TauCeti.DominantWeight n) :
    (TauCeti.weylDimension l : ℚ) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((hodgeTateShiftDesc l.1 i - hodgeTateShiftDesc l.1 j : ℚ) / ((j : ℚ) - i)) := by
  rw [TauCeti.weylDimension_eq_prod_prod_div]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  have hsub := hodgeTateShiftDesc_sub l.1 i j
  have hq :
      ((hodgeTateShiftDesc l.1 i - hodgeTateShiftDesc l.1 j : ℤ) : ℚ) =
        ((l.1 i - l.1 j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℚ) := by
    exact_mod_cast hsub
  push_cast at hq
  exact hq.symm

/-- Contragredient invariance of the canonical Weyl dimension at each archimedean place of a
unitary similitude weight. -/
theorem weylDimension_archDominantWeight_dual {ι : Type*} {n : ℕ}
    (a : UnitarySimilitudeWeight ι n) (τ : ι) :
    TauCeti.weylDimension (a.dual.archDominantWeight τ) =
      TauCeti.weylDimension (a.archDominantWeight τ) := by
  rw [UnitarySimilitudeWeight.archDominantWeight_dual]
  set l := a.archDominantWeight τ
  have hnum : TauCeti.weylDimensionNumerator l.dual = TauCeti.weylDimensionNumerator l := by
    rw [TauCeti.weylDimensionNumerator_eq_prod_prod, TauCeti.weylDimensionNumerator_eq_prod_prod,
      Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i),
      Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i)]
    refine Finset.prod_nbij' (fun x => ⟨x.2.rev, x.1.rev⟩) (fun x => ⟨x.2.rev, x.1.rev⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx; simpa [Fin.rev_lt_rev] using hx
    · intro x hx; simpa [Fin.rev_lt_rev] using hx
    · intro x _; ext <;> simp
    · intro x _; ext <;> simp
    · intro ⟨i, j⟩ _
      have hi : (i : ℕ) < n := i.2
      have hj : (j : ℕ) < n := j.2
      simp only [TauCeti.DominantWeight.dual_apply, Fin.val_rev]
      omega
  have hpos : (0 : ℤ) < TauCeti.weylDimensionNumerator l :=
    TauCeti.weylDimensionNumerator_pos l
  have hsf_ne : ((n - 1).superFactorial : ℤ) ≠ 0 := by
    intro h0
    have hmul := TauCeti.weylDimension_mul_superFactorial l
    rw [h0, mul_zero] at hmul
    omega
  exact_mod_cast mul_right_cancel₀ hsf_ne <|
    (TauCeti.weylDimension_mul_superFactorial l.dual).trans
      (hnum.trans (TauCeti.weylDimension_mul_superFactorial l).symm)

/-! ### Section 4: Instantiated sanity and sharpness witnesses -/

/-- Trivial weight `![0, 0, 0]` is dominant. -/
theorem antitone_trivial_fin3 : Antitone (![0, 0, 0] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Ascending Hodge–Tate shift of the trivial weight `![0, 0, 0]` is `![0, 1, 2]`. -/
theorem hodgeTateShiftAsc_trivial_fin3 :
    hodgeTateShiftAsc (![0, 0, 0] : Fin 3 → ℤ) = ![0, 1, 2] := by
  funext j
  fin_cases j <;> decide

/-- Harish-Chandra parameter of the trivial weight `![0, 0, 0]` is `![-1, 0, 1]`. -/
theorem harishChandraParam_trivial_fin3 :
    harishChandraParam (![0, 0, 0] : Fin 3 → ℤ) = ![-1, 0, 1] := by
  funext j
  fin_cases j <;> norm_num [harishChandraParam_apply]

/-- Canonical Weyl dimension of the trivial weight `![0, 0, 0]` is `1`. -/
theorem weylDimension_trivial_fin3 :
    TauCeti.weylDimension ⟨![0, 0, 0], antitone_trivial_fin3⟩ = 1 :=
  TauCeti.weylDimension_eq_one_of_forall_eq (c := 0) fun i => by
    fin_cases i <;> rfl

/-- The regular dominant `GL_3`-weight `![3, 1, 0]` is antitone. -/
theorem antitone_regular_fin3 : Antitone (![3, 1, 0] : Fin 3 → ℤ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Ascending Hodge–Tate shift of `![3, 1, 0]` is `![0, 2, 5]`. -/
theorem hodgeTateShiftAsc_regular_fin3 :
    hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) = ![0, 2, 5] := by
  funext j
  fin_cases j <;> decide

/-- First regularity gap of `hodgeTateShiftAsc ![3, 1, 0]` is `2`. -/
theorem hodgeTateShiftAsc_regular_fin3_gap0 :
    hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) 1 -
      hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) 0 = 2 := by
  decide

/-- Second regularity gap of `hodgeTateShiftAsc ![3, 1, 0]` is `3`. -/
theorem hodgeTateShiftAsc_regular_fin3_gap1 :
    hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) 2 -
      hodgeTateShiftAsc (![3, 1, 0] : Fin 3 → ℤ) 1 = 3 := by
  decide

/-- Canonical Weyl dimension of the regular weight `![3, 1, 0]` is `15`. -/
theorem weylDimension_regular_fin3 :
    TauCeti.weylDimension ⟨![3, 1, 0], antitone_regular_fin3⟩ = 15 := by
  have hq : (TauCeti.weylDimension ⟨![3, 1, 0], antitone_regular_fin3⟩ : ℚ) = 15 := by
    rw [TauCeti.weylDimension_eq_prod_prod_div, Fin.prod_univ_three]
    have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [h0, h1, h2]
    norm_num
  exact_mod_cast hq

/-- Concrete unitary similitude weight for `ι = Fin 2`, `n = 3`, `a₀ = 2`, and
`a_τ = ![3, 1, 0]`. -/
def regularUnitaryWeightFin2Fin3 : UnitarySimilitudeWeight (Fin 2) 3 where
  similitude := 2
  archWeight := fun _ => ![3, 1, 0]
  dominant := fun _ => antitone_regular_fin3

/-- Exact Weil purity weight of `regularUnitaryWeightFin2Fin3` is `-10`. -/
theorem regularUnitaryWeightFin2Fin3_purityWeight :
    regularUnitaryWeightFin2Fin3.purityWeight = -10 := by
  decide

/-- Exact Weil purity weight of `regularUnitaryWeightFin2Fin3` is `-10`. -/
theorem purityWeight_regularUnitaryWeightFin2Fin3 :
    regularUnitaryWeightFin2Fin3.purityWeight = -10 :=
  regularUnitaryWeightFin2Fin3_purityWeight

/-- Contragredient Weil purity weight of `regularUnitaryWeightFin2Fin3` is `10`. -/
theorem purityWeight_dual_regularUnitaryWeightFin2Fin3 :
    regularUnitaryWeightFin2Fin3.dual.purityWeight = 10 := by
  rw [UnitarySimilitudeWeight.purityWeight_dual, regularUnitaryWeightFin2Fin3_purityWeight]
  rfl

/-- Sharpness witness: the non-dominant tuple `![1, 3, 0]` fails `Antitone`. -/
theorem not_antitone_nonDominant_fin3 :
    ¬ Antitone (![1, 3, 0] : Fin 3 → ℤ) := by
  intro h
  have h01 : (![1, 3, 0] : Fin 3 → ℤ) 1 ≤ (![1, 3, 0] : Fin 3 → ℤ) 0 :=
    h (show (0 : Fin 3) ≤ 1 by decide)
  norm_num at h01

/-- Sharpness witness: the ascending Hodge–Tate shift of the non-dominant tuple `![1, 3, 0]`
fails `StrictMono`. -/
theorem not_strictMono_hodgeTateShiftAsc_nonDominant_fin3 :
    ¬ StrictMono (hodgeTateShiftAsc (![1, 3, 0] : Fin 3 → ℤ)) := by
  intro h
  have h12 :
      hodgeTateShiftAsc (![1, 3, 0] : Fin 3 → ℤ) 1 <
        hodgeTateShiftAsc (![1, 3, 0] : Fin 3 → ℤ) 2 :=
    h (show (1 : Fin 3) < 2 by decide)
  norm_num [hodgeTateShiftAsc_apply] at h12

end PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem
