module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Series Chamber Packets and Formal Degrees on `U(p, q)`

This module develops the Harish-Chandra and Atiyah-Schmid parameterization of discrete series
`L`-packets for the indefinite unitary group `U(p, q)` with maximal compact subgroup
`K = U(p) × U(q)` sharing the compact maximal torus `T = U(1)^(p + q)` (Atiyah and Schmid,
*Invent. Math.* **42** (1977), Theorem 9.3 and Knapp, *Representation Theory of Semisimple Groups*,
Princeton Mathematical Series **36** (1986), Theorems 9.20 and 12.21).

## Main declarations

* **Shifted Harish-Chandra parameters and Weyl sorting**: `halfDimShift`, `shiftedParam`,
  `shiftedReal`, `weylRhoG`, `IsDominantShift`, `IsRegularWeight`, `IsIntegralGap`, `InWeylOrbit`,
  `weylSort`, `tupleNormSq`, `strictAnti_shiftedParam`, `weylOrbit_strictAnti_unique`.
* **Compact-block chamber splits and `(p, q)`-subset bijection**: `ChamberParam`,
  `chamberPairEquiv`, `instDecidableEqChamber`, `fullWeight`, `IsKDominant`, `IsPacketMember`,
  `DiscretePacket`, `compl_card_eq`, `chamberOfSubset`, `subsetOfChamber`, `packetSubsetEquiv`,
  `packetPowersetEquiv`, `packetFinset`, `card_packetFinset`.
* **Chamber positive roots, noncompact signature, and Blattner minimal `K`-types**:
  `stdPosRoots`, `permPosRoots`, `chamberBorelRoots`, `chamberPosRoots`, `upperNoncompact`,
  `lowerNoncompact`, `compactRho`, `noncompactRho`, `blattnerWeight`, `IsBlattnerDominant`,
  `chamberNormSq`, `noncompact_card_sum`, `isBlattnerDominant_of_gap`,
  `blattnerWeight_injective_on_packet`.
* **Harish-Chandra formal degrees, packet constancy, Weyl ratio, and singular wall vanishing**:
  `weylAbsProd`, `weylNumerator`, `formalDegree`, `formalDegreeReal`, `formalDegree_pos`,
  `formalDegree_packet_const`, `formalDegree_weyl_ratio`, `formalDegree_eq_zero_of_singular`.
* **Concrete non-degenerate packets and sharpness witnesses**: `shiftRankFour`, `paramRankFour`,
  `shiftRankFive`, `paramRankFive`, `holomorphicU22`, `interlacedU22`, `interlacedU32`,
  `singularShift4`, `singularU22`, `subgapParam3`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.UnitaryChamberPacket

/-! ### Section 1: Shifted Harish-Chandra Parameters and Weyl Sorting -/

/-- The half-dimension parity shift `(n - 1) / 2` in `ℚ` attached to `U(p, q)` of rank `n`. -/
def halfDimShift (n : ℕ) : ℚ := ((n : ℚ) - 1) / 2
/-- Rational Harish-Chandra coordinate `m_i + (n - 1) / 2` shifted from `m : Fin n → ℤ`. -/
def shiftedParam (n : ℕ) (m : Fin n → ℤ) (i : Fin n) : ℚ := (m i : ℚ) + halfDimShift n
/-- Real Harish-Chandra coordinate `m_i + (n - 1) / 2` cast into `ℝ`. -/
def shiftedReal (n : ℕ) (m : Fin n → ℤ) (i : Fin n) : ℝ := (shiftedParam n m i : ℝ)
/-- Half-sum `ρ_G` of standard positive roots of `GL_n(ℂ)`, with `i`-th entry `(n - 1)/2 - i`. -/
def weylRhoG (n : ℕ) (i : Fin n) : ℚ := shiftedParam n (fun k => -((k : ℕ) : ℤ)) i
/-- Dominance of an integer shift vector `m : Fin n → ℤ`, meaning strict anti-monotonicity. -/
def IsDominantShift {n : ℕ} (m : Fin n → ℤ) : Prop := StrictAnti m
/-- Regularity of a torus weight `w : Fin n → ℚ` with respect to all roots `e_i - e_j`. -/
def IsRegularWeight {n : ℕ} (w : Fin n → ℚ) : Prop := ∀ i j : Fin n, i ≠ j → w i ≠ w j
/-- Integral-or-larger spacing condition `w_i - w_j ≥ j - i` for `i < j` on a decreasing tuple. -/
def IsIntegralGap {n : ℕ} (w : Fin n → ℚ) : Prop :=
  ∀ i j : Fin n, i < j → ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ) ≤ w i - w j
/-- Membership of `w` in the complex Weyl group `S_n`-orbit of `w₀`. -/
def InWeylOrbit {n : ℕ} (w w₀ : Fin n → ℚ) : Prop := ∃ σ : Equiv.Perm (Fin n), w = w₀ ∘ σ
/-- Canonical decreasing representative of `w` in its `S_n`-orbit via `Tuple.sortDesc`. -/
def weylSort {n : ℕ} (w : Fin n → ℚ) : Fin n → ℚ := w ∘ Tuple.sortDesc w
/-- Euclidean squared norm `∑_k w_k^2` on `ℚ^n` invariant under the complex Weyl group `S_n`. -/
def tupleNormSq {n : ℕ} (w : Fin n → ℚ) : ℚ := ∑ k : Fin n, (w k) ^ 2

/-- Evaluation of `halfDimShift` as `((n : ℚ) - 1) / 2`. -/
@[scoped simp]
theorem halfDimShift_eq (n : ℕ) : halfDimShift n = ((n : ℚ) - 1) / 2 := rfl
/-- Evaluation of `shiftedParam` at coordinate `i`. -/
@[scoped simp]
theorem shiftedParam_apply (n : ℕ) (m : Fin n → ℤ) (i : Fin n) :
    shiftedParam n m i = (m i : ℚ) + ((n : ℚ) - 1) / 2 := rfl
/-- Evaluation of `shiftedReal` as the rational cast of `shiftedParam`. -/
@[scoped simp]
theorem shiftedReal_apply (n : ℕ) (m : Fin n → ℤ) (i : Fin n) :
    shiftedReal n m i = (shiftedParam n m i : ℝ) := rfl
/-- Explicit coordinate formula `(n - 1) / 2 - i` for the Weyl half-sum `weylRhoG`. -/
@[scoped simp]
theorem weylRhoG_apply (n : ℕ) (i : Fin n) :
    weylRhoG n i = ((n : ℚ) - 1) / 2 - ((i : ℕ) : ℚ) := by
  unfold weylRhoG shiftedParam halfDimShift
  push_cast
  ring

/-- Root pairing differences of `shiftedParam` equal integer differences `m_i - m_j` in `ℚ`. -/
theorem shiftedParam_sub (n : ℕ) (m : Fin n → ℤ) (i j : Fin n) :
    shiftedParam n m i - shiftedParam n m j = ((m i - m j : ℤ) : ℚ) := by
  simp only [shiftedParam_apply]
  push_cast
  ring

/-- Root pairing differences of `shiftedReal` equal integer differences `m_i - m_j` in `ℝ`. -/
theorem shiftedReal_sub (n : ℕ) (m : Fin n → ℤ) (i j : Fin n) :
    shiftedReal n m i - shiftedReal n m j = ((m i - m j : ℤ) : ℝ) := by
  simp only [shiftedReal_apply]
  exact_mod_cast shiftedParam_sub n m i j

/-- Root pairing differences of `weylRhoG` satisfy `ρ_G(i) - ρ_G(j) = j - i`. -/
theorem weylRhoG_sub (n : ℕ) (i j : Fin n) :
    weylRhoG n i - weylRhoG n j = ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ) := by
  simp only [weylRhoG_apply]
  ring

/-- A strictly decreasing integer shift produces a strictly decreasing rational parameter. -/
theorem strictAnti_shiftedParam {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m) :
    StrictAnti (shiftedParam n m) := fun i j hij => by
  have hlt : (m j : ℚ) < (m i : ℚ) := by exact_mod_cast hm hij
  simp only [shiftedParam_apply]
  linarith

/-- A strictly decreasing integer shift produces a strictly decreasing real parameter. -/
theorem strictAnti_shiftedReal {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m) :
    StrictAnti (shiftedReal n m) := fun i j hij => by
  simp only [shiftedReal_apply]
  exact_mod_cast strictAnti_shiftedParam hm hij

private theorem strictAnti_int_step {n : ℕ} {m : Fin n → ℤ} (hm : StrictAnti m) :
    ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≤ b →
      ((b : ℤ) - (a : ℤ)) ≤ m ⟨a, ha⟩ - m ⟨b, hb⟩ := by
  intro a b
  induction b with
  | zero =>
    intro ha hb hab
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    simp
  | succ k ih =>
    intro ha hb hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hk_lt : k < n := Nat.lt_of_succ_lt hb
      have hprev := ih ha hk_lt (Nat.lt_succ_iff.mp hlt)
      have hstep_lt : m ⟨k + 1, hb⟩ < m ⟨k, hk_lt⟩ := hm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hstep : (1 : ℤ) ≤ m ⟨k, hk_lt⟩ - m ⟨k + 1, hb⟩ := by omega
      push_cast
      linarith

/-- Dominant integer shifts satisfy the integral gap inequality `w_i - w_j ≥ j - i` for `i < j`. -/
theorem isIntegralGap_shiftedParam {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m) :
    IsIntegralGap (shiftedParam n m) := by
  intro i j hij
  have hint : (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ≤ m i - m j :=
    strictAnti_int_step hm i.isLt j.isLt (Nat.le_of_lt hij)
  have hrat : ((((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) : ℤ) : ℚ) ≤ ((m i - m j : ℤ) : ℚ) := by
    exact_mod_cast hint
  rw [shiftedParam_sub]
  push_cast at hrat ⊢
  exact hrat

/-- Distinct coordinates of a dominant `shiftedParam` have gap at least `1`. -/
theorem shiftedParam_gap_ge_one {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m)
    {i j : Fin n} (hij : i < j) :
    1 ≤ shiftedParam n m i - shiftedParam n m j := by
  have hgap := isIntegralGap_shiftedParam hm i j hij
  have hcast : (((i : ℕ) + 1 : ℕ) : ℚ) ≤ ((j : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt hij
  push_cast at hcast
  linarith

/-- Every strictly decreasing rational tuple is regular with respect to all roots. -/
theorem isRegularWeight_of_strictAnti {n : ℕ} {w : Fin n → ℚ} (hw : StrictAnti w) :
    IsRegularWeight w := fun _ _ hij => hw.injective.ne hij

/-- Regularity is equivalent to injectivity of the torus coordinate tuple. -/
theorem isRegularWeight_iff_injective {n : ℕ} (w : Fin n → ℚ) :
    IsRegularWeight w ↔ Function.Injective w := by
  constructor
  · intro hw i j hweq
    by_contra hij
    exact hw i j hij hweq
  · intro hinj _ _ hij
    exact hinj.ne hij

/-- Every dominant integer shift yields a regular Harish-Chandra parameter. -/
theorem isRegularWeight_shiftedParam {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m) :
    IsRegularWeight (shiftedParam n m) :=
  isRegularWeight_of_strictAnti (strictAnti_shiftedParam hm)

/-- Non-zero root pairings for dominant shifted Harish-Chandra parameters. -/
theorem shiftedParam_sub_ne_zero {n : ℕ} {m : Fin n → ℤ} (hm : IsDominantShift m)
    {i j : Fin n} (hij : i ≠ j) :
    shiftedParam n m i - shiftedParam n m j ≠ 0 :=
  sub_ne_zero.mpr (isRegularWeight_shiftedParam hm i j hij)

private theorem isDominantShift_negCast (n : ℕ) :
    IsDominantShift (fun k : Fin n => -((k : ℕ) : ℤ)) := by
  intro i j hij
  have hnat : (i : ℕ) < (j : ℕ) := hij
  simp only
  omega

/-- The standard Weyl half-sum `weylRhoG n` is strictly decreasing. -/
theorem strictAnti_weylRhoG (n : ℕ) : StrictAnti (weylRhoG n) :=
  strictAnti_shiftedParam (isDominantShift_negCast n)

/-- The standard Weyl half-sum `weylRhoG n` is regular and satisfies `IsIntegralGap`. -/
theorem isRegularWeight_weylRhoG (n : ℕ) :
    IsRegularWeight (weylRhoG n) ∧ IsIntegralGap (weylRhoG n) :=
  ⟨isRegularWeight_of_strictAnti (strictAnti_weylRhoG n),
    isIntegralGap_shiftedParam (isDominantShift_negCast n)⟩

/-- Reflexivity of the complex Weyl orbit relation `InWeylOrbit`. -/
theorem inWeylOrbit_refl {n : ℕ} (w : Fin n → ℚ) : InWeylOrbit w w :=
  ⟨Equiv.refl (Fin n), rfl⟩

/-- Symmetry of the complex Weyl orbit relation `InWeylOrbit`. -/
theorem inWeylOrbit_symm {n : ℕ} {w₁ w₂ : Fin n → ℚ} (h : InWeylOrbit w₁ w₂) :
    InWeylOrbit w₂ w₁ := by
  rcases h with ⟨σ, rfl⟩
  refine ⟨σ.symm, ?_⟩
  ext i
  simp

/-- Transitivity of the complex Weyl orbit relation `InWeylOrbit`. -/
theorem inWeylOrbit_trans {n : ℕ} {w₁ w₂ w₃ : Fin n → ℚ}
    (h₁₂ : InWeylOrbit w₁ w₂) (h₂₃ : InWeylOrbit w₂ w₃) :
    InWeylOrbit w₁ w₃ := by
  rcases h₁₂ with ⟨σ, rfl⟩
  rcases h₂₃ with ⟨τ, rfl⟩
  exact ⟨σ.trans τ, rfl⟩

/-- Regularity is preserved across the entire `S_n`-orbit. -/
theorem isRegularWeight_of_orbit {n : ℕ} {w w₀ : Fin n → ℚ}
    (horb : InWeylOrbit w w₀) (hw₀ : IsRegularWeight w₀) :
    IsRegularWeight w := by
  rcases horb with ⟨σ, rfl⟩
  rw [isRegularWeight_iff_injective] at hw₀ ⊢
  exact hw₀.comp σ.injective

/-- `weylSort w` lies in the `S_n`-orbit of `w` and is antitone. -/
theorem antitone_and_orbit_weylSort {n : ℕ} (w : Fin n → ℚ) :
    Antitone (weylSort w) ∧ InWeylOrbit (weylSort w) w :=
  ⟨Tuple.antitone_sortDesc w, ⟨Tuple.sortDesc w, rfl⟩⟩

/-- For any regular weight `w`, its canonical Weyl sort `weylSort w` is strictly decreasing. -/
theorem strictAnti_weylSort {n : ℕ} {w : Fin n → ℚ} (hw : IsRegularWeight w) :
    StrictAnti (weylSort w) :=
  (Tuple.antitone_sortDesc w).strictAnti_of_injective
    (((isRegularWeight_iff_injective w).mp hw).comp (Tuple.sortDesc w).injective)

/-- Uniqueness of the dominant representative in an `S_n`-orbit. -/
theorem weylOrbit_strictAnti_unique {n : ℕ} {w₁ w₂ : Fin n → ℚ}
    (horb : InWeylOrbit w₁ w₂) (h₁ : StrictAnti w₁) (h₂ : StrictAnti w₂) :
    w₁ = w₂ := by
  rcases horb with ⟨σ, rfl⟩
  exact Tuple.unique_antitone (f := w₂) (σ := σ) (τ := Equiv.refl (Fin n)) h₁.antitone h₂.antitone

/-- `weylSort` is constant across each `S_n`-orbit. -/
theorem weylSort_eq_of_orbit {n : ℕ} {w₁ w₂ : Fin n → ℚ} (horb : InWeylOrbit w₁ w₂) :
    weylSort w₁ = weylSort w₂ := by
  rcases horb with ⟨σ, rfl⟩
  have h₁ : Antitone (w₂ ∘ (Tuple.sortDesc (w₂ ∘ σ)).trans σ) := Tuple.antitone_sortDesc (w₂ ∘ σ)
  exact Tuple.unique_antitone h₁ (Tuple.antitone_sortDesc w₂)

/-- A strictly decreasing parameter equals its own `weylSort`. -/
theorem weylSort_eq_self {n : ℕ} {w : Fin n → ℚ} (hw : StrictAnti w) : weylSort w = w :=
  weylOrbit_strictAnti_unique ⟨Tuple.sortDesc w, rfl⟩
    (strictAnti_weylSort (isRegularWeight_of_strictAnti hw)) hw

/-- Squared Euclidean norm `tupleNormSq` is invariant across the `S_n`-orbit. -/
theorem tupleNormSq_eq_of_orbit {n : ℕ} {w w₀ : Fin n → ℚ} (horb : InWeylOrbit w w₀) :
    tupleNormSq w = tupleNormSq w₀ := by
  rcases horb with ⟨σ, rfl⟩
  exact Fintype.sum_equiv σ (fun i => (w₀ (σ i)) ^ 2) (fun i => (w₀ i) ^ 2) (fun _ => rfl)

/-! ### Section 2: Compact-Block Chamber Splits and `(p, q)`-Subset Bijection -/

/-- A `U(p) × U(q)`-split torus parameter on `U(p, q)`, recording the `p`-tuple `uBlock` on the
first compact factor `U(p)` and the `q`-tuple `vBlock` on the second compact factor `U(q)`. -/
structure ChamberParam (p q : ℕ) where
  /-- Harish-Chandra coordinates on the maximal torus of `U(p)`. -/
  uBlock : Fin p → ℚ
  /-- Harish-Chandra coordinates on the maximal torus of `U(q)`. -/
  vBlock : Fin q → ℚ

/-- Extensionality for `ChamberParam` by equality on `uBlock` and `vBlock`. -/
@[scoped ext]
theorem chamberParam_ext {p q : ℕ} {c₁ c₂ : ChamberParam p q}
    (hu : c₁.uBlock = c₂.uBlock) (hv : c₁.vBlock = c₂.vBlock) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr

/-- Product equivalence identifying `ChamberParam p q` with `(Fin p → ℚ) × (Fin q → ℚ)`. -/
def chamberPairEquiv (p q : ℕ) : ChamberParam p q ≃ (Fin p → ℚ) × (Fin q → ℚ) where
  toFun c := (c.uBlock, c.vBlock)
  invFun uv := ⟨uv.1, uv.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Coordinate projection law for `chamberPairEquiv`. -/
@[scoped simp]
theorem chamberPairEquiv_apply (p q : ℕ) (c : ChamberParam p q) :
    chamberPairEquiv p q c = (c.uBlock, c.vBlock) := rfl

/-- Scoped decidable equality on `ChamberParam p q` transported along `chamberPairEquiv`. -/
scoped instance instDecidableEqChamber (p q : ℕ) : DecidableEq (ChamberParam p q) :=
  Equiv.decidableEq (chamberPairEquiv p q)

/-- Full `(p + q)`-tuple on `T = U(1)^(p + q)` obtained by concatenating `uBlock` and `vBlock`. -/
def fullWeight {p q : ℕ} (c : ChamberParam p q) : Fin (p + q) → ℚ := Fin.append c.uBlock c.vBlock

/-- Evaluation of `fullWeight` on the left `U(p)`-block `Fin.castAdd q i`. -/
@[scoped simp]
theorem fullWeight_castAdd {p q : ℕ} (c : ChamberParam p q) (i : Fin p) :
    fullWeight c (Fin.castAdd q i) = c.uBlock i := Fin.append_left c.uBlock c.vBlock i

/-- Evaluation of `fullWeight` on the right `U(q)`-block `Fin.natAdd p r`. -/
@[scoped simp]
theorem fullWeight_natAdd {p q : ℕ} (c : ChamberParam p q) (r : Fin q) :
    fullWeight c (Fin.natAdd p r) = c.vBlock r := Fin.append_right c.uBlock c.vBlock r

/-- Compact Weyl dominance (`W_K`-dominance) on `U(p) × U(q)`. -/
def IsKDominant {p q : ℕ} (c : ChamberParam p q) : Prop :=
  StrictAnti c.uBlock ∧ StrictAnti c.vBlock

/-- Membership of `c` in the Harish-Chandra discrete series `L`-packet `Π_disc(w₀)`. -/
def IsPacketMember {p q : ℕ} (w₀ : Fin (p + q) → ℚ) (c : ChamberParam p q) : Prop :=
  IsKDominant c ∧ InWeylOrbit (fullWeight c) w₀

/-- Type of `W_K`-dominant chamber parameters in the discrete series packet `Π_disc(w₀)`. -/
def DiscretePacket (p q : ℕ) (w₀ : Fin (p + q) → ℚ) : Type :=
  {c : ChamberParam p q // IsPacketMember w₀ c}

/-- Complement cardinality law `Iᶜ.card = q` for `I : Finset (Fin (p + q))` of size `p`. -/
theorem compl_card_eq {p q : ℕ} {I : Finset (Fin (p + q))} (hI : I.card = p) : Iᶜ.card = q := by
  have hunion := Finset.card_union_of_disjoint (disjoint_compl_right (a := I))
  rw [Finset.union_compl, Finset.card_univ, Fintype.card_fin, hI] at hunion
  exact Nat.add_left_cancel hunion.symm

/-- Chamber parameter cut out from `w₀` by a `p`-element index subset `I ⊆ Fin (p + q)`. -/
def chamberOfSubset {p q : ℕ} (w₀ : Fin (p + q) → ℚ)
    (I : Finset (Fin (p + q))) (hI : I.card = p) : ChamberParam p q :=
  ⟨fun i => w₀ (I.orderEmbOfFin hI i), fun r => w₀ (Iᶜ.orderEmbOfFin (compl_card_eq hI) r)⟩

/-- Subset of indices `k ∈ Fin (p + q)` whose coordinate `w₀ k` appears in `c.uBlock`. -/
def subsetOfChamber {p q : ℕ} (w₀ : Fin (p + q) → ℚ) (c : ChamberParam p q) :
    Finset (Fin (p + q)) :=
  Finset.univ.filter (fun k => w₀ k ∈ Finset.image c.uBlock Finset.univ)

private noncomputable def splitPerm {p q : ℕ} (I : Finset (Fin (p + q))) (hI : I.card = p) :
    Equiv.Perm (Fin (p + q)) := by
  refine Equiv.ofBijective
    (Fin.append (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin (compl_card_eq hI))) ?_
  rw [← Finite.injective_iff_bijective, Fin.append_injective_iff]
  refine ⟨(I.orderEmbOfFin hI).injective, (Iᶜ.orderEmbOfFin (compl_card_eq hI)).injective, ?_⟩
  intro i r heq
  have hmem₁ : I.orderEmbOfFin hI i ∈ I := Finset.orderEmbOfFin_mem I hI i
  have hmem₂ : Iᶜ.orderEmbOfFin (compl_card_eq hI) r ∈ Iᶜ :=
    Finset.orderEmbOfFin_mem Iᶜ (compl_card_eq hI) r
  rw [← heq] at hmem₂
  exact (Finset.mem_compl.mp hmem₂) hmem₁

private theorem splitPerm_castAdd {p q : ℕ} (I : Finset (Fin (p + q))) (hI : I.card = p)
    (i : Fin p) : splitPerm I hI (Fin.castAdd q i) = I.orderEmbOfFin hI i :=
  Fin.append_left (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin (compl_card_eq hI)) i

private theorem splitPerm_natAdd {p q : ℕ} (I : Finset (Fin (p + q))) (hI : I.card = p)
    (r : Fin q) : splitPerm I hI (Fin.natAdd p r) = Iᶜ.orderEmbOfFin (compl_card_eq hI) r :=
  Fin.append_right (I.orderEmbOfFin hI) (Iᶜ.orderEmbOfFin (compl_card_eq hI)) r

private theorem fullWeight_chamberOfSubset {p q : ℕ} (w₀ : Fin (p + q) → ℚ)
    (I : Finset (Fin (p + q))) (hI : I.card = p) :
    fullWeight (chamberOfSubset w₀ I hI) = w₀ ∘ splitPerm I hI := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun r => ?_) x
  · simp [chamberOfSubset, splitPerm_castAdd]
  · simp [chamberOfSubset, splitPerm_natAdd]

/-- Every `p`-element subset `I ⊆ Fin (p + q)` produces a genuine member of `Π_disc(w₀)`. -/
theorem isPacketMember_chamberOfSubset {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) (I : Finset (Fin (p + q))) (hI : I.card = p) :
    IsPacketMember w₀ (chamberOfSubset w₀ I hI) :=
  ⟨⟨hw₀.comp_strictMono (I.orderEmbOfFin hI).strictMono,
    hw₀.comp_strictMono (Iᶜ.orderEmbOfFin (compl_card_eq hI)).strictMono⟩,
    ⟨splitPerm I hI, fullWeight_chamberOfSubset w₀ I hI⟩⟩

private theorem subsetOfChamber_eq_image_perm {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) {c : ChamberParam p q} {σ : Equiv.Perm (Fin (p + q))}
    (hσ : fullWeight c = w₀ ∘ σ) :
    subsetOfChamber w₀ c = Finset.image (fun i : Fin p => σ (Fin.castAdd q i)) Finset.univ := by
  ext k
  simp only [subsetOfChamber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    have hf := congr_fun hσ (Fin.castAdd q i)
    rw [fullWeight_castAdd] at hf
    exact ⟨i, hw₀.injective (hf.symm.trans hi)⟩
  · rintro ⟨i, rfl⟩
    have hf := congr_fun hσ (Fin.castAdd q i)
    rw [fullWeight_castAdd] at hf
    exact ⟨i, hf⟩

/-- For every `c ∈ Π_disc(w₀)`, `subsetOfChamber w₀ c` has cardinality `p`. -/
theorem card_subsetOfChamber {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) {c : ChamberParam p q} (hc : IsPacketMember w₀ c) :
    (subsetOfChamber w₀ c).card = p := by
  rcases hc.2 with ⟨σ, hσ⟩
  have hinj : Function.Injective (fun i : Fin p => σ (Fin.castAdd q i)) :=
    σ.injective.comp (Fin.castAdd_injective p q)
  rw [subsetOfChamber_eq_image_perm hw₀ hσ, Finset.card_image_of_injective Finset.univ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- Left inverse law: `subsetOfChamber` recovers `I` from `chamberOfSubset w₀ I hI`. -/
theorem subsetOfChamber_chamberOfSubset {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) (I : Finset (Fin (p + q))) (hI : I.card = p) :
    subsetOfChamber w₀ (chamberOfSubset w₀ I hI) = I := by
  rw [subsetOfChamber_eq_image_perm hw₀ (fullWeight_chamberOfSubset w₀ I hI)]
  have hfun : (fun i : Fin p => splitPerm I hI (Fin.castAdd q i)) = I.orderEmbOfFin hI :=
    funext (splitPerm_castAdd I hI)
  rw [hfun]
  exact Finset.image_orderEmbOfFin_univ I hI

private theorem castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (r : Fin q) :
    (Fin.castAdd q i : Fin (p + q)) ≠ Fin.natAdd p r := by
  intro heq
  have hval := congr_arg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

/-- Right inverse law: `chamberOfSubset` reconstructs every `c ∈ Π_disc(w₀)` from its subset. -/
theorem chamberOfSubset_subsetOfChamber {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) {c : ChamberParam p q} (hc : IsPacketMember w₀ c) :
    chamberOfSubset w₀ (subsetOfChamber w₀ c) (card_subsetOfChamber hw₀ hc) = c := by
  rcases hc with ⟨⟨hu, hv⟩, ⟨σ, hσ⟩⟩
  set I := subsetOfChamber w₀ c
  have hI : I.card = p := card_subsetOfChamber hw₀ ⟨⟨hu, hv⟩, ⟨σ, hσ⟩⟩
  have hI_eq : I = Finset.image (fun i : Fin p => σ (Fin.castAdd q i)) Finset.univ :=
    subsetOfChamber_eq_image_perm hw₀ hσ
  have hu_eq : ∀ i : Fin p, c.uBlock i = w₀ (σ (Fin.castAdd q i)) := by
    intro i
    have hf := congr_fun hσ (Fin.castAdd q i)
    rwa [fullWeight_castAdd] at hf
  have hv_eq : ∀ r : Fin q, c.vBlock r = w₀ (σ (Fin.natAdd p r)) := by
    intro r
    have hf := congr_fun hσ (Fin.natAdd p r)
    rwa [fullWeight_natAdd] at hf
  have hmono_u : StrictMono (fun i : Fin p => σ (Fin.castAdd q i)) := fun i j hij => by
    have hlt : c.uBlock j < c.uBlock i := hu hij
    rw [hu_eq i, hu_eq j] at hlt
    exact (hw₀.lt_iff_gt).mp hlt
  have hmem_u : ∀ i : Fin p, σ (Fin.castAdd q i) ∈ I := fun i => by
    rw [hI_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hemb_u := Finset.orderEmbOfFin_unique hI hmem_u hmono_u
  have hmono_v : StrictMono (fun r : Fin q => σ (Fin.natAdd p r)) := fun r s hrs => by
    have hlt : c.vBlock s < c.vBlock r := hv hrs
    rw [hv_eq r, hv_eq s] at hlt
    exact (hw₀.lt_iff_gt).mp hlt
  have hmem_v : ∀ r : Fin q, σ (Fin.natAdd p r) ∈ Iᶜ := by
    intro r
    rw [Finset.mem_compl, hI_eq, Finset.mem_image]
    rintro ⟨i, _, hcoll⟩
    exact castAdd_ne_natAdd i r (σ.injective hcoll)
  have hemb_v := Finset.orderEmbOfFin_unique (compl_card_eq hI) hmem_v hmono_v
  apply chamberParam_ext
  · funext i
    simp only [chamberOfSubset]
    rw [← congr_fun hemb_u i, ← hu_eq i]
  · funext r
    simp only [chamberOfSubset]
    rw [← congr_fun hemb_v r, ← hv_eq r]

/-- Atiyah-Schmid / Harish-Chandra chamber bijection between `DiscretePacket p q w₀` and
`p`-element subsets `{I : Finset (Fin (p + q)) // I.card = p}`. -/
def packetSubsetEquiv (p q : ℕ) {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) :
    DiscretePacket p q w₀ ≃ {I : Finset (Fin (p + q)) // I.card = p} where
  toFun c := ⟨subsetOfChamber w₀ c.1, card_subsetOfChamber hw₀ c.2⟩
  invFun I := ⟨chamberOfSubset w₀ I.1 I.2, isPacketMember_chamberOfSubset hw₀ I.1 I.2⟩
  left_inv c := Subtype.ext (chamberOfSubset_subsetOfChamber hw₀ c.2)
  right_inv I := Subtype.ext (subsetOfChamber_chamberOfSubset hw₀ I.1 I.2)

/-- Explicit bijection between `DiscretePacket p q w₀` and
`Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))`. -/
def packetPowersetEquiv (p q : ℕ) {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) :
    DiscretePacket p q w₀ ≃
      ↥(Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))) where
  toFun c :=
    ⟨subsetOfChamber w₀ c.1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_subsetOfChamber hw₀ c.2⟩⟩
  invFun I :=
    ⟨chamberOfSubset w₀ I.1 (Finset.mem_powersetCard.mp I.2).2,
      isPacketMember_chamberOfSubset hw₀ I.1 (Finset.mem_powersetCard.mp I.2).2⟩
  left_inv c := Subtype.ext (chamberOfSubset_subsetOfChamber hw₀ c.2)
  right_inv I :=
    Subtype.ext (subsetOfChamber_chamberOfSubset hw₀ I.1 (Finset.mem_powersetCard.mp I.2).2)

/-- Compatibility of `packetPowersetEquiv` and `packetSubsetEquiv` on underlying subsets. -/
@[scoped simp]
theorem packetPowersetEquiv_coe (p q : ℕ) {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) (c : DiscretePacket p q w₀) :
    ((packetPowersetEquiv p q hw₀ c :
      ↥(Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))))).1) =
      (packetSubsetEquiv p q hw₀ c).1 := rfl

/-- Explicit `Finset` of all `W_K`-dominant chamber parameters in the `L`-packet `Π_disc(w₀)`,
constructed by imaging `Finset.powersetCard p Finset.univ` under `chamberOfSubset`. -/
def packetFinset (p q : ℕ) (w₀ : Fin (p + q) → ℚ) : Finset (ChamberParam p q) :=
  (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).attach.image
    (fun I => chamberOfSubset w₀ I.1 (Finset.mem_powersetCard.mp I.2).2)

/-- Characterization of membership in `packetFinset p q w₀` for strictly decreasing `w₀`. -/
theorem mem_packetFinset_iff {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) (c : ChamberParam p q) :
    c ∈ packetFinset p q w₀ ↔ IsPacketMember w₀ c := by
  simp only [packetFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact isPacketMember_chamberOfSubset hw₀ I (Finset.mem_powersetCard.mp hI).2
  · intro hc
    refine ⟨subsetOfChamber w₀ c, ?_, chamberOfSubset_subsetOfChamber hw₀ hc⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_subsetOfChamber hw₀ hc⟩

/-- Exact binomial cardinality `(p + q).choose p` of the discrete series `L`-packet `Π_disc(w₀)`
for every `p, q : ℕ` and every strictly decreasing Harish-Chandra tuple `w₀`. -/
theorem card_packetFinset (p q : ℕ) {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) :
    (packetFinset p q w₀).card = (p + q).choose p := by
  unfold packetFinset
  have hinj : Function.Injective
      (fun I : {S // S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))} =>
        chamberOfSubset w₀ I.1 (Finset.mem_powersetCard.mp I.2).2) := by
    intro I J hIJ
    apply Subtype.ext
    have hsub := congr_arg (subsetOfChamber w₀) hIJ
    rwa [subsetOfChamber_chamberOfSubset hw₀ I.1 (Finset.mem_powersetCard.mp I.2).2,
      subsetOfChamber_chamberOfSubset hw₀ J.1 (Finset.mem_powersetCard.mp J.2).2] at hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact `Fintype.card` of `DiscretePacket p q w₀` via `packetPowersetEquiv`. -/
theorem card_powerset_packet (p q : ℕ) {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) :
    Fintype.card ↥(Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))) =
      (p + q).choose p ∧
      Nonempty (DiscretePacket p q w₀ ≃
        ↥(Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))))) := by
  refine ⟨?_, ⟨packetPowersetEquiv p q hw₀⟩⟩
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Section 3: Chamber Positive Roots, Noncompact Signature, and Blattner Minimal `K`-Types -/

/-- Standard positive root index pairs `{(i, j) ∈ Fin n × Fin n | i < j}` of `GL_n(ℂ)`. -/
def stdPosRoots (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- Positive root system `{(σ i, σ j) | i < j}` transported by a Weyl permutation `σ ∈ S_n`. -/
def permPosRoots {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (stdPosRoots n).map
    ⟨fun ij => (σ ij.1, σ ij.2), fun _ _ hxy =>
      Prod.ext (σ.injective (Prod.mk.inj hxy).1) (σ.injective (Prod.mk.inj hxy).2)⟩

/-- Canonical Borel positive root system `Δ⁺(c)` of a chamber `c`, obtained by transporting
`stdPosRoots (p + q)` along `Tuple.sortDesc (fullWeight c)`. -/
def chamberBorelRoots {p q : ℕ} (c : ChamberParam p q) :
    Finset (Fin (p + q) × Fin (p + q)) :=
  permPosRoots (Tuple.sortDesc (fullWeight c))

/-- Strict-positivity root filter `{(a, b) | fullWeight c b < fullWeight c a}` on `c`. -/
def chamberPosRoots {p q : ℕ} (c : ChamberParam p q) :
    Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.univ.filter (fun ab => fullWeight c ab.2 < fullWeight c ab.1)

/-- Holomorphic-direction noncompact positive roots `{(i, r) ∈ Fin p × Fin q | v_r < u_i}`. -/
def upperNoncompact {p q : ℕ} (c : ChamberParam p q) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun ir => c.vBlock ir.2 < c.uBlock ir.1)

/-- Anti-holomorphic-direction noncompact positive roots `{(i, r) ∈ Fin p × Fin q | u_i < v_r}`. -/
def lowerNoncompact {p q : ℕ} (c : ChamberParam p q) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun ir => c.uBlock ir.1 < c.vBlock ir.2)

/-- Half-sum `ρ_K` of compact positive roots of `K = U(p) × U(q)`. -/
def compactRho (p q : ℕ) : ChamberParam p q := ⟨weylRhoG p, weylRhoG q⟩

/-- Half-sum `ρ_n(c)` of chamber-positive noncompact roots of `c` in `p_ℂ`. -/
def noncompactRho {p q : ℕ} (c : ChamberParam p q) : ChamberParam p q where
  uBlock i :=
    (((Finset.univ.filter (fun r : Fin q => c.vBlock r < c.uBlock i)).card : ℚ) -
      ((Finset.univ.filter (fun r : Fin q => c.uBlock i < c.vBlock r)).card : ℚ)) / 2
  vBlock r :=
    (((Finset.univ.filter (fun i : Fin p => c.uBlock i < c.vBlock r)).card : ℚ) -
      ((Finset.univ.filter (fun i : Fin p => c.vBlock r < c.uBlock i)).card : ℚ)) / 2

/-- Blattner minimal `K`-type highest weight `μ_Blattner(c) = c + ρ_n(c) - ρ_K`. -/
def blattnerWeight {p q : ℕ} (c : ChamberParam p q) : ChamberParam p q where
  uBlock i := c.uBlock i + (noncompactRho c).uBlock i - (compactRho p q).uBlock i
  vBlock r := c.vBlock r + (noncompactRho c).vBlock r - (compactRho p q).vBlock r

/-- Compact highest-weight dominance (`Antitone` on both `U(p)` and `U(q)` blocks) for a
finite-dimensional `K`-type weight. -/
def IsBlattnerDominant {p q : ℕ} (c : ChamberParam p q) : Prop :=
  Antitone c.uBlock ∧ Antitone c.vBlock

/-- Squared torus norm `∑_i u_i^2 + ∑_r v_r^2` of a split chamber parameter `c`. -/
def chamberNormSq {p q : ℕ} (c : ChamberParam p q) : ℚ :=
  (∑ i : Fin p, (c.uBlock i) ^ 2) + (∑ r : Fin q, (c.vBlock r) ^ 2)

/-- Membership in `stdPosRoots n` is strict index inequality `ij.1 < ij.2`. -/
@[scoped simp]
theorem mem_stdPosRoots_iff {n : ℕ} (ij : Fin n × Fin n) :
    ij ∈ stdPosRoots n ↔ ij.1 < ij.2 := by simp [stdPosRoots]

/-- Cardinality of `permPosRoots σ` equals the cardinality of `stdPosRoots n`. -/
theorem card_permPosRoots {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPosRoots σ).card = (stdPosRoots n).card := Finset.card_map _

/-- When `fullWeight c` is regular, `chamberBorelRoots c` coincides with `chamberPosRoots c`. -/
theorem chamberBorelRoots_eq_posRoots {p q : ℕ} {c : ChamberParam p q}
    (hreg : IsRegularWeight (fullWeight c)) :
    chamberBorelRoots c = chamberPosRoots c := by
  set τ := Tuple.sortDesc (fullWeight c)
  have hstrict : StrictAnti (fullWeight c ∘ τ) := strictAnti_weylSort hreg
  ext ⟨a, b⟩
  simp only [chamberBorelRoots, permPosRoots, Finset.mem_map, mem_stdPosRoots_iff,
    chamberPosRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact hstrict hij
  · intro hlt
    refine ⟨(τ.symm a, τ.symm b), ?_, Prod.ext (τ.apply_symm_apply a) (τ.apply_symm_apply b)⟩
    have hval : (fullWeight c ∘ τ) (τ.symm b) < (fullWeight c ∘ τ) (τ.symm a) := by
      simpa [τ] using hlt
    exact (hstrict.lt_iff_gt).mp hval

private theorem card_lt_add_gt_of_ne {n : ℕ} {f : Fin n → ℚ} {x : ℚ}
    (hne : ∀ k : Fin n, f k ≠ x) :
    (Finset.univ.filter (fun k : Fin n => f k < x)).card +
      (Finset.univ.filter (fun k : Fin n => x < f k)).card = n := by
  set sLt := Finset.univ.filter (fun k : Fin n => f k < x)
  set sGt := Finset.univ.filter (fun k : Fin n => x < f k)
  have hdisj : Disjoint sLt sGt := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact lt_asymm h₁ h₂
  have hunion : sLt ∪ sGt = Finset.univ := by
    ext k
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hne k)
  have hc := (Finset.card_union_of_disjoint hdisj).symm
  rwa [hunion, Finset.card_univ, Fintype.card_fin] at hc

/-- For regular `fullWeight c`, `upperNoncompact c` and `lowerNoncompact c` partition
`Fin p × Fin q`, so their cardinalities `r_+(c) + r_-(c)` sum to `p * q`. -/
theorem noncompact_card_sum {p q : ℕ} {c : ChamberParam p q}
    (hreg : IsRegularWeight (fullWeight c)) :
    Disjoint (upperNoncompact c) (lowerNoncompact c) ∧
      (upperNoncompact c).card + (lowerNoncompact c).card = p * q := by
  have hdisj : Disjoint (upperNoncompact c) (lowerNoncompact c) := by
    rw [Finset.disjoint_left]
    intro ir hup hlow
    simp only [upperNoncompact, lowerNoncompact, Finset.mem_filter, Finset.mem_univ,
      true_and] at hup hlow
    exact lt_asymm hup hlow
  refine ⟨hdisj, ?_⟩
  have hunion : upperNoncompact c ∪ lowerNoncompact c = Finset.univ := by
    ext ⟨i, r⟩
    simp only [Finset.mem_union, upperNoncompact, lowerNoncompact, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hw : c.uBlock i ≠ c.vBlock r := by
      simpa using hreg (Fin.castAdd q i) (Fin.natAdd p r) (castAdd_ne_natAdd i r)
    exact lt_or_gt_of_ne (Ne.symm hw)
  have hcard := (Finset.card_union_of_disjoint hdisj).symm
  rwa [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard

private theorem noncompact_uBlock_regular {p q : ℕ} {c : ChamberParam p q}
    (hreg : IsRegularWeight (fullWeight c)) (i : Fin p) :
    (noncompactRho c).uBlock i =
      (q : ℚ) / 2 - ((Finset.univ.filter (fun r : Fin q => c.uBlock i < c.vBlock r)).card : ℚ) := by
  have hne : ∀ r : Fin q, c.vBlock r ≠ c.uBlock i := fun r =>
    Ne.symm (by simpa using hreg (Fin.castAdd q i) (Fin.natAdd p r) (castAdd_ne_natAdd i r))
  have hsum : ((Finset.univ.filter (fun r : Fin q => c.vBlock r < c.uBlock i)).card : ℚ) +
      ((Finset.univ.filter (fun r : Fin q => c.uBlock i < c.vBlock r)).card : ℚ) = (q : ℚ) := by
    exact_mod_cast card_lt_add_gt_of_ne hne
  unfold noncompactRho
  simp only
  linarith

private theorem noncompact_vBlock_regular {p q : ℕ} {c : ChamberParam p q}
    (hreg : IsRegularWeight (fullWeight c)) (r : Fin q) :
    (noncompactRho c).vBlock r =
      (p : ℚ) / 2 - ((Finset.univ.filter (fun i : Fin p => c.vBlock r < c.uBlock i)).card : ℚ) := by
  have hne : ∀ i : Fin p, c.uBlock i ≠ c.vBlock r := fun i => by
    simpa using hreg (Fin.castAdd q i) (Fin.natAdd p r) (castAdd_ne_natAdd i r)
  have hsum : ((Finset.univ.filter (fun i : Fin p => c.uBlock i < c.vBlock r)).card : ℚ) +
      ((Finset.univ.filter (fun i : Fin p => c.vBlock r < c.uBlock i)).card : ℚ) = (p : ℚ) := by
    exact_mod_cast card_lt_add_gt_of_ne hne
  unfold noncompactRho
  simp only
  linarith

private theorem card_filter_orderEmb_lt {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (x : Fin n) :
    (Finset.univ.filter (fun j : Fin k => S.orderEmbOfFin hS j < x)).card =
      (S.filter (fun y => y < x)).card := by
  apply Finset.card_bij (fun j _ => S.orderEmbOfFin hS j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨Finset.orderEmbOfFin_mem S hS j, hj⟩
  · intro _ _ _ _ heq
    exact (S.orderEmbOfFin hS).injective heq
  · intro y hy
    simp only [Finset.mem_filter] at hy
    have himg : y ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ S hS]
      exact hy.1
    rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy.2⟩, rfl⟩

private theorem card_filter_self_lt {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (i : Fin k) : (S.filter (fun y => y < S.orderEmbOfFin hS i)).card = (i : ℕ) := by
  rw [← card_filter_orderEmb_lt S hS (S.orderEmbOfFin hS i)]
  have hflt : Finset.univ.filter (fun j : Fin k => S.orderEmbOfFin hS j < S.orderEmbOfFin hS i) =
      Finset.Iio i := by
    ext j
    simp [(S.orderEmbOfFin hS).lt_iff_lt]
  rw [hflt, Fin.card_Iio]

private theorem card_Iio_split {n : ℕ} (I : Finset (Fin n)) (x : Fin n) :
    (x : ℕ) = (I.filter (fun y => y < x)).card + (Iᶜ.filter (fun y => y < x)).card := by
  have hdisj : Disjoint (I.filter (fun y => y < x)) (Iᶜ.filter (fun y => y < x)) :=
    Finset.disjoint_filter_filter disjoint_compl_right
  have hunion : I.filter (fun y => y < x) ∪ Iᶜ.filter (fun y => y < x) = Finset.Iio x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
    tauto
  have hcard := Finset.card_union_of_disjoint hdisj
  rwa [hunion, Fin.card_Iio] at hcard

private theorem index_eq_add_greater_u {p q : ℕ} {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀)
    (I : Finset (Fin (p + q))) (hI : I.card = p) (i : Fin p) :
    (I.orderEmbOfFin hI i : ℕ) = (i : ℕ) +
      (Finset.univ.filter (fun r : Fin q =>
        (chamberOfSubset w₀ I hI).uBlock i < (chamberOfSubset w₀ I hI).vBlock r)).card := by
  set x := I.orderEmbOfFin hI i
  have hflt : Finset.univ.filter (fun r : Fin q =>
      (chamberOfSubset w₀ I hI).uBlock i < (chamberOfSubset w₀ I hI).vBlock r) =
      Finset.univ.filter (fun r : Fin q => Iᶜ.orderEmbOfFin (compl_card_eq hI) r < x) := by
    ext r
    simp [chamberOfSubset, hw₀.lt_iff_gt, x]
  rw [hflt, card_filter_orderEmb_lt Iᶜ (compl_card_eq hI) x, ← card_filter_self_lt I hI i]
  exact card_Iio_split I x

private theorem index_eq_add_greater_v {p q : ℕ} {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀)
    (I : Finset (Fin (p + q))) (hI : I.card = p) (r : Fin q) :
    (Iᶜ.orderEmbOfFin (compl_card_eq hI) r : ℕ) =
      (Finset.univ.filter (fun i : Fin p =>
        (chamberOfSubset w₀ I hI).vBlock r < (chamberOfSubset w₀ I hI).uBlock i)).card +
        (r : ℕ) := by
  set x := Iᶜ.orderEmbOfFin (compl_card_eq hI) r
  have hflt : Finset.univ.filter (fun i : Fin p =>
      (chamberOfSubset w₀ I hI).vBlock r < (chamberOfSubset w₀ I hI).uBlock i) =
      Finset.univ.filter (fun i : Fin p => I.orderEmbOfFin hI i < x) := by
    ext i
    simp [chamberOfSubset, hw₀.lt_iff_gt, x]
  rw [hflt, card_filter_orderEmb_lt I hI x, ← card_filter_self_lt Iᶜ (compl_card_eq hI) r]
  exact card_Iio_split I x

/-- Chamber Weyl half-sum decomposition `ρ_K + ρ_n(c) = ρ_G ∘ σ_I` on `chamberOfSubset`. -/
theorem rho_sum_chamberOfSubset {p q : ℕ} {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀)
    (I : Finset (Fin (p + q))) (hI : I.card = p) :
    (∀ i : Fin p,
      (compactRho p q).uBlock i + (noncompactRho (chamberOfSubset w₀ I hI)).uBlock i =
        weylRhoG (p + q) (I.orderEmbOfFin hI i)) ∧
    (∀ r : Fin q,
      (compactRho p q).vBlock r + (noncompactRho (chamberOfSubset w₀ I hI)).vBlock r =
        weylRhoG (p + q) (Iᶜ.orderEmbOfFin (compl_card_eq hI) r)) := by
  set c := chamberOfSubset w₀ I hI
  have hreg : IsRegularWeight (fullWeight c) :=
    isRegularWeight_of_orbit (isPacketMember_chamberOfSubset hw₀ I hI).2
      (isRegularWeight_of_strictAnti hw₀)
  constructor
  · intro i
    set a := (Finset.univ.filter (fun r : Fin q => c.uBlock i < c.vBlock r)).card
    have hidx : ((I.orderEmbOfFin hI i : ℕ) : ℚ) = ((i : ℕ) : ℚ) + (a : ℚ) := by
      exact_mod_cast index_eq_add_greater_u hw₀ I hI i
    simp only [compactRho, weylRhoG_apply, noncompact_uBlock_regular hreg i]
    push_cast
    linarith
  · intro r
    set d := (Finset.univ.filter (fun i : Fin p => c.vBlock r < c.uBlock i)).card
    have hidx : ((Iᶜ.orderEmbOfFin (compl_card_eq hI) r : ℕ) : ℚ) =
        (d : ℚ) + ((r : ℕ) : ℚ) := by exact_mod_cast index_eq_add_greater_v hw₀ I hI r
    simp only [compactRho, weylRhoG_apply, noncompact_vBlock_regular hreg r]
    push_cast
    linarith

/-- Exact closed-form formulas for `blattnerWeight` on `chamberOfSubset w₀ I hI`. -/
theorem blattnerWeight_chamberOfSubset {p q : ℕ} {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀)
    (I : Finset (Fin (p + q))) (hI : I.card = p) :
    (∀ i : Fin p,
      (blattnerWeight (chamberOfSubset w₀ I hI)).uBlock i =
        w₀ (I.orderEmbOfFin hI i) - ((I.orderEmbOfFin hI i : ℕ) : ℚ) +
          2 * ((i : ℕ) : ℚ) + ((q : ℚ) - (p : ℚ) + 1) / 2) ∧
    (∀ r : Fin q,
      (blattnerWeight (chamberOfSubset w₀ I hI)).vBlock r =
        w₀ (Iᶜ.orderEmbOfFin (compl_card_eq hI) r) -
          ((Iᶜ.orderEmbOfFin (compl_card_eq hI) r : ℕ) : ℚ) +
          2 * ((r : ℕ) : ℚ) + ((p : ℚ) - (q : ℚ) + 1) / 2) := by
  rcases rho_sum_chamberOfSubset hw₀ I hI with ⟨hu_rho, hv_rho⟩
  constructor
  · intro i
    have hr := hu_rho i
    simp only [blattnerWeight, chamberOfSubset, compactRho, weylRhoG_apply] at hr ⊢
    push_cast at hr
    linarith
  · intro r
    have hr := hv_rho r
    simp only [blattnerWeight, chamberOfSubset, compactRho, weylRhoG_apply] at hr ⊢
    push_cast at hr
    linarith

private theorem strictMono_fin_step {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≤ b) :
    (b : ℚ) - (a : ℚ) ≤ ((f ⟨b, hb⟩ : ℕ) : ℚ) - ((f ⟨a, ha⟩ : ℕ) : ℚ) := by
  have hanti : StrictAnti (fun i : Fin k => -((f i : ℕ) : ℤ)) := fun i j hij => by
    have hlt : (f i : ℕ) < (f j : ℕ) := hf hij
    simp only
    omega
  have hint := strictAnti_int_step hanti ha hb hab
  have hrat : ((((b : ℤ) - (a : ℤ)) : ℤ) : ℚ) ≤
      (((-((f ⟨a, ha⟩ : ℕ) : ℤ)) - (-((f ⟨b, hb⟩ : ℕ) : ℤ)) : ℤ) : ℚ) := by
    exact_mod_cast hint
  push_cast at hrat
  linarith

/-- Whenever `w₀` is strictly decreasing with integral-or-larger gaps (`IsIntegralGap w₀`),
the Blattner minimal `K`-type `blattnerWeight c` is `K`-dominant (`IsBlattnerDominant`) for
every discrete-series chamber `c ∈ Π_disc(w₀)`. -/
theorem isBlattnerDominant_of_gap {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) (hgap : IsIntegralGap w₀)
    {c : ChamberParam p q} (hc : IsPacketMember w₀ c) :
    IsBlattnerDominant (blattnerWeight c) := by
  set I := subsetOfChamber w₀ c
  have hI : I.card = p := card_subsetOfChamber hw₀ hc
  rw [← chamberOfSubset_subsetOfChamber hw₀ hc]
  rcases blattnerWeight_chamberOfSubset hw₀ I hI with ⟨hu_form, hv_form⟩
  constructor
  · intro i j hij
    rw [hu_form i, hu_form j]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hg := hgap (I.orderEmbOfFin hI i) (I.orderEmbOfFin hI j)
        ((I.orderEmbOfFin hI).strictMono hlt)
      have hstep := strictMono_fin_step (I.orderEmbOfFin hI).strictMono i.isLt j.isLt hij
      linarith
  · intro r s hrs
    rw [hv_form r, hv_form s]
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · set embV := Iᶜ.orderEmbOfFin (compl_card_eq hI)
      have hg := hgap (embV r) (embV s) (embV.strictMono hlt)
      have hstep := strictMono_fin_step embV.strictMono r.isLt s.isLt hrs
      linarith

/-- Corollary for dominant integer shifts `m`: every member of `Π_disc(shiftedParam (p + q) m)`
has a `K`-dominant Blattner minimal `K`-type with exact integer coordinates. -/
theorem isBlattnerDominant_shiftedParam {p q : ℕ} {m : Fin (p + q) → ℤ}
    (hm : IsDominantShift m) {c : ChamberParam p q}
    (hc : IsPacketMember (shiftedParam (p + q) m) c) :
    IsBlattnerDominant (blattnerWeight c) :=
  isBlattnerDominant_of_gap (strictAnti_shiftedParam hm) (isIntegralGap_shiftedParam hm) hc

private theorem chamberOfSubset_congr {p q : ℕ} (w₀ : Fin (p + q) → ℚ)
    {I₁ I₂ : Finset (Fin (p + q))} (h₁ : I₁.card = p) (h₂ : I₂.card = p) (heq : I₁ = I₂) :
    chamberOfSubset w₀ I₁ h₁ = chamberOfSubset w₀ I₂ h₂ := by
  subst heq
  rfl

/-- Injectivity of the Blattner minimal `K`-type map across the entire discrete series packet
`Π_disc(w₀)`: distinct chambers in `Π_disc(w₀)` have distinct Blattner minimal `K`-types. -/
theorem blattnerWeight_injective_on_packet {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    (hw₀ : StrictAnti w₀) {c₁ c₂ : ChamberParam p q}
    (hc₁ : IsPacketMember w₀ c₁) (hc₂ : IsPacketMember w₀ c₂)
    (hbl : blattnerWeight c₁ = blattnerWeight c₂) :
    c₁ = c₂ := by
  set I₁ := subsetOfChamber w₀ c₁
  set I₂ := subsetOfChamber w₀ c₂
  have hI₁ : I₁.card = p := card_subsetOfChamber hw₀ hc₁
  have hI₂ : I₂.card = p := card_subsetOfChamber hw₀ hc₂
  have hc₁_eq : chamberOfSubset w₀ I₁ hI₁ = c₁ := chamberOfSubset_subsetOfChamber hw₀ hc₁
  have hc₂_eq : chamberOfSubset w₀ I₂ hI₂ = c₂ := chamberOfSubset_subsetOfChamber hw₀ hc₂
  have hshift_anti : StrictAnti (fun k : Fin (p + q) => w₀ k - ((k : ℕ) : ℚ)) := fun a b hab => by
    have hw : w₀ b < w₀ a := hw₀ hab
    have hk : ((a : ℕ) : ℚ) < ((b : ℕ) : ℚ) := by exact_mod_cast hab
    linarith
  have hemb_eq : I₁.orderEmbOfFin hI₁ = I₂.orderEmbOfFin hI₂ := by
    ext i
    have hbu := congr_fun (congr_arg ChamberParam.uBlock hbl) i
    rw [← hc₁_eq, ← hc₂_eq, (blattnerWeight_chamberOfSubset hw₀ I₁ hI₁).1 i,
      (blattnerWeight_chamberOfSubset hw₀ I₂ hI₂).1 i] at hbu
    have hval : w₀ (I₁.orderEmbOfFin hI₁ i) - ((I₁.orderEmbOfFin hI₁ i : ℕ) : ℚ) =
        w₀ (I₂.orderEmbOfFin hI₂ i) - ((I₂.orderEmbOfFin hI₂ i : ℕ) : ℚ) := by linarith
    exact congr_arg Fin.val (hshift_anti.injective hval)
  have hsub_eq : I₁ = I₂ := by
    rw [← Finset.image_orderEmbOfFin_univ I₁ hI₁, ← Finset.image_orderEmbOfFin_univ I₂ hI₂,
      hemb_eq]
  exact hc₁_eq.symm.trans ((chamberOfSubset_congr w₀ hI₁ hI₂ hsub_eq).trans hc₂_eq)

/-- Decomposition of `chamberNormSq c` as `tupleNormSq (fullWeight c)`. -/
@[scoped simp]
theorem chamberNormSq_eq_tupleNormSq {p q : ℕ} (c : ChamberParam p q) :
    chamberNormSq c = tupleNormSq (fullWeight c) := by
  unfold chamberNormSq tupleNormSq
  rw [Fin.sum_univ_add]
  simp

/-- Squared-norm invariance across `Π_disc(w₀)`: every chamber `c ∈ Π_disc(w₀)` has
`chamberNormSq c = tupleNormSq w₀`. -/
theorem chamberNormSq_packet_const {p q : ℕ} {w₀ : Fin (p + q) → ℚ}
    {c : ChamberParam p q} (hc : IsPacketMember w₀ c) :
    chamberNormSq c = tupleNormSq w₀ := by
  rw [chamberNormSq_eq_tupleNormSq]
  exact tupleNormSq_eq_of_orbit hc.2

/-! ### Section 4: Harish-Chandra Formal Degrees, Weyl Ratio, and Singular Vanishing -/

/-- Unsigned Weyl root-pairing product `∏_{i < j} |w_i - w_j|` over `stdPosRoots n`. -/
def weylAbsProd {n : ℕ} (w : Fin n → ℚ) : ℚ := ∏ ij ∈ stdPosRoots n, |w ij.1 - w ij.2|

/-- Signed Weyl numerator `∏_{i < j} (w_i - w_j)` over `stdPosRoots n`. -/
def weylNumerator {n : ℕ} (w : Fin n → ℚ) : ℚ := ∏ ij ∈ stdPosRoots n, (w ij.1 - w ij.2)

/-- Rational Harish-Chandra formal degree `cHaar * ∏_{α ∈ Δ⁺(c)} |⟨c, α⟩|` of the discrete series
representation attached to chamber parameter `c` under Haar normalization `cHaar`. -/
def formalDegree {p q : ℕ} (cHaar : ℚ) (c : ChamberParam p q) : ℚ :=
  cHaar * ∏ α ∈ chamberBorelRoots c, |fullWeight c α.1 - fullWeight c α.2|

/-- Real-valued Harish-Chandra formal degree `cHaar * ∏_{α ∈ Δ⁺(c)} |⟨c, α⟩|` over `ℝ`. -/
def formalDegreeReal {p q : ℕ} (cHaar : ℝ) (c : ChamberParam p q) : ℝ :=
  cHaar * ∏ α ∈ chamberBorelRoots c, |(fullWeight c α.1 : ℝ) - (fullWeight c α.2 : ℝ)|

private theorem min_lt_max_of_ne {n : ℕ} {x y : Fin n} (hne : x ≠ y) :
    min x y < max x y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact hlt
  · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    exact hgt

private theorem min_max_perm_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a < b) :
    min (σ (min (σ.symm a) (σ.symm b))) (σ (max (σ.symm a) (σ.symm b))) = a ∧
      max (σ (min (σ.symm a) (σ.symm b))) (σ (max (σ.symm a) (σ.symm b))) = b := by
  rcases le_total (σ.symm a) (σ.symm b) with hle | hge
  · rw [min_eq_left hle, max_eq_right hle, σ.apply_symm_apply, σ.apply_symm_apply]
    exact ⟨min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)⟩
  · rw [min_eq_right hge, max_eq_left hge, σ.apply_symm_apply, σ.apply_symm_apply]
    exact ⟨min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)⟩

private theorem perm_pair_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hmin : min (σ i₁) (σ j₁) = min (σ i₂) (σ j₂))
    (hmax : max (σ i₁) (σ j₁) = max (σ i₂) (σ j₂)) : (i₁, j₁) = (i₂, j₂) := by
  have hpair : (σ i₁ = σ i₂ ∧ σ j₁ = σ j₂) ∨ (σ i₁ = σ j₂ ∧ σ j₁ = σ i₂) := by
    rcases le_total (σ i₁) (σ j₁) with hle₁ | hge₁
    · rcases le_total (σ i₂) (σ j₂) with hle₂ | hge₂
      · exact Or.inl ⟨by simpa [hle₁, hle₂] using hmin, by simpa [hle₁, hle₂] using hmax⟩
      · exact Or.inr ⟨by simpa [hle₁, hge₂] using hmin, by simpa [hle₁, hge₂] using hmax⟩
    · rcases le_total (σ i₂) (σ j₂) with hle₂ | hge₂
      · exact Or.inr ⟨by simpa [hge₁, hle₂] using hmax, by simpa [hge₁, hle₂] using hmin⟩
      · exact Or.inl ⟨by simpa [hge₁, hge₂] using hmax, by simpa [hge₁, hge₂] using hmin⟩
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Prod.ext (σ.injective ha) (σ.injective hb)
  · have hi : i₁ = j₂ := σ.injective ha
    have hj : j₁ = i₂ := σ.injective hb
    subst hi hj
    exact False.elim (lt_asymm h₁ h₂)

/-- Permutation invariance of the unsigned Weyl product `weylAbsProd`. -/
theorem weylAbsProd_comp_perm {n : ℕ} (w : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    weylAbsProd (w ∘ σ) = weylAbsProd w := by
  unfold weylAbsProd
  apply Finset.prod_bij (fun ij _ => (min (σ ij.1) (σ ij.2), max (σ ij.1) (σ ij.2)))
  · intro ⟨i, j⟩ hij
    exact (mem_stdPosRoots_iff _).mpr (min_lt_max_of_ne (σ.injective.ne (ne_of_lt
      ((mem_stdPosRoots_iff _).mp hij))))
  · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    exact perm_pair_inj σ ((mem_stdPosRoots_iff _).mp h₁) ((mem_stdPosRoots_iff _).mp h₂)
      (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
  · intro ⟨a, b⟩ hab
    have hab' := (mem_stdPosRoots_iff _).mp hab
    refine ⟨(min (σ.symm a) (σ.symm b), max (σ.symm a) (σ.symm b)),
      (mem_stdPosRoots_iff _).mpr (min_lt_max_of_ne (σ.symm.injective.ne (ne_of_lt hab'))), ?_⟩
    exact Prod.ext (min_max_perm_pair σ hab').1 (min_max_perm_pair σ hab').2
  · intro ⟨i, j⟩ _
    simp only [Function.comp_apply]
    rcases le_total (σ i) (σ j) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge, abs_sub_comm]

/-- Product of `|w_a - w_b|` over `permPosRoots σ` equals `weylAbsProd w`. -/
theorem prod_permPosRoots_abs {n : ℕ} (w : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    (∏ α ∈ permPosRoots σ, |w α.1 - w α.2|) = weylAbsProd w := by
  unfold permPosRoots
  rw [Finset.prod_map]
  exact weylAbsProd_comp_perm w σ

/-- Reduction of `formalDegree cHaar c` to `cHaar * weylAbsProd (fullWeight c)`. -/
@[scoped simp]
theorem formalDegree_eq_weylAbsProd {p q : ℕ} (cHaar : ℚ) (c : ChamberParam p q) :
    formalDegree cHaar c = cHaar * weylAbsProd (fullWeight c) :=
  congr_arg (cHaar * ·) (prod_permPosRoots_abs (fullWeight c) (Tuple.sortDesc (fullWeight c)))

private theorem ratCast_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∏ x ∈ s, f x : ℚ) : ℝ) = ∏ x ∈ s, (f x : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [Finset.prod_cons, Finset.prod_cons, Rat.cast_mul, ih]

/-- Real formal degree equals `cHaar * (weylAbsProd (fullWeight c) : ℝ)` for every `cHaar : ℝ`. -/
theorem formalDegreeReal_eq_weylAbsProd {p q : ℕ} (cHaar : ℝ) (c : ChamberParam p q) :
    formalDegreeReal cHaar c = cHaar * (weylAbsProd (fullWeight c) : ℝ) := by
  unfold formalDegreeReal chamberBorelRoots
  rw [← prod_permPosRoots_abs (fullWeight c) (Tuple.sortDesc (fullWeight c)), ratCast_prod]
  congr 1
  refine Finset.prod_congr rfl (fun α _ => ?_)
  rw [Rat.cast_abs, Rat.cast_sub]

/-- Compatibility of `formalDegreeReal` with rational casts `(cHaar : ℝ)`. -/
@[scoped simp]
theorem formalDegreeReal_ratCast {p q : ℕ} (cHaar : ℚ) (c : ChamberParam p q) :
    formalDegreeReal (cHaar : ℝ) c = (formalDegree cHaar c : ℝ) := by
  rw [formalDegreeReal_eq_weylAbsProd, formalDegree_eq_weylAbsProd, Rat.cast_mul]

/-- On any strictly decreasing parameter `w₀`, `weylAbsProd w₀` equals `weylNumerator w₀` and is
strictly positive. -/
theorem weylAbsProd_eq_numerator_pos {n : ℕ} {w₀ : Fin n → ℚ} (hw₀ : StrictAnti w₀) :
    weylAbsProd w₀ = weylNumerator w₀ ∧ 0 < weylNumerator w₀ := by
  refine ⟨Finset.prod_congr rfl (fun ⟨i, j⟩ hij => ?_), Finset.prod_pos (fun ⟨i, j⟩ hij => ?_)⟩
  · exact abs_of_pos (sub_pos.mpr (hw₀ ((mem_stdPosRoots_iff (i, j)).mp hij)))
  · exact sub_pos.mpr (hw₀ ((mem_stdPosRoots_iff (i, j)).mp hij))

/-- Exact constancy of the Harish-Chandra formal degree across `Π_disc(w₀)`. -/
theorem formalDegree_packet_const {p q : ℕ} (cHaar : ℚ) {w₀ : Fin (p + q) → ℚ}
    {c₁ c₂ : ChamberParam p q} (hc₁ : IsPacketMember w₀ c₁) (hc₂ : IsPacketMember w₀ c₂) :
    formalDegree cHaar c₁ = cHaar * weylAbsProd w₀ ∧
      formalDegree cHaar c₁ = formalDegree cHaar c₂ := by
  rcases hc₁.2 with ⟨σ₁, hσ₁⟩
  rcases hc₂.2 with ⟨σ₂, hσ₂⟩
  have hf₁ : formalDegree cHaar c₁ = cHaar * weylAbsProd w₀ := by
    rw [formalDegree_eq_weylAbsProd, hσ₁, weylAbsProd_comp_perm]
  have hf₂ : formalDegree cHaar c₂ = cHaar * weylAbsProd w₀ := by
    rw [formalDegree_eq_weylAbsProd, hσ₂, weylAbsProd_comp_perm]
  exact ⟨hf₁, hf₁.trans hf₂.symm⟩

/-- Strict positivity `0 < formalDegree cHaar c` for `0 < cHaar` and regular `fullWeight c`. -/
theorem formalDegree_pos {p q : ℕ} {cHaar : ℚ} (hcHaar : 0 < cHaar)
    {c : ChamberParam p q} (hreg : IsRegularWeight (fullWeight c)) :
    0 < formalDegree cHaar c := by
  rw [formalDegree_eq_weylAbsProd]
  exact mul_pos hcHaar (Finset.prod_pos (fun ⟨i, j⟩ hij =>
    abs_pos.mpr (sub_ne_zero.mpr (hreg i j (ne_of_lt ((mem_stdPosRoots_iff (i, j)).mp hij))))))

/-- Strict positivity and packet constancy for the real-valued formal degree `formalDegreeReal`. -/
theorem formalDegreeReal_pos_and_const {p q : ℕ} {cHaar : ℝ} (hcHaar : 0 < cHaar)
    {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) {c₁ c₂ : ChamberParam p q}
    (hc₁ : IsPacketMember w₀ c₁) (hc₂ : IsPacketMember w₀ c₂) :
    0 < formalDegreeReal cHaar c₁ ∧ formalDegreeReal cHaar c₁ = formalDegreeReal cHaar c₂ := by
  rcases hc₁.2 with ⟨σ₁, hσ₁⟩
  rcases hc₂.2 with ⟨σ₂, hσ₂⟩
  have hf₁ : formalDegreeReal cHaar c₁ = cHaar * (weylAbsProd w₀ : ℝ) := by
    rw [formalDegreeReal_eq_weylAbsProd, hσ₁, weylAbsProd_comp_perm]
  have hf₂ : formalDegreeReal cHaar c₂ = cHaar * (weylAbsProd w₀ : ℝ) := by
    rw [formalDegreeReal_eq_weylAbsProd, hσ₂, weylAbsProd_comp_perm]
  refine ⟨?_, hf₁.trans hf₂.symm⟩
  rw [hf₁, (weylAbsProd_eq_numerator_pos hw₀).1]
  have hreal_pos : (0 : ℝ) < (weylNumerator w₀ : ℝ) := by
    exact_mod_cast (weylAbsProd_eq_numerator_pos hw₀).2
  exact mul_pos hcHaar hreal_pos

/-- Harish-Chandra / Knapp Theorem 12.21 Weyl dimension ratio identity. -/
theorem formalDegree_weyl_ratio {p q : ℕ} {cHaar : ℚ} (hcHaar : 0 < cHaar)
    {w₀ : Fin (p + q) → ℚ} (hw₀ : StrictAnti w₀) {c c₀ : ChamberParam p q}
    (hc : IsPacketMember w₀ c) (hc₀ : IsPacketMember (weylRhoG (p + q)) c₀) :
    formalDegree cHaar c₀ ≠ 0 ∧
      formalDegree cHaar c / formalDegree cHaar c₀ =
        ∏ ij ∈ stdPosRoots (p + q),
          (w₀ ij.1 - w₀ ij.2) / (weylRhoG (p + q) ij.1 - weylRhoG (p + q) ij.2) := by
  have hpos₀ := formalDegree_pos hcHaar
    (isRegularWeight_of_orbit hc₀.2 (isRegularWeight_weylRhoG (p + q)).1)
  refine ⟨ne_of_gt hpos₀, ?_⟩
  have hf : formalDegree cHaar c = cHaar * weylNumerator w₀ := by
    rw [(formalDegree_packet_const cHaar hc hc).1, (weylAbsProd_eq_numerator_pos hw₀).1]
  have hf₀ : formalDegree cHaar c₀ = cHaar * weylNumerator (weylRhoG (p + q)) := by
    rw [(formalDegree_packet_const cHaar hc₀ hc₀).1,
      (weylAbsProd_eq_numerator_pos (strictAnti_weylRhoG (p + q))).1]
  rw [hf, hf₀, mul_div_mul_left _ _ (ne_of_gt hcHaar)]
  unfold weylNumerator
  rw [Finset.prod_div_distrib]

/-- Singular wall vanishing of `formalDegree` when `fullWeight c a = fullWeight c b`. -/
theorem formalDegree_eq_zero_of_singular {p q : ℕ} (cHaar : ℚ) {c : ChamberParam p q}
    {a b : Fin (p + q)} (hab : a ≠ b) (hsing : fullWeight c a = fullWeight c b) :
    formalDegree cHaar c = 0 ∧ formalDegreeReal (cHaar : ℝ) c = 0 := by
  have hprod_zero : weylAbsProd (fullWeight c) = 0 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Finset.prod_eq_zero ((mem_stdPosRoots_iff (a, b)).mpr hlt) (by simp [hsing])
    · exact Finset.prod_eq_zero ((mem_stdPosRoots_iff (b, a)).mpr hgt) (by simp [hsing])
  have hq : formalDegree cHaar c = 0 := by rw [formalDegree_eq_weylAbsProd, hprod_zero, mul_zero]
  refine ⟨hq, ?_⟩
  rw [formalDegreeReal_ratCast, hq, Rat.cast_zero]

/-! ### Section 5: Concrete Ground Packets and Sharpness Counterexamples on `U(2, 2)` & `U(3, 2)` -/

/-- Dominant integer shift vector `(4, 2, -1, -3)` of rank `4` for `U(2, 2)`. -/
def shiftRankFour : Fin 4 → ℤ := ![4, 2, -1, -3]
/-- Dominant half-integer Harish-Chandra parameter `(11/2, 7/2, 1/2, -3/2)` for `U(2, 2)`. -/
def paramRankFour : Fin 4 → ℚ := shiftedParam 4 shiftRankFour
/-- Dominant integer shift vector `(5, 3, 0, -2, -4)` of rank `5` for `U(3, 2)`. -/
def shiftRankFive : Fin 5 → ℤ := ![5, 3, 0, -2, -4]
/-- Dominant integral Harish-Chandra parameter `(7, 5, 2, 0, -2)` for `U(3, 2)`. -/
def paramRankFive : Fin 5 → ℚ := shiftedParam 5 shiftRankFive
/-- Holomorphic discrete series chamber `((11/2, 7/2), (1/2, -3/2))` of `U(2, 2)`. -/
def holomorphicU22 : ChamberParam 2 2 := ⟨![11 / 2, 7 / 2], ![1 / 2, -3 / 2]⟩
/-- Interlaced discrete series chamber `((11/2, 1/2), (7/2, -3/2))` in `Π_disc(paramRankFour)`. -/
def interlacedU22 : ChamberParam 2 2 := ⟨![11 / 2, 1 / 2], ![7 / 2, -3 / 2]⟩
/-- Balanced non-holomorphic chamber `((7, 2, -2), (5, 0))` in `Π_disc(paramRankFive)`. -/
def interlacedU32 : ChamberParam 3 2 := ⟨![7, 2, -2], ![5, 0]⟩
/-- Singular integer shift `(3, 1, 1, -2)` of rank `4` with repeated middle entry. -/
def singularShift4 : Fin 4 → ℤ := ![3, 1, 1, -2]
/-- `W_K`-dominant singular chamber `((5/2, 1/2), (1/2, -3/2))` on a root wall of `U(2, 2)`. -/
def singularU22 : ChamberParam 2 2 := ⟨![5 / 2, 1 / 2], ![1 / 2, -3 / 2]⟩
/-- Strictly decreasing sub-integral tuple `(1/3, 0, -1/3)` violating `IsIntegralGap`. -/
def subgapParam3 : Fin 3 → ℚ := ![1 / 3, 0, -1 / 3]

private theorem strictAnti_succ_step {n : ℕ} {α : Type*} [Preorder α] {f : Fin (n + 1) → α}
    (hstep : ∀ k : Fin n, f k.succ < f k.castSucc) : StrictAnti f := by
  have hgo : ∀ {a b : ℕ} (ha : a < n + 1) (hb : b < n + 1), a < b → f ⟨b, hb⟩ < f ⟨a, ha⟩ := by
    intro a b
    induction b with
    | zero =>
      intro _ _ hab
      exact False.elim (Nat.not_lt_zero _ hab)
    | succ m ih =>
      intro ha hb hab
      have hadj : f ⟨m + 1, hb⟩ < f ⟨m, Nat.lt_of_succ_lt hb⟩ :=
        hstep ⟨m, Nat.lt_of_succ_lt_succ hb⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact hadj
      · exact lt_trans hadj (ih ha (Nat.lt_of_succ_lt hb) hlt)
  exact fun i j hij => hgo i.isLt j.isLt hij

private theorem strictAnti_pair {a b : ℚ} (h : b < a) : StrictAnti ![a, b] := by
  apply strictAnti_succ_step
  intro k
  fin_cases k
  exact h

private theorem strictAnti_triple {a b c : ℚ} (h₁ : b < a) (h₂ : c < b) :
    StrictAnti ![a, b, c] := by
  apply strictAnti_succ_step
  intro k
  fin_cases k
  · exact h₁
  · exact h₂

private theorem fullWeight_eq_of_blocks {p q : ℕ} {c : ChamberParam p q} {g : Fin (p + q) → ℚ}
    (hu : ∀ i : Fin p, c.uBlock i = g (Fin.castAdd q i))
    (hv : ∀ r : Fin q, c.vBlock r = g (Fin.natAdd p r)) : fullWeight c = g := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun r => ?_) x
  · rw [fullWeight_castAdd, hu i]
  · rw [fullWeight_natAdd, hv r]

/-- Ground verification of `shiftRankFour`, `paramRankFour`, and the `6`-chamber packet size. -/
theorem paramRankFour_packet_card :
    IsDominantShift shiftRankFour ∧
      IsRegularWeight paramRankFour ∧ (packetFinset 2 2 paramRankFour).card = 6 := by
  have hdom : IsDominantShift shiftRankFour := by
    apply strictAnti_succ_step
    intro k
    fin_cases k
    · decide
    · decide
    · decide
  have hanti : StrictAnti paramRankFour := strictAnti_shiftedParam hdom
  refine ⟨hdom, isRegularWeight_of_strictAnti hanti, ?_⟩
  rw [card_packetFinset 2 2 hanti]
  decide

/-- Ground verification of `shiftRankFive`, `paramRankFive`, and the `10`-chamber packet size. -/
theorem paramRankFive_packet_card :
    IsDominantShift shiftRankFive ∧
      IsIntegralGap paramRankFive ∧ (packetFinset 3 2 paramRankFive).card = 10 := by
  have hdom : IsDominantShift shiftRankFive := by
    apply strictAnti_succ_step
    intro k
    fin_cases k
    · decide
    · decide
    · decide
    · decide
  have hanti : StrictAnti paramRankFive := strictAnti_shiftedParam hdom
  refine ⟨hdom, isIntegralGap_shiftedParam hdom, ?_⟩
  rw [card_packetFinset 3 2 hanti]
  decide

private theorem forall_fin2 {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem forall_fin3 {P : Fin 3 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Ground verification that `holomorphicU22` and `interlacedU22` belong to `Π_disc(paramRankFour)`,
have distinct Blattner minimal `K`-types, and share the exact same formal degree. -/
theorem u22_chambers_separation_and_degree :
    IsPacketMember paramRankFour holomorphicU22 ∧
      IsPacketMember paramRankFour interlacedU22 ∧
      blattnerWeight holomorphicU22 ≠ blattnerWeight interlacedU22 ∧
      formalDegree 1 holomorphicU22 = formalDegree 1 interlacedU22 := by
  have hanti4 : StrictAnti paramRankFour := strictAnti_shiftedParam paramRankFour_packet_card.1
  have hmem_hol : IsPacketMember paramRankFour holomorphicU22 := by
    refine ⟨⟨strictAnti_pair (by norm_num), strictAnti_pair (by norm_num)⟩,
      ⟨Equiv.refl (Fin 4), fullWeight_eq_of_blocks (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)⟩⟩
    · norm_num [holomorphicU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · norm_num [holomorphicU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · norm_num [holomorphicU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · norm_num [holomorphicU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
  have hmem_int : IsPacketMember paramRankFour interlacedU22 := by
    refine ⟨⟨strictAnti_pair (by norm_num), strictAnti_pair (by norm_num)⟩,
      ⟨Equiv.swap (1 : Fin 4) 2, fullWeight_eq_of_blocks (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)⟩⟩
    · have hsw : Equiv.swap (1 : Fin 4) 2 (Fin.castAdd 2 (0 : Fin 2)) = 0 := by decide
      rw [Function.comp_apply, hsw]
      norm_num [interlacedU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · have hsw : Equiv.swap (1 : Fin 4) 2 (Fin.castAdd 2 (1 : Fin 2)) = 2 := by decide
      rw [Function.comp_apply, hsw]
      norm_num [interlacedU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · have hsw : Equiv.swap (1 : Fin 4) 2 (Fin.natAdd 2 (0 : Fin 2)) = 1 := by decide
      rw [Function.comp_apply, hsw]
      norm_num [interlacedU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
    · have hsw : Equiv.swap (1 : Fin 4) 2 (Fin.natAdd 2 (1 : Fin 2)) = 3 := by decide
      rw [Function.comp_apply, hsw]
      norm_num [interlacedU22, paramRankFour, shiftRankFour, shiftedParam, halfDimShift]
  have hne_ch : holomorphicU22 ≠ interlacedU22 := by
    intro heq
    have hu := congr_fun (Prod.mk.inj (congr_arg (chamberPairEquiv 2 2) heq)).1 1
    norm_num [holomorphicU22, interlacedU22] at hu
  have hne_bl : blattnerWeight holomorphicU22 ≠ blattnerWeight interlacedU22 := fun hbl =>
    hne_ch (blattnerWeight_injective_on_packet hanti4 hmem_hol hmem_int hbl)
  exact ⟨hmem_hol, hmem_int, hne_bl, (formalDegree_packet_const 1 hmem_hol hmem_int).2⟩

/-- Ground verification of `interlacedU32` on `U(3, 2)`: packet membership, Blattner `K`-dominance,
balanced `(3, 3)` noncompact signature, and positive formal degree. -/
theorem interlacedU32_packet_and_signature :
    IsPacketMember paramRankFive interlacedU32 ∧
      IsBlattnerDominant (blattnerWeight interlacedU32) ∧
      (upperNoncompact interlacedU32).card = 3 ∧ 0 < formalDegree 1 interlacedU32 := by
  have hdom5 : IsDominantShift shiftRankFive := paramRankFive_packet_card.1
  have hanti5 : StrictAnti paramRankFive := strictAnti_shiftedParam hdom5
  set σ5 : Equiv.Perm (Fin 5) :=
    ((Equiv.swap (1 : Fin 5) 3).trans (Equiv.swap 3 4)).trans (Equiv.swap 2 4)
  have hmem : IsPacketMember paramRankFive interlacedU32 := by
    refine ⟨⟨strictAnti_triple (by norm_num) (by norm_num), strictAnti_pair (by norm_num)⟩,
      ⟨σ5, fullWeight_eq_of_blocks (forall_fin3 ?_ ?_ ?_) (forall_fin2 ?_ ?_)⟩⟩
    · have hσ : σ5 (Fin.castAdd 2 (0 : Fin 3)) = 0 := by decide
      rw [Function.comp_apply, hσ]
      norm_num [interlacedU32, paramRankFive, shiftRankFive, shiftedParam, halfDimShift]
    · have hσ : σ5 (Fin.castAdd 2 (1 : Fin 3)) = 2 := by decide
      rw [Function.comp_apply, hσ]
      norm_num [interlacedU32, paramRankFive, shiftRankFive, shiftedParam, halfDimShift]
    · have hσ : σ5 (Fin.castAdd 2 (2 : Fin 3)) = 4 := by decide
      rw [Function.comp_apply, hσ]
      norm_num [interlacedU32, paramRankFive, shiftRankFive, shiftedParam, halfDimShift]
    · have hσ : σ5 (Fin.natAdd 3 (0 : Fin 2)) = 1 := by decide
      rw [Function.comp_apply, hσ]
      norm_num [interlacedU32, paramRankFive, shiftRankFive, shiftedParam, halfDimShift]
    · have hσ : σ5 (Fin.natAdd 3 (1 : Fin 2)) = 3 := by decide
      rw [Function.comp_apply, hσ]
      norm_num [interlacedU32, paramRankFive, shiftRankFive, shiftedParam, halfDimShift]
  have hbl : IsBlattnerDominant (blattnerWeight interlacedU32) :=
    @isBlattnerDominant_shiftedParam 3 2 shiftRankFive hdom5 interlacedU32 hmem
  have hreg : IsRegularWeight (fullWeight interlacedU32) :=
    isRegularWeight_of_orbit hmem.2 (isRegularWeight_of_strictAnti hanti5)
  have hup_set :
      upperNoncompact interlacedU32 = ({(0, 0), (0, 1), (1, 1)} : Finset (Fin 3 × Fin 2)) := by
    ext ⟨i, r⟩
    simp only [upperNoncompact, interlacedU32, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    fin_cases i
    · fin_cases r
      · decide
      · decide
    · fin_cases r
      · decide
      · decide
    · fin_cases r
      · decide
      · decide
  have hup : (upperNoncompact interlacedU32).card = 3 := by
    rw [hup_set]
    decide
  exact ⟨hmem, hbl, hup, formalDegree_pos zero_lt_one hreg⟩

/-- Sharpness counterexample: `singularShift4` fails dominance and shifted regularity. -/
theorem singularShift4_not_regular :
    ¬ IsDominantShift singularShift4 ∧ ¬ IsRegularWeight (shiftedParam 4 singularShift4) := by
  constructor
  · intro hdom
    have hlt : singularShift4 2 < singularShift4 1 := hdom (by decide : (1 : Fin 4) < 2)
    simp [singularShift4] at hlt
  · intro hreg
    apply hreg 1 2 (by decide)
    simp [singularShift4]

/-- Sharpness counterexample on a noncompact root wall of `U(2, 2)`: `singularU22` satisfies
`IsKDominant`, yet fails regularity and has vanishing Harish-Chandra formal degree. -/
theorem singularU22_degree_zero :
    IsKDominant singularU22 ∧
      ¬ IsRegularWeight (fullWeight singularU22) ∧
      ¬ IsPacketMember paramRankFour singularU22 ∧ formalDegree 1 singularU22 = 0 := by
  have hkd : IsKDominant singularU22 :=
    ⟨strictAnti_pair (by norm_num), strictAnti_pair (by norm_num)⟩
  have hsing_eq : fullWeight singularU22 (Fin.castAdd 2 1) =
      fullWeight singularU22 (Fin.natAdd 2 0) := by
    rw [fullWeight_castAdd, fullWeight_natAdd]
    simp [singularU22]
  have hne_idx : (Fin.castAdd 2 (1 : Fin 2) : Fin 4) ≠ Fin.natAdd 2 0 := by decide
  have hnot_reg : ¬ IsRegularWeight (fullWeight singularU22) := fun hreg =>
    hreg _ _ hne_idx hsing_eq
  have hnot_mem : ¬ IsPacketMember paramRankFour singularU22 := fun hmem =>
    hnot_reg (isRegularWeight_of_orbit hmem.2 paramRankFour_packet_card.2.1)
  exact ⟨hkd, hnot_reg, hnot_mem, (formalDegree_eq_zero_of_singular 1 hne_idx hsing_eq).1⟩

/-- Sharpness counterexample for `IsIntegralGap`: `subgapParam3` is strictly decreasing, yet
violates `IsIntegralGap` and yields a chamber on `U(2, 1)` failing `IsBlattnerDominant`. -/
theorem subgapParam3_blattner_not_dominant :
    StrictAnti subgapParam3 ∧
      ¬ IsIntegralGap subgapParam3 ∧
      ∃ hI : ({0, 1} : Finset (Fin 3)).card = 2,
        ¬ IsBlattnerDominant
            (blattnerWeight (@chamberOfSubset 2 1 subgapParam3 {0, 1} hI)) := by
  have hanti : StrictAnti subgapParam3 := strictAnti_triple (by norm_num) (by norm_num)
  have hnot_gap : ¬ IsIntegralGap subgapParam3 := by
    intro hgap
    have hg := hgap 0 1 (by decide)
    norm_num [subgapParam3] at hg
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨hanti, hnot_gap, ⟨hcard, ?_⟩⟩
  intro hdom
  have hu := (@blattnerWeight_chamberOfSubset 2 1 subgapParam3 hanti {0, 1} hcard).1
  have hemb := Finset.orderEmbOfFin_unique (f := Fin.castSucc) hcard
    (forall_fin2 (by decide) (by decide)) (fun _ _ hab => by simpa using hab)
  have hemb0 : ({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard 0 = 0 :=
    (congr_fun hemb 0).symm.trans (by decide)
  have hemb1 : ({0, 1} : Finset (Fin 3)).orderEmbOfFin hcard 1 = 1 :=
    (congr_fun hemb 1).symm.trans (by decide)
  have h0 := hu 0
  have h1 := hu 1
  rw [hemb0] at h0
  rw [hemb1] at h1
  have hle := hdom.1 (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hle
  norm_num [subgapParam3] at hle

/-- Standalone closed dominance witness for the rank-`4` shift `shiftRankFour`. -/
theorem isDominantShift_shiftRankFour : IsDominantShift shiftRankFour :=
  paramRankFour_packet_card.1

/-- Standalone closed compact-dominance witness for `holomorphicU22` on `U(2, 2)`. -/
theorem isKDominant_holomorphicU22 : IsKDominant holomorphicU22 :=
  ⟨strictAnti_pair (by norm_num), strictAnti_pair (by norm_num)⟩

/-- Repeated middle coordinates of the singular rank-`4` shift `singularShift4`. -/
theorem singularShift4_middle_tie : singularShift4 1 = singularShift4 2 := rfl

/-- Vanishing of the Harish-Chandra formal degree on the singular wall chamber `singularU22`. -/
theorem formalDegree_singularU22_eq_zero : formalDegree 1 singularU22 = 0 :=
  singularU22_degree_zero.2.2.2

/-- Strict anti-monotonicity of the sub-integral rank-`3` tuple `subgapParam3`. -/
theorem strictAnti_subgapParam3 : StrictAnti subgapParam3 :=
  subgapParam3_blattner_not_dominant.1

end RepresentationTheory.RealReductive.UnitaryChamberPacket
