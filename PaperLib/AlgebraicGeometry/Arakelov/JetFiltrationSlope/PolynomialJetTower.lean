module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Interval.Finset.Nat

/-!
# Multivariate Polynomial Jet Towers, Hasse–Schmidt Shifts, and Leaf Kernel Criteria

This module formalizes concrete bounded-degree multivariate polynomial global-section bundles
`BoundedDegPoly K t D` (`MonomialIdx t D → K`) together with their multi-order Hasse–Schmidt
Taylor shifts, principal-part evaluation maps, decreasing jet vanishing filtrations at rational
points, supermodular adelic Arakelov slope bounds over number fields, and formal-curve jet
pullbacks along algebraic leaves following Jean-Benoît Bost (2001), *Algebraic leaves of algebraic
foliations over number fields*, Publications Mathématiques de l'IHÉS **93**, 161–221, §4.2–§4.3.

## Main declarations

* `Arakelov.JetFiltrationSlope.MonomialIdx`, `Arakelov.JetFiltrationSlope.HomogMonomialIdx`,
  `Arakelov.JetFiltrationSlope.BoundedDegMonomial`, `Arakelov.JetFiltrationSlope.BoundedDegPoly`,
  `Arakelov.JetFiltrationSlope.card_monomialIdx`,
  `Arakelov.JetFiltrationSlope.card_homogMonomialIdx`,
  `Arakelov.JetFiltrationSlope.finrank_boundedDegPoly`.
* `Arakelov.JetFiltrationSlope.taylorShift`, `Arakelov.JetFiltrationSlope.taylorShiftLinearMap`,
  `Arakelov.JetFiltrationSlope.taylorShiftEquiv`, `Arakelov.JetFiltrationSlope.evalPoly`,
  `Arakelov.JetFiltrationSlope.taylorShift_zero`,
  `Arakelov.JetFiltrationSlope.taylorShift_taylorShift`,
  `Arakelov.JetFiltrationSlope.evalPoly_eq_taylor_sum`.
* `Arakelov.JetFiltrationSlope.jetPrincipalMap`, `Arakelov.JetFiltrationSlope.jetHomogLift`,
  `Arakelov.JetFiltrationSlope.jetVanishingSubmodule`,
  `Arakelov.JetFiltrationSlope.surjective_jetPrincipalMap_domRestrict`,
  `Arakelov.JetFiltrationSlope.finrank_jetVanishingSubmodule_sub_succ`,
  `Arakelov.JetFiltrationSlope.jetVanishingSubmodule_succ_deg`.
* `Arakelov.JetFiltrationSlope.subbundleJetRank`, `Arakelov.JetFiltrationSlope.taylorAdelicDegree`,
  `Arakelov.JetFiltrationSlope.deg_le_sum_subbundleJetRank_mul`,
  `Arakelov.JetFiltrationSlope.arakelovSlope_le_weighted_jet_sum`,
  `Arakelov.JetFiltrationSlope.leafJetPullback`, `Arakelov.JetFiltrationSlope.parabolaSection`,
  `Arakelov.JetFiltrationSlope.leafJetVanishingSubmodule`,
  `Arakelov.JetFiltrationSlope.ker_leafJetPullback_eq_span`,
  `Arakelov.JetFiltrationSlope.finrank_leafJetVanishingSubmodule_sub_succ`.
-/

@[expose] public section

namespace Arakelov.JetFiltrationSlope

/-! ### 1. Bounded-Degree and Homogeneous Multi-Index Carriers and Hilbert–Samuel Dimensions -/
/-- Exponent multi-index `α : Fin t → ℕ` of total degree `∑ j, α j ≤ D`. -/
@[ext]
structure MonomialIdx (t D : ℕ) where
  /-- Coordinate exponent tuple `α : Fin t → ℕ`. -/
  exp : Fin t → ℕ
  /-- Total-degree upper bound `∑ j, α j ≤ D`. -/
  sum_le : ∑ j, exp j ≤ D

/-- Exponent multi-index `β : Fin t → ℕ` of exact total degree `∑ j, β j = i`. -/
@[ext]
structure HomogMonomialIdx (t i : ℕ) where
  /-- Coordinate exponent tuple `β : Fin t → ℕ`. -/
  exp : Fin t → ℕ
  /-- Homogeneous total-degree identity `∑ j, β j = i`. -/
  sum_eq : ∑ j, exp j = i

/-- Alias for the bounded-degree monomial index carrier `MonomialIdx t D`. -/
abbrev BoundedDegMonomial (t D : ℕ) : Type := MonomialIdx t D

/-- Space of `K`-valued polynomials of total degree at most `D` in `t` variables. -/
abbrev BoundedDegPoly (K : Type*) (t D : ℕ) : Type _ := MonomialIdx t D → K
namespace MonomialIdx
/-- The exponent projection `MonomialIdx.exp` is injective. -/
theorem exp_injective {t D : ℕ} : Function.Injective (MonomialIdx.exp (t := t) (D := D)) :=
  fun _ _ h ↦ MonomialIdx.ext h

/-- Each coordinate exponent of `α : MonomialIdx t D` is bounded by `D`. -/
theorem exp_le_deg {t D : ℕ} (α : MonomialIdx t D) (j : Fin t) : α.exp j ≤ D :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans α.sum_le

/-- The constant-term zero multi-index `(0, …, 0)` in `MonomialIdx t D`. -/
instance instZero {t D : ℕ} : Zero (MonomialIdx t D) := ⟨⟨0, by simp⟩⟩

/-- The zero multi-index has identically zero coordinate exponents. -/
@[simp]
theorem zero_exp {t D : ℕ} : (0 : MonomialIdx t D).exp = 0 := rfl

instance instInhabited {t D : ℕ} : Inhabited (MonomialIdx t D) := ⟨0⟩

instance instNonempty {t D : ℕ} : Nonempty (MonomialIdx t D) := ⟨0⟩

/-- Computable lexicographic linear order on `MonomialIdx t D` via `List.ofFn α.exp`. -/
instance instLinearOrder {t D : ℕ} : LinearOrder (MonomialIdx t D) :=
  LinearOrder.lift' (fun α : MonomialIdx t D ↦ List.ofFn α.exp)
    (List.ofFn_injective.comp exp_injective)

/-- Equivalence with bounded coordinate tuples in `Fin t → Fin (D + 1)` of sum `≤ D`. -/
def equivBoundedFinFun (t D : ℕ) :
    MonomialIdx t D ≃ { f : Fin t → Fin (D + 1) // ∑ j : Fin t, (f j : ℕ) ≤ D } where
  toFun α := ⟨fun j ↦ ⟨α.exp j, Nat.lt_succ_of_le (α.exp_le_deg j)⟩, α.sum_le⟩
  invFun f := ⟨fun j ↦ (f.1 j : ℕ), f.2⟩
  left_inv _ := MonomialIdx.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Canonical `Fintype` instance on `MonomialIdx t D`. -/
instance instFintype {t D : ℕ} : Fintype (MonomialIdx t D) :=
  Fintype.ofEquiv { f : Fin t → Fin (D + 1) // ∑ j : Fin t, (f j : ℕ) ≤ D }
    (equivBoundedFinFun t D).symm
end MonomialIdx
namespace HomogMonomialIdx
/-- The exponent projection `HomogMonomialIdx.exp` is injective. -/
theorem exp_injective {t i : ℕ} : Function.Injective (HomogMonomialIdx.exp (t := t) (i := i)) :=
  fun _ _ h ↦ HomogMonomialIdx.ext h

/-- Each coordinate exponent of `β : HomogMonomialIdx t i` is bounded by `i`. -/
theorem exp_le_deg {t i : ℕ} (β : HomogMonomialIdx t i) (j : Fin t) : β.exp j ≤ i :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans β.sum_eq.le

/-- Computable lexicographic linear order on `HomogMonomialIdx t i` via `List.ofFn β.exp`. -/
instance instLinearOrder {t i : ℕ} : LinearOrder (HomogMonomialIdx t i) :=
  LinearOrder.lift' (fun β : HomogMonomialIdx t i ↦ List.ofFn β.exp)
    (List.ofFn_injective.comp exp_injective)

/-- Equivalence with coordinate tuples in `Fin t → Fin (i + 1)` of exact sum `i`. -/
def equivHomogFinFun (t i : ℕ) :
    HomogMonomialIdx t i ≃ { f : Fin t → Fin (i + 1) // ∑ j : Fin t, (f j : ℕ) = i } where
  toFun β := ⟨fun j ↦ ⟨β.exp j, Nat.lt_succ_of_le (β.exp_le_deg j)⟩, β.sum_eq⟩
  invFun f := ⟨fun j ↦ (f.1 j : ℕ), f.2⟩
  left_inv _ := HomogMonomialIdx.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Canonical `Fintype` instance on `HomogMonomialIdx t i`. -/
instance instFintype {t i : ℕ} : Fintype (HomogMonomialIdx t i) :=
  Fintype.ofEquiv { f : Fin t → Fin (i + 1) // ∑ j : Fin t, (f j : ℕ) = i }
    (equivHomogFinFun t i).symm

/-- Inclusion of homogeneous multi-indices of degree `i ≤ D` into `MonomialIdx t D`. -/
def toMonomialIdx {t i D : ℕ} (hi : i ≤ D) (β : HomogMonomialIdx t i) : MonomialIdx t D :=
  ⟨β.exp, β.sum_eq.le.trans hi⟩

/-- Coordinate exponents of `HomogMonomialIdx.toMonomialIdx` agree with `β.exp`. -/
@[simp]
theorem toMonomialIdx_exp {t i D : ℕ} (hi : i ≤ D) (β : HomogMonomialIdx t i) :
    (β.toMonomialIdx hi).exp = β.exp := rfl

/-- The inclusion `HomogMonomialIdx.toMonomialIdx` is injective for every `i ≤ D`. -/
theorem toMonomialIdx_injective {t i D : ℕ} (hi : i ≤ D) :
    Function.Injective (toMonomialIdx (t := t) hi) :=
  fun _ _ h ↦ HomogMonomialIdx.ext (congrArg MonomialIdx.exp h)
end HomogMonomialIdx
/-- Grading decomposition of bounded-degree multi-indices by total degree `0 ≤ i ≤ D`. -/
def monomialIdxEquivSigmaHomog (t D : ℕ) :
    MonomialIdx t D ≃ Σ i : Fin (D + 1), HomogMonomialIdx t i.1 where
  toFun α := ⟨⟨∑ j, α.exp j, Nat.lt_succ_of_le α.sum_le⟩, ⟨α.exp, rfl⟩⟩
  invFun p := p.2.toMonomialIdx (Nat.le_of_lt_succ p.1.2)
  left_inv _ := MonomialIdx.ext rfl
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨e, he⟩⟩
    dsimp only at he
    subst he
    rfl

/-- Projective dehomogenization / homogenization equivalence `HomogMonomialIdx (t + 1) i ≃
MonomialIdx t i`. -/
def homogMonomialIdxSuccEquiv (t i : ℕ) : HomogMonomialIdx (t + 1) i ≃ MonomialIdx t i where
  toFun β := ⟨Fin.tail β.exp, by
    have h := β.sum_eq
    rw [Fin.sum_univ_succ] at h
    change ∑ j : Fin t, β.exp j.succ ≤ i
    omega⟩
  invFun α := ⟨Fin.cons (i - ∑ j : Fin t, α.exp j) α.exp, by
    have h := α.sum_le
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega⟩
  left_inv β := by
    ext j
    have h := β.sum_eq
    rw [Fin.sum_univ_succ] at h
    refine Fin.cases ?_ (fun _ ↦ rfl) j
    simp only [Fin.cons_zero]
    change i - ∑ k : Fin t, β.exp k.succ = β.exp 0
    omega
  right_inv _ := MonomialIdx.ext (funext fun _ ↦ rfl)

/-- Pascal decomposition of `MonomialIdx (t + 1) (D + 1)` into `exp 0 = 0` and `exp 0 ≥ 1`. -/
def monomialIdxSuccSuccEquiv (t D : ℕ) :
    MonomialIdx (t + 1) (D + 1) ≃ MonomialIdx t (D + 1) ⊕ MonomialIdx (t + 1) D where
  toFun α :=
    if h0 : α.exp 0 = 0 then
      Sum.inl ⟨Fin.tail α.exp, by
        have h := α.sum_le
        rwa [Fin.sum_univ_succ, h0, zero_add] at h⟩
    else
      Sum.inr ⟨Fin.cons (α.exp 0 - 1) (Fin.tail α.exp), by
        have h := α.sum_le
        rw [Fin.sum_univ_succ] at h ⊢
        simp only [Fin.cons_zero, Fin.cons_succ]
        change α.exp 0 - 1 + ∑ j : Fin t, α.exp j.succ ≤ D
        omega⟩
  invFun
    | Sum.inl β => ⟨Fin.cons 0 β.exp, by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
        exact β.sum_le⟩
    | Sum.inr γ => ⟨Fin.cons (γ.exp 0 + 1) (Fin.tail γ.exp), by
        have h := γ.sum_le
        rw [Fin.sum_univ_succ] at h ⊢
        simp only [Fin.cons_zero, Fin.cons_succ]
        change γ.exp 0 + 1 + ∑ j : Fin t, γ.exp j.succ ≤ D + 1
        omega⟩
  left_inv α := by
    by_cases h0 : α.exp 0 = 0
    · simp only [h0, ↓reduceDIte]
      ext j
      exact Fin.cases h0.symm (fun _ ↦ rfl) j
    · simp only [h0, ↓reduceDIte]
      ext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      simp only [Fin.cons_zero]
      omega
  right_inv s := by
    rcases s with β | γ
    · dsimp only
      simp only [Fin.cons_zero, ↓reduceDIte]
      congr 1
    · dsimp only
      have hne : (Fin.cons (γ.exp 0 + 1) (Fin.tail γ.exp) : Fin (t + 1) → ℕ) 0 ≠ 0 := by simp
      simp only [hne, ↓reduceDIte]
      congr 1
      ext j
      exact Fin.cases (by simp) (fun _ ↦ rfl) j

private lemma card_monomialIdx_zero_left (D : ℕ) : Fintype.card (MonomialIdx 0 D) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨0, fun _ ↦ MonomialIdx.ext (funext fun j ↦ j.elim0)⟩

private lemma card_monomialIdx_zero_right (t : ℕ) : Fintype.card (MonomialIdx t 0) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨0, fun α ↦ ?_⟩
  ext j
  have hle := α.exp_le_deg j
  simp only [MonomialIdx.zero_exp, Pi.zero_apply]
  omega

/-- **Hilbert–Samuel Bounded-Degree Monomial Count**: `card (MonomialIdx t D) = C(D + t, t)`. -/
theorem card_monomialIdx (t D : ℕ) : Fintype.card (MonomialIdx t D) = Nat.choose (D + t) t := by
  induction t generalizing D with
  | zero => rw [card_monomialIdx_zero_left, add_zero, Nat.choose_zero_right]
  | succ t ih =>
    induction D with
    | zero => rw [card_monomialIdx_zero_right, zero_add, Nat.choose_self]
    | succ D ihD =>
      rw [Fintype.card_congr (monomialIdxSuccSuccEquiv t D), Fintype.card_sum, ih (D + 1), ihD]
      have h1 : D + 1 + t = D + t + 1 := by omega
      have h2 : D + (t + 1) = D + t + 1 := by omega
      have h3 : D + 1 + (t + 1) = D + t + 2 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ' (D + t + 1) t).symm

/-- **Hilbert–Samuel Homogeneous Monomial Count**: `card (HomogMonomialIdx t i)` equals
`Nat.choose (i + t - 1) (t - 1)` for `t ≥ 1` and `[i = 0]` for `t = 0`. -/
theorem card_homogMonomialIdx (t i : ℕ) : Fintype.card (HomogMonomialIdx t i) =
      if t = 0 then (if i = 0 then 1 else 0) else Nat.choose (i + t - 1) (t - 1) := by
  cases t with
  | zero =>
    simp only [↓reduceIte]
    cases i with
    | zero =>
      simp only [↓reduceIte]
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨0, by simp⟩, fun _ ↦ HomogMonomialIdx.ext (funext fun j ↦ j.elim0)⟩
    | succ i =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun β ↦ ?_⟩
      have h := β.sum_eq
      simp at h
  | succ t =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hsum : i + (t + 1) - 1 = i + t := by omega
    rw [hsum, Fintype.card_congr (homogMonomialIdxSuccEquiv t i), card_monomialIdx]

/-- When `1 ≤ t`, `card (HomogMonomialIdx t i) = Nat.choose (i + t - 1) (t - 1)`. -/
theorem card_homogMonomialIdx_of_one_le {t : ℕ} (ht : 1 ≤ t) (i : ℕ) :
    Fintype.card (HomogMonomialIdx t i) = Nat.choose (i + t - 1) (t - 1) := by
  have hne : t ≠ 0 := by omega
  rw [card_homogMonomialIdx]
  simp only [hne, ↓reduceIte]

/-- Hockey-stick summation of homogeneous monomial counts up to `D`. -/
theorem sum_card_homogMonomialIdx (t D : ℕ) :
    ∑ i ∈ Finset.range (D + 1), Fintype.card (HomogMonomialIdx t i) = Nat.choose (D + t) t := by
  rw [← card_monomialIdx t D, Fintype.card_congr (monomialIdxEquivSigmaHomog t D),
    Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (HomogMonomialIdx t i)) (D + 1)]

/-- Vector-space dimension of `BoundedDegPoly K t D` (`MonomialIdx t D → K`) over any field `K`. -/
theorem finrank_boundedDegPoly (K : Type*) [Field K] (t D : ℕ) :
    Module.finrank K (MonomialIdx t D → K) = Nat.choose (D + t) t := by
  rw [Module.finrank_fintype_fun_eq_card, card_monomialIdx]

/-- Vector-space dimension of homogeneous degree-`i` polynomials `HomogMonomialIdx t i → K`. -/
theorem finrank_homogPoly (K : Type*) [Field K] (t i : ℕ) :
    Module.finrank K (HomogMonomialIdx t i → K) =
      if t = 0 then (if i = 0 then 1 else 0) else Nat.choose (i + t - 1) (t - 1) := by
  rw [Module.finrank_fintype_fun_eq_card, card_homogMonomialIdx]

/-! ### 2. Multivariate Hasse–Schmidt Taylor Shift, Group Law, and Taylor Expansion -/
section TaylorShift
variable {K : Type*} [CommRing K] {t D : ℕ}
/-- Multivariate divided-power Hasse–Schmidt Taylor coefficient shift around `x₀ : Fin t → K`. -/
def taylorShift (P : MonomialIdx t D → K) (x₀ : Fin t → K) : MonomialIdx t D → K :=
  fun β ↦ ∑ α : MonomialIdx t D,
    if ∀ j : Fin t, β.exp j ≤ α.exp j then
      P α * ∏ j : Fin t, (Nat.choose (α.exp j) (β.exp j) : K) * (x₀ j) ^ (α.exp j - β.exp j)
    else 0

/-- Definitional unfolding of `taylorShift`. -/
theorem taylorShift_def (P : MonomialIdx t D → K) (x₀ : Fin t → K) (β : MonomialIdx t D) :
    taylorShift P x₀ β = ∑ α : MonomialIdx t D,
      if ∀ j : Fin t, β.exp j ≤ α.exp j then
        P α * ∏ j : Fin t, (Nat.choose (α.exp j) (β.exp j) : K) * (x₀ j) ^ (α.exp j - β.exp j)
      else 0 := rfl

/-- Shifting the identically zero polynomial yields `0`. -/
@[simp]
theorem taylorShift_zero_left (x₀ : Fin t → K) : taylorShift (0 : MonomialIdx t D → K) x₀ = 0 := by
  ext β
  simp [taylorShift]

/-- Linearity of `taylorShift` in `P` under addition. -/
theorem taylorShift_add_left (P Q : MonomialIdx t D → K) (x₀ : Fin t → K) :
    taylorShift (P + Q) x₀ = taylorShift P x₀ + taylorShift Q x₀ := by
  ext β
  simp only [Pi.add_apply, taylorShift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs
  · ring
  · simp

/-- Linearity of `taylorShift` in `P` under scalar multiplication. -/
theorem taylorShift_smul_left (c : K) (P : MonomialIdx t D → K) (x₀ : Fin t → K) :
    taylorShift (c • P) x₀ = c • taylorShift P x₀ := by
  ext β
  simp only [Pi.smul_apply, smul_eq_mul, taylorShift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs
  · ring
  · simp

/-- **Identity Law for Hasse–Schmidt Taylor Shift**: shifting at `0` is the identity. -/
@[simp]
theorem taylorShift_zero (P : MonomialIdx t D → K) : taylorShift P 0 = P := by
  ext β
  rw [taylorShift_def, Finset.sum_eq_single β]
  · simp
  · intro α _ hne
    split_ifs with hle
    · have hex : ∃ j : Fin t, α.exp j ≠ β.exp j := by
        by_contra hall
        exact hne (MonomialIdx.ext (funext fun j ↦ Decidable.byContradiction fun hj ↦ hall ⟨j, hj⟩))
      rcases hex with ⟨j₀, hj₀⟩
      have hsub_ne : α.exp j₀ - β.exp j₀ ≠ 0 := by
        have hle₀ := hle j₀
        omega
      simp only [Pi.zero_apply]
      have hp :
          (∏ j : Fin t, (Nat.choose (α.exp j) (β.exp j) : K) * (0 : K) ^ (α.exp j - β.exp j)) =
            0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [zero_pow hsub_ne, mul_zero]
      rw [hp, mul_zero]
    · rfl
  · exact fun hmem ↦ (hmem (Finset.mem_univ β)).elim

/-- One-dimensional Hasse–Schmidt trinomial convolution identity. -/
theorem sum_Icc_choose_mul_pow_eq {a b : ℕ} (hba : b ≤ a) (x y : K) : (∑ c ∈ Finset.Icc b a,
      ((Nat.choose a c : K) * x ^ (a - c)) * ((Nat.choose c b : K) * y ^ (c - b))) =
      (Nat.choose a b : K) * (x + y) ^ (a - b) := by
  have hbij :
      (∑ c ∈ Finset.Icc b a,
        ((Nat.choose a c : K) * x ^ (a - c)) * ((Nat.choose c b : K) * y ^ (c - b))) =
        ∑ k ∈ Finset.range (a - b + 1),
          ((Nat.choose a (b + k) : K) * x ^ (a - (b + k))) *
            ((Nat.choose (b + k) b : K) * y ^ k) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ b + k)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun c hc ↦ by
        rw [Finset.mem_Icc] at hc
        exact ⟨c - b, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ by simp only [Nat.add_sub_cancel_left])
  rw [hbij]
  have hterm :
      ∀ k ∈ Finset.range (a - b + 1),
        ((Nat.choose a (b + k) : K) * x ^ (a - (b + k))) * ((Nat.choose (b + k) b : K) * y ^ k) =
          (Nat.choose a b : K) * (y ^ k * x ^ (a - b - k) * (Nat.choose (a - b) k : K)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hm := Nat.choose_mul (n := a) (k := b + k) (s := b) (Nat.le_add_right b k)
    rw [Nat.add_sub_cancel_left] at hm
    have hchoose :
        (Nat.choose a (b + k) : K) * (Nat.choose (b + k) b : K) =
          (Nat.choose a b : K) * (Nat.choose (a - b) k : K) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) hm
    rw [show a - (b + k) = a - b - k by omega]
    calc
      ((Nat.choose a (b + k) : K) * x ^ (a - b - k)) * ((Nat.choose (b + k) b : K) * y ^ k)
          = ((Nat.choose a (b + k) : K) * (Nat.choose (b + k) b : K)) *
              (y ^ k * x ^ (a - b - k)) := by ring
      _ = ((Nat.choose a b : K) * (Nat.choose (a - b) k : K)) *
              (y ^ k * x ^ (a - b - k)) := by rw [hchoose]
      _ = (Nat.choose a b : K) * (y ^ k * x ^ (a - b - k) * (Nat.choose (a - b) k : K)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow y x (a - b), add_comm y x]

private def intervalIdxEquiv {α β : MonomialIdx t D} :
    { γ : MonomialIdx t D // (∀ j, β.exp j ≤ γ.exp j) ∧ (∀ j, γ.exp j ≤ α.exp j) } ≃
      ∀ j : Fin t, { c : ℕ // c ∈ Finset.Icc (β.exp j) (α.exp j) } where
  toFun γ j := ⟨γ.1.exp j, Finset.mem_Icc.mpr ⟨γ.2.1 j, γ.2.2 j⟩⟩
  invFun g :=
    ⟨{ exp := fun j ↦ (g j).1
       sum_le := (Finset.sum_le_sum fun j _ ↦ (Finset.mem_Icc.mp (g j).2).2).trans α.sum_le },
     ⟨fun j ↦ (Finset.mem_Icc.mp (g j).2).1, fun j ↦ (Finset.mem_Icc.mp (g j).2).2⟩⟩
  left_inv _ := Subtype.ext (MonomialIdx.ext rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

/-- **Exact Taylor Shift Group Law**: iterated Hasse–Schmidt shifts compose additively. -/
@[simp]
theorem taylorShift_taylorShift (P : MonomialIdx t D → K) (x₀ y₀ : Fin t → K) :
    taylorShift (taylorShift P x₀) y₀ = taylorShift P (x₀ + y₀) := by
  ext β
  simp only [taylorShift_def, Pi.add_apply]
  have hpush (γ : MonomialIdx t D) :
      (if ∀ j : Fin t, β.exp j ≤ γ.exp j then
        (∑ α : MonomialIdx t D,
          if ∀ j : Fin t, γ.exp j ≤ α.exp j then
            P α * ∏ j : Fin t, (Nat.choose (α.exp j) (γ.exp j) : K) * (x₀ j) ^ (α.exp j - γ.exp j)
          else 0) *
          ∏ j : Fin t, (Nat.choose (γ.exp j) (β.exp j) : K) * (y₀ j) ^ (γ.exp j - β.exp j)
      else 0) =
      ∑ α : MonomialIdx t D,
        if (∀ j : Fin t, β.exp j ≤ γ.exp j) ∧ (∀ j : Fin t, γ.exp j ≤ α.exp j) then
          P α * ((∏ j : Fin t, (Nat.choose (α.exp j) (γ.exp j) : K) *
              (x₀ j) ^ (α.exp j - γ.exp j)) *
            (∏ j : Fin t, (Nat.choose (γ.exp j) (β.exp j) : K) * (y₀ j) ^ (γ.exp j - β.exp j)))
        else 0 := by
    split_ifs with hβγ
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hγα : ∀ j : Fin t, γ.exp j ≤ α.exp j
      · simp only [hβγ, hγα, imp_true_iff, and_self, ↓reduceIte]
        ring
      · simp only [hγα, and_false, ↓reduceIte, zero_mul]
    · symm
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      split_ifs with hboth
      · exact (hβγ hboth.1).elim
      · rfl
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with hβα
  · let F : ∀ j : Fin t, { c : ℕ // c ∈ Finset.Icc (β.exp j) (α.exp j) } → K := fun j c ↦
      ((Nat.choose (α.exp j) c.1 : K) * (x₀ j) ^ (α.exp j - c.1)) *
        ((Nat.choose c.1 (β.exp j) : K) * (y₀ j) ^ (c.1 - β.exp j))
    refine Eq.trans (b := P α *
        ∑ γ : { γ : MonomialIdx t D //
            (∀ j : Fin t, β.exp j ≤ γ.exp j) ∧ (∀ j : Fin t, γ.exp j ≤ α.exp j) },
          ∏ j : Fin t, F j (intervalIdxEquiv γ j)) ?_ ?_
    · rw [Finset.mul_sum]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Finset.sum_filter]
      symm
      exact Finset.sum_bij (fun γ _ ↦ γ.1)
        (fun γ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, γ.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun γ hγ ↦ ⟨⟨γ, (Finset.mem_filter.mp hγ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · congr 1
      rw [Fintype.sum_equiv intervalIdxEquiv _ (fun g ↦ ∏ j : Fin t, F j (g j)) fun _ ↦ rfl,
        ← Fintype.prod_sum F]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [F]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach _ (fun c : ℕ ↦
          ((Nat.choose (α.exp j) c : K) * (x₀ j) ^ (α.exp j - c)) *
            ((Nat.choose c (β.exp j) : K) * (y₀ j) ^ (c - β.exp j)))]
      exact sum_Icc_choose_mul_pow_eq (hβα j) (x₀ j) (y₀ j)
  · refine Finset.sum_eq_zero fun γ _ ↦ ?_
    split_ifs with h
    · exact (hβα fun j ↦ (h.1 j).trans (h.2 j)).elim
    · rfl

/-- Bundled `K`-linear endomorphism `P ↦ taylorShift P x₀` on `BoundedDegPoly K t D`. -/
def taylorShiftLinearMap (x₀ : Fin t → K) : (MonomialIdx t D → K) →ₗ[K] (MonomialIdx t D → K) where
  toFun P := taylorShift P x₀
  map_add' P Q := taylorShift_add_left P Q x₀
  map_smul' c P := taylorShift_smul_left c P x₀

/-- Multivariate Hasse–Schmidt Taylor shift `K`-linear equivalence around `x₀ : Fin t → K`,
with explicit inverse `taylorShift (-x₀)`. -/
def taylorShiftEquiv (x₀ : Fin t → K) : (MonomialIdx t D → K) ≃ₗ[K] (MonomialIdx t D → K) where
  toLinearMap := taylorShiftLinearMap x₀
  invFun P := taylorShift P (-x₀)
  left_inv P := by
    change taylorShift (taylorShift P x₀) (-x₀) = P
    rw [taylorShift_taylorShift, add_neg_cancel, taylorShift_zero]
  right_inv P := by
    change taylorShift (taylorShift P (-x₀)) x₀ = P
    rw [taylorShift_taylorShift, neg_add_cancel, taylorShift_zero]

/-- Evaluating `taylorShiftEquiv x₀` applies `taylorShift` at `x₀`. -/
@[scoped simp]
theorem taylorShiftEquiv_apply (x₀ : Fin t → K) (P : MonomialIdx t D → K) :
    taylorShiftEquiv x₀ P = taylorShift P x₀ := rfl

/-- The inverse of `taylorShiftEquiv x₀` is `taylorShiftEquiv (-x₀)`. -/
@[simp]
theorem taylorShiftEquiv_symm (x₀ : Fin t → K) :
    (taylorShiftEquiv (D := D) x₀).symm = taylorShiftEquiv (-x₀) := by
  ext P β
  rfl

/-- At `x₀ = 0`, `taylorShiftEquiv 0` is the identity equivalence. -/
@[simp]
theorem taylorShiftEquiv_zero :
    taylorShiftEquiv (t := t) (D := D) (0 : Fin t → K) = LinearEquiv.refl K _ := by
  ext P β
  change taylorShift P 0 β = P β
  rw [taylorShift_zero]

/-- Concrete evaluation of `P : MonomialIdx t D → K` at a point `x : Fin t → K`. -/
def evalPoly (P : MonomialIdx t D → K) (x : Fin t → K) : K :=
  ∑ α : MonomialIdx t D, P α * ∏ j : Fin t, (x j) ^ (α.exp j)

/-- Evaluating `P` at the origin returns its constant-term coefficient `P 0`. -/
@[simp]
theorem evalPoly_zero_point (P : MonomialIdx t D → K) : evalPoly P 0 = P 0 := by
  unfold evalPoly
  rw [Finset.sum_eq_single (0 : MonomialIdx t D)]
  · simp
  · intro α _ hne
    have hex : ∃ j : Fin t, α.exp j ≠ 0 := by
      by_contra hall
      exact hne (MonomialIdx.ext (funext fun j ↦ Decidable.byContradiction fun hj ↦ hall ⟨j, hj⟩))
    rcases hex with ⟨j₀, hj₀⟩
    simp only [Pi.zero_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (zero_pow hj₀), mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ 0)).elim

/-- The constant-term (`0`-th) Taylor coefficient of `taylorShift P x₀` equals `evalPoly P x₀`. -/
theorem taylorShift_apply_zero (P : MonomialIdx t D → K) (x₀ : Fin t → K) :
    taylorShift P x₀ 0 = evalPoly P x₀ := by
  rw [taylorShift_def, evalPoly]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp

/-- Evaluating `taylorShift P x₀` at a displacement `h` equals `evalPoly P (x₀ + h)`. -/
theorem evalPoly_taylorShift (P : MonomialIdx t D → K) (x₀ h : Fin t → K) :
    evalPoly (taylorShift P x₀) h = evalPoly P (x₀ + h) := by
  rw [← taylorShift_apply_zero, taylorShift_taylorShift, taylorShift_apply_zero]

/-- **Multivariate Taylor Expansion Formula**:
`P(x) = ∑_β (taylorShift P x₀ β) * ∏_j (x_j - x_{0, j})^{β_j}`. -/
theorem evalPoly_eq_taylor_sum (P : MonomialIdx t D → K) (x₀ x : Fin t → K) : evalPoly P x =
      ∑ β : MonomialIdx t D, taylorShift P x₀ β * ∏ j : Fin t, (x j - x₀ j) ^ (β.exp j) := by
  have h := evalPoly_taylorShift P x₀ (x - x₀)
  rw [add_sub_cancel] at h
  exact h.symm
end TaylorShift

/-! ### 3. Principal-Part Jet Maps and the Multi-Order Jet Vanishing Filtration -/
section JetFiltration
variable {K : Type*} [CommRing K] {t D : ℕ}
/-- The `i`-th principal-part jet evaluation map at `x₀ : Fin t → K`, extracting degree-`i`
homogeneous Hasse–Schmidt Taylor coefficients of `P` around `x₀` when `i ≤ D` (`0` when `i > D`). -/
def jetPrincipalMap (x₀ : Fin t → K) (i : ℕ) :
    (MonomialIdx t D → K) →ₗ[K] (HomogMonomialIdx t i → K) where
  toFun P β := if hi : i ≤ D then taylorShift P x₀ (β.toMonomialIdx hi) else 0
  map_add' P Q := by
    ext β
    by_cases hi : i ≤ D
    · simp only [hi, ↓reduceDIte, Pi.add_apply]
      rw [taylorShift_add_left, Pi.add_apply]
    · simp [hi]
  map_smul' c P := by
    ext β
    by_cases hi : i ≤ D
    · simp only [hi, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply]
      rw [taylorShift_smul_left, Pi.smul_apply]
    · simp [hi]

/-- For `i ≤ D`, `jetPrincipalMap x₀ i P β` extracts `taylorShift P x₀ (β.toMonomialIdx hi)`. -/
@[scoped simp]
theorem jetPrincipalMap_apply_of_le (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D)
    (P : MonomialIdx t D → K) (β : HomogMonomialIdx t i) :
    jetPrincipalMap x₀ i P β = taylorShift P x₀ (β.toMonomialIdx hi) := by
  change (if h : i ≤ D then taylorShift P x₀ (β.toMonomialIdx h) else 0) = _
  simp only [hi, ↓reduceDIte]

/-- Beyond total degree `D` (`D < i`), `jetPrincipalMap x₀ i` vanishes identically. -/
@[simp]
theorem jetPrincipalMap_of_gt (x₀ : Fin t → K) {i : ℕ} (hi : D < i) :
    jetPrincipalMap (D := D) x₀ i = 0 := by
  have hnot : ¬ i ≤ D := by omega
  refine LinearMap.ext fun P ↦ funext fun β ↦ ?_
  change (if h : i ≤ D then taylorShift P x₀ (β.toMonomialIdx h) else 0) = 0
  simp only [hnot, ↓reduceDIte]

/-- Translation equivariance of principal-part jet maps under `taylorShiftLinearMap`. -/
theorem jetPrincipalMap_comp_taylorShift (x₀ y₀ : Fin t → K) (i : ℕ) :
    (jetPrincipalMap (D := D) y₀ i).comp (taylorShiftLinearMap x₀) =
      jetPrincipalMap (x₀ + y₀) i := by
  refine LinearMap.ext fun P ↦ funext fun β ↦ ?_
  by_cases hi : i ≤ D
  · simp only [LinearMap.comp_apply, taylorShiftLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      jetPrincipalMap_apply_of_le _ hi, taylorShift_taylorShift]
  · simp [jetPrincipalMap_of_gt _ (by omega : D < i)]

/-- Origin extension lifting `φ : HomogMonomialIdx t i → K` by zero outside total degree `i`. -/
def jetOriginLift (i : ℕ) : (HomogMonomialIdx t i → K) →ₗ[K] (MonomialIdx t D → K) :=
  LinearMap.pi fun α ↦ if h : ∑ j, α.exp j = i then LinearMap.proj ⟨α.exp, h⟩ else 0

/-- Explicit `K`-linear right-inverse splitting lifting a homogeneous degree-`i` jet
`φ : HomogMonomialIdx t i → K` to a degree-`≤ D` polynomial centered at `x₀`. -/
def jetHomogLift (x₀ : Fin t → K) (i : ℕ) :
    (HomogMonomialIdx t i → K) →ₗ[K] (MonomialIdx t D → K) :=
  (taylorShiftLinearMap (-x₀)).comp (jetOriginLift (D := D) i)

private lemma taylorShift_jetHomogLift (x₀ : Fin t → K) (i : ℕ)
    (φ : HomogMonomialIdx t i → K) (α : MonomialIdx t D) :
    taylorShift (jetHomogLift (D := D) x₀ i φ) x₀ α =
      if h : ∑ j, α.exp j = i then φ ⟨α.exp, h⟩ else 0 := by
  have hshift :
      taylorShift (taylorShift (jetOriginLift (D := D) i φ) (-x₀)) x₀ =
        jetOriginLift (D := D) i φ := by
    rw [taylorShift_taylorShift, neg_add_cancel, taylorShift_zero]
  have hval := congrFun hshift α
  change taylorShift (jetHomogLift (D := D) x₀ i φ) x₀ α = (jetOriginLift (D := D) i φ) α at hval
  rw [hval]
  simp only [jetOriginLift, LinearMap.pi_apply]
  split_ifs
  · rfl
  · rfl

/-- For `i ≤ D`, `jetHomogLift x₀ i` is a right inverse to `jetPrincipalMap x₀ i`. -/
@[scoped simp]
theorem jetPrincipalMap_jetHomogLift_self (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D)
    (φ : HomogMonomialIdx t i → K) :
    jetPrincipalMap (D := D) x₀ i (jetHomogLift (D := D) x₀ i φ) = φ := by
  ext β
  rw [jetPrincipalMap_apply_of_le x₀ hi, taylorShift_jetHomogLift]
  have hsum : ∑ j, (β.toMonomialIdx hi).exp j = i := β.sum_eq
  simp only [hsum, ↓reduceDIte]
  congr 1

/-- `jetPrincipalMap x₀ m` vanishes on `jetHomogLift x₀ i φ` in every degree `m ≠ i`. -/
theorem jetPrincipalMap_jetHomogLift_of_ne (x₀ : Fin t → K) {i m : ℕ} (hne : m ≠ i)
    (φ : HomogMonomialIdx t i → K) :
    jetPrincipalMap (D := D) x₀ m (jetHomogLift (D := D) x₀ i φ) = 0 := by
  by_cases hm : m ≤ D
  · ext γ
    rw [jetPrincipalMap_apply_of_le x₀ hm, taylorShift_jetHomogLift]
    have hsum : ∑ j, (γ.toMonomialIdx hm).exp j ≠ i := by
      rw [HomogMonomialIdx.toMonomialIdx_exp, γ.sum_eq]
      exact hne
    simp only [hsum, ↓reduceDIte, Pi.zero_apply]
  · rw [jetPrincipalMap_of_gt x₀ (by omega), LinearMap.zero_apply]

/-- Multi-order jet vanishing submodule `E_i(x₀)` inside `BoundedDegPoly K t D`. -/
def jetVanishingSubmodule (x₀ : Fin t → K) (i : ℕ) : Submodule K (MonomialIdx t D → K) :=
  ⨅ m ∈ Finset.range i, LinearMap.ker (jetPrincipalMap x₀ m)

/-- Membership characterization of `jetVanishingSubmodule x₀ i`. -/
@[scoped simp]
theorem mem_jetVanishingSubmodule_iff {x₀ : Fin t → K} {i : ℕ} {P : MonomialIdx t D → K} :
    P ∈ jetVanishingSubmodule x₀ i ↔ ∀ m < i, jetPrincipalMap x₀ m P = 0 := by
  simp [jetVanishingSubmodule]

/-- **(1) Initial Step**: at order `i = 0`, `jetVanishingSubmodule x₀ 0 = ⊤`. -/
@[simp]
theorem jetVanishingSubmodule_zero (x₀ : Fin t → K) :
    jetVanishingSubmodule (D := D) x₀ 0 = ⊤ := by simp [jetVanishingSubmodule]

/-- **(2) Antitonicity**: higher vanishing orders define nested submodules (`i ≤ j → E_j ≤ E_i`). -/
theorem jetVanishingSubmodule_antitone (x₀ : Fin t → K) :
    Antitone (jetVanishingSubmodule (D := D) x₀) := by
  intro i j hij P hP
  rw [mem_jetVanishingSubmodule_iff] at hP ⊢
  exact fun m hm ↦ hP m (hm.trans_le hij)

/-- Explicit monotonicity implication `i ≤ j → E_j ≤ E_i` for `jetVanishingSubmodule`. -/
theorem jetVanishingSubmodule_le_of_le (x₀ : Fin t → K) {i j : ℕ} (hij : i ≤ j) :
    jetVanishingSubmodule (D := D) x₀ j ≤ jetVanishingSubmodule x₀ i :=
  jetVanishingSubmodule_antitone x₀ hij

/-- **(3) Step-Kernel Exactness**: `E_i ⊓ ker (jetPrincipalMap x₀ i) = E_{i+1}`. -/
theorem jetVanishingSubmodule_inf_ker_eq_succ (x₀ : Fin t → K) (i : ℕ) :
    jetVanishingSubmodule (D := D) x₀ i ⊓ LinearMap.ker (jetPrincipalMap x₀ i) =
      jetVanishingSubmodule x₀ (i + 1) := by
  ext P
  simp only [Submodule.mem_inf, mem_jetVanishingSubmodule_iff, LinearMap.mem_ker]
  refine ⟨fun ⟨hlt, hi⟩ m hm ↦ ?_,
    fun h ↦ ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h i (Nat.lt_succ_self i)⟩⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | rfl
  · exact hlt m h
  · exact hi

/-- Order-1 jet vanishing at `x₀` is equivalent to point vanishing `evalPoly P x₀ = 0`. -/
theorem mem_jetVanishingSubmodule_one_iff (x₀ : Fin t → K) (P : MonomialIdx t D → K) :
    P ∈ jetVanishingSubmodule x₀ 1 ↔ evalPoly P x₀ = 0 := by
  rw [mem_jetVanishingSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun heval m hm ↦ ?_⟩
  · let β₀ : HomogMonomialIdx t 0 := ⟨0, by simp⟩
    have hβ := congrFun (h 0 Nat.zero_lt_one) β₀
    rw [jetPrincipalMap_apply_of_le x₀ (Nat.zero_le D)] at hβ
    have heq : β₀.toMonomialIdx (Nat.zero_le D) = 0 := MonomialIdx.ext rfl
    rwa [heq, taylorShift_apply_zero] at hβ
  · have hm0 : m = 0 := by omega
    subst hm0
    ext β
    rw [jetPrincipalMap_apply_of_le x₀ (Nat.zero_le D), Pi.zero_apply]
    have hβ0 : β.toMonomialIdx (Nat.zero_le D) = 0 := by
      ext j
      have hj := β.exp_le_deg j
      rw [HomogMonomialIdx.toMonomialIdx_exp, MonomialIdx.zero_exp, Pi.zero_apply]
      omega
    rwa [hβ0, taylorShift_apply_zero]

/-- Covariance of `jetVanishingSubmodule` under `taylorShiftEquiv`. -/
theorem map_taylorShiftEquiv_jetVanishingSubmodule (x₀ y₀ : Fin t → K) (i : ℕ) :
    (jetVanishingSubmodule (D := D) (x₀ + y₀) i).map (taylorShiftEquiv x₀).toLinearMap =
      jetVanishingSubmodule y₀ i := by
  ext Q
  simp only [Submodule.mem_map, mem_jetVanishingSubmodule_iff]
  refine ⟨?_, fun hQ ↦ ⟨taylorShift Q (-x₀), fun m hm ↦ ?_, ?_⟩⟩
  · rintro ⟨P, hP, rfl⟩ m hm
    change jetPrincipalMap y₀ m (taylorShift P x₀) = 0
    have hcomp := congrArg (fun L ↦ L P) (jetPrincipalMap_comp_taylorShift (D := D) x₀ y₀ m)
    dsimp only [LinearMap.comp_apply, taylorShiftLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      at hcomp
    rw [hcomp]
    exact hP m hm
  · have hcomp := congrArg (fun L ↦ L (taylorShift Q (-x₀)))
      (jetPrincipalMap_comp_taylorShift (D := D) x₀ y₀ m)
    dsimp only [LinearMap.comp_apply, taylorShiftLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      at hcomp
    rw [taylorShift_taylorShift, neg_add_cancel, taylorShift_zero] at hcomp
    rw [← hcomp]
    exact hQ m hm
  · change taylorShift (taylorShift Q (-x₀)) x₀ = Q
    rw [taylorShift_taylorShift, neg_add_cancel, taylorShift_zero]

/-- Every lifted homogeneous jet `jetHomogLift x₀ i φ` belongs to `jetVanishingSubmodule x₀ i`. -/
theorem jetHomogLift_mem_jetVanishingSubmodule (x₀ : Fin t → K) (i : ℕ)
    (φ : HomogMonomialIdx t i → K) :
    jetHomogLift (D := D) x₀ i φ ∈ jetVanishingSubmodule x₀ i :=
  mem_jetVanishingSubmodule_iff.mpr fun _ hm ↦ jetPrincipalMap_jetHomogLift_of_ne x₀ hm.ne φ

/-- **(4) Surjectivity of Principal-Part Evaluation on `E_i` for `i ≤ D`**. -/
theorem surjective_jetPrincipalMap_domRestrict (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D) :
    Function.Surjective
      ((jetPrincipalMap (D := D) x₀ i).domRestrict (jetVanishingSubmodule x₀ i)) :=
  fun φ ↦ ⟨⟨jetHomogLift x₀ i φ, jetHomogLift_mem_jetVanishingSubmodule x₀ i φ⟩,
    jetPrincipalMap_jetHomogLift_self x₀ hi φ⟩

/-- **(5) Exhaustion at Order `D + 1`**: `jetVanishingSubmodule x₀ (D + 1) = ⊥`. -/
@[simp]
theorem jetVanishingSubmodule_succ_deg (x₀ : Fin t → K) :
    jetVanishingSubmodule (D := D) x₀ (D + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro P hP
  rw [Submodule.mem_bot, mem_jetVanishingSubmodule_iff] at *
  have hshift : taylorShift P x₀ = 0 := by
    ext α
    set m := ∑ j : Fin t, α.exp j
    have hm_le : m ≤ D := α.sum_le
    have hzero := congrFun (hP m (Nat.lt_succ_of_le hm_le)) ⟨α.exp, rfl⟩
    rw [jetPrincipalMap_apply_of_le x₀ hm_le, Pi.zero_apply] at hzero
    have heq : (⟨α.exp, rfl⟩ : HomogMonomialIdx t m).toMonomialIdx hm_le = α := MonomialIdx.ext rfl
    rwa [heq] at hzero
  calc
    P = taylorShift (taylorShift P x₀) (-x₀) := by
      rw [taylorShift_taylorShift, add_neg_cancel, taylorShift_zero]
    _ = taylorShift 0 (-x₀) := by rw [hshift]
    _ = 0 := taylorShift_zero_left (-x₀)

/-- For every order `i > D`, `jetVanishingSubmodule x₀ i` equals `⊥`. -/
theorem jetVanishingSubmodule_eq_bot_of_gt (x₀ : Fin t → K) {i : ℕ} (hi : D < i) :
    jetVanishingSubmodule (D := D) x₀ i = ⊥ := by
  rw [eq_bot_iff, ← jetVanishingSubmodule_succ_deg (D := D) x₀]
  exact jetVanishingSubmodule_le_of_le x₀ hi
end JetFiltration
section JetFiltrationField
variable {K : Type*} [Field K] {t D : ℕ}
/-- Additive step-rank recurrence along the polynomial jet vanishing filtration (`i ≤ D`). -/
theorem finrank_jetVanishingSubmodule_eq_add_succ (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) =
      Module.finrank K (jetVanishingSubmodule (D := D) x₀ (i + 1)) +
        Fintype.card (HomogMonomialIdx t i) := by
  let f := (jetPrincipalMap (D := D) x₀ i).domRestrict (jetVanishingSubmodule (D := D) x₀ i)
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_jetPrincipalMap_domRestrict x₀ hi)
  have hker_map :
      (LinearMap.ker f).map (jetVanishingSubmodule (D := D) x₀ i).subtype =
        jetVanishingSubmodule (D := D) x₀ (i + 1) := by
    rw [← jetVanishingSubmodule_inf_ker_eq_succ]
    ext P
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨Q, hQE⟩, hker, hQP⟩ ↦ hQP ▸ ⟨hQE, hker⟩, fun ⟨hPE, hker⟩ ↦ ⟨⟨P, hPE⟩, hker, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card] at hrn
  rw [← Submodule.finrank_map_subtype_eq (jetVanishingSubmodule (D := D) x₀ i) (LinearMap.ker f),
    hker_map] at hrn
  omega

/-- **Exact Graded Rank of the Polynomial Jet Filtration**: for `i ≤ D`,
`finrank E_i - finrank E_{i+1} = Fintype.card (HomogMonomialIdx t i)`. -/
theorem finrank_jetVanishingSubmodule_sub_succ (x₀ : Fin t → K) {i : ℕ} (hi : i ≤ D) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) -
      Module.finrank K (jetVanishingSubmodule (D := D) x₀ (i + 1)) =
        Fintype.card (HomogMonomialIdx t i) := by
  have h := finrank_jetVanishingSubmodule_eq_add_succ x₀ hi
  omega

/-- When `1 ≤ t` and `i ≤ D`, the `i`-th graded rank equals `Nat.choose (i + t - 1) (t - 1)`. -/
theorem finrank_jetVanishingSubmodule_sub_succ_of_one_le (x₀ : Fin t → K) {i : ℕ} (ht : 1 ≤ t)
    (hi : i ≤ D) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) -
      Module.finrank K (jetVanishingSubmodule (D := D) x₀ (i + 1)) =
        Nat.choose (i + t - 1) (t - 1) := by
  rw [finrank_jetVanishingSubmodule_sub_succ x₀ hi, card_homogMonomialIdx_of_one_le ht]

private lemma finrank_jetVanishingSubmodule_add_sum_range (x₀ : Fin t → K) {i : ℕ}
    (hi : i ≤ D + 1) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) +
      ∑ m ∈ Finset.range i, Fintype.card (HomogMonomialIdx t m) = Nat.choose (D + t) t := by
  induction i with
  | zero =>
    rw [jetVanishingSubmodule_zero, Finset.range_zero, Finset.sum_empty, add_zero, finrank_top,
      finrank_boundedDegPoly]
  | succ i ih =>
    have hprev := ih (by omega)
    have hstep := finrank_jetVanishingSubmodule_eq_add_succ (K := K) x₀ (by omega : i ≤ D)
    rw [Finset.sum_range_succ]
    omega

/-- Cumulative tail-sum formula for `finrank K (jetVanishingSubmodule x₀ i)`. -/
theorem finrank_jetVanishingSubmodule_eq_sum_Ico (x₀ : Fin t → K) (i : ℕ) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) =
      ∑ m ∈ Finset.Ico i (D + 1), Fintype.card (HomogMonomialIdx t m) := by
  by_cases hi : i ≤ D + 1
  · have hadd := finrank_jetVanishingSubmodule_add_sum_range (K := K) x₀ hi
    have hsplit := Finset.sum_range_add_sum_Ico (fun m ↦ Fintype.card (HomogMonomialIdx t m)) hi
    rw [sum_card_homogMonomialIdx] at hsplit
    omega
  · rw [jetVanishingSubmodule_eq_bot_of_gt x₀ (by omega), finrank_bot,
      Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- Closed-form Hilbert–Samuel codimension formula for `1 ≤ i ≤ D + 1`. -/
theorem finrank_jetVanishingSubmodule_of_pos_le (x₀ : Fin t → K) {i : ℕ} (hi_pos : 1 ≤ i)
    (hi_le : i ≤ D + 1) :
    Module.finrank K (jetVanishingSubmodule (D := D) x₀ i) =
      Nat.choose (D + t) t - Nat.choose (i - 1 + t) t := by
  have hadd := finrank_jetVanishingSubmodule_add_sum_range (K := K) x₀ hi_le
  have hpre :
      ∑ m ∈ Finset.range i, Fintype.card (HomogMonomialIdx t m) = Nat.choose (i - 1 + t) t := by
    have hi_eq : i = (i - 1) + 1 := by omega
    nth_rw 1 [hi_eq]
    exact sum_card_homogMonomialIdx t (i - 1)
  rw [hpre] at hadd
  omega
end JetFiltrationField

/-! ### 4. Adelic Arakelov Degrees and Bost Jet Evaluation Slope Bounds on Polynomial Towers -/
section BostSlopeBounds
variable {K : Type*} [Field K] {t D : ℕ}
/-- Restricted `i`-th graded jet rank `r_i(W) = finrank (W ⊓ E_i) - finrank (W ⊓ E_{i+1})`. -/
noncomputable def subbundleJetRank (x₀ : Fin t → K) (W : Submodule K (MonomialIdx t D → K))
    (i : ℕ) : ℕ :=
  Module.finrank K (W ⊓ jetVanishingSubmodule x₀ i : Submodule K (MonomialIdx t D → K)) -
    Module.finrank K (W ⊓ jetVanishingSubmodule x₀ (i + 1) : Submodule K (MonomialIdx t D → K))

private lemma subbundleJetRank_cast_eq (x₀ : Fin t → K) (W : Submodule K (MonomialIdx t D → K))
    (i : ℕ) :
    (subbundleJetRank x₀ W i : ℝ) =
      (Module.finrank K (W ⊓ jetVanishingSubmodule x₀ i : Submodule K (MonomialIdx t D → K)) : ℝ) -
        (Module.finrank K
          (W ⊓ jetVanishingSubmodule x₀ (i + 1) : Submodule K (MonomialIdx t D → K)) : ℝ) :=
  Nat.cast_sub (Submodule.finrank_mono
    (inf_le_inf_left W (jetVanishingSubmodule_le_of_le x₀ (Nat.le_succ i))))

private lemma sum_range_sub_succ (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f i - f (i + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The restricted jet ranks `subbundleJetRank x₀ W i` (`0 ≤ i ≤ D`) partition `finrank K W`. -/
theorem sum_subbundleJetRank_eq_finrank (x₀ : Fin t → K) (W : Submodule K (MonomialIdx t D → K)) :
    ∑ i ∈ Finset.range (D + 1), subbundleJetRank x₀ W i = Module.finrank K W := by
  have hreal :
      (∑ i ∈ Finset.range (D + 1), (subbundleJetRank x₀ W i : ℝ)) = (Module.finrank K W : ℝ) := by
    simp_rw [subbundleJetRank_cast_eq]
    rw [sum_range_sub_succ (fun m ↦ (Module.finrank K
      (W ⊓ jetVanishingSubmodule x₀ m : Submodule K (MonomialIdx t D → K)) : ℝ)) (D + 1),
      jetVanishingSubmodule_zero, inf_top_eq, jetVanishingSubmodule_succ_deg, inf_bot_eq,
      finrank_bot, Nat.cast_zero, sub_zero]
  exact_mod_cast hreal

/-- **Subbundle Jet Rank Capacity Inequality**:
`subbundleJetRank x₀ W i ≤ Fintype.card (HomogMonomialIdx t i)`. -/
theorem subbundleJetRank_le_card_homog (x₀ : Fin t → K)
    (W : Submodule K (MonomialIdx t D → K)) (i : ℕ) :
    subbundleJetRank x₀ W i ≤ Fintype.card (HomogMonomialIdx t i) := by
  let U := (W ⊓ jetVanishingSubmodule x₀ i : Submodule K (MonomialIdx t D → K))
  let f := (jetPrincipalMap x₀ i).domRestrict U
  have hker_map :
      (LinearMap.ker f).map U.subtype =
        (W ⊓ jetVanishingSubmodule x₀ (i + 1) : Submodule K (MonomialIdx t D → K)) := by
    rw [← jetVanishingSubmodule_inf_ker_eq_succ]
    ext P
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf, U]
    exact ⟨fun ⟨⟨Q, hQW, hQE⟩, hker, hQP⟩ ↦ hQP ▸ ⟨hQW, hQE, hker⟩,
      fun ⟨hPW, hPE, hker⟩ ↦ ⟨⟨P, hPW, hPE⟩, hker, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker f), hker_map] at hrn
  have hle_cod : Module.finrank K (LinearMap.range f) ≤ Fintype.card (HomogMonomialIdx t i) :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card K)
  unfold subbundleJetRank
  dsimp only [U] at hrn
  omega

/-- **Telescoping Arakelov Degree along the Polynomial Jet Filtration**. -/
theorem deg_eq_sum_jet_step_diff (d : Submodule K (MonomialIdx t D → K) → ℝ)
    [Submodule.IsArakelovDegree d] (x₀ : Fin t → K)
    (W : Submodule K (MonomialIdx t D → K)) :
    d W =
      ∑ i ∈ Finset.range (D + 1),
        (d (W ⊓ jetVanishingSubmodule x₀ i) - d (W ⊓ jetVanishingSubmodule x₀ (i + 1))) := by
  rw [sum_range_sub_succ (fun m ↦ d (W ⊓ jetVanishingSubmodule x₀ m)) (D + 1),
    jetVanishingSubmodule_zero, inf_top_eq, jetVanishingSubmodule_succ_deg, inf_bot_eq,
    Submodule.IsArakelovDegree.map_bot (d := d), sub_zero]

/-- **Bost's Polynomial-Tower Degree Bound**: bounding nontrivial step quotient slopes by `μ i`
yields `d W ≤ ∑ i ∈ Finset.range (D + 1), (subbundleJetRank x₀ W i : ℝ) * μ i`. -/
theorem deg_le_sum_subbundleJetRank_mul (d : Submodule K (MonomialIdx t D → K) → ℝ)
    [Submodule.IsArakelovDegree d] (x₀ : Fin t → K)
    (W : Submodule K (MonomialIdx t D → K)) (μ : ℕ → ℝ)
    (hμ : ∀ i ∈ Finset.range (D + 1),
      W ⊓ jetVanishingSubmodule x₀ (i + 1) < W ⊓ jetVanishingSubmodule x₀ i →
        Submodule.quotientArakelovSlope d
          (W ⊓ jetVanishingSubmodule x₀ (i + 1)) (W ⊓ jetVanishingSubmodule x₀ i) ≤ μ i) :
    d W ≤ ∑ i ∈ Finset.range (D + 1), (subbundleJetRank x₀ W i : ℝ) * μ i := by
  rw [deg_eq_sum_jet_step_diff d x₀ W]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  set A := (W ⊓ jetVanishingSubmodule x₀ (i + 1) : Submodule K (MonomialIdx t D → K))
  set B := (W ⊓ jetVanishingSubmodule x₀ i : Submodule K (MonomialIdx t D → K))
  have hAB : A ≤ B := inf_le_inf_left W (jetVanishingSubmodule_le_of_le x₀ (Nat.le_succ i))
  rcases eq_or_lt_of_le hAB with hEq | hlt
  · have hrk0 : (subbundleJetRank x₀ W i : ℝ) = 0 := by
      rw [subbundleJetRank_cast_eq]
      change (Module.finrank K B : ℝ) - (Module.finrank K A : ℝ) = 0
      rw [hEq, sub_self]
    rw [hrk0, zero_mul]
    change d B - d A ≤ 0
    rw [hEq, sub_self]
  · have hrk_pos : 0 < (Module.finrank K B : ℝ) - (Module.finrank K A : ℝ) :=
      sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hlt)
    have hmul := mul_le_mul_of_nonneg_left (hμ i hi hlt) hrk_pos.le
    rw [Submodule.quotientArakelovSlope_def, mul_div_cancel₀ _ hrk_pos.ne'] at hmul
    rwa [subbundleJetRank_cast_eq]

/-- **Bost's Polynomial-Tower Evaluation Slope Bound** for any nonzero subbundle `W ≠ ⊥`. -/
theorem arakelovSlope_le_weighted_jet_sum (d : Submodule K (MonomialIdx t D → K) → ℝ)
    [Submodule.IsArakelovDegree d] (x₀ : Fin t → K)
    {W : Submodule K (MonomialIdx t D → K)} (hW : W ≠ ⊥) (μ : ℕ → ℝ)
    (hμ : ∀ i ∈ Finset.range (D + 1),
      W ⊓ jetVanishingSubmodule x₀ (i + 1) < W ⊓ jetVanishingSubmodule x₀ i →
        Submodule.quotientArakelovSlope d
          (W ⊓ jetVanishingSubmodule x₀ (i + 1)) (W ⊓ jetVanishingSubmodule x₀ i) ≤ μ i) :
    Submodule.arakelovSlope d W ≤
      (∑ i ∈ Finset.range (D + 1), (subbundleJetRank x₀ W i : ℝ) * μ i) /
        (Module.finrank K W : ℝ) := by
  rw [Submodule.arakelovSlope_def]
  have hpos : 0 < (Module.finrank K W : ℝ) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hW
  exact div_le_div_of_nonneg_right (deg_le_sum_subbundleJetRank_mul d x₀ W μ hμ) hpos.le
end BostSlopeBounds
section NumberFieldInstantiation
variable {K : Type*} [Field K] [NumberField K] {t D : ℕ}
/-- Adelic Arakelov degree functional on `BoundedDegPoly K t D` centered at `x₀ : Fin t → K`. -/
noncomputable def taylorAdelicDegree (x₀ : Fin t → K) :
    Submodule K (MonomialIdx t D → K) → ℝ := Submodule.adelicTwistDegree (taylorShiftEquiv x₀)

/-- Definitional unfolding of `taylorAdelicDegree`. -/
theorem taylorAdelicDegree_def (x₀ : Fin t → K) (U : Submodule K (MonomialIdx t D → K)) :
    taylorAdelicDegree x₀ U = Submodule.adelicTwistDegree (taylorShiftEquiv x₀) U := rfl

/-- `taylorAdelicDegree x₀` vanishes on `⊥`. -/
@[simp]
theorem taylorAdelicDegree_bot (x₀ : Fin t → K) : taylorAdelicDegree (D := D) x₀ ⊥ = 0 :=
  Submodule.adelicTwistDegree_bot (taylorShiftEquiv x₀)

/-- `taylorAdelicDegree x₀` vanishes on `⊤`. -/
@[simp]
theorem taylorAdelicDegree_top (x₀ : Fin t → K) : taylorAdelicDegree (D := D) x₀ ⊤ = 0 :=
  Submodule.adelicTwistDegree_top (taylorShiftEquiv x₀)

/-- Every subspace of `BoundedDegPoly K t D` has nonpositive `taylorAdelicDegree x₀`. -/
theorem taylorAdelicDegree_nonpos (x₀ : Fin t → K) (U : Submodule K (MonomialIdx t D → K)) :
    taylorAdelicDegree x₀ U ≤ 0 := Submodule.adelicTwistDegree_nonpos (taylorShiftEquiv x₀) U

/-- Canonical `Submodule.IsArakelovDegree` instance on `taylorAdelicDegree x₀`. -/
scoped instance instIsArakelovDegreeTaylorAdelic (x₀ : Fin t → K) :
    Submodule.IsArakelovDegree (taylorAdelicDegree (D := D) x₀) :=
  Submodule.instIsArakelovDegreeAdelicTwist (taylorShiftEquiv x₀)

/-- Over any number field `K`, `BoundedDegPoly K t D` is slope-semistable under any adelic twist. -/
theorem isSlopeSemistable_boundedDegPoly_adelicTwist
    (g : (MonomialIdx t D → K) ≃ₗ[K] (MonomialIdx t D → K)) :
    Submodule.IsSlopeSemistable (Submodule.adelicTwistDegree g) ⊤ :=
  Submodule.isSlopeSemistable_adelicTwistDegree_top g

/-- Over any number field `K`, `maximalArakelovSlope (Submodule.adelicTwistDegree g) ⊤ = 0`. -/
theorem maximalArakelovSlope_boundedDegPoly_adelicTwist
    (g : (MonomialIdx t D → K) ≃ₗ[K] (MonomialIdx t D → K)) :
    Submodule.maximalArakelovSlope (Submodule.adelicTwistDegree g) ⊤ = 0 := by
  rw [(Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq top_ne_bot).mp
    (isSlopeSemistable_boundedDegPoly_adelicTwist g)]
  exact Submodule.arakelovSlope_adelicTwistDegree_top g

/-- Translation invariance of jet-step Arakelov degrees in Taylor coordinates. -/
theorem taylorAdelicDegree_jetVanishingSubmodule (x₀ : Fin t → K) (i : ℕ) :
    taylorAdelicDegree (D := D) x₀ (jetVanishingSubmodule x₀ i) =
      Submodule.adelicTwistDegree (LinearEquiv.refl K (MonomialIdx t D → K))
        (jetVanishingSubmodule 0 i) := by
  rw [taylorAdelicDegree_def, Submodule.adelicTwistDegree_def, Submodule.adelicTwistDegree_def]
  have hmap :
      (jetVanishingSubmodule (D := D) x₀ i).map (taylorShiftEquiv x₀).toLinearMap =
        jetVanishingSubmodule 0 i := by
    have h0 := map_taylorShiftEquiv_jetVanishingSubmodule (D := D) x₀ 0 i
    rwa [add_zero] at h0
  have hid :
      (jetVanishingSubmodule (D := D) 0 i).map
          (LinearEquiv.refl K (MonomialIdx t D → K)).toLinearMap =
        jetVanishingSubmodule 0 i := Submodule.map_id _
  rw [hmap, hid]

/-- Concrete instantiation over `ℚ` of semistability and maximal slope `0` under
`taylorAdelicDegree`. -/
theorem isSlopeSemistable_rat_taylorAdelicDegree (t D : ℕ) (x₀ : Fin t → ℚ) :
    Submodule.IsSlopeSemistable (taylorAdelicDegree (D := D) x₀) ⊤ ∧
      Submodule.maximalArakelovSlope (taylorAdelicDegree (D := D) x₀) ⊤ = 0 :=
  ⟨isSlopeSemistable_boundedDegPoly_adelicTwist (taylorShiftEquiv x₀),
    maximalArakelovSlope_boundedDegPoly_adelicTwist (taylorShiftEquiv x₀)⟩
end NumberFieldInstantiation

/-! ### 5. Algebraic Leaf Jet Pullback and the Parabola Kernel Witness (`X₂ - X₁²`) -/
section ParabolaLeafCounterexample
/-- Explicit constructor for bivariate monomials `X₁^a X₂^b` of total degree `a + b ≤ 2`. -/
def monomial22 (a b : ℕ) (h : a + b ≤ 2) : MonomialIdx 2 2 :=
  ⟨![a, b], by
    rw [Fin.sum_univ_two]
    exact h⟩

@[scoped simp]
theorem monomial22_eq_iff {a₁ b₁ a₂ b₂ : ℕ} {h₁ : a₁ + b₁ ≤ 2} {h₂ : a₂ + b₂ ≤ 2} :
    monomial22 a₁ b₁ h₁ = monomial22 a₂ b₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  · simpa [monomial22] using congrFun (congrArg MonomialIdx.exp h) 0
  · simpa [monomial22] using congrFun (congrArg MonomialIdx.exp h) 1
  · subst ha
    subst hb
    rfl

/-- Constant monomial `1` (`(0, 0)`) in `MonomialIdx 2 2`. -/
def mon00 : MonomialIdx 2 2 := monomial22 0 0 (by omega)

/-- Linear monomial `X₁` (`(1, 0)`) in `MonomialIdx 2 2`. -/
def mon10 : MonomialIdx 2 2 := monomial22 1 0 (by omega)

/-- Linear monomial `X₂` (`(0, 1)`) in `MonomialIdx 2 2`. -/
def mon01 : MonomialIdx 2 2 := monomial22 0 1 (by omega)

/-- Quadratic monomial `X₁²` (`(2, 0)`) in `MonomialIdx 2 2`. -/
def mon20 : MonomialIdx 2 2 := monomial22 2 0 (by omega)

/-- Bilinear monomial `X₁ X₂` (`(1, 1)`) in `MonomialIdx 2 2`. -/
def mon11 : MonomialIdx 2 2 := monomial22 1 1 (by omega)

/-- Quadratic monomial `X₂²` (`(0, 2)`) in `MonomialIdx 2 2`. -/
def mon02 : MonomialIdx 2 2 := monomial22 0 2 (by omega)

/-- Linear homogeneous monomial `X₁` (`(1, 0)`) in `HomogMonomialIdx 2 1`. -/
def homogMon10 : HomogMonomialIdx 2 1 := ⟨![1, 0], by decide⟩

/-- Linear homogeneous monomial `X₂` (`(0, 1)`) in `HomogMonomialIdx 2 1`. -/
def homogMon01 : HomogMonomialIdx 2 1 := ⟨![0, 1], by decide⟩

/-- Distinctness and canonical degree-`2` inclusion of `homogMon10` and `homogMon01`. -/
theorem homogMon10_ne_homogMon01 :
    homogMon10 ≠ homogMon01 ∧
      homogMon10.toMonomialIdx (by omega : 1 ≤ 2) = mon10 ∧
      homogMon01.toMonomialIdx (by omega : 1 ≤ 2) = mon01 := by
  refine ⟨fun h ↦ ?_, rfl, rfl⟩
  have h0 : homogMon10.exp 0 = homogMon01.exp 0 := congrFun (congrArg HomogMonomialIdx.exp h) 0
  simp [homogMon10, homogMon01] at h0

private lemma monomialIdx_two_two_eq_finset :
    (Finset.univ : Finset (MonomialIdx 2 2)) = {mon00, mon10, mon01, mon20, mon11, mon02} := by
  ext α
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hmk : ∀ a b (hab : a + b ≤ 2), α.exp 0 = a → α.exp 1 = b → α = monomial22 a b hab := by
    intro a b hab h0 h1
    ext j
    fin_cases j
    · exact h0
    · exact h1
  rcases α with ⟨e, he⟩
  rw [Fin.sum_univ_two] at he
  have he0 : e 0 ≤ 2 := by omega
  have he1 : e 1 ≤ 2 := by omega
  interval_cases h0 : e 0
  · interval_cases h1 : e 1
    · exact Or.inl (hmk 0 0 (by omega) h0 h1)
    · exact Or.inr (Or.inr (Or.inl (hmk 0 1 (by omega) h0 h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmk 0 2 (by omega) h0 h1)))))
  · interval_cases h1 : e 1
    · exact Or.inr (Or.inl (hmk 1 0 (by omega) h0 h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmk 1 1 (by omega) h0 h1)))))
    · omega
  · interval_cases h1 : e 1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk 2 0 (by omega) h0 h1))))
    · omega
    · omega
section LeafRing
variable {K : Type*} [CommRing K]
private lemma sum_monomialIdx_two_two (f : MonomialIdx 2 2 → K) : ∑ α : MonomialIdx 2 2, f α =
      f mon00 + f mon10 + f mon01 + f mon20 + f mon11 + f mon02 := by
  rw [monomialIdx_two_two_eq_finset,
    Finset.sum_insert (by simp [mon00, mon10, mon01, mon20, mon11, mon02]),
    Finset.sum_insert (by simp [mon10, mon01, mon20, mon11, mon02]),
    Finset.sum_insert (by simp [mon01, mon20, mon11, mon02]),
    Finset.sum_insert (by simp [mon20, mon11, mon02]),
    Finset.sum_insert (by simp [mon11, mon02]), Finset.sum_singleton]
  ring

/-- Formal/algebraic curve jet pullback along the parabola leaf `z ↦ (z, z²)` on bivariate
polynomials of total degree `≤ 2`, extracting the `z^0, …, z^4` coefficients of `P(z, z²)`. -/
def leafJetPullback : (MonomialIdx 2 2 → K) →ₗ[K] (Fin 5 → K) where
  toFun P k := ∑ α : MonomialIdx 2 2, if α.exp 0 + 2 * α.exp 1 = k.1 then P α else 0
  map_add' P Q := by
    ext k
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs
    · rfl
    · simp
  map_smul' c P := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs
    · rfl
    · simp

/-- Explicit 5-tuple formula for `leafJetPullback P`. -/
theorem leafJetPullback_eq (P : MonomialIdx 2 2 → K) :
    leafJetPullback P = ![P mon00, P mon10, P mon01 + P mon20, P mon11, P mon02] := by
  ext k
  change (∑ α : MonomialIdx 2 2, if α.exp 0 + 2 * α.exp 1 = k.1 then P α else 0) = _
  rw [sum_monomialIdx_two_two]
  fin_cases k
  · simp [mon00, mon10, mon01, mon20, mon11, mon02, monomial22]
  · simp [mon00, mon10, mon01, mon20, mon11, mon02, monomial22]
  · simp [mon00, mon10, mon01, mon20, mon11, mon02, monomial22]
  · simp [mon00, mon10, mon01, mon20, mon11, mon02, monomial22]
  · simp [mon00, mon10, mon01, mon20, mon11, mon02, monomial22]

/-- Compatibility with evaluation: `evalPoly P ![z, z ^ 2] = ∑ k : Fin 5, leafJetPullback P k *
z ^ k.1`. -/
theorem evalPoly_parabolaLeaf (P : MonomialIdx 2 2 → K) (z : K) :
    evalPoly P ![z, z ^ 2] = ∑ k : Fin 5, leafJetPullback P k * z ^ k.1 := by
  unfold evalPoly
  rw [sum_monomialIdx_two_two, leafJetPullback_eq P, Fin.sum_univ_five]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change P mon00 * (z ^ 0 * (z ^ 2) ^ 0) + P mon10 * (z ^ 1 * (z ^ 2) ^ 0) +
      P mon01 * (z ^ 0 * (z ^ 2) ^ 1) + P mon20 * (z ^ 2 * (z ^ 2) ^ 0) +
      P mon11 * (z ^ 1 * (z ^ 2) ^ 1) + P mon02 * (z ^ 0 * (z ^ 2) ^ 2) =
    P mon00 * z ^ 0 + P mon10 * z ^ 1 + (P mon01 + P mon20) * z ^ 2 + P mon11 * z ^ 3 +
      P mon02 * z ^ 4
  ring

/-- The parabola defining equation `X₂ - X₁²` inside `BoundedDegPoly K 2 2`. -/
def parabolaSection : MonomialIdx 2 2 → K :=
  fun α ↦ if α = mon01 then 1 else if α = mon20 then -1 else 0

/-- Evaluating `parabolaSection` at `x : Fin 2 → K` yields `x 1 - (x 0) ^ 2`. -/
theorem evalPoly_parabolaSection (x : Fin 2 → K) :
    evalPoly (parabolaSection (K := K)) x = x 1 - (x 0) ^ 2 := by
  unfold evalPoly
  rw [sum_monomialIdx_two_two]
  simp only [parabolaSection, mon00, mon10, mon01, mon20, mon11, mon02, monomial22_eq_iff,
    Fin.prod_univ_two]
  simp only [monomial22, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  ring

/-- Over any nontrivial commutative ring `K`, `parabolaSection ≠ 0`. -/
theorem parabolaSection_ne_zero [Nontrivial K] : (parabolaSection : MonomialIdx 2 2 → K) ≠ 0 := by
  intro h
  have hval := congrFun h mon01
  simp [parabolaSection] at hval

/-- `parabolaSection` (`X₂ - X₁²`) vanishes identically along `(z, z²)`. -/
theorem parabolaSection_mem_ker_leafJetPullback :
    parabolaSection ∈ LinearMap.ker (leafJetPullback (K := K)) := by
  rw [LinearMap.mem_ker, leafJetPullback_eq]
  ext k
  fin_cases k
  · simp [parabolaSection, mon00, mon01, mon20]
  · simp [parabolaSection, mon10, mon01, mon20]
  · simp [parabolaSection, mon01, mon20]
  · simp [parabolaSection, mon11, mon01, mon20]
  · simp [parabolaSection, mon02, mon01, mon20]

/-- **Exact Algebraicity Kernel**: `LinearMap.ker leafJetPullback = K ∙ parabolaSection`. -/
theorem ker_leafJetPullback_eq_span :
    LinearMap.ker (leafJetPullback (K := K)) = K ∙ (parabolaSection (K := K)) := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr parabolaSection_mem_ker_leafJetPullback)
  intro P hP
  rw [LinearMap.mem_ker, leafJetPullback_eq] at hP
  have hz0 : P mon00 = 0 := congrFun hP 0
  have hz1 : P mon10 = 0 := congrFun hP 1
  have hz2 : P mon01 + P mon20 = 0 := congrFun hP 2
  have hz3 : P mon11 = 0 := congrFun hP 3
  have hz4 : P mon02 = 0 := congrFun hP 4
  rw [Submodule.mem_span_singleton]
  refine ⟨P mon01, ?_⟩
  ext α
  have hmem : α ∈ ({mon00, mon10, mon01, mon20, mon11, mon02} : Finset (MonomialIdx 2 2)) :=
    monomialIdx_two_two_eq_finset ▸ Finset.mem_univ α
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Pi.smul_apply, smul_eq_mul, hz0]
    simp [parabolaSection, mon00, mon01, mon20]
  · rw [Pi.smul_apply, smul_eq_mul, hz1]
    simp [parabolaSection, mon10, mon01, mon20]
  · simp [parabolaSection]
  · have hne : mon20 ≠ mon01 := by simp [mon20, mon01]
    simp only [Pi.smul_apply, smul_eq_mul, parabolaSection, hne, ↓reduceIte, mul_neg, mul_one]
    linear_combination -hz2
  · rw [Pi.smul_apply, smul_eq_mul, hz3]
    simp [parabolaSection, mon11, mon01, mon20]
  · rw [Pi.smul_apply, smul_eq_mul, hz4]
    simp [parabolaSection, mon02, mon01, mon20]

/-- Over any nontrivial commutative ring `K`, `LinearMap.ker leafJetPullback ≠ ⊥`. -/
theorem ker_leafJetPullback_ne_bot [Nontrivial K] :
    LinearMap.ker (leafJetPullback (K := K)) ≠ ⊥ := by
  intro hbot
  have hmem : (parabolaSection : MonomialIdx 2 2 → K) ∈ (⊥ : Submodule K (MonomialIdx 2 2 → K)) :=
    hbot ▸ parabolaSection_mem_ker_leafJetPullback
  exact parabolaSection_ne_zero ((Submodule.mem_bot K).mp hmem)

private def leafJetSection : (Fin 5 → K) →ₗ[K] (MonomialIdx 2 2 → K) :=
  LinearMap.pi fun α ↦
    if α = mon00 then LinearMap.proj 0
    else if α = mon10 then LinearMap.proj 1
    else if α = mon01 then LinearMap.proj 2
    else if α = mon11 then LinearMap.proj 3
    else if α = mon02 then LinearMap.proj 4
    else 0

private lemma leafJetPullback_leafJetSection (c : Fin 5 → K) :
    leafJetPullback (leafJetSection c) = c := by
  rw [leafJetPullback_eq]
  ext k
  fin_cases k
  · simp [leafJetSection]
  · simp [leafJetSection, mon10, mon00]
  · simp [leafJetSection, mon01, mon20, mon00, mon10, mon11, mon02]
  · simp [leafJetSection, mon11, mon00, mon10, mon01]
  · simp [leafJetSection, mon02, mon00, mon10, mon01, mon11]

/-- `leafJetPullback` is surjective onto `Fin 5 → K`. -/
theorem surjective_leafJetPullback : Function.Surjective (leafJetPullback (K := K)) :=
  fun c ↦ ⟨leafJetSection c, leafJetPullback_leafJetSection c⟩

/-- Decreasing curve-jet vanishing filtration along `(z, z²)` at `z = 0`. -/
def leafJetVanishingSubmodule (k : ℕ) : Submodule K (MonomialIdx 2 2 → K) :=
  ⨅ m : Fin 5,
    if m.1 < k then LinearMap.ker ((LinearMap.proj m).comp (leafJetPullback (K := K))) else ⊤

/-- Membership characterization for `leafJetVanishingSubmodule`. -/
@[scoped simp]
theorem mem_leafJetVanishingSubmodule_iff {k : ℕ} {P : MonomialIdx 2 2 → K} :
    P ∈ leafJetVanishingSubmodule k ↔ ∀ m : Fin 5, m.1 < k → leafJetPullback P m = 0 := by
  simp only [leafJetVanishingSubmodule, Submodule.mem_iInf]
  refine ⟨fun h m hm ↦ ?_, fun h m ↦ ?_⟩
  · have hm' := h m
    simp only [hm, ↓reduceIte, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply] at hm'
    exact hm'
  · split_ifs with hm
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
      exact h m hm
    · exact Submodule.mem_top

/-- At order `k = 0`, `leafJetVanishingSubmodule 0 = ⊤`. -/
@[simp]
theorem leafJetVanishingSubmodule_zero : leafJetVanishingSubmodule (K := K) 0 = ⊤ := by
  ext P
  simp [mem_leafJetVanishingSubmodule_iff]

/-- At order `k = 5`, `leafJetVanishingSubmodule 5 = LinearMap.ker leafJetPullback`. -/
theorem leafJetVanishingSubmodule_five :
    leafJetVanishingSubmodule (K := K) 5 = LinearMap.ker (leafJetPullback (K := K)) := by
  ext P
  rw [mem_leafJetVanishingSubmodule_iff, LinearMap.mem_ker]
  exact ⟨fun h ↦ funext fun m ↦ h m m.2, fun h m _ ↦ congrFun h m⟩
end LeafRing
section LeafField
variable {K : Type*} [Field K]
/-- Over a field `K`, `LinearMap.ker leafJetPullback` has dimension `1`. -/
theorem finrank_ker_leafJetPullback :
    Module.finrank K (LinearMap.ker (leafJetPullback (K := K))) = 1 := by
  rw [ker_leafJetPullback_eq_span]
  exact finrank_span_singleton parabolaSection_ne_zero

/-- Over a field `K`, `LinearMap.range leafJetPullback` has dimension `5`. -/
theorem finrank_range_leafJetPullback :
    Module.finrank K (LinearMap.range (leafJetPullback (K := K))) = 5 := by
  rw [LinearMap.range_eq_top.mpr surjective_leafJetPullback, finrank_top, Module.finrank_fin_fun]

/-- **Strict Graded-Rank Collapse along the Parabola Leaf**: each step `k < 5` has rank `1 < 2 < 3`,
while `leafJetVanishingSubmodule 5` retains positive dimension `1`. -/
theorem finrank_leafJetVanishingSubmodule_sub_succ {k : ℕ} (hk : k < 5) :
    Module.finrank K (leafJetVanishingSubmodule (K := K) k) -
      Module.finrank K (leafJetVanishingSubmodule (K := K) (k + 1)) = 1 ∧
      1 < Fintype.card (HomogMonomialIdx 2 1) ∧
      1 < Fintype.card (HomogMonomialIdx 2 2) ∧
      Module.finrank K (leafJetVanishingSubmodule (K := K) 5) = 1 := by
  let m₀ : Fin 5 := ⟨k, hk⟩
  let f : leafJetVanishingSubmodule (K := K) k →ₗ[K] K :=
    ((LinearMap.proj m₀).comp (leafJetPullback (K := K))).domRestrict
      (leafJetVanishingSubmodule (K := K) k)
  have hsurj : Function.Surjective f := by
    intro c
    let v : Fin 5 → K := fun m ↦ if m = m₀ then c else 0
    have hv_mem : leafJetSection v ∈ leafJetVanishingSubmodule (K := K) k := by
      rw [mem_leafJetVanishingSubmodule_iff]
      intro m hm
      rw [leafJetPullback_leafJetSection]
      have hne : m ≠ m₀ := fun heq ↦ (ne_of_lt hm) (congrArg Fin.val heq)
      simp only [v, hne, ↓reduceIte]
    refine ⟨⟨leafJetSection v, hv_mem⟩, ?_⟩
    change leafJetPullback (leafJetSection v) m₀ = c
    rw [leafJetPullback_leafJetSection]
    simp [v]
  have hker_map :
      (LinearMap.ker f).map (leafJetVanishingSubmodule (K := K) k).subtype =
        leafJetVanishingSubmodule (K := K) (k + 1) := by
    ext P
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨Q, hQ⟩, hkm₀, rfl⟩
      rw [LinearMap.mem_ker] at hkm₀
      change leafJetPullback Q m₀ = 0 at hkm₀
      change Q ∈ leafJetVanishingSubmodule (K := K) (k + 1)
      rw [mem_leafJetVanishingSubmodule_iff] at hQ ⊢
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact hQ m hlt
      · rwa [show m = m₀ from Fin.ext heq]
    · intro hP
      rw [mem_leafJetVanishingSubmodule_iff] at hP
      have hPk : P ∈ leafJetVanishingSubmodule (K := K) k :=
        mem_leafJetVanishingSubmodule_iff.mpr fun m hm ↦ hP m (Nat.lt_succ_of_lt hm)
      refine ⟨⟨P, hPk⟩, ?_, rfl⟩
      rw [LinearMap.mem_ker]
      exact hP m₀ (Nat.lt_succ_self k)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, CommSemiring.finrank_self] at hrn
  rw [← Submodule.finrank_map_subtype_eq (leafJetVanishingSubmodule (K := K) k) (LinearMap.ker f),
    hker_map] at hrn
  have hcard1 : Fintype.card (HomogMonomialIdx 2 1) = 2 := by
    rw [card_homogMonomialIdx]
    norm_num
  have hcard2 : Fintype.card (HomogMonomialIdx 2 2) = 3 := by
    rw [card_homogMonomialIdx]
    norm_num
  have hfin5 : Module.finrank K (leafJetVanishingSubmodule (K := K) 5) = 1 := by
    rw [leafJetVanishingSubmodule_five, finrank_ker_leafJetPullback]
  exact ⟨by omega, by omega, by omega, hfin5⟩
end LeafField
end ParabolaLeafCounterexample
end Arakelov.JetFiltrationSlope
