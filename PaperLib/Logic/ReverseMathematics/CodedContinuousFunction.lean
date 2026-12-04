module

public import PaperLib.Logic.ReverseMathematics.BaireContinuity
public import PaperLib.Logic.ReverseMathematics.CodedMetricSpace

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Continuous Functions, Uniform Moduli, and Metric Discontinuity on Coded Spaces

This module develops functions, continuity, uniform continuity moduli, and metric-to-Baire
discontinuity bridges for coded complete separable metric spaces (`CodedCSMS`) over extensional
finite-type structures `TypeStructure`:

- **Maps and continuity on coded metric spaces**: `MapsPoints`, `RespectsPointEq`, `IsMap`,
  `IsInj`, `IsSurj`, `IsBij`, sequential continuity `IsSeqCont`, $\varepsilon$-$\delta$
  continuity `IsCont`, moduli of uniform continuity `IsModulusUniformCont`, and the uniform
  modulus principle `ModelsModulusM` (`(M)`).
- **Metric congruence and order laws**: monotonicity of `BaseDistLePow2`, `DistGtPow2`, and
  `DistLePow2`; slack stability and point-equality congruence for `DistGt` and `DistGtPow2`;
  and triangle amplification `distLtPow2_of_distLePow2_succ_of_distLtPow2_add_three`.
- **Metric discontinuity implies $(\exists^2)$**: uniform `opDistGtPow2Wit` witness extraction,
  constructing a discontinuous type-$2$ Baire functional from a sequence witnessing sequential
  discontinuity (`modelsExists2_of_distGtPow2_seq`), and deriving Kleene's $(\exists^2)$ from
  any non-sequentially-continuous map (`modelsExists2_of_not_isSeqCont`).

## Main declarations

- `TypeStructure.CodedCSMS.MapsPoints`, `TypeStructure.CodedCSMS.RespectsPointEq`,
  `TypeStructure.CodedCSMS.IsMap`, `TypeStructure.CodedCSMS.IsInj`,
  `TypeStructure.CodedCSMS.IsSurj`, `TypeStructure.CodedCSMS.IsBij`.
- `TypeStructure.CodedCSMS.IsSeqCont`, `TypeStructure.CodedCSMS.IsCont`,
  `TypeStructure.CodedCSMS.IsModulusUniformCont`, `TypeStructure.ModelsModulusM`.
- `TypeStructure.CodedCSMS.BaseDistLePow2.mono`, `TypeStructure.CodedCSMS.distGtPow2_mono`,
  `TypeStructure.CodedCSMS.distLePow2_mono`, `TypeStructure.CodedCSMS.distGt_congr_left`,
  `TypeStructure.CodedCSMS.distGt_congr_right`, `TypeStructure.CodedCSMS.distGtPow2_congr_left`,
  `TypeStructure.CodedCSMS.distGtPow2_congr_right`, `TypeStructure.CodedCSMS.distLe_congr_left`,
  `TypeStructure.CodedCSMS.distLe_congr_right`, `TypeStructure.CodedCSMS.distLePow2_congr_left`,
  `TypeStructure.CodedCSMS.distLePow2_congr_right`,
  `TypeStructure.CodedCSMS.distLtPow2_of_distLePow2_succ_of_distLtPow2_add_three`.
- `TypeStructure.CodedCSMS.IsCont.respectsPointEq`, `TypeStructure.CodedCSMS.IsCont.isMap`,
  `TypeStructure.CodedCSMS.IsCont.isSeqCont`, `TypeStructure.CodedCSMS.IsModulusUniformCont.isCont`,
  `TypeStructure.CodedCSMS.IsSeqCont.of_mapsPoints_tendsto`,
  `TypeStructure.CodedCSMS.isSeqCont_iff_tendstoMetric_compSeq`.
- `TypeStructure.CodedCSMS.evalNat1_opDistGtPow2Wit_add_four_of_distGtPow2`,
  `TypeStructure.CodedCSMS.modelsExists2_of_distGtPow2_seq`,
  `TypeStructure.CodedCSMS.modelsExists2_of_not_isSeqCont`.

-
  (`\label{sec:rm-coded-cont}`):
  - S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press
    (2009), Sections II.6 and IV.2.
  - U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001*, Lecture Notes
    in Logic, vol. 21, ASL, 2005, Proposition 3.7.
-/

public section

open scoped SimpleType

namespace TypeStructure

namespace CodedCSMS

section MapsAndContinuityDefs

variable {M : TypeStructure} (X Y : CodedCSMS M)

/-- Predicate asserting that `f` maps every point code of `X` to a point code of `Y`. -/
def MapsPoints (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x → Y.IsPoint (M.app f x)

@[simp] theorem mapsPoints_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.MapsPoints Y f ↔
      ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x → Y.IsPoint (M.app f x) := Iff.rfl

/-- Predicate asserting that `f` sends point-equivalent inputs in `X` to point-equivalent outputs
in `Y`. -/
def RespectsPointEq (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ x y : M.carrier (.base ⇒ .base),
    X.IsPoint x → X.IsPoint y → X.PointEq x y → Y.PointEq (M.app f x) (M.app f y)

@[simp] theorem respectsPointEq_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.RespectsPointEq Y f ↔
      ∀ x y : M.carrier (.base ⇒ .base),
        X.IsPoint x → X.IsPoint y → X.PointEq x y → Y.PointEq (M.app f x) (M.app f y) := Iff.rfl

/-- A well-defined map $f : X \to Y$ between coded metric spaces preserves point predicates and
point equality. -/
def IsMap (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.MapsPoints Y f ∧ X.RespectsPointEq Y f

@[simp] theorem isMap_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsMap Y f ↔ X.MapsPoints Y f ∧ X.RespectsPointEq Y f := Iff.rfl

/-- Injective map $f : X \to Y$ between coded complete separable metric spaces. -/
def IsInj (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.IsMap Y f ∧ ∀ x y : M.carrier (.base ⇒ .base),
    X.IsPoint x → X.IsPoint y → Y.PointEq (M.app f x) (M.app f y) → X.PointEq x y

@[simp] theorem isInj_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsInj Y f ↔ X.IsMap Y f ∧ ∀ x y : M.carrier (.base ⇒ .base),
      X.IsPoint x → X.IsPoint y → Y.PointEq (M.app f x) (M.app f y) → X.PointEq x y := Iff.rfl

/-- Surjective map $f : X \to Y$ between coded complete separable metric spaces. -/
def IsSurj (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.IsMap Y f ∧ ∀ y : M.carrier (.base ⇒ .base),
    Y.IsPoint y → ∃ x : M.carrier (.base ⇒ .base), X.IsPoint x ∧ Y.PointEq (M.app f x) y

@[simp] theorem isSurj_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsSurj Y f ↔ X.IsMap Y f ∧ ∀ y : M.carrier (.base ⇒ .base),
      Y.IsPoint y → ∃ x : M.carrier (.base ⇒ .base), X.IsPoint x ∧ Y.PointEq (M.app f x) y :=
  Iff.rfl

/-- Bijection $f : X \to Y$ between coded complete separable metric spaces. -/
def IsBij (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.IsInj Y f ∧ X.IsSurj Y f

@[simp] theorem isBij_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsBij Y f ↔ X.IsInj Y f ∧ X.IsSurj Y f := Iff.rfl

/-- Sequential continuity of a map $f : X \to Y$ on internal convergent sequences in `M`. -/
def IsSeqCont (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.MapsPoints Y f ∧ X.RespectsPointEq Y f ∧
    ∀ (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
      (∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) →
      X.IsPoint x → X.TendstoMetric P x →
      ∀ m : M.natCarrier, ∃ N : M.natCarrier, ∀ n : M.natCarrier, N ≤ n →
        Y.DistLtPow2 (M.app f (M.app P (M.ofNat n))) (M.app f x) m

theorem isSeqCont_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsSeqCont Y f ↔ X.MapsPoints Y f ∧ X.RespectsPointEq Y f ∧
      ∀ (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
        (∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) →
        X.IsPoint x → X.TendstoMetric P x →
        ∀ m : M.natCarrier, ∃ N : M.natCarrier, ∀ n : M.natCarrier, N ≤ n →
          Y.DistLtPow2 (M.app f (M.app P (M.ofNat n))) (M.app f x) m := Iff.rfl

/-- Dyadic $\varepsilon$-$\delta$ continuity of a map $f : X \to Y$. -/
def IsCont (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  X.MapsPoints Y f ∧
    ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x → ∀ m : M.natCarrier,
      ∃ n : M.natCarrier, ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z →
        X.DistLtPow2 x z n → Y.DistLtPow2 (M.app f x) (M.app f z) m

theorem isCont_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsCont Y f ↔ X.MapsPoints Y f ∧
      ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x → ∀ m : M.natCarrier,
        ∃ n : M.natCarrier, ∀ z : M.carrier (.base ⇒ .base), X.IsPoint z →
          X.DistLtPow2 x z n → Y.DistLtPow2 (M.app f x) (M.app f z) m := Iff.rfl

/-- Predicate asserting that `h : 0 ⇒ 0` is a modulus of uniform continuity for $f : X \to Y$
(Simpson IV.2.1): $d_X(x, y) < 2^{-h(k)} \implies d_Y(f(x), f(y)) < 2^{-k}$. -/
def IsModulusUniformCont (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (h : M.carrier (.base ⇒ .base)) : Prop :=
  ∀ k : M.natCarrier, ∀ x y : M.carrier (.base ⇒ .base),
    X.IsPoint x → X.IsPoint y → X.DistLtPow2 x y (M.evalNat1 h k) →
    Y.DistLtPow2 (M.app f x) (M.app f y) k

@[simp] theorem isModulusUniformCont_iff {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    {h : M.carrier (.base ⇒ .base)} :
    X.IsModulusUniformCont Y f h ↔
      ∀ k : M.natCarrier, ∀ x y : M.carrier (.base ⇒ .base),
        X.IsPoint x → X.IsPoint y → X.DistLtPow2 x y (M.evalNat1 h k) →
        Y.DistLtPow2 (M.app f x) (M.app f y) k := Iff.rfl

end MapsAndContinuityDefs

section MetricOrderAndCongruence

variable {M : TypeStructure} (X Y : CodedCSMS M)

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem lt_of_mul_lt_pos_left {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : c * a < c * b) : a < b :=
  lt_of_mul_lt_pos_right (by rwa [mul_comm a c, mul_comm b c])

private theorem exp2_three_pos : (0 : M.natCarrier) < 8 := by
  have h := ExpArith.exp2_pos (3 : M.natCarrier)
  rwa [show (3 : M.natCarrier) = 1 + 1 + 1 by ring, ExpArith.exp2_succ_eq_two_mul,
    ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_one,
    show 2 * (2 * (2 : M.natCarrier)) = 8 by ring] at h

private theorem exp2_add_three (k : M.natCarrier) :
    ExpArith.exp2 (k + 3) = 8 * ExpArith.exp2 k := by
  rw [show (3 : M.natCarrier) = 1 + 1 + 1 by ring, ← add_assoc, ← add_assoc,
    ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul]
  ring

theorem BaseDistLePow2.mono {X : CodedCSMS M} {a b j j' : M.natCarrier} (hjj : j' ≤ j)
    (h : X.BaseDistLePow2 a b j) : X.BaseDistLePow2 a b j' := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hjj
  rw [X.baseDistLePow2_iff] at h ⊢
  intro k
  by_contra hlt
  have hge := ExpArith.add_one_le_iff.mpr (not_le.mp hlt)
  have hd : 1 ≤ ExpArith.exp2 d := one_le_of_ne_zero (ne_of_gt (ExpArith.exp2_pos d))
  have h1 : ExpArith.exp2 k + ExpArith.exp2 (j' + d) < X.u a b k * ExpArith.exp2 (j' + d) := by
    calc ExpArith.exp2 k + ExpArith.exp2 (j' + d)
        < ExpArith.exp2 k + ExpArith.exp2 (j' + d) + 1 := ExpArith.lt_add_one _
      _ ≤ ExpArith.exp2 k * ExpArith.exp2 d + ExpArith.exp2 j' * ExpArith.exp2 d +
            ExpArith.exp2 d := by
          rw [ExpArith.exp2_add j' d]
          exact add_le_add (add_le_add (le_mul_of_one_le_right zero_le hd) le_rfl) hd
      _ = (ExpArith.exp2 k + ExpArith.exp2 j' + 1) * ExpArith.exp2 d := by ring
      _ ≤ (X.u a b k * ExpArith.exp2 j') * ExpArith.exp2 d :=
          mul_le_mul_of_nonneg_right hge zero_le
      _ = X.u a b k * ExpArith.exp2 (j' + d) := by rw [ExpArith.exp2_add, mul_assoc]
  exact not_le_of_gt h1 (h k)

theorem distGtPow2_mono {X : CodedCSMS M} {x y : M.carrier (.base ⇒ .base)} {m n : M.natCarrier}
    (hmn : m ≤ n) (h : X.DistGtPow2 x y m) : X.DistGtPow2 x y n := by
  rw [X.distGtPow2_iff] at h ⊢
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, rfl⟩ := exists_add_of_le hmn
  refine ⟨k, ?_⟩
  have hd : 1 ≤ ExpArith.exp2 d := one_le_of_ne_zero (ne_of_gt (ExpArith.exp2_pos d))
  calc ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 (m + d)
      ≤ ExpArith.exp2 (k + 3) * ExpArith.exp2 d + 8 * (ExpArith.exp2 m * ExpArith.exp2 d) := by
        rw [ExpArith.exp2_add m d]
        exact add_le_add (le_mul_of_one_le_right zero_le hd) le_rfl
    _ = (ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 m) * ExpArith.exp2 d := by ring
    _ < (X.dNum x y k * ExpArith.exp2 m) * ExpArith.exp2 d :=
        mul_lt_mul_of_pos_right hk (ExpArith.exp2_pos d)
    _ = X.dNum x y k * ExpArith.exp2 (m + d) := by rw [ExpArith.exp2_add, mul_assoc]

theorem distLePow2_mono {X : CodedCSMS M} {x y : M.carrier (.base ⇒ .base)} {m n : M.natCarrier}
    (hmn : m ≤ n) (h : X.DistLePow2 x y n) : X.DistLePow2 x y m := by
  rw [X.distLePow2_iff] at h ⊢
  exact fun hg ↦ h (distGtPow2_mono hmn hg)

private theorem dNum_gt_slack_step {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) {k N D : M.natCarrier} (hD : 0 < D)
    (hk : N * ExpArith.exp2 (k + 3) + 8 * D < X.dNum x y k * D)
    (hyz : X.DistLtPow2 y z (k + 4 + D)) :
    ∃ L : M.natCarrier, N * ExpArith.exp2 (L + 3) + 8 * D < X.dNum x z L * D := by
  rw [X.distLtPow2_iff] at hyz
  obtain ⟨k₂, hk₂⟩ := hyz
  set L := max k k₂ + 19 * D * ExpArith.exp2 (max k k₂ + 3)
  have hkL : k ≤ L := le_trans (le_max_left k k₂) le_self_add
  have hk₂L : k₂ ≤ L := le_trans (le_max_right k k₂) le_self_add
  have hc₁ := (X.dNum_cauchy hx hy hkL).1
  have hc₂ := (X.dNum_cauchy hy hz hk₂L).2
  have hgap := ExpArith.add_one_le_iff.mpr hk
  have h18 : 18 * D * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := by
    have hk_le : ExpArith.exp2 (k + 3) ≤ ExpArith.exp2 (max k k₂ + 3) :=
      ExpArith.exp2_mono (add_le_add (le_max_left k k₂) le_rfl)
    have hD_pos : 0 < D * ExpArith.exp2 (k + 3) := mul_pos hD (ExpArith.exp2_pos _)
    calc 18 * D * ExpArith.exp2 (k + 3)
        < 18 * D * ExpArith.exp2 (k + 3) + D * ExpArith.exp2 (k + 3) :=
          lt_add_of_pos_right _ hD_pos
      _ = 19 * D * ExpArith.exp2 (k + 3) := by ring
      _ ≤ 19 * D * ExpArith.exp2 (max k k₂ + 3) := mul_le_mul_of_nonneg_left hk_le zero_le
      _ ≤ L := le_add_self
      _ ≤ L + 3 := le_self_add
      _ < ExpArith.exp2 (L + 3) := ExpArith.lt_exp2 _
  have hyz_bound : 2 * X.dNum y z L * D * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := by
    have hm_ge : 2 * D * ExpArith.exp2 (k + 3) ≤ ExpArith.exp2 (k + 4 + D) := by
      have heq : ExpArith.exp2 (k + 4 + D) = 2 * ExpArith.exp2 D * ExpArith.exp2 (k + 3) := by
        rw [show k + 4 + D = (D + 1) + (k + 3) by ring, ExpArith.exp2_add (D + 1) (k + 3),
          ExpArith.exp2_succ_eq_two_mul]
      rw [heq]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_lt (ExpArith.lt_exp2 D)) zero_le) zero_le
    refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k₂ + 3)) ?_
    calc (2 * X.dNum y z L * D * ExpArith.exp2 (k + 3)) * ExpArith.exp2 (k₂ + 3)
        = (X.dNum y z L * ExpArith.exp2 (k₂ + 3)) * (2 * D * ExpArith.exp2 (k + 3)) := by ring
      _ ≤ ((X.dNum y z k₂ + 8) * ExpArith.exp2 (L + 3)) * ExpArith.exp2 (k + 4 + D) :=
          mul_le_mul hc₂ hm_ge zero_le zero_le
      _ = ((X.dNum y z k₂ + 8) * ExpArith.exp2 (k + 4 + D)) * ExpArith.exp2 (L + 3) := by ring
      _ < ExpArith.exp2 (k₂ + 3) * ExpArith.exp2 (L + 3) :=
          mul_lt_mul_of_pos_right hk₂ (ExpArith.exp2_pos _)
      _ = ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) := by ring
  have hsum : (9 * D + X.dNum y z L * D) * ExpArith.exp2 (k + 3) < ExpArith.exp2 (L + 3) := by
    refine lt_of_mul_lt_pos_left (c := (2 : M.natCarrier)) ?_
    calc 2 * ((9 * D + X.dNum y z L * D) * ExpArith.exp2 (k + 3))
        = 18 * D * ExpArith.exp2 (k + 3) +
            2 * X.dNum y z L * D * ExpArith.exp2 (k + 3) := by ring
      _ < ExpArith.exp2 (L + 3) + ExpArith.exp2 (L + 3) := add_lt_add h18 hyz_bound
      _ = 2 * ExpArith.exp2 (L + 3) := by ring
  refine ⟨L, ?_⟩
  by_contra hle
  have hge := not_lt.mp hle
  have htri : X.dNum x y L ≤ X.dNum x z L + X.dNum y z L + 1 := by
    rw [X.dNum_symm hy hz L]; exact X.dNum_triangle hx hz hy L
  set A := N * ExpArith.exp2 (k + 3) * ExpArith.exp2 (L + 3) + 8 * D * ExpArith.exp2 (L + 3)
  have hbad : A + ExpArith.exp2 (L + 3) < A + ExpArith.exp2 (L + 3) := calc
    A + ExpArith.exp2 (L + 3)
      = (N * ExpArith.exp2 (k + 3) + 8 * D + 1) * ExpArith.exp2 (L + 3) := by dsimp [A]; ring
    _ ≤ (X.dNum x y k * D) * ExpArith.exp2 (L + 3) := mul_le_mul_of_nonneg_right hgap zero_le
    _ = (X.dNum x y k * ExpArith.exp2 (L + 3)) * D := by ring
    _ ≤ (X.dNum x y L * ExpArith.exp2 (k + 3) + 8 * ExpArith.exp2 (L + 3)) * D :=
        mul_le_mul_of_nonneg_right hc₁ zero_le
    _ = (X.dNum x y L * D) * ExpArith.exp2 (k + 3) + 8 * D * ExpArith.exp2 (L + 3) := by ring
    _ ≤ ((X.dNum x z L + X.dNum y z L + 1) * D) * ExpArith.exp2 (k + 3) +
          8 * D * ExpArith.exp2 (L + 3) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htri zero_le) zero_le) le_rfl
    _ = (X.dNum x z L * D + (D + X.dNum y z L * D)) * ExpArith.exp2 (k + 3) +
          8 * D * ExpArith.exp2 (L + 3) := by ring
    _ ≤ ((N * ExpArith.exp2 (L + 3) + 8 * D) + (D + X.dNum y z L * D)) * ExpArith.exp2 (k + 3) +
          8 * D * ExpArith.exp2 (L + 3) :=
        add_le_add (mul_le_mul_of_nonneg_right (add_le_add hge le_rfl) zero_le) le_rfl
    _ = A + (9 * D + X.dNum y z L * D) * ExpArith.exp2 (k + 3) := by dsimp [A]; ring
    _ < A + ExpArith.exp2 (L + 3) := add_lt_add_of_le_of_lt le_rfl hsum
  exact lt_irrefl _ hbad

theorem distGt_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {r : M.natCarrier}
    (h : X.DistGt x y r) : X.DistGt x z r := by
  rw [X.distGt_iff] at h ⊢
  obtain ⟨k, hk⟩ := h
  exact X.dNum_gt_slack_step hx hy hz (qDen_pos r) hk ((X.pointEq_iff).mp hyz (k + 4 + qDen r))

theorem distGt_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {r : M.natCarrier}
    (h : X.DistGt x z r) : X.DistGt y z r :=
  X.distGt_symm hz hy (X.distGt_congr_right hz hx hy hxy (X.distGt_symm hx hz h))

theorem distGtPow2_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {m : M.natCarrier}
    (h : X.DistGtPow2 x y m) : X.DistGtPow2 x z m := by
  rw [X.distGtPow2_iff] at h ⊢
  obtain ⟨k, hk⟩ := h
  obtain ⟨L, hL⟩ := X.dNum_gt_slack_step (N := 1) hx hy hz (ExpArith.exp2_pos m)
    (by simpa only [one_mul] using hk) ((X.pointEq_iff).mp hyz (k + 4 + ExpArith.exp2 m))
  exact ⟨L, by simpa only [one_mul] using hL⟩

theorem distGtPow2_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {m : M.natCarrier}
    (h : X.DistGtPow2 x z m) : X.DistGtPow2 y z m :=
  X.distGtPow2_symm hz hy (X.distGtPow2_congr_right hz hx hy hxy (X.distGtPow2_symm hx hz h))

theorem distLe_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {r : M.natCarrier}
    (h : X.DistLe x y r) : X.DistLe x z r := by
  rw [X.distLe_iff] at h ⊢
  exact fun hg ↦ h (X.distGt_congr_right hx hz hy (X.pointEq_symm hy hz hyz) hg)

theorem distLe_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {r : M.natCarrier}
    (h : X.DistLe x z r) : X.DistLe y z r := by
  rw [X.distLe_iff] at h ⊢
  exact fun hg ↦ h (X.distGt_congr_left hy hx hz (X.pointEq_symm hx hy hxy) hg)

theorem distLePow2_congr_right {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hyz : X.PointEq y z) {m : M.natCarrier}
    (h : X.DistLePow2 x y m) : X.DistLePow2 x z m := by
  rw [X.distLePow2_iff] at h ⊢
  exact fun hg ↦ h (X.distGtPow2_congr_right hx hz hy (X.pointEq_symm hy hz hyz) hg)

theorem distLePow2_congr_left {x y z : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hy : X.IsPoint y) (hz : X.IsPoint z) (hxy : X.PointEq x y) {m : M.natCarrier}
    (h : X.DistLePow2 x z m) : X.DistLePow2 y z m := by
  rw [X.distLePow2_iff] at h ⊢
  exact fun hg ↦ h (X.distGtPow2_congr_left hy hx hz (X.pointEq_symm hx hy hxy) hg)

theorem distLtPow2_of_distLePow2_succ_of_distLtPow2_add_three
    {a b c : M.carrier (.base ⇒ .base)} (ha : X.IsPoint a) (hb : X.IsPoint b) (hc : X.IsPoint c)
    {m : M.natCarrier} (h₁ : X.DistLePow2 a b (m + 1)) (h₂ : X.DistLtPow2 b c (m + 3)) :
    X.DistLtPow2 a c m := by
  rw [X.distLtPow2_iff] at h₂ ⊢
  obtain ⟨k₂, hk₂⟩ := h₂
  set E := ExpArith.exp2 (m + 3)
  set L := k₂ + 17 * E * ExpArith.exp2 (k₂ + 3) + 1
  have hk₂L : k₂ ≤ L := le_trans (le_self_add : k₂ ≤ k₂ + 17 * E * ExpArith.exp2 (k₂ + 3))
    le_self_add
  have hc₂ := (X.dNum_cauchy hb hc hk₂L).2
  have hE_eq : E = 4 * ExpArith.exp2 (m + 1) := by
    dsimp only [E]
    rw [show m + 3 = (m + 1) + 1 + 1 by ring, ExpArith.exp2_succ_eq_two_mul,
      ExpArith.exp2_succ_eq_two_mul]
    ring
  have hE8_eq : E = 8 * ExpArith.exp2 m := by
    dsimp only [E]; exact exp2_add_three m
  have hab_no : X.dNum a b L * E ≤ 4 * ExpArith.exp2 (L + 3) + 8 * E := by
    have hno : X.dNum a b L * ExpArith.exp2 (m + 1) ≤
        ExpArith.exp2 (L + 3) + 8 * ExpArith.exp2 (m + 1) :=
      not_lt.mp fun hgt ↦ (X.distLePow2_iff).mp h₁ ((X.distGtPow2_iff).mpr ⟨L, hgt⟩)
    calc X.dNum a b L * E = 4 * (X.dNum a b L * ExpArith.exp2 (m + 1)) := by rw [hE_eq]; ring
      _ ≤ 4 * (ExpArith.exp2 (L + 3) + 8 * ExpArith.exp2 (m + 1)) :=
          mul_le_mul_of_nonneg_left hno zero_le
      _ = 4 * ExpArith.exp2 (L + 3) + 8 * E := by rw [hE_eq]; ring
  have h17 : 17 * E * ExpArith.exp2 (k₂ + 3) < ExpArith.exp2 (L + 3) := by
    have hL : 17 * E * ExpArith.exp2 (k₂ + 3) < L := by
      dsimp only [L]
      exact lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)
    exact lt_trans hL (lt_of_le_of_lt le_self_add (ExpArith.lt_exp2 (L + 3)))
  have hgap := ExpArith.add_one_le_iff.mpr hk₂
  have htri : X.dNum a c L + 8 ≤ X.dNum a b L + X.dNum b c L + 9 := by
    rw [show X.dNum a b L + X.dNum b c L + 9 = (X.dNum a b L + X.dNum b c L + 1) + 8 by ring]
    exact add_le_add_left (X.dNum_triangle ha hb hc L) 8
  refine ⟨L, lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k₂ + 3))
    (lt_of_mul_lt_pos_left (c := (8 : M.natCarrier)) ?_)⟩
  calc 8 * ((X.dNum a c L + 8) * ExpArith.exp2 m * ExpArith.exp2 (k₂ + 3))
      = (X.dNum a c L + 8) * E * ExpArith.exp2 (k₂ + 3) := by rw [hE8_eq]; ring
    _ ≤ (X.dNum a b L + X.dNum b c L + 9) * E * ExpArith.exp2 (k₂ + 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htri zero_le) zero_le
    _ = (X.dNum a b L * E) * ExpArith.exp2 (k₂ + 3) +
          (X.dNum b c L * ExpArith.exp2 (k₂ + 3)) * E + 9 * E * ExpArith.exp2 (k₂ + 3) := by ring
    _ ≤ (4 * ExpArith.exp2 (L + 3) + 8 * E) * ExpArith.exp2 (k₂ + 3) +
          ((X.dNum b c k₂ + 8) * ExpArith.exp2 (L + 3)) * E +
          9 * E * ExpArith.exp2 (k₂ + 3) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hab_no zero_le)
          (mul_le_mul_of_nonneg_right hc₂ zero_le)) le_rfl
    _ = 4 * ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) +
          ((X.dNum b c k₂ + 8) * E) * ExpArith.exp2 (L + 3) +
          17 * E * ExpArith.exp2 (k₂ + 3) := by ring
    _ < 4 * ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) +
          ((X.dNum b c k₂ + 8) * E) * ExpArith.exp2 (L + 3) + ExpArith.exp2 (L + 3) :=
        add_lt_add_of_le_of_lt le_rfl h17
    _ = 4 * ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) +
          ((X.dNum b c k₂ + 8) * E + 1) * ExpArith.exp2 (L + 3) := by ring
    _ ≤ 4 * ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3) +
          ExpArith.exp2 (k₂ + 3) * ExpArith.exp2 (L + 3) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hgap zero_le)
    _ = 5 * (ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3)) := by ring
    _ < 8 * (ExpArith.exp2 (L + 3) * ExpArith.exp2 (k₂ + 3)) := by
        rw [show (8 : M.natCarrier) = 5 + 3 by ring, add_mul]
        exact lt_add_of_pos_right _ (mul_pos (by
          rw [show (3 : M.natCarrier) = 1 + 1 + 1 by ring]
          exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
          (mul_pos (ExpArith.exp2_pos _) (ExpArith.exp2_pos _)))

end MetricOrderAndCongruence

section ContinuityImplications

variable {M : TypeStructure} {X Y : CodedCSMS M}

theorem IsCont.respectsPointEq {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hf : X.IsCont Y f) : X.RespectsPointEq Y f := fun _ _ hx hy hxy ↦
  (Y.pointEq_iff).mpr fun m ↦
    let ⟨n, hn⟩ := hf.2 _ hx m
    hn _ hy ((X.pointEq_iff).mp hxy n)

theorem IsCont.isMap {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hf : X.IsCont Y f) : X.IsMap Y f := ⟨hf.1, hf.respectsPointEq⟩

theorem IsCont.isSeqCont {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hf : X.IsCont Y f) : X.IsSeqCont Y f := by
  refine ⟨hf.1, hf.respectsPointEq, fun P x hP hx hT m ↦ ?_⟩
  obtain ⟨n, hn⟩ := hf.2 x hx m
  obtain ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hT n
  exact ⟨N, fun k hk ↦ Y.distLtPow2_symm (hf.1 x hx) (hf.1 _ (hP k))
    (hn _ (hP k) (X.distLtPow2_symm (hP k) hx (hN k hk)))⟩

theorem IsModulusUniformCont.isCont {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    {h : M.carrier (.base ⇒ .base)} (hm : X.MapsPoints Y f)
    (hu : X.IsModulusUniformCont Y f h) : X.IsCont Y f :=
  ⟨hm, fun x hx m ↦ ⟨M.evalNat1 h m, fun z hz hxz ↦ hu m x z hx hz hxz⟩⟩

theorem IsSeqCont.of_mapsPoints_tendsto (hC : M.HasCombinators)
    {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} (hmap : X.MapsPoints Y f)
    (hres : X.RespectsPointEq Y f)
    (htend : ∀ (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
      (∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) →
      X.IsPoint x → X.TendstoMetric P x → Y.TendstoMetric (compSeq hC f P) (M.app f x)) :
    X.IsSeqCont Y f := by
  refine ⟨hmap, hres, fun P x hP hx hT m ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Y.tendstoMetric_iff).mp (htend P x hP hx hT) m
  exact ⟨N, fun n hn ↦ by simpa only [app_compSeq] using hN n hn⟩

theorem isSeqCont_iff_tendstoMetric_compSeq (hC : M.HasCombinators)
    {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    X.IsSeqCont Y f ↔ X.MapsPoints Y f ∧ X.RespectsPointEq Y f ∧
      ∀ (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
        (∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) →
        X.IsPoint x → X.TendstoMetric P x → Y.TendstoMetric (compSeq hC f P) (M.app f x) := by
  simp only [isSeqCont_iff, tendstoMetric_iff, app_compSeq]

end ContinuityImplications

section DiscontinuityBridge

private theorem evalNat1_opNot01_eqInd_eq_one_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.evalNat1 (opNot01 hC hA) (M.toNat (M.app (M.app (opEqInd hA) (M.ofNat a))
      (M.ofNat b))) = 1 ↔ a ≠ b := by
  rw [evalNat1_opNot01_eq_one_iff, eval_opEqInd_eq_zero_iff]

private theorem evalNat1_opNot01_eqInd_eq_zero_iff {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (a b : M.natCarrier) :
    M.evalNat1 (opNot01 hC hA) (M.toNat (M.app (M.app (opEqInd hA) (M.ofNat a))
      (M.ofNat b))) = 0 ↔ a = b := by
  rw [evalNat1_opNot01_eq_zero_iff]
  have hle := eval_opEqInd_le hA a b
  exact ⟨fun hnz ↦ (eval_opEqInd_eq_one_iff hA a b).mp (eq_one_of_le_one_of_ne_zero hle hnz),
    fun hab ↦ by rw [(eval_opEqInd_eq_one_iff hA a b).mpr hab]; exact one_ne_zero⟩

/-- Uniform witness stability: any strict metric separation $d_Y(y_1, y_2) > 2^{-m_0}$ is
witnessed at the fixed precision $m_0 + 4$ by `Y.opDistGtPow2Wit` tested at $2^{-(m_0 + 2)}$. -/
theorem evalNat1_opDistGtPow2Wit_add_four_of_distGtPow2 {M : TypeStructure} (Y : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) {y₁ y₂ : M.carrier (.base ⇒ .base)}
    (hy₁ : Y.IsPoint y₁) (hy₂ : Y.IsPoint y₂) {m₀ : M.natCarrier}
    (hgt : Y.DistGtPow2 y₁ y₂ m₀) :
    M.evalNat1 (M.app (M.app (M.app (Y.opDistGtPow2Wit hC hA) y₁) y₂)
      (M.ofNat (m₀ + 2))) (m₀ + 4) = 0 := by
  rw [Y.evalNat1_opDistGtPow2Wit_eq_zero_iff]
  rw [Y.distGtPow2_iff] at hgt
  obtain ⟨k, hk⟩ := hgt
  set E := ExpArith.exp2 m₀
  have hE2 : ExpArith.exp2 (m₀ + 2) = 4 * E := by
    dsimp only [E]
    rw [show m₀ + 2 = m₀ + 1 + 1 by ring, ExpArith.exp2_succ_eq_two_mul,
      ExpArith.exp2_succ_eq_two_mul]
    ring
  have hE7 : ExpArith.exp2 ((m₀ + 4) + 3) = 128 * E := by
    dsimp only [E]
    rw [exp2_add_three (m₀ + 4), ExpArith.exp2_add m₀ 4]
    have he4 : (ExpArith.exp2 4 : M.natCarrier) = 16 := by
      rw [show (4 : M.natCarrier) = 1 + 1 + 1 + 1 by ring, ExpArith.exp2_succ_eq_two_mul,
        ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_succ_eq_two_mul, ExpArith.exp2_one]
      ring
    rw [he4]; ring
  have hE_pos : 0 < E := ExpArith.exp2_pos m₀
  have h512 : 512 * E < Y.dNum y₁ y₂ (m₀ + 4) * ExpArith.exp2 (m₀ + 2) + 32 * E := by
    rcases le_total k (m₀ + 4) with hkm | hmk
    · have hc := (Y.dNum_cauchy hy₁ hy₂ hkm).1
      have hgt1 : ExpArith.exp2 ((m₀ + 4) + 3) < Y.dNum y₁ y₂ (m₀ + 4) * E := by
        by_contra hle
        have hle' := not_lt.mp hle
        have hbad : (ExpArith.exp2 (k + 3) + 8 * E) * ExpArith.exp2 ((m₀ + 4) + 3) <
            (ExpArith.exp2 (k + 3) + 8 * E) * ExpArith.exp2 ((m₀ + 4) + 3) := calc
          (ExpArith.exp2 (k + 3) + 8 * E) * ExpArith.exp2 ((m₀ + 4) + 3)
            < (Y.dNum y₁ y₂ k * E) * ExpArith.exp2 ((m₀ + 4) + 3) :=
              mul_lt_mul_of_pos_right hk (ExpArith.exp2_pos _)
          _ = (Y.dNum y₁ y₂ k * ExpArith.exp2 ((m₀ + 4) + 3)) * E := by ring
          _ ≤ (Y.dNum y₁ y₂ (m₀ + 4) * ExpArith.exp2 (k + 3) +
                8 * ExpArith.exp2 ((m₀ + 4) + 3)) * E := mul_le_mul_of_nonneg_right hc zero_le
          _ = (Y.dNum y₁ y₂ (m₀ + 4) * E) * ExpArith.exp2 (k + 3) +
                8 * E * ExpArith.exp2 ((m₀ + 4) + 3) := by ring
          _ ≤ ExpArith.exp2 ((m₀ + 4) + 3) * ExpArith.exp2 (k + 3) +
                8 * E * ExpArith.exp2 ((m₀ + 4) + 3) :=
              add_le_add (mul_le_mul_of_nonneg_right hle' zero_le) le_rfl
          _ = (ExpArith.exp2 (k + 3) + 8 * E) * ExpArith.exp2 ((m₀ + 4) + 3) := by ring
        exact lt_irrefl _ hbad
      calc 512 * E = 4 * ExpArith.exp2 ((m₀ + 4) + 3) := by rw [hE7]; ring
        _ < 4 * (Y.dNum y₁ y₂ (m₀ + 4) * E) :=
            mul_lt_mul_of_pos_left hgt1 (by
              rw [show (4 : M.natCarrier) = 1 + 1 + 1 + 1 by ring]
              exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
        _ = Y.dNum y₁ y₂ (m₀ + 4) * ExpArith.exp2 (m₀ + 2) := by rw [hE2]; ring
        _ ≤ Y.dNum y₁ y₂ (m₀ + 4) * ExpArith.exp2 (m₀ + 2) + 32 * E := le_self_add
    · have hc := (Y.dNum_cauchy hy₁ hy₂ hmk).2
      have hgt2 : 128 * E < Y.dNum y₁ y₂ (m₀ + 4) * E + 8 * E := by
        refine lt_of_mul_lt_pos_right (c := ExpArith.exp2 (k + 3)) ?_
        calc (128 * E) * ExpArith.exp2 (k + 3)
            = ExpArith.exp2 (k + 3) * ExpArith.exp2 ((m₀ + 4) + 3) := by rw [hE7]; ring
          _ ≤ ExpArith.exp2 (k + 3) * ExpArith.exp2 ((m₀ + 4) + 3) +
                8 * E * ExpArith.exp2 ((m₀ + 4) + 3) := le_self_add
          _ = (ExpArith.exp2 (k + 3) + 8 * E) * ExpArith.exp2 ((m₀ + 4) + 3) := by ring
          _ < (Y.dNum y₁ y₂ k * E) * ExpArith.exp2 ((m₀ + 4) + 3) :=
              mul_lt_mul_of_pos_right hk (ExpArith.exp2_pos _)
          _ = (Y.dNum y₁ y₂ k * ExpArith.exp2 ((m₀ + 4) + 3)) * E := by ring
          _ ≤ ((Y.dNum y₁ y₂ (m₀ + 4) + 8) * ExpArith.exp2 (k + 3)) * E :=
              mul_le_mul_of_nonneg_right hc zero_le
          _ = (Y.dNum y₁ y₂ (m₀ + 4) * E + 8 * E) * ExpArith.exp2 (k + 3) := by ring
      calc 512 * E = 4 * (128 * E) := by ring
        _ < 4 * (Y.dNum y₁ y₂ (m₀ + 4) * E + 8 * E) :=
            mul_lt_mul_of_pos_left hgt2 (by
              rw [show (4 : M.natCarrier) = 1 + 1 + 1 + 1 by ring]
              exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _))
        _ = Y.dNum y₁ y₂ (m₀ + 4) * ExpArith.exp2 (m₀ + 2) + 32 * E := by rw [hE2]; ring
  rw [hE7, hE2]
  by_contra hle
  have hle' := not_lt.mp hle
  have hbad : 512 * E < 192 * E := calc
    512 * E < Y.dNum y₁ y₂ (m₀ + 4) * (4 * E) + 32 * E := by rwa [hE2] at h512
    _ ≤ (128 * E + 8 * (4 * E)) + 32 * E := add_le_add hle' le_rfl
    _ = 192 * E := by ring
  have hlt : 192 * E < 512 * E := by
    rw [show (512 : M.natCarrier) = 192 + 320 by ring, add_mul]
    exact lt_add_of_pos_right _ (mul_pos (by
      rw [show (320 : M.natCarrier) = 319 + 1 by ring]
      exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one _)) hE_pos)
  exact lt_irrefl _ (lt_trans hbad hlt)

/-- Grilliot discontinuity bridge on coded metric spaces: any map $H : X \to Y$ separating
$H(P(n))$ uniformly from $H(x)$ along a convergent sequence $d_X(P(n), x) < 2^{-(n+2)}$ builds a
discontinuous type-$2$ Baire functional and hence proves $(\exists^2)$ over $\mathsf{RCA}_0^\omega$.
-/
theorem modelsExists2_of_distGtPow2_seq {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {X Y : CodedCSMS M} {H : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hMap : X.IsMap Y H) {P : M.carrier (.base ⇒ .base ⇒ .base)}
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hP : ∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n)))
    (hnear : ∀ n : M.natCarrier, X.DistLtPow2 (M.app P (M.ofNat n)) x (n + 2))
    (m₀ : M.natCarrier)
    (hfar : ∀ n : M.natCarrier,
      Y.DistGtPow2 (M.app H (M.app P (M.ofNat n))) (M.app H x) m₀) :
    M.ModelsExists2 := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let k3 : CombTerm M [.base, .base ⇒ .base] .base :=
    .app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 3))
  let ΨOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.val (opIte01 hC hA))
        (.app (.app (.val (opBddEx hC hA)) CombTerm.v1) .here))
        (.app (.app (.val P) (.app (.app (.val (opBddMin hC hA)) CombTerm.v1) .here)) k3))
        (.app (.val x) k3)).compile
  have hΨ_no_zero (g : M.carrier (.base ⇒ .base)) (hno : ∀ t, M.evalNat1 g t ≠ 0)
      (k : M.natCarrier) : M.evalNat1 (M.app ΨOp g) k = M.evalNat1 x (k + 3) := by
    simp only [ΨOp, k3, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
    have hex0 : M.app (M.app (opBddEx hC hA) g) (M.ofNat k) = M.ofNat 0 :=
      ofNat_toNat_eq _ 0 ((toNat_app_opBddEx_eq_zero_iff hC hA hQF g k).mpr fun t _ ↦ hno t)
    rw [hex0, ← M.ofNat_toNat (M.app x (M.ofNat (k + 3))),
      ← M.ofNat_toNat (M.app (M.app P _) (M.ofNat (k + 3))),
      toNat_app_opIte01_zero, M.toNat_ofNat]
  have hΨ_zero (g : M.carrier (.base ⇒ .base)) {t₀ k : M.natCarrier} (ht₀ : M.evalNat1 g t₀ = 0)
      (htk : t₀ ≤ k) :
      M.evalNat1 (M.app ΨOp g) k =
        M.evalNat1 (M.app P (M.ofNat (M.toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat k)))))
          (k + 3) := by
    simp only [ΨOp, k3, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
      CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
    have hex1 : M.app (M.app (opBddEx hC hA) g) (M.ofNat k) = M.ofNat 1 :=
      ofNat_toNat_eq _ 1 ((toNat_app_opBddEx_eq_one_iff hC hA hQF g k).mpr ⟨t₀, htk, ht₀⟩)
    rw [hex1, ← M.ofNat_toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat k)),
      ← M.ofNat_toNat (M.app (M.app P _) (M.ofNat (k + 3))),
      ← M.ofNat_toNat (M.app x (M.ofNat (k + 3))),
      toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, M.toNat_ofNat]
  have hΨ_eval (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
      ((∀ t ≤ k, M.evalNat1 g t ≠ 0) ∧ M.evalNat1 (M.app ΨOp g) k = M.evalNat1 x (k + 3)) ∨
      (∃ n ≤ k, M.evalNat1 g n = 0 ∧ (∀ t < n, M.evalNat1 g t ≠ 0) ∧
        M.evalNat1 (M.app ΨOp g) k = M.evalNat1 (M.app P (M.ofNat n)) (k + 3)) := by
    by_cases hex : ∃ t ≤ k, M.evalNat1 g t = 0
    · right; obtain ⟨t₀, ht₀k, ht₀⟩ := hex
      set n := M.toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat k))
      obtain ⟨hnk, hn_min, hn_iff, _⟩ := opBddMin_spec hC hA hQF g k
      exact ⟨n, hnk, hn_iff.mpr ⟨t₀, ht₀k, ht₀⟩, hn_min, hΨ_zero g ht₀ ht₀k⟩
    · left; push Not at hex
      simp only [ΨOp, k3, M.evalNat1_def, CombTerm.compile_lam2, CombTerm.eval_app,
        CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd]
      have hex0 : M.app (M.app (opBddEx hC hA) g) (M.ofNat k) = M.ofNat 0 :=
        ofNat_toNat_eq _ 0 ((toNat_app_opBddEx_eq_zero_iff hC hA hQF g k).mpr hex)
      rw [hex0, ← M.ofNat_toNat (M.app x (M.ofNat (k + 3))),
        ← M.ofNat_toNat (M.app (M.app P _) (M.ofNat (k + 3))),
        toNat_app_opIte01_zero, M.toNat_ofNat]
      exact ⟨hex, rfl⟩
  have hΨ_pt (g : M.carrier (.base ⇒ .base)) : X.IsPoint (M.app ΨOp g) := by
    rw [X.isPoint_iff]
    have hx' := (X.isPoint_iff).mp hx
    refine ⟨fun k ↦ ?_, fun k m hkm ↦ ?_⟩
    · rcases hΨ_eval g k with ⟨_, hkx⟩ | ⟨n, _, _, _, hkn⟩
      · rw [hkx]; exact hx'.1 (k + 3)
      · rw [hkn]; exact ((X.isPoint_iff).mp (hP n)).1 (k + 3)
    · rcases hΨ_eval g m with ⟨hnoM, hmx⟩ | ⟨n, _, hn0, hn_min, hmn⟩
      · have hnoK : ∀ t ≤ k, M.evalNat1 g t ≠ 0 := fun t htk ↦ hnoM t (le_trans htk hkm)
        rcases hΨ_eval g k with ⟨_, hkx⟩ | ⟨n, hnk, hn0, _, _⟩
        · rw [hkx, hmx]
          exact BaseDistLePow2.mono le_self_add (hx'.2 (k + 3) (m + 3) (add_le_add hkm le_rfl))
        · exact absurd hn0 (hnoK n hnk)
      · rcases hΨ_eval g k with ⟨hnoK, hkx⟩ | ⟨n', hn'k, hn'0, hn'_min, hkn'⟩
        · have hklt : k < n := not_le.mp fun hnk ↦ hnoK n hnk hn0
          rw [hkx, hmn]
          set a := M.evalNat1 x (k + 3)
          set b := M.evalNat1 (M.app P (M.ofNat n)) (m + 3)
          have ha_in : X.InBase a := hx'.1 (k + 3)
          have hb_in : X.InBase b := ((X.isPoint_iff).mp (hP n)).1 (m + 3)
          have h1 : X.DistLtPow2 (X.ofBase hC hA a) x (k + 2) := by
            rw [show a = M.evalNat1 x (k + 2 + 1) by
              dsimp only [a]; rw [show k + 3 = k + 2 + 1 by ring]]
            exact X.distLtPow2_symm hx (X.isPoint_ofBase hC hA _)
              (X.distLtPow2_ofBase_eval_succ hC hA hx (k + 2))
          have h2 : X.DistLtPow2 x (M.app P (M.ofNat n)) (k + 2) :=
            X.distLtPow2_symm (hP n) hx
              (X.distLtPow2_mono (add_le_add (le_of_lt hklt) le_rfl) (hnear n))
          have h12 : X.DistLtPow2 (X.ofBase hC hA a) (M.app P (M.ofNat n)) (k + 1) := by
            rw [show k + 2 = (k + 1) + 1 by ring] at h1 h2
            exact X.distLtPow2_triangle (X.isPoint_ofBase hC hA a) hx (hP n) h1 h2
          have h3 : X.DistLtPow2 (M.app P (M.ofNat n)) (X.ofBase hC hA b) (k + 1) := by
            rw [show b = M.evalNat1 (M.app P (M.ofNat n)) (m + 2 + 1) by
              dsimp only [b]; rw [show m + 3 = m + 2 + 1 by ring]]
            exact X.distLtPow2_mono
              (le_trans (add_le_add hkm le_rfl)
                (by rw [show m + 2 = (m + 1) + 1 by ring]; exact le_self_add))
              (X.distLtPow2_ofBase_eval_succ hC hA (hP n) (m + 2))
          exact X.baseDistLePow2_of_distLePow2_ofBase hC hA ha_in hb_in
            (X.distLePow2_of_distLtPow2 (X.isPoint_ofBase hC hA a) (X.isPoint_ofBase hC hA b)
              (X.distLtPow2_triangle (X.isPoint_ofBase hC hA a) (hP n)
                (X.isPoint_ofBase hC hA b) h12 h3))
        · have hn_eq : n' = n := lt_trichotomy n' n |>.elim
            (fun hlt ↦ absurd hn'0 (hn_min n' hlt))
            (fun h ↦ h.elim id fun hlt ↦ absurd hn0 (hn'_min n hlt))
          rw [hkn', hmn, ← hn_eq]
          exact BaseDistLePow2.mono le_self_add
            (((X.isPoint_iff).mp (hP n')).2 (k + 3) (m + 3) (add_le_add hkm le_rfl))
  have hΨ_eq_x (g : M.carrier (.base ⇒ .base)) (hno : ∀ t, M.evalNat1 g t ≠ 0) :
      X.PointEq (M.app ΨOp g) x := (X.pointEq_iff).mpr fun m ↦ by
    set L : M.natCarrier := m + 2
    set a := M.evalNat1 (M.app ΨOp g) (L + 1)
    have ha_eq : a = M.evalNat1 x (L + 4) := by
      dsimp only [a]; rw [hΨ_no_zero g hno (L + 1), show L + 1 + 3 = L + 4 by ring]
    have h1 : X.DistLtPow2 (M.app ΨOp g) (X.ofBase hC hA a) (m + 1) :=
      X.distLtPow2_mono
        (by dsimp only [L]; rw [show m + 2 = (m + 1) + 1 by ring]; exact le_self_add)
        (X.distLtPow2_ofBase_eval_succ hC hA (hΨ_pt g) L)
    have h2 : X.DistLtPow2 (X.ofBase hC hA a) x (m + 1) := by
      rw [ha_eq, show L + 4 = (L + 3) + 1 by ring]
      exact X.distLtPow2_symm hx (X.isPoint_ofBase hC hA _)
        (X.distLtPow2_mono
          (by dsimp only [L]; rw [show m + 2 + 3 = (m + 1) + 4 by ring]; exact le_self_add)
          (X.distLtPow2_ofBase_eval_succ hC hA hx (L + 3)))
    exact X.distLtPow2_triangle (hΨ_pt g) (X.isPoint_ofBase hC hA a) hx h1 h2
  have hΨ_eq_P (g : M.carrier (.base ⇒ .base)) {t₀ : M.natCarrier} (ht₀ : M.evalNat1 g t₀ = 0) :
      ∃ n : M.natCarrier, X.PointEq (M.app ΨOp g) (M.app P (M.ofNat n)) := by
    set n := M.toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat t₀))
    obtain ⟨_, hn_min, hn_iff, _⟩ := opBddMin_spec hC hA hQF g t₀
    have hn0 : M.evalNat1 g n = 0 := hn_iff.mpr ⟨t₀, le_rfl, ht₀⟩
    refine ⟨n, (X.pointEq_iff).mpr fun m ↦ ?_⟩
    set L : M.natCarrier := max (m + 1) n
    set a := M.evalNat1 (M.app ΨOp g) (L + 1)
    have hLmin : M.toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat (L + 1))) = n := by
      set m' := M.toNat (M.app (M.app (opBddMin hC hA) g) (M.ofNat (L + 1)))
      obtain ⟨_, hm'_min, hm'_iff, _⟩ := opBddMin_spec hC hA hQF g (L + 1)
      have hm'0 : M.evalNat1 g m' = 0 :=
        hm'_iff.mpr ⟨n, le_trans (le_max_right (m + 1) n) le_self_add, hn0⟩
      exact lt_trichotomy m' n |>.elim (fun h ↦ absurd hm'0 (hn_min m' h))
        (fun h ↦ h.elim id fun h ↦ absurd hn0 (hm'_min n h))
    have ha_eq : a = M.evalNat1 (M.app P (M.ofNat n)) (L + 4) := by
      dsimp only [a]
      rw [hΨ_zero g hn0 (le_trans (le_max_right (m + 1) n) le_self_add), hLmin,
        show L + 1 + 3 = L + 4 by ring]
    have h1 : X.DistLtPow2 (M.app ΨOp g) (X.ofBase hC hA a) (m + 1) :=
      X.distLtPow2_mono (le_max_left (m + 1) n)
        (X.distLtPow2_ofBase_eval_succ hC hA (hΨ_pt g) L)
    have h2 : X.DistLtPow2 (X.ofBase hC hA a) (M.app P (M.ofNat n)) (m + 1) := by
      rw [ha_eq, show L + 4 = (L + 3) + 1 by ring]
      exact X.distLtPow2_symm (hP n) (X.isPoint_ofBase hC hA _)
        (X.distLtPow2_mono (le_trans (le_max_left (m + 1) n) le_self_add)
          (X.distLtPow2_ofBase_eval_succ hC hA (hP n) (L + 3)))
    exact X.distLtPow2_triangle (hΨ_pt g) (X.isPoint_ofBase hC hA a) (hP n) h1 h2
  let C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <|
      .app (.app (.app (.val (Y.opDistGtPow2Wit hC hA))
        (.app (.val H) (.app (.val ΨOp) .here))) (.val (M.app H x)))
        (.val (M.ofNat (m₀ + 2)))).compile
  have hC_eval (g : M.carrier (.base ⇒ .base)) (k : M.natCarrier) :
      M.evalNat1 (M.app C g) k = M.evalNat1 (M.app (M.app (M.app (Y.opDistGtPow2Wit hC hA)
        (M.app H (M.app ΨOp g))) (M.app H x)) (M.ofNat (m₀ + 2))) k := by
    simp only [C, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
  by_cases hED : M.IsEpsDeltaCont C
  · exfalso
    let g₀ : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 1)
    have hg₀ : ∀ t, M.evalNat1 g₀ t = 1 := fun t ↦ by
      simp only [g₀, M.evalNat1_def, app_combK, M.toNat_ofNat]
    obtain ⟨N, hN⟩ := hED g₀ (m₀ + 5)
    let gN : M.carrier (.base ⇒ .base) := (CombTerm.lam hC <|
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opEqInd hA)) .here) (.val (M.ofNat N)))).compile
    have hgN_agree : ∀ i < N, M.evalNat1 g₀ i = M.evalNat1 gN i := fun i hi ↦ by
      rw [hg₀]
      simp only [gN, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here]
      rw [← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat i)) (M.ofNat N)),
        ← M.evalNat1_def, eq_comm, evalNat1_opNot01_eqInd_eq_one_iff hC hA]
      exact ne_of_lt hi
    have hgN_zero : M.evalNat1 gN N = 0 := by
      simp only [gN, M.evalNat1_def, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here]
      rw [← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat N)) (M.ofNat N)),
        ← M.evalNat1_def, evalNat1_opNot01_eqInd_eq_zero_iff hC hA]
    obtain ⟨n, hn⟩ := hΨ_eq_P gN hgN_zero
    have hfar_gN : Y.DistGtPow2 (M.app H (M.app ΨOp gN)) (M.app H x) m₀ :=
      Y.distGtPow2_congr_left (hMap.1 _ (hP n)) (hMap.1 _ (hΨ_pt gN)) (hMap.1 _ hx)
        (Y.pointEq_symm (hMap.1 _ (hΨ_pt gN)) (hMap.1 _ (hP n))
          (hMap.2 _ _ (hΨ_pt gN) (hP n) hn)) (hfar n)
    have hCN_zero : M.evalNat1 (M.app C gN) (m₀ + 4) = 0 := by
      rw [hC_eval]
      exact Y.evalNat1_opDistGtPow2Wit_add_four_of_distGtPow2 hC hA
        (hMap.1 _ (hΨ_pt gN)) (hMap.1 _ hx) hfar_gN
    have hm4_lt : m₀ + 4 < m₀ + 5 := by
      rw [show m₀ + 5 = (m₀ + 4) + 1 by ring]
      exact ExpArith.lt_add_one _
    have hC0_zero : M.evalNat1 (M.app C g₀) (m₀ + 4) = 0 :=
      (hN gN hgN_agree (m₀ + 4) hm4_lt).trans hCN_zero
    rw [hC_eval, Y.evalNat1_opDistGtPow2Wit_eq_zero_iff] at hC0_zero
    have hpeq₀ : Y.PointEq (M.app H (M.app ΨOp g₀)) (M.app H x) :=
      hMap.2 _ _ (hΨ_pt g₀) hx (hΨ_eq_x g₀ fun t ↦ by rw [hg₀]; exact one_ne_zero)
    exact Y.not_distLtPow2_and_distGtPow2 (hMap.1 _ (hΨ_pt g₀)) (hMap.1 _ hx) (m₀ + 2)
      ⟨(Y.pointEq_iff).mp hpeq₀ (m₀ + 2), (Y.distGtPow2_iff).mpr ⟨m₀ + 4, hC0_zero⟩⟩
  · exact hRCA.modelsExists2_iff_exists_not_isEpsDeltaCont.mpr ⟨C, hED⟩

/-- Over $\mathsf{RCA}_0^\omega$, any map $H : X \to Y$ between coded metric spaces that fails to
be sequentially continuous implies Kleene's $(\exists^2)$. -/
theorem modelsExists2_of_not_isSeqCont {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {X Y : CodedCSMS M} {H : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    (hMap : X.IsMap Y H) (hnot : ¬ X.IsSeqCont Y H) : M.ModelsExists2 := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have hnot' : ¬ ∀ (P : M.carrier (.base ⇒ .base ⇒ .base)) (x : M.carrier (.base ⇒ .base)),
      (∀ n : M.natCarrier, X.IsPoint (M.app P (M.ofNat n))) →
      X.IsPoint x → X.TendstoMetric P x →
      ∀ m : M.natCarrier, ∃ N : M.natCarrier, ∀ n : M.natCarrier, N ≤ n →
        Y.DistLtPow2 (M.app H (M.app P (M.ofNat n))) (M.app H x) m := fun hall ↦
    hnot ⟨hMap.1, hMap.2, hall⟩
  push Not at hnot'
  obtain ⟨P, x, hP, hx, hT, m₀, hfail⟩ := hnot'
  let kPlus2 : CombTerm M [.base, .base] .base :=
    .app (.app (.val (opAdd hA)) CombTerm.v1) (.val (M.ofNat 2))
  let tN : CombTerm M [.base, .base] .base := .app (.val (opMUnpair1 hC hA)) .here
  let tQ : CombTerm M [.base, .base] .base := .app (.val (opMUnpair2 hC hA)) .here
  let tK1 : CombTerm M [.base, .base] .base := .app (.val (opMUnpair1 hC hA)) tQ
  let tK2 : CombTerm M [.base, .base] .base := .app (.val (opMUnpair2 hC hA)) tQ
  let wit1 : CombTerm M [.base, .base] .base :=
    .app (.app (.app (.app (.val (X.opDistLtPow2Wit hC hA)) (.app (.val P) tN)) (.val x))
      kPlus2) tK1
  let wit2 : CombTerm M [.base, .base] .base :=
    .app (.app (.app (.app (.val (Y.opDistGtPow2Wit hC hA))
      (.app (.val H) (.app (.val P) tN))) (.val (M.app H x))) (.val (M.ofNat (m₀ + 1)))) tK2
  let Q : M.carrier (.base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| .app (.app (.val (opAdd hA)) wit1) wit2).compile
  have hQ_iff (k p : M.natCarrier) :
      M.toNat (M.app (M.app Q (M.ofNat k)) (M.ofNat p)) = 0 ↔
        M.evalNat1 (M.app (M.app (M.app (X.opDistLtPow2Wit hC hA)
          (M.app P (M.ofNat (ExpArith.mUnpair1 p)))) x) (M.ofNat (k + 2)))
          (ExpArith.mUnpair1 (ExpArith.mUnpair2 p)) = 0 ∧
        M.evalNat1 (M.app (M.app (M.app (Y.opDistGtPow2Wit hC hA)
          (M.app H (M.app P (M.ofNat (ExpArith.mUnpair1 p))))) (M.app H x))
          (M.ofNat (m₀ + 1))) (ExpArith.mUnpair2 (ExpArith.mUnpair2 p)) = 0 := by
    simp only [Q, wit1, wit2, kPlus2, tN, tQ, tK1, tK2, CombTerm.compile_lam2,
      CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1, app_opAdd,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0]
    rw [← M.ofNat_toNat (M.app (M.app (M.app (M.app (X.opDistLtPow2Wit hC hA) _) _) _) _),
      ← M.ofNat_toNat (M.app (M.app (M.app (M.app (Y.opDistGtPow2Wit hC hA) _) _) _) _),
      toNat_app_opAdd, ← M.evalNat1_def, ← M.evalNat1_def]
    exact ⟨fun hadd ↦ ⟨le_antisymm (hadd ▸ le_self_add) zero_le,
        le_antisymm (hadd ▸ le_add_self) zero_le⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  obtain ⟨idx, hidx⟩ := hRCA.modelsQFAC00 Q fun k ↦ by
    obtain ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hT (k + 2)
    obtain ⟨n, hnN, hnotLt⟩ := hfail N
    obtain ⟨k₁, hk₁⟩ := (X.distLtPow2_iff).mp (hN n hnN)
    obtain ⟨k₂, hk₂⟩ := (Y.distGtPow2_iff).mp
      ((Y.distLtPow2_or_distGtPow2 (M.app H (M.app P (M.ofNat n)))
        (M.app H x) m₀).resolve_left hnotLt)
    refine ⟨ExpArith.mPair n (ExpArith.mPair k₁ k₂), (hQ_iff k _).mpr ?_⟩
    simp only [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0,
      X.evalNat1_opDistLtPow2Wit_eq_zero_iff, Y.evalNat1_opDistGtPow2Wit_eq_zero_iff]
    exact ⟨hk₁, hk₂⟩
  let sel : M.carrier (.base ⇒ .base) :=
    M.app (M.app (combB hC .base .base .base) (opMUnpair1 hC hA)) idx
  let P' : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base .base (.base ⇒ .base)) P) sel
  have hP'_eq (k : M.natCarrier) :
      M.app P' (M.ofNat k) = M.app P (M.ofNat (ExpArith.mUnpair1 (M.evalNat1 idx k))) := by
    simp only [P', sel, app_combB, M.evalNat1_def]
    rw [← M.ofNat_toNat (M.app idx (M.ofNat k)), app_opMUnpair1 hC hA hQF hI0, M.toNat_ofNat]
  refine modelsExists2_of_distGtPow2_seq hRCA hMap hx (fun k ↦ by rw [hP'_eq]; exact hP _)
    (fun k ↦ ?_) (m₀ + 1) (fun k ↦ ?_)
  · rw [hP'_eq]
    have h1 := ((hQ_iff k (M.evalNat1 idx k)).mp (hidx k)).1
    rw [X.evalNat1_opDistLtPow2Wit_eq_zero_iff] at h1
    exact (X.distLtPow2_iff).mpr ⟨_, h1⟩
  · rw [hP'_eq]
    have h2 := ((hQ_iff k (M.evalNat1 idx k)).mp (hidx k)).2
    rw [Y.evalNat1_opDistGtPow2Wit_eq_zero_iff] at h2
    exact (Y.distGtPow2_iff).mpr ⟨_, h2⟩

end DiscontinuityBridge

end CodedCSMS

section ModulusPrinciple

/-- Principle `(M)` over a finite-type structure `M`: every compact coded metric space `X` and
coded metric space `Y` admit a uniform continuity modulus operator `Φ : (X → Y) → (ℕ → ℕ)`. -/
def ModelsModulusM (M : TypeStructure) : Prop :=
  ∀ (X Y : CodedCSMS M), X.IsCompact →
    ∃ Φ : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base)),
      ∀ f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
        X.IsCont Y f → X.IsModulusUniformCont Y f (M.app Φ f)

theorem modelsModulusM_iff {M : TypeStructure} :
    M.ModelsModulusM ↔
      ∀ (X Y : CodedCSMS M), X.IsCompact →
        ∃ Φ : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base)),
          ∀ f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
            X.IsCont Y f → X.IsModulusUniformCont Y f (M.app Φ f) := Iff.rfl

end ModulusPrinciple

end TypeStructure
