/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.LiminfLimsup
public import PaperLib.Data.EReal.ENNReal
public import PaperLib.Data.EReal.Scaling

import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.ENNReal.Mul
import TauCeti.Data.ENNReal.Weights
import TauCeti.Data.EReal.Quantale
import TauCeti.Order.Filter.ENNReal

/-!
# Extended-Real Positive Scaling, `ENNReal` Order Automorphisms, and Positive-Part Closure

This module develops real and nonnegative-real scaling, division, and negative-reflection laws for
the nonnegative truncation `EReal.toENNReal : EReal → ℝ≥0∞` and canonical embedding
`ENNReal.toEReal : ℝ≥0∞ → EReal`, constructs positive scaling and division order automorphisms on
`ℝ≥0∞`, proves equivariance of the Galois insertion `EReal.galoisInsertionToENNReal` over arbitrary
suprema and infima, and studies the induced positive-part closure operator
`PaperLib.posPartClosure : ClosureOperator EReal` together with its affine conjugations and affine
sub/superadditivity bounds, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ennrealMulLeftOrderIso`, `PaperLib.ennrealMulRightOrderIso`,
  `PaperLib.ennrealDivRightOrderIso`: order automorphisms `ℝ≥0∞ ≃o ℝ≥0∞` given by left
  multiplication, right multiplication, and right division by `ENNReal.ofReal c` for `0 < c`.
- `PaperLib.posPartClosure`: the closure operator `x ↦ (x.toENNReal : EReal) = max 0 x` on `EReal`
  induced by `EReal.galoisInsertionToENNReal`.

## Main results

- `PaperLib.toENNReal_coe_mul_of_nonneg`, `PaperLib.toENNReal_mul_coe_of_nonneg`,
  `PaperLib.toENNReal_nnreal_mul_left`, `PaperLib.toENNReal_nnreal_mul_right`,
  `PaperLib.toENNReal_coe_ennreal_nnreal_mul`, `PaperLib.toENNReal_mul_coe_div_cancel`,
  `PaperLib.toENNReal_inv_coe_mul_cancel_left`, `PaperLib.toENNReal_coe_mul_inv_cancel_left`,
  `PaperLib.coe_ennreal_ofReal_mul_of_nonneg`, `PaperLib.coe_ennreal_mul_ofReal_of_nonneg`,
  `PaperLib.coe_ennreal_nnreal_mul`, `PaperLib.coe_ennreal_mul_toENNReal_of_nonneg`,
  `PaperLib.toENNReal_div_coe_of_pos`, `PaperLib.toENNReal_coe_mul_of_neg`,
  `PaperLib.toENNReal_mul_coe_of_neg`: nonnegative scaling, cancellation, positive division,
  and negative multiplier reflection laws for `EReal.toENNReal` and `ENNReal.toEReal`.
- `PaperLib.galoisInsertionToENNReal_l_mulLeftCoeOrderIso`,
  `PaperLib.toENNReal_coe_mul_iSup_of_nonneg`, `PaperLib.toENNReal_coe_mul_iInf_of_pos`,
  `PaperLib.toENNReal_iSup_div_coe_of_pos`, `PaperLib.toENNReal_coe_mul_sSup_image_of_pos`,
  `PaperLib.toENNReal_coe_mul_sInf_image_of_pos`, `PaperLib.toENNReal_zero_mul_sSup_empty_eq`,
  `PaperLib.toENNReal_zero_mul_sInf_empty_ne`: equivariance of `EReal.galoisInsertionToENNReal`
  and commutation of scaled suprema, infima, and empty-set extrema.
- `PaperLib.posPartClosure_conjBy_mulLeftCoeOrderIso`,
  `PaperLib.posPartClosure_conjBy_affineCoeOrderIso_apply`,
  `PaperLib.posPartClosure_affine_upper`, `PaperLib.posPartClosure_affine_lower`: scaling
  conjugation invariance, shifted-threshold affine conjugation, and two-sided affine bounds for
  `PaperLib.posPartClosure`.

## References

- Garrett Birkhoff (1967), *Lattice Theory*, 3rd ed., American Mathematical Society Colloquium
  Publications, Vol. 25, ISBN `978-0-8218-1025-5`.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael Mislove, and
  Dana S. Scott (2003), *Continuous Lattices and Domains*, Encyclopedia of Mathematics and its
  Applications, Vol. 93, Cambridge University Press, `doi:10.1017/CBO9780511542725`.
- R. Tyrrell Rockafellar and Roger J.-B. Wets (1998), *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Vol. 317, Springer, `doi:10.1007/978-3-642-02431-3`.
-/

public section

noncomputable section

open Filter Set

namespace PaperLib

/-! ### Real scaling, division, and reflection laws for `EReal.toENNReal` and `ENNReal.toEReal` -/

section ScalingLaws

/-- Left multiplication by a nonnegative real number commutes with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    ((c : EReal) * x).toENNReal = ENNReal.ofReal c * x.toENNReal := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction x with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hpos), EReal.toENNReal_bot, mul_zero]
    | coe r =>
      rw [← EReal.coe_mul, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ENNReal.ofReal_mul hc]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hpos), EReal.toENNReal_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']

/-- Left multiplication by a positive real number commutes with `EReal.toENNReal`. -/
@[scoped simp, scoped grind =]
theorem toENNReal_coe_mul_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) :
    ((c : EReal) * x).toENNReal = ENNReal.ofReal c * x.toENNReal :=
  toENNReal_coe_mul_of_nonneg hc.le x

/-- Right multiplication by a nonnegative real number commutes with `EReal.toENNReal`. -/
theorem toENNReal_mul_coe_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    (x * (c : EReal)).toENNReal = x.toENNReal * ENNReal.ofReal c := by
  rw [mul_comm x (c : EReal), toENNReal_coe_mul_of_nonneg hc x, mul_comm]

/-- Right multiplication by a positive real number commutes with `EReal.toENNReal`. -/
theorem toENNReal_mul_coe_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) :
    (x * (c : EReal)).toENNReal = x.toENNReal * ENNReal.ofReal c :=
  toENNReal_mul_coe_of_nonneg hc.le x

/-- Left multiplication by a coerced `ℝ≥0` commutes with `EReal.toENNReal`. -/
theorem toENNReal_nnreal_mul_left (c : NNReal) (x : EReal) :
    (((c : ℝ) : EReal) * x).toENNReal = (c : ENNReal) * x.toENNReal := by
  rw [toENNReal_coe_mul_of_nonneg c.coe_nonneg x, ENNReal.ofReal_coe_nnreal]

/-- Right multiplication by a coerced `ℝ≥0` commutes with `EReal.toENNReal`. -/
theorem toENNReal_nnreal_mul_right (c : NNReal) (x : EReal) :
    (x * ((c : ℝ) : EReal)).toENNReal = x.toENNReal * (c : ENNReal) := by
  rw [mul_comm, toENNReal_nnreal_mul_left, mul_comm]

/-- Left multiplication by an `ENNReal`-coerced `ℝ≥0` commutes with `EReal.toENNReal`. -/
theorem toENNReal_coe_ennreal_nnreal_mul (c : NNReal) (x : EReal) :
    (((c : ENNReal) : EReal) * x).toENNReal = (c : ENNReal) * x.toENNReal := by
  rw [EReal.coe_nnreal_eq_coe_real, toENNReal_nnreal_mul_left]

/-- Right division by a positive real number commutes with `EReal.toENNReal`. -/
theorem toENNReal_div_coe_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) :
    (x / (c : EReal)).toENNReal = x.toENNReal / ENNReal.ofReal c := by
  rw [EReal.div_eq_inv_mul, ← EReal.coe_inv, toENNReal_coe_mul_of_pos (inv_pos.2 hc),
    ENNReal.ofReal_inv_of_pos hc, div_eq_mul_inv, mul_comm]

/-- Upper inequality for right division by `0 ≤ c` (strict at `c = 0` when `0 < x`). -/
theorem toENNReal_div_coe_le_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    (x / (c : EReal)).toENNReal ≤ x.toENNReal / ENNReal.ofReal c :=
  hc.eq_or_lt.elim (fun h ↦ by subst h; simp) fun h ↦ (toENNReal_div_coe_of_pos h x).le

/-- Dividing by `0 < c`, truncating to `ℝ≥0∞`, and scaling back recovers `x.toENNReal`. -/
@[scoped simp, scoped grind =]
theorem toENNReal_div_coe_mul_cancel {c : ℝ} (hc : 0 < c) (x : EReal) :
    (x / (c : EReal)).toENNReal * ENNReal.ofReal c = x.toENNReal := by
  rw [mul_comm, ← toENNReal_coe_mul_of_pos hc, mul_comm, EReal.div_coe_mul_cancel hc.ne']

/-- Scaling by `0 < c`, truncating to `ℝ≥0∞`, and dividing by `c` recovers `x.toENNReal`. -/
theorem toENNReal_mul_coe_div_cancel {c : ℝ} (hc : 0 < c) (x : EReal) :
    (x * (c : EReal)).toENNReal / ENNReal.ofReal c = x.toENNReal := by
  rw [← toENNReal_div_coe_of_pos hc, EReal.mul_coe_div_cancel hc.ne']

/-- Left inverse-scaling cancellation after `EReal.toENNReal`. -/
theorem toENNReal_inv_coe_mul_cancel_left {c : ℝ} (hc : 0 < c) (x : EReal) :
    ENNReal.ofReal c⁻¹ * ((c : EReal) * x).toENNReal = x.toENNReal := by
  rw [← toENNReal_coe_mul_of_pos (inv_pos.2 hc), EReal.inv_coe_mul_cancel_left hc.ne']

/-- Left scaling cancellation after inverse-scaling and `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_inv_cancel_left {c : ℝ} (hc : 0 < c) (x : EReal) :
    ENNReal.ofReal c * (((c⁻¹ : ℝ) : EReal) * x).toENNReal = x.toENNReal := by
  rw [← toENNReal_coe_mul_of_pos hc, EReal.coe_mul_inv_cancel_left hc.ne']

/-- Order reflection for `EReal.toENNReal` under positive left scaling. -/
theorem toENNReal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) {x : EReal} {y : ENNReal} :
    ((c : EReal) * x).toENNReal ≤ y ↔ x.toENNReal ≤ y / ENNReal.ofReal c := by
  rw [toENNReal_coe_mul_of_pos hc, mul_comm]
  conv_rhs =>
    rw [← ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]

/-- Coercion `ℝ≥0∞ → EReal` commutes with left multiplication by `ENNReal.ofReal c` for `0 ≤ c`. -/
theorem coe_ennreal_ofReal_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ENNReal) :
    ((ENNReal.ofReal c * a : ENNReal) : EReal) = (c : EReal) * (a : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]

/-- Coercion `ℝ≥0∞ → EReal` commutes with right multiplication by `ENNReal.ofReal c`, `0 ≤ c`. -/
theorem coe_ennreal_mul_ofReal_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ENNReal) :
    ((a * ENNReal.ofReal c : ENNReal) : EReal) = (a : EReal) * (c : EReal) := by
  rw [mul_comm, coe_ennreal_ofReal_mul_of_nonneg hc, mul_comm]

/-- Coercion `ℝ≥0∞ → EReal` commutes with right division by `ENNReal.ofReal c` for `0 < c`. -/
theorem coe_ennreal_div_ofReal_of_pos {c : ℝ} (hc : 0 < c) (a : ENNReal) :
    ((a / ENNReal.ofReal c : ENNReal) : EReal) = (a : EReal) / (c : EReal) := by
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hc, coe_ennreal_mul_ofReal_of_nonneg
    (inv_pos.2 hc).le, EReal.coe_inv, mul_comm, ← EReal.div_eq_inv_mul]

/-- Coercion `ℝ≥0∞ → EReal` commutes with left multiplication by `(c : ℝ≥0)`. -/
theorem coe_ennreal_nnreal_mul (c : NNReal) (a : ENNReal) :
    (((c : ENNReal) * a : ENNReal) : EReal) = ((c : ℝ) : EReal) * (a : EReal) := by
  rw [EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real]

/-- Coercing `ENNReal.ofReal c * x.toENNReal` to `EReal` yields `max 0 ((c : EReal) * x)`. -/
theorem coe_ennreal_mul_toENNReal_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    ((ENNReal.ofReal c * x.toENNReal : ENNReal) : EReal) = max 0 ((c : EReal) * x) := by
  rw [← toENNReal_coe_mul_of_nonneg hc, EReal.coe_toENNReal_eq_max]

/-- Negative-multiplier reflection law: `((c : EReal) * x).toENNReal` reflects `-x`. -/
theorem toENNReal_coe_mul_of_neg {c : ℝ} (hc : c < 0) (x : EReal) :
    ((c : EReal) * x).toENNReal = ENNReal.ofReal (-c) * (-x).toENNReal := by
  have hmul : (c : EReal) * x = ((-c : ℝ) : EReal) * (-x) := by rw [EReal.coe_neg, neg_mul_neg]
  rw [hmul, toENNReal_coe_mul_of_pos (neg_pos.2 hc)]

/-- Right negative-multiplier reflection law for `EReal.toENNReal`. -/
theorem toENNReal_mul_coe_of_neg {c : ℝ} (hc : c < 0) (x : EReal) :
    (x * (c : EReal)).toENNReal = (-x).toENNReal * ENNReal.ofReal (-c) := by
  rw [mul_comm, toENNReal_coe_mul_of_neg hc, mul_comm]

/-- Right negative-divisor reflection law for `EReal.toENNReal`. -/
theorem toENNReal_div_coe_of_neg {c : ℝ} (hc : c < 0) (x : EReal) :
    (x / (c : EReal)).toENNReal = (-x).toENNReal / ENNReal.ofReal (-c) := by
  rw [EReal.div_eq_inv_mul, ← EReal.coe_inv, toENNReal_coe_mul_of_neg (inv_lt_zero.2 hc),
    neg_inv, ENNReal.ofReal_inv_of_pos (neg_pos.2 hc), div_eq_mul_inv, mul_comm]

/-- For every negative multiplier `c < 0`, `EReal.toENNReal` fails to commute with left scaling. -/
theorem toENNReal_coe_mul_ne_of_neg {c : ℝ} (hc : c < 0) :
    ∃ x : EReal, ((c : EReal) * x).toENNReal ≠ ENNReal.ofReal c * x.toENNReal := by
  refine ⟨(-1 : EReal), ?_⟩
  rw [toENNReal_coe_mul_of_neg hc, neg_neg, ← EReal.coe_one, EReal.real_coe_toENNReal,
    ENNReal.ofReal_one, mul_one, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.ofReal_eq_zero.2 hc.le, zero_mul]
  exact (ENNReal.ofReal_pos.2 (neg_pos.2 hc)).ne'

/-- Additivity of nonnegative real `min` truncations under `EReal.toENNReal`. -/
theorem toENNReal_coe_min_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    (min (t : EReal) ((a + b : ℝ) : EReal)).toENNReal =
      (min (t : EReal) (a : EReal)).toENNReal +
        (min ((t - a : ℝ) : EReal) (b : EReal)).toENNReal := by
  have hoff : ENNReal.ofReal (max 0 (min t (a + b))) =
      ENNReal.ofReal (max 0 (min t a)) + ENNReal.ofReal (max 0 (min (t - a) b)) := by
    rw [TauCeti.max_zero_min_add ha hb t, ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _)]
  have hofmax : ∀ r : ℝ, ENNReal.ofReal (max 0 r) = ENNReal.ofReal r := fun r ↦ by
    apply EReal.coe_ennreal_injective; rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_comm 0 r, max_assoc, max_self, max_comm r 0]
  rw [hofmax, hofmax, hofmax] at hoff
  have hcoe : ∀ u v : ℝ, min (u : EReal) (v : EReal) = ((min u v : ℝ) : EReal) := fun u v ↦
    (Monotone.map_inf EReal.coe_strictMono.monotone u v).symm
  rwa [hcoe, hcoe, hcoe, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
    EReal.real_coe_toENNReal]

/-- Monotone level-cutoff supremum representation of nonnegative scaling on `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_eq_iSup_indicator {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    ((c : EReal) * x).toENNReal = ENNReal.ofReal c *
      ⨆ n : ℕ, {y : EReal | (n + 1 : ENNReal)⁻¹ ≤ y.toENNReal}.indicator EReal.toENNReal x := by
  have h := congrFun (ENNReal.iSup_indicator_inv_natCast_add_one_le EReal.toENNReal) x
  rw [toENNReal_coe_mul_of_nonneg hc, ← h]

/-- Finiteness-guarded positive-scaling lower bound for `EReal.toENNReal`. -/
theorem toENNReal_le_ofReal_mul_of_ne_top {L : ENNReal} {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : x ≠ ⊤ → L ≤ ENNReal.ofReal c * x.toENNReal) (h0 : x ≤ 0 → L = 0) :
    L ≤ ((c : EReal) * x).toENNReal := by
  rw [toENNReal_coe_mul_of_pos hc]
  exact ENNReal.le_mul_of_ne_top_imp_le (fun h ↦ ((ENNReal.ofReal_pos.2 hc).ne' h).elim)
    (fun h ↦ h0 (EReal.toENNReal_eq_zero_iff.1 h))
    (fun _ hxt ↦ hx (EReal.toENNReal_ne_top_iff.1 hxt))

/-- Shift identity for real subtraction under `EReal.toENNReal` via quantale residuation. -/
theorem toENNReal_coe_sub_add_coe (a : EReal) (c r : ℝ) :
    ((c : EReal) - (a + (r : EReal))).toENNReal = (((c : EReal) - a) - (r : EReal)).toENNReal := by
  rw [← EReal.rightAddResiduation_coe, ← EReal.rightAddResiduation_coe,
    EReal.rightAddResiduation_add_coe]

/-- Subadditivity of `Filter.limsup` for nonnegative-scaled `EReal.toENNReal` sums. -/
theorem limsup_toENNReal_coe_mul_add_le {α : Type*} (l : Filter α) {c : ℝ} (hc : 0 ≤ c)
    (f g : α → EReal) :
    l.limsup (fun a ↦ ((c : EReal) * (f a + g a)).toENNReal) ≤
      l.limsup (fun a ↦ ((c : EReal) * f a).toENNReal) +
        l.limsup (fun a ↦ ((c : EReal) * g a).toENNReal) := by
  refine (Filter.limsup_le_limsup ?_).trans (ENNReal.limsup_add_le' _ _)
  filter_upwards with a
  change ((c : EReal) * (f a + g a)).toENNReal ≤
    ((c : EReal) * f a).toENNReal + ((c : EReal) * g a).toENNReal
  rw [toENNReal_coe_mul_of_nonneg hc, toENNReal_coe_mul_of_nonneg hc,
    toENNReal_coe_mul_of_nonneg hc, ← mul_add]
  exact mul_le_mul_of_nonneg_left EReal.toENNReal_add_le (zero_le : (0 : ENNReal) ≤ _)

end ScalingLaws

/-! ### Positive scaling and division order automorphisms on `ℝ≥0∞` -/

section ENNRealOrderIso

/-- Left multiplication by `ENNReal.ofReal c` (`0 < c`) as an order automorphism of `ℝ≥0∞`. -/
def ennrealMulLeftOrderIso (c : ℝ) (hc : 0 < c) : ENNReal ≃o ENNReal where
  toFun x := ENNReal.ofReal c * x
  invFun x := ENNReal.ofReal c⁻¹ * x
  left_inv x := by
    dsimp; rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  right_inv x := by
    dsimp; rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  map_rel_iff' := ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-- Applying `ennrealMulLeftOrderIso c hc` multiplies by `ENNReal.ofReal c` on the left. -/
@[simp, grind =] theorem ennrealMulLeftOrderIso_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    ennrealMulLeftOrderIso c hc x = ENNReal.ofReal c * x := (rfl)

/-- `(ennrealMulLeftOrderIso c hc).symm` multiplies by `ENNReal.ofReal c⁻¹` on the left. -/
@[simp, grind =] theorem ennrealMulLeftOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    (ennrealMulLeftOrderIso c hc).symm x = ENNReal.ofReal c⁻¹ * x := (rfl)

/-- Left scaling by `1` is the identity order automorphism on `ℝ≥0∞`. -/
@[simp] theorem ennrealMulLeftOrderIso_one (h : (0 : ℝ) < 1) :
    ennrealMulLeftOrderIso 1 h = OrderIso.refl ENNReal := by ext x; simp

/-- Left scaling order automorphisms on `ℝ≥0∞` compose contravariantly under `OrderIso.trans`. -/
theorem ennrealMulLeftOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ennrealMulLeftOrderIso (c * d) (mul_pos hc hd) =
      (ennrealMulLeftOrderIso d hd).trans (ennrealMulLeftOrderIso c hc) := by
  ext x; simp only [OrderIso.trans_apply, ennrealMulLeftOrderIso_apply]
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]

/-- Inversion law for `ennrealMulLeftOrderIso`. -/
theorem ennrealMulLeftOrderIso_symm (c : ℝ) (hc : 0 < c) :
    (ennrealMulLeftOrderIso c hc).symm = ennrealMulLeftOrderIso c⁻¹ (inv_pos.2 hc) := by ext x; rfl

/-- Right multiplication by `ENNReal.ofReal c` (`0 < c`) as an order automorphism of `ℝ≥0∞`. -/
def ennrealMulRightOrderIso (c : ℝ) (hc : 0 < c) : ENNReal ≃o ENNReal where
  toFun x := x * ENNReal.ofReal c
  invFun x := x * ENNReal.ofReal c⁻¹
  left_inv x := by
    dsimp; rw [mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, mul_one]
  right_inv x := by
    dsimp; rw [mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne',
      ENNReal.ofReal_one, mul_one]
  map_rel_iff' := ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-- Applying `ennrealMulRightOrderIso c hc` multiplies by `ENNReal.ofReal c` on the right. -/
@[simp, grind =] theorem ennrealMulRightOrderIso_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    ennrealMulRightOrderIso c hc x = x * ENNReal.ofReal c := (rfl)

/-- `(ennrealMulRightOrderIso c hc).symm` multiplies by `ENNReal.ofReal c⁻¹` on the right. -/
@[simp, grind =] theorem ennrealMulRightOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    (ennrealMulRightOrderIso c hc).symm x = x * ENNReal.ofReal c⁻¹ := (rfl)

/-- Right scaling by `1` is the identity order automorphism on `ℝ≥0∞`. -/
@[simp] theorem ennrealMulRightOrderIso_one (h : (0 : ℝ) < 1) :
    ennrealMulRightOrderIso 1 h = OrderIso.refl ENNReal := by ext x; simp

/-- Right scaling order automorphisms on `ℝ≥0∞` compose covariantly under `OrderIso.trans`. -/
theorem ennrealMulRightOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ennrealMulRightOrderIso (c * d) (mul_pos hc hd) =
      (ennrealMulRightOrderIso c hc).trans (ennrealMulRightOrderIso d hd) := by
  ext x; simp only [OrderIso.trans_apply, ennrealMulRightOrderIso_apply]
  rw [ENNReal.ofReal_mul hc.le, mul_assoc]

/-- Inversion law for `ennrealMulRightOrderIso`. -/
theorem ennrealMulRightOrderIso_symm (c : ℝ) (hc : 0 < c) :
    (ennrealMulRightOrderIso c hc).symm = ennrealMulRightOrderIso c⁻¹ (inv_pos.2 hc) := by
  ext x; rfl

/-- Right division by `ENNReal.ofReal c` (`0 < c`) as an order automorphism of `ℝ≥0∞`. -/
def ennrealDivRightOrderIso (c : ℝ) (hc : 0 < c) : ENNReal ≃o ENNReal where
  toFun x := x / ENNReal.ofReal c
  invFun x := x * ENNReal.ofReal c
  left_inv x := ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
  right_inv x := by
    dsimp; rw [div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, mul_one]
  map_rel_iff' {x y} := by
    change x / ENNReal.ofReal c ≤ y / ENNReal.ofReal c ↔ x ≤ y
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact ENNReal.mul_le_mul_iff_left (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')

/-- Applying `ennrealDivRightOrderIso c hc` divides by `ENNReal.ofReal c` on the right. -/
@[simp, grind =] theorem ennrealDivRightOrderIso_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    ennrealDivRightOrderIso c hc x = x / ENNReal.ofReal c := (rfl)

/-- `(ennrealDivRightOrderIso c hc).symm` multiplies by `ENNReal.ofReal c` on the right. -/
@[simp, grind =] theorem ennrealDivRightOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : ENNReal) :
    (ennrealDivRightOrderIso c hc).symm x = x * ENNReal.ofReal c := (rfl)

/-- Right division by `1` is the identity order automorphism on `ℝ≥0∞`. -/
@[simp] theorem ennrealDivRightOrderIso_one (h : (0 : ℝ) < 1) :
    ennrealDivRightOrderIso 1 h = OrderIso.refl ENNReal := by ext x; simp

/-- Right division order automorphisms on `ℝ≥0∞` compose covariantly under `OrderIso.trans`. -/
theorem ennrealDivRightOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ennrealDivRightOrderIso (c * d) (mul_pos hc hd) =
      (ennrealDivRightOrderIso c hc).trans (ennrealDivRightOrderIso d hd) := by
  ext x; simp only [OrderIso.trans_apply, ennrealDivRightOrderIso_apply]
  rw [ENNReal.ofReal_mul hc.le, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top), mul_assoc]

/-- The inverse of `ennrealDivRightOrderIso c hc` is `ennrealMulRightOrderIso c hc`. -/
theorem ennrealDivRightOrderIso_symm (c : ℝ) (hc : 0 < c) :
    (ennrealDivRightOrderIso c hc).symm = ennrealMulRightOrderIso c hc := by ext x; rfl

/-- The inverse of `ennrealDivRightOrderIso c hc` also equals `ennrealDivRightOrderIso c⁻¹`. -/
theorem ennrealDivRightOrderIso_symm_eq_div (c : ℝ) (hc : 0 < c) :
    (ennrealDivRightOrderIso c hc).symm = ennrealDivRightOrderIso c⁻¹ (inv_pos.2 hc) := by
  ext x; simp [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hc]

end ENNRealOrderIso

/-! ### Galois insertion equivariance and scaled lattice laws -/

section GaloisEquivariance

/-- Lower-adjoint (`EReal.toENNReal`) equivariance under `EReal.mulLeftCoeOrderIso`. -/
theorem galoisInsertionToENNReal_l_mulLeftCoeOrderIso {c : ℝ} (hc : 0 < c) (x : EReal) :
    EReal.toENNReal (EReal.mulLeftCoeOrderIso c hc x) =
      ennrealMulLeftOrderIso c hc (EReal.toENNReal x) := toENNReal_coe_mul_of_pos hc x

/-- Upper-adjoint (`ENNReal.toEReal`) equivariance under `ennrealMulLeftOrderIso`. -/
theorem galoisInsertionToENNReal_u_ennrealMulLeftOrderIso {c : ℝ} (hc : 0 < c) (y : ENNReal) :
    ENNReal.toEReal (ennrealMulLeftOrderIso c hc y) =
      EReal.mulLeftCoeOrderIso c hc (ENNReal.toEReal y) := coe_ennreal_ofReal_mul_of_nonneg hc.le y

/-- Choice equivariance of `EReal.galoisInsertionToENNReal` under `EReal.mulLeftCoeOrderIso`. -/
theorem galoisInsertionToENNReal_choice_mulLeftCoeOrderIso {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : ENNReal.toEReal (EReal.toENNReal x) ≤ x)
    (h : ENNReal.toEReal (EReal.toENNReal (EReal.mulLeftCoeOrderIso c hc x)) ≤
      EReal.mulLeftCoeOrderIso c hc x) :
    EReal.galoisInsertionToENNReal.choice (EReal.mulLeftCoeOrderIso c hc x) h =
      ennrealMulLeftOrderIso c hc (EReal.galoisInsertionToENNReal.choice x hx) := by
  rw [EReal.galoisInsertionToENNReal_choice, EReal.galoisInsertionToENNReal_choice]
  exact galoisInsertionToENNReal_l_mulLeftCoeOrderIso hc x

/-- Lower-adjoint (`EReal.toENNReal`) equivariance under `EReal.mulRightCoeOrderIso`. -/
theorem galoisInsertionToENNReal_l_mulRightCoeOrderIso {c : ℝ} (hc : 0 < c) (x : EReal) :
    EReal.toENNReal (EReal.mulRightCoeOrderIso c hc x) =
      ennrealMulRightOrderIso c hc (EReal.toENNReal x) := toENNReal_mul_coe_of_pos hc x

/-- Upper-adjoint (`ENNReal.toEReal`) equivariance under `ennrealMulRightOrderIso`. -/
theorem galoisInsertionToENNReal_u_ennrealMulRightOrderIso {c : ℝ} (hc : 0 < c) (y : ENNReal) :
    ENNReal.toEReal (ennrealMulRightOrderIso c hc y) =
      EReal.mulRightCoeOrderIso c hc (ENNReal.toEReal y) := coe_ennreal_mul_ofReal_of_nonneg hc.le y

/-- Choice equivariance of `EReal.galoisInsertionToENNReal` under `EReal.mulRightCoeOrderIso`. -/
theorem galoisInsertionToENNReal_choice_mulRightCoeOrderIso {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : ENNReal.toEReal (EReal.toENNReal x) ≤ x)
    (h : ENNReal.toEReal (EReal.toENNReal (EReal.mulRightCoeOrderIso c hc x)) ≤
      EReal.mulRightCoeOrderIso c hc x) :
    EReal.galoisInsertionToENNReal.choice (EReal.mulRightCoeOrderIso c hc x) h =
      ennrealMulRightOrderIso c hc (EReal.galoisInsertionToENNReal.choice x hx) := by
  rw [EReal.galoisInsertionToENNReal_choice, EReal.galoisInsertionToENNReal_choice]
  exact galoisInsertionToENNReal_l_mulRightCoeOrderIso hc x

/-- Lower-adjoint (`EReal.toENNReal`) equivariance under `EReal.divRightCoeOrderIso`. -/
theorem galoisInsertionToENNReal_l_divRightCoeOrderIso {c : ℝ} (hc : 0 < c) (x : EReal) :
    EReal.toENNReal (EReal.divRightCoeOrderIso c hc x) =
      ennrealDivRightOrderIso c hc (EReal.toENNReal x) := toENNReal_div_coe_of_pos hc x

/-- Upper-adjoint (`ENNReal.toEReal`) equivariance under `ennrealDivRightOrderIso`. -/
theorem galoisInsertionToENNReal_u_ennrealDivRightOrderIso {c : ℝ} (hc : 0 < c) (y : ENNReal) :
    ENNReal.toEReal (ennrealDivRightOrderIso c hc y) =
      EReal.divRightCoeOrderIso c hc (ENNReal.toEReal y) := coe_ennreal_div_ofReal_of_pos hc y

/-- Choice equivariance of `EReal.galoisInsertionToENNReal` under `EReal.divRightCoeOrderIso`. -/
theorem galoisInsertionToENNReal_choice_divRightCoeOrderIso {c : ℝ} (hc : 0 < c) {x : EReal}
    (hx : ENNReal.toEReal (EReal.toENNReal x) ≤ x)
    (h : ENNReal.toEReal (EReal.toENNReal (EReal.divRightCoeOrderIso c hc x)) ≤
      EReal.divRightCoeOrderIso c hc x) :
    EReal.galoisInsertionToENNReal.choice (EReal.divRightCoeOrderIso c hc x) h =
      ennrealDivRightOrderIso c hc (EReal.galoisInsertionToENNReal.choice x hx) := by
  rw [EReal.galoisInsertionToENNReal_choice, EReal.galoisInsertionToENNReal_choice]
  exact galoisInsertionToENNReal_l_divRightCoeOrderIso hc x

/-- Conjugating `EReal.galoisInsertionToENNReal.gc` by positive left scaling. -/
theorem galoisInsertionToENNReal_mulLeft_le_iff {c : ℝ} (hc : 0 < c) (x : EReal) (y : ENNReal) :
    ennrealMulLeftOrderIso c hc (EReal.toENNReal x) ≤ y ↔
      EReal.mulLeftCoeOrderIso c hc x ≤ ENNReal.toEReal y := by
  rw [← galoisInsertionToENNReal_l_mulLeftCoeOrderIso hc]
  exact EReal.galoisInsertionToENNReal.gc.le_iff_le

/-- Positive real left scaling of `⨆ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_iSup_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((c : EReal) * ⨆ i, f i).toENNReal = ⨆ i, ENNReal.ofReal c * (f i).toENNReal := by
  rw [toENNReal_coe_mul_of_pos hc, EReal.galoisInsertionToENNReal.gc.l_iSup, ENNReal.mul_iSup]

/-- Equivariance of `EReal.galoisInsertionToENNReal.choice` with positive scaling over suprema. -/
theorem galoisInsertionToENNReal_choice_scaledSup_eq {ι : Sort*} {c : ℝ} (hc : 0 < c)
    (f : ι → EReal) (h : ((EReal.toENNReal ((c : EReal) * ⨆ i, f i) : ENNReal) : EReal) ≤
      (c : EReal) * ⨆ i, f i) :
    EReal.galoisInsertionToENNReal.choice ((c : EReal) * ⨆ i, f i) h =
      ⨆ i, ENNReal.ofReal c * EReal.toENNReal (f i) := by
  rw [EReal.galoisInsertionToENNReal_choice]; exact toENNReal_coe_mul_iSup_of_pos hc f

/-- Nonnegative real left scaling of `⨆ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_iSup_of_nonneg {ι : Sort*} {c : ℝ} (hc : 0 ≤ c) (f : ι → EReal) :
    ((c : EReal) * ⨆ i, f i).toENNReal = ⨆ i, ENNReal.ofReal c * (f i).toENNReal := by
  rw [toENNReal_coe_mul_of_nonneg hc, EReal.toENNReal_iSup, ENNReal.mul_iSup]

/-- Positive real right scaling of `⨆ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_iSup_mul_coe_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((⨆ i, f i) * (c : EReal)).toENNReal = ⨆ i, (f i).toENNReal * ENNReal.ofReal c := by
  simp_rw [mul_comm _ (c : EReal), mul_comm _ (ENNReal.ofReal c)]
  exact toENNReal_coe_mul_iSup_of_pos hc f

/-- Positive real right division of `⨆ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_iSup_div_coe_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((⨆ i, f i) / (c : EReal)).toENNReal = ⨆ i, (f i).toENNReal / ENNReal.ofReal c := by
  rw [toENNReal_div_coe_of_pos hc, EReal.toENNReal_iSup, ENNReal.iSup_div]

/-- Positive real left scaling of `sSup s` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_sSup_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    ((c : EReal) * sSup s).toENNReal = ⨆ x ∈ s, ENNReal.ofReal c * x.toENNReal := by
  rw [toENNReal_coe_mul_of_pos hc, EReal.toENNReal_sSup, ENNReal.mul_iSup]
  simp_rw [ENNReal.mul_iSup]

/-- Positive real left scaling of `sSup s` equals `sSup` of the scaled image in `ℝ≥0∞`. -/
theorem toENNReal_coe_mul_sSup_image_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    ((c : EReal) * sSup s).toENNReal =
      sSup ((fun x : EReal ↦ ENNReal.ofReal c * x.toENNReal) '' s) := by
  rw [toENNReal_coe_mul_sSup_of_pos hc s, sSup_image]

/-- Nonnegative real left scaling of `sSup s` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_sSup_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : Set EReal) :
    ((c : EReal) * sSup s).toENNReal = ⨆ x ∈ s, ENNReal.ofReal c * x.toENNReal := by
  rw [toENNReal_coe_mul_of_nonneg hc, EReal.toENNReal_sSup, ENNReal.mul_iSup]
  simp_rw [ENNReal.mul_iSup]

/-- Positive real right division of `sSup s` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_sSup_div_coe_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (sSup s / (c : EReal)).toENNReal = ⨆ x ∈ s, x.toENNReal / ENNReal.ofReal c := by
  rw [toENNReal_div_coe_of_pos hc, EReal.toENNReal_sSup, ENNReal.iSup_div]
  simp_rw [ENNReal.iSup_div]

/-- Positive real left scaling of `⨅ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_iInf_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((c : EReal) * ⨅ i, f i).toENNReal = ⨅ i, ENNReal.ofReal c * (f i).toENNReal := by
  rw [toENNReal_coe_mul_of_pos hc, EReal.toENNReal_iInf,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]

/-- Positive real right scaling of `⨅ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_iInf_mul_coe_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((⨅ i, f i) * (c : EReal)).toENNReal = ⨅ i, (f i).toENNReal * ENNReal.ofReal c := by
  simp_rw [mul_comm _ (c : EReal), mul_comm _ (ENNReal.ofReal c)]
  exact toENNReal_coe_mul_iInf_of_pos hc f

/-- Positive real right division of `⨅ i, f i` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_iInf_div_coe_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    ((⨅ i, f i) / (c : EReal)).toENNReal = ⨅ i, (f i).toENNReal / ENNReal.ofReal c := by
  rw [toENNReal_div_coe_of_pos hc, EReal.toENNReal_iInf,
    ENNReal.iInf_div_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]

/-- Positive real left scaling of `sInf s` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_coe_mul_sInf_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    ((c : EReal) * sInf s).toENNReal = ⨅ x ∈ s, ENNReal.ofReal c * x.toENNReal := by
  have hne := (ENNReal.ofReal_pos.2 hc).ne'
  rw [toENNReal_coe_mul_of_pos hc, EReal.toENNReal_sInf,
    ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
  exact iInf_congr fun _ ↦ ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top

/-- Positive real left scaling of `sInf s` equals `sInf` of the scaled image in `ℝ≥0∞`. -/
theorem toENNReal_coe_mul_sInf_image_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    ((c : EReal) * sInf s).toENNReal =
      sInf ((fun x : EReal ↦ ENNReal.ofReal c * x.toENNReal) '' s) := by
  rw [toENNReal_coe_mul_sInf_of_pos hc s, sInf_image]

/-- Positive real right division of `sInf s` commutes unconditionally with `EReal.toENNReal`. -/
theorem toENNReal_sInf_div_coe_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (sInf s / (c : EReal)).toENNReal = ⨅ x ∈ s, x.toENNReal / ENNReal.ofReal c := by
  have hne := (ENNReal.ofReal_pos.2 hc).ne'
  rw [toENNReal_div_coe_of_pos hc, EReal.toENNReal_sInf,
    ENNReal.iInf_div_of_ne hne ENNReal.ofReal_ne_top]
  exact iInf_congr fun _ ↦ ENNReal.iInf_div_of_ne hne ENNReal.ofReal_ne_top

/-- Nonnegative real left scaling of `⨅ i, f i` commutes over nonempty index types. -/
theorem toENNReal_coe_mul_iInf_of_nonneg {ι : Sort*} [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → EReal) :
    ((c : EReal) * ⨅ i, f i).toENNReal = ⨅ i, ENNReal.ofReal c * (f i).toENNReal :=
  hc.eq_or_lt.elim (fun h ↦ by subst h; simp) fun h ↦ toENNReal_coe_mul_iInf_of_pos h f

/-- Nonnegative real left scaling of `sInf s` commutes with `EReal.toENNReal` for nonempty sets. -/
theorem toENNReal_coe_mul_sInf_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set EReal} (hs : s.Nonempty) :
    ((c : EReal) * sInf s).toENNReal = ⨅ x ∈ s, ENNReal.ofReal c * x.toENNReal :=
  hc.eq_or_lt.elim (fun h ↦ by subst h; simp [biInf_const hs])
    fun h ↦ toENNReal_coe_mul_sInf_of_pos h s

/-- Upper adjoint `ENNReal.toEReal` commutes with positive scaling over arbitrary infima. -/
theorem galoisInsertionToENNReal_u_scaledInf_eq {ι : Sort*} {c : ℝ} (hc : 0 < c)
    (g : ι → ENNReal) :
    ENNReal.toEReal (⨅ i, ENNReal.ofReal c * g i) = (c : EReal) * ⨅ i, ENNReal.toEReal (g i) := by
  rw [← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
    coe_ennreal_ofReal_mul_of_nonneg hc.le, EReal.coe_ennreal_iInf]

/-- Upper adjoint `ENNReal.toEReal` commutes with nonnegative scaling over nonempty suprema. -/
theorem galoisInsertionToENNReal_u_scaledSup_eq {ι : Sort*} [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (g : ι → ENNReal) :
    ENNReal.toEReal (⨆ i, ENNReal.ofReal c * g i) = (c : EReal) * ⨆ i, ENNReal.toEReal (g i) := by
  rw [← ENNReal.mul_iSup, coe_ennreal_ofReal_mul_of_nonneg hc, EReal.coe_ennreal_iSup]

/-- At `c = 0`, `ENNReal.toEReal` does not commute with scaling over the empty supremum. -/
theorem galoisInsertionToENNReal_u_zero_mul_sSup_empty_ne :
    ENNReal.toEReal (ENNReal.ofReal 0 * sSup (∅ : Set ENNReal)) ≠
      ⨆ x ∈ (∅ : Set ENNReal), ((0 : ℝ) : EReal) * ENNReal.toEReal x := by simp

/-- Under `EReal.toENNReal`, `0 * sSup ∅` agrees with `⨆ x ∈ ∅, 0 * x.toENNReal`. -/
theorem toENNReal_zero_mul_sSup_empty_eq :
    (((0 : ℝ) : EReal) * sSup (∅ : Set EReal)).toENNReal =
      ⨆ x ∈ (∅ : Set EReal), ENNReal.ofReal 0 * x.toENNReal := by simp

/-- At `c = 0`, `EReal.toENNReal` does not commute with scaling over the empty infimum. -/
theorem toENNReal_zero_mul_sInf_empty_ne :
    (((0 : ℝ) : EReal) * sInf (∅ : Set EReal)).toENNReal ≠
      ⨅ x ∈ (∅ : Set EReal), ENNReal.ofReal 0 * x.toENNReal := by simp

end GaloisEquivariance

/-! ### Positive-part closure operator on `EReal`, conjugation, and affine bounds -/

section PosPartClosure

/-- The closure operator `x ↦ (x.toENNReal : EReal)` on `EReal`. -/
def posPartClosure : ClosureOperator EReal := EReal.galoisInsertionToENNReal.gc.closureOperator

/-- Applying `posPartClosure` truncates negative values to `0` via `(x.toENNReal : EReal)`. -/
@[simp, grind =] theorem posPartClosure_apply (x : EReal) :
    posPartClosure x = (x.toENNReal : EReal) := (rfl)

/-- `posPartClosure x` equals `max 0 x` on all of `EReal`. -/
theorem posPartClosure_eq_max (x : EReal) : posPartClosure x = max 0 x := EReal.coe_toENNReal_eq_max

/-- An element `x : EReal` is `posPartClosure`-closed iff `0 ≤ x`. -/
@[simp, grind =] theorem posPartClosure_isClosed_iff (x : EReal) :
    posPartClosure.IsClosed x ↔ 0 ≤ x := by
  rw [posPartClosure.isClosed_iff]; change posPartClosure x = x ↔ 0 ≤ x
  rw [posPartClosure_eq_max, max_eq_right_iff]

/-- On `0 ≤ x`, `posPartClosure x = x`. -/
theorem posPartClosure_of_nonneg {x : EReal} (hx : 0 ≤ x) : posPartClosure x = x := by
  rw [posPartClosure_eq_max, max_eq_right hx]

/-- On `x ≤ 0`, `posPartClosure x = 0`. -/
theorem posPartClosure_of_nonpos {x : EReal} (hx : x ≤ 0) : posPartClosure x = 0 := by
  rw [posPartClosure_apply, EReal.toENNReal_of_nonpos hx, EReal.coe_ennreal_zero]

/-- `posPartClosure` commutes with nonnegative real left scaling on all of `EReal`. -/
theorem posPartClosure_coe_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    posPartClosure ((c : EReal) * x) = (c : EReal) * posPartClosure x := by
  rw [posPartClosure_apply, toENNReal_coe_mul_of_nonneg hc, coe_ennreal_ofReal_mul_of_nonneg hc,
    posPartClosure_apply]

/-- `posPartClosure` commutes with nonnegative real right scaling on all of `EReal`. -/
theorem posPartClosure_mul_coe_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EReal) :
    posPartClosure (x * (c : EReal)) = posPartClosure x * (c : EReal) := by
  rw [mul_comm, posPartClosure_coe_mul_of_nonneg hc, mul_comm]

/-- `posPartClosure` commutes with positive real right division on all of `EReal`. -/
theorem posPartClosure_div_coe_of_pos {c : ℝ} (hc : 0 < c) (x : EReal) :
    posPartClosure (x / (c : EReal)) = posPartClosure x / (c : EReal) := by
  rw [posPartClosure_apply, toENNReal_div_coe_of_pos hc, coe_ennreal_div_ofReal_of_pos hc,
    posPartClosure_apply]

/-- Conjugating `posPartClosure` by positive left scaling returns `posPartClosure` unchanged. -/
theorem posPartClosure_conjBy_mulLeftCoeOrderIso (c : ℝ) (hc : 0 < c) :
    posPartClosure.conjBy (EReal.mulLeftCoeOrderIso c hc) = posPartClosure := by
  ext x; change EReal.mulLeftCoeOrderIso c hc
    (posPartClosure ((EReal.mulLeftCoeOrderIso c hc).symm x)) = posPartClosure x
  simp only [EReal.mulLeftCoeOrderIso_apply, EReal.mulLeftCoeOrderIso_symm_apply]
  rw [← posPartClosure_coe_mul_of_nonneg hc.le, EReal.coe_mul_inv_cancel_left hc.ne']

/-- Conjugating `posPartClosure` by positive right scaling returns `posPartClosure` unchanged. -/
theorem posPartClosure_conjBy_mulRightCoeOrderIso (c : ℝ) (hc : 0 < c) :
    posPartClosure.conjBy (EReal.mulRightCoeOrderIso c hc) = posPartClosure := by
  ext x; change EReal.mulRightCoeOrderIso c hc
    (posPartClosure ((EReal.mulRightCoeOrderIso c hc).symm x)) = posPartClosure x
  simp only [EReal.mulRightCoeOrderIso_apply, EReal.mulRightCoeOrderIso_symm_apply]
  rw [← posPartClosure_mul_coe_of_nonneg hc.le, EReal.inv_coe_mul_cancel_right hc.ne']

/-- Conjugating `posPartClosure` by positive right division returns `posPartClosure` unchanged. -/
theorem posPartClosure_conjBy_divRightCoeOrderIso (c : ℝ) (hc : 0 < c) :
    posPartClosure.conjBy (EReal.divRightCoeOrderIso c hc) = posPartClosure := by
  ext x; change EReal.divRightCoeOrderIso c hc
    (posPartClosure ((EReal.divRightCoeOrderIso c hc).symm x)) = posPartClosure x
  simp only [EReal.divRightCoeOrderIso_apply, EReal.divRightCoeOrderIso_symm_apply]
  rw [← posPartClosure_div_coe_of_pos hc, EReal.mul_coe_div_cancel hc.ne']

/-- `posPartClosure` commutes with nonempty indexed suprema. -/
theorem posPartClosure_iSup_of_nonempty {ι : Sort*} [Nonempty ι] (f : ι → EReal) :
    posPartClosure (⨆ i, f i) = ⨆ i, posPartClosure (f i) := by
  rw [posPartClosure_apply, EReal.toENNReal_iSup, EReal.coe_ennreal_iSup]; rfl

/-- `posPartClosure` commutes with positive scaling of nonempty indexed suprema. -/
theorem posPartClosure_scaledSup_eq {ι : Sort*} [Nonempty ι] {c : ℝ} (hc : 0 < c)
    (f : ι → EReal) :
    posPartClosure ((c : EReal) * ⨆ i, f i) = ⨆ i, (c : EReal) * posPartClosure (f i) := by
  rw [posPartClosure_coe_mul_of_nonneg hc.le, posPartClosure_iSup_of_nonempty,
    EReal.coe_mul_iSup_of_pos hc]

/-- `posPartClosure` commutes unconditionally with indexed infima. -/
theorem posPartClosure_iInf {ι : Sort*} (f : ι → EReal) :
    posPartClosure (⨅ i, f i) = ⨅ i, posPartClosure (f i) := by
  rw [posPartClosure_apply, EReal.toENNReal_iInf, EReal.coe_ennreal_iInf]; rfl

/-- At `c = 0`, `posPartClosure` does not commute with scaling over the empty supremum. -/
theorem posPartClosure_zero_mul_sSup_empty_ne :
    posPartClosure (((0 : ℝ) : EReal) * sSup (∅ : Set EReal)) ≠
      ⨆ x ∈ (∅ : Set EReal), posPartClosure (((0 : ℝ) : EReal) * x) := by simp

/-- Conjugating `posPartClosure` by `EReal.affineCoeOrderIso a ha b` shifts threshold to `b`. -/
theorem posPartClosure_conjBy_affineCoeOrderIso_apply {a : ℝ} (ha : 0 < a) (b : ℝ) (x : EReal) :
    posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b) x = max (b : EReal) x := by
  change EReal.affineCoeOrderIso a ha b
      (posPartClosure ((EReal.affineCoeOrderIso a ha b).symm x)) = max (b : EReal) x
  rw [posPartClosure_eq_max, (EReal.affineCoeOrderIso a ha b).map_sup]
  simp only [EReal.affineCoeOrderIso_apply, EReal.affineCoeOrderIso_symm_apply, mul_zero, zero_add]
  rw [EReal.coe_mul_inv_cancel_left ha.ne', EReal.sub_add_cancel]

/-- Closed elements of `posPartClosure.conjBy (affineCoeOrderIso a ha b)` are `(b : EReal) ≤ x`. -/
theorem posPartClosure_conjBy_affineCoeOrderIso_isClosed_iff {a : ℝ} (ha : 0 < a) (b : ℝ)
    (x : EReal) :
    (posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b)).IsClosed x ↔ (b : EReal) ≤ x := by
  rw [(posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b)).isClosed_iff]
  change posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b) x = x ↔ (b : EReal) ≤ x
  rw [posPartClosure_conjBy_affineCoeOrderIso_apply ha b x, max_eq_right_iff]

/-- Pointwise bound `posPartClosure ≤ conjBy (affineCoeOrderIso a ha b)` holds iff `0 ≤ b`. -/
theorem le_posPartClosure_conjBy_affineCoeOrderIso_iff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∀ x, posPartClosure x ≤ posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b) x) ↔
      0 ≤ b := by
  simp_rw [posPartClosure_eq_max, posPartClosure_conjBy_affineCoeOrderIso_apply ha b]
  refine ⟨fun h ↦ by simpa using h ⊥,
    fun hb x ↦ sup_le (le_sup_of_le_left (EReal.coe_nonneg.2 hb)) le_sup_right⟩

/-- Reverse bound `posPartClosure.conjBy (affineCoeOrderIso a ha b) ≤ posPartClosure`. -/
theorem posPartClosure_conjBy_affineCoeOrderIso_le_iff {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∀ x, posPartClosure.conjBy (EReal.affineCoeOrderIso a ha b) x ≤ posPartClosure x) ↔
      b ≤ 0 := by
  simp_rw [posPartClosure_eq_max, posPartClosure_conjBy_affineCoeOrderIso_apply ha b]
  refine ⟨fun h ↦ by simpa using h ⊥,
    fun hb x ↦ sup_le (le_sup_of_le_left (EReal.coe_nonpos.2 hb)) le_sup_right⟩

/-- General upper affine bound for `posPartClosure` valid for all `0 ≤ a` and `b : ℝ`. -/
theorem posPartClosure_affine_upper {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (x : EReal) :
    posPartClosure ((a : EReal) * x + (b : EReal)) ≤
      (a : EReal) * posPartClosure x + (ENNReal.ofReal b : EReal) := by
  rw [posPartClosure_eq_max, posPartClosure_eq_max]
  refine max_le (add_nonneg (mul_nonneg (EReal.coe_nonneg.2 ha) (le_max_left 0 x))
    (EReal.coe_ennreal_nonneg _)) (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_right 0 x) (EReal.coe_nonneg.2 ha)) ?_)
  rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.2 (le_max_left b 0)

/-- General lower affine bound for `posPartClosure` valid for all `a, b : ℝ`. -/
theorem posPartClosure_affine_lower {a : ℝ} (b : ℝ) (x : EReal) :
    (a : EReal) * posPartClosure x + ((min 0 b : ℝ) : EReal) ≤
      posPartClosure ((a : EReal) * x + (b : EReal)) := by
  rcases le_total 0 x with hx | hx
  · rw [posPartClosure_of_nonneg hx, posPartClosure_eq_max]
    exact le_max_of_le_right (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (min_le_right 0 b)))
  · rw [posPartClosure_of_nonpos hx, mul_zero, zero_add, posPartClosure_eq_max]
    exact le_max_of_le_left (EReal.coe_le_coe_iff.2 (min_le_left 0 b))

/-- Subadditivity of `posPartClosure` under nonnegative affine shifts (`0 ≤ a`, `0 ≤ b`). -/
theorem posPartClosure_affine_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : EReal) :
    posPartClosure ((a : EReal) * x + (b : EReal)) ≤
      (a : EReal) * posPartClosure x + (b : EReal) := by
  simpa [EReal.coe_ennreal_ofReal, max_eq_left hb] using posPartClosure_affine_upper ha b x

/-- Superadditivity of `posPartClosure` under nonpositive shifts (`a : ℝ`, `b ≤ 0`). -/
theorem le_posPartClosure_affine_of_nonpos {a b : ℝ} (hb : b ≤ 0) (x : EReal) :
    (a : EReal) * posPartClosure x + (b : EReal) ≤
      posPartClosure ((a : EReal) * x + (b : EReal)) := by
  simpa [min_eq_right hb] using posPartClosure_affine_lower b x

/-- Subadditivity of `posPartClosure` on `EReal`. -/
theorem posPartClosure_add_le (x y : EReal) : posPartClosure (x + y) ≤
    posPartClosure x + posPartClosure y := by
  rw [posPartClosure_apply, posPartClosure_apply, posPartClosure_apply, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  exact EReal.toENNReal_add_le

end PosPartClosure

end PaperLib
end
end
