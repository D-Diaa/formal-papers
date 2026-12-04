module

public import PaperLib.MeasureTheory.Integral.IntegrableCone

import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Dual-Unit-Ball Norm Characterization and Homothetic Rescaling of Cones

This module develops two structural constructions for measurable and integrable cones over a
measurability context `MeasureTheory.MeasurabilityBase`:

- **Dual-unit-ball norm theorem**: `MeasureTheory.MeasurableCone.coneNorm_eq_sSup_coneDual`
  proves that the cone norm of any element `x` in a measurable cone `B` equals the supremum of
  `x' x` over all dual cone functionals `x' : Order.ConeDual B` bounded by `1` on
  `Order.unitBall B`.
- **Homothetic rescaling of positive and measurable cones**: `MeasureTheory.RescaledCone` equips a
  positive cone `P` with the rescaled norm `coneNorm (of x) = α⁻¹ * coneNorm x` for `0 < α`,
  `MeasureTheory.rescaledMeasurableCone` rescales all measurability tests by `α⁻¹`,
  `MeasureTheory.unscaled_rescaledCone_fails_le_one_of_mem_unitBall` gives a concrete `α = 2`
  counterexample showing that unscaled tests fail the unit-ball bound, and
  `MeasureTheory.isMeasurablePath_rescaled_iff`, `MeasureTheory.rescaledToMeasurablePath`, and
  `MeasureTheory.ofRescaledPath` characterize measurable paths into rescaled cones.
- **Integrability of rescaled cones**: `MeasureTheory.isIntegrableCone_rescaled`,
  `MeasureTheory.rescaledIntegrableCone`, and `MeasureTheory.coneIntegral_rescaled` show that
  homothetic rescaling preserves integrability and commutes with Gelfand--Pettis cone integrals,
  together with the non-vacuity witness `MeasureTheory.rescaledMeasurableCone_unit_ne_zero`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u

/-! ### 1. Dual-Unit-Ball Norm Characterization -/

private def coneDualSMul {P : Type u} [Order.PositiveCone P]
    (a : ℝ≥0) (ℓ : Order.ConeDual P) : Order.ConeDual P where
  toFun x := a * ℓ x
  map_add' x y := by rw [ℓ.map_add, mul_add]
  map_smul' c x := by
    rw [ℓ.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  omegaContinuous' := by
    rw [Order.isOmegaContinuous_cone_iff]
    refine ⟨fun x y hxy ↦ mul_le_mul_right (ℓ.monotone hxy) a, fun u hu _ s hs ↦ ?_⟩
    have hlub : IsLUB (Set.range (ℓ ∘ u)) (ℓ s) :=
      Order.isOmegaContinuous_iff_isLUB.mp ℓ.omegaContinuous hu hs
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mul_le_mul_right (hlub.1 ⟨n, rfl⟩) a
    · intro y hy
      by_cases ha : a = 0
      · subst ha
        simp
      · have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
        refine (le_inv_mul_iff₀ ha_pos).mp (hlub.2 ?_)
        rintro _ ⟨n, rfl⟩
        exact (le_inv_mul_iff₀ ha_pos).mpr (hy ⟨n, rfl⟩)

/-- The cone norm of any element `x` in a measurable cone `B` equals the supremum of `x' x` over
all dual cone functionals `x'` bounded by `1` on the closed unit ball of `B`. -/
theorem MeasurableCone.coneNorm_eq_sSup_coneDual {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (x : B) :
    coneNorm x =
      sSup { r : ℝ≥0 | ∃ x' : Order.ConeDual B,
        (∀ y ∈ Order.unitBall B, x' y ≤ 1) ∧ r = x' x } := by
  let S : Set ℝ≥0 :=
    { r : ℝ≥0 | ∃ x' : Order.ConeDual B, (∀ y ∈ Order.unitBall B, x' y ≤ 1) ∧ r = x' x }
  have hmem_le : ∀ r ∈ S, r ≤ coneNorm x := by
    rintro _ ⟨x', hx', rfl⟩
    have hb : BddAbove (x' '' Order.unitBall B) :=
      ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hx' y hy⟩
    calc
      x' x ≤ Order.coneDualNorm x' * coneNorm x := Order.apply_le_coneDualNorm_mul hb x
      _ ≤ 1 * coneNorm x := mul_le_mul_left (Order.coneDualNorm_le_of_forall_unitBall hx') _
      _ = coneNorm x := one_mul _
  have hbdd : BddAbove S := ⟨coneNorm x, hmem_le⟩
  apply le_antisymm
  · by_cases hx : x = 0
    · subst hx
      simp
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases B.ms.norm_le_div_add_of_pos hx hε with ⟨m, hm, h0, hnorm⟩
      have hb := B.ms.bddAbove_image_unitBall hm default
      have hc_pos : 0 < Order.coneDualNorm (m default) :=
        Order.coneDualNorm_pos_of_ne_zero hb h0
      let x' : Order.ConeDual B := coneDualSMul (Order.coneDualNorm (m default))⁻¹ (m default)
      have hx'_ball : ∀ y ∈ Order.unitBall B, x' y ≤ 1 := fun y hy ↦ by
        change (Order.coneDualNorm (m default))⁻¹ * m default y ≤ 1
        rw [inv_mul_le_iff₀ hc_pos, mul_one, Order.coneDualNorm_def]
        exact le_csSup hb ⟨y, hy, rfl⟩
      have hx'_mem : x' x ∈ S := ⟨x', hx'_ball, rfl⟩
      have hx'_eq : x' x = m default x / Order.coneDualNorm (m default) := by
        change (Order.coneDualNorm (m default))⁻¹ * m default x = _
        rw [div_eq_inv_mul]
      rw [← hx'_eq] at hnorm
      exact hnorm.trans (add_le_add_left (le_csSup hbdd hx'_mem) ε)
  · exact csSup_le' hmem_le

/-! ### 2. Homothetic Rescaling of Positive and Measurable Cones -/

/-- Wrapper equipping a positive cone `P` with the homothetically rescaled cone norm
`coneNorm (of x) = α⁻¹ * coneNorm x` for `0 < α`. -/
structure RescaledCone (P : Type u) (α : ℝ≥0) (hα : 0 < α) : Type u where
  /-- Package an element of `P` into the rescaled cone `α • P`. -/
  of ::
  /-- Extract the underlying element of `P`. -/
  val : P

namespace RescaledCone

section Algebraic
variable {P : Type u} {α : ℝ≥0} {hα : 0 < α}

/-- Extensionality for `MeasureTheory.RescaledCone`. -/
@[ext]
theorem ext {x y : RescaledCone P α hα} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- Extracting `val` after `RescaledCone.of` yields the original element. -/
@[simp]
theorem val_of (x : P) : (of x : RescaledCone P α hα).val = x := by
  rfl

/-- Applying `RescaledCone.of` to `x.val` recovers `x`. -/
@[simp]
theorem of_val (x : RescaledCone P α hα) : of x.val = x := by
  rfl

/-- Additive commutative monoid structure on `RescaledCone P α hα` inherited from `P`. -/
instance instAddCommMonoid [AddCommMonoid P] : AddCommMonoid (RescaledCone P α hα) where
  zero := of 0
  add x y := of (x.val + y.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul n x := of (n • x.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  add_comm x y := ext (add_comm x.val y.val)

/-- `val` sends `0` to `0`. -/
@[simp]
theorem val_zero [AddCommMonoid P] : (0 : RescaledCone P α hα).val = 0 := by
  rfl

/-- `val` preserves addition. -/
@[simp]
theorem val_add [AddCommMonoid P] (x y : RescaledCone P α hα) :
    (x + y).val = x.val + y.val := by
  rfl

/-- `val` preserves `ℕ`-scalar multiplication. -/
@[simp]
theorem val_nsmul [AddCommMonoid P] (n : ℕ) (x : RescaledCone P α hα) :
    (n • x).val = n • x.val := by
  rfl

/-- `ℝ≥0`-semimodule structure on `RescaledCone P α hα` inherited from `P`. -/
instance instModule [AddCommMonoid P] [Module ℝ≥0 P] : Module ℝ≥0 (RescaledCone P α hα) where
  smul c x := of (c • x.val)
  one_smul x := ext (one_smul ℝ≥0 x.val)
  mul_smul a b x := ext (mul_smul a b x.val)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.val y.val)
  add_smul a b x := ext (add_smul a b x.val)
  zero_smul x := ext (zero_smul ℝ≥0 x.val)

/-- `val` preserves `ℝ≥0`-scalar multiplication. -/
@[simp]
theorem val_smul [AddCommMonoid P] [Module ℝ≥0 P] (c : ℝ≥0) (x : RescaledCone P α hα) :
    (c • x).val = c • x.val := by
  rfl

/-- Pointwise partial order on `RescaledCone P α hα`. -/
instance instPartialOrder [PartialOrder P] : PartialOrder (RescaledCone P α hα) where
  le x y := x.val ≤ y.val
  le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := ext (le_antisymm hxy hyx)

/-- Order characterization on `RescaledCone P α hα`. -/
@[simp]
theorem le_iff [PartialOrder P] (x y : RescaledCone P α hα) :
    x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- Least upper bounds in `RescaledCone P α hα` correspond to least upper bounds of images under
`RescaledCone.val`. -/
theorem isLUB_iff [PartialOrder P] (S : Set (RescaledCone P α hα))
    (x : RescaledCone P α hα) :
    IsLUB S x ↔ IsLUB (RescaledCone.val '' S) x.val := by
  refine ⟨fun ⟨hub, hlb⟩ ↦ ⟨?_, ?_⟩, fun ⟨hub, hlb⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hub hy
  · intro v hv
    exact hlb fun y hy ↦ hv ⟨y, hy, rfl⟩
  · intro y hy
    exact hub ⟨y, hy, rfl⟩
  · intro u hu
    exact hlb (by rintro _ ⟨y, hy, rfl⟩; exact hu hy)

/-- Sequence least upper bounds in `RescaledCone P α hα` correspond to sequence least upper bounds
in `P`. -/
theorem isLUB_range_iff [PartialOrder P] (u : ℕ → RescaledCone P α hα)
    (x : RescaledCone P α hα) :
    IsLUB (Set.range u) x ↔ IsLUB (Set.range fun n ↦ (u n).val) x.val := by
  rw [isLUB_iff, ← Set.range_comp]
  rfl

/-- Precone structure on `RescaledCone P α hα`. -/
instance instPrecone [Order.Precone P] : Order.Precone (RescaledCone P α hα) where
  add_left_cancel' a b c h := ext (Order.Precone.add_left_cancel (congrArg val h))
  eq_zero_of_add_eq_zero a b h :=
    ext (Order.Precone.eq_zero_of_add_eq_zero a.val b.val (congrArg val h))
  le_iff_exists_add a b := by
    rw [le_iff, Order.Precone.le_iff_exists_add]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨of c, ext hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.val, congrArg val hc⟩⟩

end Algebraic

section Cone
variable {P : Type u} [Order.PositiveCone P] {α : ℝ≥0} {hα : 0 < α}

/-- Positive cone structure on `RescaledCone P α hα` with rescaled norm
`coneNorm x = α⁻¹ * coneNorm x.val`. -/
noncomputable instance instPositiveCone : Order.PositiveCone (RescaledCone P α hα) where
  toPrecone := instPrecone
  coneNorm x := α⁻¹ * coneNorm x.val
  coneNorm_smul a x := by
    change α⁻¹ * coneNorm (a • x.val) = a * (α⁻¹ * coneNorm x.val)
    rw [Order.PositiveCone.coneNorm_smul, mul_left_comm]
  eq_zero_of_coneNorm_eq_zero x h := by
    change α⁻¹ * coneNorm x.val = 0 at h
    rcases mul_eq_zero.mp h with hinv | hx
    · exact False.elim (inv_ne_zero hα.ne' hinv)
    · exact ext (Order.PositiveCone.eq_zero_of_coneNorm_eq_zero x.val hx)
  coneNorm_add_le x y := by
    change α⁻¹ * coneNorm (x.val + y.val) ≤ α⁻¹ * coneNorm x.val + α⁻¹ * coneNorm y.val
    rw [← mul_add]
    exact mul_le_mul_right (Order.PositiveCone.coneNorm_add_le x.val y.val) α⁻¹
  coneNorm_le_add x y := by
    change α⁻¹ * coneNorm x.val ≤ α⁻¹ * coneNorm (x.val + y.val)
    exact mul_le_mul_right (Order.PositiveCone.coneNorm_le_add x.val y.val) α⁻¹
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hbdd : ∀ n : ℕ, coneNorm (u n).val ≤ α := fun n ↦ by
      have hn : α⁻¹ * coneNorm (u n).val ≤ 1 := h1 n
      rwa [inv_mul_le_iff₀ hα, mul_one] at hn
    rcases Order.exists_isLUB_of_monotone_bdd hu hbdd with ⟨s, hs, _⟩
    refine ⟨of s, (isLUB_range_iff u (of s)).mpr hs, ?_⟩
    change α⁻¹ * coneNorm s ≤ 1
    rwa [inv_mul_le_iff₀ hα, mul_one]

/-- The cone norm on `RescaledCone P α hα` is `α⁻¹ * coneNorm x.val`. -/
@[simp]
theorem coneNorm_eq (x : RescaledCone P α hα) :
    coneNorm x = α⁻¹ * coneNorm x.val := by
  rfl

/-- The cone norm of `RescaledCone.of x` is `α⁻¹ * coneNorm x`. -/
theorem coneNorm_of (x : P) :
    coneNorm (of x : RescaledCone P α hα) = α⁻¹ * coneNorm x := by
  rfl

/-- Membership in the closed unit ball of `RescaledCone P α hα` is equivalent to
`coneNorm x.val ≤ α`. -/
theorem mem_unitBall_iff (x : RescaledCone P α hα) :
    x ∈ Order.unitBall (RescaledCone P α hα) ↔ coneNorm x.val ≤ α := by
  rw [Order.mem_unitBall_iff, coneNorm_eq, inv_mul_le_iff₀ hα, mul_one]

end Cone

end RescaledCone

/-- Rescale a dual cone functional `ℓ : Order.ConeDual P` by `α⁻¹` so that it becomes a dual
functional on `RescaledCone P α hα`. -/
noncomputable def rescaledConeDual (P : Type u) [Order.PositiveCone P] (α : ℝ≥0) (hα : 0 < α)
    (ℓ : Order.ConeDual P) : Order.ConeDual (RescaledCone P α hα) where
  toFun x := α⁻¹ * ℓ x.val
  map_add' x y := by rw [RescaledCone.val_add, ℓ.map_add, mul_add]
  map_smul' a x := by
    rw [RescaledCone.val_smul, ℓ.map_smul, smul_eq_mul, smul_eq_mul]
    ring
  omegaContinuous' := by
    rw [Order.isOmegaContinuous_cone_iff]
    refine ⟨fun x y hxy ↦ mul_le_mul_right (ℓ.monotone hxy) α⁻¹, fun u hu _ s hs ↦ ?_⟩
    have hlub : IsLUB (Set.range (ℓ ∘ fun n ↦ (u n).val)) (ℓ s.val) :=
      Order.isOmegaContinuous_iff_isLUB.mp ℓ.omegaContinuous hu
        ((RescaledCone.isLUB_range_iff u s).mp hs)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mul_le_mul_right (hlub.1 ⟨n, rfl⟩) α⁻¹
    · intro y hy
      have hinv : 0 < α⁻¹ := inv_pos.mpr hα
      refine (le_inv_mul_iff₀ hinv).mp (hlub.2 ?_)
      rintro _ ⟨n, rfl⟩
      exact (le_inv_mul_iff₀ hinv).mpr (hy ⟨n, rfl⟩)

/-- Unfolding identity for `MeasureTheory.rescaledConeDual`. -/
theorem rescaledConeDual_def (P : Type u) [Order.PositiveCone P] (α : ℝ≥0) (hα : 0 < α)
    (ℓ : Order.ConeDual P) :
    (rescaledConeDual P α hα ℓ : RescaledCone P α hα → ℝ≥0) = fun x ↦ α⁻¹ * ℓ x.val := by
  rfl

/-- Evaluation of `MeasureTheory.rescaledConeDual`. -/
@[simp]
theorem rescaledConeDual_apply (P : Type u) [Order.PositiveCone P] (α : ℝ≥0) (hα : 0 < α)
    (ℓ : Order.ConeDual P) (x : RescaledCone P α hα) :
    rescaledConeDual P α hα ℓ x = α⁻¹ * ℓ x.val := by
  rfl

/-- Rescaling `ℓ` by `α⁻¹` on `RescaledCone P α hα` preserves its dual cone norm. -/
@[simp]
theorem coneDualNorm_rescaledConeDual (P : Type u) [Order.PositiveCone P]
    (α : ℝ≥0) (hα : 0 < α) (ℓ : Order.ConeDual P) :
    Order.coneDualNorm (rescaledConeDual P α hα ℓ) = Order.coneDualNorm ℓ := by
  rw [Order.coneDualNorm_def, Order.coneDualNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [RescaledCone.mem_unitBall_iff] at hx
    refine ⟨α⁻¹ • x.val, ?_, ?_⟩
    · rw [Order.mem_unitBall_iff, Order.PositiveCone.coneNorm_smul, inv_mul_le_iff₀ hα, mul_one]
      exact hx
    · rw [ℓ.map_smul, smul_eq_mul, rescaledConeDual_apply]
  · rintro ⟨y, hy, rfl⟩
    rw [Order.mem_unitBall_iff] at hy
    refine ⟨RescaledCone.of (α • y), ?_, ?_⟩
    · rw [RescaledCone.mem_unitBall_iff, RescaledCone.val_of,
        Order.PositiveCone.coneNorm_smul]
      simpa using mul_le_mul_right hy α
    · rw [rescaledConeDual_apply, RescaledCone.val_of, ℓ.map_smul, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- Rescaled measurability structure on `RescaledCone B α hα` obtained by scaling all tests of
`B` by `α⁻¹`. -/
noncomputable def rescaledMeasurabilityStructure {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    MeasurabilityStructure Ctx (RescaledCone B α hα) where
  tests X := { fun r ↦ rescaledConeDual B α hα (m r) | m ∈ B.ms.tests X }
  le_one_of_mem_unitBall hm r x hx := by
    rcases hm with ⟨m, hm, rfl⟩
    rw [RescaledCone.mem_unitBall_iff] at hx
    have hy : α⁻¹ • x.val ∈ Order.unitBall B := by
      rw [Order.mem_unitBall_iff, Order.PositiveCone.coneNorm_smul, inv_mul_le_iff₀ hα, mul_one]
      exact hx
    have hle := B.ms.le_one_of_mem_unitBall hm r (α⁻¹ • x.val) hy
    simpa [rescaledConeDual_apply, (m r).map_smul, smul_eq_mul] using hle
  measurable_eval_of_mem_unitBall hm x _ := by
    rcases hm with ⟨m, hm, rfl⟩
    exact (B.ms.measurable_eval hm x.val).const_mul α⁻¹
  comp_mem := @fun _ _ _ hm φ hφ ↦ by
    rcases hm with ⟨m, hm, rfl⟩
    exact ⟨fun s ↦ m (φ s), B.ms.comp_mem hm hφ, rfl⟩
  sep x₁ x₂ h := by
    refine RescaledCone.ext (B.ms.sep x₁.val x₂.val fun m hm ↦ ?_)
    have heq := h (fun r ↦ rescaledConeDual B α hα (m r)) ⟨m, hm, rfl⟩
    exact mul_left_cancel₀ (inv_ne_zero hα.ne') heq
  norm_eq_sSup x := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos
      (fun m hm y hy ↦ by
        rcases hm with ⟨m₀, hm₀, rfl⟩
        rw [RescaledCone.mem_unitBall_iff] at hy
        have hz : α⁻¹ • y.val ∈ Order.unitBall B := by
          rw [Order.mem_unitBall_iff, Order.PositiveCone.coneNorm_smul, inv_mul_le_iff₀ hα,
            mul_one]
          exact hy
        simpa [rescaledConeDual_apply, (m₀ default).map_smul, smul_eq_mul] using
          B.ms.le_one_of_mem_unitBall hm₀ default (α⁻¹ • y.val) hz)
      (fun y hy ε hε ↦ ?_) x
    have hy_val : y.val ≠ 0 := fun h0 ↦ hy (RescaledCone.ext h0)
    have hε' : 0 < α * ε := mul_pos hα hε
    rcases B.ms.norm_le_div_add_of_pos hy_val hε' with ⟨m, hm, hm0, hnorm⟩
    let m' : Ctx.Carrier Ctx.zero → Order.ConeDual (RescaledCone B α hα) :=
      fun r ↦ rescaledConeDual B α hα (m r)
    have hm'_mem :
        m' ∈ { fun r ↦ rescaledConeDual B α hα (m₀ r) | m₀ ∈ B.ms.tests Ctx.zero } :=
      ⟨m, hm, rfl⟩
    have hm'0 : m' default ≠ 0 := by
      intro h0
      apply hm0
      refine Order.ConeLinearMap.ext fun z ↦ ?_
      have hz : rescaledConeDual B α hα (m default) (RescaledCone.of z) = 0 := by
        change m' default (RescaledCone.of z) = 0
        rw [h0]
        rfl
      rw [rescaledConeDual_apply, RescaledCone.val_of] at hz
      rcases mul_eq_zero.mp hz with hinv | hmz
      · exact False.elim (inv_ne_zero hα.ne' hinv)
      · rw [Order.ConeLinearMap.zero_coe_apply]
        exact hmz
    refine ⟨m', hm'_mem, hm'0, ?_⟩
    have hnorm_eq :
        m' default y / Order.coneDualNorm (m' default) =
          α⁻¹ * (m default y.val / Order.coneDualNorm (m default)) := by
      change rescaledConeDual B α hα (m default) y /
          Order.coneDualNorm (rescaledConeDual B α hα (m default)) = _
      rw [rescaledConeDual_apply, coneDualNorm_rescaledConeDual, mul_div_assoc']
    rw [RescaledCone.coneNorm_eq, hnorm_eq]
    calc
      α⁻¹ * coneNorm y.val
          ≤ α⁻¹ * (m default y.val / Order.coneDualNorm (m default) + α * ε) :=
        mul_le_mul_right hnorm α⁻¹
      _ = α⁻¹ * (m default y.val / Order.coneDualNorm (m default)) + (α⁻¹ * α) * ε := by
        ring
      _ = α⁻¹ * (m default y.val / Order.coneDualNorm (m default)) + ε := by
        rw [inv_mul_cancel₀ hα.ne', one_mul]

/-- Unfolding identity for `MeasureTheory.rescaledMeasurabilityStructure`. -/
theorem rescaledMeasurabilityStructure_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) (X : Ctx.Obj) :
    (rescaledMeasurabilityStructure B α hα).tests X =
      { fun r ↦ rescaledConeDual B α hα (m r) | m ∈ B.ms.tests X } := by
  rfl

/-- Characterization of the test families of `MeasureTheory.rescaledMeasurabilityStructure`. -/
@[simp]
theorem rescaledMeasurabilityStructure_tests {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) (X : Ctx.Obj) :
    (rescaledMeasurabilityStructure B α hα).tests X =
      { fun r ↦ rescaledConeDual B α hα (m r) | m ∈ B.ms.tests X } := by
  rfl

/-- Homothetic rescaling `α • B` of a measurable cone `B` by `α : ℝ≥0` (`0 < α`). -/
@[expose]
noncomputable def rescaledMeasurableCone {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) : MeasurableCone Ctx :=
  MeasurableCone.of (RescaledCone B α hα) (rescaledMeasurabilityStructure B α hα)

/-- Unfolding identity for `MeasureTheory.rescaledMeasurableCone`. -/
theorem rescaledMeasurableCone_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    rescaledMeasurableCone B α hα =
      MeasurableCone.of (RescaledCone B α hα) (rescaledMeasurabilityStructure B α hα) := by
  rfl

/-- The underlying type of `MeasureTheory.rescaledMeasurableCone B α hα` is
`MeasureTheory.RescaledCone B α hα`. -/
@[simp]
theorem rescaledMeasurableCone_carrier {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    (rescaledMeasurableCone B α hα : Type u) = RescaledCone B α hα := by
  rfl

/-- Characterization of the test families of `MeasureTheory.rescaledMeasurableCone`. -/
@[simp]
theorem rescaledMeasurableCone_tests {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) (X : Ctx.Obj) :
    (rescaledMeasurableCone B α hα).ms.tests X =
      { fun r ↦ rescaledConeDual B α hα (m r) | m ∈ B.ms.tests X } := by
  rfl

/-- Concrete `α = 2` counterexample on `unitMeasurableCone Ctx` showing that rescaling tests by
`α⁻¹` is essential: `(2 : ℝ≥0) • up 1` lies in the closed unit ball of `2 • B` with norm `1`,
yet the unscaled test `uliftNNRealEval` evaluates to `2 > 1`. -/
theorem unscaled_rescaledCone_fails_le_one_of_mem_unitBall (Ctx : MeasurabilityBase.{u})
    (h2 : (0 : ℝ≥0) < 2 := by norm_num) :
    let x : RescaledCone (unitMeasurableCone Ctx) 2 h2 :=
      RescaledCone.of ((2 : ℝ≥0) • Order.ULiftCone.up.{u} (1 : ℝ≥0))
    coneNorm x = 1 ∧
      x ∈ Order.unitBall (RescaledCone (unitMeasurableCone Ctx) 2 h2) ∧
      uliftNNRealEval.{u} x.val = 2 ∧
      ¬ (∀ y ∈ Order.unitBall (RescaledCone (unitMeasurableCone Ctx) 2 h2),
        uliftNNRealEval.{u} y.val ≤ 1) := by
  intro x
  have hnorm : coneNorm x = 1 := by
    change (2 : ℝ≥0)⁻¹ * coneNorm ((2 : ℝ≥0) • Order.ULiftCone.up.{u} (1 : ℝ≥0)) = 1
    rw [Order.PositiveCone.coneNorm_smul]
    simp
  have hball : x ∈ Order.unitBall (RescaledCone (unitMeasurableCone Ctx) 2 h2) := by
    rw [Order.mem_unitBall_iff, hnorm]
  have heval : uliftNNRealEval.{u} x.val = 2 := by
    rw [uliftNNRealEval_apply]
    simp
  refine ⟨hnorm, hball, heval, fun hforall ↦ ?_⟩
  have hle : uliftNNRealEval.{u} x.val ≤ 1 := hforall x hball
  rw [heval] at hle
  exact absurd hle (by norm_num)

/-- A map `γ : Ctx.Carrier X → B` is a measurable path into `B` if and only if
`RescaledCone.of ∘ γ` is a measurable path into `rescaledMeasurableCone B α hα`. -/
theorem isMeasurablePath_rescaled_iff {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α)
    {X : Ctx.Obj} {γ : Ctx.Carrier X → B} :
    IsMeasurablePath (rescaledMeasurableCone B α hα) X (RescaledCone.of ∘ γ) ↔
      IsMeasurablePath B X γ := by
  rw [isMeasurablePath_iff, isMeasurablePath_iff]
  constructor
  · rintro ⟨hcb, hpair⟩
    rcases Order.isConeBounded_iff.mp hcb with ⟨c, hc⟩
    refine ⟨Order.isConeBounded_iff.mpr ⟨α * c, ?_⟩, fun Y m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      have hr : coneNorm ((RescaledCone.of ∘ γ) r : RescaledCone B α hα) ≤ c := hc _ ⟨r, rfl⟩
      change α⁻¹ * coneNorm (γ r) ≤ c at hr
      rwa [inv_mul_le_iff₀ hα] at hr
    · let m' : Ctx.Carrier Y → Order.ConeDual (rescaledMeasurableCone B α hα) :=
        fun r ↦ rescaledConeDual B α hα (m r)
      have hm' : m' ∈ (rescaledMeasurableCone B α hα).ms.tests Y := ⟨m, hm, rfl⟩
      have hmeas := (hpair Y m' hm').const_mul α
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          α * m' p.1 ((RescaledCone.of ∘ γ) p.2)) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 (γ p.2) := by
        funext p
        change α * rescaledConeDual B α hα (m p.1) (RescaledCone.of (γ p.2)) = m p.1 (γ p.2)
        rw [rescaledConeDual_apply, RescaledCone.val_of, ← mul_assoc,
          mul_inv_cancel₀ hα.ne', one_mul]
      exact heq ▸ hmeas
  · rintro ⟨hcb, hpair⟩
    rcases Order.isConeBounded_iff.mp hcb with ⟨c, hc⟩
    refine ⟨Order.isConeBounded_iff.mpr ⟨α⁻¹ * c, ?_⟩, fun Y m' hm' ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      change α⁻¹ * coneNorm (γ r) ≤ α⁻¹ * c
      exact mul_le_mul_right (hc _ ⟨r, rfl⟩) α⁻¹
    · rcases hm' with ⟨m, hm, rfl⟩
      have hmeas := (hpair Y m hm).const_mul α⁻¹
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ α⁻¹ * m p.1 (γ p.2)) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            rescaledConeDual B α hα (m p.1) ((RescaledCone.of ∘ γ) p.2) := by
        funext p
        change α⁻¹ * m p.1 (γ p.2) =
          rescaledConeDual B α hα (m p.1) (RescaledCone.of (γ p.2))
        rw [rescaledConeDual_apply, RescaledCone.val_of]
      exact heq ▸ hmeas

/-- Transport a bundled measurable path into `B` to a bundled measurable path into
`rescaledMeasurableCone B α hα`. -/
@[expose]
noncomputable def rescaledToMeasurablePath {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath B X) :
    MeasurablePath (rescaledMeasurableCone B α hα) X where
  toFun := RescaledCone.of ∘ γ
  isMeasurablePath' := (isMeasurablePath_rescaled_iff B α hα).mpr γ.isMeasurablePath

/-- Unfolding identity for `MeasureTheory.rescaledToMeasurablePath`. -/
theorem rescaledToMeasurablePath_def {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath B X) :
    rescaledToMeasurablePath B α hα γ =
      ⟨RescaledCone.of ∘ γ, (isMeasurablePath_rescaled_iff B α hα).mpr γ.isMeasurablePath⟩ := by
  rfl

/-- Evaluation of `MeasureTheory.rescaledToMeasurablePath`. -/
@[simp]
theorem rescaledToMeasurablePath_apply {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath B X) (r : Ctx.Carrier X) :
    rescaledToMeasurablePath B α hα γ r = RescaledCone.of (γ r) := by
  rfl

/-- Extract a bundled measurable path into `B` from a bundled measurable path into
`rescaledMeasurableCone B α hα`. -/
@[expose]
noncomputable def ofRescaledPath {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} {α : ℝ≥0} {hα : 0 < α} {X : Ctx.Obj}
    (γ : MeasurablePath (rescaledMeasurableCone B α hα) X) :
    MeasurablePath B X where
  toFun r := RescaledCone.val (γ r)
  isMeasurablePath' := by
    have hcomp :
        (RescaledCone.of ∘ fun r ↦ RescaledCone.val (γ r) :
          Ctx.Carrier X → rescaledMeasurableCone B α hα) = γ := by
      funext r
      exact RescaledCone.of_val (γ r)
    rw [← isMeasurablePath_rescaled_iff B α hα, hcomp]
    exact γ.isMeasurablePath

/-- Unfolding identity for `MeasureTheory.ofRescaledPath`. -/
theorem ofRescaledPath_def {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} {α : ℝ≥0} {hα : 0 < α} {X : Ctx.Obj}
    (γ : MeasurablePath (rescaledMeasurableCone B α hα) X) :
    (ofRescaledPath γ : Ctx.Carrier X → B) = fun r ↦ RescaledCone.val (γ r) := by
  rfl

/-- Evaluation of `MeasureTheory.ofRescaledPath`. -/
@[simp]
theorem ofRescaledPath_apply {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} {α : ℝ≥0} {hα : 0 < α} {X : Ctx.Obj}
    (γ : MeasurablePath (rescaledMeasurableCone B α hα) X) (r : Ctx.Carrier X) :
    ofRescaledPath γ r = RescaledCone.val (γ r) := by
  rfl

/-- Round-trip identity `ofRescaledPath (rescaledToMeasurablePath B α hα γ) = γ`. -/
@[simp]
theorem ofRescaledPath_rescaledToMeasurablePath {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath B X) :
    ofRescaledPath (rescaledToMeasurablePath B α hα γ) = γ := by
  ext r
  rfl

/-- Round-trip identity `rescaledToMeasurablePath B α hα (ofRescaledPath γ) = γ`. -/
@[simp]
theorem rescaledToMeasurablePath_ofRescaledPath {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath (rescaledMeasurableCone B α hα) X) :
    rescaledToMeasurablePath B α hα (ofRescaledPath γ) = γ := by
  ext r
  exact RescaledCone.of_val (γ r)

/-! ### 3. Integrability of Rescaled Cones and Non-Vacuity Witnesses -/

/-- A point `y` is a cone integral of `β` against `μ` in `rescaledMeasurableCone B α hα` if and
only if `y.val` is a cone integral of `ofRescaledPath β` against `μ` in `B`. -/
theorem hasConeIntegral_rescaled_iff {Ctx : MeasurabilityBase.{u}}
    (B : MeasurableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (β : MeasurablePath (rescaledMeasurableCone B α hα) X)
    (μ : Measure (Ctx.Carrier X)) (y : rescaledMeasurableCone B α hα) :
    HasConeIntegral (rescaledMeasurableCone B α hα) β μ y ↔
      HasConeIntegral B (ofRescaledPath β) μ (RescaledCone.val y) := by
  let y' : RescaledCone B α hα := y
  rw [hasConeIntegral_iff, hasConeIntegral_iff]
  have hleft_eq :
      ∀ m : Ctx.Carrier Ctx.zero → Order.ConeDual B,
        ((rescaledConeDual B α hα (m default) y' : ℝ≥0) : ℝ≥0∞) =
          (α : ℝ≥0∞)⁻¹ * (m default (RescaledCone.val y') : ℝ≥0∞) := fun m ↦ by
    rw [rescaledConeDual_apply, ENNReal.coe_mul, ENNReal.coe_inv hα.ne']
  have hright_eq :
      ∀ m : Ctx.Carrier Ctx.zero → Order.ConeDual B,
        m ∈ B.ms.tests Ctx.zero →
        (∫⁻ r, ((rescaledConeDual B α hα (m default) (β r : RescaledCone B α hα) : ℝ≥0) :
            ℝ≥0∞) ∂μ) =
          (α : ℝ≥0∞)⁻¹ * ∫⁻ r, (m default (ofRescaledPath β r) : ℝ≥0∞) ∂μ := fun m hm ↦ by
    have hint :
        (fun r ↦ ((rescaledConeDual B α hα (m default)
            (β r : RescaledCone B α hα) : ℝ≥0) : ℝ≥0∞)) =
          fun r ↦ (α : ℝ≥0∞)⁻¹ * (m default (ofRescaledPath β r) : ℝ≥0∞) := by
      funext r
      let x : RescaledCone B α hα := β r
      change ((rescaledConeDual B α hα (m default) x : ℝ≥0) : ℝ≥0∞) = _
      rw [rescaledConeDual_apply, ENNReal.coe_mul, ENNReal.coe_inv hα.ne', ofRescaledPath_apply]
    rw [hint,
      lintegral_const_mul _ (((ofRescaledPath β).measurable_test_comp hm).coe_nnreal_ennreal)]
  constructor
  · intro hy m hm
    have hm' :
        (fun s ↦ rescaledConeDual B α hα (m s)) ∈
          (rescaledMeasurableCone B α hα).ms.tests Ctx.zero :=
      ⟨m, hm, rfl⟩
    have hspec := hy (fun s ↦ rescaledConeDual B α hα (m s)) hm'
    change ((rescaledConeDual B α hα (m default) y' : ℝ≥0) : ℝ≥0∞) =
      ∫⁻ r, ((rescaledConeDual B α hα (m default) (β r : RescaledCone B α hα) : ℝ≥0) :
        ℝ≥0∞) ∂μ at hspec
    rw [hleft_eq m, hright_eq m hm] at hspec
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hα.ne'))).mp hspec
  · intro hy m' hm'
    rcases hm' with ⟨m, hm, rfl⟩
    change ((rescaledConeDual B α hα (m default) y' : ℝ≥0) : ℝ≥0∞) =
      ∫⁻ r, ((rescaledConeDual B α hα (m default) (β r : RescaledCone B α hα) : ℝ≥0) :
        ℝ≥0∞) ∂μ
    rw [hleft_eq m, hright_eq m hm, hy m hm]

/-- Homothetic rescaling preserves integrability of measurable cones. -/
theorem isIntegrableCone_rescaled {Ctx : MeasurabilityBase.{u}}
    {B : MeasurableCone Ctx} (hB : IsIntegrableCone B) (α : ℝ≥0) (hα : 0 < α) :
    IsIntegrableCone (rescaledMeasurableCone B α hα) := by
  rw [isIntegrableCone_iff] at hB ⊢
  intro X β μ _
  rcases hB X (ofRescaledPath β) μ with ⟨x, hx⟩
  refine ⟨RescaledCone.of x, ?_⟩
  exact (hasConeIntegral_rescaled_iff B α hα β μ (RescaledCone.of x)).mpr hx

/-- Homothetic rescaling `α • B` of an integrable cone `B` by `α : ℝ≥0` (`0 < α`). -/
@[expose]
noncomputable def rescaledIntegrableCone {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) : IntegrableCone Ctx :=
  IntegrableCone.of (rescaledMeasurableCone B.toMeasurableCone α hα)
    (isIntegrableCone_rescaled B.isIntegrable α hα)

/-- Unfolding identity for `MeasureTheory.rescaledIntegrableCone`. -/
theorem rescaledIntegrableCone_def {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    rescaledIntegrableCone B α hα =
      IntegrableCone.of (rescaledMeasurableCone B.toMeasurableCone α hα)
        (isIntegrableCone_rescaled B.isIntegrable α hα) := by
  rfl

/-- The underlying type of `MeasureTheory.rescaledIntegrableCone B α hα` is
`MeasureTheory.RescaledCone B α hα`. -/
theorem rescaledIntegrableCone_carrier {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    (rescaledIntegrableCone B α hα : Type u) = RescaledCone B α hα := by
  rfl

/-- The underlying measurable cone of `MeasureTheory.rescaledIntegrableCone B α hα` is
`MeasureTheory.rescaledMeasurableCone B.toMeasurableCone α hα`. -/
@[simp]
theorem rescaledIntegrableCone_toMeasurableCone {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) :
    (rescaledIntegrableCone B α hα).toMeasurableCone =
      rescaledMeasurableCone B.toMeasurableCone α hα := by
  rfl

/-- Cone integration in `rescaledIntegrableCone B α hα` agrees with cone integration in `B` via
`RescaledCone.of` and `ofRescaledPath`. -/
theorem coneIntegral_rescaled {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (β : MeasurablePath (rescaledMeasurableCone B.toMeasurableCone α hα) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    (rescaledIntegrableCone B α hα).coneIntegral β μ =
      RescaledCone.of (B.coneIntegral (ofRescaledPath β) μ) := by
  refine (rescaledIntegrableCone B α hα).coneIntegral_eq_of_hasConeIntegral ?_
  exact (hasConeIntegral_rescaled_iff B.toMeasurableCone α hα β μ
    (RescaledCone.of (B.coneIntegral (ofRescaledPath β) μ))).mpr
    (B.hasConeIntegral_coneIntegral (ofRescaledPath β) μ)

/-- Underlying value of a cone integral in `rescaledIntegrableCone B α hα`. -/
@[simp]
theorem val_coneIntegral_rescaled {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (β : MeasurablePath (rescaledMeasurableCone B.toMeasurableCone α hα) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    RescaledCone.val ((rescaledIntegrableCone B α hα).coneIntegral β μ) =
      B.coneIntegral (ofRescaledPath β) μ := by
  rw [coneIntegral_rescaled, RescaledCone.val_of]

/-- Cone integration of a transported path `rescaledToMeasurablePath B.toMeasurableCone α hα γ`
in `rescaledIntegrableCone B α hα`. -/
@[simp]
theorem coneIntegral_rescaledToMeasurablePath {Ctx : MeasurabilityBase.{u}}
    (B : IntegrableCone Ctx) (α : ℝ≥0) (hα : 0 < α) {X : Ctx.Obj}
    (γ : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    (rescaledIntegrableCone B α hα).coneIntegral
        (rescaledToMeasurablePath B.toMeasurableCone α hα γ) μ =
      RescaledCone.of (B.coneIntegral γ μ) := by
  rw [coneIntegral_rescaled, ofRescaledPath_rescaledToMeasurablePath]

/-- Non-vacuity witness: `RescaledCone.of (ULiftCone.up α)` in
`rescaledMeasurableCone (unitMeasurableCone Ctx) α hα` is nonzero, has cone norm `1`, and is
detected by an arity-zero rescaled test evaluating to `1`. -/
theorem rescaledMeasurableCone_unit_ne_zero (Ctx : MeasurabilityBase.{u})
    (α : ℝ≥0) (hα : 0 < α) :
    (RescaledCone.of (α := α) (hα := hα) (Order.ULiftCone.up.{u} α) :
        RescaledCone (unitMeasurableCone Ctx) α hα) ≠ 0 ∧
      coneNorm
        (RescaledCone.of (α := α) (hα := hα) (Order.ULiftCone.up.{u} α) :
          RescaledCone (unitMeasurableCone Ctx) α hα) = 1 ∧
      ∃ m ∈ (rescaledMeasurableCone (unitMeasurableCone Ctx) α hα).ms.tests Ctx.zero,
        m default (RescaledCone.of (α := α) (hα := hα) (Order.ULiftCone.up.{u} α) :
          RescaledCone (unitMeasurableCone Ctx) α hα) = 1 := by
  have hnorm :
      coneNorm
        (RescaledCone.of (α := α) (hα := hα) (Order.ULiftCone.up.{u} α) :
          RescaledCone (unitMeasurableCone Ctx) α hα) = 1 := by
    change α⁻¹ * coneNorm (Order.ULiftCone.up.{u} α) = 1
    rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
    exact inv_mul_cancel₀ hα.ne'
  refine ⟨?_, hnorm, ?_⟩
  · intro h0
    have h1 :
        coneNorm
          (RescaledCone.of (α := α) (hα := hα) (Order.ULiftCone.up.{u} α) :
            RescaledCone (unitMeasurableCone Ctx) α hα) = 0 := by
      rw [h0, Order.coneNorm_zero]
    rw [hnorm] at h1
    exact one_ne_zero h1
  · rcases (unitMeasurableCone_one_ne_zero Ctx).2 with ⟨m, hm, hm1⟩
    have hm_mem :
        (fun r ↦ rescaledConeDual (unitMeasurableCone Ctx) α hα (m r)) ∈
          (rescaledMeasurableCone (unitMeasurableCone Ctx) α hα).ms.tests Ctx.zero :=
      ⟨m, hm, rfl⟩
    refine ⟨fun r ↦ rescaledConeDual (unitMeasurableCone Ctx) α hα (m r), hm_mem, ?_⟩
    let x : RescaledCone (unitMeasurableCone Ctx) α hα :=
      RescaledCone.of (Order.ULiftCone.up.{u} α)
    change rescaledConeDual (unitMeasurableCone Ctx) α hα (m default) x = 1
    let f : Order.ConeDual (Order.ULiftCone.{u} ℝ≥0) := m default
    have hsmul_up :
        (Order.ULiftCone.up.{u} α : Order.ULiftCone.{u} ℝ≥0) =
          α • Order.ULiftCone.up.{u} (1 : ℝ≥0) :=
      Order.ULiftCone.ext (by simp)
    have hf1 : f (Order.ULiftCone.up.{u} (1 : ℝ≥0)) = 1 := hm1
    change α⁻¹ * f (Order.ULiftCone.up.{u} α) = 1
    rw [hsmul_up, f.map_smul, smul_eq_mul, hf1, mul_one]
    exact inv_mul_cancel₀ hα.ne'

end MeasureTheory
