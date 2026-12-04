module

public import PaperLib.Algebra.VectorLattice.Projection
public import PaperLib.Algebra.VectorLattice.FAlgebra
public import PaperLib.Analysis.BanachLattice.RieszSpace.Basic
public import PaperLib.Analysis.BanachLattice.RieszSpace.ExtendedContinuous

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $f$-Algebra Functional Calculus and Lateral Completeness on `ExtendedContinuous K`

This module develops the Archimedean property of Dedekind-complete lattice groups, the
semiprime $f$-algebra calculus, continuous functional calculus, order continuity, principal band
unit projections, and lateral/universal completeness of `ExtendedContinuous K` (`C^∞(K)`) for
any extremally disconnected topological space `K`:

1. **Archimedean property of Dedekind-complete lattice groups**:
   `PaperLib.RieszSpace.isArchimedeanLatticeGroup_of_conditionallyComplete` derives
   `IsArchimedeanLatticeGroup E` from `ConditionallyCompleteLattice E` via
   `PaperLib.RieszSpace.eq_zero_of_nsmul_le`.
2. **$f$-algebra and functional calculus on `ExtendedContinuous K`**:
   - `extendedContinuous_isFAlgebra`, `extendedContinuous_isSemiprimeFAlgebra`,
     `extendedContinuous_mul_eq_sup_mul_inf`, `extendedContinuous_inf_eq_zero_of_mul_eq_zero`,
     `extendedContinuous_mul_posPart`, and `extendedContinuous_mul_negPart`.
   - Reciprocals of elements bounded below by `1` (`extendedContinuousInvOfGeOne`) and positive
     real powers (`extendedContinuousRpowPos`) via `ExtendedContinuous.compReal`.
   - Order-continuity of real functional calculus (`extendedContinuous_compReal_isLUB`),
     upward truncation (`extendedContinuous_isLUB_truncate_nat`), order-continuity of
     multiplication by nonnegative elements (`extendedContinuous_mul_isLUB_of_nonneg`), and
     principal band unit projections (`extendedContinuousPrincipalBandUnit`).
3. **Lateral and universal completeness of `ExtendedContinuous K`**:
   `extendedContinuous_isLaterallyComplete` and `extendedContinuous_isUniversallyComplete` prove
   that every nonempty pairwise disjoint subset of the positive cone has a supremum in
   `ExtendedContinuous K`.

## Main declarations

- `PaperLib.RieszSpace.isArchimedeanLatticeGroup_of_conditionallyComplete`
- `PaperLib.RieszSpace.extendedContinuous_isFAlgebra`,
  `PaperLib.RieszSpace.extendedContinuous_isSemiprimeFAlgebra`,
  `PaperLib.RieszSpace.extendedContinuous_mul_eq_sup_mul_inf`,
  `PaperLib.RieszSpace.extendedContinuous_inf_eq_zero_of_mul_eq_zero`,
  `PaperLib.RieszSpace.extendedContinuous_mul_posPart`,
  `PaperLib.RieszSpace.extendedContinuous_mul_negPart`
- `PaperLib.RieszSpace.extendedContinuousInvOfGeOne`,
  `PaperLib.RieszSpace.extendedContinuousRpowPos`,
  `PaperLib.RieszSpace.extendedContinuous_compReal_isLUB`,
  `PaperLib.RieszSpace.extendedContinuous_isLUB_truncate_nat`,
  `PaperLib.RieszSpace.extendedContinuous_mul_isLUB_of_nonneg`,
  `PaperLib.RieszSpace.extendedContinuousPrincipalBandUnit`,
  `PaperLib.RieszSpace.extendedContinuous_isLaterallyComplete`,
  `PaperLib.RieszSpace.extendedContinuous_isUniversallyComplete`
-/

public section

namespace PaperLib.RieszSpace

open Set Topology Filter
open scoped PaperLib.ContinuousMap

section Archimedean

/-- Every Dedekind-complete lattice-ordered abelian group is Archimedean. -/
theorem isArchimedeanLatticeGroup_of_conditionallyComplete (E : Type*) [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] : IsArchimedeanLatticeGroup E :=
  isArchimedeanLatticeGroup_iff.mpr fun _ _ hx _ h ↦ eq_zero_of_nsmul_le hx h

end Archimedean

section ExtendedContinuousCalculus

variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

omit [ExtremallyDisconnected K] in
private lemma coe_toReal_of_mem {f : ExtendedContinuous K} {ω : K} (hω : ω ∈ f.finiteLocus) :
    ((f ω).toReal : EReal) = f ω :=
  EReal.coe_toReal hω.1 hω.2

omit [ExtremallyDisconnected K] in
private lemma nonneg_toReal_of_nonneg {f : ExtendedContinuous K} (hf : 0 ≤ f) {ω : K}
    (hω : ω ∈ f.finiteLocus) : 0 ≤ (f ω).toReal := by
  have h0 : ((0 : ℝ) : EReal) ≤ ((f ω).toReal : EReal) := by
    rw [EReal.coe_zero, coe_toReal_of_mem hω]
    exact hf ω
  exact EReal.coe_le_coe_iff.mp h0

omit [ExtremallyDisconnected K] in
private lemma toReal_le_toReal_of_le {f g : ExtendedContinuous K} (hfg : f ≤ g) {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : (f ω).toReal ≤ (g ω).toReal := by
  have h : ((f ω).toReal : EReal) ≤ ((g ω).toReal : EReal) := by
    rw [coe_toReal_of_mem hf, coe_toReal_of_mem hg]
    exact hfg ω
  exact EReal.coe_le_coe_iff.mp h

private lemma mem_finiteLocus_mul {f g : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) (hg : ω ∈ g.finiteLocus) : ω ∈ (f * g).finiteLocus := by
  rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.mul_apply_of_mem hf hg,
    ← coe_toReal_of_mem hf, ← coe_toReal_of_mem hg, ← EReal.coe_mul]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private lemma mem_finiteLocus_pow {f : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) : ∀ n : ℕ, ω ∈ (f ^ n).finiteLocus
  | 0 => by simp [ExtendedContinuous.finiteLocus_one]
  | n + 1 => by
    rw [pow_succ]
    exact mem_finiteLocus_mul (mem_finiteLocus_pow hf n) hf

private lemma pow_apply_of_mem {f : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) : ∀ n : ℕ, (f ^ n) ω = (((f ω).toReal ^ n : ℝ) : EReal)
  | 0 => by simp [ExtendedContinuous.one_apply]
  | n + 1 => by
    rw [pow_succ, ExtendedContinuous.mul_apply_of_mem (mem_finiteLocus_pow hf n) hf,
      pow_apply_of_mem hf n, pow_succ, EReal.coe_mul, coe_toReal_of_mem hf]

private lemma mem_finiteLocus_smul (c : ℝ) {f : ExtendedContinuous K} {ω : K}
    (hf : ω ∈ f.finiteLocus) : ω ∈ (c • f).finiteLocus := by
  rw [ExtendedContinuous.mem_finiteLocus, ExtendedContinuous.smul_apply_of_mem c hf,
    ← coe_toReal_of_mem hf, ← EReal.coe_mul]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private lemma ereal_coe_min (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe h)]

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

/-- `ExtendedContinuous K` on an extremally disconnected space `K` is an $f$-algebra. -/
theorem extendedContinuous_isFAlgebra : VectorLattice.IsFAlgebra (ExtendedContinuous K) := by
  refine VectorLattice.isFAlgebra_iff.mpr ⟨fun x y hx hy ↦ mul_nonneg hx hy, ?_, ?_⟩
  · intro x y z hxy hz
    refine ExtendedContinuous.ext_on_dense (ExtendedContinuous.dense_inter₃_finiteLocus x y z)
      fun ω ⟨⟨hx, hy⟩, hzω⟩ ↦ ?_
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.mul_apply_of_mem hzω hx,
      ExtendedContinuous.zero_apply, ← coe_toReal_of_mem hx, ← coe_toReal_of_mem hy,
      ← coe_toReal_of_mem hzω, ← EReal.coe_mul, ← ereal_coe_min, ← EReal.coe_zero]
    have hxyω : (x ω).toReal ⊓ (y ω).toReal = 0 := by
      have h0 : ((x ⊓ y) ω) = (0 : ExtendedContinuous K) ω := congrArg (fun f ↦ f ω) hxy
      rw [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply,
        ← coe_toReal_of_mem hx, ← coe_toReal_of_mem hy, ← ereal_coe_min, ← EReal.coe_zero] at h0
      exact EReal.coe_eq_coe_iff.mp h0
    have hz0 : 0 ≤ (z ω).toReal := nonneg_toReal_of_nonneg hz hzω
    exact congrArg (fun r : ℝ ↦ (r : EReal))
      (VectorLattice.IsFAlgebra.mul_left_inf_eq_zero hxyω hz0)
  · intro x y z hxy hz
    rw [mul_comm x z]
    refine ExtendedContinuous.ext_on_dense (ExtendedContinuous.dense_inter₃_finiteLocus x y z)
      fun ω ⟨⟨hx, hy⟩, hzω⟩ ↦ ?_
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.mul_apply_of_mem hzω hx,
      ExtendedContinuous.zero_apply, ← coe_toReal_of_mem hx, ← coe_toReal_of_mem hy,
      ← coe_toReal_of_mem hzω, ← EReal.coe_mul, ← ereal_coe_min, ← EReal.coe_zero]
    have hxyω : (x ω).toReal ⊓ (y ω).toReal = 0 := by
      have h0 : ((x ⊓ y) ω) = (0 : ExtendedContinuous K) ω := congrArg (fun f ↦ f ω) hxy
      rw [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply,
        ← coe_toReal_of_mem hx, ← coe_toReal_of_mem hy, ← ereal_coe_min, ← EReal.coe_zero] at h0
      exact EReal.coe_eq_coe_iff.mp h0
    have hz0 : 0 ≤ (z ω).toReal := nonneg_toReal_of_nonneg hz hzω
    exact congrArg (fun r : ℝ ↦ (r : EReal))
      (VectorLattice.IsFAlgebra.mul_left_inf_eq_zero hxyω hz0)

/-- `ExtendedContinuous K` on an extremally disconnected space `K` is a semiprime $f$-algebra. -/
theorem extendedContinuous_isSemiprimeFAlgebra :
    VectorLattice.IsSemiprimeFAlgebra (ExtendedContinuous K) := by
  have : IsArchimedeanLatticeGroup (ExtendedContinuous K) :=
    isArchimedeanLatticeGroup_of_conditionallyComplete (ExtendedContinuous K)
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  exact VectorLattice.IsFAlgebra.toIsSemiprimeFAlgebra_of_ring

/-- For nonnegative `a, b : ExtendedContinuous K`, `a * b = (a ⊔ b) * (a ⊓ b)`. -/
theorem extendedContinuous_mul_eq_sup_mul_inf {a b : ExtendedContinuous K} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a * b = (a ⊔ b) * (a ⊓ b) := by
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  have hab : 0 ≤ a ⊓ b := le_inf ha hb
  rw [VectorLattice.sup_mul_of_nonneg hab, VectorLattice.mul_inf_of_nonneg ha,
    VectorLattice.mul_inf_of_nonneg hb, mul_comm b a]
  refine le_antisymm ?_ (sup_le inf_le_right inf_le_left)
  refine ExtendedContinuous.le_of_dense (ExtendedContinuous.dense_inter_finiteLocus a b)
    fun ω ⟨haω, hbω⟩ ↦ ?_
  have ha0 : 0 ≤ (a ω).toReal := nonneg_toReal_of_nonneg ha haω
  have hb0 : 0 ≤ (b ω).toReal := nonneg_toReal_of_nonneg hb hbω
  rw [ExtendedContinuous.sup_apply, ExtendedContinuous.inf_apply, ExtendedContinuous.inf_apply,
    ExtendedContinuous.mul_apply_of_mem haω hbω, ExtendedContinuous.mul_apply_of_mem haω haω,
    ExtendedContinuous.mul_apply_of_mem hbω hbω, ← coe_toReal_of_mem haω, ← coe_toReal_of_mem hbω,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← ereal_coe_min, ← ereal_coe_min,
    ← ereal_coe_max]
  refine EReal.coe_le_coe ?_
  rcases le_total (a ω).toReal (b ω).toReal with h | h
  · exact le_max_of_le_right (le_min le_rfl (mul_le_mul_of_nonneg_right h hb0))
  · exact le_max_of_le_left (le_min (mul_le_mul_of_nonneg_left h ha0) le_rfl)

/-- In `ExtendedContinuous K`, if `a, b ≥ 0` and `a * b = 0`, then `a ⊓ b = 0`. -/
theorem extendedContinuous_inf_eq_zero_of_mul_eq_zero {a b : ExtendedContinuous K} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b = 0) : a ⊓ b = 0 := by
  have : VectorLattice.IsSemiprimeFAlgebra (ExtendedContinuous K) :=
    extendedContinuous_isSemiprimeFAlgebra
  have hle : (a ⊓ b) * (a ⊓ b) ≤ 0 := by
    calc (a ⊓ b) * (a ⊓ b) ≤ a * b :=
          VectorLattice.mul_le_mul inf_le_left inf_le_right (le_inf ha hb) ha
      _ = 0 := hab
  have hsq : (a ⊓ b) * (a ⊓ b) = 0 := le_antisymm hle (mul_nonneg (le_inf ha hb) (le_inf ha hb))
  exact VectorLattice.IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero hsq

/-- Multiplication by a nonnegative `a : ExtendedContinuous K` commutes with positive parts. -/
theorem extendedContinuous_mul_posPart {a b : ExtendedContinuous K} (ha : 0 ≤ a) :
    (a * b)⁺ = a * b⁺ := by
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  rw [posPart_def, posPart_def, VectorLattice.mul_sup_of_nonneg ha, mul_zero]

/-- Multiplication by a nonnegative `a : ExtendedContinuous K` commutes with negative parts. -/
theorem extendedContinuous_mul_negPart {a b : ExtendedContinuous K} (ha : 0 ≤ a) :
    (a * b)⁻ = a * b⁻ := by
  rw [← posPart_neg, ← posPart_neg, ← mul_neg, extendedContinuous_mul_posPart ha]

/-! #### Reciprocals of Elements Bounded Below by `1` -/

private noncomputable def invOfGeOneMap : C(ℝ, ℝ) :=
  ⟨fun t ↦ (max t 1)⁻¹,
    (continuous_id.max continuous_const).inv₀ fun t ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one
      (le_max_right t 1))⟩

/-- Functional-calculus inverse of `max h 1` in `ExtendedContinuous K`. -/
noncomputable def extendedContinuousInvOfGeOne (h : ExtendedContinuous K) :
    ExtendedContinuous K :=
  ExtendedContinuous.compReal invOfGeOneMap h

/-- Definitional unfolding of `extendedContinuousInvOfGeOne`. -/
theorem extendedContinuousInvOfGeOne_def (h : ExtendedContinuous K) :
    extendedContinuousInvOfGeOne h =
      ExtendedContinuous.compReal
        ⟨fun t ↦ (max t 1)⁻¹,
          (continuous_id.max continuous_const).inv₀ fun t ↦
            ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right t 1))⟩ h := by
  unfold extendedContinuousInvOfGeOne invOfGeOneMap
  rfl

/-- Pointwise evaluation of `extendedContinuousInvOfGeOne` on `h.finiteLocus`. -/
@[simp]
theorem extendedContinuousInvOfGeOne_apply_of_mem {h : ExtendedContinuous K} {ω : K}
    (hω : ω ∈ h.finiteLocus) :
    extendedContinuousInvOfGeOne h ω = (((max (h ω).toReal 1)⁻¹ : ℝ) : EReal) := by
  rw [extendedContinuousInvOfGeOne_def, ExtendedContinuous.compReal_apply_of_mem hω]
  rfl

/-- `extendedContinuousInvOfGeOne h` is always nonnegative. -/
theorem extendedContinuousInvOfGeOne_nonneg (h : ExtendedContinuous K) :
    0 ≤ extendedContinuousInvOfGeOne h := by
  refine ExtendedContinuous.le_of_dense h.dense_finiteLocus fun ω hω ↦ ?_
  rw [extendedContinuousInvOfGeOne_apply_of_mem hω, ExtendedContinuous.zero_apply,
    ← EReal.coe_zero]
  exact EReal.coe_le_coe (inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ _)))

/-- `extendedContinuousInvOfGeOne h` is always bounded above by `1`. -/
theorem extendedContinuousInvOfGeOne_le_one (h : ExtendedContinuous K) :
    extendedContinuousInvOfGeOne h ≤ 1 := by
  refine ExtendedContinuous.le_of_dense h.dense_finiteLocus fun ω hω ↦ ?_
  rw [extendedContinuousInvOfGeOne_apply_of_mem hω, ExtendedContinuous.one_apply, ← EReal.coe_one]
  exact EReal.coe_le_coe (inv_le_one_of_one_le₀ (le_max_right _ _))

/-- Right inverse property for `h ≥ 1`: `h * extendedContinuousInvOfGeOne h = 1`. -/
theorem extendedContinuous_mul_invOfGeOne {h : ExtendedContinuous K} (hh : 1 ≤ h) :
    h * extendedContinuousInvOfGeOne h = 1 := by
  refine ExtendedContinuous.ext_on_dense h.dense_finiteLocus fun ω hω ↦ ?_
  have hinv : ω ∈ (extendedContinuousInvOfGeOne h).finiteLocus := by
    rw [extendedContinuousInvOfGeOne_def]
    exact ExtendedContinuous.finiteLocus_subset_compReal _ h hω
  have h1 : (1 : ℝ) ≤ (h ω).toReal := by
    have hle : ((1 : ℝ) : EReal) ≤ ((h ω).toReal : EReal) := by
      rw [EReal.coe_one, coe_toReal_of_mem hω]
      exact hh ω
    exact EReal.coe_le_coe_iff.mp hle
  have hreal : (h ω).toReal * (max (h ω).toReal 1)⁻¹ = 1 := by
    rw [max_eq_left h1, mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one h1))]
  rw [ExtendedContinuous.mul_apply_of_mem hω hinv, extendedContinuousInvOfGeOne_apply_of_mem hω,
    ExtendedContinuous.one_apply]
  conv_lhs =>
    arg 1
    rw [← coe_toReal_of_mem hω]
  rw [← EReal.coe_mul, hreal, EReal.coe_one]

/-- Left inverse property for `h ≥ 1`: `extendedContinuousInvOfGeOne h * h = 1`. -/
theorem extendedContinuousInvOfGeOne_mul {h : ExtendedContinuous K} (hh : 1 ≤ h) :
    extendedContinuousInvOfGeOne h * h = 1 := by
  rw [mul_comm]
  exact extendedContinuous_mul_invOfGeOne hh

/-! #### Positive Real Powers on `ExtendedContinuous K` -/

private noncomputable def rpowPosMap (p : ℝ) (hp : 0 < p) : C(ℝ, ℝ) :=
  ⟨fun t ↦ (max t 0) ^ p,
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp.le⟩

/-- Positive real power `(f⁺)^p` in `ExtendedContinuous K` for `p > 0` (and `1` for `p ≤ 0`). -/
noncomputable def extendedContinuousRpowPos (p : ℝ) (f : ExtendedContinuous K) :
    ExtendedContinuous K :=
  if hp : 0 < p then ExtendedContinuous.compReal (rpowPosMap p hp) f else 1

/-- Definitional unfolding of `extendedContinuousRpowPos` for `p > 0`. -/
theorem extendedContinuousRpowPos_of_pos {p : ℝ} (hp : 0 < p) (f : ExtendedContinuous K) :
    extendedContinuousRpowPos p f =
      ExtendedContinuous.compReal
        ⟨fun t ↦ (max t 0) ^ p,
          (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp.le⟩ f := by
  simp [extendedContinuousRpowPos, hp, rpowPosMap]

/-- Pointwise evaluation of `extendedContinuousRpowPos` on `f.finiteLocus` when `0 < p`. -/
@[simp]
theorem extendedContinuousRpowPos_apply_of_mem {p : ℝ} (hp : 0 < p) {f : ExtendedContinuous K}
    {ω : K} (hω : ω ∈ f.finiteLocus) :
    extendedContinuousRpowPos p f ω = (((max (f ω).toReal 0) ^ p : ℝ) : EReal) := by
  rw [extendedContinuousRpowPos_of_pos hp, ExtendedContinuous.compReal_apply_of_mem hω]
  rfl

private lemma finiteLocus_subset_rpowPos {p : ℝ} (hp : 0 < p) (f : ExtendedContinuous K) :
    f.finiteLocus ⊆ (extendedContinuousRpowPos p f).finiteLocus := by
  rw [extendedContinuousRpowPos_of_pos hp]
  exact ExtendedContinuous.finiteLocus_subset_compReal _ f

/-- For `0 < p`, `extendedContinuousRpowPos p f` is nonnegative. -/
theorem extendedContinuousRpowPos_nonneg {p : ℝ} (hp : 0 < p) (f : ExtendedContinuous K) :
    0 ≤ extendedContinuousRpowPos p f := by
  refine ExtendedContinuous.le_of_dense f.dense_finiteLocus fun ω hω ↦ ?_
  rw [extendedContinuousRpowPos_apply_of_mem hp hω, ExtendedContinuous.zero_apply,
    ← EReal.coe_zero]
  exact EReal.coe_le_coe (Real.rpow_nonneg (le_max_right _ _) p)

/-- Monotonicity of `extendedContinuousRpowPos p` for `0 < p`. -/
theorem extendedContinuousRpowPos_mono {p : ℝ} (hp : 0 < p) {f g : ExtendedContinuous K}
    (hfg : f ≤ g) : extendedContinuousRpowPos p f ≤ extendedContinuousRpowPos p g := by
  refine ExtendedContinuous.le_of_dense (ExtendedContinuous.dense_inter_finiteLocus f g)
    fun ω ⟨hfω, hgω⟩ ↦ ?_
  rw [extendedContinuousRpowPos_apply_of_mem hp hfω,
    extendedContinuousRpowPos_apply_of_mem hp hgω]
  refine EReal.coe_le_coe (Real.rpow_le_rpow (le_max_right _ _) ?_ hp.le)
  exact max_le_max_right 0 (toReal_le_toReal_of_le hfg hfω hgω)

/-- For `0 ≤ f`, `extendedContinuousRpowPos 1 f = f`. -/
@[simp]
theorem extendedContinuousRpowPos_one {f : ExtendedContinuous K} (hf : 0 ≤ f) :
    extendedContinuousRpowPos 1 f = f := by
  refine ExtendedContinuous.ext_on_dense f.dense_finiteLocus fun ω hω ↦ ?_
  rw [extendedContinuousRpowPos_apply_of_mem zero_lt_one hω,
    max_eq_left (nonneg_toReal_of_nonneg hf hω), Real.rpow_one, coe_toReal_of_mem hω]

/-- For `0 < n` and `0 ≤ f`, `extendedContinuousRpowPos (n : ℝ) f = f ^ n`. -/
theorem extendedContinuousRpowPos_natCast {n : ℕ} (hn : 0 < n) {f : ExtendedContinuous K}
    (hf : 0 ≤ f) : extendedContinuousRpowPos (n : ℝ) f = f ^ n := by
  refine ExtendedContinuous.ext_on_dense f.dense_finiteLocus fun ω hω ↦ ?_
  rw [extendedContinuousRpowPos_apply_of_mem (Nat.cast_pos.mpr hn) hω,
    max_eq_left (nonneg_toReal_of_nonneg hf hω), Real.rpow_natCast, pow_apply_of_mem hω n]

/-- Composition law `(f^p)^q = f^(p * q)` for `p, q > 0` and `0 ≤ f`. -/
theorem extendedContinuousRpowPos_rpowPos {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : ExtendedContinuous K} (hf : 0 ≤ f) :
    extendedContinuousRpowPos q (extendedContinuousRpowPos p f) =
      extendedContinuousRpowPos (p * q) f := by
  refine ExtendedContinuous.ext_on_dense f.dense_finiteLocus fun ω hω ↦ ?_
  have hfp : ω ∈ (extendedContinuousRpowPos p f).finiteLocus :=
    finiteLocus_subset_rpowPos hp f hω
  rw [extendedContinuousRpowPos_apply_of_mem hq hfp,
    extendedContinuousRpowPos_apply_of_mem (mul_pos hp hq) hω,
    extendedContinuousRpowPos_apply_of_mem hp hω, EReal.toReal_coe,
    max_eq_left (nonneg_toReal_of_nonneg hf hω),
    max_eq_left (Real.rpow_nonneg (nonneg_toReal_of_nonneg hf hω) p),
    ← Real.rpow_mul (nonneg_toReal_of_nonneg hf hω)]

/-- Multiplicativity `(f * g)^p = f^p * g^p` for `p > 0` and `0 ≤ f, g`. -/
theorem extendedContinuousRpowPos_mul {p : ℝ} (hp : 0 < p) {f g : ExtendedContinuous K}
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    extendedContinuousRpowPos p (f * g) =
      extendedContinuousRpowPos p f * extendedContinuousRpowPos p g := by
  refine ExtendedContinuous.ext_on_dense (ExtendedContinuous.dense_inter_finiteLocus f g)
    fun ω ⟨hfω, hgω⟩ ↦ ?_
  have hfgω : ω ∈ (f * g).finiteLocus := mem_finiteLocus_mul hfω hgω
  have hfp : ω ∈ (extendedContinuousRpowPos p f).finiteLocus :=
    finiteLocus_subset_rpowPos hp f hfω
  have hgp : ω ∈ (extendedContinuousRpowPos p g).finiteLocus :=
    finiteLocus_subset_rpowPos hp g hgω
  have hf0 : 0 ≤ (f ω).toReal := nonneg_toReal_of_nonneg hf hfω
  have hg0 : 0 ≤ (g ω).toReal := nonneg_toReal_of_nonneg hg hgω
  have hmul_toReal : ((f * g) ω).toReal = (f ω).toReal * (g ω).toReal := by
    have hmul := ExtendedContinuous.mul_apply_of_mem hfω hgω
    rw [← coe_toReal_of_mem hfω, ← coe_toReal_of_mem hgω, ← EReal.coe_mul] at hmul
    rw [hmul, EReal.toReal_coe]
  rw [extendedContinuousRpowPos_apply_of_mem hp hfgω, ExtendedContinuous.mul_apply_of_mem hfp hgp,
    extendedContinuousRpowPos_apply_of_mem hp hfω, extendedContinuousRpowPos_apply_of_mem hp hgω,
    hmul_toReal, max_eq_left (mul_nonneg hf0 hg0), max_eq_left hf0, max_eq_left hg0,
    ← EReal.coe_mul, Real.mul_rpow hf0 hg0]

/-- Homogeneity `(c • f)^p = c^p • f^p` for `p > 0`, `0 ≤ c`, and `0 ≤ f`. -/
theorem extendedContinuousRpowPos_smul {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    {f : ExtendedContinuous K} (hf : 0 ≤ f) :
    extendedContinuousRpowPos p (c • f) = (c ^ p) • extendedContinuousRpowPos p f := by
  refine ExtendedContinuous.ext_on_dense f.dense_finiteLocus fun ω hω ↦ ?_
  have hcfω : ω ∈ (c • f).finiteLocus := mem_finiteLocus_smul c hω
  have hfp : ω ∈ (extendedContinuousRpowPos p f).finiteLocus :=
    finiteLocus_subset_rpowPos hp f hω
  have hf0 : 0 ≤ (f ω).toReal := nonneg_toReal_of_nonneg hf hω
  have hsmul_toReal : ((c • f) ω).toReal = c * (f ω).toReal := by
    have hsmul := ExtendedContinuous.smul_apply_of_mem c hω
    rw [← coe_toReal_of_mem hω, ← EReal.coe_mul] at hsmul
    rw [hsmul, EReal.toReal_coe]
  rw [extendedContinuousRpowPos_apply_of_mem hp hcfω,
    ExtendedContinuous.smul_apply_of_mem (c ^ p) hfp,
    extendedContinuousRpowPos_apply_of_mem hp hω, hsmul_toReal,
    max_eq_left (mul_nonneg hc hf0), max_eq_left hf0, ← EReal.coe_mul, Real.mul_rpow hc hf0]

/-- `extendedContinuousRpowPos p 1 = 1` for every `p > 0`. -/
@[simp]
theorem extendedContinuousRpowPos_of_one {p : ℝ} (hp : 0 < p) :
    extendedContinuousRpowPos p (1 : ExtendedContinuous K) = 1 := by
  refine ExtendedContinuous.ext_on_dense (1 : ExtendedContinuous K).dense_finiteLocus
    fun ω hω ↦ ?_
  rw [extendedContinuousRpowPos_apply_of_mem hp hω, ExtendedContinuous.one_apply,
    EReal.toReal_one, max_eq_left zero_le_one, Real.one_rpow, EReal.coe_one]

/-! #### Order-Continuity of Functional Calculus, Truncation, and Multiplication -/

/-- Pointwise upward `IsLUB` of a monotone sequence in `C(ℝ, ℝ)` lifts to an `IsLUB` under
`ExtendedContinuous.compReal`. -/
theorem extendedContinuous_compReal_isLUB {φ : ℕ → C(ℝ, ℝ)} {ψ : C(ℝ, ℝ)}
    (_hmono : Monotone φ) (hlub : ∀ t : ℝ, IsLUB (Set.range fun n ↦ φ n t) (ψ t))
    (X : ExtendedContinuous K) :
    IsLUB (Set.range fun n ↦ ExtendedContinuous.compReal (φ n) X)
      (ExtendedContinuous.compReal ψ X) := by
  refine ⟨?_, fun h hh ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ExtendedContinuous.compReal_mono (fun t ↦ (hlub t).1 ⟨n, rfl⟩) X
  · have hU : Dense (X.finiteLocus ∩ h.finiteLocus) :=
      ExtendedContinuous.dense_inter_finiteLocus X h
    refine ExtendedContinuous.le_of_dense hU fun ω ⟨hωX, hωh⟩ ↦ ?_
    have hbd : ∀ n : ℕ, φ n (X ω).toReal ≤ (h ω).toReal := fun n ↦ by
      have hm : ExtendedContinuous.compReal (φ n) X ω ≤ h ω := hh ⟨n, rfl⟩ ω
      rw [ExtendedContinuous.compReal_apply_of_mem hωX, ← coe_toReal_of_mem hωh] at hm
      exact EReal.coe_le_coe_iff.mp hm
    rw [ExtendedContinuous.compReal_apply_of_mem hωX, ← coe_toReal_of_mem hωh]
    exact EReal.coe_le_coe ((hlub (X ω).toReal).2 (Set.forall_mem_range.mpr hbd))

/-- Every nonnegative `y : ExtendedContinuous K` is the supremum of its truncations
`y ⊓ (n : ℝ) • 1`. -/
theorem extendedContinuous_isLUB_truncate_nat {y : ExtendedContinuous K} (hy : 0 ≤ y) :
    IsLUB (Set.range fun n : ℕ ↦ y ⊓ (n : ℝ) • (1 : ExtendedContinuous K)) y := by
  let φ : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun t ↦ min (max t 0) (n : ℝ),
      (continuous_id.max continuous_const).min continuous_const⟩
  let ψ : C(ℝ, ℝ) := ⟨fun t ↦ max t 0, continuous_id.max continuous_const⟩
  have hmono : Monotone φ := fun m n hmn t ↦
    min_le_min_left (max t 0) (Nat.cast_le.mpr hmn)
  have hlub : ∀ t : ℝ, IsLUB (Set.range fun n ↦ φ n t) (ψ t) := fun t ↦ by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact min_le_left _ _, fun b hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max t 0)
    have hbn : min (max t 0) (n : ℝ) ≤ b := hb ⟨n, rfl⟩
    rwa [min_eq_left hn] at hbn
  have hLUB := extendedContinuous_compReal_isLUB hmono hlub y
  have hψy : ExtendedContinuous.compReal ψ y = y := by
    refine ExtendedContinuous.ext_on_dense y.dense_finiteLocus fun ω hω ↦ ?_
    rw [ExtendedContinuous.compReal_apply_of_mem hω]
    change ((max (y ω).toReal 0 : ℝ) : EReal) = y ω
    rw [max_eq_left (nonneg_toReal_of_nonneg hy hω), coe_toReal_of_mem hω]
  have hφy : ∀ n : ℕ, ExtendedContinuous.compReal (φ n) y =
      y ⊓ (n : ℝ) • (1 : ExtendedContinuous K) := fun n ↦ by
    refine ExtendedContinuous.ext_on_dense y.dense_finiteLocus fun ω hω ↦ ?_
    have h1 : ω ∈ (1 : ExtendedContinuous K).finiteLocus := by
      simp [ExtendedContinuous.finiteLocus_one]
    rw [ExtendedContinuous.compReal_apply_of_mem hω, ExtendedContinuous.inf_apply,
      ExtendedContinuous.smul_apply_of_mem (n : ℝ) h1, ExtendedContinuous.one_apply, mul_one,
      ← coe_toReal_of_mem hω, ← ereal_coe_min]
    change ((min (max (y ω).toReal 0) (n : ℝ) : ℝ) : EReal) = _
    rw [max_eq_left (nonneg_toReal_of_nonneg hy hω)]
  simpa only [hψy, hφy] using hLUB

private theorem extendedContinuous_mul_isLUB_of_le_one {h : ExtendedContinuous K} (hh : 0 ≤ h)
    (hh1 : h ≤ 1) {S : Set (ExtendedContinuous K)} {u : ExtendedContinuous K} (hne : S.Nonempty)
    (hu : IsLUB S u) : IsLUB ((h * ·) '' S) (h * u) := by
  have hub : h * u ∈ upperBounds ((h * ·) '' S) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (hu.1 hs) hh
  have hbdd : BddAbove ((h * ·) '' S) := ⟨h * u, hub⟩
  have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh1
  have hcsup_eq : sSup ((h * ·) '' S) = h * u := by
    refine le_antisymm (csSup_le (hne.image _) hub) ?_
    have hu_le : u ≤ sSup ((h * ·) '' S) + (1 - h) * u := hu.2 fun s hs ↦ by
      have hs1 : h * s ≤ sSup ((h * ·) '' S) := le_csSup hbdd ⟨s, hs, rfl⟩
      have hs2 : (1 - h) * s ≤ (1 - h) * u := mul_le_mul_of_nonneg_left (hu.1 hs) h1h
      have hsplit : h * s + (1 - h) * s = s := by ring
      simpa only [hsplit] using add_le_add hs1 hs2
    have hsplit_u : h * u + (1 - h) * u = u := by ring
    conv_lhs at hu_le => rw [← hsplit_u]
    exact le_of_add_le_add_right hu_le
  simpa only [hcsup_eq] using isLUB_csSup (hne.image _) hbdd

private theorem extendedContinuous_mul_isLUB_of_one_le {h : ExtendedContinuous K} (hh : 1 ≤ h)
    {S : Set (ExtendedContinuous K)} {u : ExtendedContinuous K} (hne : S.Nonempty)
    (hu : IsLUB S u) : IsLUB ((h * ·) '' S) (h * u) := by
  have hh0 : 0 ≤ h := le_trans zero_le_one hh
  have hub : h * u ∈ upperBounds ((h * ·) '' S) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (hu.1 hs) hh0
  have hbdd : BddAbove ((h * ·) '' S) := ⟨h * u, hub⟩
  have hcsup_eq : sSup ((h * ·) '' S) = h * u := by
    refine le_antisymm (csSup_le (hne.image _) hub) ?_
    let g := extendedContinuousInvOfGeOne h
    have hg0 : 0 ≤ g := extendedContinuousInvOfGeOne_nonneg h
    have hgh : g * h = 1 := extendedContinuousInvOfGeOne_mul hh
    have hhg : h * g = 1 := extendedContinuous_mul_invOfGeOne hh
    have hu_le : u ≤ g * sSup ((h * ·) '' S) := hu.2 fun s hs ↦ by
      have hs1 : g * (h * s) ≤ g * sSup ((h * ·) '' S) :=
        mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs, rfl⟩) hg0
      rwa [← mul_assoc, hgh, one_mul] at hs1
    have hmul := mul_le_mul_of_nonneg_left hu_le hh0
    rwa [← mul_assoc, hhg, one_mul] at hmul
  simpa only [hcsup_eq] using isLUB_csSup (hne.image _) hbdd

/-- Multiplication by any nonnegative `h : ExtendedContinuous K` is order-continuous: it
preserves `IsLUB` of every nonempty set. -/
theorem extendedContinuous_mul_isLUB_of_nonneg {h : ExtendedContinuous K} (hh : 0 ≤ h)
    {S : Set (ExtendedContinuous K)} {u : ExtendedContinuous K} (hne : S.Nonempty)
    (hu : IsLUB S u) : IsLUB ((h * ·) '' S) (h * u) := by
  have h1 : IsLUB (((h ⊔ 1) * ·) '' S) ((h ⊔ 1) * u) :=
    extendedContinuous_mul_isLUB_of_one_le le_sup_right hne hu
  have h2 : IsLUB (((h ⊓ 1) * ·) '' (((h ⊔ 1) * ·) '' S)) ((h ⊓ 1) * ((h ⊔ 1) * u)) :=
    extendedContinuous_mul_isLUB_of_le_one (le_inf hh zero_le_one) inf_le_right (hne.image _) h1
  have hfac : (h ⊓ 1) * (h ⊔ 1) = h := by
    rw [mul_comm, ← extendedContinuous_mul_eq_sup_mul_inf hh zero_le_one, mul_one]
  have himg : ((h ⊓ 1) * ·) '' (((h ⊔ 1) * ·) '' S) = (h * ·) '' S := by
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [← mul_assoc, hfac]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [← mul_assoc, hfac]⟩
  rw [himg, ← mul_assoc, hfac] at h2
  exact h2

/-! #### Principal Band Unit Projection in `ExtendedContinuous K` -/

/-- Principal band unit `p_h := ⋁_{n : ℕ} (1 ⊓ n • h⁺)` in `ExtendedContinuous K`. -/
noncomputable def extendedContinuousPrincipalBandUnit (h : ExtendedContinuous K) :
    ExtendedContinuous K :=
  sSup (Set.range fun n : ℕ ↦ (1 : ExtendedContinuous K) ⊓ (n : ℝ) • h⁺)

/-- Definitional unfolding of `extendedContinuousPrincipalBandUnit`. -/
theorem extendedContinuousPrincipalBandUnit_def (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h =
      sSup (Set.range fun n : ℕ ↦ (1 : ExtendedContinuous K) ⊓ (n : ℝ) • h⁺) := by
  unfold extendedContinuousPrincipalBandUnit
  rfl

private lemma bddAbove_principalBandUnit_range (h : ExtendedContinuous K) :
    BddAbove (Set.range fun n : ℕ ↦ (1 : ExtendedContinuous K) ⊓ (n : ℝ) • h⁺) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩

/-- `extendedContinuousPrincipalBandUnit h` is nonnegative. -/
theorem extendedContinuousPrincipalBandUnit_nonneg (h : ExtendedContinuous K) :
    0 ≤ extendedContinuousPrincipalBandUnit h := by
  have h0 : (0 : ExtendedContinuous K) = (1 : ExtendedContinuous K) ⊓ ((0 : ℕ) : ℝ) • h⁺ := by
    rw [Nat.cast_zero, zero_smul, inf_eq_right.mpr zero_le_one]
  rw [h0, extendedContinuousPrincipalBandUnit_def]
  exact le_csSup (bddAbove_principalBandUnit_range h) ⟨0, rfl⟩

/-- `extendedContinuousPrincipalBandUnit h` is bounded above by `1`. -/
theorem extendedContinuousPrincipalBandUnit_le_one (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h ≤ 1 := by
  rw [extendedContinuousPrincipalBandUnit_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact inf_le_left)

/-- `extendedContinuousPrincipalBandUnit h` is a unit component of `1`: `p ⊓ (1 - p) = 0`. -/
theorem extendedContinuousPrincipalBandUnit_disjoint (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h ⊓
      (1 - extendedContinuousPrincipalBandUnit h) = 0 := by
  set p := extendedContinuousPrincipalBandUnit h
  set f : ℕ → ExtendedContinuous K := fun n ↦ 1 ⊓ (n : ℝ) • h⁺
  have hbdd : BddAbove (Set.range f) := bddAbove_principalBandUnit_range h
  have hp_def : p = sSup (Set.range f) := extendedContinuousPrincipalBandUnit_def h
  have h2le : 1 ⊓ (2 : ℝ) • p ≤ p := by
    have hsmul : (2 : ℝ) • p = sSup (((2 : ℝ) • ·) '' Set.range f) := by
      rw [hp_def]
      exact smul_csSup_of_nonneg (Set.range_nonempty f) hbdd (by norm_num)
    have hbdd2 : BddAbove (((2 : ℝ) • ·) '' Set.range f) := by
      refine ⟨(2 : ℝ) • (1 : ExtendedContinuous K), ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact smul_le_smul_of_nonneg_left inf_le_left (by norm_num)
    rw [hsmul, inf_csSup_eq ((Set.range_nonempty f).image _) hbdd2]
    refine csSup_le (((Set.range_nonempty f).image _).image _) ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    have h2inf : (2 : ℝ) • f n = (2 : ℝ) • (1 : ExtendedContinuous K) ⊓
        ((2 * n : ℕ) : ℝ) • h⁺ := by
      refine le_antisymm
        (le_inf (smul_le_smul_of_nonneg_left inf_le_left (by norm_num))
          (by
            have h1 : (2 : ℝ) • f n ≤ (2 : ℝ) • ((n : ℝ) • h⁺) :=
              smul_le_smul_of_nonneg_left inf_le_right (by norm_num)
            simpa [smul_smul, Nat.cast_mul, Nat.cast_ofNat] using h1))
        ?_
      have hhalf : (2⁻¹ : ℝ) •
          ((2 : ℝ) • (1 : ExtendedContinuous K) ⊓ ((2 * n : ℕ) : ℝ) • h⁺) ≤ f n := by
        refine le_inf ?_ ?_
        · have h1 := smul_le_smul_of_nonneg_left
            (inf_le_left : (2 : ℝ) • (1 : ExtendedContinuous K) ⊓ ((2 * n : ℕ) : ℝ) • h⁺ ≤
              (2 : ℝ) • 1)
            (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          simpa [smul_smul] using h1
        · have h1 := smul_le_smul_of_nonneg_left
            (inf_le_right : (2 : ℝ) • (1 : ExtendedContinuous K) ⊓ ((2 * n : ℕ) : ℝ) • h⁺ ≤
              ((2 * n : ℕ) : ℝ) • h⁺)
            (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          simpa [smul_smul, Nat.cast_mul, Nat.cast_ofNat] using h1
      have h2 := smul_le_smul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
      simpa [smul_smul] using h2
    have h12 : (1 : ExtendedContinuous K) ≤ (2 : ℝ) • (1 : ExtendedContinuous K) := by
      simpa [one_smul] using smul_le_smul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2)
        (zero_le_one : (0 : ExtendedContinuous K) ≤ 1)
    dsimp only
    rw [h2inf, ← inf_assoc, inf_eq_left.mpr h12, hp_def]
    exact le_csSup hbdd ⟨2 * n, rfl⟩
  have hsum : p + (p ⊓ (1 - p)) ≤ p := by
    rw [add_inf, add_sub_cancel, ← two_smul ℝ p, inf_comm]
    exact h2le
  have hle0 : p ⊓ (1 - p) ≤ 0 := by
    simpa using add_le_add_left hsum (-p)
  exact le_antisymm hle0 (le_inf (extendedContinuousPrincipalBandUnit_nonneg h)
    (sub_nonneg.mpr (extendedContinuousPrincipalBandUnit_le_one h)))

/-- `extendedContinuousPrincipalBandUnit h * h⁺ = h⁺`. -/
theorem extendedContinuousPrincipalBandUnit_mul_posPart (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h * h⁺ = h⁺ := by
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  set p := extendedContinuousPrincipalBandUnit h
  have hp0 : 0 ≤ p := extendedContinuousPrincipalBandUnit_nonneg h
  have hp1 : p ≤ 1 := extendedContinuousPrincipalBandUnit_le_one h
  have h1p_le1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hinf1 : 1 ⊓ h⁺ ≤ p := by
    rw [show p = extendedContinuousPrincipalBandUnit h from rfl,
      extendedContinuousPrincipalBandUnit_def]
    exact le_csSup (bddAbove_principalBandUnit_range h) ⟨1, by simp⟩
  have hdisj : (1 - p) ⊓ h⁺ = 0 := by
    refine le_antisymm ?_ (le_inf (sub_nonneg.mpr hp1) (posPart_nonneg h))
    calc (1 - p) ⊓ h⁺ = ((1 - p) ⊓ 1) ⊓ h⁺ := by rw [inf_eq_left.mpr h1p_le1]
      _ = (1 - p) ⊓ (1 ⊓ h⁺) := inf_assoc _ _ _
      _ ≤ (1 - p) ⊓ p := inf_le_inf_left (1 - p) hinf1
      _ = p ⊓ (1 - p) := inf_comm _ _
      _ = 0 := extendedContinuousPrincipalBandUnit_disjoint h
  have hmul0 : (1 - p) * h⁺ = 0 := VectorLattice.mul_eq_zero_of_inf_eq_zero hdisj
  rw [sub_mul, one_mul, sub_eq_zero] at hmul0
  exact hmul0.symm

private lemma nsmul_inf_eq_zero_of_inf_eq_zero {a b : ExtendedContinuous K} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a ⊓ b = 0) : ∀ n : ℕ, ((n : ℝ) • a) ⊓ b = 0
  | 0 => by rw [Nat.cast_zero, zero_smul, inf_of_le_left hb]
  | n + 1 => by
    have ih := nsmul_inf_eq_zero_of_inf_eq_zero ha hb hab n
    have hna : 0 ≤ n • a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_nonneg (Nat.cast_nonneg n) ha
    have hn1a : 0 ≤ (n + 1) • a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact smul_nonneg (Nat.cast_nonneg (n + 1)) ha
    rw [Nat.cast_smul_eq_nsmul] at ih ⊢
    rw [succ_nsmul]
    refine le_antisymm ?_ (le_inf hn1a hb)
    calc ((n • a + a) ⊓ b) ≤ (n • a ⊓ b) + (a ⊓ b) := add_inf_le_add_inf hna ha hb
      _ = 0 := by rw [ih, hab, add_zero]

private lemma posPart_inf_negPart_eq_zero (x : ExtendedContinuous K) : x⁺ ⊓ x⁻ = 0 := by
  have h := (VectorLattice.disjoint_iff x⁺ x⁻).mp (VectorLattice.disjoint_posPart_negPart x)
  rwa [abs_of_nonneg (posPart_nonneg x), abs_of_nonneg (negPart_nonneg x)] at h

/-- `extendedContinuousPrincipalBandUnit h * h⁻ = 0`. -/
theorem extendedContinuousPrincipalBandUnit_mul_negPart (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h * h⁻ = 0 := by
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  set f : ℕ → ExtendedContinuous K := fun n ↦ 1 ⊓ (n : ℝ) • h⁺
  have hinf_n : ∀ n : ℕ, f n ⊓ h⁻ = 0 := fun n ↦ by
    refine le_antisymm ?_ (le_inf (le_inf zero_le_one
      (smul_nonneg (Nat.cast_nonneg n) (posPart_nonneg h))) (negPart_nonneg h))
    have hsmul : ((n : ℝ) • h⁺) ⊓ h⁻ = 0 :=
      nsmul_inf_eq_zero_of_inf_eq_zero (posPart_nonneg h) (negPart_nonneg h)
        (posPart_inf_negPart_eq_zero h) n
    exact (inf_le_inf_right h⁻ inf_le_right).trans hsmul.le
  have hdisj : extendedContinuousPrincipalBandUnit h ⊓ h⁻ = 0 := by
    rw [extendedContinuousPrincipalBandUnit_def,
      csSup_inf_eq (Set.range_nonempty f) (bddAbove_principalBandUnit_range h)]
    refine le_antisymm (csSup_le ((Set.range_nonempty f).image _) ?_) ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hinf_n n).le
    · have h0 : (0 : ExtendedContinuous K) ∈ (· ⊓ h⁻) '' Set.range f :=
        ⟨f 0, ⟨0, rfl⟩, hinf_n 0⟩
      exact le_csSup ⟨0, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hinf_n n).le⟩ h0
  exact VectorLattice.mul_eq_zero_of_inf_eq_zero hdisj

/-- `extendedContinuousPrincipalBandUnit h * h = h⁺`. -/
theorem extendedContinuousPrincipalBandUnit_mul (h : ExtendedContinuous K) :
    extendedContinuousPrincipalBandUnit h * h = h⁺ := by
  conv_lhs => arg 2; rw [← posPart_sub_negPart h]
  rw [mul_sub, extendedContinuousPrincipalBandUnit_mul_posPart,
    extendedContinuousPrincipalBandUnit_mul_negPart, sub_zero]

/-- `(1 - extendedContinuousPrincipalBandUnit h) * h = -h⁻`. -/
theorem extendedContinuous_one_sub_principalBandUnit_mul (h : ExtendedContinuous K) :
    (1 - extendedContinuousPrincipalBandUnit h) * h = -h⁻ := by
  rw [sub_mul, one_mul, extendedContinuousPrincipalBandUnit_mul]
  conv_lhs => arg 1; rw [← posPart_sub_negPart h]
  abel

/-- If `0 ≤ h`, `0 ≤ y`, and `h ⊓ y = 0`, then `extendedContinuousPrincipalBandUnit h * y = 0`. -/
theorem extendedContinuousPrincipalBandUnit_mul_eq_zero_of_inf_eq_zero
    {h y : ExtendedContinuous K} (hh : 0 ≤ h) (hy : 0 ≤ y) (hdisj : h ⊓ y = 0) :
    extendedContinuousPrincipalBandUnit h * y = 0 := by
  have : VectorLattice.IsFAlgebra (ExtendedContinuous K) := extendedContinuous_isFAlgebra
  set f : ℕ → ExtendedContinuous K := fun n ↦ 1 ⊓ (n : ℝ) • h⁺
  have hinf_n : ∀ n : ℕ, f n ⊓ y = 0 := fun n ↦ by
    refine le_antisymm ?_ (le_inf (le_inf zero_le_one
      (smul_nonneg (Nat.cast_nonneg n) (posPart_nonneg h))) hy)
    have hsmul : ((n : ℝ) • h⁺) ⊓ y = 0 := by
      rw [posPart_eq_self.mpr hh]
      exact nsmul_inf_eq_zero_of_inf_eq_zero hh hy hdisj n
    exact (inf_le_inf_right y inf_le_right).trans hsmul.le
  have hpy : extendedContinuousPrincipalBandUnit h ⊓ y = 0 := by
    rw [extendedContinuousPrincipalBandUnit_def,
      csSup_inf_eq (Set.range_nonempty f) (bddAbove_principalBandUnit_range h)]
    refine le_antisymm (csSup_le ((Set.range_nonempty f).image _) ?_) ?_
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact (hinf_n n).le
    · exact le_csSup ⟨0, by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hinf_n n).le⟩
        ⟨f 0, ⟨0, rfl⟩, hinf_n 0⟩
  exact VectorLattice.mul_eq_zero_of_inf_eq_zero hpy

/-- If `0 < h`, then `0 < extendedContinuousPrincipalBandUnit h`. -/
theorem extendedContinuousPrincipalBandUnit_pos {h : ExtendedContinuous K} (hh : 0 < h) :
    0 < extendedContinuousPrincipalBandUnit h := by
  refine lt_of_le_of_ne (extendedContinuousPrincipalBandUnit_nonneg h) fun h0 ↦ ?_
  have hmul := extendedContinuousPrincipalBandUnit_mul_posPart h
  rw [← h0, zero_mul, posPart_eq_self.mpr hh.le] at hmul
  exact hh.ne hmul

/-! #### Lateral and Universal Completeness of `ExtendedContinuous K` -/

/-- `ExtendedContinuous K` is laterally complete on any extremally disconnected space `K`. -/
theorem extendedContinuous_isLaterallyComplete :
    VectorLattice.IsLaterallyComplete (ExtendedContinuous K) := by
  intro S hSne hSpos hSdisj
  let Uf : ExtendedContinuous K → Set K := fun f ↦
    {ω : K | (0 : EReal) < f ω} ∩ f.finiteLocus
  let U : Set K := ⋃ f ∈ S, Uf f
  let V : Set K := (closure U)ᶜ
  have hUf_open : ∀ f : ExtendedContinuous K, IsOpen (Uf f) := fun f ↦
    (isOpen_lt continuous_const f.toContinuousMap.continuous).inter f.isOpen_finiteLocus
  have hU_dense : Dense (U ∪ V) := by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]
    intro ω
    by_cases hω : ω ∈ closure U
    · exact closure_mono Set.subset_union_left hω
    · exact subset_closure (Or.inr hω)
  let g : C(K, EReal) := sSup (ExtendedContinuous.toContinuousMap '' S)
  have hg_lub : IsLUB (ExtendedContinuous.toContinuousMap '' S) g :=
    isLUB_sSup (ExtendedContinuous.toContinuousMap '' S)
  have hg_fin : ∀ ω ∈ U ∪ V, g ω ≠ ⊤ ∧ g ω ≠ ⊥ := fun ω hω ↦ by
    obtain ⟨f₀, hf₀⟩ := hSne
    have hg_nonneg : (0 : EReal) ≤ g ω :=
      le_trans (hSpos f₀ hf₀ ω) (hg_lub.1 ⟨f₀, hf₀, rfl⟩ ω)
    refine ⟨?_, ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hg_nonneg)⟩
    rcases hω with hωU | hωV
    · obtain ⟨f, hfS, hωf⟩ := Set.mem_iUnion₂.mp hωU
      have hωf_fin : ω ∈ f.finiteLocus := hωf.2
      let r : ℝ := (f ω).toReal + 1
      have hr0 : (0 : EReal) < (r : EReal) := by
        have h0 : 0 ≤ (f ω).toReal := nonneg_toReal_of_nonneg (hSpos f hfS) hωf_fin
        exact EReal.coe_lt_coe (by linarith)
      have hfr : f ω < (r : EReal) := by
        rw [← coe_toReal_of_mem hωf_fin]
        exact EReal.coe_lt_coe (by linarith)
      let W : Set K := Uf f ∩ {τ : K | f τ < (r : EReal)}
      have hW_open : IsOpen W :=
        (hUf_open f).inter (isOpen_lt f.toContinuousMap.continuous continuous_const)
      have hωW : ω ∈ W := ⟨hωf, hfr⟩
      have hdisj_cut :
          Disjoint W (⋃ u ∈ ExtendedContinuous.toContinuousMap '' S,
            {τ : K | (r : EReal) < u τ}) := by
        rw [Set.disjoint_left]
        intro τ hτW hτcut
        obtain ⟨u, ⟨h, hhS, rfl⟩, hτh⟩ := Set.mem_iUnion₂.mp hτcut
        by_cases hEq : h = f
        · rw [hEq] at hτh
          change (r : EReal) < f τ at hτh
          exact lt_asymm hτh hτW.2
        · have hdisj_fh : |f| ⊓ |h| = 0 := hSdisj hfS hhS (Ne.symm hEq)
          rw [abs_of_nonneg (hSpos f hfS), abs_of_nonneg (hSpos h hhS)] at hdisj_fh
          have hmin : f τ ⊓ h τ = 0 := by
            have h0 := congrArg (fun k : ExtendedContinuous K ↦ k τ) hdisj_fh
            simpa [ExtendedContinuous.inf_apply, ExtendedContinuous.zero_apply] using h0
          have hτf_pos : (0 : EReal) < f τ := hτW.1.1
          have hτh0 : h τ = 0 := by
            rcases min_cases (f τ) (h τ) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
            · exact False.elim (hτf_pos.ne' (hmin_eq.symm.trans hmin))
            · exact hmin_eq.symm.trans hmin
          change (r : EReal) < h τ at hτh
          rw [hτh0] at hτh
          exact absurd (hr0.trans hτh) (lt_irrefl _)
      have hnot_cut : ω ∉ ContinuousMap.erealCutSet (ExtendedContinuous.toContinuousMap '' S) r :=
        fun hmem ↦ (mem_closure_iff.mp hmem W hW_open hωW).elim fun τ ⟨hτW, hτcut⟩ ↦
          Set.disjoint_left.mp hdisj_cut hτW hτcut
      have hg_lt : g ω < ((r + 1 : ℝ) : EReal) := by
        change ContinuousMap.erealSup (ExtendedContinuous.toContinuousMap '' S) ω <
          ((r + 1 : ℝ) : EReal)
        exact ContinuousMap.erealSupFun_lt_coe_iff.mpr ⟨r, by linarith, hnot_cut⟩
      exact (hg_lt.trans (EReal.coe_lt_top (r + 1))).ne
    · have hcut_sub :
          ContinuousMap.erealCutSet (ExtendedContinuous.toContinuousMap '' S) 1 ⊆ closure U := by
        refine closure_minimal ?_ isClosed_closure
        intro τ hτ
        obtain ⟨u, ⟨h, hhS, rfl⟩, hτh⟩ := Set.mem_iUnion₂.mp hτ
        change ((1 : ℝ) : EReal) < h τ at hτh
        have hposτ : (0 : EReal) < h τ := lt_trans (EReal.coe_lt_coe zero_lt_one) hτh
        have hτ_clos : τ ∈ closure (Uf h) := by
          rw [mem_closure_iff]
          intro O hO hτO
          have hOpos : IsOpen (O ∩ {τ' : K | (0 : EReal) < h τ'}) :=
            hO.inter (isOpen_lt continuous_const h.toContinuousMap.continuous)
          have hne_Opos : (O ∩ {τ' : K | (0 : EReal) < h τ'}).Nonempty := ⟨τ, hτO, hposτ⟩
          obtain ⟨τ', ⟨hτ'O, hτ'pos⟩, hτ'fin⟩ := h.dense_finiteLocus.inter_open_nonempty _ hOpos
            hne_Opos
          exact ⟨τ', hτ'O, hτ'pos, hτ'fin⟩
        exact closure_mono (Set.subset_biUnion_of_mem hhS) hτ_clos
      have hnot_cut : ω ∉ ContinuousMap.erealCutSet (ExtendedContinuous.toContinuousMap '' S) 1 :=
        fun hmem ↦ hωV (hcut_sub hmem)
      have hg_lt : g ω < ((2 : ℝ) : EReal) := by
        change ContinuousMap.erealSup (ExtendedContinuous.toContinuousMap '' S) ω <
          ((2 : ℝ) : EReal)
        exact ContinuousMap.erealSupFun_lt_coe_iff.mpr ⟨1, by norm_num, hnot_cut⟩
      exact (hg_lt.trans (EReal.coe_lt_top 2)).ne
  let s : ExtendedContinuous K :=
    { toContinuousMap := g
      dense_finite' := hU_dense.mono hg_fin }
  refine ⟨s, fun f hf ω ↦ hg_lub.1 ⟨f, hf, rfl⟩ ω, fun w hw ω ↦ hg_lub.2 ?_ ω⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hw hf

/-- `ExtendedContinuous K` is universally complete on any extremally disconnected space `K`. -/
theorem extendedContinuous_isUniversallyComplete :
    VectorLattice.IsUniversallyComplete (ExtendedContinuous K) :=
  ⟨inferInstance, extendedContinuous_isLaterallyComplete⟩

end ExtendedContinuousCalculus

end PaperLib.RieszSpace
