module

public import PaperLib.Algebra.VectorLattice.SupCompletion.Basic

import Mathlib.Tactic.Linarith

/-!
# Donner Sup-Completion: Positive Cone and Jordan Decomposition

The positive cone `VectorLattice.SupCompletionPos E` of the Donner sup-completion
`VectorLattice.SupCompletion E`, together with its complete lattice, ordered monoid,
`ℝ≥0`-module structure, canonical embedding `SupCompletionPos.ofPos`, and Jordan decomposition
(`posPart`, `negPart`, `abs`) on `SupCompletion E`.

## Main declarations

- `VectorLattice.SupCompletionPos`, `VectorLattice.SupCompletionPos.instCompleteLattice`,
  `VectorLattice.SupCompletionPos.ofPos`, `VectorLattice.SupCompletionPos.instModuleNNReal`,
  `VectorLattice.SupCompletionPos.smul_sSup_of_pos`
- `VectorLattice.SupCompletion.negPart`, `VectorLattice.SupCompletion.posPart`,
  `VectorLattice.SupCompletion.abs`, `VectorLattice.SupCompletion.add_of_negPart`,
  `VectorLattice.SupCompletion.abs_add_le`, `VectorLattice.SupCompletion.abs_smul`
-/

public section

open scoped NNReal

namespace VectorLattice

universe u

section SupCompletionPosSection

/-- The positive cone of the Donner sup-completion `SupCompletion E`. -/
@[ext] structure SupCompletionPos (E : Type u) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] where
  /-- Underlying element of `SupCompletion E`. -/
  val : SupCompletion E
  /-- Nonnegativity proof `0 ≤ val`. -/
  nonneg : 0 ≤ val

namespace SupCompletionPos
section OrderedLattice
variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Coercion from `SupCompletionPos E` to `SupCompletion E`. -/
instance instCoeOut : CoeOut (SupCompletionPos E) (SupCompletion E) where coe x := x.val

/-- Zero element in `SupCompletionPos E`. -/
instance instZero : Zero (SupCompletionPos E) where zero := ⟨0, le_rfl⟩

/-- `0` in `SupCompletionPos E` coerces to `0` in `SupCompletion E`. -/
@[simp] theorem val_zero : (0 : SupCompletionPos E).val = 0 := (rfl)

/-- Bottom element `⊥ = 0` in `SupCompletionPos E`. -/
instance instBot : Bot (SupCompletionPos E) where bot := 0

/-- `⊥ = 0` in `SupCompletionPos E`. -/
@[simp] theorem bot_eq_zero : (⊥ : SupCompletionPos E) = 0 := (rfl)

/-- `⊥` in `SupCompletionPos E` coerces to `0` in `SupCompletion E`. -/
theorem val_bot : (⊥ : SupCompletionPos E).val = 0 := (rfl)

/-- Top element `⊤` in `SupCompletionPos E`. -/
instance instTop : Top (SupCompletionPos E) where top := ⟨⊤, le_top⟩

/-- `⊤` in `SupCompletionPos E` coerces to `⊤` in `SupCompletion E`. -/
@[simp] theorem val_top : (⊤ : SupCompletionPos E).val = ⊤ := (rfl)

/-- Partial order on `SupCompletionPos E` induced by `val`. -/
instance instPartialOrder : PartialOrder (SupCompletionPos E) where
  le x y := x.val ≤ y.val; le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ hxy hyx := SupCompletionPos.ext (le_antisymm hxy hyx)

/-- Order characterization on `SupCompletionPos E`. -/
theorem le_iff_val_le {x y : SupCompletionPos E} : x ≤ y ↔ x.val ≤ y.val := (Iff.rfl)

/-- Strict order characterization on `SupCompletionPos E`. -/
theorem lt_iff_val_lt {x y : SupCompletionPos E} : x < y ↔ x.val < y.val := (Iff.rfl)

/-- Supremum operation on `SupCompletionPos E` (with `sSup ∅ = 0`). -/
noncomputable instance instSupSet : SupSet (SupCompletionPos E) where
  sSup S := by
    classical
    exact if h : S.Nonempty then
      ⟨sSup (SupCompletionPos.val '' S),
        let ⟨x₀, hx₀⟩ := h
        x₀.nonneg.trans ((SupCompletion.isLUB_sSup_of_nonempty (h.image _)).1 ⟨x₀, hx₀, rfl⟩)⟩
    else (0 : SupCompletionPos E)

/-- Infimum operation on `SupCompletionPos E` (with `sInf ∅ = ⊤`). -/
noncomputable instance instInfSet : InfSet (SupCompletionPos E) where
  sInf S := by
    classical
    exact if h : S.Nonempty then
      ⟨sInf (SupCompletionPos.val '' S),
        (SupCompletion.isGLB_sInf_of_nonempty_bddBelow (h.image _)
          ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.nonneg⟩).2
          (by rintro _ ⟨x, _, rfl⟩; exact x.nonneg)⟩
    else (⊤ : SupCompletionPos E)

/-- For nonempty `S : Set (SupCompletionPos E)`, `(sSup S).val = sSup (val '' S)`. -/
theorem val_sSup_of_nonempty {S : Set (SupCompletionPos E)} (hS : S.Nonempty) :
    (sSup S).val = sSup (SupCompletionPos.val '' S) := by
  classical change (if h : S.Nonempty then _ else (0 : SupCompletionPos E)).val = _; simp [hS]

/-- For nonempty `S : Set (SupCompletionPos E)`, `(sInf S).val = sInf (val '' S)`. -/
theorem val_sInf_of_nonempty {S : Set (SupCompletionPos E)} (hS : S.Nonempty) :
    (sInf S).val = sInf (SupCompletionPos.val '' S) := by
  classical change (if h : S.Nonempty then _ else (⊤ : SupCompletionPos E)).val = _; simp [hS]

/-- Complete lattice structure on `SupCompletionPos E`. -/
noncomputable instance instCompleteLattice : CompleteLattice (SupCompletionPos E) where
  __ := instPartialOrder; __ := instSupSet; __ := instInfSet; __ := instTop; __ := instBot
  sup x y := ⟨x.val ⊔ y.val, x.nonneg.trans le_sup_left⟩
  le_sup_left _ _ := le_iff_val_le.mpr le_sup_left
  le_sup_right _ _ := le_iff_val_le.mpr le_sup_right
  sup_le _ _ _ h1 h2 := le_iff_val_le.mpr (sup_le (le_iff_val_le.mp h1) (le_iff_val_le.mp h2))
  inf x y := ⟨x.val ⊓ y.val, le_inf x.nonneg y.nonneg⟩
  inf_le_left _ _ := le_iff_val_le.mpr inf_le_left
  inf_le_right _ _ := le_iff_val_le.mpr inf_le_right
  le_inf _ _ _ h1 h2 := le_iff_val_le.mpr (le_inf (le_iff_val_le.mp h1) (le_iff_val_le.mp h2))
  le_top x := le_iff_val_le.mpr (le_top : x.val ≤ ⊤)
  bot_le x := le_iff_val_le.mpr x.nonneg
  isLUB_sSup s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ h ↦ h.elim, fun a _ ↦ ?_⟩; classical
      change (if h : (∅ : Set (SupCompletionPos E)).Nonempty then _ else
        (0 : SupCompletionPos E)).val ≤ a.val
      simp [a.nonneg]
    · exact ⟨fun a ha ↦ le_iff_val_le.mpr ((val_sSup_of_nonempty hs).symm ▸
        (SupCompletion.isLUB_sSup_of_nonempty (hs.image _)).1 ⟨a, ha, rfl⟩),
        fun a ha ↦ le_iff_val_le.mpr ((val_sSup_of_nonempty hs).symm ▸
          (SupCompletion.isLUB_sSup_of_nonempty (hs.image _)).2
            (by rintro _ ⟨x, hx, rfl⟩; exact le_iff_val_le.mp (ha hx)))⟩
  isGLB_sInf s := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨fun _ h ↦ h.elim, fun a _ ↦ ?_⟩; classical
      change a.val ≤ (if h : (∅ : Set (SupCompletionPos E)).Nonempty then _ else
        (⊤ : SupCompletionPos E)).val
      simp
    · exact ⟨fun a ha ↦ le_iff_val_le.mpr ((val_sInf_of_nonempty hs).symm ▸
        (SupCompletion.isGLB_sInf_of_nonempty_bddBelow (hs.image _)
          ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.nonneg⟩).1 ⟨a, ha, rfl⟩),
        fun a ha ↦ le_iff_val_le.mpr ((val_sInf_of_nonempty hs).symm ▸
          (SupCompletion.isGLB_sInf_of_nonempty_bddBelow (hs.image _)
            ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.nonneg⟩).2
            (by rintro _ ⟨x, hx, rfl⟩; exact le_iff_val_le.mp (ha hx)))⟩

/-- `(x ⊔ y).val = x.val ⊔ y.val`. -/
@[simp] theorem val_sup (x y : SupCompletionPos E) : (x ⊔ y).val = x.val ⊔ y.val := (rfl)

/-- `(x ⊓ y).val = x.val ⊓ y.val`. -/
@[simp] theorem val_inf (x y : SupCompletionPos E) : (x ⊓ y).val = x.val ⊓ y.val := (rfl)

/-- Addition on `SupCompletionPos E`. -/
instance instAdd : Add (SupCompletionPos E) where
  add x y := ⟨x.val + y.val, add_nonneg x.nonneg y.nonneg⟩

/-- `(x + y).val = x.val + y.val`. -/
@[simp] theorem val_add (x y : SupCompletionPos E) : (x + y).val = x.val + y.val := (rfl)

/-- Commutative monoid structure on `SupCompletionPos E`. -/
instance instAddCommMonoid : AddCommMonoid (SupCompletionPos E) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  nsmul := nsmulRec; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl

/-- Ordered additive monoid structure on `SupCompletionPos E`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SupCompletionPos E) where
  add_le_add_left _ _ h c := le_iff_val_le.mpr (add_le_add_left (le_iff_val_le.mp h) c.val)
  add_le_add_right _ _ h c := le_iff_val_le.mpr (add_le_add_right (le_iff_val_le.mp h) c.val)

/-- Canonical embedding of nonnegative elements of `E` into `SupCompletionPos E`. -/
def ofPos (g : E) (hg : 0 ≤ g) : SupCompletionPos E :=
  ⟨SupCompletion.of g, by simpa using SupCompletion.of.monotone hg⟩

/-- Definitional unfolding of `SupCompletionPos.ofPos`. -/
theorem ofPos_def (g : E) (hg : 0 ≤ g) :
    ofPos g hg = ⟨SupCompletion.of g, by simpa using SupCompletion.of.monotone hg⟩ := (rfl)

/-- `(ofPos g hg).val = SupCompletion.of g`. -/
@[simp] theorem val_ofPos (g : E) (hg : 0 ≤ g) : (ofPos g hg).val = SupCompletion.of g := (rfl)

/-- `ofPos 0 h = 0`. -/
@[simp] theorem ofPos_zero {h : (0 : E) ≤ 0} : ofPos (0 : E) h = 0 := by ext; simp

/-- `ofPos` preserves addition. -/
@[simp] theorem ofPos_add {g₁ g₂ : E} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    ofPos (g₁ + g₂) (add_nonneg hg₁ hg₂) = ofPos g₁ hg₁ + ofPos g₂ hg₂ := by ext; simp

/-- `ofPos` preserves binary suprema. -/
@[simp] theorem ofPos_sup {g₁ g₂ : E} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    ofPos (g₁ ⊔ g₂) (hg₁.trans le_sup_left) = ofPos g₁ hg₁ ⊔ ofPos g₂ hg₂ := by ext; simp

/-- `ofPos` preserves binary infima. -/
@[simp] theorem ofPos_inf {g₁ g₂ : E} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    ofPos (g₁ ⊓ g₂) (le_inf hg₁ hg₂) = ofPos g₁ hg₁ ⊓ ofPos g₂ hg₂ := by ext; simp

/-- Order comparison on `ofPos`. -/
@[simp] theorem ofPos_le_iff {g₁ g₂ : E} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    ofPos g₁ hg₁ ≤ ofPos g₂ hg₂ ↔ g₁ ≤ g₂ := by simp [le_iff_val_le]

/-- `ofPos` is monotone. -/
theorem ofPos_mono {g₁ g₂ : E} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (h : g₁ ≤ g₂) :
    ofPos g₁ hg₁ ≤ ofPos g₂ hg₂ := (ofPos_le_iff hg₁ hg₂).mpr h

/-- Order cancellation for `ofPos g` under addition in `SupCompletionPos E`. -/
@[simp] theorem add_ofPos_le_add_ofPos_iff {x y : SupCompletionPos E} {g : E} (hg : 0 ≤ g) :
    x + ofPos g hg ≤ y + ofPos g hg ↔ x ≤ y := by
  simp only [le_iff_val_le, val_add, val_ofPos]; exact SupCompletion.add_of_le_add_of_iff

/-- Addition distributes over nonempty suprema in `SupCompletionPos E`. -/
theorem sSup_add_of_nonempty {S : Set (SupCompletionPos E)} (hS : S.Nonempty)
    (y : SupCompletionPos E) : sSup S + y = sSup ((· + y) '' S) := by
  apply SupCompletionPos.ext
  rw [val_add, val_sSup_of_nonempty hS, val_sSup_of_nonempty (hS.image _),
    SupCompletion.sSup_add_of_nonempty (hS.image _)]
  congr 1; ext z; simp

/-- Addition of `ofPos g hg` distributes over nonempty suprema in `SupCompletionPos E`. -/
theorem sSup_add_ofPos {S : Set (SupCompletionPos E)} (hS : S.Nonempty) {g : E}
    (hg : 0 ≤ g) : sSup S + ofPos g hg = sSup ((· + ofPos g hg) '' S) :=
  sSup_add_of_nonempty hS (ofPos g hg)

/-- Addition distributes on the left over nonempty suprema in `SupCompletionPos E`. -/
theorem add_sSup_of_nonempty {S : Set (SupCompletionPos E)} (hS : S.Nonempty)
    (y : SupCompletionPos E) : y + sSup S = sSup ((y + ·) '' S) := by
  simpa [add_comm] using sSup_add_of_nonempty hS y

/-- Every `x : SupCompletionPos E` is the LUB of `{ofPos g hg | 0 ≤ g ∧ ofPos g hg ≤ x}`. -/
theorem isLUB_ofPos_carrier (x : SupCompletionPos E) :
    IsLUB { y : SupCompletionPos E | ∃ g : E, ∃ hg : 0 ≤ g, ofPos g hg ≤ x ∧ y = ofPos g hg }
      x := by
  refine ⟨by rintro _ ⟨g, hg, hgx, rfl⟩; exact hgx, fun w hw ↦ ?_⟩
  rw [le_iff_val_le, SupCompletion.le_iff_carrier_subset]; intro a ha
  have ha0 : a⁺ ∈ x.val.carrier :=
    SupCompletion.sup_mem_carrier ha (SupCompletion.nonneg_iff_zero_mem.mp x.nonneg)
  have hwmem := hw ⟨a⁺, posPart_nonneg a, SupCompletion.of_le_iff_mem.mpr ha0, rfl⟩
  exact SupCompletion.mem_of_le_mem (le_posPart a) (SupCompletion.of_le_iff_mem.mp hwmem)

end OrderedLattice

section NNRealPosModule
variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Nonnegative real scalar multiplication on `SupCompletionPos E`. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 (SupCompletionPos E) where
  smul c x := ⟨c • x.val, smul_nonneg (show (0 : ℝ≥0) ≤ c from bot_le) x.nonneg⟩

/-- `(c • x).val = c • x.val`. -/
@[simp] theorem val_smul (c : ℝ≥0) (x : SupCompletionPos E) : (c • x).val = c • x.val := (rfl)

/-- `ℝ≥0`-module structure on `SupCompletionPos E`. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 (SupCompletionPos E) where
  smul := (· • ·)
  one_smul x := by ext; simp
  mul_smul c₁ c₂ x := by ext; simp [mul_smul]
  smul_zero c := by ext; simp
  smul_add c x y := by ext; simp [smul_add]
  add_smul c₁ c₂ x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

/-- Monotonicity of `ℝ≥0` scaling in `SupCompletionPos E`. -/
instance instPosSMulMonoNNReal : PosSMulMono ℝ≥0 (SupCompletionPos E) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy :=
    le_iff_val_le.mpr (smul_le_smul_of_nonneg_left (le_iff_val_le.mp hxy) hc)

/-- Monotonicity of `ℝ≥0` scaling in the scalar on `SupCompletionPos E`. -/
instance instSMulPosMonoNNReal : SMulPosMono ℝ≥0 (SupCompletionPos E) where
  smul_le_smul_of_nonneg_right x _ _ _ hc :=
    le_iff_val_le.mpr (SupCompletion.smul_mono_nonneg hc x.nonneg)

/-- `ofPos` intertwines `ℝ≥0` scaling with `ℝ` scaling. -/
@[simp] theorem ofPos_smul (c : ℝ≥0) {g : E} (hg : 0 ≤ g) :
    c • ofPos g hg = ofPos ((c : ℝ) • g) (smul_nonneg c.coe_nonneg hg) := by ext; simp

/-- Positive `ℝ≥0` scaling distributes over `sSup` in `SupCompletionPos E`. -/
theorem smul_sSup_of_pos {c : ℝ≥0} (hc : 0 < c) (S : Set (SupCompletionPos E)) :
    c • sSup S = sSup ((c • ·) '' S) := by
  refine le_antisymm ?_ (sSup_le (by
    rintro _ ⟨x, hx, rfl⟩
    exact smul_le_smul_of_nonneg_left (le_sSup hx) (show (0 : ℝ≥0) ≤ c from bot_le)))
  have h : sSup S ≤ c⁻¹ • sSup ((c • ·) '' S) := sSup_le fun x hx ↦ by
    have hxmem : c • x ∈ (c • ·) '' S := ⟨x, hx, rfl⟩
    have hle := smul_le_smul_of_nonneg_left (le_sSup hxmem) (show (0 : ℝ≥0) ≤ c⁻¹ from bot_le)
    rwa [← mul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hle
  have h2 := smul_le_smul_of_nonneg_left h (show (0 : ℝ≥0) ≤ c from bot_le)
  rwa [← mul_smul, mul_inv_cancel₀ hc.ne', one_smul] at h2

end NNRealPosModule
end SupCompletionPos

/-! #### Jordan Decomposition (`posPart`, `negPart`, `abs`) on `SupCompletion E` -/

namespace SupCompletion
section Jordan
variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]

/-- For every `f : SupCompletion E`, `f ⊓ 0 = of (sSup (f.carrier ∩ Set.Iic 0))`. -/
theorem inf_zero_eq_of_sSup (f : SupCompletion E) :
    f ⊓ 0 = of (sSup (f.carrier ∩ Set.Iic 0)) := by
  have hne : (f.carrier ∩ Set.Iic 0).Nonempty := by
    simpa [carrier_inf, carrier_zero] using (f ⊓ 0).nonempty
  have hlub : IsLUB (f.carrier ∩ Set.Iic 0) (sSup (f.carrier ∩ Set.Iic 0)) :=
    isLUB_csSup hne ⟨0, fun _ h ↦ h.2⟩
  ext w; rw [carrier_inf, carrier_zero, carrier_of]
  have hsub : f.carrier ∩ Set.Iic 0 ⊆ (f ⊓ 0).carrier := by rw [carrier_inf, carrier_zero]
  exact ⟨fun hw ↦ hlub.1 hw,
    fun hw ↦ (f ⊓ 0).mem_of_le_mem hw (lub_mem_carrier (x := f ⊓ 0) hsub hlub)⟩

/-- The negative part of `f : SupCompletion E` (an element of `E`). -/
noncomputable def negPart (f : SupCompletion E) : E := -sSup (f.carrier ∩ Set.Iic 0)

omit [IsOrderedAddMonoid E] in
/-- Definitional unfolding of `SupCompletion.negPart`. -/
theorem negPart_def (f : SupCompletion E) : negPart f = -sSup (f.carrier ∩ Set.Iic 0) := (rfl)

/-- `0 ≤ negPart f`. -/
theorem negPart_nonneg (f : SupCompletion E) : 0 ≤ negPart f := by
  have hne : (f.carrier ∩ Set.Iic 0).Nonempty := by
    simpa [carrier_inf, carrier_zero] using (f ⊓ 0).nonempty
  rw [negPart_def, neg_nonneg]; exact csSup_le hne fun _ h ↦ h.2

/-- `f ⊓ 0 = of (-negPart f)`. -/
theorem inf_zero_eq_of_neg_negPart (f : SupCompletion E) : f ⊓ 0 = of (-negPart f) := by
  rw [negPart_def, neg_neg, inf_zero_eq_of_sSup]

/-- The positive part of `f : SupCompletion E`, valued in `SupCompletionPos E`. -/
def posPart (f : SupCompletion E) : SupCompletionPos E := ⟨f ⊔ 0, le_sup_right⟩

/-- Definitional unfolding of `SupCompletion.posPart`. -/
theorem posPart_def (f : SupCompletion E) : posPart f = ⟨f ⊔ 0, le_sup_right⟩ := (rfl)

/-- `(posPart f).val = f ⊔ 0`. -/
@[simp] theorem val_posPart (f : SupCompletion E) : (posPart f).val = f ⊔ 0 := (rfl)

/-- The modulus `abs f : SupCompletionPos E` defined as `posPart f + ofPos (negPart f) _`. -/
noncomputable def abs (f : SupCompletion E) : SupCompletionPos E :=
  posPart f + SupCompletionPos.ofPos (negPart f) (negPart_nonneg f)

/-- Definitional unfolding of `SupCompletion.abs`. -/
theorem abs_def (f : SupCompletion E) :
    abs f = posPart f + SupCompletionPos.ofPos (negPart f) (negPart_nonneg f) := (rfl)

/-- `(abs f).val = (posPart f).val + of (negPart f)`. -/
@[simp] theorem val_abs (f : SupCompletion E) : (abs f).val = (posPart f).val + of (negPart f) :=
  (rfl)

/-- Fundamental Jordan identity in `SupCompletion E`: `f + of (negPart f) = posPart f`. -/
theorem add_of_negPart (f : SupCompletion E) :
    f + of (negPart f) = (posPart f : SupCompletion E) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [val_posPart, le_iff_carrier_subset, carrier_add, carrier_of]
    have hsub : Set.image2 (· + ·) f.carrier (Set.Iic (negPart f)) ⊆ (f ⊔ 0).carrier := by
      rintro _ ⟨a, ha, t, ht, rfl⟩
      have ha0 : a ⊓ 0 ≤ -negPart f := by
        rw [← of.le_iff_le, ← inf_zero_eq_of_neg_negPart f]
        exact le_inf ((of.monotone inf_le_left).trans (of_le_iff_mem.mpr ha))
          ((of.monotone inf_le_right).trans_eq of_zero)
      have hat : a + t ≤ a ⊔ 0 := calc
        a + t ≤ a + negPart f := add_le_add (le_refl a) ht
        _ ≤ a + -(a ⊓ 0) := add_le_add (le_refl a) (le_neg_of_le_neg ha0)
        _ = a + ((-a) ⊔ 0) := by rw [neg_inf, neg_zero]
        _ = (a + -a) ⊔ (a + 0) := (OrderIso.addLeft a).map_sup (-a) 0
        _ = a ⊔ 0 := by rw [add_neg_cancel, add_zero, sup_comm]
      have h0mem : (0 : E) ∈ (f ⊔ 0).carrier :=
        le_iff_carrier_subset.mp (le_sup_right : (0 : SupCompletion E) ≤ f ⊔ 0)
          (by rw [carrier_zero]; exact le_rfl)
      exact (f ⊔ 0).mem_of_le_mem hat (sup_mem_carrier
        (le_iff_carrier_subset.mp (le_sup_left : f ≤ f ⊔ 0) ha) h0mem)
    exact (supClosure_mono hsub).trans_eq (f ⊔ 0).closed
  · simpa using add_le_add (le_refl f) (of_zero.symm.trans_le (of.monotone (negPart_nonneg f)))
  · have h0 : (0 : SupCompletion E) = of (-negPart f) + of (negPart f) := by
      rw [← of_add, neg_add_cancel, of_zero]
    rw [h0, ← inf_zero_eq_of_neg_negPart f]; exact add_le_add inf_le_left le_rfl

/-- `f ≤ (abs f : SupCompletion E)`. -/
theorem le_abs (f : SupCompletion E) : f ≤ (abs f : SupCompletion E) :=
  le_sup_left.trans
    (le_add_of_nonneg_right (of_zero.symm.trans_le (of.monotone (negPart_nonneg f))))

/-- `posPart (of g) = ofPos g⁺ _`. -/
@[simp] theorem posPart_of (g : E) :
    posPart (of g) = SupCompletionPos.ofPos g⁺ (posPart_nonneg g) := by
  ext; simp [_root_.posPart_def]

/-- `negPart (of g) = g⁻`. -/
@[simp] theorem negPart_of (g : E) : negPart (of g) = g⁻ := by
  have h1 : of (-negPart (of g)) = of (-g⁻) := by
    rw [← inf_zero_eq_of_neg_negPart, ← of_zero, ← of_inf, _root_.negPart_def, neg_sup, neg_neg,
      neg_zero]
  exact neg_inj.mp (of.injective h1)

/-- `abs (of g) = ofPos |g| _`. -/
@[simp] theorem abs_of (g : E) : abs (of g) = SupCompletionPos.ofPos |g| (abs_nonneg g) := by
  ext; simp [← posPart_add_negPart g]

/-- `posPart 0 = 0`. -/
@[simp] theorem posPart_zero : posPart (0 : SupCompletion E) = 0 := by
  rw [← of_zero, posPart_of]; ext; simp

/-- `negPart 0 = 0`. -/
@[simp] theorem negPart_zero : negPart (0 : SupCompletion E) = 0 := by
  rw [← of_zero, negPart_of, _root_.negPart_zero]

/-- `abs 0 = 0`. -/
@[simp] theorem abs_zero : abs (0 : SupCompletion E) = 0 := by rw [← of_zero, abs_of]; ext; simp

/-- `posPart` of a nonnegative element `x : SupCompletionPos E` is `x`. -/
@[simp] theorem posPart_coe_pos (x : SupCompletionPos E) : posPart x.val = x := by
  ext; simp [sup_eq_left.mpr x.nonneg]

/-- `negPart` of a nonnegative element `x : SupCompletionPos E` is `0`. -/
@[simp] theorem negPart_coe_pos (x : SupCompletionPos E) : negPart x.val = 0 := by
  have h : of (-negPart x.val) = of 0 := by
    rw [← inf_zero_eq_of_neg_negPart, inf_eq_right.mpr x.nonneg, of_zero]
  exact neg_eq_zero.mp (of.injective h)

/-- `abs` of a nonnegative element `x : SupCompletionPos E` is `x`. -/
@[simp] theorem abs_coe_pos (x : SupCompletionPos E) : abs x.val = x := by ext; simp

/-- `posPart` is monotone. -/
theorem posPart_mono {f g : SupCompletion E} (h : f ≤ g) : posPart f ≤ posPart g :=
  sup_le_sup_right h 0

/-- `negPart` is antitone. -/
theorem negPart_anti {f g : SupCompletion E} (h : f ≤ g) : negPart g ≤ negPart f := by
  have h1 : of (-negPart f) ≤ of (-negPart g) := by
    rw [← inf_zero_eq_of_neg_negPart, ← inf_zero_eq_of_neg_negPart]; exact inf_le_inf_right 0 h
  exact neg_le_neg_iff.mp (of.le_iff_le.mp h1)

/-- Subadditivity of `posPart` on `SupCompletion E`. -/
theorem posPart_add_le (f g : SupCompletion E) : posPart (f + g) ≤ posPart f + posPart g := by
  rw [SupCompletionPos.le_iff_val_le, val_posPart, SupCompletionPos.val_add, val_posPart,
    val_posPart]
  exact sup_le (add_le_add le_sup_left le_sup_left) (add_nonneg le_sup_right le_sup_right)

/-- Subadditivity of `negPart` on `SupCompletion E`. -/
theorem negPart_add_le (f g : SupCompletion E) : negPart (f + g) ≤ negPart f + negPart g := by
  have h1 : of (-negPart f + -negPart g) ≤ of (-negPart (f + g)) := by
    rw [of_add, ← inf_zero_eq_of_neg_negPart, ← inf_zero_eq_of_neg_negPart,
      ← inf_zero_eq_of_neg_negPart]
    exact le_inf (add_le_add inf_le_left inf_le_left)
      (by simpa using add_le_add (inf_le_right : f ⊓ 0 ≤ 0) (inf_le_right : g ⊓ 0 ≤ 0))
  exact neg_le_neg_iff.mp (by rw [neg_add]; exact of.le_iff_le.mp h1)

/-- Triangle inequality for `abs` on `SupCompletion E`. -/
theorem abs_add_le (f g : SupCompletion E) : abs (f + g) ≤ abs f + abs g := by
  have h1 : posPart (f + g) + SupCompletionPos.ofPos (negPart (f + g)) (negPart_nonneg _) ≤
      (posPart f + posPart g) + SupCompletionPos.ofPos (negPart f + negPart g)
        (add_nonneg (negPart_nonneg f) (negPart_nonneg g)) :=
    add_le_add (posPart_add_le f g) (SupCompletionPos.ofPos_mono _ _ (negPart_add_le f g))
  rwa [SupCompletionPos.ofPos_add (negPart_nonneg f) (negPart_nonneg g), add_add_add_comm] at h1

section JordanSMul
variable [Module ℝ E] [PosSMulMono ℝ E]

/-- Positive homogeneity of `posPart` on `SupCompletion E`. -/
theorem posPart_smul (c : ℝ≥0) (f : SupCompletion E) : posPart (c • f) = c • posPart f := by
  ext; simp [SupCompletion.smul_sup, smul_zero]

/-- Positive homogeneity of `negPart` on `SupCompletion E`. -/
theorem negPart_smul (c : ℝ≥0) (f : SupCompletion E) :
    negPart (c • f) = (c : ℝ) • negPart f := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
  · simp [zero_smul]
  · have h : of (-negPart (c • f)) = of (-((c : ℝ) • negPart f)) := by
      rw [← inf_zero_eq_of_neg_negPart, ← smul_zero c, ← SupCompletion.smul_inf,
        inf_zero_eq_of_neg_negPart, of_smul, smul_neg]
    exact neg_inj.mp (of.injective h)

/-- Positive homogeneity of `abs` on `SupCompletion E`. -/
theorem abs_smul (c : ℝ≥0) (f : SupCompletion E) : abs (c • f) = c • abs f := by
  ext; simp [posPart_smul, negPart_smul, smul_add]

end JordanSMul
end Jordan
end SupCompletion
end SupCompletionPosSection

end VectorLattice
