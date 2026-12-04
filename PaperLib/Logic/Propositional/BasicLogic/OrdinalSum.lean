module

public import PaperLib.Logic.Propositional.BasicLogic.ResiduatedEquiv
public import PaperLib.Order.Lattice.OrdinalSum
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.Ideal.Operations

/-!
# Ordinal Sums of Commutative Residuated Lattices and BL-Algebras

This module equips the glued ordinal sum `OrdinalSum L₁ L₂` (from `PaperLib.Order.Lattice`) with
its canonical bounded integral commutative residuated lattice structure (often called the *ordinal
product* $\mathcal{L}_1 \boxtimes \mathcal{L}_2$ in the literature on residuated lattices and
BL-algebras), where `⊤ ∈ L₁` is identified with `⊥ ∈ L₂`, multiplication keeps lower-summand
elements absorbing against upper-summand elements (`inl a * inr d = inl a`), and residuation sets
`x ⇨ y = 1` whenever `x ≤ y`, `inl a ⇨ inl b = inl (a ⇨ b)` when `¬ a ≤ b`,
`inr c ⇨ inr d = inr (c ⇨ d)`, and `inr c ⇨ inl b = inl b` when `b ≠ ⊤`.

We establish:
- Preservation of divisibility for arbitrary divisible integral commutative residuated lattices
  `L₁` and `L₂` (in particular, for arbitrary BL-algebras `L₁` and `L₂`, even when `L₁` is not a
  chain).
- Exact characterization of prelinearity on `OrdinalSum L₁ L₂`: `OrdinalSum L₁ L₂` is prelinear if
  and only if `L₁` is totally ordered or `L₂` is a subsingleton.
- The canonical `BLAlgebra (OrdinalSum L₁ L₂)` instance whenever `L₁` is a BL-chain
  (`[Std.Total (· ≤ · : L₁ → L₁ → Prop)]`) and `L₂` is a BL-algebra, preserving chains when `L₂`
  is also a chain.
- Non-involutivity (`¬ BLAlgebra.IsMVAlgebra (OrdinalSum L₁ L₂)`) whenever both summands are
  nontrivial, via `neg (neg (inl ⊤)) = 1 ≠ inl ⊤`.
- Functoriality under `BLEquiv`, associativity
  `OrdinalSum (OrdinalSum L₁ L₂) L₃ ≃_BL OrdinalSum L₁ (OrdinalSum L₂ L₃)`, finite cardinality
  `Fintype.card (OrdinalSum L₁ L₂) + 1 = Fintype.card L₁ + Fintype.card L₂`, and a concrete
  non-commutativity witness separating `OrdinalSum Bool (Ideal (ZMod 4))` from
  `OrdinalSum (Ideal (ZMod 4)) Bool`.

## Main declarations

- `OrdinalSum.preMul`, `OrdinalSum.preHImp`, `OrdinalSum.toCommResiduatedLattice`,
  `OrdinalSum.isIntegral_toCommResiduatedLattice`, `OrdinalSum.isDivisible_toCommResiduatedLattice`,
  `OrdinalSum.isPrelinear_toCommResiduatedLattice_iff`.
- `OrdinalSum.instTotalLe`, `OrdinalSum.instBLAlgebra`, `OrdinalSum.not_isMVAlgebra`,
  `OrdinalSum.blEquiv`, `OrdinalSum.blAssoc`, `OrdinalSum.card_add_one`, `OrdinalSum.instFinite`,
  `OrdinalSum.instFintype`, `OrdinalSum.isEmpty_blEquiv_bool_idealZMod4_comm`.
-/

public section

namespace PaperLib

namespace OrdinalSum

open _root_.OrdinalSum

section PreMul

variable {L₁ L₂ : Type*} [Mul L₁] [Mul L₂]

/-- Pre-multiplication on `L₁ ⊕ L₂` prior to quotienting by `OrdinalSum.glueSetoid L₁ L₂`:
componentwise inside each summand, and absorbing on lower-summand elements across summands. -/
@[expose]
def preMul : L₁ ⊕ L₂ → L₁ ⊕ L₂ → L₁ ⊕ L₂
  | Sum.inl a, Sum.inl b => Sum.inl (a * b)
  | Sum.inr c, Sum.inr d => Sum.inr (c * d)
  | Sum.inl a, Sum.inr _ => Sum.inl a
  | Sum.inr _, Sum.inl b => Sum.inl b

/-- Evaluation of `OrdinalSum.preMul` on two elements of `L₁`. -/
@[simp, grind =]
lemma preMul_inl_inl (a b : L₁) :
    preMul (Sum.inl a : L₁ ⊕ L₂) (Sum.inl b) = Sum.inl (a * b) := rfl

/-- Evaluation of `OrdinalSum.preMul` on two elements of `L₂`. -/
@[simp, grind =]
lemma preMul_inr_inr (c d : L₂) :
    preMul (Sum.inr c : L₁ ⊕ L₂) (Sum.inr d) = Sum.inr (c * d) := rfl

/-- Evaluation of `OrdinalSum.preMul` on `Sum.inl a` and `Sum.inr d`. -/
@[simp, grind =]
lemma preMul_inl_inr (a : L₁) (d : L₂) :
    preMul (Sum.inl a : L₁ ⊕ L₂) (Sum.inr d) = Sum.inl a := rfl

/-- Evaluation of `OrdinalSum.preMul` on `Sum.inr c` and `Sum.inl b`. -/
@[simp, grind =]
lemma preMul_inr_inl (c : L₂) (b : L₁) :
    preMul (Sum.inr c : L₁ ⊕ L₂) (Sum.inl b) = Sum.inl b := rfl

end PreMul

section ResiduatedOrdinalSum

variable {L₁ L₂ : Type*} [_root_.CommResiduatedLattice L₁] [BoundedOrder L₁]
  [_root_.CommResiduatedLattice L₂] [BoundedOrder L₂]

/-- Pre-implication on `L₁ ⊕ L₂` prior to quotienting by `OrdinalSum.glueSetoid L₁ L₂`. -/
@[expose]
noncomputable def preHImp : L₁ ⊕ L₂ → L₁ ⊕ L₂ → L₁ ⊕ L₂ := by
  classical
  exact fun x y ↦
    match x, y with
    | Sum.inl a, Sum.inl b => if a ≤ b then Sum.inr ⊤ else Sum.inl (a ⇨ b)
    | Sum.inl _, Sum.inr _ => Sum.inr ⊤
    | Sum.inr c, Sum.inr d => Sum.inr (c ⇨ d)
    | Sum.inr c, Sum.inl b => if b = ⊤ then Sum.inr (c ⇨ ⊥) else Sum.inl b

private lemma bot_mul_eq_bot {L : Type*} [_root_.CommResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (x : L) : (⊥ : L) * x = ⊥ := by
  have hInt : ResiduatedLattice.IsIntegral L := fun y ↦ le_top.trans_eq h1.symm
  exact le_bot_iff.mp (CommResiduatedLattice.mul_le_left_of_isIntegral hInt ⊥ x)

private lemma mul_bot_eq_bot {L : Type*} [_root_.CommResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (x : L) : x * (⊥ : L) = ⊥ := by
  rw [mul_comm]; exact bot_mul_eq_bot h1 x

private lemma top_himp_eq_self {L : Type*} [_root_.CommResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (x : L) : ((⊤ : L) ⇨ x) = x := by
  rw [← h1, _root_.CommResiduatedLattice.one_himp]

private lemma bot_himp_eq_top {L : Type*} [_root_.CommResiduatedLattice L] [BoundedOrder L]
    (h1 : (1 : L) = ⊤) (x : L) : ((⊥ : L) ⇨ x) = ⊤ := by
  have hInt : ResiduatedLattice.IsIntegral L := fun y ↦ le_top.trans_eq h1.symm
  rw [← h1]
  exact (CommResiduatedLattice.himp_eq_one_iff_of_isIntegral hInt).mpr bot_le

/-- `OrdinalSum.preMul` respects `OrdinalSum.GlueRel` when `1 = ⊤` in both summands. -/
lemma preMul_respects_glueRel (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤)
    {x₁ x₂ y₁ y₂ : L₁ ⊕ L₂} (hx : GlueRel x₁ x₂) (hy : GlueRel y₁ y₂) :
    GlueRel (preMul x₁ y₁) (preMul x₂ y₂) := by
  rcases x₁ with a₁ | c₁ <;> rcases x₂ with a₂ | c₂ <;>
    rcases y₁ with b₁ | d₁ <;> rcases y₂ with b₂ | d₂
  · simp only [glueRel_inl_inl] at hx hy; simp [hx, hy]
  · simp only [glueRel_inl_inl, glueRel_inl_inr] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [hx, ← h₁]
  · simp only [glueRel_inl_inl, glueRel_inr_inl] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [hx, ← h₁]
  · simp only [glueRel_inl_inl, glueRel_inr_inr] at hx hy; simp [hx]
  · simp only [glueRel_inl_inr, glueRel_inl_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [hy, ← h₁]
  · simp only [glueRel_inl_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [← h₁, bot_mul_eq_bot h₂]
  · simp only [glueRel_inl_inr, glueRel_inr_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩; simp
  · simp only [glueRel_inl_inr, glueRel_inr_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [bot_mul_eq_bot h₂]
  · simp only [glueRel_inr_inl, glueRel_inl_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [hy, ← h₁]
  · simp only [glueRel_inr_inl, glueRel_inl_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩; simp
  · simp only [glueRel_inr_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [← h₁, bot_mul_eq_bot h₂]
  · simp only [glueRel_inr_inl, glueRel_inr_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [bot_mul_eq_bot h₂]
  · simp only [glueRel_inr_inr, glueRel_inl_inl] at hx hy; simp [hy]
  · simp only [glueRel_inr_inr, glueRel_inl_inr] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [mul_bot_eq_bot h₂]
  · simp only [glueRel_inr_inr, glueRel_inr_inl] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [mul_bot_eq_bot h₂]
  · simp only [glueRel_inr_inr] at hx hy; simp [hx, hy]

/-- `OrdinalSum.preHImp` respects `OrdinalSum.GlueRel` when `1 = ⊤` in both summands. -/
lemma preHImp_respects_glueRel (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤)
    {x₁ x₂ y₁ y₂ : L₁ ⊕ L₂} (hx : GlueRel x₁ x₂) (hy : GlueRel y₁ y₂) :
    GlueRel (preHImp x₁ y₁) (preHImp x₂ y₂) := by
  classical
  rcases x₁ with a₁ | c₁ <;> rcases x₂ with a₂ | c₂ <;>
    rcases y₁ with b₁ | d₁ <;> rcases y₂ with b₂ | d₂
  · simp only [glueRel_inl_inl] at hx hy; subst hx; subst hy
    exact (glueSetoid L₁ L₂).iseqv.refl _
  · simp only [glueRel_inl_inl, glueRel_inl_inr] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [preHImp]
  · simp only [glueRel_inl_inl, glueRel_inr_inl] at hx hy
    rcases hy with ⟨rfl, rfl⟩; simp [preHImp]
  · simp only [glueRel_inl_inl, glueRel_inr_inr] at hx hy; simp [preHImp]
  · simp only [glueRel_inl_inr, glueRel_inl_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; subst hy
    simp only [preHImp, top_le_iff]
    split_ifs with hb
    · subst hb; simp [bot_himp_eq_top h₂]
    · simp [top_himp_eq_self h₁]
  · simp only [glueRel_inl_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inl_inr, glueRel_inr_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inl_inr, glueRel_inr_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inr_inl, glueRel_inl_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; subst hy
    simp only [preHImp, top_le_iff]
    split_ifs with hb
    · subst hb; simp [bot_himp_eq_top h₂]
    · simp [top_himp_eq_self h₁]
  · simp only [glueRel_inr_inl, glueRel_inl_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inr_inl] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inr_inl, glueRel_inr_inr] at hx hy
    rcases hx with ⟨rfl, rfl⟩; simp [preHImp, bot_himp_eq_top h₂]
  · simp only [glueRel_inr_inr, glueRel_inl_inl] at hx hy
    subst hx; subst hy; exact (glueSetoid L₁ L₂).iseqv.refl _
  · simp only [glueRel_inr_inr, glueRel_inl_inr] at hx hy
    rcases hy with ⟨rfl, rfl⟩; subst hx; simp [preHImp]
  · simp only [glueRel_inr_inr, glueRel_inr_inl] at hx hy
    rcases hy with ⟨rfl, rfl⟩; subst hx; simp [preHImp]
  · simp only [glueRel_inr_inr] at hx hy; subst hx; subst hy; simp [preHImp]

/-- Bounded integral commutative residuated lattice structure on `OrdinalSum L₁ L₂` induced by
bounded integral commutative residuated lattices `L₁` and `L₂` (`1 = ⊤` in both summands). -/
@[expose, instance_reducible]
noncomputable def toCommResiduatedLattice (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤) :
    _root_.CommResiduatedLattice (_root_.OrdinalSum L₁ L₂) where
  mul := Quotient.map₂ preMul fun _ _ hx _ _ hy ↦ preMul_respects_glueRel h₁ h₂ hx hy
  one := inr ⊤
  himp := Quotient.map₂ preHImp fun _ _ hx _ _ hy ↦ preHImp_respects_glueRel h₁ h₂ hx hy
  mul_assoc x y z := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases eq_inl_or_eq_inr z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact congrArg inl (mul_assoc a b c)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg inr (mul_assoc a b c)
  one_mul x := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rfl
    · exact congrArg inr (by rw [← h₂, one_mul])
  mul_one x := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨c, rfl⟩
    · rfl
    · exact congrArg inr (by rw [← h₂, mul_one])
  mul_comm x y := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg inl (mul_comm a b)
    · rfl
    · rfl
    · exact congrArg inr (mul_comm a b)
  mul_le_iff_le_himp {x y z} := by
    classical
    have hInt₁ : ResiduatedLattice.IsIntegral L₁ := fun u ↦ le_top.trans_eq h₁.symm
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases eq_inl_or_eq_inr z with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · change (inl (a * b) : _root_.OrdinalSum L₁ L₂) ≤ inl c ↔
        inl b ≤ Quotient.mk (glueSetoid L₁ L₂) (if a ≤ c then Sum.inr ⊤ else Sum.inl (a ⇨ c))
      rw [inl_le_inl, _root_.CommResiduatedLattice.mul_le_iff_le_himp]
      split_ifs with hac
      · refine iff_of_true ?_ (by exact inl_le_inr b ⊤)
        have htop : (a ⇨ c) = ⊤ :=
          (CommResiduatedLattice.himp_eq_one_iff_of_isIntegral hInt₁).mpr hac |>.trans h₁
        rw [htop]; exact le_top
      · exact Iff.rfl
    · change (inl (a * b) : _root_.OrdinalSum L₁ L₂) ≤ inr c ↔
        (inl b : _root_.OrdinalSum L₁ L₂) ≤ inr ⊤
      exact iff_of_true (inl_le_inr _ _) (inl_le_inr _ _)
    · change (inl a : _root_.OrdinalSum L₁ L₂) ≤ inl c ↔
        inr b ≤ Quotient.mk (glueSetoid L₁ L₂) (if a ≤ c then Sum.inr ⊤ else Sum.inl (a ⇨ c))
      rw [inl_le_inl]
      split_ifs with hac
      · exact iff_of_true hac (by exact inr_le_inr.mpr le_top)
      · change a ≤ c ↔ (inr b : _root_.OrdinalSum L₁ L₂) ≤ inl (a ⇨ c)
        rw [inr_le_inl_iff]
        refine iff_of_false hac ?_
        rintro ⟨_, htop⟩
        exact hac
          ((CommResiduatedLattice.himp_eq_one_iff_of_isIntegral hInt₁).mp (htop.trans h₁.symm))
    · change (inl a : _root_.OrdinalSum L₁ L₂) ≤ inr c ↔
        (inr b : _root_.OrdinalSum L₁ L₂) ≤ inr ⊤
      exact iff_of_true (inl_le_inr _ _) (inr_le_inr.mpr le_top)
    · change (inl b : _root_.OrdinalSum L₁ L₂) ≤ inl c ↔
        inl b ≤ Quotient.mk (glueSetoid L₁ L₂) (if c = ⊤ then Sum.inr (a ⇨ ⊥) else Sum.inl c)
      rw [inl_le_inl]
      split_ifs with hc
      · subst hc; exact iff_of_true le_top (by exact inl_le_inr _ _)
      · exact Iff.rfl
    · change (inl b : _root_.OrdinalSum L₁ L₂) ≤ inr c ↔
        (inl b : _root_.OrdinalSum L₁ L₂) ≤ inr (a ⇨ c)
      exact iff_of_true (inl_le_inr _ _) (inl_le_inr _ _)
    · change (inr (a * b) : _root_.OrdinalSum L₁ L₂) ≤ inl c ↔
        inr b ≤ Quotient.mk (glueSetoid L₁ L₂) (if c = ⊤ then Sum.inr (a ⇨ ⊥) else Sum.inl c)
      rw [inr_le_inl_iff]
      split_ifs with hc
      · subst hc
        change (a * b = ⊥ ∧ (⊤ : L₁) = ⊤) ↔ (inr b : _root_.OrdinalSum L₁ L₂) ≤ inr (a ⇨ ⊥)
        rw [eq_self_iff_true, and_true, inr_le_inr,
          ← _root_.CommResiduatedLattice.mul_le_iff_le_himp, le_bot_iff]
      · change (a * b = ⊥ ∧ c = ⊤) ↔ (inr b : _root_.OrdinalSum L₁ L₂) ≤ inl c
        rw [inr_le_inl_iff]
        exact iff_of_false (fun h ↦ hc h.2) (fun h ↦ hc h.2)
    · change (inr (a * b) : _root_.OrdinalSum L₁ L₂) ≤ inr c ↔
        (inr b : _root_.OrdinalSum L₁ L₂) ≤ inr (a ⇨ c)
      rw [inr_le_inr, inr_le_inr, _root_.CommResiduatedLattice.mul_le_iff_le_himp]

/-- `OrdinalSum.toCommResiduatedLattice` has monoid unit `1 = ⊤`. -/
lemma one_eq_top_toCommResiduatedLattice (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤) :
    @One.one (_root_.OrdinalSum L₁ L₂) (toCommResiduatedLattice h₁ h₂).toOne = ⊤ := rfl

/-- `OrdinalSum.toCommResiduatedLattice` is integral. -/
theorem isIntegral_toCommResiduatedLattice (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤) :
    @ResiduatedLattice.IsIntegral (_root_.OrdinalSum L₁ L₂)
      (toCommResiduatedLattice h₁ h₂).toResiduatedLattice.toResiduatedLatticeOps :=
  fun _ ↦ le_top

/-- Divisibility is preserved unconditionally by the glued ordinal sum `OrdinalSum L₁ L₂` of
bounded integral commutative residuated lattices (without assuming `L₁` is a chain). -/
theorem isDivisible_toCommResiduatedLattice (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤)
    (hdiv₁ : CommResiduatedLattice.IsDivisible L₁)
    (hdiv₂ : CommResiduatedLattice.IsDivisible L₂) :
    @CommResiduatedLattice.IsDivisible (_root_.OrdinalSum L₁ L₂)
      (toCommResiduatedLattice h₁ h₂) := by
  classical
  let _ : _root_.CommResiduatedLattice (_root_.OrdinalSum L₁ L₂) := toCommResiduatedLattice h₁ h₂
  intro x y
  rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · change Quotient.map₂ preMul _ (inl a)
      (Quotient.mk (glueSetoid L₁ L₂) (if a ≤ b then Sum.inr ⊤ else Sum.inl (a ⇨ b))) =
      inl (a ⊓ b)
    split_ifs with hab
    · exact congrArg inl (inf_eq_left.mpr hab).symm
    · exact congrArg inl (hdiv₁ a b)
  · rfl
  · change Quotient.map₂ preMul _ (inr a)
      (Quotient.mk (glueSetoid L₁ L₂) (if b = ⊤ then Sum.inr (a ⇨ ⊥) else Sum.inl b)) =
      inl b
    split_ifs with hb
    · subst hb
      change (inr (a * (a ⇨ ⊥)) : _root_.OrdinalSum L₁ L₂) = inl ⊤
      rw [hdiv₂ a ⊥, inf_bot_eq, inl_top_eq_inr_bot]
    · rfl
  · exact congrArg inr (hdiv₂ a b)

/-- Prelinearity characterization for the glued ordinal sum `OrdinalSum L₁ L₂` of two prelinear
bounded integral commutative residuated lattices: `OrdinalSum L₁ L₂` is prelinear if and only if
`L₁` is totally ordered or `L₂` is a subsingleton. -/
theorem isPrelinear_toCommResiduatedLattice_iff (h₁ : (1 : L₁) = ⊤) (h₂ : (1 : L₂) = ⊤)
    (hprel₁ : CommResiduatedLattice.IsPrelinear L₁)
    (hprel₂ : CommResiduatedLattice.IsPrelinear L₂) :
    @CommResiduatedLattice.IsPrelinear (_root_.OrdinalSum L₁ L₂)
        (toCommResiduatedLattice h₁ h₂) ↔
      (∀ a b : L₁, a ≤ b ∨ b ≤ a) ∨ Subsingleton L₂ := by
  classical
  let _ : _root_.CommResiduatedLattice (_root_.OrdinalSum L₁ L₂) := toCommResiduatedLattice h₁ h₂
  constructor
  · intro hprel
    by_cases hsub : Subsingleton L₂
    · exact Or.inr hsub
    · left
      intro a b
      by_contra hnc
      push Not at hnc
      have h := hprel (inl a) (inl b)
      have h1 : (inl a : OrdinalSum L₁ L₂) ⇨ inl b = inl (a ⇨ b) := by
        change Quotient.mk (glueSetoid L₁ L₂)
          (if a ≤ b then Sum.inr ⊤ else Sum.inl (a ⇨ b)) = inl (a ⇨ b)
        rw [ite_eq_right hnc.1]; rfl
      have h2 : (inl b : OrdinalSum L₁ L₂) ⇨ inl a = inl (b ⇨ a) := by
        change Quotient.mk (glueSetoid L₁ L₂)
          (if b ≤ a then Sum.inr ⊤ else Sum.inl (b ⇨ a)) = inl (b ⇨ a)
        rw [ite_eq_right hnc.2]; rfl
      rw [h1, h2, inl_sup_inl, hprel₁ a b, h₁, inl_top_eq_inr_bot] at h
      change (inr ⊥ : OrdinalSum L₁ L₂) = inr ⊤ at h
      rw [inr_inj] at h
      exact hsub (subsingleton_of_bot_eq_top h)
  · intro hor x y
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hcase : ∀ u v : L₁, ((inl u : OrdinalSum L₁ L₂) ⇨ inl v) =
          if u ≤ v then inr ⊤ else inl (u ⇨ v) := fun u v ↦ by
        change Quotient.mk (glueSetoid L₁ L₂) (if u ≤ v then Sum.inr ⊤ else Sum.inl (u ⇨ v)) = _
        split_ifs <;> rfl
      rw [hcase a b, hcase b a]
      change _ = (inr ⊤ : OrdinalSum L₁ L₂)
      rcases hor with htot | hsub
      · rcases htot a b with hab | hba
        · rw [ite_eq_left hab]; exact top_sup_eq _
        · rw [ite_eq_left hba]; exact sup_top_eq _
      · split_ifs
        · exact top_sup_eq _
        · exact top_sup_eq _
        · exact sup_top_eq _
        · rw [inl_sup_inl, hprel₁ a b, h₁, inl_top_eq_inr_bot, inr_inj]
          exact Subsingleton.elim _ _
    · change (inr ⊤ ⊔ _ : OrdinalSum L₁ L₂) = inr ⊤
      exact top_sup_eq _
    · change (_ ⊔ inr ⊤ : OrdinalSum L₁ L₂) = inr ⊤
      exact sup_top_eq _
    · change (inr ((a ⇨ b) ⊔ (b ⇨ a)) : OrdinalSum L₁ L₂) = inr ⊤
      rw [hprel₂ a b, h₂]

end ResiduatedOrdinalSum

section BLAlgebraOrdinalSum

open scoped BLAlgebra

/-- `OrdinalSum L₁ L₂` is totally ordered whenever both summands are totally ordered. -/
instance instTotalLe {L₁ L₂ : Type*} [PartialOrder L₁] [OrderTop L₁]
    [PartialOrder L₂] [OrderBot L₂] [Std.Total (· ≤ · : L₁ → L₁ → Prop)]
    [Std.Total (· ≤ · : L₂ → L₂ → Prop)] :
    Std.Total (· ≤ · : OrdinalSum L₁ L₂ → OrdinalSum L₁ L₂ → Prop) where
  total x y := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact (Std.Total.total (r := (· ≤ ·)) a b).imp inl_le_inl.mpr inl_le_inl.mpr
    · exact Or.inl (inl_le_inr a b)
    · exact Or.inr (inl_le_inr b a)
    · exact (Std.Total.total (r := (· ≤ ·)) a b).imp inr_le_inr.mpr inr_le_inr.mpr

/-- Any two BL-algebras `L₁` and `L₂` induce a bounded integral divisible commutative residuated
lattice structure on `OrdinalSum L₁ L₂` (even when `L₁` is not a chain). -/
@[expose, instance_reducible]
noncomputable def blToCommResiduatedLattice (L₁ L₂ : Type*) [BLAlgebra L₁] [BLAlgebra L₂] :
    _root_.CommResiduatedLattice (_root_.OrdinalSum L₁ L₂) :=
  @toCommResiduatedLattice L₁ L₂ (BLAlgebra.toCommResiduatedLattice L₁) _
    (BLAlgebra.toCommResiduatedLattice L₂) _ BLAlgebra.one_eq_top BLAlgebra.one_eq_top

/-- The commutative residuated lattice `OrdinalSum.blToCommResiduatedLattice L₁ L₂` of two
BL-algebras always satisfies divisibility. -/
theorem isDivisible_blToCommResiduatedLattice (L₁ L₂ : Type*) [BLAlgebra L₁] [BLAlgebra L₂] :
    @CommResiduatedLattice.IsDivisible (_root_.OrdinalSum L₁ L₂)
      (blToCommResiduatedLattice L₁ L₂) :=
  @isDivisible_toCommResiduatedLattice L₁ L₂ (BLAlgebra.toCommResiduatedLattice L₁) _
    (BLAlgebra.toCommResiduatedLattice L₂) _ BLAlgebra.one_eq_top BLAlgebra.one_eq_top
    BLAlgebra.isDivisible_toCommResiduatedLattice BLAlgebra.isDivisible_toCommResiduatedLattice

/-- The commutative residuated lattice `OrdinalSum.blToCommResiduatedLattice L₁ L₂` of two
BL-algebras is prelinear if and only if `L₁` is a chain or `L₂` is a subsingleton. -/
theorem isPrelinear_blToCommResiduatedLattice_iff (L₁ L₂ : Type*) [BLAlgebra L₁] [BLAlgebra L₂] :
    @CommResiduatedLattice.IsPrelinear (_root_.OrdinalSum L₁ L₂)
        (blToCommResiduatedLattice L₁ L₂) ↔
      (∀ a b : L₁, a ≤ b ∨ b ≤ a) ∨ Subsingleton L₂ :=
  @isPrelinear_toCommResiduatedLattice_iff L₁ L₂ (BLAlgebra.toCommResiduatedLattice L₁) _
    (BLAlgebra.toCommResiduatedLattice L₂) _ BLAlgebra.one_eq_top BLAlgebra.one_eq_top
    BLAlgebra.isPrelinear_toCommResiduatedLattice BLAlgebra.isPrelinear_toCommResiduatedLattice

/-- When `L₁` is a BL-chain (`[Std.Total (· ≤ · : L₁ → L₁ → Prop)]`) and `L₂` is a BL-algebra, the
glued ordinal sum `OrdinalSum L₁ L₂` is canonically a `BLAlgebra`. -/
noncomputable instance instBLAlgebra {L₁ L₂ : Type*} [BLAlgebra L₁] [BLAlgebra L₂]
    [Std.Total (· ≤ · : L₁ → L₁ → Prop)] : BLAlgebra (_root_.OrdinalSum L₁ L₂) :=
  let _ : _root_.CommResiduatedLattice (_root_.OrdinalSum L₁ L₂) :=
    blToCommResiduatedLattice L₁ L₂
  let _ : Zero (_root_.OrdinalSum L₁ L₂) := ⟨⊥⟩
  CommResiduatedLattice.toBLAlgebra rfl rfl
    ((isPrelinear_blToCommResiduatedLattice_iff L₁ L₂).mpr
      (Or.inl (Std.Total.total (r := (· ≤ ·)))))
    (isDivisible_blToCommResiduatedLattice L₁ L₂)

section BLAlgebraSimp

variable {L₁ L₂ : Type*} [BLAlgebra L₁] [BLAlgebra L₂] [Std.Total (· ≤ · : L₁ → L₁ → Prop)]

/-- In `OrdinalSum L₁ L₂`, `0 = inl 0`. -/
@[simp]
lemma zero_eq_inl_zero : (0 : OrdinalSum L₁ L₂) = inl 0 := by
  change (⊥ : OrdinalSum L₁ L₂) = inl 0
  rw [BLAlgebra.zero_eq_bot]; rfl

/-- In `OrdinalSum L₁ L₂`, `1 = inr 1`. -/
@[simp]
lemma one_eq_inr_one : (1 : OrdinalSum L₁ L₂) = inr 1 := by
  change (⊤ : OrdinalSum L₁ L₂) = inr 1
  rw [BLAlgebra.one_eq_top]; rfl

/-- Multiplication of two lower-summand elements in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inl_mul_inl (a b : L₁) : (inl a : OrdinalSum L₁ L₂) * inl b = inl (a * b) := rfl

/-- Multiplication of two upper-summand elements in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inr_mul_inr (c d : L₂) : (inr c : OrdinalSum L₁ L₂) * inr d = inr (c * d) := rfl

/-- Multiplication of a lower-summand element and an upper-summand element in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inl_mul_inr (a : L₁) (d : L₂) : (inl a : OrdinalSum L₁ L₂) * inr d = inl a := rfl

/-- Multiplication of an upper-summand element and a lower-summand element in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inr_mul_inl (c : L₂) (b : L₁) : (inr c : OrdinalSum L₁ L₂) * inl b = inl b := rfl

/-- Residuation of two lower-summand elements when `a ≤ b` in `OrdinalSum L₁ L₂`. -/
lemma inl_resid_inl_of_le {a b : L₁} (h : a ≤ b) :
    ((inl a : OrdinalSum L₁ L₂) ↠ inl b) = 1 := by
  classical
  change Quotient.mk (glueSetoid L₁ L₂) (if a ≤ b then Sum.inr ⊤ else Sum.inl (a ↠ b)) = inr ⊤
  rw [ite_eq_left h]; rfl

/-- Residuation of two lower-summand elements when `¬ a ≤ b` in `OrdinalSum L₁ L₂`. -/
lemma inl_resid_inl_of_not_le {a b : L₁} (h : ¬ a ≤ b) :
    ((inl a : OrdinalSum L₁ L₂) ↠ inl b) = inl (a ↠ b) := by
  classical
  change Quotient.mk (glueSetoid L₁ L₂) (if a ≤ b then Sum.inr ⊤ else Sum.inl (a ↠ b)) = inl (a ↠ b)
  rw [ite_eq_right h]; rfl

/-- Residuation of a lower-summand element into an upper-summand element in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inl_resid_inr (a : L₁) (d : L₂) : ((inl a : OrdinalSum L₁ L₂) ↠ inr d) = 1 := rfl

/-- Residuation of two upper-summand elements in `OrdinalSum L₁ L₂`. -/
@[simp, grind =]
lemma inr_resid_inr (c d : L₂) : ((inr c : OrdinalSum L₁ L₂) ↠ inr d) = inr (c ↠ d) := rfl

/-- Residuation of an upper-summand element into `inl ⊤` in `OrdinalSum L₁ L₂`. -/
lemma inr_resid_inl_top (c : L₂) :
    ((inr c : OrdinalSum L₁ L₂) ↠ inl ⊤) = inr (c ↠ 0) := by
  rw [inl_top_eq_inr_bot, inr_resid_inr, BLAlgebra.zero_eq_bot]

/-- Residuation of an upper-summand element into a strict lower-summand element `inl b` (`b ≠ ⊤`)
in `OrdinalSum L₁ L₂`. -/
lemma inr_resid_inl_of_ne_top (c : L₂) {b : L₁} (hb : b ≠ ⊤) :
    ((inr c : OrdinalSum L₁ L₂) ↠ inl b) = inl b := by
  classical
  change Quotient.mk (glueSetoid L₁ L₂) (if b = ⊤ then Sum.inr (c ↠ ⊥) else Sum.inl b) = inl b
  rw [ite_eq_right hb]; rfl

/-- If both `L₁` and `L₂` are nontrivial and `L₁` is a BL-chain, then `OrdinalSum L₁ L₂` is never
an MV-algebra (`neg (neg (inl ⊤)) = 1 ≠ inl ⊤`). -/
theorem not_isMVAlgebra [Nontrivial L₁] [Nontrivial L₂] :
    ¬ BLAlgebra.IsMVAlgebra (OrdinalSum L₁ L₂) := by
  intro hmv
  have hnotle : ¬ ((⊤ : L₁) ≤ 0) := by
    intro h
    rw [BLAlgebra.zero_eq_bot] at h
    exact top_ne_bot (le_bot_iff.mp h)
  have hneg1 : BLAlgebra.neg (inl (⊤ : L₁) : OrdinalSum L₁ L₂) = 0 := by
    rw [BLAlgebra.neg_def, zero_eq_inl_zero, inl_resid_inl_of_not_le hnotle,
      ← BLAlgebra.one_eq_top, BLAlgebra.one_resid]
  have hneg2 : BLAlgebra.neg (BLAlgebra.neg (inl (⊤ : L₁) : OrdinalSum L₁ L₂)) = 1 := by
    rw [hneg1, BLAlgebra.neg_zero]
  have heq : (1 : OrdinalSum L₁ L₂) = inl ⊤ := hneg2.symm.trans (hmv (inl ⊤))
  rw [one_eq_inr_one, inl_top_eq_inr_bot, inr_inj, BLAlgebra.one_eq_top] at heq
  exact top_ne_bot heq

end BLAlgebraSimp

section FunctorialityAndAssociativity

/-- Functorial action of `OrdinalSum` on BL-algebra isomorphisms. -/
@[expose]
noncomputable def blEquiv {L₁ L₂ M₁ M₂ : Type*} [BLAlgebra L₁] [BLAlgebra L₂]
    [BLAlgebra M₁] [BLAlgebra M₂] [Std.Total (· ≤ · : L₁ → L₁ → Prop)]
    [Std.Total (· ≤ · : M₁ → M₁ → Prop)]
    (e₁ : BLEquiv L₁ M₁) (e₂ : BLEquiv L₂ M₂) :
    BLEquiv (OrdinalSum L₁ L₂) (OrdinalSum M₁ M₂) where
  toEquiv :=
    { toFun := Quotient.map (Sum.map e₁ e₂) fun x y h ↦ by
        rcases x with a | c <;> rcases y with b | d
        · exact congrArg e₁ h
        · rcases h with ⟨rfl, rfl⟩; exact ⟨e₁.map_top, e₂.map_bot⟩
        · rcases h with ⟨rfl, rfl⟩; exact ⟨e₂.map_bot, e₁.map_top⟩
        · exact congrArg e₂ h
      invFun := Quotient.map (Sum.map e₁.symm e₂.symm) fun x y h ↦ by
        rcases x with a | c <;> rcases y with b | d
        · exact congrArg e₁.symm h
        · rcases h with ⟨rfl, rfl⟩; exact ⟨e₁.symm.map_top, e₂.symm.map_bot⟩
        · rcases h with ⟨rfl, rfl⟩; exact ⟨e₂.symm.map_bot, e₁.symm.map_top⟩
        · exact congrArg e₂.symm h
      left_inv := fun x ↦ by
        rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · exact congrArg inl (e₁.symm_apply_apply a)
        · exact congrArg inr (e₂.symm_apply_apply c)
      right_inv := fun y ↦ by
        rcases eq_inl_or_eq_inr y with ⟨a, rfl⟩ | ⟨c, rfl⟩
        · exact congrArg inl (e₁.apply_symm_apply a)
        · exact congrArg inr (e₂.apply_symm_apply c) }
  map_zero' := by
    rw [zero_eq_inl_zero, zero_eq_inl_zero]
    exact congrArg inl e₁.map_zero
  map_mul' x y := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg inl (e₁.map_mul a b)
    · rfl
    · rfl
    · exact congrArg inr (e₂.map_mul a b)
  map_resid' x y := by
    rcases eq_inl_or_eq_inr x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · by_cases hab : a ≤ b
      · have hab' : e₁ a ≤ e₁ b := e₁.map_le_map_iff.mpr hab
        rw [inl_resid_inl_of_le hab, one_eq_inr_one]
        change (inr (e₂ 1) : OrdinalSum M₁ M₂) = inl (e₁ a) ↠ inl (e₁ b)
        rw [inl_resid_inl_of_le hab', e₂.map_one, one_eq_inr_one]
      · have hab' : ¬ e₁ a ≤ e₁ b := fun h ↦ hab (e₁.map_le_map_iff.mp h)
        rw [inl_resid_inl_of_not_le hab]
        change (inl (e₁ (a ↠ b)) : OrdinalSum M₁ M₂) = inl (e₁ a) ↠ inl (e₁ b)
        rw [inl_resid_inl_of_not_le hab', e₁.map_resid]
    · rw [inl_resid_inr, one_eq_inr_one]
      change (inr (e₂ 1) : OrdinalSum M₁ M₂) = inl (e₁ a) ↠ inr (e₂ b)
      rw [inl_resid_inr, e₂.map_one, one_eq_inr_one]
    · by_cases hb : b = ⊤
      · subst hb
        rw [inr_resid_inl_top]
        change (inr (e₂ (a ↠ 0)) : OrdinalSum M₁ M₂) = inr (e₂ a) ↠ inl (e₁ ⊤)
        rw [e₁.map_top, inr_resid_inl_top, e₂.map_resid, e₂.map_zero]
      · have hb' : e₁ b ≠ ⊤ := fun h ↦ hb ((EquivLike.injective e₁) (h.trans e₁.map_top.symm))
        rw [inr_resid_inl_of_ne_top a hb]
        change (inl (e₁ b) : OrdinalSum M₁ M₂) = inr (e₂ a) ↠ inl (e₁ b)
        rw [inr_resid_inl_of_ne_top (e₂ a) hb']
    · exact congrArg inr (e₂.map_resid a b)

/-- Evaluation of `OrdinalSum.blEquiv` on `inl a`. -/
@[simp, grind =]
lemma blEquiv_inl {L₁ L₂ M₁ M₂ : Type*} [BLAlgebra L₁] [BLAlgebra L₂]
    [BLAlgebra M₁] [BLAlgebra M₂] [Std.Total (· ≤ · : L₁ → L₁ → Prop)]
    [Std.Total (· ≤ · : M₁ → M₁ → Prop)]
    (e₁ : BLEquiv L₁ M₁) (e₂ : BLEquiv L₂ M₂) (a : L₁) :
    blEquiv e₁ e₂ (inl a) = inl (e₁ a) := rfl

/-- Evaluation of `OrdinalSum.blEquiv` on `inr b`. -/
@[simp, grind =]
lemma blEquiv_inr {L₁ L₂ M₁ M₂ : Type*} [BLAlgebra L₁] [BLAlgebra L₂]
    [BLAlgebra M₁] [BLAlgebra M₂] [Std.Total (· ≤ · : L₁ → L₁ → Prop)]
    [Std.Total (· ≤ · : M₁ → M₁ → Prop)]
    (e₁ : BLEquiv L₁ M₁) (e₂ : BLEquiv L₂ M₂) (b : L₂) :
    blEquiv e₁ e₂ (inr b) = inr (e₂ b) := rfl

/-- Associativity of the glued ordinal sum as a BL-algebra isomorphism
`(L₁ ⊞ L₂) ⊞ L₃ ≃_BL L₁ ⊞ (L₂ ⊞ L₃)` when `L₁` and `L₂` are BL-chains. -/
noncomputable def blAssoc (L₁ L₂ L₃ : Type*) [BLAlgebra L₁] [BLAlgebra L₂] [BLAlgebra L₃]
    [Std.Total (· ≤ · : L₁ → L₁ → Prop)] [Std.Total (· ≤ · : L₂ → L₂ → Prop)] :
    BLEquiv (OrdinalSum (OrdinalSum L₁ L₂) L₃) (OrdinalSum L₁ (OrdinalSum L₂ L₃)) where
  toEquiv := (OrdinalSum.assoc L₁ L₂ L₃).toEquiv
  map_zero' := by
    change OrdinalSum.assoc L₁ L₂ L₃ (inl (inl ⊥)) = inl ⊥
    simp
  map_mul' x y := by
    have hcase : ∀ z : OrdinalSum (OrdinalSum L₁ L₂) L₃,
        (∃ a : L₁, z = inl (inl a)) ∨ (∃ b : L₂, z = inl (inr b)) ∨ (∃ c : L₃, z = inr c) := by
      intro z
      rcases eq_inl_or_eq_inr z with ⟨w, rfl⟩ | ⟨c, rfl⟩
      · rcases eq_inl_or_eq_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (Or.inl ⟨b, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
    rcases hcase x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hcase y with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp [inl_mul_inl, inl_mul_inr, inr_mul_inl, inr_mul_inr]
  map_resid' x y := by
    let e := OrdinalSum.assoc L₁ L₂ L₃
    have hcase : ∀ z : OrdinalSum (OrdinalSum L₁ L₂) L₃,
        (∃ a : L₁, z = inl (inl a)) ∨ (∃ b : L₂, z = inl (inr b)) ∨ (∃ c : L₃, z = inr c) := by
      intro z
      rcases eq_inl_or_eq_inr z with ⟨w, rfl⟩ | ⟨c, rfl⟩
      · rcases eq_inl_or_eq_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (Or.inl ⟨b, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
    have hmul_all : ∀ u v : OrdinalSum (OrdinalSum L₁ L₂) L₃, e (u * v) = e u * e v := fun u v ↦ by
      rcases hcase u with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases hcase v with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
        simp [e, inl_mul_inl, inl_mul_inr, inr_mul_inl, inr_mul_inr]
    change e (x ↠ y) = e x ↠ e y
    apply le_antisymm
    · rw [BLAlgebra.le_resid_iff, ← hmul_all, e.map_rel_iff]
      exact BLAlgebra.resid_mul_le x y
    · set r := e x ↠ e y
      have hr : r = e (e.symm r) := (e.apply_symm_apply r).symm
      rw [hr, e.map_rel_iff, BLAlgebra.le_resid_iff, ← e.map_rel_iff, hmul_all, ← hr]
      exact BLAlgebra.resid_mul_le (e x) (e y)

/-- Evaluation of `OrdinalSum.blAssoc` on `inl (inl a)`. -/
@[simp, grind =]
lemma blAssoc_inl_inl {L₁ L₂ L₃ : Type*} [BLAlgebra L₁] [BLAlgebra L₂] [BLAlgebra L₃]
    [Std.Total (· ≤ · : L₁ → L₁ → Prop)] [Std.Total (· ≤ · : L₂ → L₂ → Prop)] (a : L₁) :
    blAssoc L₁ L₂ L₃ (inl (inl a)) = inl a := by
  change OrdinalSum.assoc L₁ L₂ L₃ (inl (inl a)) = inl a; simp

/-- Evaluation of `OrdinalSum.blAssoc` on `inl (inr b)`. -/
@[simp, grind =]
lemma blAssoc_inl_inr {L₁ L₂ L₃ : Type*} [BLAlgebra L₁] [BLAlgebra L₂] [BLAlgebra L₃]
    [Std.Total (· ≤ · : L₁ → L₁ → Prop)] [Std.Total (· ≤ · : L₂ → L₂ → Prop)] (b : L₂) :
    blAssoc L₁ L₂ L₃ (inl (inr b)) = inr (inl b) := by
  change OrdinalSum.assoc L₁ L₂ L₃ (inl (inr b)) = inr (inl b); simp

/-- Evaluation of `OrdinalSum.blAssoc` on `inr c`. -/
@[simp, grind =]
lemma blAssoc_inr {L₁ L₂ L₃ : Type*} [BLAlgebra L₁] [BLAlgebra L₂] [BLAlgebra L₃]
    [Std.Total (· ≤ · : L₁ → L₁ → Prop)] [Std.Total (· ≤ · : L₂ → L₂ → Prop)] (c : L₃) :
    blAssoc L₁ L₂ L₃ (inr c) = inr (inr c) := by
  change OrdinalSum.assoc L₁ L₂ L₃ (inr c) = inr (inr c); simp

/-- Finite cardinality identity for the glued ordinal sum:
`Fintype.card (OrdinalSum L₁ L₂) + 1 = Fintype.card L₁ + Fintype.card L₂`. -/
theorem card_add_one {L₁ L₂ : Type*} [PartialOrder L₁] [OrderTop L₁]
    [PartialOrder L₂] [OrderBot L₂] [Fintype L₁] [Fintype L₂]
    [Fintype (OrdinalSum L₁ L₂)] :
    Fintype.card (OrdinalSum L₁ L₂) + 1 = Fintype.card L₁ + Fintype.card L₂ := by
  have h := Fintype.card_congr (OrdinalSum.sumUnitEquiv L₁ L₂)
  simpa [Fintype.card_sum, Fintype.card_unit] using h

/-- `OrdinalSum L₁ L₂` is finite whenever both summands are finite. -/
instance instFinite {L₁ L₂ : Type*} [PartialOrder L₁] [OrderTop L₁]
    [PartialOrder L₂] [OrderBot L₂] [Finite L₁] [Finite L₂] :
    Finite (OrdinalSum L₁ L₂) :=
  Finite.of_injective (fun x : OrdinalSum L₁ L₂ ↦ (OrdinalSum.sumUnitEquiv L₁ L₂) (Sum.inl x))
    ((OrdinalSum.sumUnitEquiv L₁ L₂).injective.comp Sum.inl_injective)

/-- `OrdinalSum L₁ L₂` carries a canonical `Fintype` instance when both summands are finite. -/
noncomputable instance instFintype {L₁ L₂ : Type*} [PartialOrder L₁] [OrderTop L₁]
    [PartialOrder L₂] [OrderBot L₂] [Finite L₁] [Finite L₂] :
    Fintype (OrdinalSum L₁ L₂) := by
  classical exact Fintype.ofFinite _

end FunctorialityAndAssociativity

section NonCommutativityWitness

/-- The ideal lattice `Ideal (ZMod 4)` is totally ordered. -/
theorem total_le_ideal_zmod4 :
    Std.Total (· ≤ · : Ideal (ZMod 4) → Ideal (ZMod 4) → Prop) := by
  refine ⟨fun I J ↦ ?_⟩
  by_cases hI1 : (1 : ZMod 4) ∈ I
  · exact Or.inr (fun x _ ↦ by simpa using I.mul_mem_left x hI1)
  · by_cases hI2 : (2 : ZMod 4) ∈ I
    · by_cases hJ1 : (1 : ZMod 4) ∈ J
      · exact Or.inl (fun x _ ↦ by simpa using J.mul_mem_left x hJ1)
      · by_cases hJ2 : (2 : ZMod 4) ∈ J
        · refine Or.inl fun x hx ↦ ?_
          fin_cases x
          · exact J.zero_mem
          · exact absurd hx hI1
          · exact hJ2
          · exfalso; apply hI1
            have : (3 : ZMod 4) * 3 = 1 := by decide
            exact this ▸ I.mul_mem_left 3 hx
        · refine Or.inr fun x hx ↦ ?_
          fin_cases x
          · exact I.zero_mem
          · exact absurd hx hJ1
          · exact absurd hx hJ2
          · exfalso; apply hJ1
            have : (3 : ZMod 4) * 3 = 1 := by decide
            exact this ▸ J.mul_mem_left 3 hx
    · refine Or.inl fun x hx ↦ ?_
      fin_cases x
      · exact J.zero_mem
      · exact absurd hx hI1
      · exact absurd hx hI2
      · exfalso; apply hI1
        have : (3 : ZMod 4) * 3 = 1 := by decide
        exact this ▸ I.mul_mem_left 3 hx

/-- Non-commutativity witness for the ordinal sum of BL-chains: using the 2-element Boolean
BL-chain `Bool` and the 3-element Łukasiewicz MV-chain `Ideal (ZMod 4)`, `OrdinalSum Bool
(Ideal (ZMod 4))` and `OrdinalSum (Ideal (ZMod 4)) Bool` are not isomorphic as BL-algebras. -/
theorem isEmpty_blEquiv_bool_idealZMod4_comm :
    let hBL : IsBLRing (ZMod 4) :=
      isBLRing_of_surjective (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective isBLRing_int
    let _ : BLAlgebra (Ideal (ZMod 4)) := hBL.toBLAlgebra
    let _ : Std.Total (· ≤ · : Ideal (ZMod 4) → Ideal (ZMod 4) → Prop) := total_le_ideal_zmod4
    IsEmpty (BLEquiv (OrdinalSum Bool (Ideal (ZMod 4))) (OrdinalSum (Ideal (ZMod 4)) Bool)) := by
  let hBL : IsBLRing (ZMod 4) :=
    isBLRing_of_surjective (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective isBLRing_int
  let _ : BLAlgebra (Ideal (ZMod 4)) := hBL.toBLAlgebra
  let _ : Std.Total (· ≤ · : Ideal (ZMod 4) → Ideal (ZMod 4) → Prop) := total_le_ideal_zmod4
  refine ⟨fun e ↦ ?_⟩
  let u : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hu0 : u ≠ 0 := by
    intro h
    have hbot : u = ⊥ := h.trans Ideal.zero_eq_bot
    have h2 : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := hbot ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at h2
    revert h2; decide
  have husq : u * u = 0 := by
    change Ideal.span {(2 : ZMod 4)} * Ideal.span {(2 : ZMod 4)} = ⊥
    rw [Ideal.span_singleton_mul_span_singleton]
    have h4 : (2 : ZMod 4) * 2 = 0 := by decide
    rw [h4, Ideal.span_singleton_zero]
  set x := e.symm (inl u)
  have hx0 : x ≠ 0 := by
    intro h
    have h1 : (inl u : OrdinalSum (Ideal (ZMod 4)) Bool) = 0 := by
      calc
        inl u = e x := (e.apply_symm_apply (inl u)).symm
        _ = e 0 := congrArg e h
        _ = 0 := e.map_zero
    rw [zero_eq_inl_zero, inl_inj] at h1
    exact hu0 h1
  have hxsq : x * x = 0 := by
    apply (EquivLike.injective e)
    rw [e.map_mul, e.apply_symm_apply, e.map_zero, inl_mul_inl, zero_eq_inl_zero, inl_inj]
    exact husq
  have hle : (inl true : OrdinalSum Bool (Ideal (ZMod 4))) ≤ x := by
    rcases eq_inl_or_eq_inr x with ⟨b, hb⟩ | ⟨c, hc⟩
    · rw [hb]
      cases b
      · exfalso; exact hx0 hb
      · exact le_rfl
    · rw [hc]; exact inl_le_inr true c
  have hsq_ge : (inl true : OrdinalSum Bool (Ideal (ZMod 4))) ≤ x * x := by
    have hmul : (inl true : OrdinalSum Bool (Ideal (ZMod 4))) * inl true ≤ x * x :=
      BLAlgebra.mul_le_mul hle hle
    have htrue : (true : Bool) * true = true := rfl
    rw [inl_mul_inl, htrue] at hmul
    exact hmul
  rw [hxsq, zero_eq_inl_zero, inl_le_inl] at hsq_ge
  exact Bool.noConfusion (le_bot_iff.mp (hsq_ge.trans_eq BLAlgebra.zero_eq_bot))

end NonCommutativityWitness

end BLAlgebraOrdinalSum

end OrdinalSum

end PaperLib
