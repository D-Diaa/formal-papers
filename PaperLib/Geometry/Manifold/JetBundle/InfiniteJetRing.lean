module

public import PaperLib.Geometry.Manifold.JetBundle.JetSpace
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.Choose.Basic

/-!
# Smooth Function Ring and Variational Calculus on Infinite Jet Spaces

Algebraic and differential structure of smooth functions
$C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$ on the infinite jet space of maps
$\mathbb{R}^m \to \mathbb{R}^q$, constructed as the direct limit of finite-order smooth jet
functions under canonical jet truncations:

1. **Infinite-jet smooth ring**: stabilization equivalence on finite-order smooth functions
   `Manifold.JetSmoothRing`, commutative $\mathbb{R}$-algebra structure, canonical embedding
   `Manifold.ofJetFun`, and jet/base coordinate generators `Manifold.jetCoord` and
   `Manifold.baseCoord`.
2. **Total derivative operators**: $\mathbb{R}$-linear derivations `Manifold.totalDerivOp`,
   Leibniz rule, Schwarz commutativity, action on coordinates, iterated multi-index total
   derivatives `Manifold.iteratedTotalDeriv`, signed iterates
   `Manifold.signedIteratedTotalDeriv`, and the exact multi-index Leibniz product rule.
3. **Vertical partial derivatives and higher Euler operators**: $\mathbb{R}$-linear vertical
   derivations `Manifold.vertPartial`, finite jet support, the fundamental commutation relation
   `Manifold.vertPartial_totalDeriv` with total derivatives, higher Euler operators
   `Manifold.higherEuler`, and annihilation of total divergences by the Euler–Lagrange operator.

## Main declarations

- `Manifold.JetSmoothRing`, `Manifold.ofJetFun`, `Manifold.ofJetFun_truncJet`,
  `Manifold.ofJetFun_injective`, `Manifold.JetSmoothRing.induction_on`, `Manifold.jetCoord`,
  `Manifold.baseCoord`.
- `Manifold.contDiff_totalDeriv`, `Manifold.totalDerivOp`, `Manifold.totalDerivOp_mul`,
  `Manifold.totalDerivOp_comm`, `Manifold.totalDerivOp_baseCoord`,
  `Manifold.totalDerivOp_jetCoord`, `Manifold.iteratedTotalDeriv`,
  `Manifold.iteratedTotalDeriv_mul`, `Manifold.signedIteratedTotalDeriv`,
  `Manifold.signedIteratedTotalDeriv_mul`.
- `Manifold.vertPartial`, `Manifold.vertPartial_mul`, `Manifold.vertPartial_comm`,
  `Manifold.vertPartial_baseCoord`, `Manifold.vertPartial_jetCoord`,
  `Manifold.exists_finset_vertPartial_eq_zero`, `Manifold.vertPartial_totalDeriv`,
  `Manifold.higherEuler`, `Manifold.higherEuler_eq_sum_of_support`,
  `Manifold.higherEuler_zero_totalDerivOp`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Manifold

/-! ### 1. Smooth infinite-jet ring `JetSmoothRing` -/

section JetSmoothRingDef

/-- Finite-order smooth representative `(k, f)` for an element of `JetSmoothRing m q`. -/
abbrev JetSmoothRep (m q : ℕ) : Type :=
  Σ k : ℕ, { f : JetPoint m q k → ℝ // ContDiff ℝ ∞ f }

/-- Stabilization equivalence relation on finite-order smooth jet functions. -/
@[expose] def jetSmoothRel {m q : ℕ} (p₁ p₂ : JetSmoothRep m q) : Prop :=
  ∃ (k : ℕ) (hk₁ : p₁.1 ≤ k) (hk₂ : p₂.1 ≤ k),
    ∀ w : JetPoint m q k, p₁.2.1 (truncJet hk₁ w) = p₂.2.1 (truncJet hk₂ w)

/-- Equivalent jet representatives agree after pullback to any common upper order `k`. -/
theorem jetSmoothRel_forall_le {m q : ℕ} {p₁ p₂ : JetSmoothRep m q}
    (h : jetSmoothRel p₁ p₂) {k : ℕ} (hk₁ : p₁.1 ≤ k) (hk₂ : p₂.1 ≤ k)
    (w : JetPoint m q k) : p₁.2.1 (truncJet hk₁ w) = p₂.2.1 (truncJet hk₂ w) := by
  rcases h with ⟨k', hk₁', hk₂', heq⟩
  let W : JetPoint m q (max k k') := jetExtend (le_max_left k k') w
  have hw : truncJet (le_max_left k k') W = w := truncJet_jetExtend (le_max_left k k') w
  calc
    p₁.2.1 (truncJet hk₁ w)
        = p₁.2.1 (truncJet hk₁ (truncJet (le_max_left k k') W)) := by rw [hw]
    _ = p₁.2.1 (truncJet hk₁' (truncJet (le_max_right k k') W)) := by
          rw [truncJet_truncJet, truncJet_truncJet]
    _ = p₂.2.1 (truncJet hk₂' (truncJet (le_max_right k k') W)) := heq _
    _ = p₂.2.1 (truncJet hk₂ (truncJet (le_max_left k k') W)) := by
          rw [truncJet_truncJet, truncJet_truncJet]
    _ = p₂.2.1 (truncJet hk₂ w) := by rw [hw]

/-- Setoid of finite-order smooth jet functions under stabilization equivalence. -/
@[expose] def jetSmoothSetoid (m q : ℕ) : Setoid (JetSmoothRep m q) where
  r := jetSmoothRel
  iseqv :=
    ⟨fun p ↦ ⟨p.1, le_rfl, le_rfl, fun _ ↦ rfl⟩,
     fun ⟨k, hk₁, hk₂, heq⟩ ↦ ⟨k, hk₂, hk₁, fun w ↦ (heq w).symm⟩,
     fun ⟨k₁₂, h1, h2a, eq12⟩ ⟨k₂₃, h2b, h3, eq23⟩ ↦
       ⟨max k₁₂ k₂₃, h1.trans (le_max_left _ _), h3.trans (le_max_right _ _), fun w ↦ by
         rw [← truncJet_truncJet h1 (le_max_left k₁₂ k₂₃), eq12,
           truncJet_truncJet h2a (le_max_left k₁₂ k₂₃),
           ← truncJet_truncJet h2b (le_max_right k₁₂ k₂₃), eq23,
           truncJet_truncJet h3 (le_max_right k₁₂ k₂₃)]⟩⟩

/-- Ring of smooth functions $C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$ on the infinite jet
space, formed as the direct limit of finite-order smooth jet functions under `truncJet`. -/
@[expose] def JetSmoothRing (m q : ℕ) : Type :=
  Quotient (jetSmoothSetoid m q)

/-- Canonical injection of a finite-order smooth jet function into `JetSmoothRing m q`. -/
@[expose] def ofJetFun {m q k : ℕ} (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) :
    JetSmoothRing m q :=
  Quotient.mk (jetSmoothSetoid m q) ⟨k, ⟨f, hf⟩⟩

/-- Induction principle for `JetSmoothRing m q`: every element is represented by a smooth
function on some finite-order jet space `JetPoint m q k`. -/
theorem JetSmoothRing.induction_on {m q : ℕ} {motive : JetSmoothRing m q → Prop}
    (a : JetSmoothRing m q)
    (h : ∀ (k : ℕ) (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f), motive (ofJetFun f hf)) :
    motive a :=
  Quotient.inductionOn a fun ⟨k, ⟨f, hf⟩⟩ ↦ h k f hf

/-- Pullback of a finite-order smooth function along `truncJet` represents the same element of
`JetSmoothRing m q`. -/
@[simp] theorem ofJetFun_truncJet {m q r s : ℕ} (hrs : r ≤ s) (f : JetPoint m q r → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ofJetFun (fun w : JetPoint m q s ↦ f (truncJet hrs w)) (hf.comp (truncJet hrs).contDiff) =
      ofJetFun f hf :=
  Quotient.sound ⟨s, le_rfl, hrs, fun w ↦ by simp⟩

private theorem JetSmoothRing.induction_on₂ {m q : ℕ}
    {motive : JetSmoothRing m q → JetSmoothRing m q → Prop} (a b : JetSmoothRing m q)
    (h : ∀ (k : ℕ) (f g : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g),
      motive (ofJetFun f hf) (ofJetFun g hg)) : motive a b := by
  refine Quotient.inductionOn₂ a b fun p₁ p₂ ↦ ?_
  change motive (ofJetFun p₁.2.1 p₁.2.2) (ofJetFun p₂.2.1 p₂.2.2)
  rw [← ofJetFun_truncJet (le_max_left p₁.1 p₂.1) p₁.2.1 p₁.2.2,
    ← ofJetFun_truncJet (le_max_right p₁.1 p₂.1) p₂.2.1 p₂.2.2]
  exact h _ _ _ _ _

/-- Injectivity of `ofJetFun` at any fixed jet order `k`. -/
theorem ofJetFun_injective {m q k : ℕ} {f g : JetPoint m q k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : ofJetFun f hf = ofJetFun g hg) :
    f = g := by
  funext w
  simpa using jetSmoothRel_forall_le (Quotient.exact h) le_rfl le_rfl w

instance instCommRingJetSmoothRing (m q : ℕ) : CommRing (JetSmoothRing m q) where
  zero := ofJetFun (0 : JetPoint m q 0 → ℝ) contDiff_const
  one := ofJetFun (1 : JetPoint m q 0 → ℝ) contDiff_const
  add := Quotient.lift₂
    (fun p₁ p₂ ↦ ofJetFun
      (fun w : JetPoint m q (max p₁.1 p₂.1) ↦
        p₁.2.1 (truncJet (le_max_left _ _) w) + p₂.2.1 (truncJet (le_max_right _ _) w))
      ((p₁.2.2.comp (truncJet _).contDiff).add (p₂.2.2.comp (truncJet _).contDiff)))
    (fun p₁ p₂ q₁ q₂ h₁ h₂ ↦ Quotient.sound
      ⟨max (max p₁.1 p₂.1) (max q₁.1 q₂.1), le_max_left _ _, le_max_right _ _, fun w ↦ by
        simp only [truncJet_truncJet]
        rw [jetSmoothRel_forall_le h₁ _ _ w, jetSmoothRel_forall_le h₂ _ _ w]⟩)
  neg := Quotient.lift (fun p ↦ ofJetFun (fun w ↦ -p.2.1 w) p.2.2.neg)
    fun _ _ ⟨k, hk₁, hk₂, heq⟩ ↦ Quotient.sound ⟨k, hk₁, hk₂, fun w ↦ congrArg Neg.neg (heq w)⟩
  sub := Quotient.lift₂
    (fun p₁ p₂ ↦ ofJetFun
      (fun w : JetPoint m q (max p₁.1 p₂.1) ↦
        p₁.2.1 (truncJet (le_max_left _ _) w) - p₂.2.1 (truncJet (le_max_right _ _) w))
      ((p₁.2.2.comp (truncJet _).contDiff).sub (p₂.2.2.comp (truncJet _).contDiff)))
    (fun p₁ p₂ q₁ q₂ h₁ h₂ ↦ Quotient.sound
      ⟨max (max p₁.1 p₂.1) (max q₁.1 q₂.1), le_max_left _ _, le_max_right _ _, fun w ↦ by
        simp only [truncJet_truncJet]
        rw [jetSmoothRel_forall_le h₁ _ _ w, jetSmoothRel_forall_le h₂ _ _ w]⟩)
  mul := Quotient.lift₂
    (fun p₁ p₂ ↦ ofJetFun
      (fun w : JetPoint m q (max p₁.1 p₂.1) ↦
        p₁.2.1 (truncJet (le_max_left _ _) w) * p₂.2.1 (truncJet (le_max_right _ _) w))
      ((p₁.2.2.comp (truncJet _).contDiff).mul (p₂.2.2.comp (truncJet _).contDiff)))
    (fun p₁ p₂ q₁ q₂ h₁ h₂ ↦ Quotient.sound
      ⟨max (max p₁.1 p₂.1) (max q₁.1 q₂.1), le_max_left _ _, le_max_right _ _, fun w ↦ by
        simp only [truncJet_truncJet]
        rw [jetSmoothRel_forall_le h₁ _ _ w, jetSmoothRel_forall_le h₂ _ _ w]⟩)
  nsmul n := Quotient.lift (fun p ↦ ofJetFun (fun w ↦ (n : ℝ) * p.2.1 w) (contDiff_const.mul p.2.2))
    fun _ _ ⟨k, hk₁, hk₂, heq⟩ ↦
      Quotient.sound ⟨k, hk₁, hk₂, fun w ↦ congrArg ((n : ℝ) * ·) (heq w)⟩
  nsmul_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  nsmul_succ n a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 p.1, le_max_left _ _, le_rfl, fun _ ↦ by
      simp only [truncJet_truncJet]; push_cast; ring⟩
  zsmul z := Quotient.lift (fun p ↦ ofJetFun (fun w ↦ (z : ℝ) * p.2.1 w) (contDiff_const.mul p.2.2))
    fun _ _ ⟨k, hk₁, hk₂, heq⟩ ↦
      Quotient.sound ⟨k, hk₁, hk₂, fun w ↦ congrArg ((z : ℝ) * ·) (heq w)⟩
  zsmul_zero' a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  zsmul_succ' n a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 p.1, le_max_left _ _, le_rfl, fun _ ↦ by
      simp only [truncJet_truncJet]; push_cast; ring⟩
  zsmul_neg' n a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1, le_rfl, le_rfl, fun _ ↦ by push_cast; ring⟩
  npow n := Quotient.lift (fun p ↦ ofJetFun (fun w ↦ p.2.1 w ^ n) (p.2.2.pow n))
    fun _ _ ⟨k, hk₁, hk₂, heq⟩ ↦ Quotient.sound ⟨k, hk₁, hk₂, fun w ↦ congrArg (· ^ n) (heq w)⟩
  npow_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  npow_succ n a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 p.1, le_max_left _ _, le_rfl, fun _ ↦ by simp only [truncJet_truncJet, pow_succ]⟩
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ ↦ Quotient.sound
    ⟨max (max (max p₁.1 p₂.1) p₃.1) (max p₁.1 (max p₂.1 p₃.1)), le_max_left _ _, le_max_right _ _,
      fun _ ↦ by simp only [truncJet_truncJet]; ring⟩
  zero_add a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max 0 p.1, le_rfl, le_max_right 0 p.1, fun _ ↦ by simp⟩
  add_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 0, le_rfl, le_max_left p.1 0, fun _ ↦ by simp⟩
  neg_add_cancel a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 p.1, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  add_comm a b := Quotient.inductionOn₂ a b fun p₁ p₂ ↦ Quotient.sound
    ⟨max p₁.1 p₂.1, le_rfl, max_le (le_max_right _ _) (le_max_left _ _), fun _ ↦ by
      simp only [truncJet_truncJet]; ring⟩
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b fun p₁ p₂ ↦ Quotient.sound
    ⟨max p₁.1 p₂.1, le_rfl, le_rfl, fun _ ↦ by simp only [truncJet_truncJet]; ring⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ ↦ Quotient.sound
    ⟨max (max (max p₁.1 p₂.1) p₃.1) (max p₁.1 (max p₂.1 p₃.1)), le_max_left _ _, le_max_right _ _,
      fun _ ↦ by simp only [truncJet_truncJet]; ring⟩
  one_mul a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max 0 p.1, le_rfl, le_max_right 0 p.1, fun _ ↦ by simp⟩
  mul_one a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 0, le_rfl, le_max_left p.1 0, fun _ ↦ by simp⟩
  left_distrib a b c := Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ ↦ Quotient.sound
    ⟨max (max p₁.1 (max p₂.1 p₃.1)) (max (max p₁.1 p₂.1) (max p₁.1 p₃.1)),
      le_max_left _ _, le_max_right _ _, fun _ ↦ by simp only [truncJet_truncJet]; ring⟩
  right_distrib a b c := Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ ↦ Quotient.sound
    ⟨max (max (max p₁.1 p₂.1) p₃.1) (max (max p₁.1 p₃.1) (max p₂.1 p₃.1)),
      le_max_left _ _, le_max_right _ _, fun _ ↦ by simp only [truncJet_truncJet]; ring⟩
  zero_mul a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max 0 p.1, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  mul_zero a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max p.1 0, le_rfl, Nat.zero_le _, fun _ ↦ by simp⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun p₁ p₂ ↦ Quotient.sound
    ⟨max p₁.1 p₂.1, le_rfl, max_le (le_max_right _ _) (le_max_left _ _), fun _ ↦ by
      simp only [truncJet_truncJet]; ring⟩

instance instAlgebraRealJetSmoothRing (m q : ℕ) : Algebra ℝ (JetSmoothRing m q) where
  smul c := Quotient.lift (fun p ↦ ofJetFun (fun w ↦ c * p.2.1 w) (contDiff_const.mul p.2.2))
    fun _ _ ⟨k, hk₁, hk₂, heq⟩ ↦ Quotient.sound ⟨k, hk₁, hk₂, fun w ↦ congrArg (c * ·) (heq w)⟩
  algebraMap :=
    { toFun := fun c ↦ ofJetFun (fun _ : JetPoint m q 0 ↦ c) contDiff_const
      map_one' := rfl
      map_mul' := fun _ _ ↦ Quotient.sound ⟨0, le_rfl, le_rfl, fun _ ↦ rfl⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ Quotient.sound ⟨0, le_rfl, le_rfl, fun _ ↦ rfl⟩ }
  commutes' _ _ := mul_comm _ _
  smul_def' c a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨max 0 p.1, le_max_right 0 p.1, le_rfl, fun _ ↦ by simp only [truncJet_truncJet]⟩

/-- Constant `0` at any jet order maps to `0 : JetSmoothRing m q`. -/
@[simp] theorem ofJetFun_zero {m q k : ℕ} :
    ofJetFun (0 : JetPoint m q k → ℝ) contDiff_const = 0 :=
  Quotient.sound ⟨k, le_rfl, Nat.zero_le k, fun _ ↦ rfl⟩

/-- Constant `1` at any jet order maps to `1 : JetSmoothRing m q`. -/
@[simp] theorem ofJetFun_one {m q k : ℕ} :
    ofJetFun (1 : JetPoint m q k → ℝ) contDiff_const = 1 :=
  Quotient.sound ⟨k, le_rfl, Nat.zero_le k, fun _ ↦ rfl⟩

/-- `ofJetFun` preserves addition at a fixed jet order. -/
theorem ofJetFun_add {m q k : ℕ} (f g : JetPoint m q k → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ofJetFun (fun w ↦ f w + g w) (hf.add hg) = ofJetFun f hf + ofJetFun g hg :=
  Quotient.sound ⟨max k k, le_max_left k k, le_rfl, fun _ ↦ by simp only [truncJet_truncJet]⟩

/-- `ofJetFun` preserves multiplication at a fixed jet order. -/
theorem ofJetFun_mul {m q k : ℕ} (f g : JetPoint m q k → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ofJetFun (fun w ↦ f w * g w) (hf.mul hg) = ofJetFun f hf * ofJetFun g hg :=
  Quotient.sound ⟨max k k, le_max_left k k, le_rfl, fun _ ↦ by simp only [truncJet_truncJet]⟩

/-- `ofJetFun` preserves scalar multiplication by `ℝ` at a fixed jet order. -/
theorem ofJetFun_smul {m q k : ℕ} (c : ℝ) (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) :
    ofJetFun (fun w ↦ c * f w) (contDiff_const.mul hf) = c • ofJetFun f hf := rfl

instance instNontrivialJetSmoothRing (m q : ℕ) : Nontrivial (JetSmoothRing m q) where
  exists_pair_ne := ⟨0, 1, fun h ↦
    zero_ne_one (congrFun (ofJetFun_injective contDiff_const contDiff_const h) 0)⟩

/-- Jet coordinate generator $u^\alpha_I \in C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$. -/
def jetCoord {m q : ℕ} (α : Fin q) (I : MultiIndex m) : JetSmoothRing m q :=
  ofJetFun (fun w : JetPoint m q (MultiIndex.degree I) ↦
    w.2 ⟨I, (MultiIndex.degree_def I).ge⟩ α)
    ((contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) α).comp
      ((contDiff_apply ℝ (fun _ : JetMultiIndex m (MultiIndex.degree I) ↦ Fin q → ℝ) _).comp
        contDiff_snd))

/-- Defining formula for `jetCoord`. -/
theorem jetCoord_def {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    jetCoord α I = ofJetFun (fun w : JetPoint m q (MultiIndex.degree I) ↦
      w.2 ⟨I, (MultiIndex.degree_def I).ge⟩ α)
      ((contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) α).comp
        ((contDiff_apply ℝ (fun _ : JetMultiIndex m (MultiIndex.degree I) ↦ Fin q → ℝ) _).comp
          contDiff_snd)) := by rfl

/-- Any finite-order jet coordinate function represents `jetCoord α J.1`. -/
theorem ofJetFun_jetCoord {m q k : ℕ} (α : Fin q) (J : JetMultiIndex m k) :
    ofJetFun (fun w : JetPoint m q k ↦ w.2 J α)
      ((contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) α).comp
        ((contDiff_apply ℝ (fun _ : JetMultiIndex m k ↦ Fin q → ℝ) J).comp contDiff_snd)) =
      jetCoord α J.1 := by
  have hle : MultiIndex.degree J.1 ≤ k := (MultiIndex.degree_def J.1).trans_le J.2
  rw [jetCoord_def, ← ofJetFun_truncJet hle]; rfl

/-- Base coordinate generator $x^i \in C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$. -/
def baseCoord {m q : ℕ} (i : Fin m) : JetSmoothRing m q :=
  ofJetFun (fun w : JetPoint m q 0 ↦ w.1 i)
    ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst)

/-- Defining formula for `baseCoord`. -/
theorem baseCoord_def {m q : ℕ} (i : Fin m) :
    baseCoord (m := m) (q := q) i = ofJetFun (fun w : JetPoint m q 0 ↦ w.1 i)
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst) := by rfl

/-- Base coordinate function at any jet order `k` represents `baseCoord i`. -/
theorem ofJetFun_baseCoord {m q k : ℕ} (i : Fin m) :
    ofJetFun (fun w : JetPoint m q k ↦ w.1 i)
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst) =
      baseCoord (m := m) (q := q) i := by
  rw [baseCoord_def, ← ofJetFun_truncJet (Nat.zero_le k)]; rfl

end JetSmoothRingDef

/-! ### 2. Total derivative operators `totalDerivOp` and multi-index iterates -/

section TotalDerivOp

/-- Global smoothness preservation for `totalDeriv`: if `F` is $C^\infty$, then `totalDeriv i F`
is $C^\infty$. -/
theorem contDiff_totalDeriv {m q k : ℕ} (i : Fin m) {F : JetPoint m q k → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (totalDeriv i F) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_totalDeriv (hF.contDiffAt.of_le (by simp))

private noncomputable def repTotalDeriv {m q : ℕ} (i : Fin m) (p : JetSmoothRep m q) :
    JetSmoothRep m q :=
  ⟨p.1 + 1, ⟨totalDeriv i p.2.1, contDiff_totalDeriv i p.2.2⟩⟩

private theorem repTotalDeriv_wellDef {m q : ℕ} (i : Fin m) {p₁ p₂ : JetSmoothRep m q}
    (h : jetSmoothRel p₁ p₂) :
    jetSmoothRel (repTotalDeriv i p₁) (repTotalDeriv i p₂) := by
  let k := max p₁.1 p₂.1
  refine ⟨k + 1, Nat.add_le_add_right (le_max_left _ _) 1,
    Nat.add_le_add_right (le_max_right _ _) 1, fun w ↦ ?_⟩
  change totalDeriv i p₁.2.1 (truncJet _ w) = totalDeriv i p₂.2.1 (truncJet _ w)
  rw [← totalDeriv_comp_truncJet (le_max_left p₁.1 p₂.1) p₁.2.1 w,
    ← totalDeriv_comp_truncJet (le_max_right p₁.1 p₂.1) p₂.2.1 w]
  have hfun : (fun z : JetPoint m q k ↦ p₁.2.1 (truncJet (le_max_left p₁.1 p₂.1) z)) =
      (fun z : JetPoint m q k ↦ p₂.2.1 (truncJet (le_max_right p₁.1 p₂.1) z)) :=
    funext fun z ↦ jetSmoothRel_forall_le h _ _ z
  rw [hfun]

private theorem ofJetFun_congr {m q k : ℕ} {f g : JetPoint m q k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : f = g) :
    ofJetFun f hf = ofJetFun g hg := by
  subst h; rfl

private noncomputable def totalDerivFun {m q : ℕ} (i : Fin m) :
    JetSmoothRing m q → JetSmoothRing m q :=
  Quotient.lift (fun p ↦ Quotient.mk _ (repTotalDeriv i p))
    fun _ _ h ↦ Quotient.sound (repTotalDeriv_wellDef i h)

private theorem totalDerivFun_add {m q : ℕ} (i : Fin m) (a b : JetSmoothRing m q) :
    totalDerivFun i (a + b) = totalDerivFun i a + totalDerivFun i b := by
  induction a, b using JetSmoothRing.induction_on₂ with
  | h k f g hf hg =>
  rw [← ofJetFun_add]
  change ofJetFun (totalDeriv i fun z ↦ f z + g z) _ =
    ofJetFun (totalDeriv i f) (contDiff_totalDeriv i hf) +
      ofJetFun (totalDeriv i g) (contDiff_totalDeriv i hg)
  rw [← ofJetFun_add]
  exact ofJetFun_congr _ _ (funext fun _ ↦
    totalDeriv_add ((hf.differentiable (by simp)).differentiableAt)
      ((hg.differentiable (by simp)).differentiableAt))

/-- Total derivative operator $D_i : C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q)) \to
C^\infty(J^\infty(\mathbb{R}^m, \mathbb{R}^q))$. -/
noncomputable def totalDerivOp {m q : ℕ} (i : Fin m) :
    JetSmoothRing m q →ₗ[ℝ] JetSmoothRing m q where
  toFun := totalDerivFun i
  map_add' := totalDerivFun_add i
  map_smul' c a := Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1 + 1, le_rfl, le_rfl, fun w ↦ totalDeriv_const_mul i c p.2.1 w⟩

/-- Action of `totalDerivOp i` on `ofJetFun f hf`. -/
theorem totalDerivOp_ofJetFun {m q k : ℕ} (i : Fin m) (f : JetPoint m q k → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    totalDerivOp i (ofJetFun f hf) = ofJetFun (totalDeriv i f) (contDiff_totalDeriv i hf) := by
  rfl

/-- `totalDerivOp i` annihilates `0`. -/
@[simp] theorem totalDerivOp_zero {m q : ℕ} (i : Fin m) :
    totalDerivOp i (0 : JetSmoothRing m q) = 0 :=
  LinearMap.map_zero (totalDerivOp i)

/-- `totalDerivOp i` preserves addition. -/
theorem totalDerivOp_add {m q : ℕ} (i : Fin m) (a b : JetSmoothRing m q) :
    totalDerivOp i (a + b) = totalDerivOp i a + totalDerivOp i b :=
  LinearMap.map_add (totalDerivOp i) a b

/-- `totalDerivOp i` preserves scalar multiplication. -/
theorem totalDerivOp_smul {m q : ℕ} (i : Fin m) (c : ℝ) (a : JetSmoothRing m q) :
    totalDerivOp i (c • a) = c • totalDerivOp i a :=
  LinearMap.map_smul (totalDerivOp i) c a

/-- `totalDerivOp i` annihilates constants (`1`). -/
@[simp] theorem totalDerivOp_one {m q : ℕ} (i : Fin m) :
    totalDerivOp i (1 : JetSmoothRing m q) = 0 :=
  Quotient.sound ⟨1, le_rfl, Nat.zero_le 1, fun w ↦ totalDeriv_const i 1 w⟩

/-- Leibniz product rule for `totalDerivOp i`. -/
theorem totalDerivOp_mul {m q : ℕ} (i : Fin m) (a b : JetSmoothRing m q) :
    totalDerivOp i (a * b) = totalDerivOp i a * b + a * totalDerivOp i b := by
  induction a, b using JetSmoothRing.induction_on₂ with
  | h k F₁ F₂ hF₁ hF₂ =>
  rw [← ofJetFun_mul F₁ F₂ hF₁ hF₂, totalDerivOp_ofJetFun, totalDerivOp_ofJetFun,
    totalDerivOp_ofJetFun]
  have hfun : totalDeriv i (fun z ↦ F₁ z * F₂ z) =
      fun w : JetPoint m q (k + 1) ↦
        totalDeriv i F₁ w * F₂ (truncJet (Nat.le_succ k) w) +
          F₁ (truncJet (Nat.le_succ k) w) * totalDeriv i F₂ w := funext fun _ ↦
    totalDeriv_mul ((hF₁.differentiable (by simp)).differentiableAt)
      ((hF₂.differentiable (by simp)).differentiableAt)
  have hF₁' : ContDiff ℝ ∞ (fun w : JetPoint m q (k + 1) ↦ F₁ (truncJet (Nat.le_succ k) w)) :=
    hF₁.comp (truncJet _).contDiff
  have hF₂' : ContDiff ℝ ∞ (fun w : JetPoint m q (k + 1) ↦ F₂ (truncJet (Nat.le_succ k) w)) :=
    hF₂.comp (truncJet _).contDiff
  rw [ofJetFun_congr _ (((contDiff_totalDeriv i hF₁).mul hF₂').add
      (hF₁'.mul (contDiff_totalDeriv i hF₂))) hfun,
    ofJetFun_add _ _ ((contDiff_totalDeriv i hF₁).mul hF₂') (hF₁'.mul (contDiff_totalDeriv i hF₂)),
    ofJetFun_mul _ _ (contDiff_totalDeriv i hF₁) hF₂',
    ofJetFun_mul _ _ hF₁' (contDiff_totalDeriv i hF₂),
    ofJetFun_truncJet (Nat.le_succ k) F₂ hF₂, ofJetFun_truncJet (Nat.le_succ k) F₁ hF₁]

/-- Schwarz commutativity of total derivative operators: `D_i (D_j a) = D_j (D_i a)`. -/
theorem totalDerivOp_comm {m q : ℕ} (i j : Fin m) (a : JetSmoothRing m q) :
    totalDerivOp i (totalDerivOp j a) = totalDerivOp j (totalDerivOp i a) :=
  Quotient.inductionOn a fun p ↦ Quotient.sound
    ⟨p.1 + 2, le_rfl, le_rfl, fun w ↦
      totalDeriv_comm i j p.2.1 w (p.2.2.contDiffAt.of_le (by simp))⟩

/-- Action of `totalDerivOp i` on a base coordinate `baseCoord j`. -/
@[simp] theorem totalDerivOp_baseCoord {m q : ℕ} (i j : Fin m) :
    totalDerivOp i (baseCoord (m := m) (q := q) j) = if j = i then 1 else 0 := by
  rw [baseCoord_def, totalDerivOp_ofJetFun]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    exact (ofJetFun_congr _ contDiff_const (funext fun w ↦ by
      rw [totalDeriv_base_coord (n := q) (r := 0) (i := j) (w := w) j]; simp; rfl)).trans
      ofJetFun_one
  · simp only [hji, ↓reduceIte]
    exact (ofJetFun_congr _ contDiff_const (funext fun w ↦ by
      rw [totalDeriv_base_coord (n := q) (r := 0) (i := i) (w := w) j]; simp [hji]; rfl)).trans
      ofJetFun_zero

/-- Action of `totalDerivOp i` on a jet coordinate `jetCoord α I`:
`D_i (u^\alpha_I) = u^\alpha_{I + e_i}`. -/
@[simp] theorem totalDerivOp_jetCoord {m q : ℕ} (i : Fin m) (α : Fin q) (I : MultiIndex m) :
    totalDerivOp i (jetCoord (m := m) (q := q) α I) = jetCoord α (I + Pi.single i 1) := by
  rw [jetCoord_def, totalDerivOp_ofJetFun]
  let J : JetMultiIndex m (MultiIndex.degree I) := ⟨I, (MultiIndex.degree_def I).ge⟩
  have hfun : totalDeriv i (fun w : JetPoint m q (MultiIndex.degree I) ↦ w.2 J α) =
      fun w : JetPoint m q (MultiIndex.degree I + 1) ↦ w.2 (J.addSingle i) α := funext fun w ↦
    totalDeriv_jet_coord (i := i) (w := w) J α
  exact (ofJetFun_congr _ _ hfun).trans (ofJetFun_jetCoord α (J.addSingle i))

/-- Iterated multi-index total derivative $D^I = \prod_{i=1}^m D_i^{I_i}$ on `JetSmoothRing m q`. -/
noncomputable def iteratedTotalDeriv {m q : ℕ} (I : MultiIndex m) :
    JetSmoothRing m q →ₗ[ℝ] JetSmoothRing m q :=
  ((List.finRange m).map fun i : Fin m ↦ (totalDerivOp (m := m) (q := q) i) ^ (I i)).prod

/-- Defining product formula for `iteratedTotalDeriv`. -/
theorem iteratedTotalDeriv_def {m q : ℕ} (I : MultiIndex m) :
    iteratedTotalDeriv (m := m) (q := q) I =
      ((List.finRange m).map fun i : Fin m ↦ (totalDerivOp (m := m) (q := q) i) ^ (I i)).prod := by
  rfl

private theorem totalDerivOp_commute {m q : ℕ} (i j : Fin m) :
    Commute (totalDerivOp (m := m) (q := q) i) (totalDerivOp j) :=
  LinearMap.ext fun a ↦ totalDerivOp_comm i j a

private theorem listProd_totalDeriv_add_single {m q : ℕ} :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (i : Fin m), i ∈ l → ∀ (I : MultiIndex m),
      (l.map fun j ↦
        (totalDerivOp (m := m) (q := q) j) ^ ((I + Pi.single i 1 : MultiIndex m) j)).prod =
        totalDerivOp i * (l.map fun j ↦ (totalDerivOp (m := m) (q := q) j) ^ (I j)).prod
  | [], _, _, hi, _ => by simp at hi
  | hd :: tl, hnd, i, hi, I => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases hihd : i = hd
    · subst hihd
      have htl : (tl.map fun j ↦ (totalDerivOp (m := m) (q := q) j) ^
            ((I + Pi.single i 1 : MultiIndex m) j)) =
          (tl.map fun j ↦ (totalDerivOp (m := m) (q := q) j) ^ (I j)) :=
        List.map_congr_left fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ hnd.1 (h ▸ hj)
          simp [hji]
      rw [htl]
      simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, pow_succ', mul_assoc]
    · have hitl : i ∈ tl := (List.mem_cons.mp hi).resolve_left hihd
      have hhd : (I + Pi.single i 1 : MultiIndex m) hd = I hd := by simp [Ne.symm hihd]
      rw [hhd, listProd_totalDeriv_add_single tl hnd.2 i hitl I, ← mul_assoc,
        ((totalDerivOp_commute i hd).pow_right (I hd)).symm.eq, mul_assoc]

/-- `iteratedTotalDeriv 0` is the identity operator. -/
@[simp] theorem iteratedTotalDeriv_zero {m q : ℕ} (a : JetSmoothRing m q) :
    iteratedTotalDeriv (0 : MultiIndex m) a = a := by
  have h1 : iteratedTotalDeriv (m := m) (q := q) (0 : MultiIndex m) = 1 := by
    rw [iteratedTotalDeriv_def]
    exact List.prod_eq_one fun x hx ↦ by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp
  rw [h1]; rfl

/-- Incrementing multi-index `I` in coordinate `i` composes `totalDerivOp i` on the left. -/
theorem iteratedTotalDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (a : JetSmoothRing m q) :
    iteratedTotalDeriv (I + Pi.single i 1) a = totalDerivOp i (iteratedTotalDeriv I a) :=
  LinearMap.congr_fun (listProd_totalDeriv_add_single (m := m) (q := q) (List.finRange m)
    (List.nodup_finRange m) i (List.mem_finRange i) I) a

/-- `iteratedTotalDeriv (Pi.single i 1)` equals `totalDerivOp i`. -/
@[simp] theorem iteratedTotalDeriv_single {m q : ℕ} (i : Fin m) (a : JetSmoothRing m q) :
    iteratedTotalDeriv (Pi.single i 1 : MultiIndex m) a = totalDerivOp i a := by
  rw [← zero_add (Pi.single i 1 : MultiIndex m), iteratedTotalDeriv_add_single,
    iteratedTotalDeriv_zero]

private theorem exists_peel_of_degree_succ {m n : ℕ} {I : MultiIndex m}
    (hI : MultiIndex.degree I = n + 1) :
    ∃ i : Fin m, I = (I - Pi.single i 1) + Pi.single i 1 ∧
      MultiIndex.degree (I - Pi.single i 1) = n := by
  have hne : I ≠ 0 := fun h ↦ by simp [h] at hI
  have hex : ∃ i : Fin m, I i ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hIeq : I = (I - Pi.single i 1) + Pi.single i 1 := by
    ext k; by_cases hki : k = i
    · subst hki; simp; omega
    · simp [hki]
  refine ⟨i, hIeq, ?_⟩
  have h1 := congrArg MultiIndex.degree hIeq
  rw [MultiIndex.degree_add, MultiIndex.degree_single] at h1; omega

/-- Additivity of multi-index total derivatives: `D^{I + J} = D^I ∘ D^J`. -/
theorem iteratedTotalDeriv_add {m q : ℕ} (I J : MultiIndex m) (a : JetSmoothRing m q) :
    iteratedTotalDeriv (I + J) a = iteratedTotalDeriv I (iteratedTotalDeriv J a) := by
  have hdeg : ∀ (n : ℕ) (I J : MultiIndex m), MultiIndex.degree I = n →
      iteratedTotalDeriv (I + J) a = iteratedTotalDeriv I (iteratedTotalDeriv J a) := by
    intro n; induction n with
    | zero => intro I J hI; rw [MultiIndex.eq_zero_of_degree_eq_zero hI]; simp
    | succ n ih =>
      intro I J hI
      rcases exists_peel_of_degree_succ hI with ⟨i, hIeq, hdeg'⟩
      rw [hIeq, add_right_comm, iteratedTotalDeriv_add_single,
        iteratedTotalDeriv_add_single, ih (I - Pi.single i 1) J hdeg']
  exact hdeg (MultiIndex.degree I) I J rfl

/-- `iteratedTotalDeriv I` commutes with `totalDerivOp j`. -/
theorem totalDerivOp_iteratedTotalDeriv {m q : ℕ} (j : Fin m) (I : MultiIndex m)
    (a : JetSmoothRing m q) :
    totalDerivOp j (iteratedTotalDeriv I a) = iteratedTotalDeriv I (totalDerivOp j a) := by
  rw [← iteratedTotalDeriv_add_single, iteratedTotalDeriv_add, iteratedTotalDeriv_single]

private theorem choose_succ_eq_add_ite (n k : ℕ) :
    Nat.choose (n + 1) k = Nat.choose n k + if 0 < k then Nat.choose n (k - 1) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [Nat.choose_succ_succ, Nat.add_comm]

/-- Exact multi-index Leibniz product rule for `iteratedTotalDeriv`:
$D^J(g h) = \sum_{I \in \mathrm{iicFinset}(J)} \binom{J}{I} D^I g \cdot D^{J - I} h$. -/
theorem iteratedTotalDeriv_mul {m q : ℕ} (J : MultiIndex m) (g h : JetSmoothRing m q) :
    iteratedTotalDeriv J (g * h) =
      ∑ I ∈ MultiIndex.iicFinset J, (∏ i : Fin m, Nat.choose (J i) (I i)) •
        (iteratedTotalDeriv I g * iteratedTotalDeriv (J - I) h) := by
  have hmain : ∀ (n : ℕ) (J : MultiIndex m), MultiIndex.degree J = n →
      iteratedTotalDeriv J (g * h) =
        ∑ I ∈ MultiIndex.iicFinset J, (∏ i : Fin m, Nat.choose (J i) (I i)) •
          (iteratedTotalDeriv I g * iteratedTotalDeriv (J - I) h) := by
    intro n; induction n with
    | zero =>
      intro J hJ; rw [MultiIndex.eq_zero_of_degree_eq_zero hJ]
      have hIic : MultiIndex.iicFinset (0 : MultiIndex m) = {0} := by
        ext I; simp only [MultiIndex.mem_iicFinset_iff, Finset.mem_singleton]
        exact ⟨fun hI ↦ le_antisymm hI zero_le, fun hI ↦ hI ▸ le_rfl⟩
      have h0 : (0 : MultiIndex m) - 0 = 0 := funext fun _ ↦ Nat.sub_self 0
      simp [hIic, h0]
    | succ n ih =>
      intro J hJ
      rcases exists_peel_of_degree_succ hJ with ⟨j, hJeq, hdegK⟩
      let K : MultiIndex m := J - Pi.single j 1
      change J = K + Pi.single j 1 at hJeq
      rw [hJeq, iteratedTotalDeriv_add_single, ih K hdegK, map_sum]
      simp_rw [map_nsmul, totalDerivOp_mul, smul_add, Finset.sum_add_distrib]
      let fA : MultiIndex m → JetSmoothRing m q := fun I ↦
        (∏ i : Fin m, Nat.choose (K i) (I i)) •
          (totalDerivOp j (iteratedTotalDeriv I g) * iteratedTotalDeriv (K - I) h)
      let fB : MultiIndex m → JetSmoothRing m q := fun I ↦
        (∏ i : Fin m, Nat.choose (K i) (I i)) •
          (iteratedTotalDeriv I g * totalDerivOp j (iteratedTotalDeriv (K - I) h))
      have hsumA : ∑ I ∈ MultiIndex.iicFinset K, fA I =
          ∑ I ∈ (MultiIndex.iicFinset (K + Pi.single j 1)).filter (fun I ↦ 0 < I j),
            ((∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) *
              Nat.choose (K j) (I j - 1)) •
              (iteratedTotalDeriv I g * iteratedTotalDeriv ((K + Pi.single j 1) - I) h) := by
        refine Finset.sum_nbij' (fun I ↦ I + Pi.single j 1) (fun I ↦ I - Pi.single j 1)
          ?_ ?_ ?_ ?_ ?_
        · intro I hI; rw [MultiIndex.mem_iicFinset_iff] at hI
          rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff]
          refine ⟨fun k ↦ ?_, by simp⟩
          by_cases hkj : k = j
          · subst hkj; simpa using Nat.add_le_add_right (hI k) 1
          · simpa [hkj] using hI k
        · intro I hI; rw [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hI
          rw [MultiIndex.mem_iicFinset_iff]; intro k
          by_cases hkj : k = j
          · subst hkj; have := hI.1 k; have := hI.2; simp at *; omega
          · simpa [hkj] using hI.1 k
        · intro I _; ext k; by_cases hkj : k = j <;> simp [hkj]
        · intro I hI; rw [Finset.mem_filter] at hI
          ext k; by_cases hkj : k = j
          · subst hkj; have := hI.2; simp; omega
          · simp [hkj]
        · intro I _
          have hprod : ∏ i : Fin m, Nat.choose (K i) (I i) =
              (∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) * Nat.choose (K j) (I j) := by
            rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i ↦ Nat.choose (K i) (I i))
              (Finset.mem_univ j)]
          have her : ∏ i ∈ Finset.univ.erase j,
                Nat.choose (K i) ((I + Pi.single j 1 : MultiIndex m) i) =
              ∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i) :=
            Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
          have hsub : (K + Pi.single j 1) - (I + Pi.single j 1) = K - I := by
            ext k; by_cases hkj : k = j <;> simp [hkj]
          dsimp only [fA]
          rw [hprod, her, hsub, iteratedTotalDeriv_add_single]
          simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, Nat.add_sub_cancel]
      have hsumA' : ∑ I ∈ MultiIndex.iicFinset K, fA I =
          ∑ I ∈ MultiIndex.iicFinset (K + Pi.single j 1),
            ((∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) *
              if 0 < I j then Nat.choose (K j) (I j - 1) else 0) •
              (iteratedTotalDeriv I g * iteratedTotalDeriv ((K + Pi.single j 1) - I) h) := by
        rw [hsumA, Finset.sum_filter]
        exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
      have hsumB : ∑ I ∈ MultiIndex.iicFinset K, fB I =
          ∑ I ∈ MultiIndex.iicFinset (K + Pi.single j 1),
            ((∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) *
              Nat.choose (K j) (I j)) •
              (iteratedTotalDeriv I g * iteratedTotalDeriv ((K + Pi.single j 1) - I) h) := by
        have hsub_eq : ∀ I ∈ MultiIndex.iicFinset K, fB I =
            ((∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) *
              Nat.choose (K j) (I j)) •
              (iteratedTotalDeriv I g * iteratedTotalDeriv ((K + Pi.single j 1) - I) h) := by
          intro I hI; rw [MultiIndex.mem_iicFinset_iff] at hI; simp only [fB]
          have hprod : ∏ i : Fin m, Nat.choose (K i) (I i) =
              (∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)) * Nat.choose (K j) (I j) := by
            rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i ↦ Nat.choose (K i) (I i))
              (Finset.mem_univ j)]
          have hsub : (K + Pi.single j 1) - I = (K - I) + Pi.single j 1 := by
            ext k; by_cases hkj : k = j
            · subst hkj; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, ↓reduceIte]
              exact Nat.sub_add_comm (hI k)
            · simp [hkj]
          rw [hprod, hsub, iteratedTotalDeriv_add_single]
        rw [Finset.sum_congr rfl hsub_eq]
        refine Finset.sum_subset (fun I hI ↦ ?_) (fun I hI hnot ↦ ?_)
        · rw [MultiIndex.mem_iicFinset_iff] at hI ⊢
          exact hI.trans (le_add_of_nonneg_right zero_le)
        · rw [MultiIndex.mem_iicFinset_iff] at hI hnot
          have hgt : K j < I j := by
            by_contra hle; rw [not_lt] at hle
            refine hnot fun k ↦ ?_
            by_cases hkj : k = j
            · subst hkj; exact hle
            · have := hI k; simpa [hkj] using this
          rw [Nat.choose_eq_zero_of_lt hgt, mul_zero, zero_smul]
      rw [hsumA', hsumB, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [← add_smul, ← mul_add, add_comm (if 0 < I j then Nat.choose (K j) (I j - 1) else 0),
        ← choose_succ_eq_add_ite,
        mul_comm (∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have her : ∏ i ∈ Finset.univ.erase j,
            Nat.choose ((K + Pi.single j 1 : MultiIndex m) i) (I i) =
          ∏ i ∈ Finset.univ.erase j, Nat.choose (K i) (I i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
      rw [her]; simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte]
  exact hmain (MultiIndex.degree J) J rfl

/-- `iteratedTotalDeriv I` annihilates `0`. -/
@[simp] theorem iteratedTotalDeriv_zero_apply {m q : ℕ} (I : MultiIndex m) :
    iteratedTotalDeriv I (0 : JetSmoothRing m q) = 0 :=
  LinearMap.map_zero (iteratedTotalDeriv I)

/-- `iteratedTotalDeriv I` annihilates `1` whenever `I ≠ 0`. -/
theorem iteratedTotalDeriv_one_of_ne_zero {m q : ℕ} {I : MultiIndex m} (hI : I ≠ 0) :
    iteratedTotalDeriv I (1 : JetSmoothRing m q) = 0 := by
  have hpos : MultiIndex.degree I ≠ 0 := fun h0 ↦ hI (MultiIndex.eq_zero_of_degree_eq_zero h0)
  rcases Nat.exists_eq_succ_of_ne_zero hpos with ⟨n, hn⟩
  rcases exists_peel_of_degree_succ hn with ⟨i, hIeq, _⟩
  rw [hIeq, iteratedTotalDeriv_add, iteratedTotalDeriv_single, totalDerivOp_one,
    iteratedTotalDeriv_zero_apply]

/-- Signed iterated total derivative $(-1)^{|I|} D^I$ on `JetSmoothRing m q`. -/
noncomputable def signedIteratedTotalDeriv {m q : ℕ} (I : MultiIndex m) :
    JetSmoothRing m q →ₗ[ℝ] JetSmoothRing m q :=
  ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedTotalDeriv I

/-- Defining formula for `signedIteratedTotalDeriv`. -/
theorem signedIteratedTotalDeriv_def {m q : ℕ} (I : MultiIndex m) :
    signedIteratedTotalDeriv (m := m) (q := q) I =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedTotalDeriv I := by rfl

/-- Application formula for `signedIteratedTotalDeriv`. -/
theorem signedIteratedTotalDeriv_apply {m q : ℕ} (I : MultiIndex m) (a : JetSmoothRing m q) :
    signedIteratedTotalDeriv I a =
      ((-1 : ℝ) ^ MultiIndex.degree I) • iteratedTotalDeriv I a := by rfl

/-- `signedIteratedTotalDeriv I` annihilates `0`. -/
@[simp] theorem signedIteratedTotalDeriv_zero_apply {m q : ℕ} (I : MultiIndex m) :
    signedIteratedTotalDeriv I (0 : JetSmoothRing m q) = 0 :=
  LinearMap.map_zero (signedIteratedTotalDeriv I)

/-- `signedIteratedTotalDeriv 0` is the identity operator. -/
@[simp] theorem signedIteratedTotalDeriv_zero {m q : ℕ} (a : JetSmoothRing m q) :
    signedIteratedTotalDeriv (0 : MultiIndex m) a = a := by simp [signedIteratedTotalDeriv_apply]

/-- Incrementing `I` in coordinate `i` negates and applies `totalDerivOp i` to
`signedIteratedTotalDeriv I`. -/
theorem signedIteratedTotalDeriv_add_single {m q : ℕ} (I : MultiIndex m) (i : Fin m)
    (a : JetSmoothRing m q) :
    signedIteratedTotalDeriv (I + Pi.single i 1) a =
      -(totalDerivOp i (signedIteratedTotalDeriv I a)) := by
  rw [signedIteratedTotalDeriv_apply, signedIteratedTotalDeriv_apply,
    MultiIndex.degree_add, MultiIndex.degree_single, pow_succ, mul_neg_one, neg_smul,
    iteratedTotalDeriv_add_single, LinearMap.map_smul]

/-- Exact signed multi-index Leibniz product rule for `signedIteratedTotalDeriv`:
$(-1)^{|J|} D^J(g h) = \sum_{I \in \mathrm{iicFinset}(J)} \binom{J}{I} ((-1)^{|I|} D^I g) \cdot
((-1)^{|J-I|} D^{J-I} h)$. -/
theorem signedIteratedTotalDeriv_mul {m q : ℕ} (J : MultiIndex m) (g h : JetSmoothRing m q) :
    signedIteratedTotalDeriv J (g * h) =
      ∑ I ∈ MultiIndex.iicFinset J, (∏ i : Fin m, Nat.choose (J i) (I i)) •
        (signedIteratedTotalDeriv I g * signedIteratedTotalDeriv (J - I) h) := by
  rw [signedIteratedTotalDeriv_apply, iteratedTotalDeriv_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [MultiIndex.mem_iicFinset_iff] at hI
  simp only [signedIteratedTotalDeriv_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hdeg : MultiIndex.degree (J - I) + MultiIndex.degree I = MultiIndex.degree J := by
    rw [MultiIndex.degree_sub hI]
    have hle : MultiIndex.degree I ≤ MultiIndex.degree J := Finset.sum_le_sum fun i _ ↦ hI i
    omega
  rw [← pow_add, hdeg]
  module

end TotalDerivOp

/-! ### 3. Vertical partial derivatives `vertPartial` and higher Euler operators `higherEuler` -/

section VertPartialAndEuler

/-- Vertical coordinate basis vector $\partial / \partial u^\alpha_J$ in `JetPoint m q k`. -/
def vertDir {m q k : ℕ} (α : Fin q) (J : JetMultiIndex m k) : JetPoint m q k :=
  (0, fun K β ↦ if ∀ i : Fin m, K.1 i = J.1 i then (if β = α then (1 : ℝ) else 0) else 0)

/-- First component of `vertDir` vanishes. -/
@[simp] theorem vertDir_fst {m q k : ℕ} (α : Fin q) (J : JetMultiIndex m k) :
    (vertDir α J).1 = 0 := by rfl

/-- Second component of `vertDir` at the matching multi-index. -/
@[simp] theorem vertDir_snd_self {m q k : ℕ} (α : Fin q) (J : JetMultiIndex m k) (β : Fin q) :
    (vertDir α J).2 J β = if β = α then 1 else 0 := by
  change (if ∀ i : Fin m, J.1 i = J.1 i then (if β = α then (1 : ℝ) else 0) else 0) = _
  simp

/-- Second component of `vertDir` vanishes at any distinct multi-index. -/
theorem vertDir_snd_of_ne {m q k : ℕ} (α : Fin q) {J K : JetMultiIndex m k} (h : K ≠ J)
    (β : Fin q) : (vertDir α J).2 K β = 0 := by
  change (if ∀ i : Fin m, K.1 i = J.1 i then (if β = α then (1 : ℝ) else 0) else 0) = 0
  have hne : ¬ ∀ i : Fin m, K.1 i = J.1 i := fun hall ↦ h (JetMultiIndex.ext hall)
  simp [hne]

private theorem truncJet_vertDir_of_le {m q r s : ℕ} (hrs : r ≤ s) (α : Fin q)
    (I : MultiIndex m) (hIr : ∑ i, I i ≤ r) (hIs : ∑ i, I i ≤ s) :
    truncJet hrs (vertDir α ⟨I, hIs⟩) = vertDir α ⟨I, hIr⟩ := by
  ext
  · rfl
  · rename_i J β
    rw [truncJet_snd_apply]
    by_cases hJ : J = ⟨I, hIr⟩
    · subst hJ
      have hcast : (⟨I, hIr⟩ : JetMultiIndex m r).castLe hrs = ⟨I, hIs⟩ := rfl
      rw [hcast, vertDir_snd_self, vertDir_snd_self]
    · have hcast : J.castLe hrs ≠ ⟨I, hIs⟩ := fun h ↦ hJ (JetMultiIndex.ext fun i ↦
        congrArg (fun K : JetMultiIndex m s ↦ K i) h)
      rw [vertDir_snd_of_ne α hcast, vertDir_snd_of_ne α hJ]

private theorem truncJet_vertDir_of_lt {m q r s : ℕ} (hrs : r ≤ s) (α : Fin q)
    (I : MultiIndex m) (hIr : r < ∑ i, I i) (hIs : ∑ i, I i ≤ s) :
    truncJet hrs (vertDir α ⟨I, hIs⟩) = 0 := by
  ext
  · rfl
  · rename_i J β
    rw [truncJet_snd_apply, Prod.snd_zero, Pi.zero_apply, Pi.zero_apply]
    have hne : J.castLe hrs ≠ ⟨I, hIs⟩ := fun h ↦ by
      have hsum : ∑ i, J.1 i = ∑ i, I i := congrArg (fun K : JetMultiIndex m s ↦ ∑ i, K i) h
      have hle := J.2; omega
    exact vertDir_snd_of_ne α hne β

private noncomputable def repVertPartial {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (p : JetSmoothRep m q) : JetSmoothRep m q :=
  ⟨p.1, ⟨if h : ∑ i, I i ≤ p.1 then fun w ↦ fderiv ℝ p.2.1 w (vertDir α ⟨I, h⟩) else 0, by
    by_cases h : ∑ i, I i ≤ p.1
    · rw [dite_eq_left h]
      exact (p.2.2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · rw [dite_eq_right h]; exact contDiff_const⟩⟩

private theorem repVertPartial_eval {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (p : JetSmoothRep m q) (w : JetPoint m q p.1) :
    (repVertPartial α I p).2.1 w =
      if h : ∑ i, I i ≤ p.1 then fderiv ℝ p.2.1 w (vertDir α ⟨I, h⟩) else 0 := by
  by_cases h : ∑ i, I i ≤ p.1 <;> simp [repVertPartial, h]

private theorem vertPartial_comp_truncJet_eq {m q r s : ℕ} (hrs : r ≤ s) (α : Fin q)
    (I : MultiIndex m) (f : JetPoint m q r → ℝ) (hf : ContDiff ℝ ∞ f) (w : JetPoint m q s) :
    (repVertPartial α I ⟨s, ⟨fun z ↦ f (truncJet hrs z), hf.comp (truncJet hrs).contDiff⟩⟩).2.1 w =
      (repVertPartial α I ⟨r, ⟨f, hf⟩⟩).2.1 (truncJet hrs w) := by
  simp only [repVertPartial_eval]
  have hcomp : fderiv ℝ (fun z : JetPoint m q s ↦ f (truncJet hrs z)) w =
      (fderiv ℝ f (truncJet hrs w)).comp (truncJet hrs) :=
    (((hf.differentiable (by simp)).differentiableAt).hasFDerivAt.comp w
      (truncJet hrs).hasFDerivAt).fderiv
  by_cases hIr : ∑ i, I i ≤ r
  · have hIs : ∑ i, I i ≤ s := hIr.trans hrs
    rw [dite_eq_left hIs, dite_eq_left hIr, hcomp, ContinuousLinearMap.comp_apply,
      truncJet_vertDir_of_le hrs α I hIr hIs]
  · rw [not_le] at hIr
    by_cases hIs : ∑ i, I i ≤ s
    · rw [dite_eq_left hIs, dite_eq_right (not_le.mpr hIr), hcomp, ContinuousLinearMap.comp_apply,
        truncJet_vertDir_of_lt hrs α I hIr hIs, map_zero]
    · rw [dite_eq_right hIs, dite_eq_right (not_le.mpr hIr)]

private theorem repVertPartial_wellDef {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    {p₁ p₂ : JetSmoothRep m q} (h : jetSmoothRel p₁ p₂) :
    jetSmoothRel (repVertPartial α I p₁) (repVertPartial α I p₂) := by
  let k := max p₁.1 p₂.1
  let g₁ : JetPoint m q k → ℝ := fun z ↦ p₁.2.1 (truncJet (le_max_left p₁.1 p₂.1) z)
  let g₂ : JetPoint m q k → ℝ := fun z ↦ p₂.2.1 (truncJet (le_max_right p₁.1 p₂.1) z)
  have hfun : g₁ = g₂ := funext fun z ↦ jetSmoothRel_forall_le h _ _ z
  refine ⟨k, le_max_left p₁.1 p₂.1, le_max_right p₁.1 p₂.1, fun w ↦ ?_⟩
  change (repVertPartial α I p₁).2.1 (truncJet (le_max_left p₁.1 p₂.1) w) =
    (repVertPartial α I p₂).2.1 (truncJet (le_max_right p₁.1 p₂.1) w)
  rw [← vertPartial_comp_truncJet_eq (le_max_left p₁.1 p₂.1) α I p₁.2.1 p₁.2.2 w,
    ← vertPartial_comp_truncJet_eq (le_max_right p₁.1 p₂.1) α I p₂.2.1 p₂.2.2 w]
  simp only [repVertPartial_eval]
  by_cases hI : ∑ i, I i ≤ k
  · rw [dite_eq_left hI, dite_eq_left hI]
    exact congrArg (fun φ ↦ fderiv ℝ φ w (vertDir α ⟨I, hI⟩)) hfun
  · rw [dite_eq_right hI, dite_eq_right hI]

private noncomputable def vertPartialFun {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    JetSmoothRing m q → JetSmoothRing m q :=
  Quotient.lift (fun p ↦ Quotient.mk _ (repVertPartial α I p))
    fun _ _ h ↦ Quotient.sound (repVertPartial_wellDef α I h)

private theorem vertPartialFun_ofJetFun_of_le {m q k : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) (hI : ∑ i, I i ≤ k) :
    vertPartialFun α I (ofJetFun f hf) =
      ofJetFun (fun w ↦ fderiv ℝ f w (vertDir α ⟨I, hI⟩))
        ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) :=
  Quotient.sound ⟨k, le_rfl, le_rfl, fun w ↦ by
    change (repVertPartial α I ⟨k, ⟨f, hf⟩⟩).2.1 w = fderiv ℝ f w (vertDir α ⟨I, hI⟩)
    rw [repVertPartial_eval, dite_eq_left hI]⟩

private theorem vertPartialFun_ofJetFun_of_lt {m q k : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) (hI : k < ∑ i, I i) :
    vertPartialFun α I (ofJetFun f hf) = 0 :=
  Quotient.sound ⟨k, le_rfl, Nat.zero_le k, fun w ↦ by
    change (repVertPartial α I ⟨k, ⟨f, hf⟩⟩).2.1 w = 0
    rw [repVertPartial_eval, dite_eq_right (not_le.mpr hI)]⟩

private theorem vertPartialFun_add {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (a b : JetSmoothRing m q) :
    vertPartialFun α I (a + b) = vertPartialFun α I a + vertPartialFun α I b := by
  induction a, b using JetSmoothRing.induction_on₂ with
  | h k F₁ F₂ hF₁ hF₂ =>
  rw [← ofJetFun_add F₁ F₂ hF₁ hF₂]
  by_cases hI : ∑ i, I i ≤ k
  · rw [vertPartialFun_ofJetFun_of_le α I _ (hF₁.add hF₂) hI,
      vertPartialFun_ofJetFun_of_le α I F₁ hF₁ hI, vertPartialFun_ofJetFun_of_le α I F₂ hF₂ hI,
      ← ofJetFun_add]
    refine ofJetFun_congr _ _ (funext fun w ↦ ?_)
    rw [fderiv_fun_add ((hF₁.differentiable (by simp)).differentiableAt)
      ((hF₂.differentiable (by simp)).differentiableAt), add_apply]
  · rw [vertPartialFun_ofJetFun_of_lt α I _ (hF₁.add hF₂) (not_le.mp hI),
      vertPartialFun_ofJetFun_of_lt α I F₁ hF₁ (not_le.mp hI),
      vertPartialFun_ofJetFun_of_lt α I F₂ hF₂ (not_le.mp hI), add_zero]

private theorem vertPartialFun_smul {m q : ℕ} (α : Fin q) (I : MultiIndex m) (c : ℝ)
    (a : JetSmoothRing m q) :
    vertPartialFun α I (c • a) = c • vertPartialFun α I a := by
  induction a using JetSmoothRing.induction_on with
  | h k f hf =>
  rw [← ofJetFun_smul c f hf]
  by_cases hI : ∑ i, I i ≤ k
  · rw [vertPartialFun_ofJetFun_of_le α I _ (contDiff_const.mul hf) hI,
      vertPartialFun_ofJetFun_of_le α I f hf hI, ← ofJetFun_smul]
    refine ofJetFun_congr _ _ (funext fun w ↦ ?_)
    rw [fderiv_const_mul ((hf.differentiable (by simp)).differentiableAt), smul_apply, smul_eq_mul]
  · rw [vertPartialFun_ofJetFun_of_lt α I _ (contDiff_const.mul hf) (not_le.mp hI),
      vertPartialFun_ofJetFun_of_lt α I f hf (not_le.mp hI), smul_zero]

/-- Vertical partial derivative operator $\partial / \partial u^\alpha_I$ on
`JetSmoothRing m q`. -/
noncomputable def vertPartial {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    JetSmoothRing m q →ₗ[ℝ] JetSmoothRing m q where
  toFun := vertPartialFun α I
  map_add' := vertPartialFun_add α I
  map_smul' := vertPartialFun_smul α I

/-- `vertPartial α I` annihilates `0`. -/
@[simp] theorem vertPartial_zero {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    vertPartial α I (0 : JetSmoothRing m q) = 0 :=
  LinearMap.map_zero (vertPartial α I)

/-- `vertPartial α I` preserves addition. -/
theorem vertPartial_add {m q : ℕ} (α : Fin q) (I : MultiIndex m) (a b : JetSmoothRing m q) :
    vertPartial α I (a + b) = vertPartial α I a + vertPartial α I b :=
  LinearMap.map_add (vertPartial α I) a b

/-- `vertPartial α I` preserves scalar multiplication. -/
theorem vertPartial_smul {m q : ℕ} (α : Fin q) (I : MultiIndex m) (c : ℝ)
    (a : JetSmoothRing m q) :
    vertPartial α I (c • a) = c • vertPartial α I a :=
  LinearMap.map_smul (vertPartial α I) c a

/-- Evaluation of `vertPartial α I` on `ofJetFun f hf` when `∑ i, I i ≤ k`. -/
theorem vertPartial_ofJetFun_of_le {m q k : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) (hI : ∑ i, I i ≤ k) :
    vertPartial α I (ofJetFun f hf) =
      ofJetFun (fun w ↦ fderiv ℝ f w (vertDir α ⟨I, hI⟩))
        ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) :=
  vertPartialFun_ofJetFun_of_le α I f hf hI

/-- Evaluation of `vertPartial α I` on `ofJetFun f hf` when `k < ∑ i, I i`. -/
theorem vertPartial_ofJetFun_of_lt {m q k : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetPoint m q k → ℝ) (hf : ContDiff ℝ ∞ f) (hI : k < ∑ i, I i) :
    vertPartial α I (ofJetFun f hf) = 0 :=
  vertPartialFun_ofJetFun_of_lt α I f hf hI

/-- `vertPartial α I` annihilates `1`. -/
@[simp] theorem vertPartial_one {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    vertPartial α I (1 : JetSmoothRing m q) = 0 := by
  have h1 : (1 : JetSmoothRing m q) =
      ofJetFun (fun _ : JetPoint m q 0 ↦ (1 : ℝ)) contDiff_const := ofJetFun_one.symm
  rw [h1]
  by_cases hI : ∑ i, I i ≤ 0
  · rw [vertPartial_ofJetFun_of_le α I _ contDiff_const hI]
    exact (ofJetFun_congr _ contDiff_const (funext fun _ ↦ by simp; rfl)).trans ofJetFun_zero
  · exact vertPartial_ofJetFun_of_lt α I _ contDiff_const (not_le.mp hI)

/-- Leibniz product rule for `vertPartial α I`. -/
theorem vertPartial_mul {m q : ℕ} (α : Fin q) (I : MultiIndex m) (a b : JetSmoothRing m q) :
    vertPartial α I (a * b) = vertPartial α I a * b + a * vertPartial α I b := by
  induction a, b using JetSmoothRing.induction_on₂ with
  | h k F₁ F₂ hF₁ hF₂ =>
  rw [← ofJetFun_mul F₁ F₂ hF₁ hF₂]
  by_cases hI : ∑ i, I i ≤ k
  · rw [vertPartial_ofJetFun_of_le α I _ (hF₁.mul hF₂) hI,
      vertPartial_ofJetFun_of_le α I F₁ hF₁ hI, vertPartial_ofJetFun_of_le α I F₂ hF₂ hI]
    have hfun : (fun w ↦ fderiv ℝ (fun z ↦ F₁ z * F₂ z) w (vertDir α ⟨I, hI⟩)) =
        fun w ↦ fderiv ℝ F₁ w (vertDir α ⟨I, hI⟩) * F₂ w +
          F₁ w * fderiv ℝ F₂ w (vertDir α ⟨I, hI⟩) := funext fun w ↦ by
      rw [fderiv_fun_mul ((hF₁.differentiable (by simp)).differentiableAt)
        ((hF₂.differentiable (by simp)).differentiableAt)]
      change F₁ w • fderiv ℝ F₂ w _ + F₂ w • fderiv ℝ F₁ w _ = _
      simp only [smul_eq_mul]; ring
    have hcd1 : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ F₁ w (vertDir α ⟨I, hI⟩)) :=
      (hF₁.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ F₂ w (vertDir α ⟨I, hI⟩)) :=
      (hF₂.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [ofJetFun_congr _ ((hcd1.mul hF₂).add (hF₁.mul hcd2)) hfun,
      ofJetFun_add _ _ (hcd1.mul hF₂) (hF₁.mul hcd2),
      ofJetFun_mul _ F₂ hcd1 hF₂, ofJetFun_mul F₁ _ hF₁ hcd2]
  · rw [vertPartial_ofJetFun_of_lt α I _ (hF₁.mul hF₂) (not_le.mp hI),
      vertPartial_ofJetFun_of_lt α I F₁ hF₁ (not_le.mp hI),
      vertPartial_ofJetFun_of_lt α I F₂ hF₂ (not_le.mp hI)]; simp

/-- Schwarz commutativity of vertical partial derivatives:
$\partial/\partial u^\alpha_I (\partial/\partial u^\beta_J a) =
\partial/\partial u^\beta_J (\partial/\partial u^\alpha_I a)$. -/
theorem vertPartial_comm {m q : ℕ} (α β : Fin q) (I J : MultiIndex m)
    (a : JetSmoothRing m q) :
    vertPartial α I (vertPartial β J a) = vertPartial β J (vertPartial α I a) := by
  induction a using JetSmoothRing.induction_on with
  | h k f hf =>
  by_cases hI : ∑ i, I i ≤ k
  · by_cases hJ : ∑ i, J i ≤ k
    · rw [vertPartial_ofJetFun_of_le β J f hf hJ, vertPartial_ofJetFun_of_le α I f hf hI,
        vertPartial_ofJetFun_of_le α I _ _ hI, vertPartial_ofJetFun_of_le β J _ _ hJ]
      refine ofJetFun_congr _ _ (funext fun w ↦ ?_)
      have hdir (u v : JetPoint m q k) :
          fderiv ℝ (fun z ↦ fderiv ℝ f z u) w v = fderiv ℝ (fderiv ℝ f) w v u := by
        have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
          ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
        have hd := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const u w)
        simpa using congrArg (fun L : JetPoint m q k →L[ℝ] ℝ ↦ L v) hd.fderiv
      rw [hdir, hdir]
      exact (hf.contDiffAt.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp) _ _
    · rw [vertPartial_ofJetFun_of_lt β J f hf (not_le.mp hJ), vertPartial_zero,
        vertPartial_ofJetFun_of_le α I f hf hI,
        vertPartial_ofJetFun_of_lt β J _ _ (not_le.mp hJ)]
  · by_cases hJ : ∑ i, J i ≤ k
    · rw [vertPartial_ofJetFun_of_le β J f hf hJ,
        vertPartial_ofJetFun_of_lt α I _ _ (not_le.mp hI),
        vertPartial_ofJetFun_of_lt α I f hf (not_le.mp hI), vertPartial_zero]
    · rw [vertPartial_ofJetFun_of_lt β J f hf (not_le.mp hJ), vertPartial_zero,
        vertPartial_ofJetFun_of_lt α I f hf (not_le.mp hI), vertPartial_zero]

/-- `vertPartial α I` annihilates every base coordinate `baseCoord i`. -/
@[simp] theorem vertPartial_baseCoord {m q : ℕ} (α : Fin q) (I : MultiIndex m) (i : Fin m) :
    vertPartial α I (baseCoord (m := m) (q := q) i) = 0 := by
  rw [baseCoord_def]
  by_cases hI : ∑ l, I l ≤ 0
  · rw [vertPartial_ofJetFun_of_le α I _ _ hI]
    let L : JetPoint m q 0 →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) _)
    have hfun : (fun w ↦ fderiv ℝ (fun z : JetPoint m q 0 ↦ z.1 i) w (vertDir α ⟨I, hI⟩)) = 0 :=
      funext fun w ↦ by
        change fderiv ℝ L w (vertDir α ⟨I, hI⟩) = 0
        rw [L.fderiv]; simp [L, vertDir_fst]
    exact (ofJetFun_congr _ contDiff_const hfun).trans ofJetFun_zero
  · exact vertPartial_ofJetFun_of_lt α I _ _ (not_le.mp hI)

/-- Kronecker-delta evaluation of `vertPartial α I` on a jet coordinate `jetCoord β J`:
$\frac{\partial}{\partial u^\alpha_I}(u^\beta_J) = \delta_{\alpha\beta}\,\delta_{IJ}$. -/
@[simp] theorem vertPartial_jetCoord {m q : ℕ} (α β : Fin q) (I J : MultiIndex m) :
    vertPartial α I (jetCoord (m := m) (q := q) β J) = if β = α ∧ J = I then 1 else 0 := by
  rw [jetCoord_def]
  by_cases hI : ∑ l, I l ≤ MultiIndex.degree J
  · rw [vertPartial_ofJetFun_of_le α I _ _ hI]
    have hfun : (fun w ↦ fderiv ℝ (fun z : JetPoint m q (MultiIndex.degree J) ↦
        z.2 ⟨J, (MultiIndex.degree_def J).ge⟩ β) w (vertDir α ⟨I, hI⟩)) =
        fun _ ↦ if β = α ∧ J = I then (1 : ℝ) else 0 := funext fun w ↦ by
      change fderiv ℝ (jetCoordCLM ⟨J, (MultiIndex.degree_def J).ge⟩ β) w (vertDir α ⟨I, hI⟩) = _
      rw [(jetCoordCLM ⟨J, (MultiIndex.degree_def J).ge⟩ β).fderiv, jetCoordCLM_apply]
      by_cases hJI : J = I
      · subst hJI
        have hpair : (⟨J, (MultiIndex.degree_def J).ge⟩ : JetMultiIndex m (MultiIndex.degree J)) =
            ⟨J, hI⟩ := rfl
        rw [hpair, vertDir_snd_self]; simp
      · have hpair : (⟨J, (MultiIndex.degree_def J).ge⟩ : JetMultiIndex m (MultiIndex.degree J)) ≠
            ⟨I, hI⟩ := fun h ↦ hJI (congrArg JetMultiIndex.val h)
        rw [vertDir_snd_of_ne α hpair]; simp [hJI]
    by_cases hcond : β = α ∧ J = I
    · simp only [hcond] at hfun ⊢
      exact (ofJetFun_congr _ contDiff_const hfun).trans ofJetFun_one
    · simp only [hcond, ↓reduceIte] at hfun ⊢
      exact (ofJetFun_congr _ contDiff_const hfun).trans ofJetFun_zero
  · rw [not_le] at hI
    have hne : ¬ (β = α ∧ J = I) := by
      rintro ⟨_, rfl⟩; rw [MultiIndex.degree_def] at hI; omega
    simp only [hne, ↓reduceIte]
    exact vertPartial_ofJetFun_of_lt α I _ _ hI

/-- Every element of `JetSmoothRing m q` depends on only finitely many jet coordinates. -/
theorem exists_finset_vertPartial_eq_zero {m q : ℕ} (a : JetSmoothRing m q) :
    ∃ S : Finset (Fin q × MultiIndex m), ∀ p ∉ S, vertPartial p.1 p.2 a = 0 := by
  induction a using JetSmoothRing.induction_on with
  | h k f hf =>
  refine ⟨(Finset.univ : Finset (Fin q × JetMultiIndex m k)).image fun p ↦ (p.1, p.2.1), ?_⟩
  rintro ⟨α, I⟩ hp
  have hlt : k < ∑ i, I i := by
    by_contra hle; rw [not_lt] at hle
    exact hp (Finset.mem_image.mpr ⟨(α, ⟨I, hle⟩), Finset.mem_univ _, rfl⟩)
  exact vertPartial_ofJetFun_of_lt α I f hf hlt

private theorem fderiv_totalDeriv_apply {m q k : ℕ} (j : Fin m) {f : JetPoint m q k → ℝ}
    (hf : ContDiff ℝ ∞ f) (w v : JetPoint m q (k + 1)) :
    fderiv ℝ (totalDeriv j f) w v =
      fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
          (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) v) +
        fderiv ℝ f (truncJet (Nat.le_succ k) w) (0, jetShift j v) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w) :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
  have h1 : HasFDerivAt (fun y : JetPoint m q (k + 1) ↦
      fderiv ℝ f (truncJet (Nat.le_succ k) y))
      ((fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)).comp (truncJet (Nat.le_succ k))) w :=
    hdf.hasFDerivAt.comp w (truncJet (Nat.le_succ k)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : JetPoint m q (k + 1) ↦
      ((Pi.single j 1 : Fin m → ℝ), jetShift j y))
      ((0 : JetPoint m q (k + 1) →L[ℝ] (Fin m → ℝ)).prod (jetShift j)) w :=
    (hasFDerivAt_const (Pi.single j 1 : Fin m → ℝ) w).prodMk (jetShift j).hasFDerivAt
  have htot := h1.clm_apply h2
  change fderiv ℝ (fun y ↦ fderiv ℝ f (truncJet (Nat.le_succ k) y)
    ((Pi.single j 1 : Fin m → ℝ), jetShift j y)) w v = _
  rw [htot.fderiv]
  change (fderiv ℝ f (truncJet (Nat.le_succ k) w)) (0, jetShift j v) +
      ((fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)) (truncJet (Nat.le_succ k) v))
        (Pi.single j 1, jetShift j w) = _
  have hsymm : fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
      (truncJet (Nat.le_succ k) v) (Pi.single j 1, jetShift j w) =
      fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
        (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) v) :=
    (hf.contDiffAt.of_le (m := 2) (by simp)).isSymmSndFDerivAt (by simp) _ _
  rw [hsymm, add_comm]

private theorem totalDeriv_fderiv_constDir {m q k : ℕ} (j : Fin m) {f : JetPoint m q k → ℝ}
    (hf : ContDiff ℝ ∞ f) (u : JetPoint m q k) (w : JetPoint m q (k + 1)) :
    totalDeriv j (fun z ↦ fderiv ℝ f z u) w =
      fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w) (Pi.single j 1, jetShift j w) u := by
  have hd : HasFDerivAt (fun z : JetPoint m q k ↦ fderiv ℝ f z u)
      ((fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)).flip u)
      (truncJet (Nat.le_succ k) w) := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w) :=
      ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
    simpa using hdf.hasFDerivAt.clm_apply (hasFDerivAt_const u (truncJet (Nat.le_succ k) w))
  rw [totalDeriv_def, hd.fderiv, ContinuousLinearMap.flip_apply]

private theorem jetShift_vertDir_of_pos {m q k : ℕ} (j : Fin m) (α : Fin q)
    (I : MultiIndex m) (hI1 : ∑ l, I l ≤ k + 1) (hj : 0 < I j) :
    ((0 : Fin m → ℝ), jetShift j (vertDir α ⟨I, hI1⟩)) =
      vertDir α ((⟨I, hI1⟩ : JetMultiIndex m (k + 1)).peelSingle j hj) := by
  let J₀ : JetMultiIndex m k := (⟨I, hI1⟩ : JetMultiIndex m (k + 1)).peelSingle j hj
  change ((0 : Fin m → ℝ), jetShift j (vertDir α ⟨I, hI1⟩)) = vertDir α J₀
  ext
  · rfl
  · rename_i J β; dsimp only; rw [jetShift_apply]
    by_cases hJ : J = J₀
    · subst hJ
      have hadd : J₀.addSingle j = ⟨I, hI1⟩ := JetMultiIndex.addSingle_peelSingle ⟨I, hI1⟩ j hj
      rw [hadd, vertDir_snd_self, vertDir_snd_self]
    · have hadd : J.addSingle j ≠ ⟨I, hI1⟩ := fun h ↦ hJ (JetMultiIndex.ext fun l ↦ by
        have hpeel : J₀.addSingle j = ⟨I, hI1⟩ :=
          JetMultiIndex.addSingle_peelSingle ⟨I, hI1⟩ j hj
        have hl := congrArg (fun K : JetMultiIndex m (k + 1) ↦ K l) (h.trans hpeel.symm)
        simp only [JetMultiIndex.coe_addSingle, Pi.add_apply] at hl; omega)
      rw [vertDir_snd_of_ne α hadd, vertDir_snd_of_ne α hJ]

private theorem jetShift_vertDir_of_eq_zero {m q k : ℕ} (j : Fin m) (α : Fin q)
    (I : MultiIndex m) (hI1 : ∑ l, I l ≤ k + 1) (hj : I j = 0) :
    ((0 : Fin m → ℝ), jetShift j (vertDir α ⟨I, hI1⟩)) = (0 : JetPoint m q k) := by
  ext
  · rfl
  · rename_i J β; dsimp only; rw [jetShift_apply, Prod.snd_zero, Pi.zero_apply, Pi.zero_apply]
    have hadd : J.addSingle j ≠ ⟨I, hI1⟩ := fun h ↦ by
      have hlj := congrArg (fun K : JetMultiIndex m (k + 1) ↦ K j) h; simp [hj] at hlj
    exact vertDir_snd_of_ne α hadd β

private theorem sum_sub_single_add_one {m : ℕ} (I : MultiIndex m) (j : Fin m) (hj : 0 < I j) :
    ∑ l, (I - Pi.single j 1 : MultiIndex m) l + 1 = ∑ l, I l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have her : ∑ l ∈ Finset.univ.erase j, (I - Pi.single j 1 : MultiIndex m) l =
      ∑ l ∈ Finset.univ.erase j, I l :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
  rw [her, add_right_comm]; simp only [Pi.sub_apply, Pi.single_apply, ↓reduceIte]; omega

/-- **Fundamental commutation relation** between vertical partial derivatives and total
derivatives: $[\partial / \partial u^\alpha_I, D_j] = \mathbf{1}_{I_j > 0} \,
\partial / \partial u^\alpha_{I - e_j}$. -/
theorem vertPartial_totalDeriv {m q : ℕ} (α : Fin q) (I : MultiIndex m) (j : Fin m)
    (a : JetSmoothRing m q) :
    vertPartial α I (totalDerivOp j a) =
      totalDerivOp j (vertPartial α I a) +
        if 0 < I j then vertPartial α (I - Pi.single j 1) a else 0 := by
  induction a using JetSmoothRing.induction_on with
  | h k f hf =>
  rw [totalDerivOp_ofJetFun]
  by_cases hI1 : ∑ l, I l ≤ k + 1
  · rw [vertPartial_ofJetFun_of_le α I _ (contDiff_totalDeriv j hf) hI1]
    have hsplit : (fun w : JetPoint m q (k + 1) ↦
        fderiv ℝ (totalDeriv j f) w (vertDir α ⟨I, hI1⟩)) =
        fun w : JetPoint m q (k + 1) ↦
          fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
              (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) (vertDir α ⟨I, hI1⟩)) +
            fderiv ℝ f (truncJet (Nat.le_succ k) w)
              (0, jetShift j (vertDir α ⟨I, hI1⟩)) := funext fun w ↦
      fderiv_totalDeriv_apply j hf w (vertDir α ⟨I, hI1⟩)
    have hf2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have hcd1 : ContDiff ℝ ∞ (fun w : JetPoint m q (k + 1) ↦
        fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
          (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) (vertDir α ⟨I, hI1⟩))) :=
      ((hf2.comp (truncJet (Nat.le_succ k)).contDiff).clm_apply
        (contDiff_const.prodMk (jetShift j).contDiff)).clm_apply contDiff_const
    have hcd2 : ContDiff ℝ ∞ (fun w : JetPoint m q (k + 1) ↦
        fderiv ℝ f (truncJet (Nat.le_succ k) w) (0, jetShift j (vertDir α ⟨I, hI1⟩))) :=
      ((hf.fderiv_right (m := ∞) (by simp)).comp (truncJet (Nat.le_succ k)).contDiff).clm_apply
        contDiff_const
    rw [ofJetFun_congr _ (hcd1.add hcd2) hsplit, ofJetFun_add _ _ hcd1 hcd2]
    congr 1
    · by_cases hIk : ∑ l, I l ≤ k
      · rw [vertPartial_ofJetFun_of_le α I f hf hIk, totalDerivOp_ofJetFun]
        have hfun1 : (fun w : JetPoint m q (k + 1) ↦
            fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
              (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) (vertDir α ⟨I, hI1⟩))) =
            totalDeriv j (fun z ↦ fderiv ℝ f z (vertDir α ⟨I, hIk⟩)) :=
          funext fun w ↦ by
            rw [truncJet_vertDir_of_le (Nat.le_succ k) α I hIk hI1,
              ← totalDeriv_fderiv_constDir j hf _ w]
        exact ofJetFun_congr hcd1
          (contDiff_totalDeriv j ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
          hfun1
      · rw [not_le] at hIk
        rw [vertPartial_ofJetFun_of_lt α I f hf hIk, totalDerivOp_zero]
        have hfun1 : (fun w : JetPoint m q (k + 1) ↦
            fderiv ℝ (fderiv ℝ f) (truncJet (Nat.le_succ k) w)
              (Pi.single j 1, jetShift j w) (truncJet (Nat.le_succ k) (vertDir α ⟨I, hI1⟩))) =
            fun _ ↦ (0 : ℝ) := funext fun w ↦ by
          rw [truncJet_vertDir_of_lt (Nat.le_succ k) α I hIk hI1, map_zero]
        exact (ofJetFun_congr hcd1 contDiff_const hfun1).trans ofJetFun_zero
    · by_cases hj : 0 < I j
      · simp only [hj, ↓reduceIte]
        have hsub_le : ∑ l, (I - Pi.single j 1 : MultiIndex m) l ≤ k := by
          have := sum_sub_single_add_one I j hj; omega
        rw [vertPartial_ofJetFun_of_le α (I - Pi.single j 1) f hf hsub_le,
          ← ofJetFun_truncJet (Nat.le_succ k)]
        have hfun2 : (fun w : JetPoint m q (k + 1) ↦
            fderiv ℝ f (truncJet (Nat.le_succ k) w) (0, jetShift j (vertDir α ⟨I, hI1⟩))) =
            fun w : JetPoint m q (k + 1) ↦
              fderiv ℝ f (truncJet (Nat.le_succ k) w)
                (vertDir α ⟨I - Pi.single j 1, hsub_le⟩) := funext fun w ↦ by
          rw [jetShift_vertDir_of_pos j α I hI1 hj]
          have hpeel : (⟨I, hI1⟩ : JetMultiIndex m (k + 1)).peelSingle j hj =
              ⟨I - Pi.single j 1, hsub_le⟩ := JetMultiIndex.ext fun l ↦ by
            have hadd := congrArg (fun K : JetMultiIndex m (k + 1) ↦ K l)
              (JetMultiIndex.addSingle_peelSingle ⟨I, hI1⟩ j hj)
            simp only [JetMultiIndex.coe_addSingle, Pi.add_apply] at hadd
            simp only [Pi.sub_apply]; omega
          rw [hpeel]
        exact ofJetFun_congr hcd2 _ hfun2
      · simp only [hj, ↓reduceIte]
        have h0 := jetShift_vertDir_of_eq_zero j α I hI1 (Nat.eq_zero_of_not_pos hj)
        have hfun2 : (fun w : JetPoint m q (k + 1) ↦
            fderiv ℝ f (truncJet (Nat.le_succ k) w) (0, jetShift j (vertDir α ⟨I, hI1⟩))) =
            fun _ ↦ (0 : ℝ) := funext fun w ↦ by rw [h0, map_zero]
        exact (ofJetFun_congr hcd2 contDiff_const hfun2).trans ofJetFun_zero
  · rw [not_le] at hI1
    rw [vertPartial_ofJetFun_of_lt α I _ (contDiff_totalDeriv j hf) hI1,
      vertPartial_ofJetFun_of_lt α I f hf (lt_trans (Nat.lt_succ_self k) hI1),
      totalDerivOp_zero, zero_add]
    split_ifs with hj
    · have hsub_lt : k < ∑ l, (I - Pi.single j 1 : MultiIndex m) l := by
        have := sum_sub_single_add_one I j hj; omega
      exact (vertPartial_ofJetFun_of_lt α (I - Pi.single j 1) f hf hsub_lt).symm
    · rfl

private theorem higherEuler_sum_congr {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetSmoothRing m q) {S₁ S₂ : Finset (Fin q × MultiIndex m)}
    (hS₁ : ∀ p ∉ S₁, vertPartial p.1 p.2 f = 0)
    (hS₂ : ∀ p ∉ S₂, vertPartial p.1 p.2 f = 0) :
    ∑ J ∈ (S₁.image Prod.snd).filter (fun J ↦ I ≤ J),
      (∏ i : Fin m, Nat.choose (J i) (I i)) •
        signedIteratedTotalDeriv (J - I) (vertPartial α J f) =
    ∑ J ∈ (S₂.image Prod.snd).filter (fun J ↦ I ≤ J),
      (∏ i : Fin m, Nat.choose (J i) (I i)) •
        signedIteratedTotalDeriv (J - I) (vertPartial α J f) := by
  classical
  have hsub (S : Finset (Fin q × MultiIndex m))
      (hS : ∀ p ∉ S, vertPartial p.1 p.2 f = 0) (hinc : S ⊆ S₁ ∪ S₂) :
      ∑ J ∈ (S.image Prod.snd).filter (fun J ↦ I ≤ J),
        (∏ i : Fin m, Nat.choose (J i) (I i)) •
          signedIteratedTotalDeriv (J - I) (vertPartial α J f) =
      ∑ J ∈ ((S₁ ∪ S₂).image Prod.snd).filter (fun J ↦ I ≤ J),
        (∏ i : Fin m, Nat.choose (J i) (I i)) •
          signedIteratedTotalDeriv (J - I) (vertPartial α J f) := by
    refine Finset.sum_subset (fun J hJ ↦ ?_) (fun J hJ12 hnot ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_image] at hJ ⊢
      rcases hJ with ⟨⟨p, hp, rfl⟩, hIJ⟩; exact ⟨⟨p, hinc hp, rfl⟩, hIJ⟩
    · have hp : (α, J) ∉ S := fun hpS ↦ hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(α, J), hpS, rfl⟩, (Finset.mem_filter.mp hJ12).2⟩)
      rw [hS (α, J) hp, signedIteratedTotalDeriv_zero_apply, smul_zero]
  rw [hsub S₁ hS₁ Finset.subset_union_left, hsub S₂ hS₂ Finset.subset_union_right]

/-- Higher Euler operator $E_\alpha^I = \sum_{J \ge I} \binom{J}{I} (-D)^{J-I}
\frac{\partial}{\partial u^\alpha_J}$ on `JetSmoothRing m q`. -/
noncomputable def higherEuler {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetSmoothRing m q) : JetSmoothRing m q := by
  classical
  let S := Classical.choose (exists_finset_vertPartial_eq_zero f)
  exact ∑ J ∈ (S.image Prod.snd).filter (fun J ↦ I ≤ J),
    (∏ i : Fin m, Nat.choose (J i) (I i)) •
      signedIteratedTotalDeriv (J - I) (vertPartial α J f)

/-- Evaluation of `higherEuler α I f` using any finite set `S` containing the jet support of `f`. -/
theorem higherEuler_eq_sum_of_support {m q : ℕ} (α : Fin q) (I : MultiIndex m)
    (f : JetSmoothRing m q) (S : Finset (Fin q × MultiIndex m))
    (hS : ∀ p ∉ S, vertPartial p.1 p.2 f = 0) :
    higherEuler α I f =
      ∑ J ∈ (S.image Prod.snd).filter (fun J ↦ I ≤ J),
        (∏ i : Fin m, Nat.choose (J i) (I i)) •
          signedIteratedTotalDeriv (J - I) (vertPartial α J f) := by
  classical
  simpa only [higherEuler] using
    higherEuler_sum_congr α I f (Classical.choose_spec (exists_finset_vertPartial_eq_zero f)) hS

/-- `higherEuler α I` annihilates `0`. -/
@[simp] theorem higherEuler_zero {m q : ℕ} (α : Fin q) (I : MultiIndex m) :
    higherEuler α I (0 : JetSmoothRing m q) = 0 := by
  rw [higherEuler_eq_sum_of_support α I 0 ∅ fun p _ ↦ vertPartial_zero p.1 p.2]; simp

/-- Additivity of `higherEuler α I`. -/
theorem higherEuler_add {m q : ℕ} (α : Fin q) (I : MultiIndex m) (f g : JetSmoothRing m q) :
    higherEuler α I (f + g) = higherEuler α I f + higherEuler α I g := by
  classical
  rcases exists_finset_vertPartial_eq_zero f with ⟨Sf, hSf⟩
  rcases exists_finset_vertPartial_eq_zero g with ⟨Sg, hSg⟩
  have hSfg : ∀ p ∉ Sf ∪ Sg, vertPartial p.1 p.2 (f + g) = 0 := fun p hp ↦ by
    rw [vertPartial_add, hSf p fun h ↦ hp (Finset.mem_union_left _ h),
      hSg p fun h ↦ hp (Finset.mem_union_right _ h), add_zero]
  rw [higherEuler_eq_sum_of_support α I (f + g) (Sf ∪ Sg) hSfg,
    higherEuler_eq_sum_of_support α I f (Sf ∪ Sg) fun p hp ↦
      hSf p fun h ↦ hp (Finset.mem_union_left _ h),
    higherEuler_eq_sum_of_support α I g (Sf ∪ Sg) fun p hp ↦
      hSg p fun h ↦ hp (Finset.mem_union_right _ h), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [vertPartial_add, LinearMap.map_add, smul_add]

/-- Scalar linearity of `higherEuler α I`. -/
theorem higherEuler_smul {m q : ℕ} (α : Fin q) (I : MultiIndex m) (c : ℝ)
    (f : JetSmoothRing m q) : higherEuler α I (c • f) = c • higherEuler α I f := by
  rcases exists_finset_vertPartial_eq_zero f with ⟨Sf, hSf⟩
  have hScf : ∀ p ∉ Sf, vertPartial p.1 p.2 (c • f) = 0 := fun p hp ↦ by
    rw [vertPartial_smul, hSf p hp, smul_zero]
  rw [higherEuler_eq_sum_of_support α I (c • f) Sf hScf,
    higherEuler_eq_sum_of_support α I f Sf hSf, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [vertPartial_smul, LinearMap.map_smul, smul_comm]

/-- `higherEuler α I` annihilates base coordinates `baseCoord i`. -/
@[simp] theorem higherEuler_baseCoord {m q : ℕ} (α : Fin q) (I : MultiIndex m) (i : Fin m) :
    higherEuler α I (baseCoord (m := m) (q := q) i) = 0 := by
  rw [higherEuler_eq_sum_of_support α I _ ∅ (fun p _ ↦ vertPartial_baseCoord p.1 p.2 i)]; simp

/-- Evaluation of `higherEuler α I` on a jet coordinate `jetCoord β J`. -/
@[simp] theorem higherEuler_jetCoord {m q : ℕ} (α β : Fin q) (I J : MultiIndex m) :
    higherEuler α I (jetCoord (m := m) (q := q) β J) = if β = α ∧ J = I then 1 else 0 := by
  classical
  rw [higherEuler_eq_sum_of_support α I _ {(β, J)} fun p hp ↦ by
    rw [Finset.mem_singleton] at hp; rw [vertPartial_jetCoord, ite_eq_right_iff]
    rintro ⟨h1, h2⟩; exact absurd (Prod.ext h1.symm h2.symm) hp]
  simp only [Finset.image_singleton]
  by_cases hIJ : I ≤ J
  · have hfilt : ({J} : Finset (MultiIndex m)).filter (fun K ↦ I ≤ K) = {J} :=
      Finset.filter_true_of_mem fun K hK ↦ by rw [Finset.mem_singleton.mp hK]; exact hIJ
    rw [hfilt, Finset.sum_singleton, vertPartial_jetCoord]
    by_cases hba : β = α
    · by_cases hJI : J = I
      · subst hba; subst hJI
        have hsub : J - J = 0 := funext fun i ↦ Nat.sub_self (J i)
        simp [hsub]
      · subst hba
        have hne : J - I ≠ 0 := fun h0 ↦ hJI (le_antisymm
          (fun i ↦ Nat.le_of_sub_eq_zero (congrFun h0 i)) hIJ)
        simp only [hJI, and_false, ↓reduceIte, and_self, signedIteratedTotalDeriv_apply,
          iteratedTotalDeriv_one_of_ne_zero hne, smul_zero]
    · simp only [hba, false_and, ↓reduceIte, signedIteratedTotalDeriv_zero_apply, smul_zero]
  · have hfilt : ({J} : Finset (MultiIndex m)).filter (fun K ↦ I ≤ K) = ∅ :=
      Finset.filter_false_of_mem fun K hK ↦ by rw [Finset.mem_singleton.mp hK]; exact hIJ
    rw [hfilt, Finset.sum_empty]
    have hneq : ¬ (β = α ∧ J = I) := by rintro ⟨_, rfl⟩; exact hIJ le_rfl
    simp [hneq]

/-- The Euler–Lagrange operator $E_\alpha^0$ annihilates every total derivative $D_j f$. -/
theorem higherEuler_zero_totalDerivOp {m q : ℕ} (α : Fin q) (j : Fin m)
    (f : JetSmoothRing m q) :
    higherEuler α 0 (totalDerivOp j f) = 0 := by
  classical
  rcases exists_finset_vertPartial_eq_zero f with ⟨Sf, hSf⟩
  let N : ℕ := Sf.sup fun p ↦ MultiIndex.degree p.2
  have hvan : ∀ (β : Fin q) (J : MultiIndex m),
      N < MultiIndex.degree J → vertPartial β J f = 0 := by
    intro β J hJ; refine hSf (β, J) fun hmem ↦ ?_
    have hle : MultiIndex.degree J ≤ N := Finset.le_sup (f := fun p ↦ MultiIndex.degree p.2) hmem
    omega
  let B : Finset (MultiIndex m) := MultiIndex.iicFinset (fun _ : Fin m ↦ N + 1)
  have hB_mem : ∀ J : MultiIndex m, J ∈ B ↔ ∀ i : Fin m, J i ≤ N + 1 := fun J ↦ by
    simp [B, MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff]
  have hdeg_gt_of_not_B : ∀ J : MultiIndex m, J ∉ B → N + 1 < MultiIndex.degree J := by
    intro J hJ; rw [hB_mem, not_forall] at hJ; rcases hJ with ⟨i, hi⟩
    have hle : J i ≤ MultiIndex.degree J := MultiIndex.apply_le_degree J i; omega
  let SB : Finset (Fin q × MultiIndex m) := (Finset.univ : Finset (Fin q)) ×ˢ B
  have hSB_supp : ∀ p ∉ SB, vertPartial p.1 p.2 (totalDerivOp j f) = 0 := by
    rintro ⟨β, J⟩ hp
    have hJB : J ∉ B := fun h ↦ hp (Finset.mem_product.mpr ⟨Finset.mem_univ β, h⟩)
    have hgt := hdeg_gt_of_not_B J hJB
    rw [vertPartial_totalDeriv β J j f, hvan β J (by omega), totalDerivOp_zero, zero_add]
    split_ifs with hj
    · refine hvan β (J - Pi.single j 1) ?_
      have hsub_deg : MultiIndex.degree (J - Pi.single j 1) + 1 = MultiIndex.degree J := by
        have hle : (Pi.single j 1 : MultiIndex m) ≤ J := fun l ↦ by
          by_cases hlj : l = j
          · subst hlj; simp; omega
          · simp [hlj]
        rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]; omega
      omega
    · rfl
  have hImg : (SB.image Prod.snd).filter (fun J ↦ (0 : MultiIndex m) ≤ J) = B := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_image, SB, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨⟨_, hKB, hKJ⟩, _⟩ ↦ hKJ ▸ hKB, fun hJB ↦ ⟨⟨(α, J), hJB, rfl⟩, zero_le⟩⟩
  rw [higherEuler_eq_sum_of_support α 0 (totalDerivOp j f) SB hSB_supp, hImg]
  have hterm : ∀ J ∈ B,
      (∏ i : Fin m, Nat.choose (J i) ((0 : MultiIndex m) i)) •
        signedIteratedTotalDeriv (J - 0) (vertPartial α J (totalDerivOp j f)) =
      signedIteratedTotalDeriv J (totalDerivOp j (vertPartial α J f)) +
        if 0 < J j then
          signedIteratedTotalDeriv J (vertPartial α (J - Pi.single j 1) f)
        else 0 := fun J _ ↦ by
    have hsub0 : J - (0 : MultiIndex m) = J := funext fun i ↦ Nat.sub_zero (J i)
    simp only [Pi.zero_apply, Nat.choose_zero_right, Finset.prod_const_one, one_smul]
    rw [hsub0, vertPartial_totalDeriv α J j f, LinearMap.map_add]; split_ifs with hj <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hsub_add : ∀ J : MultiIndex m, 0 < J j → (J - Pi.single j 1) + Pi.single j 1 = J := by
    intro J hJ; ext l; by_cases hlj : l = j
    · subst hlj; simp; omega
    · simp [hlj]
  have hshift : ∑ J ∈ B.filter (fun J ↦ 0 < J j),
      signedIteratedTotalDeriv J (vertPartial α (J - Pi.single j 1) f) =
      - ∑ K ∈ B, signedIteratedTotalDeriv K (totalDerivOp j (vertPartial α K f)) := by
    have hbij : ∑ J ∈ B.filter (fun J ↦ 0 < J j),
        signedIteratedTotalDeriv J (vertPartial α (J - Pi.single j 1) f) =
        ∑ K ∈ B.filter (fun K ↦ K j ≤ N),
          signedIteratedTotalDeriv (K + Pi.single j 1) (vertPartial α K f) := by
      refine Finset.sum_nbij' (fun J ↦ J - Pi.single j 1) (fun K ↦ K + Pi.single j 1)
        ?_ ?_ ?_ ?_ ?_
      · intro J hJ; rw [Finset.mem_filter, hB_mem] at hJ ⊢
        refine ⟨fun l ↦ ?_, by have := hJ.1 j; have := hJ.2; simp; omega⟩
        by_cases hlj : l = j
        · subst hlj; have := hJ.1 l; simp; omega
        · simpa [hlj] using hJ.1 l
      · intro K hK; rw [Finset.mem_filter, hB_mem] at hK ⊢
        refine ⟨fun l ↦ ?_, by simp⟩
        by_cases hlj : l = j
        · subst hlj; have := hK.2; simp; omega
        · simpa [hlj] using hK.1 l
      · intro J hJ; exact hsub_add J (Finset.mem_filter.mp hJ).2
      · intro K _; ext l; by_cases hlj : l = j <;> simp [hlj]
      · intro J hJ; rw [hsub_add J (Finset.mem_filter.mp hJ).2]
    rw [hbij]
    have hext : ∑ K ∈ B.filter (fun K ↦ K j ≤ N),
        signedIteratedTotalDeriv (K + Pi.single j 1) (vertPartial α K f) =
        ∑ K ∈ B, signedIteratedTotalDeriv (K + Pi.single j 1) (vertPartial α K f) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun K hKB hnot ↦ ?_
      rw [Finset.mem_filter, not_and_or] at hnot
      have hgtN : N < K j := by
        rcases hnot with h1 | h2
        · exact absurd hKB h1
        · omega
      rw [hvan α K (lt_of_lt_of_le hgtN (MultiIndex.apply_le_degree K j)),
        signedIteratedTotalDeriv_zero_apply]
    rw [hext]
    have hneg : ∀ K ∈ B, signedIteratedTotalDeriv (K + Pi.single j 1) (vertPartial α K f) =
        -(signedIteratedTotalDeriv K (totalDerivOp j (vertPartial α K f))) := fun K _ ↦ by
      rw [signedIteratedTotalDeriv_add_single, signedIteratedTotalDeriv_apply,
        signedIteratedTotalDeriv_apply, LinearMap.map_smul, totalDerivOp_iteratedTotalDeriv]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  rw [hshift, add_neg_cancel]

end VertPartialAndEuler

end Manifold
