module

public import PaperLib.Topology.FixedPoint.AcuteAngleZero
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Pseudomonotone and $(S_+)$ Dual Operators and Brézis–Carl–Le–Motreanu Surjectivity

Theory of bounded, coercive, pseudomonotone, $(S_+)$, monotone, and hemicontinuous dual
operators $A : X \to X^*$ on real seminormed and Banach spaces:

1. **Core predicates (`IsBoundedDualOp`, `IsCoerciveDualOp`, `IsPseudomonotone`,
   `IsConditionSPlus`, `IsDualMonotoneOp`, `IsHemicontinuousDualOp`)**: definitions,
   unfolding characterizations, closed-ball boundedness, coercivity radius bounds, and
   invariance under additive dual shifts $A - f$.
2. **Structural criteria and demicontinuity**: Minty's trick showing that bounded monotone
   hemicontinuous operators are pseudomonotone, pseudomonotonicity of norm-continuous $(S_+)$
   operators, stability of condition $(S_+)$ under weak-to-norm continuous perturbations and
   compact operator compositions $x \mapsto L(x) - I^*(N_0(I(x)))$, and sequential
   norm-to-weak-star demicontinuity of bounded pseudomonotone operators.
3. **Brézis–Carl–Le–Motreanu surjectivity theorem**: every bounded, pseudomonotone, coercive
   operator $A : X \to X^*$ on a reflexive real Banach space is surjective (`A u = 0` and
   `A u = f`), proved via Galerkin reduction with Temam's acute-angle zero theorem on
   finite-dimensional subspaces, weak compactness of closed balls, and Eberlein–Šmulian
   separable extraction.
4. **Infinite-dimensional non-vacuity and sharpness witnesses**: concrete nonlinear $(S_+)$
   existence witness with nonzero solution on $\ell^2(\mathbb{N})$ together with sharpness
   counterexamples dropping coercivity or pseudomonotonicity/continuity.

## Main declarations

- **Core predicates & API**: `MonotoneOperator.IsBoundedDualOp` (`_def`, `_iff`,
  `image_closedBall`), `MonotoneOperator.IsCoerciveDualOp` (`_def`, `_iff`,
  `exists_pos_forall_le`), `MonotoneOperator.IsPseudomonotone` (`_def`, `_iff`,
  `isPseudomonotone_iff_of_isBoundedDualOp`), `MonotoneOperator.IsConditionSPlus` (`_def`, `_iff`,
  `isConditionSPlus_iff_of_isBoundedDualOp`), `MonotoneOperator.IsDualMonotoneOp` (`_def`, `_iff`),
  `MonotoneOperator.IsHemicontinuousDualOp` (`_def`, `_iff`, `of_continuous`).
- **Structural & surjectivity theorems**:
  `MonotoneOperator.IsDualMonotoneOp.isPseudomonotone_of_hemicontinuous`,
  `MonotoneOperator.IsPseudomonotone.of_continuous_of_isConditionSPlus`,
  `MonotoneOperator.IsConditionSPlus.sub_of_tendsto_norm`,
  `MonotoneOperator.IsConditionSPlus.sub_of_comp_isCompactOperator`,
  `MonotoneOperator.IsConditionSPlus.isPseudomonotone_sub_of_comp_isCompactOperator`,
  `MonotoneOperator.IsPseudomonotone.tendsto_weakDual_of_tendsto`,
  `MonotoneOperator.exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive`,
  `MonotoneOperator.exists_eq_of_isBoundedDualOp_isPseudomonotone_isCoercive`.
- **Witnesses**: `MonotoneOperator.exists_lpTwo_isConditionSPlus_nonlinear_nonzero_zero`,
  `MonotoneOperator.exists_lpTwo_pseudomonotone_not_coercive_no_zero`,
  `MonotoneOperator.exists_lpTwo_continuous_coercive_not_pseudomonotone_no_zero`,
  `MonotoneOperator.exists_lpTwo_coercive_not_continuous_no_zero`.
-/

@[expose] public section

open Bornology ContinuousLinearMap Filter Metric Set Topology
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Private Helpers for Real `limsup` / `liminf` Perturbations -/

section LiminfLimsupHelpers

private lemma ereal_limsup_coe_eq {a : ℕ → ℝ}
    (hb_above : BddAbove (Set.range a)) (hb_below : BddBelow (Set.range a)) :
    Filter.limsup (fun n ↦ (a n : EReal)) atTop = ((Filter.limsup a atTop : ℝ) : EReal) := by
  have hm : Monotone (fun x : ℝ ↦ (x : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  have hc : Continuous (fun x : ℝ ↦ (x : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
  exact (hm.map_limsup_of_continuousAt a hc.continuousAt
    (_root_.BddAbove.isBoundedUnder_of_range hb_above)
    (_root_.BddBelow.isBoundedUnder_of_range hb_below).isCoboundedUnder_le).symm

private lemma ereal_liminf_coe_eq {a : ℕ → ℝ}
    (hb_above : BddAbove (Set.range a)) (hb_below : BddBelow (Set.range a)) :
    Filter.liminf (fun n ↦ (a n : EReal)) atTop = ((Filter.liminf a atTop : ℝ) : EReal) := by
  have hm : Monotone (fun x : ℝ ↦ (x : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  have hc : Continuous (fun x : ℝ ↦ (x : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
  exact (hm.map_liminf_of_continuousAt a hc.continuousAt
    (_root_.BddAbove.isBoundedUnder_of_range hb_above).isCoboundedUnder_ge
    (_root_.BddBelow.isBoundedUnder_of_range hb_below)).symm

private lemma ereal_limsup_sub_le_zero_of_tendsto_zero (a : ℕ → ℝ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : Filter.limsup (fun n ↦ ((a n - b n : ℝ) : EReal)) atTop ≤ 0) :
    Filter.limsup (fun n ↦ (a n : EReal)) atTop ≤ 0 := by
  have h1 : (fun n ↦ (a n : EReal)) = (fun n ↦ ((a n - b n : ℝ) : EReal) + (b n : EReal)) := by
    ext n; rw [← EReal.coe_add, sub_add_cancel]
  have hb_ereal : Tendsto (fun n ↦ (b n : EReal)) atTop (𝓝 (0 : EReal)) := by
    simpa using EReal.tendsto_coe.mpr hb
  have hb_limsup : Filter.limsup (fun n ↦ (b n : EReal)) atTop = 0 := hb_ereal.limsup_eq
  rw [h1]
  calc Filter.limsup (fun n ↦ ((a n - b n : ℝ) : EReal) + (b n : EReal)) atTop
      ≤ Filter.limsup (fun n ↦ ((a n - b n : ℝ) : EReal)) atTop +
          Filter.limsup (fun n ↦ (b n : EReal)) atTop :=
        EReal.limsup_add_le (Or.inr (by rw [hb_limsup]; exact EReal.zero_ne_top))
          (Or.inr (by rw [hb_limsup]; exact EReal.zero_ne_bot))
    _ ≤ 0 + 0 := add_le_add h (by rw [hb_limsup])
    _ = 0 := add_zero 0

private lemma ereal_liminf_sub_tendsto_const (a : ℕ → ℝ) {b : ℕ → ℝ} {c : ℝ}
    (hb : Tendsto b atTop (𝓝 c)) :
    Filter.liminf (fun n ↦ ((a n - b n : ℝ) : EReal)) atTop =
      Filter.liminf (fun n ↦ (a n : EReal)) atTop + ((-c : ℝ) : EReal) := by
  have hb_neg : Tendsto (fun n ↦ ((-b n : ℝ) : EReal)) atTop (𝓝 ((-c : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hb.neg
  have hb_pos : Tendsto (fun n ↦ (b n : EReal)) atTop (𝓝 (c : EReal)) :=
    EReal.tendsto_coe.mpr hb
  refine le_antisymm ?_ ?_
  · have h1 := EReal.le_liminf_add (f := atTop)
      (u := fun n ↦ ((a n - b n : ℝ) : EReal)) (v := fun n ↦ (b n : EReal))
    have hsum : (fun n ↦ ((a n - b n : ℝ) : EReal)) + (fun n ↦ (b n : EReal)) =
        fun n ↦ (a n : EReal) := by
      ext n; change ((a n - b n : ℝ) : EReal) + (b n : EReal) = (a n : EReal)
      rw [← EReal.coe_add, sub_add_cancel]
    rw [hsum, hb_pos.liminf_eq] at h1
    have h2 := add_le_add_left h1 ((-c : ℝ) : EReal)
    have hcancel : ∀ x : EReal, (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
      intro x
      induction x with
      | bot => simp
      | top => simp
      | coe r => rw [← EReal.coe_add, ← EReal.coe_add, add_neg_cancel_right]
    rwa [hcancel] at h2
  · have h1 := EReal.le_liminf_add (f := atTop)
      (u := fun n ↦ (a n : EReal)) (v := fun n ↦ ((-b n : ℝ) : EReal))
    have hsum : (fun n ↦ (a n : EReal)) + (fun n ↦ ((-b n : ℝ) : EReal)) =
        fun n ↦ ((a n - b n : ℝ) : EReal) := by
      ext n; change (a n : EReal) + ((-b n : ℝ) : EReal) = ((a n - b n : ℝ) : EReal)
      rw [← EReal.coe_add, sub_eq_add_neg]
    rwa [hsum, hb_neg.liminf_eq] at h1

open scoped Pointwise in
private lemma liminf_eq_neg_limsup_neg (a : ℕ → ℝ) :
    Filter.liminf a atTop = -Filter.limsup (fun n ↦ -a n) atTop := by
  rw [Filter.limsup_eq, show {c : ℝ | ∀ᶠ n in atTop, -a n ≤ c} =
    -{c : ℝ | ∀ᶠ n in atTop, c ≤ a n} by ext c; simp [neg_le], Real.sInf_neg, neg_neg,
    ← Filter.liminf_eq]

private lemma liminf_const_mul_of_pos {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (h_above : BddAbove (Set.range f)) (h_below : BddBelow (Set.range f)) :
    Filter.liminf (fun n ↦ t * f n) atTop = t * Filter.liminf f atTop :=
  ((monotone_mul_left_of_nonneg ht.le).map_liminf_of_continuousAt f
    (continuous_const_mul t).continuousAt
    (_root_.BddAbove.isBoundedUnder_of_range h_above).isCoboundedUnder_ge
    (_root_.BddBelow.isBoundedUnder_of_range h_below)).symm

private lemma liminf_add_eq_of_tendsto_zero_of_bdd {a : ℕ → ℝ}
    (hb_above : BddAbove (Set.range a)) (hb_below : BddBelow (Set.range a))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    Filter.liminf (fun n ↦ a n + b n) atTop = Filter.liminf a atTop := by
  have heq : Filter.liminf (fun n ↦ ((a n + b n : ℝ) : EReal)) atTop =
      Filter.liminf (fun n ↦ (a n : EReal)) atTop := by
    have hcongr : (fun n ↦ ((a n + b n : ℝ) : EReal)) =
        fun n ↦ ((a n - (-b n) : ℝ) : EReal) := by ext n; rw [sub_neg_eq_add]
    rw [hcongr, ereal_liminf_sub_tendsto_const a (c := 0) (by simpa using hb.neg)]
    simp
  obtain ⟨cb, hcb⟩ := hb.bddAbove_range
  obtain ⟨lb, hlb⟩ := hb.bddBelow_range
  have hab_u : BddAbove (Set.range fun n ↦ a n + b n) := by
    obtain ⟨ca, hca⟩ := hb_above
    exact ⟨ca + cb, by
      rintro _ ⟨n, rfl⟩
      exact add_le_add (hca (mem_range_self n)) (hcb (mem_range_self n))⟩
  have hab_l : BddBelow (Set.range fun n ↦ a n + b n) := by
    obtain ⟨la, hla⟩ := hb_below
    exact ⟨la + lb, by
      rintro _ ⟨n, rfl⟩
      exact add_le_add (hla (mem_range_self n)) (hlb (mem_range_self n))⟩
  rw [ereal_liminf_coe_eq hab_u hab_l, ereal_liminf_coe_eq hb_above hb_below] at heq
  exact EReal.coe_eq_coe_iff.mp heq

end LiminfLimsupHelpers

/-! ### Core Predicates for Dual Operators -/

section CorePredicates

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A dual operator $A : X \to X^*$ on a real seminormed space is *bounded* if it maps every
norm-bounded subset $s \subseteq X$ to a norm-bounded subset $A(s) \subseteq X^*$. -/
def IsBoundedDualOp (A : X → StrongDual ℝ X) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s)

/-- Definitional unfolding of `MonotoneOperator.IsBoundedDualOp`. -/
theorem isBoundedDualOp_def (A : X → StrongDual ℝ X) :
    IsBoundedDualOp A ↔ ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s) :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsBoundedDualOp`. -/
@[simp, grind =]
theorem isBoundedDualOp_iff {A : X → StrongDual ℝ X} :
    IsBoundedDualOp A ↔ ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (A '' s) :=
  Iff.rfl

/-- A bounded dual operator maps every closed ball $\overline{B}(0, r)$ to a bounded subset
of $X^*$. -/
theorem IsBoundedDualOp.image_closedBall {A : X → StrongDual ℝ X}
    (hA : IsBoundedDualOp A) (r : ℝ) :
    Bornology.IsBounded (A '' Metric.closedBall (0 : X) r) :=
  hA _ Metric.isBounded_closedBall

/-- A bounded dual operator maps every weakly convergent sequence to a norm-bounded sequence in
$X^*$. -/
theorem IsBoundedDualOp.exists_norm_le_of_tendsto_toWeakSpace {A : X → StrongDual ℝ X}
    (hA : IsBoundedDualOp A) {u : ℕ → X} {u₀ : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖A (u n)‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hA _ hu.isBounded_range_of_toWeakSpace)
  exact ⟨max C 0, le_max_right _ _, fun n ↦ (hC _ ⟨u n, mem_range_self n, rfl⟩).trans
    (le_max_left _ _)⟩

private lemma pairing_bddAbove_bddBelow_of_isBoundedDualOp {A : X → StrongDual ℝ X}
    (hA : IsBoundedDualOp A) {u : ℕ → X} {u₀ : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀))) (v : X) :
    BddAbove (Set.range (fun n ↦ (A (u n) (u n - v) : ℝ))) ∧
      BddBelow (Set.range (fun n ↦ (A (u n) (u n - v) : ℝ))) := by
  obtain ⟨CA, _, hCA⟩ := hA.exists_norm_le_of_tendsto_toWeakSpace hu
  obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hbound : ∀ n : ℕ, |(A (u n) (u n - v) : ℝ)| ≤ CA * (Cu + ‖v‖) := fun n ↦ by
    rw [← Real.norm_eq_abs]
    exact ((A (u n)).le_opNorm _).trans (mul_le_mul (hCA n)
      ((norm_sub_le _ _).trans (add_le_add (hCu _ (mem_range_self n)) le_rfl))
      (norm_nonneg _) (by positivity))
  exact ⟨⟨CA * (Cu + ‖v‖), by rintro _ ⟨n, rfl⟩; exact le_of_abs_le (hbound n)⟩,
    ⟨-(CA * (Cu + ‖v‖)), by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (hbound n)⟩⟩

/-- Shifting a bounded dual operator by a constant functional preserves boundedness. -/
theorem IsBoundedDualOp.sub_const {A : X → StrongDual ℝ X}
    (hA : IsBoundedDualOp A) (f : StrongDual ℝ X) :
    IsBoundedDualOp (fun x ↦ A x - f) := by
  intro s hs
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hA s hs)
  refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖f‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (norm_sub_le (A x) f).trans (add_le_add (hC _ ⟨x, hx, rfl⟩) le_rfl)

/-- A dual operator $A : X \to X^*$ on a real seminormed space is *coercive* if
$\langle A(x), x \rangle / \|x\| \to +\infty$ as $\|x\| \to +\infty$ (along the cobounded
filter). -/
def IsCoerciveDualOp (A : X → StrongDual ℝ X) : Prop :=
  Filter.Tendsto (fun x : X ↦ (A x x : ℝ) / ‖x‖) (Bornology.cobounded X) Filter.atTop

/-- Definitional unfolding of `MonotoneOperator.IsCoerciveDualOp`. -/
theorem isCoerciveDualOp_def (A : X → StrongDual ℝ X) :
    IsCoerciveDualOp A ↔
      Filter.Tendsto (fun x : X ↦ (A x x : ℝ) / ‖x‖) (Bornology.cobounded X) Filter.atTop :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsCoerciveDualOp`. -/
@[simp, grind =]
theorem isCoerciveDualOp_iff {A : X → StrongDual ℝ X} :
    IsCoerciveDualOp A ↔
      Filter.Tendsto (fun x : X ↦ (A x x : ℝ) / ‖x‖) (Bornology.cobounded X) Filter.atTop :=
  Iff.rfl

/-- For any coercive dual operator $A : X \to X^*$ and threshold $M \in \mathbb{R}$, there exists
$R > 0$ such that $\langle A(x), x \rangle / \|x\| \ge M$ whenever $\|x\| \ge R$. -/
theorem IsCoerciveDualOp.exists_pos_forall_le {A : X → StrongDual ℝ X}
    (hA : IsCoerciveDualOp A) (M : ℝ) :
    ∃ R > 0, ∀ x : X, R ≤ ‖x‖ → M ≤ (A x x : ℝ) / ‖x‖ := by
  obtain ⟨R₀, _, hR₀⟩ :=
    (Filter.hasBasis_cobounded_norm.tendsto_iff atTop_basis).mp hA M trivial
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun x hx ↦ ?_⟩
  exact hR₀ x ((le_max_left R₀ 1).trans hx)

/-- Every coercive dual operator $A : X \to X^*$ satisfies $\langle A(x), x \rangle > 0$ outside
some closed ball $\overline{B}(0, R)$ with $R > 0$. -/
theorem IsCoerciveDualOp.exists_pos_forall_pos {A : X → StrongDual ℝ X}
    (hA : IsCoerciveDualOp A) :
    ∃ R > 0, ∀ x : X, R ≤ ‖x‖ → 0 < (A x x : ℝ) := by
  obtain ⟨R, hR, hle⟩ := hA.exists_pos_forall_le 1
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have hnorm : 0 < ‖x‖ := lt_of_lt_of_le hR hx
  have hdiv : 1 ≤ (A x x : ℝ) / ‖x‖ := hle x hx
  rw [one_le_div hnorm] at hdiv
  exact lt_of_lt_of_le hnorm hdiv

/-- Shifting a coercive dual operator by a constant functional preserves coercivity. -/
theorem IsCoerciveDualOp.sub_const {A : X → StrongDual ℝ X}
    (hA : IsCoerciveDualOp A) (f : StrongDual ℝ X) :
    IsCoerciveDualOp (fun x ↦ A x - f) := by
  rw [isCoerciveDualOp_iff, Filter.hasBasis_cobounded_norm.tendsto_iff atTop_basis]
  intro M _
  obtain ⟨R, hR, hle⟩ := hA.exists_pos_forall_le (M + ‖f‖)
  refine ⟨R, trivial, fun x hx ↦ ?_⟩
  rw [Set.mem_Ici]
  have hnorm : 0 < ‖x‖ := lt_of_lt_of_le hR hx
  have hf : (f x : ℝ) / ‖x‖ ≤ ‖f‖ :=
    (div_le_iff₀ hnorm).mpr ((Real.le_norm_self _).trans (f.le_opNorm x))
  have hsub : ((A x - f) x : ℝ) / ‖x‖ = (A x x : ℝ) / ‖x‖ - (f x : ℝ) / ‖x‖ := by
    simp [sub_div]
  linarith [hle x hx]

/-- A dual operator $A : X \to X^*$ on a real seminormed space is *pseudomonotone* (in the
sense of Brézis) if whenever $u_n \rightharpoonup u_0$ weakly in $X$ and
$\limsup_{n \to \infty} \langle A(u_n), u_n - u_0 \rangle \le 0$ in $\overline{\mathbb{R}}$, one
has $\langle A(u_0), u_0 - w \rangle \le \liminf_{n \to \infty} \langle A(u_n), u_n - w \rangle$
in $\overline{\mathbb{R}}$ for every $w \in X$. -/
def IsPseudomonotone (A : X → StrongDual ℝ X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
    Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
    ∀ w : X,
      ((A u₀ (u₀ - w) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((A (u n) (u n - w) : ℝ) : EReal)) Filter.atTop

/-- Definitional unfolding of `MonotoneOperator.IsPseudomonotone`. -/
theorem isPseudomonotone_def (A : X → StrongDual ℝ X) :
    IsPseudomonotone A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
        ∀ w : X,
          ((A u₀ (u₀ - w) : ℝ) : EReal) ≤
            Filter.liminf (fun n ↦ ((A (u n) (u n - w) : ℝ) : EReal)) Filter.atTop :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsPseudomonotone`. -/
@[simp, grind =]
theorem isPseudomonotone_iff {A : X → StrongDual ℝ X} :
    IsPseudomonotone A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
        ∀ w : X,
          ((A u₀ (u₀ - w) : ℝ) : EReal) ≤
            Filter.liminf (fun n ↦ ((A (u n) (u n - w) : ℝ) : EReal)) Filter.atTop :=
  Iff.rfl

/-- Real-valued `limsup`/`liminf` characterization of `MonotoneOperator.IsPseudomonotone` for
bounded dual operators `A : X → StrongDual ℝ X`. -/
theorem isPseudomonotone_iff_of_isBoundedDualOp {A : X → StrongDual ℝ X}
    (hA_bdd : IsBoundedDualOp A) :
    IsPseudomonotone A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ (A (u n) (u n - u₀) : ℝ)) Filter.atTop ≤ 0 →
        ∀ w : X,
          (A u₀ (u₀ - w) : ℝ) ≤
            Filter.liminf (fun n ↦ (A (u n) (u n - w) : ℝ)) Filter.atTop := by
  refine ⟨fun hA u u₀ hu hlim w ↦ ?_, fun hA u u₀ hu hlim w ↦ ?_⟩
  · obtain ⟨hb0_u, hb0_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu u₀
    obtain ⟨hbw_u, hbw_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu w
    have hlim_e : Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
      rw [ereal_limsup_coe_eq hb0_u hb0_l]; exact EReal.coe_le_coe_iff.mpr hlim
    have hp := hA hu hlim_e w
    rw [ereal_liminf_coe_eq hbw_u hbw_l] at hp
    exact EReal.coe_le_coe_iff.mp hp
  · obtain ⟨hb0_u, hb0_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu u₀
    obtain ⟨hbw_u, hbw_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu w
    rw [ereal_limsup_coe_eq hb0_u hb0_l] at hlim
    rw [ereal_liminf_coe_eq hbw_u hbw_l]
    exact EReal.coe_le_coe_iff.mpr (hA hu (EReal.coe_le_coe_iff.mp hlim) w)

/-- Shifting a pseudomonotone dual operator by a constant functional preserves
pseudomonotonicity. -/
theorem IsPseudomonotone.sub_const {A : X → StrongDual ℝ X}
    (hA : IsPseudomonotone A) (f : StrongDual ℝ X) :
    IsPseudomonotone (fun x ↦ A x - f) := by
  intro u u₀ hu hlim w
  have hf_u₀ : Tendsto (fun n ↦ (f (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    simpa [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu f).sub_const (f u₀)
  have hlimA : Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have hcongr : (fun n ↦ (((A (u n) - f) (u n - u₀) : ℝ) : EReal)) =
        fun n ↦ (((A (u n) (u n - u₀) : ℝ) - (f (u n - u₀) : ℝ) : ℝ) : EReal) := by ext n; simp
    exact ereal_limsup_sub_le_zero_of_tendsto_zero _ hf_u₀ (hcongr ▸ hlim)
  have hpseudo := hA hu hlimA w
  have hf_w : Tendsto (fun n ↦ (f (u n - w) : ℝ)) atTop (𝓝 (f (u₀ - w) : ℝ)) := by
    simpa [map_sub] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu f).sub_const (f w)
  have hcongr2 : (fun n ↦ (((A (u n) - f) (u n - w) : ℝ) : EReal)) =
      fun n ↦ (((A (u n) (u n - w) : ℝ) - (f (u n - w) : ℝ) : ℝ) : EReal) := by ext n; simp
  rw [hcongr2, ereal_liminf_sub_tendsto_const _ hf_w]
  have hlhs : (((A u₀ - f) (u₀ - w) : ℝ) : EReal) =
      ((A u₀ (u₀ - w) : ℝ) : EReal) + ((-(f (u₀ - w) : ℝ) : ℝ) : EReal) := by
    rw [sub_apply, sub_eq_add_neg, EReal.coe_add]
  rw [hlhs]
  exact add_le_add_left hpseudo ((-(f (u₀ - w) : ℝ) : ℝ) : EReal)

/-- A dual operator $A : X \to X^*$ satisfies *condition $(S_+)$* if whenever
$u_n \rightharpoonup u_0$ weakly in $X$ and
$\limsup_{n \to \infty} \langle A(u_n), u_n - u_0 \rangle \le 0$ in $\overline{\mathbb{R}}$, one
has $u_n \to u_0$ in norm. -/
def IsConditionSPlus (A : X → StrongDual ℝ X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
    Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
    Filter.Tendsto u Filter.atTop (𝓝 u₀)

/-- Definitional unfolding of `MonotoneOperator.IsConditionSPlus`. -/
theorem isConditionSPlus_def (A : X → StrongDual ℝ X) :
    IsConditionSPlus A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
        Filter.Tendsto u Filter.atTop (𝓝 u₀) :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsConditionSPlus`. -/
@[simp, grind =]
theorem isConditionSPlus_iff {A : X → StrongDual ℝ X} :
    IsConditionSPlus A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ ((A (u n) (u n - u₀) : ℝ) : EReal)) Filter.atTop ≤ 0 →
        Filter.Tendsto u Filter.atTop (𝓝 u₀) :=
  Iff.rfl

/-- Real-valued `limsup` characterization of `MonotoneOperator.IsConditionSPlus` for bounded dual
operators `A : X → StrongDual ℝ X`. -/
theorem isConditionSPlus_iff_of_isBoundedDualOp {A : X → StrongDual ℝ X}
    (hA_bdd : IsBoundedDualOp A) :
    IsConditionSPlus A ↔
      ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
        Filter.limsup (fun n ↦ (A (u n) (u n - u₀) : ℝ)) Filter.atTop ≤ 0 →
        Filter.Tendsto u Filter.atTop (𝓝 u₀) := by
  refine ⟨fun hA u u₀ hu hlim ↦ ?_, fun hA u u₀ hu hlim ↦ ?_⟩
  · obtain ⟨hb0_u, hb0_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu u₀
    refine hA hu ?_
    rw [ereal_limsup_coe_eq hb0_u hb0_l]
    exact EReal.coe_le_coe_iff.mpr hlim
  · obtain ⟨hb0_u, hb0_l⟩ := pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu u₀
    rw [ereal_limsup_coe_eq hb0_u hb0_l] at hlim
    exact hA hu (EReal.coe_le_coe_iff.mp hlim)

/-- A dual operator $A : X \to X^*$ on a real seminormed space is *monotone* if
$\langle A(x) - A(y), x - y \rangle \ge 0$ for all $x, y \in X$. -/
def IsDualMonotoneOp (A : X → StrongDual ℝ X) : Prop :=
  ∀ x y : X, 0 ≤ ((A x - A y) (x - y) : ℝ)

/-- Definitional unfolding of `MonotoneOperator.IsDualMonotoneOp`. -/
theorem isDualMonotoneOp_def (A : X → StrongDual ℝ X) :
    IsDualMonotoneOp A ↔ ∀ x y : X, 0 ≤ ((A x - A y) (x - y) : ℝ) :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsDualMonotoneOp`. -/
@[simp, grind =]
theorem isDualMonotoneOp_iff {A : X → StrongDual ℝ X} :
    IsDualMonotoneOp A ↔ ∀ x y : X, 0 ≤ ((A x - A y) (x - y) : ℝ) :=
  Iff.rfl

/-- Shifting a monotone dual operator by a constant functional preserves monotonicity. -/
theorem IsDualMonotoneOp.sub_const {A : X → StrongDual ℝ X}
    (hA : IsDualMonotoneOp A) (f : StrongDual ℝ X) :
    IsDualMonotoneOp (fun x ↦ A x - f) := fun x y ↦ by
  simpa [sub_sub_sub_cancel_right] using hA x y

/-- A dual operator $A : X \to X^*$ is *hemicontinuous* (radially continuous) if for every
$x, y, z \in X$, the scalar map $t \mapsto \langle A(x + t y), z \rangle$ is continuous on
$\mathbb{R}$. -/
def IsHemicontinuousDualOp (A : X → StrongDual ℝ X) : Prop :=
  ∀ x y z : X, Continuous (fun t : ℝ ↦ (A (x + t • y) z : ℝ))

/-- Definitional unfolding of `MonotoneOperator.IsHemicontinuousDualOp`. -/
theorem isHemicontinuousDualOp_def (A : X → StrongDual ℝ X) :
    IsHemicontinuousDualOp A ↔ ∀ x y z : X, Continuous (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) :=
  Iff.rfl

/-- Logical equivalence characterizing `MonotoneOperator.IsHemicontinuousDualOp`. -/
@[simp, grind =]
theorem isHemicontinuousDualOp_iff {A : X → StrongDual ℝ X} :
    IsHemicontinuousDualOp A ↔ ∀ x y z : X, Continuous (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) :=
  Iff.rfl

/-- Every norm-continuous dual operator $A : X \to X^*$ is hemicontinuous. -/
theorem IsHemicontinuousDualOp.of_continuous {A : X → StrongDual ℝ X} (hA : Continuous A) :
    IsHemicontinuousDualOp A := fun x y z ↦
  (ContinuousLinearMap.apply ℝ ℝ z).continuous.comp
    (hA.comp (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ x + t • y))

/-- Hemicontinuity is equivalent to continuity at $t = 0$ along every ray $t \mapsto x + t y$. -/
theorem isHemicontinuousDualOp_iff_tendsto_nhds_zero {A : X → StrongDual ℝ X} :
    IsHemicontinuousDualOp A ↔
      ∀ x y z : X, Tendsto (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) (𝓝 0) (𝓝 (A x z : ℝ)) := by
  refine ⟨fun h x y z ↦ by simpa using ((h x y z).continuousAt (x := 0)).tendsto, fun h x y z ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  have h1 := h (x + t₀ • y) y z
  have h2 : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa using (continuous_sub_right t₀).tendsto t₀
  simpa [ContinuousAt, Function.comp_def, add_assoc, ← add_smul, sub_add_cancel] using h1.comp h2

/-- Hemicontinuity is equivalent to right-continuity at $t = 0$ along every ray
$t \mapsto x + t y$. -/
theorem isHemicontinuousDualOp_iff_tendsto_nhdsGT_zero {A : X → StrongDual ℝ X} :
    IsHemicontinuousDualOp A ↔
      ∀ x y z : X, Tendsto (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) (𝓝[>] 0) (𝓝 (A x z : ℝ)) := by
  rw [isHemicontinuousDualOp_iff_tendsto_nhds_zero]
  refine ⟨fun h x y z ↦ (h x y z).mono_left nhdsWithin_le_nhds, fun h x y z ↦ ?_⟩
  have hneg_map : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ neg_pos.mpr ht⟩
  have hleft : Tendsto (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) (𝓝[<] 0) (𝓝 (A x z : ℝ)) := by
    simpa [Function.comp_def, smul_neg, neg_smul] using (h x (-y) z).comp hneg_map
  have hcont : ContinuousAt (fun t : ℝ ↦ (A (x + t • y) z : ℝ)) 0 :=
    (continuousAt_iff_continuous_left'_right'
      (f := fun t : ℝ ↦ (A (x + t • y) z : ℝ)) (a := 0)).mpr
      ⟨by simpa [ContinuousWithinAt] using hleft, by simpa [ContinuousWithinAt] using h x y z⟩
  simpa using hcont.tendsto

end CorePredicates

/-! ### Structural Criteria, Compact Perturbations, and Demicontinuity -/

section StructuralResults

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Minty's trick (sequence-bounded version)**: a monotone, hemicontinuous dual operator whose
pairings along weakly convergent sequences are bounded above is pseudomonotone. -/
theorem IsDualMonotoneOp.isPseudomonotone_of_hemicontinuous_of_bddAbove
    {A : X → StrongDual ℝ X}
    (hA_mono : IsDualMonotoneOp A)
    (hA_hemi : IsHemicontinuousDualOp A)
    (hA_bdd : ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) →
      ∀ v : X, BddAbove (Set.range (fun n ↦ (A (u n) (u n - v) : ℝ)))) :
    IsPseudomonotone A := by
  intro u u₀ hu hlim_e w
  have h0_tend : Tendsto (fun n ↦ (A u₀ (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    simpa [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (A u₀)).sub_const (A u₀ u₀)
  have hmono_le : ∀ x y : X, (A y (x - y) : ℝ) ≤ (A x (x - y) : ℝ) := fun x y ↦
    sub_nonneg.mp (by simpa using hA_mono x y)
  have hb_below_u₀ : BddBelow (Set.range (fun n ↦ (A (u n) (u n - u₀) : ℝ))) := by
    obtain ⟨c, hc⟩ := h0_tend.bddBelow_range
    exact ⟨c, by rintro _ ⟨n, rfl⟩; exact (hc (mem_range_self n)).trans (hmono_le (u n) u₀)⟩
  have hlim : Filter.limsup (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop ≤ 0 := by
    rw [ereal_limsup_coe_eq (hA_bdd hu u₀) hb_below_u₀] at hlim_e
    exact EReal.coe_le_coe_iff.mp hlim_e
  have hu₀_above : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (A (u n) (u n - u₀) : ℝ)) :=
    _root_.BddAbove.isBoundedUnder_of_range (hA_bdd hu u₀)
  have hu₀_below : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ (A (u n) (u n - u₀) : ℝ)) :=
    _root_.BddBelow.isBoundedUnder_of_range hb_below_u₀
  have hliminf_u₀ : Filter.liminf (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop = 0 := by
    refine le_antisymm ((liminf_le_limsup hu₀_above hu₀_below).trans hlim) ?_
    rw [← h0_tend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ hmono_le (u n) u₀)
      h0_tend.isBoundedUnder_ge hu₀_above.isCoboundedUnder_ge
  have hlimsup_u₀ : Filter.limsup (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop = 0 :=
    le_antisymm hlim (hliminf_u₀ ▸ liminf_le_limsup hu₀_above hu₀_below)
  have htend_u₀ : Tendsto (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop (𝓝 0) :=
    le_nhds_of_limsSup_eq_limsInf hu₀_above hu₀_below hlimsup_u₀ hliminf_u₀
  have hb_below_w : BddBelow (Set.range (fun n ↦ (A (u n) (u n - w) : ℝ))) := by
    have hw : Tendsto (fun n ↦ (A w (u n - w) : ℝ)) atTop (𝓝 (A w (u₀ - w) : ℝ)) := by
      simpa [map_sub] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (A w)).sub_const (A w w)
    obtain ⟨c, hc⟩ := hw.bddBelow_range
    exact ⟨c, by rintro _ ⟨n, rfl⟩; exact (hc (mem_range_self n)).trans (hmono_le (u n) w)⟩
  have ht_ineq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (A (u₀ + t • (w - u₀)) (u₀ - w) : ℝ) ≤
        Filter.liminf (fun n ↦ (A (u n) (u n - w) : ℝ)) atTop := by
    rintro t ⟨ht0, _⟩
    set v : X := u₀ + t • (w - u₀)
    have hmono_v : ∀ n : ℕ, (A v (u n - v) : ℝ) ≤
        t * (A (u n) (u n - w) : ℝ) + (1 - t) * (A (u n) (u n - u₀) : ℝ) := by
      intro n
      have hvec : u n - v = t • (u n - w) + (1 - t) • (u n - u₀) := by simp only [v]; module
      have hm := hmono_le (u n) v
      conv_rhs at hm => rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact hm
    have hlhs_tend : Tendsto (fun n ↦ (A v (u n - v) : ℝ)) atTop (𝓝 (A v (u₀ - v) : ℝ)) := by
      simpa [map_sub] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (A v)).sub_const (A v v)
    have hlhs_eq : (A v (u₀ - v) : ℝ) = t * (A v (u₀ - w) : ℝ) := by
      rw [show u₀ - v = t • (u₀ - w) by simp only [v]; module, map_smul, smul_eq_mul]
    have hfirst_zero : Tendsto (fun n ↦ (1 - t) * (A (u n) (u n - u₀) : ℝ)) atTop (𝓝 0) := by
      simpa using htend_u₀.const_mul (1 - t)
    have hrhs_cobdd : atTop.IsCoboundedUnder (· ≥ ·)
        (fun n ↦ t * (A (u n) (u n - w) : ℝ) + (1 - t) * (A (u n) (u n - u₀) : ℝ)) := by
      obtain ⟨cw, hcw⟩ := hA_bdd hu w
      obtain ⟨c0, hc0⟩ := hfirst_zero.bddAbove_range
      refine IsBoundedUnder.isCoboundedUnder_ge ⟨t * cw + c0, eventually_map.mpr
        (Eventually.of_forall fun n ↦
          add_le_add (mul_le_mul_of_nonneg_left (hcw (mem_range_self n)) ht0.le)
            (hc0 (mem_range_self n)))⟩
    have htw_u : BddAbove (Set.range fun n ↦ t * (A (u n) (u n - w) : ℝ)) := by
      obtain ⟨cw, hcw⟩ := hA_bdd hu w
      exact ⟨t * cw, by
        rintro _ ⟨n, rfl⟩
        exact mul_le_mul_of_nonneg_left (hcw (mem_range_self n)) ht0.le⟩
    have htw_l : BddBelow (Set.range fun n ↦ t * (A (u n) (u n - w) : ℝ)) := by
      obtain ⟨lw, hlw⟩ := hb_below_w
      exact ⟨t * lw, by
        rintro _ ⟨n, rfl⟩
        exact mul_le_mul_of_nonneg_left (hlw (mem_range_self n)) ht0.le⟩
    have hliminf_le := liminf_le_liminf (Eventually.of_forall hmono_v)
      hlhs_tend.isBoundedUnder_ge hrhs_cobdd
    rw [hlhs_tend.liminf_eq, hlhs_eq, liminf_add_eq_of_tendsto_zero_of_bdd htw_u htw_l hfirst_zero,
      liminf_const_mul_of_pos ht0 (hA_bdd hu w) hb_below_w] at hliminf_le
    exact le_of_mul_le_mul_left hliminf_le ht0
  have hhemi := (isHemicontinuousDualOp_iff_tendsto_nhdsGT_zero.mp hA_hemi) u₀ (w - u₀) (u₀ - w)
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  rw [ereal_liminf_coe_eq (hA_bdd hu w) hb_below_w]
  exact EReal.coe_le_coe_iff.mpr (le_of_tendsto hhemi (mem_of_superset hmem ht_ineq))

/-- **Minty's trick**: every bounded, monotone, hemicontinuous dual operator $A : X \to X^*$ is
pseudomonotone. -/
theorem IsDualMonotoneOp.isPseudomonotone_of_hemicontinuous {A : X → StrongDual ℝ X}
    (hA_mono : IsDualMonotoneOp A) (hA_bdd : IsBoundedDualOp A)
    (hA_hemi : IsHemicontinuousDualOp A) :
    IsPseudomonotone A := by
  refine hA_mono.isPseudomonotone_of_hemicontinuous_of_bddAbove hA_hemi fun u u₀ hu v ↦ ?_
  exact (pairing_bddAbove_bddBelow_of_isBoundedDualOp hA_bdd hu v).1

/-- Every norm-continuous dual operator satisfying condition $(S_+)$ is pseudomonotone. -/
theorem IsPseudomonotone.of_continuous_of_isConditionSPlus {A : X → StrongDual ℝ X}
    (hA_cont : Continuous A) (hA_splus : IsConditionSPlus A) :
    IsPseudomonotone A := by
  intro u u₀ hu hlim w
  have hu_norm : Tendsto u atTop (𝓝 u₀) := hA_splus hu hlim
  have heval_tend : Tendsto (fun n ↦ ((A (u n) (u n - w) : ℝ) : EReal)) atTop
      (𝓝 ((A u₀ (u₀ - w) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr <|
      (isBoundedBilinearMap_apply.continuous.tendsto (A u₀, u₀ - w)).comp
        (((hA_cont.tendsto u₀).comp hu_norm).prodMk_nhds (hu_norm.sub_const w))
  rw [heval_tend.liminf_eq]

/-- Stability of condition $(S_+)$ under weak-to-norm continuous perturbations: if $L$ satisfies
$(S_+)$ and $N : X \to X^*$ maps weakly convergent sequences to norm-convergent sequences, then
$L - N$ satisfies $(S_+)$. -/
theorem IsConditionSPlus.sub_of_tendsto_norm {L N : X → StrongDual ℝ X}
    (hL : IsConditionSPlus L)
    (hN : ∀ ⦃u : ℕ → X⦄ ⦃u₀ : X⦄,
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀)) →
      Filter.Tendsto (fun n ↦ N (u n)) Filter.atTop (𝓝 (N u₀))) :
    IsConditionSPlus (L - N) := by
  intro u u₀ hu hlim
  obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hNu : Tendsto (fun n ↦ N (u n)) atTop (𝓝 (N u₀)) := hN hu
  have hNu_norm : Tendsto (fun n ↦ ‖N (u n) - N u₀‖) atTop (𝓝 0) := by
    simpa using (hNu.sub_const (N u₀)).norm
  have hterm1 : Tendsto (fun n ↦ ((N (u n) - N u₀) (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      (by simpa using hNu_norm.mul_const (Cu + ‖u₀‖))
    rw [Real.norm_eq_abs]
    exact ((N (u n) - N u₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hCu _ (mem_range_self n)) le_rfl))
      (norm_nonneg _))
  have hterm2 : Tendsto (fun n ↦ (N u₀ (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    simpa [map_sub, sub_self] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (N u₀)).sub_const (N u₀ u₀)
  have hN_zero : Tendsto (fun n ↦ (N (u n) (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    have hsplit : (fun n ↦ (N (u n) (u n - u₀) : ℝ)) =
        (fun n ↦ ((N (u n) - N u₀) (u n - u₀) : ℝ) + (N u₀ (u n - u₀) : ℝ)) := by ext n; simp
    rw [hsplit]
    simpa using hterm1.add hterm2
  have hlimL : Filter.limsup (fun n ↦ ((L (u n) (u n - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
    have hsplit : (fun n ↦ (((L - N) (u n) (u n - u₀) : ℝ) : EReal)) =
        fun n ↦ (((L (u n) (u n - u₀) : ℝ) - (N (u n) (u n - u₀) : ℝ) : ℝ) : EReal) := by
      ext n; simp
    exact ereal_limsup_sub_le_zero_of_tendsto_zero _ hN_zero (hsplit ▸ hlim)
  exact hL hu hlimL

/-- Every compact continuous linear operator $I : X \to_L Y$ maps weakly convergent sequences in
$X$ to norm-convergent sequences in $Y$. -/
theorem tendsto_of_isCompactOperator_of_tendsto_toWeakSpace
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : X →L[ℝ] Y} (hI : IsCompactOperator I) {u : ℕ → X} {u₀ : X}
    (hu : Filter.Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Filter.Tendsto (fun n ↦ I (u n)) Filter.atTop (𝓝 (I u₀)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨y, ψ, hψ, hy⟩ :=
    hI.exists_subseq_tendsto (u := fun n ↦ u (φ n)) fun n ↦ hR _ (mem_range_self (φ n))
  refine ⟨ψ, ?_⟩
  have hdual : ∀ g : StrongDual ℝ Y, g (y - I u₀) = 0 := fun g ↦ by
    have h1 : Tendsto (fun k ↦ g (I (u (φ (ψ k))))) atTop (𝓝 (g y)) :=
      (g.continuous.tendsto y).comp hy
    have h2 : Tendsto (fun k ↦ g (I (u (φ (ψ k))))) atTop (𝓝 (g (I u₀))) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (g.comp I)).comp
        (hφ.comp hψ.tendsto_atTop)
    rw [map_sub, sub_eq_zero]
    exact tendsto_nhds_unique h1 h2
  obtain ⟨g, _, hg⟩ := exists_dual_vector'' ℝ (y - I u₀)
  have hnorm0 : ‖y - I u₀‖ = 0 := by simpa [hdual g] using hg.symm
  rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hy
  calc
    ‖I (u (φ (ψ k))) - I u₀‖ = ‖(I (u (φ (ψ k))) - y) + (y - I u₀)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖I (u (φ (ψ k))) - y‖ + ‖y - I u₀‖ := norm_add_le _ _
    _ = ‖I (u (φ (ψ k))) - y‖ := by rw [hnorm0, add_zero]

/-- Stability of condition $(S_+)$ under compact operator composition: if $L$ satisfies $(S_+)$,
$I : X \to_L Y$ is a compact linear operator, and $N_0 : Y \to Y^*$ is norm-continuous, then
$x \mapsto L(x) - I^*(N_0(I(x)))$ satisfies condition $(S_+)$. -/
theorem IsConditionSPlus.sub_of_comp_isCompactOperator
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X → StrongDual ℝ X} (hL : IsConditionSPlus L)
    {I : X →L[ℝ] Y} (hI : IsCompactOperator I)
    {N₀ : Y → StrongDual ℝ Y} (hN₀ : Continuous N₀) :
    IsConditionSPlus (fun x ↦ L x - ContinuousLinearMap.precomp ℝ I (N₀ (I x))) := by
  refine hL.sub_of_tendsto_norm fun u u₀ hu ↦ ?_
  have hIu : Tendsto (fun n ↦ I (u n)) atTop (𝓝 (I u₀)) :=
    tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hI hu
  exact ((ContinuousLinearMap.precomp ℝ I).continuous.tendsto (N₀ (I u₀))).comp
    ((hN₀.tendsto (I u₀)).comp hIu)

/-- Continuity of a compact-composition perturbation $x \mapsto L(x) - I^*(N_0(I(x)))$ when $L$
and $N_0$ are continuous. -/
theorem continuous_sub_of_comp_isCompactOperator
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X → StrongDual ℝ X} (hL : Continuous L)
    (I : X →L[ℝ] Y)
    {N₀ : Y → StrongDual ℝ Y} (hN₀ : Continuous N₀) :
    Continuous (fun x ↦ L x - ContinuousLinearMap.precomp ℝ I (N₀ (I x))) :=
  hL.sub ((ContinuousLinearMap.precomp ℝ I).continuous.comp (hN₀.comp I.continuous))

/-- If $L : X \to X^*$ is continuous and satisfies $(S_+)$, $I : X \to_L Y$ is compact, and
$N_0 : Y \to Y^*$ is continuous, then $x \mapsto L(x) - I^*(N_0(I(x)))$ is continuous and
pseudomonotone. -/
theorem IsConditionSPlus.isPseudomonotone_sub_of_comp_isCompactOperator
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X → StrongDual ℝ X} (hL_splus : IsConditionSPlus L) (hL_cont : Continuous L)
    {I : X →L[ℝ] Y} (hI : IsCompactOperator I)
    {N₀ : Y → StrongDual ℝ Y} (hN₀ : Continuous N₀) :
    IsPseudomonotone (fun x ↦ L x - ContinuousLinearMap.precomp ℝ I (N₀ (I x))) :=
  IsPseudomonotone.of_continuous_of_isConditionSPlus
    (continuous_sub_of_comp_isCompactOperator hL_cont I hN₀)
    (hL_splus.sub_of_comp_isCompactOperator hI hN₀)

/-- Pointwise evaluation form of demicontinuity: if $A : X \to X^*$ is bounded and
pseudomonotone and $u_n \to u_0$ in norm, then $\langle A(u_n), v \rangle \to \langle A(u_0),
v \rangle$ for every $v \in X$. -/
theorem IsPseudomonotone.tendsto_apply_of_tendsto {A : X → StrongDual ℝ X}
    (hA_pseudo : IsPseudomonotone A) (hA_bdd : IsBoundedDualOp A)
    {u : ℕ → X} {u₀ : X} (hu : Filter.Tendsto u Filter.atTop (𝓝 u₀)) (v : X) :
    Filter.Tendsto (fun n ↦ (A (u n) v : ℝ)) Filter.atTop (𝓝 (A u₀ v : ℝ)) := by
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X u₀)) :=
    ((toWeakSpaceCLM ℝ X).continuous.tendsto u₀).comp hu
  obtain ⟨CA, _, hCA⟩ := hA_bdd.exists_norm_le_of_tendsto_toWeakSpace hu_weak
  have hu_norm : Tendsto (fun n ↦ ‖u n - u₀‖) atTop (𝓝 0) := by
    simpa using (hu.sub_const u₀).norm
  have hu₀_zero : Tendsto (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      (by simpa using hu_norm.const_mul CA)
    rw [Real.norm_eq_abs]
    exact ((A (u n)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCA n) (norm_nonneg _))
  have hlim : Filter.limsup (fun n ↦ (A (u n) (u n - u₀) : ℝ)) atTop ≤ 0 := by
    rw [hu₀_zero.limsup_eq]
  have hA_real := (isPseudomonotone_iff_of_isBoundedDualOp hA_bdd).mp hA_pseudo
  have h_le_liminf : ∀ z : X,
      (A u₀ z : ℝ) ≤ Filter.liminf (fun n ↦ (A (u n) z : ℝ)) atTop := by
    intro z
    have hp := hA_real hu_weak hlim (u₀ - z)
    rw [sub_sub_cancel] at hp
    have hbz_bound : ∀ n : ℕ, |(A (u n) z : ℝ)| ≤ CA * ‖z‖ := fun n ↦ by
      rw [← Real.norm_eq_abs]
      exact ((A (u n)).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hCA n) (norm_nonneg z))
    have hbz_u : BddAbove (Set.range fun n ↦ (A (u n) z : ℝ)) :=
      ⟨CA * ‖z‖, by rintro _ ⟨n, rfl⟩; exact le_of_abs_le (hbz_bound n)⟩
    have hbz_l : BddBelow (Set.range fun n ↦ (A (u n) z : ℝ)) :=
      ⟨-(CA * ‖z‖), by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (hbz_bound n)⟩
    have hsplit : (fun n ↦ (A (u n) (u n - (u₀ - z)) : ℝ)) =
        (fun n ↦ (A (u n) z : ℝ) + (A (u n) (u n - u₀) : ℝ)) := by
      ext n; rw [show u n - (u₀ - z) = z + (u n - u₀) by abel, map_add]
    rwa [hsplit, liminf_add_eq_of_tendsto_zero_of_bdd hbz_u hbz_l hu₀_zero] at hp
  have hbound : ∀ n : ℕ, |(A (u n) v : ℝ)| ≤ CA * ‖v‖ := fun n ↦ by
    rw [← Real.norm_eq_abs]
    exact ((A (u n)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hCA n) (norm_nonneg v))
  have hb_below : BddBelow (Set.range (fun n ↦ (A (u n) v : ℝ))) :=
    ⟨-(CA * ‖v‖), by rintro _ ⟨n, rfl⟩; exact neg_le_of_abs_le (hbound n)⟩
  have hb_above : BddAbove (Set.range (fun n ↦ (A (u n) v : ℝ))) :=
    ⟨CA * ‖v‖, by rintro _ ⟨n, rfl⟩; exact le_of_abs_le (hbound n)⟩
  have hv_above : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ (A (u n) v : ℝ)) :=
    _root_.BddAbove.isBoundedUnder_of_range hb_above
  have hv_below : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ (A (u n) v : ℝ)) :=
    _root_.BddBelow.isBoundedUnder_of_range hb_below
  have h_low : (A u₀ v : ℝ) ≤ Filter.liminf (fun n ↦ (A (u n) v : ℝ)) atTop := h_le_liminf v
  have h_high : Filter.limsup (fun n ↦ (A (u n) v : ℝ)) atTop ≤ (A u₀ v : ℝ) := by
    have hneg := h_le_liminf (-v)
    simp only [map_neg] at hneg
    rw [liminf_eq_neg_limsup_neg] at hneg
    simp only [neg_neg] at hneg
    linarith
  have h_liminf_eq : Filter.liminf (fun n ↦ (A (u n) v : ℝ)) atTop = (A u₀ v : ℝ) :=
    le_antisymm
      ((liminf_le_limsup hv_above hv_below).trans h_high) h_low
  have h_limsup_eq : Filter.limsup (fun n ↦ (A (u n) v : ℝ)) atTop = (A u₀ v : ℝ) :=
    le_antisymm h_high
      (h_low.trans (liminf_le_limsup hv_above hv_below))
  exact le_nhds_of_limsSup_eq_limsInf hv_above hv_below h_limsup_eq h_liminf_eq

/-- **Demicontinuity of bounded pseudomonotone operators**: every bounded pseudomonotone dual
operator $A : X \to X^*$ is sequentially continuous from the norm topology on $X$ to the
weak-star topology on $X^*$. -/
theorem IsPseudomonotone.tendsto_weakDual_of_tendsto {A : X → StrongDual ℝ X}
    (hA_pseudo : IsPseudomonotone A) (hA_bdd : IsBoundedDualOp A)
    {u : ℕ → X} {u₀ : X} (hu : Filter.Tendsto u Filter.atTop (𝓝 u₀)) :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (A (u n))) Filter.atTop
      (𝓝 (StrongDual.toWeakDual (A u₀))) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  exact hA_pseudo.tendsto_apply_of_tendsto hA_bdd hu

end StructuralResults

/-! ### Brézis–Carl–Le–Motreanu Surjectivity Theorem -/

section Surjectivity

private lemma exists_mem_submodule_norm_le_forall_apply_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → StrongDual ℝ X} (hA_bdd : IsBoundedDualOp A) (hA_pseudo : IsPseudomonotone A)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hcoerc : ∀ x : X, R₀ ≤ ‖x‖ → 0 < (A x x : ℝ))
    (F : Submodule ℝ X) [FiniteDimensional ℝ F] :
    ∃ u : X, u ∈ F ∧ ‖u‖ ≤ R₀ ∧ ∀ v ∈ F, (A u v : ℝ) = 0 := by
  let d : ℕ := Module.finrank ℝ F
  let φL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  let ψ : EuclideanSpace ℝ (Fin d) →L[ℝ] X :=
    F.subtypeL.comp (φL : EuclideanSpace ℝ (Fin d) →L[ℝ] F)
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ((A (ψ y)).comp ψ)
  have hP_inner : ∀ y z : EuclideanSpace ℝ (Fin d),
      inner ℝ (P y) z = (A (ψ y) (ψ z) : ℝ) := fun y z ↦ by
    rw [← InnerProductSpace.toDual_apply_apply]
    exact DFunLike.congr_fun
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply ((A (ψ y)).comp ψ))
      z
  have hP_cont : Continuous P := by
    rw [continuous_iff_seqContinuous]
    intro y y₀ hy
    have hψy : Tendsto (fun n ↦ ψ (y n)) atTop (𝓝 (ψ y₀)) :=
      (ψ.continuous.tendsto y₀).comp hy
    have hcoord : ∀ i : Fin d, Tendsto (fun n ↦ (P (y n)).ofLp i) atTop (𝓝 ((P y₀).ofLp i)) := by
      intro i
      let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      have hev := hA_pseudo.tendsto_apply_of_tendsto hA_bdd hψy (ψ e)
      have heq : ∀ w : EuclideanSpace ℝ (Fin d), (A (ψ w) (ψ e) : ℝ) = (P w).ofLp i := fun w ↦ by
        rw [← hP_inner w e, PiLp.inner_apply]
        simp [e, Pi.single_apply]
      simpa [heq] using hev
    have hpi : Tendsto (fun n ↦ (P (y n)).ofLp) atTop (𝓝 (P y₀).ofLp) :=
      tendsto_pi_nhds.mpr hcoord
    simpa [Function.comp_def] using
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).continuousAt.tendsto.comp hpi
  let C : ℝ := ‖(φL.symm : F →L[ℝ] EuclideanSpace ℝ (Fin d))‖
  let k : ℝ := C * R₀ + 1
  have hk : 0 < k := by positivity
  have hP_sphere : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ = k → 0 < inner ℝ (P y) y := by
    intro y hy
    rw [hP_inner y y]
    have hnorm_y : k ≤ C * ‖ψ y‖ := by
      calc
        k = ‖y‖ := hy.symm
        _ = ‖φL.symm (φL y)‖ := by rw [φL.symm_apply_apply]
        _ ≤ C * ‖φL y‖ := (φL.symm : F →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm (φL y)
        _ = C * ‖ψ y‖ := rfl
    have hlt : C * R₀ < C * ‖ψ y‖ := lt_of_lt_of_le (by linarith) hnorm_y
    have hR₀_lt : R₀ < ‖ψ y‖ := lt_of_mul_lt_mul_left hlt (norm_nonneg _)
    exact hcoerc (ψ y) hR₀_lt.le
  obtain ⟨y₀, _, hy₀⟩ := exists_zero_of_inner_pos_on_sphere hP_cont hk hP_sphere
  refine ⟨ψ y₀, (φL y₀).2, ?_, fun v hv ↦ ?_⟩
  · have hself : (A (ψ y₀) (ψ y₀) : ℝ) = 0 := by
      rw [← hP_inner y₀ y₀, hy₀, inner_zero_left]
    by_contra! hgt
    linarith [hcoerc (ψ y₀) hgt.le]
  · let z : EuclideanSpace ℝ (Fin d) := φL.symm ⟨v, hv⟩
    have hv_eq : ψ z = v := by
      change ((φL (φL.symm ⟨v, hv⟩) : F) : X) = v
      rw [φL.apply_symm_apply]
    rw [← hv_eq, ← hP_inner y₀ z, hy₀, inner_zero_left]

/-- **Brézis–Carl–Le–Motreanu Surjectivity Theorem (zero-inclusion form)**: let $X$ be a
reflexive real Banach space (equivalently, a real normed space whose canonical embedding into
$X^{**}$ is surjective, which automatically forces completeness) and let $A : X \to X^*$ be
bounded, pseudomonotone, and coercive. Then there exists $u \in X$ such that $A(u) = 0$. -/
theorem exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : X → StrongDual ℝ X}
    (hA_bdd : IsBoundedDualOp A)
    (hA_pseudo : IsPseudomonotone A)
    (hA_coerc : IsCoerciveDualOp A) :
    ∃ u : X, A u = 0 := by
  classical
  obtain ⟨R₀, hR₀, hcoerc⟩ := hA_coerc.exists_pos_forall_pos
  let B : Set X := Metric.closedBall (0 : X) R₀
  have hK_weak : IsCompact (closure (toWeakSpace ℝ X '' B)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl Metric.isBounded_closedBall
  let FinSub := {F : Submodule ℝ X // FiniteDimensional ℝ F}
  have hgal : ∀ F : FinSub, ∃ u : X, u ∈ F.1 ∧ ‖u‖ ≤ R₀ ∧ ∀ v ∈ F.1, (A u v : ℝ) = 0 :=
    fun F ↦ @exists_mem_submodule_norm_le_forall_apply_eq_zero X _ _ A hA_bdd hA_pseudo R₀ hR₀
      hcoerc F.1 F.2
  choose u_sol hu_mem hu_norm hu_eq using hgal
  let S : FinSub → Set (WeakSpace ℝ X) := fun F ↦
    closure (toWeakSpace ℝ X '' {u_sol G | (G : FinSub) (_ : F.1 ≤ G.1)})
  have hS_closed : ∀ F : FinSub, IsClosed (S F) := fun _ ↦ isClosed_closure
  have hS_sub : ∀ F : FinSub, S F ⊆ closure (toWeakSpace ℝ X '' B) := by
    intro F
    refine closure_mono (image_mono ?_)
    rintro _ ⟨G, _, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hu_norm G)
  have hS_nonempty : ∀ F : FinSub, (S F).Nonempty := fun F ↦
    ⟨toWeakSpace ℝ X (u_sol F), subset_closure (mem_image_of_mem _ ⟨F, le_rfl, rfl⟩)⟩
  have hS_anti : ∀ {F₁ F₂ : FinSub}, F₁.1 ≤ F₂.1 → S F₂ ⊆ S F₁ := by
    intro F₁ F₂ hle
    refine closure_mono (image_mono ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, hle.trans hG, rfl⟩
  let toSub : FinSub → Submodule ℝ X := fun F ↦ F.1
  have hS_fip : ∀ s : Finset FinSub,
      (closure (toWeakSpace ℝ X '' B) ∩ ⋂ F ∈ s, S F).Nonempty := by
    intro s
    have hsup_fin : FiniteDimensional ℝ (s.sup toSub : Submodule ℝ X) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sup_empty]; infer_instance
      | @insert F s _ ih =>
        rw [Finset.sup_insert]
        exact @Submodule.finiteDimensional_sup ℝ X _ _ _ F.1 (s.sup toSub : Submodule ℝ X) F.2 ih
    let Fsup : FinSub := ⟨s.sup toSub, hsup_fin⟩
    obtain ⟨z, hz⟩ := hS_nonempty Fsup
    exact ⟨z, hS_sub Fsup hz, mem_iInter₂.mpr fun F hF ↦ hS_anti (Finset.le_sup (f := toSub) hF) hz⟩
  have hinter_ne : (closure (toWeakSpace ℝ X '' B) ∩ ⋂ F : FinSub, S F).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_empty
    obtain ⟨s, hs⟩ := hK_weak.elim_finite_subfamily_closed S hS_closed h_empty
    rw [Set.disjoint_iff_inter_eq_empty] at hs
    obtain ⟨z, hz⟩ := hS_fip s
    rw [hs] at hz
    exact hz
  obtain ⟨z₀, _, hz₀⟩ := hinter_ne
  obtain ⟨u₀, rfl⟩ := (toWeakSpace ℝ X).surjective z₀
  refine ⟨u₀, ContinuousLinearMap.ext fun w ↦ ?_⟩
  have hle_zero : ∀ y : X, (A u₀ (u₀ - y) : ℝ) ≤ 0 := by
    intro y
    let F₀ : FinSub := ⟨Submodule.span ℝ ({u₀, y} : Set X),
      FiniteDimensional.span_of_finite ℝ (by simp)⟩
    have hu₀_mem : u₀ ∈ F₀.1 := Submodule.subset_span (by simp)
    have hy_mem : y ∈ F₀.1 := Submodule.subset_span (by simp)
    let K₀ : Set X := {u_sol G | (G : FinSub) (_ : F₀.1 ≤ G.1)}
    have hz₀_F₀ : toWeakSpace ℝ X u₀ ∈ closure (toWeakSpace ℝ X '' K₀) :=
      mem_iInter.mp hz₀ F₀
    let φ₀ : WeakDual ℝ (StrongDual ℝ X) :=
      NormedSpace.inclusionInDoubleDualWeak ℝ X (toWeakSpace ℝ X u₀)
    have hφ₀ : φ₀ ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ X ''
        (toWeakSpace ℝ X '' K₀)) :=
      mem_closure_image (NormedSpace.inclusionInDoubleDualWeak ℝ X).continuous.continuousAt hz₀_F₀
    obtain ⟨u, huK₀, huniq⟩ := TauCeti.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure hφ₀
    have hK₀_cpt : IsCompact (closure (toWeakSpace ℝ X '' K₀)) :=
      hK_weak.of_isClosed_subset isClosed_closure (hS_sub F₀)
    obtain ⟨x, σ, hσ, hx_tend⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK₀_cpt huK₀
    have hxu₀ : x = u₀ := (toWeakSpace ℝ X).injective
      ((NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).injective (huniq x σ hσ hx_tend))
    rw [hxu₀] at hx_tend
    choose G hFG hG_eq using fun n ↦ huK₀ (σ n)
    have hA_u₀ : ∀ n : ℕ, (A (u (σ n)) (u (σ n) - u₀) : ℝ) = 0 := fun n ↦ by
      rw [← hG_eq n]
      exact hu_eq (G n) _ ((G n).1.sub_mem (hu_mem (G n)) (hFG n hu₀_mem))
    have hA_y : ∀ n : ℕ, (A (u (σ n)) (u (σ n) - y) : ℝ) = 0 := fun n ↦ by
      rw [← hG_eq n]
      exact hu_eq (G n) _ ((G n).1.sub_mem (hu_mem (G n)) (hFG n hy_mem))
    have hlim_u₀ :
        Filter.limsup (fun n ↦ ((A (u (σ n)) (u (σ n) - u₀) : ℝ) : EReal)) atTop ≤ 0 := by
      simp [hA_u₀]
    have hp := hA_pseudo hx_tend hlim_u₀ y
    simp only [hA_y, EReal.coe_zero, liminf_const] at hp
    exact EReal.coe_nonpos.mp hp
  have h1 : (A u₀ w : ℝ) ≤ 0 := by simpa using hle_zero (u₀ - w)
  have h2 : -(A u₀ w : ℝ) ≤ 0 := by simpa [map_neg] using hle_zero (u₀ + w)
  rw [zero_apply]
  linarith

/-- **Brézis–Carl–Le–Motreanu Surjectivity Theorem**: let $X$ be a reflexive real Banach space
(equivalently, a real normed space whose canonical embedding into $X^{**}$ is surjective) and let
$A : X \to X^*$ be bounded, pseudomonotone, and coercive. Then $A$ is surjective: for every
$f \in X^*$, there exists $u \in X$ such that $A(u) = f$. -/
theorem exists_eq_of_isBoundedDualOp_isPseudomonotone_isCoercive
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {A : X → StrongDual ℝ X}
    (hA_bdd : IsBoundedDualOp A)
    (hA_pseudo : IsPseudomonotone A)
    (hA_coerc : IsCoerciveDualOp A)
    (f : StrongDual ℝ X) :
    ∃ u : X, A u = f := by
  obtain ⟨u, hu⟩ := exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive hrefl
    (hA_bdd.sub_const f) (hA_pseudo.sub_const f) (hA_coerc.sub_const f)
  exact ⟨u, sub_eq_zero.mp hu⟩

end Surjectivity

/-! ### Infinite-Dimensional Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private abbrev HilbSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma surjective_inclusionInDoubleDual_of_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma not_finiteDimensional_hilbSeq :
    ¬ FiniteDimensional ℝ HilbSeq := by
  intro hfin
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    refine ⟨fun n ↦ by rw [lp.norm_single (by norm_num), norm_one], fun m n hmn ↦ ?_⟩
    dsimp only
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ HilbSeq := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ HilbSeq)

section
open scoped ENNReal

private noncomputable def rightShiftSeq (x : HilbSeq) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x n

private lemma memℓp_rightShiftSeq (x : HilbSeq) :
    Memℓp (rightShiftSeq x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff (by norm_num)).mp x.2
  rw [← summable_nat_add_iff 1]
  simpa [rightShiftSeq] using hx

private noncomputable def rightShiftCLM : HilbSeq →L[ℝ] HilbSeq :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨rightShiftSeq x, memℓp_rightShiftSeq x⟩
      map_add' := fun x y ↦ lp.ext (funext fun n ↦ by
        cases n
        · change (0 : ℝ) = (0 : ℝ) + 0; norm_num
        · rfl)
      map_smul' := fun c x ↦
        lp.ext (funext fun n ↦ by cases n <;> simp [rightShiftSeq, Pi.smul_apply]) }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      have hx : Summable (fun n : ℕ ↦ ⟪x n, x n⟫_ℝ) := lp.summable_inner x x
      have hs : Summable (fun n : ℕ ↦ ⟪rightShiftSeq x n, rightShiftSeq x n⟫_ℝ) := by
        rw [← summable_nat_add_iff 1]
        simpa [rightShiftSeq] using hx
      have htsum : (∑' n : ℕ, ⟪rightShiftSeq x n, rightShiftSeq x n⟫_ℝ) =
          ∑' n : ℕ, ⟪x n, x n⟫_ℝ := by
        rw [hs.tsum_eq_zero_add]
        simp [rightShiftSeq]
      exact htsum.le)

private lemma norm_rightShiftCLM_eq (x : HilbSeq) : ‖rightShiftCLM x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hs : Summable (fun n : ℕ ↦ ⟪(rightShiftCLM x) n, (rightShiftCLM x) n⟫_ℝ) :=
    lp.summable_inner _ _
  rw [hs.tsum_eq_zero_add]
  simp [rightShiftCLM, rightShiftSeq]

private lemma rightShiftCLM_apply_zero (x : HilbSeq) : (rightShiftCLM x) 0 = 0 := rfl

private lemma rightShiftCLM_apply_succ (x : HilbSeq) (n : ℕ) :
    (rightShiftCLM x) (n + 1) = x n := rfl

end

/-- Positive infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$
(`¬ FiniteDimensional`): the nonlinear operator $A(x) = \Phi((1 + \|x\|^2) x - 2 e_0)$ is
bounded, norm-continuous, coercive, satisfies condition $(S_+)$ (hence is pseudomonotone), and
admits a nonzero solution $u \neq 0$ to $A(u) = 0$. -/
theorem exists_lpTwo_isConditionSPlus_nonlinear_nonzero_zero :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        IsBoundedDualOp A ∧ Continuous A ∧ IsConditionSPlus A ∧
          IsPseudomonotone A ∧ IsCoerciveDualOp A ∧
          ∃ u : lp (fun _ : ℕ ↦ ℝ) 2, u ≠ 0 ∧ A u = 0 := by
  let e₀ : HilbSeq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  let v₀ : HilbSeq := (2 : ℝ) • e₀
  let A : HilbSeq → StrongDual ℝ HilbSeq := fun x ↦
    InnerProductSpace.toDual ℝ HilbSeq ((1 + ‖x‖ ^ 2) • x - v₀)
  have hA_bdd : IsBoundedDualOp A := by
    intro s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    refine isBounded_iff_forall_norm_le.mpr ⟨(1 + max R 0 ^ 2) * max R 0 + ‖v₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxR : ‖x‖ ≤ max R 0 := (hR x hx).trans (le_max_left _ _)
    rw [LinearIsometryEquiv.norm_map]
    calc
      ‖(1 + ‖x‖ ^ 2) • x - v₀‖ ≤ ‖(1 + ‖x‖ ^ 2) • x‖ + ‖v₀‖ := norm_sub_le _ _
      _ = (1 + ‖x‖ ^ 2) * ‖x‖ + ‖v₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 + max R 0 ^ 2) * max R 0 + ‖v₀‖ := by gcongr
  have hA_cont : Continuous A := (InnerProductSpace.toDual ℝ HilbSeq).continuous.comp
    (((continuous_const.add (continuous_norm.pow 2)).smul continuous_id).sub continuous_const)
  have hA_splus : IsConditionSPlus A := by
    intro u u₀ hu hlim
    obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
    have hcoeff_bdd : ∀ n : ℕ, 1 ≤ 1 + ‖u n‖ ^ 2 ∧ 1 + ‖u n‖ ^ 2 ≤ 1 + max Cu 0 ^ 2 := fun n ↦ by
      have h1 : ‖u n‖ ≤ max Cu 0 := (hCu _ (mem_range_self n)).trans (le_max_left _ _)
      exact ⟨by linarith [sq_nonneg ‖u n‖], by gcongr⟩
    have h_inner_u₀ : Tendsto (fun n ↦ ⟪u₀, u n - u₀⟫_ℝ) atTop (𝓝 0) := by
      simpa [InnerProductSpace.toDual_apply_apply, inner_sub_right, sub_self] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
          (InnerProductSpace.toDual ℝ HilbSeq u₀)).sub_const ⟪u₀, u₀⟫_ℝ
    have h_err1 : Tendsto (fun n ↦ (1 + ‖u n‖ ^ 2) * ⟪u₀, u n - u₀⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
        (by simpa using h_inner_u₀.norm.const_mul (1 + max Cu 0 ^ 2))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [(hcoeff_bdd n).1])]
      exact mul_le_mul_of_nonneg_right (hcoeff_bdd n).2 (abs_nonneg _)
    have h_err2 : Tendsto (fun n ↦ ⟪v₀, u n - u₀⟫_ℝ) atTop (𝓝 0) := by
      simpa [InnerProductSpace.toDual_apply_apply, inner_sub_right, sub_self] using
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu)
          (InnerProductSpace.toDual ℝ HilbSeq v₀)).sub_const ⟪v₀, u₀⟫_ℝ
    have h_err : Tendsto (fun n ↦ (1 + ‖u n‖ ^ 2) * ⟪u₀, u n - u₀⟫_ℝ - ⟪v₀, u n - u₀⟫_ℝ)
        atTop (𝓝 0) := by simpa using h_err1.sub h_err2
    have h_sq_le : ∀ n : ℕ, ‖u n - u₀‖ ^ 2 ≤
        (A (u n) (u n - u₀) : ℝ) -
          ((1 + ‖u n‖ ^ 2) * ⟪u₀, u n - u₀⟫_ℝ - ⟪v₀, u n - u₀⟫_ℝ) := by
      intro n
      have hexp : (A (u n) (u n - u₀) : ℝ) =
          (1 + ‖u n‖ ^ 2) * ‖u n - u₀‖ ^ 2 +
            ((1 + ‖u n‖ ^ 2) * ⟪u₀, u n - u₀⟫_ℝ - ⟪v₀, u n - u₀⟫_ℝ) := by
        change ⟪(1 + ‖u n‖ ^ 2) • u n - v₀, u n - u₀⟫_ℝ = _
        have hsmul : (1 + ‖u n‖ ^ 2) • u n =
            (1 + ‖u n‖ ^ 2) • (u n - u₀) + (1 + ‖u n‖ ^ 2) • u₀ := by
          rw [← smul_add, sub_add_cancel]
        rw [hsmul, add_sub_assoc, inner_add_left, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left]
        simp only [← real_inner_self_eq_norm_sq]
      rw [hexp, add_sub_cancel_right]
      exact le_mul_of_one_le_left (sq_nonneg _) (hcoeff_bdd n).1
    have h_sq_bdd : BddAbove (Set.range (fun n ↦ ‖u n - u₀‖ ^ 2)) := by
      refine ⟨(max Cu 0 + ‖u₀‖) ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact sq_le_sq' (by linarith [norm_nonneg (u n - u₀), norm_nonneg u₀, le_max_right Cu 0])
        ((norm_sub_le _ _).trans
          (add_le_add ((hCu _ (mem_range_self n)).trans (le_max_left _ _)) le_rfl))
    have h_sq_below : BddBelow (Set.range (fun n ↦ ‖u n - u₀‖ ^ 2)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact sq_nonneg _⟩
    have hsq_u : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖u n - u₀‖ ^ 2) :=
      _root_.BddAbove.isBoundedUnder_of_range h_sq_bdd
    have hsq_l : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ ‖u n - u₀‖ ^ 2) :=
      _root_.BddBelow.isBoundedUnder_of_range h_sq_below
    have h_sq_limsup_e : Filter.limsup (fun n ↦ ((‖u n - u₀‖ ^ 2 : ℝ) : EReal)) atTop ≤ 0 := by
      refine ereal_limsup_sub_le_zero_of_tendsto_zero (fun n ↦ ‖u n - u₀‖ ^ 2)
        (by simpa using h_err.neg) ?_
      refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans hlim
      exact EReal.coe_le_coe_iff.mpr (by linarith [h_sq_le n])
    have h_sq_limsup : Filter.limsup (fun n ↦ ‖u n - u₀‖ ^ 2) atTop ≤ 0 := by
      rw [ereal_limsup_coe_eq h_sq_bdd h_sq_below] at h_sq_limsup_e
      exact EReal.coe_le_coe_iff.mp h_sq_limsup_e
    have h_sq_liminf : 0 ≤ Filter.liminf (fun n ↦ ‖u n - u₀‖ ^ 2) atTop :=
      le_liminf_of_le hsq_u.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hle := liminf_le_limsup hsq_u hsq_l
    have h_sq_tend : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) :=
      le_nhds_of_limsSup_eq_limsInf hsq_u hsq_l
        (le_antisymm h_sq_limsup (h_sq_liminf.trans hle))
        (le_antisymm (hle.trans h_sq_limsup) h_sq_liminf)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h_sq_tend
  have hA_pseudo : IsPseudomonotone A :=
    IsPseudomonotone.of_continuous_of_isConditionSPlus hA_cont hA_splus
  have hA_coerc : IsCoerciveDualOp A := by
    rw [isCoerciveDualOp_iff, Filter.hasBasis_cobounded_norm.tendsto_iff atTop_basis]
    intro M _
    refine ⟨max (M + ‖v₀‖) 1, trivial, fun x hx ↦ ?_⟩
    rw [Set.mem_Ici]
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hx)
    have hinner : (A x x : ℝ) = (1 + ‖x‖ ^ 2) * ‖x‖ ^ 2 - ⟪v₀, x⟫_ℝ := by
      change ⟪(1 + ‖x‖ ^ 2) • x - v₀, x⟫_ℝ = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪v₀, x⟫_ℝ ≤ ‖v₀‖ * ‖x‖ := real_inner_le_norm v₀ x
    have hdiv : ‖x‖ - ‖v₀‖ ≤ (A x x : ℝ) / ‖x‖ := by
      rw [le_div_iff₀ hx_pos, hinner]
      nlinarith [sq_nonneg ‖x‖, norm_nonneg v₀]
    linarith [(le_max_left (M + ‖v₀‖) 1).trans hx]
  obtain ⟨u, hu⟩ := exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive
    surjective_inclusionInDoubleDual_of_hilbert hA_bdd hA_pseudo hA_coerc
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have hev := DFunLike.congr_fun hu e₀
    change ⟪(1 + ‖(0 : HilbSeq)‖ ^ 2) • (0 : HilbSeq) - v₀, e₀⟫_ℝ = 0 at hev
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      smul_zero, zero_sub, inner_neg_left, real_inner_smul_left, v₀,
      real_inner_self_eq_norm_sq] at hev
    rw [show ‖e₀‖ = 1 by rw [lp.norm_single (by norm_num), norm_one]] at hev
    norm_num at hev
  exact ⟨not_finiteDimensional_hilbSeq, A, hA_bdd, hA_cont, hA_splus, hA_pseudo, hA_coerc,
    u, hu_ne, hu⟩

/-- Sharpness of coercivity in `exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive`: on
$\ell^2(\mathbb{N})$, $A(x) = \Phi(\exp(\langle e_0, x \rangle) e_0)$ is bounded, monotone,
norm-continuous, and pseudomonotone, yet fails coercivity and has no zero. -/
theorem exists_lpTwo_pseudomonotone_not_coercive_no_zero :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        IsBoundedDualOp A ∧ IsDualMonotoneOp A ∧ Continuous A ∧
          IsPseudomonotone A ∧ ¬ IsCoerciveDualOp A ∧
          ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, A u ≠ 0 := by
  let e₀ : HilbSeq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  let A : HilbSeq → StrongDual ℝ HilbSeq := fun x ↦
    InnerProductSpace.toDual ℝ HilbSeq (Real.exp ⟪e₀, x⟫_ℝ • e₀)
  have hA_bdd : IsBoundedDualOp A := by
    intro s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (max R 0), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      he₀_norm, mul_one, Real.exp_le_exp]
    exact (real_inner_le_norm e₀ x).trans
      (by rw [he₀_norm, one_mul]; exact (hR x hx).trans (le_max_left _ _))
  have hA_mono : IsDualMonotoneOp A := by
    intro x y
    simp only [sub_apply, A, InnerProductSpace.toDual_apply_apply]
    rw [← inner_sub_left, ← sub_smul, real_inner_smul_left, inner_sub_right]
    rcases le_total ⟪e₀, y⟫_ℝ ⟪e₀, x⟫_ℝ with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)) (sub_nonneg.mpr hxy)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hyx)) (sub_nonpos.mpr hyx)
  have hA_cont : Continuous A := (InnerProductSpace.toDual ℝ HilbSeq).continuous.comp
    ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul continuous_const)
  have hA_pseudo : IsPseudomonotone A :=
    hA_mono.isPseudomonotone_of_hemicontinuous hA_bdd (IsHemicontinuousDualOp.of_continuous hA_cont)
  have hA_no_zero : ∀ u : HilbSeq, A u ≠ 0 := by
    intro u hu
    have hev := DFunLike.congr_fun hu e₀
    change ⟪Real.exp ⟪e₀, u⟫_ℝ • e₀, e₀⟫_ℝ = (0 : StrongDual ℝ HilbSeq) e₀ at hev
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one,
      zero_apply] at hev
    exact (Real.exp_pos ⟪e₀, u⟫_ℝ).ne' hev
  have hA_not_coerc : ¬ IsCoerciveDualOp A := fun hcoerc ↦
    let ⟨u, hu⟩ := exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive
      surjective_inclusionInDoubleDual_of_hilbert hA_bdd hA_pseudo hcoerc
    hA_no_zero u hu
  exact ⟨not_finiteDimensional_hilbSeq, A, hA_bdd, hA_mono, hA_cont, hA_pseudo,
    hA_not_coerc, hA_no_zero⟩

/-- Sharpness of pseudomonotonicity in
`exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive`: on $\ell^2(\mathbb{N})$, the
norm-continuous, bounded, coercive shift-perturbed operator
$A(x) = \Phi((1 - \min(1, \|x\|)) e_0 + \max(0, \|x\| - 1) x + \tfrac{1}{2} S x)$ is not
pseudomonotone and admits no zero. -/
theorem exists_lpTwo_continuous_coercive_not_pseudomonotone_no_zero :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        IsBoundedDualOp A ∧ Continuous A ∧ IsCoerciveDualOp A ∧
          ¬ IsPseudomonotone A ∧ ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, A u ≠ 0 := by
  let e₀ : HilbSeq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  let G : HilbSeq → HilbSeq := fun x ↦
    (1 - min 1 ‖x‖) • e₀ + max 0 (‖x‖ - 1) • x + (1 / 2 : ℝ) • rightShiftCLM x
  let A : HilbSeq → StrongDual ℝ HilbSeq := fun x ↦
    InnerProductSpace.toDual ℝ HilbSeq (G x)
  have hA_bdd : IsBoundedDualOp A := by
    intro s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    let M : ℝ := max R 0
    refine isBounded_iff_forall_norm_le.mpr ⟨1 + M ^ 2 + M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxM : ‖x‖ ≤ M := (hR x hx).trans (le_max_left _ _)
    rw [LinearIsometryEquiv.norm_map]
    have h1 : ‖(1 - min 1 ‖x‖) • e₀‖ ≤ 1 := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [min_le_left (1 : ℝ) ‖x‖],
        by linarith [le_min (zero_le_one' ℝ) (norm_nonneg x)]⟩
    have h2 : ‖max 0 (‖x‖ - 1) • x‖ ≤ M ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _), sq]
      exact mul_le_mul (max_le (le_max_right R 0) (by linarith)) hxM (norm_nonneg x)
        (le_max_right R 0)
    have h3 : ‖(1 / 2 : ℝ) • rightShiftCLM x‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_rightShiftCLM_eq]
      linarith [norm_nonneg x]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hA_cont : Continuous A := (InnerProductSpace.toDual ℝ HilbSeq).continuous.comp
    ((((continuous_const.sub (continuous_const.min continuous_norm)).smul continuous_const).add
      ((continuous_const.max (continuous_norm.sub continuous_const)).smul continuous_id)).add
      (rightShiftCLM.continuous.const_smul (1 / 2 : ℝ)))
  have hA_coerc : IsCoerciveDualOp A := by
    rw [isCoerciveDualOp_iff, Filter.hasBasis_cobounded_norm.tendsto_iff atTop_basis]
    intro M _
    refine ⟨max (M + 2) 2, trivial, fun x hx ↦ ?_⟩
    rw [Set.mem_Ici]
    have hx2 : 2 ≤ ‖x‖ := (le_max_right _ _).trans hx
    have hx_pos : 0 < ‖x‖ := by linarith
    have hGx : G x = (‖x‖ - 1) • x + (1 / 2 : ℝ) • rightShiftCLM x := by
      simp [G, min_eq_left (by linarith : 1 ≤ ‖x‖), max_eq_right (by linarith : 0 ≤ ‖x‖ - 1)]
    have hinner : (A x x : ℝ) = (‖x‖ - 1) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ⟪rightShiftCLM x, x⟫_ℝ := by
      change ⟪G x, x⟫_ℝ = _
      rw [hGx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hcs : -‖x‖ ^ 2 ≤ ⟪rightShiftCLM x, x⟫_ℝ := by
      have h1 := abs_real_inner_le_norm (rightShiftCLM x) x
      rw [norm_rightShiftCLM_eq, ← sq] at h1
      linarith [(abs_le.mp h1).1]
    have hdiv : ‖x‖ - 2 ≤ (A x x : ℝ) / ‖x‖ := by
      rw [le_div_iff₀ hx_pos, hinner]
      have hmul : (‖x‖ - 2) * ‖x‖ ≤ (‖x‖ - 3 / 2) * ‖x‖ ^ 2 := by
        have h1 : (‖x‖ - 2) * ‖x‖ ≤ (‖x‖ - 3 / 2) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
        have h2 : (‖x‖ - 3 / 2) * ‖x‖ ≤ (‖x‖ - 3 / 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        exact h1.trans h2
      linarith
    linarith [(le_max_left (M + 2) 2).trans hx]
  have hA_no_zero : ∀ u : HilbSeq, A u ≠ 0 := by
    intro u hu
    have hGu : G u = 0 := (InnerProductSpace.toDual ℝ HilbSeq).injective (by simpa [A] using hu)
    rcases le_or_gt ‖u‖ 1 with hu1 | hu1
    · have hGu' : (1 - ‖u‖) • e₀ + (1 / 2 : ℝ) • rightShiftCLM u = 0 := by
        simpa [G, min_eq_right hu1, max_eq_left (by linarith : ‖u‖ - 1 ≤ 0)] using hGu
      have h0 : ((1 - ‖u‖) • e₀ + (1 / 2 : ℝ) • rightShiftCLM u) 0 = 0 := by rw [hGu']; rfl
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rightShiftCLM_apply_zero, mul_zero, add_zero, e₀, lp.single_apply,
        Pi.single_eq_same, mul_one] at h0
      have hu_norm : ‖u‖ = 1 := by linarith
      rw [hu_norm, sub_self, zero_smul, zero_add] at hGu'
      have hshift_zero : rightShiftCLM u = 0 := (smul_eq_zero.mp hGu').resolve_left (by norm_num)
      have hu_zero : u = 0 := lp.ext (funext fun n ↦ by
        rw [← rightShiftCLM_apply_succ u n, hshift_zero]; rfl)
      rw [hu_zero, norm_zero] at hu_norm
      norm_num at hu_norm
    · have hGu' : (‖u‖ - 1) • u + (1 / 2 : ℝ) • rightShiftCLM u = 0 := by
        simpa [G, min_eq_left hu1.le, max_eq_right (by linarith : 0 ≤ ‖u‖ - 1)] using hGu
      have hnorm_eq : ‖(‖u‖ - 1) • u‖ = ‖-((1 / 2 : ℝ) • rightShiftCLM u)‖ :=
        congrArg norm (eq_neg_of_add_eq_zero_left hGu')
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by positivity), norm_rightShiftCLM_eq] at hnorm_eq
      have hcoeff : ‖u‖ - 1 = 1 / 2 := mul_right_cancel₀ (by linarith : 0 < ‖u‖).ne' hnorm_eq
      rw [hcoeff, ← smul_add] at hGu'
      have hsum_zero : u + rightShiftCLM u = 0 := (smul_eq_zero.mp hGu').resolve_left (by norm_num)
      have hcoord_zero : ∀ n : ℕ, u n = 0 := fun n ↦ by
        induction n with
        | zero =>
          have h0 : (u + rightShiftCLM u) 0 = 0 := by rw [hsum_zero]; rfl
          simpa [rightShiftCLM_apply_zero] using h0
        | succ k ih =>
          have hk : (u + rightShiftCLM u) (k + 1) = 0 := by rw [hsum_zero]; rfl
          simp only [lp.coeFn_add, Pi.add_apply, rightShiftCLM_apply_succ, ih, add_zero] at hk
          exact hk
      have hu_zero : u = 0 := lp.ext (funext hcoord_zero)
      rw [hu_zero, norm_zero] at hu1
      linarith
  have hA_not_pseudo : ¬ IsPseudomonotone A := fun hpseudo ↦
    let ⟨u, hu⟩ := exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive
      surjective_inclusionInDoubleDual_of_hilbert hA_bdd hpseudo hA_coerc
    hA_no_zero u hu
  exact ⟨not_finiteDimensional_hilbSeq, A, hA_bdd, hA_cont, hA_coerc, hA_not_pseudo, hA_no_zero⟩

/-- Sharpness of continuity/hemicontinuity in
`exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive`: on $\ell^2(\mathbb{N})$, the
discontinuous operator $A(0) = \Phi(e_0)$, $A(x) = \Phi(x)$ ($x \neq 0$) is bounded and coercive,
yet fails continuity and pseudomonotonicity and admits no zero. -/
theorem exists_lpTwo_coercive_not_continuous_no_zero :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        IsBoundedDualOp A ∧ IsCoerciveDualOp A ∧
          ¬ Continuous A ∧ ¬ IsPseudomonotone A ∧
          ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, A u ≠ 0 := by
  classical
  let e₀ : HilbSeq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  let A : HilbSeq → StrongDual ℝ HilbSeq := fun x ↦
    if x = 0 then InnerProductSpace.toDual ℝ HilbSeq e₀
    else InnerProductSpace.toDual ℝ HilbSeq x
  have hA_bdd : IsBoundedDualOp A := by
    intro s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simp only [A, hx0, ↓reduceIte, LinearIsometryEquiv.norm_map, he₀_norm]
      exact le_max_right R 1
    · simp only [A, hx0, ↓reduceIte, LinearIsometryEquiv.norm_map]
      exact (hR x hx).trans (le_max_left R 1)
  have hA_coerc : IsCoerciveDualOp A := by
    rw [isCoerciveDualOp_iff, Filter.hasBasis_cobounded_norm.tendsto_iff atTop_basis]
    intro M _
    refine ⟨max M 1, trivial, fun x hx ↦ ?_⟩
    rw [Set.mem_Ici]
    have hx1 : 1 ≤ ‖x‖ := (le_max_right M 1).trans hx
    have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx1; norm_num at hx1
    have hinner : (A x x : ℝ) = ‖x‖ ^ 2 := by
      simp only [A, hx0, ↓reduceIte, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq]
    rw [hinner, sq, mul_div_cancel_right₀ _ (by linarith)]
    exact (le_max_left M 1).trans hx
  have hA_no_zero : ∀ u : HilbSeq, A u ≠ 0 := by
    intro u hu
    by_cases hu0 : u = 0
    · simp only [A, hu0, ↓reduceIte] at hu
      have hev := DFunLike.congr_fun hu e₀
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, he₀_norm,
        one_pow, zero_apply] at hev
      norm_num at hev
    · simp only [A, hu0, ↓reduceIte] at hu
      have hev := DFunLike.congr_fun hu u
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq,
        zero_apply] at hev
      exact hu0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hev))
  have hA_not_pseudo : ¬ IsPseudomonotone A := fun hpseudo ↦
    let ⟨u, hu⟩ := exists_zero_of_isBoundedDualOp_isPseudomonotone_isCoercive
      surjective_inclusionInDoubleDual_of_hilbert hA_bdd hpseudo hA_coerc
    hA_no_zero u hu
  have hA_not_cont : ¬ Continuous A := by
    intro hcont
    let u : ℕ → HilbSeq := fun n ↦ (1 / ((n : ℝ) + 1)) • e₀
    have hu_tend : Tendsto u atTop (𝓝 0) := by
      have hnorm_u : (fun n : ℕ ↦ ‖u n - 0‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
        funext fun n ↦ by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
      rw [tendsto_iff_norm_sub_tendsto_zero, hnorm_u]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hev_tend : Tendsto (fun n ↦ (A (u n) e₀ : ℝ)) atTop (𝓝 (A 0 e₀ : ℝ)) :=
      ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.tendsto (A 0)).comp
        ((hcont.tendsto 0).comp hu_tend)
    have hA0 : (A 0 e₀ : ℝ) = 1 := by
      dsimp only [A]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have hAn : (fun n : ℕ ↦ (A (u n) e₀ : ℝ)) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n
      have hun0 : u n ≠ 0 := by
        intro h
        have hn : ‖u n‖ = 0 := by rw [h, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one] at hn
        exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne' hn
      dsimp only [A]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hun0 h)]
      simp only [u]
      rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
        he₀_norm, one_pow, mul_one]
    rw [hA0, hAn] at hev_tend
    have hlim_eq : (0 : ℝ) = 1 :=
      tendsto_nhds_unique tendsto_one_div_add_atTop_nhds_zero_nat hev_tend
    norm_num at hlim_eq
  exact ⟨not_finiteDimensional_hilbSeq, A, hA_bdd, hA_coerc, hA_not_cont, hA_not_pseudo,
    hA_no_zero⟩

end Witnesses

end MonotoneOperator
