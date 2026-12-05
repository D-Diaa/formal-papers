module

public import PaperLib.Algebra.Divisibility.Garside
public import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Left-Greedy and Right-Greedy Normal Forms in Garside Monoids

This module develops the canonical left-greedy and right-greedy Garside normal-form theory for
Garside monoids and their enveloping groups of fractions following Elrifai--Morton (1994),
Dehornoy--Paris (1999), and Dehornoy (2002). All results are proved under standard Lean axioms.

## Main declarations

- `Dynamics.SoficSturmianGarside.GarsideMonoid`, `toIsGarsideMonoid`,
  `nonempty_of_isGarsideMonoid`, `delta_ne_one_iff_nontrivial`, `rightComplement`,
  `leftComplement`, `garsideConjEquiv`, `garsideConjPow`, `garsideGroupConjAut`: explicit Garside
  monoid structure, bounded divisibility lattice properties, complements in `[1, Δ]`, injective
  enveloping-group embedding, and Garside conjugation automorphisms.
- `Dynamics.SoficSturmianGarside.leftGreedyHead`, `IsLeftGreedyNormalForm`,
  `garside_uniqueLeftGreedyNormalForm`, `rightGreedyTail`, `IsRightGreedyNormalForm`,
  `garside_uniqueRightGreedyNormalForm`: existence and uniqueness of canonical left-greedy and
  right-greedy normal forms in `M` and `Semigroup.EnvelopingGroup M`.

See companion module `ElrifaiMortonConjugacy` for the decidable word problem and Elrifai--Morton
cycling/decycling super-summit-set conjugacy theory. -/

public section

universe u

namespace Dynamics.SoficSturmianGarside

open Monoid

/-- Explicit Garside structure data on a monoid `M` specifying a Garside element `delta`,
Gaussianity, balance of `delta`, finiteness of `[1, delta]`, and generation of `M` by `[1, delta]`.
-/
@[ext]
structure GarsideMonoid (M : Type u) [Monoid M] where
  /-- The chosen Garside element $\Delta \in M$. -/
  delta : M
  /-- `M` is a Gaussian monoid. -/
  isGaussian : Monoid.IsGaussianMonoid M
  /-- Left and right divisors of `delta` coincide. -/
  isBalanced_delta : Monoid.IsBalanced delta
  /-- The set of simple elements `[1, delta]` is finite. -/
  finite_leftDivisors_delta : (Monoid.leftDivisors delta).Finite
  /-- Simple elements generate `M` as a submonoid. -/
  closure_leftDivisors_delta : Submonoid.closure (Monoid.leftDivisors delta) = ⊤

section BasicData

variable {M : Type u} [Monoid M]

/-- Forgetful conversion from `GarsideMonoid M` to `Monoid.IsGarsideMonoid M`. -/
theorem GarsideMonoid.toIsGarsideMonoid (G : GarsideMonoid M) :
    Monoid.IsGarsideMonoid M :=
  (Monoid.isGarsideMonoid_iff M).mpr
    ⟨G.isGaussian, G.delta, G.isBalanced_delta, G.finite_leftDivisors_delta,
      G.closure_leftDivisors_delta⟩

/-- Every Garside monoid admits a `GarsideMonoid M` witness. -/
theorem nonempty_of_isGarsideMonoid (hM : Monoid.IsGarsideMonoid M) :
    Nonempty (GarsideMonoid M) := by
  rcases (Monoid.isGarsideMonoid_iff M).mp hM with ⟨hG, Δ, hbal, hfin, hgen⟩
  exact ⟨⟨Δ, hG, hbal, hfin, hgen⟩⟩

/-- In a Garside monoid, `G.delta ≠ 1` if and only if `M` is nontrivial. -/
theorem delta_ne_one_iff_nontrivial (G : GarsideMonoid M) : G.delta ≠ 1 ↔ Nontrivial M := by
  have hunit := G.isGaussian.isAtomic.hasNoNontrivialUnit
  refine ⟨fun h ↦ ⟨⟨G.delta, 1, h⟩⟩, fun _ h1 ↦ ?_⟩
  have hsub : Monoid.leftDivisors G.delta = {1} := by
    ext x; rw [Monoid.mem_leftDivisors_iff, h1, Monoid.leftDvd_one_iff hunit]; rfl
  have hcl : Submonoid.closure (Monoid.leftDivisors G.delta) = ⊥ := by
    rw [hsub, Submonoid.closure_singleton_one]
  rw [G.closure_leftDivisors_delta] at hcl
  rcases exists_pair_ne M with ⟨x, y, hxy⟩
  have hx : x ∈ (⊥ : Submonoid M) := hcl ▸ Submonoid.mem_top x
  have hy : y ∈ (⊥ : Submonoid M) := hcl ▸ Submonoid.mem_top y
  rw [Submonoid.mem_bot] at hx hy; exact hxy (hx.trans hy.symm)

/-- A Gaussian monoid has no nontrivial units. -/
theorem hasNoNontrivialUnit (G : GarsideMonoid M) : Monoid.HasNoNontrivialUnit M :=
  G.isGaussian.isAtomic.hasNoNontrivialUnit

private theorem GarsideMonoid.leftCancel (G : GarsideMonoid M) : IsLeftCancelMul M :=
  G.isGaussian.isCancelMul.toIsLeftCancelMul

private theorem GarsideMonoid.rightCancel (G : GarsideMonoid M) : IsRightCancelMul M :=
  G.isGaussian.isCancelMul.toIsRightCancelMul

private theorem GarsideMonoid.cancelMul (G : GarsideMonoid M) : IsCancelMul M :=
  G.isGaussian.isCancelMul

/-- Left divisibility by `leftGcd x y` characterizes common left divisors. -/
theorem leftDvd_leftGcd_iff (G : GarsideMonoid M) (z x y : M) :
    Monoid.LeftDvd z (Monoid.leftGcd x y) ↔ Monoid.LeftDvd z x ∧ Monoid.LeftDvd z y :=
  let h := (G.isGaussian.hasLeftGcd x y).isLeftGcd_leftGcd
  ⟨fun hz ↦ ⟨Monoid.leftDvd_trans hz h.1, Monoid.leftDvd_trans hz h.2.1⟩,
    fun hz ↦ h.2.2 z hz.1 hz.2⟩

/-- `leftGcd x y` left-divides `x`. -/
theorem leftDvd_leftGcd_left (G : GarsideMonoid M) (x y : M) :
    Monoid.LeftDvd (Monoid.leftGcd x y) x := (G.isGaussian.hasLeftGcd x y).isLeftGcd_leftGcd.1

/-- `leftGcd x y` left-divides `y`. -/
theorem leftDvd_leftGcd_right (G : GarsideMonoid M) (x y : M) :
    Monoid.LeftDvd (Monoid.leftGcd x y) y := (G.isGaussian.hasLeftGcd x y).isLeftGcd_leftGcd.2.1

/-- `leftGcd` is commutative in a Garside monoid. -/
theorem leftGcd_comm (G : GarsideMonoid M) (x y : M) :
    Monoid.leftGcd x y = Monoid.leftGcd y x := by
  have _ := G.leftCancel
  exact ((G.isGaussian.hasLeftGcd x y).isLeftGcd_leftGcd.symm.leftGcd_eq
    (hasNoNontrivialUnit G)).symm

/-- `leftGcd x x = x`. -/
theorem leftGcd_self (G : GarsideMonoid M) (x : M) : Monoid.leftGcd x x = x := by
  have _ := G.leftCancel; exact (Monoid.isLeftGcd_self x).leftGcd_eq (hasNoNontrivialUnit G)

/-- `leftGcd 1 x = 1`. -/
theorem leftGcd_one_left (G : GarsideMonoid M) (x : M) : Monoid.leftGcd 1 x = 1 := by
  have _ := G.leftCancel
  exact (Monoid.one_leftDvd x).isLeftGcd.leftGcd_eq (hasNoNontrivialUnit G)

/-- `leftGcd x 1 = 1`. -/
theorem leftGcd_one_right (G : GarsideMonoid M) (x : M) : Monoid.leftGcd x 1 = 1 := by
  rw [leftGcd_comm G x 1, leftGcd_one_left G x]

/-- `leftGcd x y = x ↔ LeftDvd x y`. -/
theorem leftGcd_eq_left_iff (G : GarsideMonoid M) {x y : M} :
    Monoid.leftGcd x y = x ↔ Monoid.LeftDvd x y := by
  have _ := G.leftCancel
  exact ⟨fun h ↦ h ▸ leftDvd_leftGcd_right G x y,
    fun h ↦ h.isLeftGcd.leftGcd_eq (hasNoNontrivialUnit G)⟩

/-- Left multiplication distributes over `leftGcd`. -/
theorem leftGcd_mul_left (G : GarsideMonoid M) (z x y : M) :
    Monoid.leftGcd (z * x) (z * y) = z * Monoid.leftGcd x y := by
  have _ := G.leftCancel
  rcases (leftDvd_leftGcd_iff G z (z * x) (z * y)).mpr
      ⟨Monoid.leftDvd_mul_right z x, Monoid.leftDvd_mul_right z y⟩ with ⟨d, hd⟩
  have hdx := (Monoid.leftDvd_mul_left_iff z d x).mp (hd ▸ leftDvd_leftGcd_left G (z * x) (z * y))
  have hdy := (Monoid.leftDvd_mul_left_iff z d y).mp (hd ▸ leftDvd_leftGcd_right G (z * x) (z * y))
  refine hd.trans (Monoid.leftDvd_antisymm (hasNoNontrivialUnit G)
    (((leftDvd_leftGcd_iff G d x y).mpr ⟨hdx, hdy⟩).mul_left z) ?_)
  rw [← hd, leftDvd_leftGcd_iff G]
  exact ⟨(leftDvd_leftGcd_left G x y).mul_left z, (leftDvd_leftGcd_right G x y).mul_left z⟩

/-- `rightLcm x y` characterizes common right multiples under left divisibility. -/
theorem rightLcm_leftDvd_iff (G : GarsideMonoid M) (x y z : M) :
    Monoid.LeftDvd (Monoid.rightLcm x y) z ↔ Monoid.LeftDvd x z ∧ Monoid.LeftDvd y z :=
  let h := (G.isGaussian.hasRightLcm x y).isRightLcm_rightLcm
  ⟨fun hz ↦ ⟨Monoid.leftDvd_trans h.1 hz, Monoid.leftDvd_trans h.2.1 hz⟩,
    fun hz ↦ h.2.2 z hz.1 hz.2⟩

/-- `x` left-divides `rightLcm x y`. -/
theorem leftDvd_rightLcm_left (G : GarsideMonoid M) (x y : M) :
    Monoid.LeftDvd x (Monoid.rightLcm x y) := (G.isGaussian.hasRightLcm x y).isRightLcm_rightLcm.1

/-- `y` left-divides `rightLcm x y`. -/
theorem leftDvd_rightLcm_right (G : GarsideMonoid M) (x y : M) :
    Monoid.LeftDvd y (Monoid.rightLcm x y) := (G.isGaussian.hasRightLcm x y).isRightLcm_rightLcm.2.1

/-- `rightLcm` is commutative in a Garside monoid. -/
theorem rightLcm_comm (G : GarsideMonoid M) (x y : M) :
    Monoid.rightLcm x y = Monoid.rightLcm y x := by
  have _ := G.leftCancel
  exact ((G.isGaussian.hasRightLcm x y).isRightLcm_rightLcm.symm.rightLcm_eq
    (hasNoNontrivialUnit G)).symm

/-- Left multiplication distributes over `rightLcm`. -/
theorem rightLcm_mul_left (G : GarsideMonoid M) (z x y : M) :
    Monoid.rightLcm (z * x) (z * y) = z * Monoid.rightLcm x y := by
  have _ := G.leftCancel
  rcases Monoid.leftDvd_trans (Monoid.leftDvd_mul_right z x)
      (leftDvd_rightLcm_left G (z * x) (z * y)) with ⟨m, hm⟩
  have hxm := (Monoid.leftDvd_mul_left_iff z x m).mp (hm ▸ leftDvd_rightLcm_left G (z * x) (z * y))
  have hym := (Monoid.leftDvd_mul_left_iff z y m).mp (hm ▸ leftDvd_rightLcm_right G (z * x) (z * y))
  refine hm.trans (Monoid.leftDvd_antisymm (hasNoNontrivialUnit G) ?_
    (((rightLcm_leftDvd_iff G x y m).mpr ⟨hxm, hym⟩).mul_left z))
  rw [← hm, rightLcm_leftDvd_iff G]
  exact ⟨(leftDvd_rightLcm_left G x y).mul_left z, (leftDvd_rightLcm_right G x y).mul_left z⟩

/-- `rightGcd x y` characterizes common right divisors. -/
theorem rightDvd_rightGcd_iff (G : GarsideMonoid M) (x y z : M) :
    Monoid.RightDvd (Monoid.rightGcd x y) z ↔ Monoid.RightDvd x z ∧ Monoid.RightDvd y z :=
  let h := (G.isGaussian.hasRightGcd x y).isRightGcd_rightGcd
  ⟨fun hz ↦ ⟨Monoid.rightDvd_trans h.1 hz, Monoid.rightDvd_trans h.2.1 hz⟩,
    fun hz ↦ h.2.2 z hz.1 hz.2⟩

/-- `leftLcm x y` characterizes common left multiples. -/
theorem leftLcm_rightDvd_iff (G : GarsideMonoid M) (z x y : M) :
    Monoid.RightDvd z (Monoid.leftLcm x y) ↔ Monoid.RightDvd z x ∧ Monoid.RightDvd z y :=
  let h := (G.isGaussian.hasLeftLcm x y).isLeftLcm_leftLcm
  ⟨fun hz ↦ ⟨Monoid.rightDvd_trans hz h.1, Monoid.rightDvd_trans hz h.2.1⟩,
    fun hz ↦ h.2.2 z hz.1 hz.2⟩

/-- Right multiplication distributes over `rightGcd`. -/
theorem rightGcd_mul_right (G : GarsideMonoid M) (x y z : M) :
    Monoid.rightGcd (x * z) (y * z) = Monoid.rightGcd x y * z := by
  have _ := G.rightCancel
  rcases (rightDvd_rightGcd_iff G (x * z) (y * z) z).mpr
      ⟨Monoid.rightDvd_mul_left x z, Monoid.rightDvd_mul_left y z⟩ with ⟨d, hd⟩
  have hg' := (G.isGaussian.hasRightGcd (x * z) (y * z)).isRightGcd_rightGcd
  refine hd.trans (Monoid.rightDvd_antisymm (hasNoNontrivialUnit G) ?_
    (((rightDvd_rightGcd_iff G x y d).mpr ⟨(Monoid.rightDvd_mul_right_iff x d z).mp (hd ▸ hg'.1),
      (Monoid.rightDvd_mul_right_iff y d z).mp (hd ▸ hg'.2.1)⟩).mul_right z))
  rw [← hd, rightDvd_rightGcd_iff G]
  have hg := (G.isGaussian.hasRightGcd x y).isRightGcd_rightGcd
  exact ⟨hg.1.mul_right z, hg.2.1.mul_right z⟩

/-- `1` is a simple element in `G`. -/
theorem one_mem_leftDivisors_delta (G : GarsideMonoid M) :
    (1 : M) ∈ Monoid.leftDivisors G.delta :=
      (Monoid.mem_leftDivisors_iff).mpr (Monoid.one_leftDvd _)

/-- `G.delta` is a simple element in `G`. -/
theorem delta_mem_leftDivisors_delta (G : GarsideMonoid M) :
    G.delta ∈ Monoid.leftDivisors G.delta :=
      (Monoid.mem_leftDivisors_iff).mpr (Monoid.leftDvd_refl _)

/-- Membership in `leftDivisors G.delta` equals right divisibility of `G.delta`. -/
theorem mem_leftDivisors_delta_iff_rightDvd (G : GarsideMonoid M) {s : M} :
    s ∈ Monoid.leftDivisors G.delta ↔ Monoid.RightDvd G.delta s := by
  rw [Monoid.mem_leftDivisors_iff]; exact G.isBalanced_delta.leftDvd_iff_rightDvd s

/-- Left factors of simple elements are simple. -/
theorem left_mem_leftDivisors_of_mul_mem (G : GarsideMonoid M) {a b : M}
    (hab : a * b ∈ Monoid.leftDivisors G.delta) : a ∈ Monoid.leftDivisors G.delta :=
  (Monoid.mem_leftDivisors_iff).mpr
    (Monoid.leftDvd_trans (Monoid.leftDvd_mul_right a b) ((Monoid.mem_leftDivisors_iff).mp hab))

/-- Right factors of simple elements are simple. -/
theorem right_mem_leftDivisors_of_mul_mem (G : GarsideMonoid M) {a b : M}
    (hab : a * b ∈ Monoid.leftDivisors G.delta) : b ∈ Monoid.leftDivisors G.delta :=
  (mem_leftDivisors_delta_iff_rightDvd G).mpr (Monoid.rightDvd_trans
    ((mem_leftDivisors_delta_iff_rightDvd G).mp hab) (Monoid.rightDvd_mul_left a b))

/-- `[1, G.delta]` is closed under `leftGcd`. -/
theorem leftGcd_mem_leftDivisors_left (G : GarsideMonoid M) {a : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (b : M) :
    Monoid.leftGcd a b ∈ Monoid.leftDivisors G.delta :=
  (Monoid.mem_leftDivisors_iff).mpr
    (Monoid.leftDvd_trans (leftDvd_leftGcd_left G a b) ((Monoid.mem_leftDivisors_iff).mp ha))

/-- `[1, G.delta]` is closed under `rightLcm`. -/
theorem rightLcm_mem_leftDivisors (G : GarsideMonoid M) {a b : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (hb : b ∈ Monoid.leftDivisors G.delta) :
    Monoid.rightLcm a b ∈ Monoid.leftDivisors G.delta :=
  (Monoid.mem_leftDivisors_iff).mpr ((rightLcm_leftDvd_iff G a b G.delta).mpr
    ⟨(Monoid.mem_leftDivisors_iff).mp ha, (Monoid.mem_leftDivisors_iff).mp hb⟩)

/-- `[1, G.delta]` is closed under `rightGcd`. -/
theorem rightGcd_mem_leftDivisors_left (G : GarsideMonoid M) {a : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (b : M) :
    Monoid.rightGcd a b ∈ Monoid.leftDivisors G.delta :=
  (mem_leftDivisors_delta_iff_rightDvd G).mpr (Monoid.rightDvd_trans
    ((mem_leftDivisors_delta_iff_rightDvd G).mp ha)
    (G.isGaussian.hasRightGcd a b).isRightGcd_rightGcd.1)

/-- `[1, G.delta]` is closed under `leftLcm`. -/
theorem leftLcm_mem_leftDivisors (G : GarsideMonoid M) {a b : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (hb : b ∈ Monoid.leftDivisors G.delta) :
    Monoid.leftLcm a b ∈ Monoid.leftDivisors G.delta :=
  (mem_leftDivisors_delta_iff_rightDvd G).mpr ((leftLcm_rightDvd_iff G G.delta a b).mpr
    ⟨(mem_leftDivisors_delta_iff_rightDvd G).mp ha, (mem_leftDivisors_delta_iff_rightDvd G).mp hb⟩)

/-- Lattice associativity of `leftGcd`. -/
theorem leftGcd_assoc (G : GarsideMonoid M) (x y z : M) :
    Monoid.leftGcd (Monoid.leftGcd x y) z = Monoid.leftGcd x (Monoid.leftGcd y z) := by
  have _ := G.leftCancel
  refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G) ?_ ?_ <;> simp only [leftDvd_leftGcd_iff G]
  · exact ⟨Monoid.leftDvd_trans (leftDvd_leftGcd_left G _ z) (leftDvd_leftGcd_left G x y),
      Monoid.leftDvd_trans (leftDvd_leftGcd_left G _ z) (leftDvd_leftGcd_right G x y),
      leftDvd_leftGcd_right G _ z⟩
  · exact ⟨⟨leftDvd_leftGcd_left G x _,
      Monoid.leftDvd_trans (leftDvd_leftGcd_right G x _) (leftDvd_leftGcd_left G y z)⟩,
      Monoid.leftDvd_trans (leftDvd_leftGcd_right G x _) (leftDvd_leftGcd_right G y z)⟩

/-- Lattice absorption `leftGcd x (rightLcm x y) = x`. -/
theorem leftGcd_rightLcm_self (G : GarsideMonoid M) (x y : M) :
    Monoid.leftGcd x (Monoid.rightLcm x y) = x :=
  (leftGcd_eq_left_iff G).mpr (leftDvd_rightLcm_left G x y)

/-- Lattice absorption `rightLcm x (leftGcd x y) = x`. -/
theorem rightLcm_leftGcd_self (G : GarsideMonoid M) (x y : M) :
    Monoid.rightLcm x (Monoid.leftGcd x y) = x := by
  have _ := G.leftCancel
  exact (leftDvd_leftGcd_left G x y).isRightLcm.symm.rightLcm_eq (hasNoNontrivialUnit G)

/-- Lattice associativity of `rightLcm`. -/
theorem rightLcm_assoc (G : GarsideMonoid M) (x y z : M) :
    Monoid.rightLcm (Monoid.rightLcm x y) z = Monoid.rightLcm x (Monoid.rightLcm y z) := by
  have _ := G.leftCancel
  refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G) ?_ ?_ <;>
    simp only [rightLcm_leftDvd_iff G]
  · exact ⟨⟨leftDvd_rightLcm_left G x _,
      Monoid.leftDvd_trans (leftDvd_rightLcm_left G y z) (leftDvd_rightLcm_right G x _)⟩,
      Monoid.leftDvd_trans (leftDvd_rightLcm_right G y z) (leftDvd_rightLcm_right G x _)⟩
  · exact ⟨Monoid.leftDvd_trans (leftDvd_rightLcm_left G x y) (leftDvd_rightLcm_left G _ z),
      ⟨Monoid.leftDvd_trans (leftDvd_rightLcm_right G x y) (leftDvd_rightLcm_left G _ z),
       leftDvd_rightLcm_right G _ z⟩⟩

/-- The right complement `∂_R(s)` on `[1, Δ]` (`s * rightComplement G s = G.delta`). -/
noncomputable def rightComplement (G : GarsideMonoid M) (s : M) : M := by
  classical exact if h : Monoid.LeftDvd s G.delta then h.choose else 1

/-- Definitional equation for `rightComplement`. -/
theorem rightComplement_def (G : GarsideMonoid M) (s : M) :
    rightComplement G s = @dite M (Monoid.LeftDvd s G.delta) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 1) := by simp only [rightComplement]

/-- Right complement equation `s * rightComplement G s = G.delta` on `[1, Δ]`. -/
@[simp, grind =] theorem mul_rightComplement (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : s * rightComplement G s = G.delta := by
  have h := (Monoid.mem_leftDivisors_iff).mp hs
  simp only [rightComplement, h, ↓reduceDIte]; exact h.choose_spec.symm

/-- Uniqueness of `rightComplement` from `s * t = G.delta`. -/
theorem rightComplement_eq_of_mul_eq (G : GarsideMonoid M) {s t : M}
    (h : s * t = G.delta) : rightComplement G s = t := by
  have _ := G.leftCancel
  exact mul_left_cancel
    ((mul_rightComplement G ((Monoid.mem_leftDivisors_iff).mpr ⟨t, h.symm⟩)).trans h.symm)

/-- The right complement of a simple element is simple. -/
theorem rightComplement_mem_leftDivisors (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : rightComplement G s ∈ Monoid.leftDivisors G.delta :=
  right_mem_leftDivisors_of_mul_mem G (a := s) (by
    rw [mul_rightComplement G hs]; exact delta_mem_leftDivisors_delta G)

/-- `rightComplement G 1 = G.delta`. -/
@[simp] theorem rightComplement_one (G : GarsideMonoid M) : rightComplement G 1 = G.delta :=
  rightComplement_eq_of_mul_eq G (one_mul G.delta)

/-- `rightComplement G G.delta = 1`. -/
@[simp] theorem rightComplement_delta (G : GarsideMonoid M) : rightComplement G G.delta = 1 :=
  rightComplement_eq_of_mul_eq G (mul_one G.delta)

/-- The left complement `∂_L(s)` on `[1, Δ]` (`leftComplement G s * s = G.delta`). -/
noncomputable def leftComplement (G : GarsideMonoid M) (s : M) : M := by
  classical exact if h : Monoid.RightDvd G.delta s then h.choose else 1

/-- Definitional equation for `leftComplement`. -/
theorem leftComplement_def (G : GarsideMonoid M) (s : M) :
    leftComplement G s = @dite M (Monoid.RightDvd G.delta s) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 1) := by simp only [leftComplement]

/-- Left complement equation `leftComplement G s * s = G.delta` on `[1, Δ]`. -/
@[simp, grind =] theorem leftComplement_mul (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : leftComplement G s * s = G.delta := by
  have h := (mem_leftDivisors_delta_iff_rightDvd G).mp hs
  simp only [leftComplement, h, ↓reduceDIte]; exact h.choose_spec.symm

/-- Uniqueness of `leftComplement` from `t * s = G.delta`. -/
theorem leftComplement_eq_of_mul_eq (G : GarsideMonoid M) {s t : M}
    (h : t * s = G.delta) : leftComplement G s = t := by
  have _ := G.rightCancel
  exact mul_right_cancel
    ((leftComplement_mul G ((mem_leftDivisors_delta_iff_rightDvd G).mpr ⟨t, h.symm⟩)).trans h.symm)

/-- The left complement of a simple element is simple. -/
theorem leftComplement_mem_leftDivisors (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : leftComplement G s ∈ Monoid.leftDivisors G.delta :=
  left_mem_leftDivisors_of_mul_mem G (b := s) (by
    rw [leftComplement_mul G hs]; exact delta_mem_leftDivisors_delta G)

/-- `leftComplement G 1 = G.delta`. -/
@[simp] theorem leftComplement_one (G : GarsideMonoid M) : leftComplement G 1 = G.delta :=
  leftComplement_eq_of_mul_eq G (mul_one G.delta)

/-- `leftComplement G G.delta = 1`. -/
@[simp] theorem leftComplement_delta (G : GarsideMonoid M) : leftComplement G G.delta = 1 :=
  leftComplement_eq_of_mul_eq G (one_mul G.delta)

/-- `leftComplement` and `rightComplement` are mutual inverses on `[1, Δ]`. -/
@[simp] theorem leftComplement_rightComplement (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : leftComplement G (rightComplement G s) = s :=
  leftComplement_eq_of_mul_eq G (mul_rightComplement G hs)

/-- `rightComplement` and `leftComplement` are mutual inverses on `[1, Δ]`. -/
@[simp] theorem rightComplement_leftComplement (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) : rightComplement G (leftComplement G s) = s :=
  rightComplement_eq_of_mul_eq G (leftComplement_mul G hs)

/-- Right complement reverses left divisibility into right divisibility on `[1, Δ]`. -/
theorem leftDvd_iff_rightDvd_rightComplement (G : GarsideMonoid M) {a b : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (hb : b ∈ Monoid.leftDivisors G.delta) :
    Monoid.LeftDvd a b ↔ Monoid.RightDvd (rightComplement G a) (rightComplement G b) := by
  have _ := G.leftCancel; have _ := G.rightCancel
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, mul_left_cancel (a := a) ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, mul_right_cancel (b := rightComplement G b) ?_⟩⟩
  · rw [mul_rightComplement G ha, ← mul_assoc, ← hc, mul_rightComplement G hb]
  · rw [mul_rightComplement G hb, mul_assoc, ← hc, mul_rightComplement G ha]

/-- `rightComplement (leftGcd a b) = leftLcm (rightComplement a) (rightComplement b)` on `[1, Δ]`.
-/
theorem rightComplement_leftGcd (G : GarsideMonoid M) {a b : M}
    (ha : a ∈ Monoid.leftDivisors G.delta) (hb : b ∈ Monoid.leftDivisors G.delta) :
    rightComplement G (Monoid.leftGcd a b) =
      Monoid.leftLcm (rightComplement G a) (rightComplement G b) := by
  have _ := G.rightCancel
  have hd := leftGcd_mem_leftDivisors_left G ha b
  have hm := (G.isGaussian.hasLeftLcm (rightComplement G a) (rightComplement G b)).isLeftLcm_leftLcm
  have hm_mem : Monoid.leftLcm (rightComplement G a) (rightComplement G b) ∈
      Monoid.leftDivisors G.delta := leftLcm_mem_leftDivisors G
    (rightComplement_mem_leftDivisors G ha) (rightComplement_mem_leftDivisors G hb)
  let z := leftComplement G (Monoid.leftLcm (rightComplement G a) (rightComplement G b))
  have hz_mem := leftComplement_mem_leftDivisors G hm_mem
  have hrm := rightComplement_leftComplement G hm_mem
  have hzd := (leftDvd_leftGcd_iff G z a b).mpr
    ⟨(leftDvd_iff_rightDvd_rightComplement G hz_mem ha).mpr (by rw [hrm]; exact hm.1),
     (leftDvd_iff_rightDvd_rightComplement G hz_mem hb).mpr (by rw [hrm]; exact hm.2.1)⟩
  exact Monoid.rightDvd_antisymm (hasNoNontrivialUnit G)
    (hm.2.2 _ ((leftDvd_iff_rightDvd_rightComplement G hd ha).mp (leftDvd_leftGcd_left G a b))
      ((leftDvd_iff_rightDvd_rightComplement G hd hb).mp (leftDvd_leftGcd_right G a b)))
    (by rw [← hrm]; exact (leftDvd_iff_rightDvd_rightComplement G hz_mem hd).mp hzd)

private theorem exists_mul_delta (G : GarsideMonoid M) (x : M) :
    ∃ y : M, G.delta * x = y * G.delta := by
  let S : Submonoid M :=
    { carrier := {x : M | ∃ y : M, G.delta * x = y * G.delta}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ * y₂, by rw [← mul_assoc, h₁, mul_assoc, h₂,
        ← mul_assoc]⟩ }
  have hsub : Monoid.leftDivisors G.delta ⊆ S :=
    fun s hs ↦ ⟨leftComplement G (leftComplement G s), by
      calc G.delta * s
          = (leftComplement G (leftComplement G s) * leftComplement G s) * s := by
              rw [leftComplement_mul G (leftComplement_mem_leftDivisors G hs)]
        _ = leftComplement G (leftComplement G s) * G.delta := by
              rw [mul_assoc, leftComplement_mul G hs]⟩
  rw [← Submonoid.closure_le] at hsub
  exact hsub (G.closure_leftDivisors_delta.symm ▸ Submonoid.mem_top x)

private theorem exists_delta_mul (G : GarsideMonoid M) (x : M) :
    ∃ z : M, x * G.delta = G.delta * z := by
  let S : Submonoid M :=
    { carrier := {x : M | ∃ z : M, x * G.delta = G.delta * z}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ ↦ ⟨z₁ * z₂, by rw [mul_assoc, h₂, ← mul_assoc, h₁,
        mul_assoc]⟩ }
  have hsub : Monoid.leftDivisors G.delta ⊆ S :=
    fun s hs ↦ ⟨rightComplement G (rightComplement G s), by
    calc s * G.delta
        = s * (rightComplement G s * rightComplement G (rightComplement G s)) := by
            rw [mul_rightComplement G (rightComplement_mem_leftDivisors G hs)]
      _ = G.delta * rightComplement G (rightComplement G s) := by
            rw [← mul_assoc, mul_rightComplement G hs]⟩
  rw [← Submonoid.closure_le] at hsub
  exact hsub (G.closure_leftDivisors_delta.symm ▸ Submonoid.mem_top x)

/-- The canonical embedding `M ↪* Semigroup.EnvelopingGroup M` is injective. -/
theorem envelopingGroup_ofMonoidHom_injective (G : GarsideMonoid M) :
    Function.Injective (Semigroup.EnvelopingGroup.ofMonoidHom (M := M)) := by
  have _ := G.cancelMul; exact Monoid.envelopingGroup_ofMonoidHom_injective G.isGaussian.hasLeftLcm

/-- The Garside conjugation automorphism `τ : M ≃* M` (`Δ * x = τ x * Δ`) via conjugation by
`ι(Δ)` in `Semigroup.EnvelopingGroup M`. -/
noncomputable def garsideConjEquiv (G : GarsideMonoid M) : M ≃* M where
  toFun x := (exists_mul_delta G x).choose
  invFun z := (exists_delta_mul G z).choose
  left_inv x := by
    have _ := G.cancelMul; apply envelopingGroup_ofMonoidHom_injective G
    have h1 := congrArg Semigroup.EnvelopingGroup.ofMonoidHom (exists_mul_delta G x).choose_spec
    have h2 := congrArg Semigroup.EnvelopingGroup.ofMonoidHom
      (exists_delta_mul G (exists_mul_delta G x).choose).choose_spec
    simp only [map_mul] at h1 h2; exact mul_left_cancel (h2.symm.trans h1.symm)
  right_inv z := by
    have _ := G.cancelMul; apply envelopingGroup_ofMonoidHom_injective G
    have h1 := congrArg Semigroup.EnvelopingGroup.ofMonoidHom (exists_delta_mul G z).choose_spec
    have h2 := congrArg Semigroup.EnvelopingGroup.ofMonoidHom
      (exists_mul_delta G (exists_delta_mul G z).choose).choose_spec
    simp only [map_mul] at h1 h2; exact mul_right_cancel (h2.symm.trans h1.symm)
  map_mul' x y := by
    apply envelopingGroup_ofMonoidHom_injective G
    have hxy := congrArg Semigroup.EnvelopingGroup.ofMonoidHom
      (exists_mul_delta G (x * y)).choose_spec
    have hx := congrArg Semigroup.EnvelopingGroup.ofMonoidHom (exists_mul_delta G x).choose_spec
    have hy := congrArg Semigroup.EnvelopingGroup.ofMonoidHom (exists_mul_delta G y).choose_spec
    simp only [map_mul] at hxy hx hy ⊢
    exact mul_right_cancel (by rw [← hxy, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc])

/-- Fundamental conjugation identity `G.delta * x = garsideConjEquiv G x * G.delta`. -/
@[grind =] theorem delta_mul_eq_garsideConjEquiv_mul_delta (G : GarsideMonoid M) (x : M) :
    G.delta * x = garsideConjEquiv G x * G.delta := (exists_mul_delta G x).choose_spec

/-- Inverse conjugation identity `x * G.delta = G.delta * (garsideConjEquiv G).symm x`. -/
@[grind =] theorem mul_delta_eq_delta_mul_garsideConjEquiv_symm (G : GarsideMonoid M)
    (x : M) : x * G.delta = G.delta * (garsideConjEquiv G).symm x := by
  rw [delta_mul_eq_garsideConjEquiv_mul_delta, MulEquiv.apply_symm_apply]

/-- Conjugation by `ι(G.delta)` in `Semigroup.EnvelopingGroup M` restricts to `garsideConjEquiv G`.
-/
theorem ofMonoidHom_garsideConjEquiv (G : GarsideMonoid M) (x : M) :
    Semigroup.EnvelopingGroup.ofMonoidHom (garsideConjEquiv G x) =
      Semigroup.EnvelopingGroup.ofMonoidHom G.delta * Semigroup.EnvelopingGroup.ofMonoidHom x *
        (Semigroup.EnvelopingGroup.ofMonoidHom G.delta)⁻¹ := by
  have h := congrArg Semigroup.EnvelopingGroup.ofMonoidHom
    (delta_mul_eq_garsideConjEquiv_mul_delta G x)
  simp only [map_mul] at h; exact eq_mul_inv_of_mul_eq h.symm

/-- `garsideConjEquiv G` fixes `G.delta`. -/
@[simp] theorem garsideConjEquiv_delta (G : GarsideMonoid M) :
    garsideConjEquiv G G.delta = G.delta := by
  have _ := G.rightCancel
  exact mul_right_cancel (b := G.delta) (delta_mul_eq_garsideConjEquiv_mul_delta G G.delta).symm

/-- `garsideConjEquiv G` preserves left divisibility. -/
theorem garsideConjEquiv_leftDvd_iff (G : GarsideMonoid M) (x y : M) :
    Monoid.LeftDvd (garsideConjEquiv G x) (garsideConjEquiv G y) ↔ Monoid.LeftDvd x y :=
  ⟨fun h ↦ by simpa using (garsideConjEquiv G).symm.toMonoidHom.map_leftDvd h,
    fun h ↦ (garsideConjEquiv G).toMonoidHom.map_leftDvd h⟩

/-- `garsideConjEquiv G` preserves `[1, G.delta]`. -/
theorem garsideConjEquiv_mem_leftDivisors_iff (G : GarsideMonoid M) (s : M) :
    garsideConjEquiv G s ∈ Monoid.leftDivisors G.delta ↔ s ∈ Monoid.leftDivisors G.delta := by
  rw [Monoid.mem_leftDivisors_iff, Monoid.mem_leftDivisors_iff]
  nth_rw 1 [← garsideConjEquiv_delta G]; exact garsideConjEquiv_leftDvd_iff G s G.delta

/-- `garsideConjEquiv G` commutes with `leftGcd`. -/
theorem garsideConjEquiv_leftGcd (G : GarsideMonoid M) (x y : M) :
    garsideConjEquiv G (Monoid.leftGcd x y) =
      Monoid.leftGcd (garsideConjEquiv G x) (garsideConjEquiv G y) := by
  have _ := G.leftCancel
  refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G) ?_ ?_
  · rw [leftDvd_leftGcd_iff G, garsideConjEquiv_leftDvd_iff G, garsideConjEquiv_leftDvd_iff G]
    exact ⟨leftDvd_leftGcd_left G x y, leftDvd_leftGcd_right G x y⟩
  · have h₁ : Monoid.LeftDvd ((garsideConjEquiv G).symm
        (Monoid.leftGcd (garsideConjEquiv G x) (garsideConjEquiv G y))) x := by
      simpa using (garsideConjEquiv G).symm.toMonoidHom.map_leftDvd
        (leftDvd_leftGcd_left G (garsideConjEquiv G x) (garsideConjEquiv G y))
    have h₂ : Monoid.LeftDvd ((garsideConjEquiv G).symm
        (Monoid.leftGcd (garsideConjEquiv G x) (garsideConjEquiv G y))) y := by
      simpa using (garsideConjEquiv G).symm.toMonoidHom.map_leftDvd
        (leftDvd_leftGcd_right G (garsideConjEquiv G x) (garsideConjEquiv G y))
    simpa using (garsideConjEquiv G).toMonoidHom.map_leftDvd
      ((leftDvd_leftGcd_iff G _ x y).mpr ⟨h₁, h₂⟩)

/-- Double right complement equals `(garsideConjEquiv G).symm`. -/
theorem rightComplement_rightComplement (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) :
    rightComplement G (rightComplement G s) = (garsideConjEquiv G).symm s := by
  have _ := G.leftCancel; apply mul_left_cancel (a := G.delta)
  calc G.delta * rightComplement G (rightComplement G s)
      = s * rightComplement G s * rightComplement G (rightComplement G s) := by
          rw [mul_rightComplement G hs]
    _ = s * G.delta := by
          rw [mul_assoc, mul_rightComplement G (rightComplement_mem_leftDivisors G hs)]
    _ = G.delta * (garsideConjEquiv G).symm s := mul_delta_eq_delta_mul_garsideConjEquiv_symm G s

/-- Double left complement equals `garsideConjEquiv G`. -/
theorem leftComplement_leftComplement (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) :
    leftComplement G (leftComplement G s) = garsideConjEquiv G s := by
  have _ := G.rightCancel; apply mul_right_cancel (b := G.delta)
  calc leftComplement G (leftComplement G s) * G.delta
      = leftComplement G (leftComplement G s) * (leftComplement G s * s) := by
          rw [leftComplement_mul G hs]
    _ = G.delta * s := by
          rw [← mul_assoc, leftComplement_mul G (leftComplement_mem_leftDivisors G hs)]
    _ = garsideConjEquiv G s * G.delta := delta_mul_eq_garsideConjEquiv_mul_delta G s

/-- Integer powers of `garsideConjEquiv G`. -/
noncomputable def garsideConjPow (G : GarsideMonoid M) (p : ℤ) : M ≃* M :=
  (garsideConjEquiv G : MulAut M) ^ p

theorem garsideConjPow_def (G : GarsideMonoid M) (p : ℤ) :
    garsideConjPow G p = (garsideConjEquiv G : MulAut M) ^ p := by rfl

/-- Conjugation automorphism by `ι(G.delta)` in `Semigroup.EnvelopingGroup M`. -/
noncomputable def garsideGroupConjAut (G : GarsideMonoid M) :
    MulAut (Semigroup.EnvelopingGroup M) :=
  MulAut.conj (Semigroup.EnvelopingGroup.ofMonoidHom G.delta)

theorem garsideGroupConjAut_def (G : GarsideMonoid M) : garsideGroupConjAut G =
    MulAut.conj (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) := by rfl

/-- Action of `garsideConjPow G p` agrees with `(garsideGroupConjAut G) ^ p` under `ι`. -/
theorem ofMonoidHom_garsideConjPow (G : GarsideMonoid M) (p : ℤ) (x : M) :
    Semigroup.EnvelopingGroup.ofMonoidHom (garsideConjPow G p x) =
      ((garsideGroupConjAut G) ^ p) (Semigroup.EnvelopingGroup.ofMonoidHom x) := by
  have hstep : ∀ y, Semigroup.EnvelopingGroup.ofMonoidHom (garsideConjEquiv G y) =
      garsideGroupConjAut G (Semigroup.EnvelopingGroup.ofMonoidHom y) := fun y ↦ by
    simpa [garsideGroupConjAut, MulAut.conj_apply] using ofMonoidHom_garsideConjEquiv G y
  have hinv : ∀ y, Semigroup.EnvelopingGroup.ofMonoidHom ((garsideConjEquiv G).symm y) =
      (garsideGroupConjAut G)⁻¹ (Semigroup.EnvelopingGroup.ofMonoidHom y) := fun y ↦
    (garsideGroupConjAut G).injective (by
      rw [← hstep, congrArg Semigroup.EnvelopingGroup.ofMonoidHom
        ((garsideConjEquiv G).apply_symm_apply y), (garsideGroupConjAut G).apply_inv_self])
  suffices h : ∀ k : ℤ, ∀ y : M, Semigroup.EnvelopingGroup.ofMonoidHom (garsideConjPow G k y) =
      ((garsideGroupConjAut G) ^ k) (Semigroup.EnvelopingGroup.ofMonoidHom y) from h p x
  intro k; refine Int.induction_on k (fun _ ↦ rfl) ?_ ?_
  · intro n ih y; simp only [garsideConjPow, zpow_add, zpow_one, MulAut.mul_apply] at ih ⊢; rw [ih,
    hstep]
  · intro n ih y
    simp only [garsideConjPow, sub_eq_add_neg, zpow_add, zpow_neg_one, MulAut.mul_apply] at ih ⊢
    change Semigroup.EnvelopingGroup.ofMonoidHom
      (((garsideConjEquiv G : MulAut M) ^ (-n : ℤ)) ((garsideConjEquiv G).symm y)) = _
    rw [ih, hinv]

/-- Sliding `x` past `Δ^p` in `Semigroup.EnvelopingGroup M`:
`ι(Δ)^p * ι(x) = ι(τ^p x) * ι(Δ)^p`. -/
theorem delta_zpow_mul_ofMonoidHom (G : GarsideMonoid M) (p : ℤ) (x : M) :
    (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p *
        Semigroup.EnvelopingGroup.ofMonoidHom x =
      Semigroup.EnvelopingGroup.ofMonoidHom (garsideConjPow G p x) *
        (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p := by
  have hc : ((garsideGroupConjAut G) ^ p) (Semigroup.EnvelopingGroup.ofMonoidHom x) =
      (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p *
        Semigroup.EnvelopingGroup.ofMonoidHom x *
        ((Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p)⁻¹ := by
    rw [garsideGroupConjAut, ← map_zpow, MulAut.conj_apply]
  rw [ofMonoidHom_garsideConjPow G p x, hc, inv_mul_cancel_right]

/-- `garsideConjPow G p` fixes `G.delta`. -/
@[simp] theorem garsideConjPow_delta (G : GarsideMonoid M) (p : ℤ) :
    garsideConjPow G p G.delta = G.delta := by
  apply envelopingGroup_ofMonoidHom_injective G
  rw [ofMonoidHom_garsideConjPow, garsideGroupConjAut, ← map_zpow, MulAut.conj_apply,
    ← zpow_add_one, add_comm p 1, zpow_one_add, mul_inv_cancel_right]

/-- `garsideConjPow G p` preserves `[1, G.delta]`. -/
theorem garsideConjPow_mem_leftDivisors_iff (G : GarsideMonoid M) (p : ℤ) (s : M) :
    garsideConjPow G p s ∈ Monoid.leftDivisors G.delta ↔ s ∈ Monoid.leftDivisors G.delta := by
  rw [Monoid.mem_leftDivisors_iff, Monoid.mem_leftDivisors_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (garsideConjPow G (-p)).toMonoidHom.map_leftDvd h
    change Monoid.LeftDvd (garsideConjPow G (-p) (garsideConjPow G p s))
      (garsideConjPow G (-p) G.delta) at h'
    rw [garsideConjPow_delta] at h'
    simpa [garsideConjPow, ← MulAut.mul_apply, ← zpow_add] using h'
  · rw [← garsideConjPow_delta G p]; exact (garsideConjPow G p).toMonoidHom.map_leftDvd h

end BasicData

section LeftGreedyNormalForm

variable {M : Type u} [Monoid M]

/-- The left greedy head `leftGcd x G.delta` of `x ∈ M`. -/
noncomputable def leftGreedyHead (G : GarsideMonoid M) (x : M) : M := Monoid.leftGcd x G.delta

/-- Definitional equation for `leftGreedyHead`. -/
theorem leftGreedyHead_def (G : GarsideMonoid M) (x : M) :
    leftGreedyHead G x = Monoid.leftGcd x G.delta := by simp only [leftGreedyHead]

/-- `leftGreedyHead G x` is simple (`∈ leftDivisors G.delta`). -/
theorem leftGreedyHead_mem_leftDivisors (G : GarsideMonoid M) (x : M) :
    leftGreedyHead G x ∈ Monoid.leftDivisors G.delta :=
  (Monoid.mem_leftDivisors_iff).mpr (leftDvd_leftGcd_right G x G.delta)

/-- `leftGreedyHead G x` left-divides `x`. -/
theorem leftGreedyHead_leftDvd (G : GarsideMonoid M) (x : M) :
    Monoid.LeftDvd (leftGreedyHead G x) x := leftDvd_leftGcd_left G x G.delta

/-- `leftGreedyHead G 1 = 1`. -/
@[simp] theorem leftGreedyHead_one (G : GarsideMonoid M) : leftGreedyHead G 1 = 1 :=
  leftGcd_one_left G G.delta

/-- `leftGreedyHead G G.delta = G.delta`. -/
@[simp] theorem leftGreedyHead_delta (G : GarsideMonoid M) :
    leftGreedyHead G G.delta = G.delta := leftGcd_self G G.delta

/-- `leftGreedyHead G s = s ↔ s ∈ leftDivisors G.delta`. -/
theorem leftGreedyHead_eq_self_iff (G : GarsideMonoid M) {s : M} :
    leftGreedyHead G s = s ↔ s ∈ Monoid.leftDivisors G.delta := by
  rw [leftGreedyHead_def, leftGcd_eq_left_iff G, Monoid.mem_leftDivisors_iff]

/-- `leftGreedyHead G x = G.delta ↔ LeftDvd G.delta x`. -/
theorem leftGreedyHead_eq_delta_iff (G : GarsideMonoid M) {x : M} :
    leftGreedyHead G x = G.delta ↔ Monoid.LeftDvd G.delta x := by
  rw [leftGreedyHead_def, leftGcd_comm G x G.delta, leftGcd_eq_left_iff G]

/-- Every non-identity element `x ≠ 1` has `leftGreedyHead G x ≠ 1`. -/
theorem leftGreedyHead_ne_one_of_ne_one (G : GarsideMonoid M) {x : M} (hx : x ≠ 1) :
    leftGreedyHead G x ≠ 1 := by
  have hxcl : x ∈ Submonoid.closure (Monoid.leftDivisors G.delta) := by
    rw [G.closure_leftDivisors_delta]; trivial
  have hex : ∃ s ∈ Monoid.leftDivisors G.delta, s ≠ 1 ∧ Monoid.LeftDvd s x := by
    refine Submonoid.closure_induction ?_ (fun h1 ↦ absurd rfl h1) ?_ hxcl hx
    · intro y hy hy1; exact ⟨y, hy, hy1, Monoid.leftDvd_refl y⟩
    · rintro a b _ _ iha ihb hab
      by_cases ha1 : a = 1
      · subst ha1; simp only [one_mul] at hab ⊢; exact ihb hab
      · rcases iha ha1 with ⟨s, hs, hs1, hsa⟩
        exact ⟨s, hs, hs1, Monoid.leftDvd_trans hsa (Monoid.leftDvd_mul_right a b)⟩
  rcases hex with ⟨s, hs, hs1, hsx⟩
  have hsd := (leftDvd_leftGcd_iff G s x G.delta).mpr ⟨hsx, (Monoid.mem_leftDivisors_iff).mp hs⟩
  intro h0
  rw [← leftGreedyHead_def G x, h0, Monoid.leftDvd_one_iff (hasNoNontrivialUnit G)] at hsd
  exact hs1 hsd

/-- Fundamental head factorization identity:
`leftGreedyHead (x * y) = leftGreedyHead (x * leftGreedyHead y)`. -/
theorem leftGreedyHead_mul (G : GarsideMonoid M) (x y : M) :
    leftGreedyHead G (x * y) = leftGreedyHead G (x * leftGreedyHead G y) := by
  have _ := G.leftCancel
  refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G) ?_ ?_
  · let d := leftGreedyHead G (x * y); let m := Monoid.rightLcm d x
    have hmx : Monoid.LeftDvd m (x * y) := (rightLcm_leftDvd_iff G d x (x * y)).mpr
      ⟨leftGreedyHead_leftDvd G (x * y), Monoid.leftDvd_mul_right x y⟩
    rcases leftDvd_rightLcm_right G d x with ⟨u, hu⟩
    have hu_y : Monoid.LeftDvd u y := (Monoid.leftDvd_mul_left_iff x u y).mp (hu ▸ hmx)
    have hd_Δ : Monoid.LeftDvd d G.delta :=
      (Monoid.mem_leftDivisors_iff).mp (leftGreedyHead_mem_leftDivisors G (x * y))
    have hm_xΔ : Monoid.LeftDvd m (x * G.delta) := (rightLcm_leftDvd_iff G d x (x * G.delta)).mpr
      ⟨Monoid.leftDvd_trans hd_Δ ⟨_, mul_delta_eq_delta_mul_garsideConjEquiv_symm G x⟩,
        Monoid.leftDvd_mul_right x G.delta⟩
    have hu_hy : Monoid.LeftDvd u (leftGreedyHead G y) := (leftDvd_leftGcd_iff G u y G.delta).mpr
      ⟨hu_y, (Monoid.leftDvd_mul_left_iff x u G.delta).mp (hu ▸ hm_xΔ)⟩
    have hd_xhy : Monoid.LeftDvd d (x * leftGreedyHead G y) :=
      Monoid.leftDvd_trans (by simpa only [m, hu] using leftDvd_rightLcm_left G d x)
        (hu_hy.mul_left x)
    exact (leftDvd_leftGcd_iff G d (x * leftGreedyHead G y) G.delta).mpr ⟨hd_xhy, hd_Δ⟩
  · simp only [leftGreedyHead_def, leftDvd_leftGcd_iff G]
    exact ⟨Monoid.leftDvd_trans (leftDvd_leftGcd_left G (x * Monoid.leftGcd y G.delta) G.delta)
        ((leftDvd_leftGcd_left G y G.delta).mul_left x),
      leftDvd_leftGcd_right G (x * Monoid.leftGcd y G.delta) G.delta⟩

/-- Left-weightedness characterization: for simple `s ∈ [1, Δ]`,
`leftGreedyHead (s * y) = s ↔ leftGcd (rightComplement s) (leftGreedyHead y) = 1`. -/
theorem leftGreedyHead_mul_simple_eq_self_iff (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) (y : M) :
    leftGreedyHead G (s * y) = s ↔
      Monoid.leftGcd (rightComplement G s) (leftGreedyHead G y) = 1 := by
  have _ := G.leftCancel
  rw [leftGreedyHead_mul G s y, leftGreedyHead_def]
  nth_rw 1 [← mul_rightComplement G hs]
  rw [leftGcd_mul_left G, leftGcd_comm G (leftGreedyHead G y) (rightComplement G s)]
  exact ⟨fun h ↦ mul_left_cancel (a := s) (h.trans (mul_one s).symm), fun h ↦ by rw [h, mul_one]⟩

/-- Proper simple elements: `s ∈ [1, Δ] \ {1, Δ}`. -/
def IsProperSimple (G : GarsideMonoid M) (s : M) : Prop :=
  s ∈ Monoid.leftDivisors G.delta ∧ s ≠ 1 ∧ s ≠ G.delta

/-- Unfolding characterization of `IsProperSimple`. -/
@[simp, grind =] theorem isProperSimple_iff (G : GarsideMonoid M) (s : M) :
    IsProperSimple G s ↔ s ∈ Monoid.leftDivisors G.delta ∧ s ≠ 1 ∧ s ≠ G.delta := Iff.rfl

/-- A list `[s₁, ..., sᵣ]` is a left-greedy simple chain if every letter lies in
`[1, Δ] \ {1, Δ}` and adjacent letters satisfy `leftGcd (∂_R sᵢ) sᵢ₊₁ = 1`. -/
def IsLeftGreedyChain (G : GarsideMonoid M) : List M → Prop
  | [] => True
  | [s] => IsProperSimple G s
  | s₁ :: s₂ :: rest =>
      IsProperSimple G s₁ ∧ Monoid.leftGcd (rightComplement G s₁) s₂ = 1 ∧
        IsLeftGreedyChain G (s₂ :: rest)

@[simp] theorem isLeftGreedyChain_nil (G : GarsideMonoid M) : IsLeftGreedyChain G [] := trivial

@[simp] theorem isLeftGreedyChain_singleton (G : GarsideMonoid M) (s : M) :
    IsLeftGreedyChain G [s] ↔ IsProperSimple G s := Iff.rfl

@[simp] theorem isLeftGreedyChain_cons_cons (G : GarsideMonoid M) (s₁ s₂ : M) (rest : List M) :
    IsLeftGreedyChain G (s₁ :: s₂ :: rest) ↔
      IsProperSimple G s₁ ∧ Monoid.leftGcd (rightComplement G s₁) s₂ = 1 ∧
        IsLeftGreedyChain G (s₂ :: rest) := Iff.rfl

/-- All entries of a left-greedy chain are proper simple elements. -/
theorem isProperSimple_of_mem_isLeftGreedyChain {G : GarsideMonoid M} {l : List M}
    (hl : IsLeftGreedyChain G l) {s : M} (hs : s ∈ l) : IsProperSimple G s := by
  induction l with
  | nil => simp at hs
  | cons a t ih =>
    cases t with
    | nil => simp only [List.mem_singleton] at hs; subst hs; exact hl
    | cons b r =>
      rcases List.mem_cons.mp hs with rfl | ht
      · exact hl.1
      · exact ih hl.2.2 ht

/-- Tail of a left-greedy chain is a left-greedy chain. -/
theorem isLeftGreedyChain_tail {G : GarsideMonoid M} {a : M} {t : List M}
    (h : IsLeftGreedyChain G (a :: t)) : IsLeftGreedyChain G t := by
  cases t with | nil => trivial | cons _ _ => exact h.2.2

/-- Left greedy head of the product of a nonempty left-greedy chain is its first element. -/
theorem leftGreedyHead_prod_of_isLeftGreedyChain (G : GarsideMonoid M) {s : M} {t : List M}
    (h : IsLeftGreedyChain G (s :: t)) : leftGreedyHead G (s :: t).prod = s := by
  induction t generalizing s with
  | nil => simp only [List.prod_singleton]; exact (leftGreedyHead_eq_self_iff G).mpr h.1
  | cons _ _ ih =>
    rcases h with ⟨hs₁, hwt, hr⟩
    rw [List.prod_cons, leftGreedyHead_mul_simple_eq_self_iff G hs₁.1, ih hr]; exact hwt

/-- A left-greedy normal form `(p, l)` of an element `x ∈ M` (`x = Δ^p * l.prod`). -/
def IsLeftGreedyMonoidNormalForm (G : GarsideMonoid M) (p : ℕ) (l : List M) (x : M) : Prop :=
  IsLeftGreedyChain G l ∧ x = G.delta ^ p * l.prod

@[simp] theorem isLeftGreedyMonoidNormalForm_iff (G : GarsideMonoid M) (p : ℕ) (l : List M)
    (x : M) : IsLeftGreedyMonoidNormalForm G p l x ↔
      IsLeftGreedyChain G l ∧ x = G.delta ^ p * l.prod := Iff.rfl

/-- A left-greedy normal form `(p, l)` of an element `g ∈ G(M)` (`g = ι(Δ)^p * ι(l.prod)`). -/
def IsLeftGreedyNormalForm (G : GarsideMonoid M) (p : ℤ) (l : List M)
    (g : Semigroup.EnvelopingGroup M) : Prop :=
  IsLeftGreedyChain G l ∧
    g = (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p *
      Semigroup.EnvelopingGroup.ofMonoidHom l.prod

@[simp] theorem isLeftGreedyNormalForm_iff (G : GarsideMonoid M) (p : ℤ) (l : List M)
    (g : Semigroup.EnvelopingGroup M) : IsLeftGreedyNormalForm G p l g ↔
      IsLeftGreedyChain G l ∧
        g = (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p *
          Semigroup.EnvelopingGroup.ofMonoidHom l.prod := Iff.rfl

/-- In a nontrivial Garside monoid, `G.delta` never left-divides the product of a left-greedy chain.
-/
theorem not_leftDvd_delta_prod_of_isLeftGreedyChain (G : GarsideMonoid M)
    [Nontrivial M] {l : List M} (hl : IsLeftGreedyChain G l) :
    ¬ Monoid.LeftDvd G.delta l.prod := by
  have hΔ : G.delta ≠ 1 := (delta_ne_one_iff_nontrivial G).mpr inferInstance
  cases l with
  | nil => simp only [List.prod_nil, Monoid.leftDvd_one_iff (hasNoNontrivialUnit G)]; exact hΔ
  | cons s t =>
    rw [← leftGreedyHead_eq_delta_iff G, leftGreedyHead_prod_of_isLeftGreedyChain G hl]
    exact (isProperSimple_of_mem_isLeftGreedyChain hl List.mem_cons_self).2.2

private theorem exists_list_length_eq_atomBound (G : GarsideMonoid M) (x : M) :
    ∃ l : List M, (∀ a ∈ l, a ≠ 1) ∧ l.prod = x ∧
      l.length = G.isGaussian.isAtomic.atomBound x := by
  classical
  have hM := G.isGaussian.isAtomic
  cases h : hM.atomBound x with
  | zero =>
    have hx1 : x = 1 := by
      by_contra hx
      have h1 := hM.length_le_atomBound (x := x) (l := [x])
        (fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hx) (by simp)
      simp only [List.length_singleton] at h1; omega
    exact ⟨[], by simp, by simp [hx1], by simp⟩
  | succ n =>
    have hnot := Nat.find_min ((Monoid.isAtomic_iff M).mp hM x)
      (by rw [← hM.atomBound_def x, h]; omega :
        n < @Nat.find _ (Classical.decPred _) ((Monoid.isAtomic_iff M).mp hM x))
    push Not at hnot
    rcases hnot with ⟨l, hl_ne, hl_prod, hl_gt⟩
    have hl_le := hM.length_le_atomBound hl_ne hl_prod
    exact ⟨l, hl_ne, hl_prod, by omega⟩

/-- Superadditivity of `atomBound` under multiplication. -/
theorem atomBound_add_le_mul (G : GarsideMonoid M) (b c : M) :
    G.isGaussian.isAtomic.atomBound b + G.isGaussian.isAtomic.atomBound c ≤
      G.isGaussian.isAtomic.atomBound (b * c) := by
  rcases exists_list_length_eq_atomBound G b with ⟨l₁, hl₁_ne, hl₁_prod, hl₁_len⟩
  rcases exists_list_length_eq_atomBound G c with ⟨l₂, hl₂_ne, hl₂_prod, hl₂_len⟩
  have hle := G.isGaussian.isAtomic.length_le_atomBound
    (fun a ha ↦ (List.mem_append.mp ha).elim (hl₁_ne a) (hl₂_ne a))
    (by rw [List.prod_append, hl₁_prod, hl₂_prod])
  rw [List.length_append, hl₁_len, hl₂_len] at hle; exact hle

/-- Existence of left-greedy normal form in the monoid `M`. -/
theorem exists_leftGreedyMonoidNormalForm (G : GarsideMonoid M) (x : M) :
    ∃ (p : ℕ) (l : List M), IsLeftGreedyMonoidNormalForm G p l x := by
  have _ := G.leftCancel
  have hstrong : ∀ n : ℕ, ∀ y : M, G.isGaussian.isAtomic.atomBound y ≤ n →
      ∃ (p : ℕ) (l : List M), IsLeftGreedyMonoidNormalForm G p l y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy1 : y = 1 := by
        by_contra hne
        have hlen := G.isGaussian.isAtomic.length_le_atomBound (x := y) (l := [y])
          (fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hne) (by simp)
        simp only [List.length_singleton] at hlen; omega
      exact ⟨0, [], trivial, by simp [hy1]⟩
    | succ n ih =>
      intro y hy
      by_cases hy1 : y = 1
      · exact ⟨0, [], trivial, by simp [hy1]⟩
      · set s := leftGreedyHead G y
        have hs_mem := leftGreedyHead_mem_leftDivisors G y
        have hs1 : s ≠ 1 := leftGreedyHead_ne_one_of_ne_one G hy1
        rcases leftGreedyHead_leftDvd G y with ⟨z, hz⟩
        have hs_pos : 1 ≤ G.isGaussian.isAtomic.atomBound s := by
          simpa using G.isGaussian.isAtomic.length_le_atomBound (x := s) (l := [s])
            (fun a ha ↦ by rw [List.mem_singleton.mp ha]; exact hs1) (by simp)
        have hsum := atomBound_add_le_mul G s z; rw [← hz] at hsum
        rcases ih z (by omega) with ⟨q, m, hm_chain, hmz⟩
        by_cases hsΔ : s = G.delta
        · refine ⟨q + 1, m, hm_chain, ?_⟩
          rw [hz]; change s * z = _; rw [hsΔ, hmz, pow_succ', mul_assoc]
        · have hq0 : q = 0 := by
            by_contra hq_ne
            rcases Nat.exists_eq_succ_of_ne_zero hq_ne with ⟨q', rfl⟩
            have hhead_z : leftGreedyHead G z = G.delta := (leftGreedyHead_eq_delta_iff G).mpr
              ⟨G.delta ^ q' * m.prod, by rw [hmz, pow_succ', mul_assoc]⟩
            exact hsΔ (show leftGreedyHead G y = G.delta by
              rw [hz, leftGreedyHead_mul G s z, hhead_z, leftGreedyHead_eq_delta_iff G]
              exact ⟨(garsideConjEquiv G).symm s, mul_delta_eq_delta_mul_garsideConjEquiv_symm G s⟩)
          subst hq0; simp only [pow_zero, one_mul] at hmz
          refine ⟨0, s :: m, ?_, by rw [pow_zero, one_mul, List.prod_cons, ← hmz, ← hz]⟩
          cases m with
          | nil => exact ⟨hs_mem, hs1, hsΔ⟩
          | cons b r =>
            refine ⟨⟨hs_mem, hs1, hsΔ⟩, ?_, hm_chain⟩
            rw [← leftGreedyHead_prod_of_isLeftGreedyChain G hm_chain]
            exact (leftGreedyHead_mul_simple_eq_self_iff G hs_mem (b :: r).prod).mp
              (by rw [← hmz, ← hz])
  exact hstrong (G.isGaussian.isAtomic.atomBound x) x le_rfl

private theorem unique_leftGreedyChain_of_prod_eq (G : GarsideMonoid M) :
    ∀ {l₁ l₂ : List M}, IsLeftGreedyChain G l₁ → IsLeftGreedyChain G l₂ →
      l₁.prod = l₂.prod → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h₂, heq => by
    exfalso; have hb := leftGreedyHead_prod_of_isLeftGreedyChain G h₂
    rw [← heq, List.prod_nil, leftGreedyHead_one G] at hb
    exact (isProperSimple_of_mem_isLeftGreedyChain h₂ List.mem_cons_self).2.1 hb.symm
  | _ :: _, [], h₁, _, heq => by
    exfalso; have ha := leftGreedyHead_prod_of_isLeftGreedyChain G h₁
    rw [heq, List.prod_nil, leftGreedyHead_one G] at ha
    exact (isProperSimple_of_mem_isLeftGreedyChain h₁ List.mem_cons_self).2.1 ha.symm
  | a :: t, b :: r, h₁, h₂, heq => by
    have _ := G.leftCancel
    have hab : a = b := by
      rw [← leftGreedyHead_prod_of_isLeftGreedyChain G h₁, heq,
        leftGreedyHead_prod_of_isLeftGreedyChain G h₂]
    subst hab; rw [List.prod_cons, List.prod_cons] at heq
    exact congrArg (a :: ·) (unique_leftGreedyChain_of_prod_eq G
      (isLeftGreedyChain_tail h₁) (isLeftGreedyChain_tail h₂) (mul_left_cancel heq))

/-- Existence and uniqueness of canonical left-greedy normal form in `M` when `[Nontrivial M]`. -/
theorem garside_uniqueLeftGreedyNormalForm_monoid (G : GarsideMonoid M) [Nontrivial M]
    (x : M) : ∃! pl : ℕ × List M, IsLeftGreedyMonoidNormalForm G pl.1 pl.2 x := by
  have _ := G.leftCancel
  rcases exists_leftGreedyMonoidNormalForm G x with ⟨p, l, hpl⟩
  refine ⟨(p, l), hpl, ?_⟩
  rintro ⟨q, m⟩ ⟨hm_chain, hqm⟩
  have h1 : G.delta ^ p * l.prod = G.delta ^ q * m.prod := hpl.2.symm.trans hqm
  have hpq : p = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : q - p = (q - p - 1) + 1 := by omega
      have heq' : l.prod = G.delta ^ (q - p) * m.prod := mul_left_cancel (a := G.delta ^ p)
        (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt), h1])
      rw [hk, pow_succ', mul_assoc] at heq'
      exact not_leftDvd_delta_prod_of_isLeftGreedyChain G hpl.1 ⟨_, heq'⟩
    · have hk : p - q = (p - q - 1) + 1 := by omega
      have heq' : m.prod = G.delta ^ (p - q) * l.prod := mul_left_cancel (a := G.delta ^ q)
        (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt), ← h1])
      rw [hk, pow_succ', mul_assoc] at heq'
      exact not_leftDvd_delta_prod_of_isLeftGreedyChain G hm_chain ⟨_, heq'⟩
  subst hpq
  exact Prod.ext rfl (unique_leftGreedyChain_of_prod_eq G hm_chain hpl.1
    (mul_left_cancel (a := G.delta ^ p) (hqm.symm.trans hpl.2)))

private theorem exists_mul_eq_delta_pow (G : GarsideMonoid M) (c : M) :
    ∃ (k : ℕ) (c' : M), c' * c = G.delta ^ k := by
  let S : Submonoid M :=
    { carrier := {x : M | ∃ (k : ℕ) (u : M), u * x = G.delta ^ k}
      one_mem' := ⟨0, 1, by simp⟩
      mul_mem' := by
        rintro a b ⟨k, u, hu⟩ ⟨m, v, hv⟩
        refine ⟨m + k, garsideConjPow G k v * u, ?_⟩
        apply envelopingGroup_ofMonoidHom_injective G
        have hhu := congrArg Semigroup.EnvelopingGroup.ofMonoidHom hu
        have hhv := congrArg Semigroup.EnvelopingGroup.ofMonoidHom hv
        have hsl := delta_zpow_mul_ofMonoidHom G (k : ℤ) v
        simp only [map_mul, map_pow, zpow_natCast] at hhu hhv hsl ⊢
        rw [mul_assoc, ← mul_assoc (Semigroup.EnvelopingGroup.ofMonoidHom u), hhu, ← mul_assoc,
          ← hsl, mul_assoc, hhv, ← pow_add, Nat.add_comm] }
  have hsub : Monoid.leftDivisors G.delta ⊆ S := fun s hs ↦
    ⟨1, leftComplement G s, by rw [pow_one, leftComplement_mul G hs]⟩
  rw [← Submonoid.closure_le] at hsub
  exact hsub (G.closure_leftDivisors_delta.symm ▸ Submonoid.mem_top c)

/-- Existence and uniqueness of canonical left-greedy normal form in `Semigroup.EnvelopingGroup M`
when `[Nontrivial M]`. -/
theorem garside_uniqueLeftGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    (g : Semigroup.EnvelopingGroup M) :
    ∃! pl : ℤ × List M, IsLeftGreedyNormalForm G pl.1 pl.2 g := by
  let ι := Semigroup.EnvelopingGroup.ofMonoidHom (M := M)
  have hleft : ∃ c d : M, g = (ι c)⁻¹ * ι d := by
    have hL : ∀ x y : M, ∃ u v : M, u * x = v * y := fun x y ↦ by
      rcases (G.isGaussian.hasLeftLcm x y).isLeftLcm_leftLcm with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
      exact ⟨u, v, hu.symm.trans hv⟩
    let H : Subgroup (Semigroup.EnvelopingGroup M) :=
      { carrier := {w | ∃ c d : M, w = (ι c)⁻¹ * ι d}
        one_mem' := ⟨1, 1, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          rcases hL d₁ c₂ with ⟨u, v, huv⟩
          refine ⟨u * c₁, v * d₂, ?_⟩
          have hmid : ι d₁ * (ι c₂)⁻¹ = (ι u)⁻¹ * ι v := by
            rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← map_mul, huv, map_mul, mul_assoc,
              mul_inv_cancel, mul_one]
          rw [mul_assoc, ← mul_assoc (ι d₁), hmid, map_mul, map_mul, mul_inv_rev]
          simp only [mul_assoc]
        inv_mem' := by rintro _ ⟨c, d, rfl⟩; exact ⟨d, c, by simp⟩ }
    exact Semigroup.EnvelopingGroup.mem_of_forall_of_mem H (fun x ↦
      show ∃ c d : M, Semigroup.EnvelopingGroup.of x = (ι c)⁻¹ * ι d from
        ⟨1, x, by simp [ι, Semigroup.EnvelopingGroup.ofMonoidHom_apply]⟩) g
  rcases hleft with ⟨c, d, rfl⟩
  rcases exists_mul_eq_delta_pow G c with ⟨k, c', hc'⟩
  have hcinv : (ι c)⁻¹ = (ι G.delta) ^ (-(k : ℤ)) * ι c' := by
    rw [zpow_neg, zpow_natCast, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul, ← map_mul, hc',
      map_pow]
  rcases exists_leftGreedyMonoidNormalForm G (c' * d) with ⟨q, l, hl_chain, hcd⟩
  have hg_nf : IsLeftGreedyNormalForm G (q - k : ℤ) l ((ι c)⁻¹ * ι d) := by
    refine ⟨hl_chain, ?_⟩
    rw [hcinv, mul_assoc, ← map_mul, hcd, map_mul, map_pow, ← zpow_natCast (ι G.delta) q,
      ← mul_assoc, ← zpow_add, add_comm (-(k : ℤ)) (q : ℤ), sub_eq_add_neg]
  refine ⟨(q - k, l), hg_nf, ?_⟩
  rintro ⟨p, m⟩ ⟨hm_chain, hpm⟩
  have heq : (ι G.delta) ^ p * ι m.prod = (ι G.delta) ^ (q - k : ℤ) * ι l.prod :=
    hpm.symm.trans hg_nf.2
  have hcmp : ∀ (p₁ p₂ : ℤ) (l₁ l₂ : List M), p₁ ≤ p₂ →
      IsLeftGreedyChain G l₁ → IsLeftGreedyChain G l₂ →
      (ι G.delta) ^ p₁ * ι l₁.prod = (ι G.delta) ^ p₂ * ι l₂.prod → (p₁, l₁) = (p₂, l₂) := by
    intro p₁ p₂ l₁ l₂ hle hl₁ hl₂ heq12
    let n : ℕ := (p₂ - p₁).toNat
    have hn : (n : ℤ) = p₂ - p₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hmul : ι l₁.prod = ι (G.delta ^ n * l₂.prod) := by
      have h' := congrArg ((ι G.delta) ^ (-p₁) * ·) heq12
      rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
        neg_add_eq_sub, ← hn, zpow_natCast] at h'
      simpa only [map_mul, map_pow] using h'
    have hu := (garside_uniqueLeftGreedyNormalForm_monoid G l₁.prod).unique
      (y₁ := (0, l₁)) (y₂ := (n, l₂)) ⟨hl₁, by rw [pow_zero, one_mul]⟩
      ⟨hl₂, envelopingGroup_ofMonoidHom_injective G hmul⟩
    exact Prod.ext (by have := (Prod.mk.inj hu).1; omega) (Prod.mk.inj hu).2
  rcases le_total p (q - k : ℤ) with hle | hge
  · exact hcmp p (q - k : ℤ) m l hle hm_chain hl_chain heq
  · exact (hcmp (q - k : ℤ) p l m hge hl_chain hm_chain heq.symm).symm

end LeftGreedyNormalForm

section RightGreedyNormalForm

variable {M : Type u} [Monoid M]

private lemma op_leftDvd_op_iff {a b : M} :
    Monoid.LeftDvd (MulOpposite.op b) (MulOpposite.op a) ↔ Monoid.RightDvd a b :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z.unop, by simpa using congrArg MulOpposite.unop hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨MulOpposite.op z, by simp [hz]⟩⟩

private lemma op_rightDvd_op_iff {a b : M} :
    Monoid.RightDvd (MulOpposite.op a) (MulOpposite.op b) ↔ Monoid.LeftDvd b a :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z.unop, by simpa using congrArg MulOpposite.unop hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨MulOpposite.op z, by simp [hz]⟩⟩

private lemma prod_map_unop_reverse (l : List Mᵐᵒᵖ) :
    (l.map MulOpposite.unop).reverse.prod = l.prod.unop := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, ih]

private lemma isAtomic_op (G : GarsideMonoid M) : Monoid.IsAtomic Mᵐᵒᵖ := by
  refine (Monoid.isAtomic_iff Mᵐᵒᵖ).mpr fun x ↦ ⟨G.isGaussian.isAtomic.atomBound x.unop, ?_⟩
  intro l hl hp
  have hle := G.isGaussian.isAtomic.length_le_atomBound (x := x.unop)
    (l := (l.map MulOpposite.unop).reverse)
    (fun b hb ↦ by
      simp only [List.mem_reverse, List.mem_map] at hb
      rcases hb with ⟨a, ha, rfl⟩
      exact fun h1 ↦ hl a ha (MulOpposite.unop_injective (by simpa using h1)))
    (by rw [prod_map_unop_reverse, hp])
  rwa [List.length_reverse, List.length_map] at hle

private lemma isGaussian_op (G : GarsideMonoid M) : Monoid.IsGaussianMonoid Mᵐᵒᵖ := by
  have _ := G.cancelMul
  have _ : IsLeftCancelMul Mᵐᵒᵖ := ⟨fun a b c h ↦ MulOpposite.unop_injective
    (mul_right_cancel (b := a.unop) (by simpa using congrArg MulOpposite.unop h))⟩
  have _ : IsRightCancelMul Mᵐᵒᵖ := ⟨fun a b c h ↦ MulOpposite.unop_injective
    (mul_left_cancel (a := a.unop) (by simpa using congrArg MulOpposite.unop h))⟩
  refine (Monoid.isGaussianMonoid_iff Mᵐᵒᵖ).mpr ⟨isAtomic_op G, inferInstance, fun x y ↦ ?_⟩
  induction x using MulOpposite.rec'; induction y using MulOpposite.rec'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases (G.isGaussian.hasLeftLcm _ _).isLeftLcm_leftLcm with ⟨h1, h2, h3⟩
    exact ⟨MulOpposite.op _, (Monoid.isRightLcm_iff _ _ _).mpr
      ⟨op_leftDvd_op_iff.mpr h1, op_leftDvd_op_iff.mpr h2, fun z hz1 hz2 ↦ by
        induction z using MulOpposite.rec'
        exact op_leftDvd_op_iff.mpr (h3 _ (op_leftDvd_op_iff.mp hz1) (op_leftDvd_op_iff.mp hz2))⟩⟩
  · rcases (G.isGaussian.hasRightLcm _ _).isRightLcm_rightLcm with ⟨h1, h2, h3⟩
    exact ⟨MulOpposite.op _, (Monoid.isLeftLcm_iff _ _ _).mpr
      ⟨op_rightDvd_op_iff.mpr h1, op_rightDvd_op_iff.mpr h2, fun z hz1 hz2 ↦ by
        induction z using MulOpposite.rec'
        exact op_rightDvd_op_iff.mpr
          (h3 _ (op_rightDvd_op_iff.mp hz1) (op_rightDvd_op_iff.mp hz2))⟩⟩
  · rcases (G.isGaussian.hasRightGcd _ _).isRightGcd_rightGcd with ⟨h1, h2, h3⟩
    exact ⟨MulOpposite.op _, (Monoid.isLeftGcd_iff _ _ _).mpr
      ⟨op_leftDvd_op_iff.mpr h1, op_leftDvd_op_iff.mpr h2, fun z hz1 hz2 ↦ by
        induction z using MulOpposite.rec'
        exact op_leftDvd_op_iff.mpr (h3 _ (op_leftDvd_op_iff.mp hz1) (op_leftDvd_op_iff.mp hz2))⟩⟩
  · rcases (G.isGaussian.hasLeftGcd _ _).isLeftGcd_leftGcd with ⟨h1, h2, h3⟩
    exact ⟨MulOpposite.op _, (Monoid.isRightGcd_iff _ _ _).mpr
      ⟨op_rightDvd_op_iff.mpr h1, op_rightDvd_op_iff.mpr h2, fun z hz1 hz2 ↦ by
        induction z using MulOpposite.rec'
        exact op_rightDvd_op_iff.mpr
          (h3 _ (op_rightDvd_op_iff.mp hz1) (op_rightDvd_op_iff.mp hz2))⟩⟩

private noncomputable def GarsideMonoid.op (G : GarsideMonoid M) :
    GarsideMonoid Mᵐᵒᵖ where
  delta := MulOpposite.op G.delta
  isGaussian := isGaussian_op G
  isBalanced_delta := (Monoid.isBalanced_iff _).mpr <| Set.ext fun x ↦ by
    induction x using MulOpposite.rec'
    simp only [Monoid.mem_leftDivisors_iff, Monoid.mem_rightDivisors_iff,
      op_leftDvd_op_iff, op_rightDvd_op_iff]
    exact (G.isBalanced_delta.leftDvd_iff_rightDvd _).symm
  finite_leftDivisors_delta := (G.finite_leftDivisors_delta.image MulOpposite.op).subset
    fun x hx ↦ by
      induction x using MulOpposite.rec'
      rw [Monoid.mem_leftDivisors_iff, op_leftDvd_op_iff, ← mem_leftDivisors_delta_iff_rightDvd G]
        at hx
      exact ⟨_, hx, rfl⟩
  closure_leftDivisors_delta := by
    let S : Submonoid M :=
      { carrier := {z : M | MulOpposite.op z ∈
          Submonoid.closure (Monoid.leftDivisors (MulOpposite.op G.delta))}
        one_mem' := by
          rw [Set.mem_ofPred_eq, MulOpposite.op_one]; exact Submonoid.one_mem _
        mul_mem' := fun {a b} ha hb ↦ by
          rw [Set.mem_ofPred_eq, MulOpposite.op_mul]; exact Submonoid.mul_mem _ hb ha }
    have hsub : Monoid.leftDivisors G.delta ⊆ S := fun s hs ↦ Submonoid.subset_closure <| by
      rw [Monoid.mem_leftDivisors_iff, op_leftDvd_op_iff]
      exact (mem_leftDivisors_delta_iff_rightDvd G).mp hs
    rw [← Submonoid.closure_le, G.closure_leftDivisors_delta] at hsub
    exact eq_top_iff.mpr fun x _ ↦ by
      induction x using MulOpposite.rec'; exact hsub (Submonoid.mem_top _)

/-- The right greedy tail `rightGcd x G.delta` of `x ∈ M`. -/
noncomputable def rightGreedyTail (G : GarsideMonoid M) (x : M) : M :=
  Monoid.rightGcd x G.delta

/-- Definitional equation for `rightGreedyTail`. -/
theorem rightGreedyTail_def (G : GarsideMonoid M) (x : M) :
    rightGreedyTail G x = Monoid.rightGcd x G.delta := by simp only [rightGreedyTail]

private theorem leftGreedyHead_op (G : GarsideMonoid M) (x : M) :
    leftGreedyHead G.op (MulOpposite.op x) = MulOpposite.op (rightGreedyTail G x) := by
  have _ := G.op.leftCancel
  refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G.op) ?_ ?_
  · have h1 := leftGreedyHead_leftDvd G.op (MulOpposite.op x)
    have h2 : Monoid.LeftDvd (leftGreedyHead G.op (MulOpposite.op x)) (MulOpposite.op G.delta) :=
      (Monoid.mem_leftDivisors_iff).mp (leftGreedyHead_mem_leftDivisors G.op (MulOpposite.op x))
    rw [← MulOpposite.op_unop (leftGreedyHead G.op (MulOpposite.op x)), op_leftDvd_op_iff] at h1 h2
    rw [← MulOpposite.op_unop (leftGreedyHead G.op (MulOpposite.op x)), op_leftDvd_op_iff,
      rightGreedyTail_def, rightDvd_rightGcd_iff G]
    exact ⟨h1, h2⟩
  · rw [leftGreedyHead_def, leftDvd_leftGcd_iff G.op]
    exact ⟨op_leftDvd_op_iff.mpr (G.isGaussian.hasRightGcd x G.delta).isRightGcd_rightGcd.1,
      op_leftDvd_op_iff.mpr (G.isGaussian.hasRightGcd x G.delta).isRightGcd_rightGcd.2.1⟩

private theorem rightComplement_op (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) :
    rightComplement G.op (MulOpposite.op s) = MulOpposite.op (leftComplement G s) :=
  rightComplement_eq_of_mul_eq G.op (by rw [← MulOpposite.op_mul, leftComplement_mul G hs]; rfl)

/-- `rightGreedyTail G x` is simple (`∈ leftDivisors G.delta`). -/
theorem rightGreedyTail_mem_leftDivisors (G : GarsideMonoid M) (x : M) :
    rightGreedyTail G x ∈ Monoid.leftDivisors G.delta :=
  (mem_leftDivisors_delta_iff_rightDvd G).mpr
    (G.isGaussian.hasRightGcd x G.delta).isRightGcd_rightGcd.2.1

/-- `rightGreedyTail G x` right-divides `x`. -/
theorem rightGreedyTail_rightDvd (G : GarsideMonoid M) (x : M) :
    Monoid.RightDvd x (rightGreedyTail G x) :=
  (G.isGaussian.hasRightGcd x G.delta).isRightGcd_rightGcd.1

/-- `rightGreedyTail G 1 = 1`. -/
@[simp] theorem rightGreedyTail_one (G : GarsideMonoid M) : rightGreedyTail G 1 = 1 :=
  MulOpposite.op_injective (by rw [← leftGreedyHead_op]; exact leftGreedyHead_one G.op)

/-- `rightGreedyTail G G.delta = G.delta`. -/
@[simp] theorem rightGreedyTail_delta (G : GarsideMonoid M) :
    rightGreedyTail G G.delta = G.delta :=
  MulOpposite.op_injective (by rw [← leftGreedyHead_op]; exact leftGreedyHead_delta G.op)

/-- `rightGreedyTail G s = s ↔ s ∈ leftDivisors G.delta`. -/
theorem rightGreedyTail_eq_self_iff (G : GarsideMonoid M) {s : M} :
    rightGreedyTail G s = s ↔ s ∈ Monoid.leftDivisors G.delta := by
  have h := leftGreedyHead_eq_self_iff G.op (s := MulOpposite.op s)
  have hop : G.op.delta = MulOpposite.op G.delta := rfl
  rwa [leftGreedyHead_op, MulOpposite.op_inj, Monoid.mem_leftDivisors_iff, hop, op_leftDvd_op_iff,
    ← mem_leftDivisors_delta_iff_rightDvd G] at h

/-- `rightGreedyTail G x = G.delta ↔ RightDvd x G.delta`. -/
theorem rightGreedyTail_eq_delta_iff (G : GarsideMonoid M) {x : M} :
    rightGreedyTail G x = G.delta ↔ Monoid.RightDvd x G.delta := by
  have h := leftGreedyHead_eq_delta_iff G.op (x := MulOpposite.op x)
  rwa [leftGreedyHead_op, GarsideMonoid.op, MulOpposite.op_inj, op_leftDvd_op_iff] at h

/-- Every non-identity element `x ≠ 1` has `rightGreedyTail G x ≠ 1`. -/
theorem rightGreedyTail_ne_one_of_ne_one (G : GarsideMonoid M) {x : M} (hx : x ≠ 1) :
    rightGreedyTail G x ≠ 1 := by
  have h := leftGreedyHead_ne_one_of_ne_one G.op (x := MulOpposite.op x) (by simpa using hx)
  simpa [leftGreedyHead_op] using h

/-- Fundamental tail factorization identity:
`rightGreedyTail (y * x) = rightGreedyTail (rightGreedyTail y * x)`. -/
theorem rightGreedyTail_mul (G : GarsideMonoid M) (y x : M) :
    rightGreedyTail G (y * x) = rightGreedyTail G (rightGreedyTail G y * x) :=
  MulOpposite.op_injective <| by
    simpa [← leftGreedyHead_op, MulOpposite.op_mul] using
      leftGreedyHead_mul G.op (MulOpposite.op x) (MulOpposite.op y)

private theorem leftGcd_op_eq_one_iff (G : GarsideMonoid M) (a b : M) :
    Monoid.leftGcd (MulOpposite.op a) (MulOpposite.op b) = 1 ↔ Monoid.rightGcd b a = 1 := by
  have _ := G.op.leftCancel; have _ := G.rightCancel
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · refine ((G.isGaussian.hasRightGcd _ _).isRightGcd_rightGcd.symm.rightGcd_eq
      (hasNoNontrivialUnit G)).symm.trans ?_
    rw [← MulOpposite.op_inj, MulOpposite.op_one, ← h1]
    refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G.op) ?_ ?_
    · exact (leftDvd_leftGcd_iff G.op _ _ _).mpr
        ⟨op_leftDvd_op_iff.mpr (G.isGaussian.hasRightGcd _ _).isRightGcd_rightGcd.1,
         op_leftDvd_op_iff.mpr (G.isGaussian.hasRightGcd _ _).isRightGcd_rightGcd.2.1⟩
    · have hleft :=
        (G.op.isGaussian.hasLeftGcd (MulOpposite.op a) (MulOpposite.op b)).isLeftGcd_leftGcd
      rw [h1] at hleft
      have ha' : Monoid.LeftDvd (MulOpposite.op (1 : M)) (MulOpposite.op a) := by
        rw [MulOpposite.op_one]; exact hleft.1
      have hb' : Monoid.LeftDvd (MulOpposite.op (1 : M)) (MulOpposite.op b) := by
        rw [MulOpposite.op_one]; exact hleft.2.1
      rw [h1, ← MulOpposite.op_one]
      exact op_leftDvd_op_iff.mpr ((rightDvd_rightGcd_iff G _ _ 1).mpr
        ⟨op_leftDvd_op_iff.mp ha', op_leftDvd_op_iff.mp hb'⟩)
  · refine Monoid.leftDvd_antisymm (hasNoNontrivialUnit G.op) ?_ (Monoid.one_leftDvd _)
    have hleft :=
      (G.op.isGaussian.hasLeftGcd (MulOpposite.op a) (MulOpposite.op b)).isLeftGcd_leftGcd
    have h1' := hleft.1; have h2' := hleft.2.1
    rw [← MulOpposite.op_unop (Monoid.leftGcd (MulOpposite.op a) (MulOpposite.op b)),
      op_leftDvd_op_iff] at h1' h2'
    have hd := (rightDvd_rightGcd_iff G b a
      (Monoid.leftGcd (MulOpposite.op a) (MulOpposite.op b)).unop).mpr ⟨h2', h1'⟩
    rw [h1] at hd
    rw [← MulOpposite.op_unop (Monoid.leftGcd (MulOpposite.op a) (MulOpposite.op b)),
      ← MulOpposite.op_one, op_leftDvd_op_iff]
    exact hd

/-- Right-weightedness characterization: for simple `s ∈ [1, Δ]`,
`rightGreedyTail (y * s) = s ↔ rightGcd (rightGreedyTail y) (leftComplement s) = 1`. -/
theorem rightGreedyTail_mul_simple_eq_self_iff (G : GarsideMonoid M) {s : M}
    (hs : s ∈ Monoid.leftDivisors G.delta) (y : M) :
    rightGreedyTail G (y * s) = s ↔
      Monoid.rightGcd (rightGreedyTail G y) (leftComplement G s) = 1 := by
  have hsop : MulOpposite.op s ∈ Monoid.leftDivisors G.op.delta := by
    rw [Monoid.mem_leftDivisors_iff, GarsideMonoid.op, op_leftDvd_op_iff]
    exact (mem_leftDivisors_delta_iff_rightDvd G).mp hs
  have h := leftGreedyHead_mul_simple_eq_self_iff G.op hsop (MulOpposite.op y)
  rw [← MulOpposite.op_mul, leftGreedyHead_op, MulOpposite.op_inj, leftGreedyHead_op,
    rightComplement_op G hs] at h
  exact h.trans (leftGcd_op_eq_one_iff G (leftComplement G s) (rightGreedyTail G y))

/-- A list `[s₁, ..., sᵣ]` is a right-greedy simple chain if every letter lies in
`[1, Δ] \ {1, Δ}` and adjacent letters satisfy `rightGcd sᵢ (∂_L sᵢ₊₁) = 1`. -/
def IsRightGreedyChain (G : GarsideMonoid M) : List M → Prop
  | [] => True
  | [s] => IsProperSimple G s
  | s₁ :: s₂ :: rest =>
      IsProperSimple G s₁ ∧ Monoid.rightGcd s₁ (leftComplement G s₂) = 1 ∧
        IsRightGreedyChain G (s₂ :: rest)

@[simp] theorem isRightGreedyChain_nil (G : GarsideMonoid M) : IsRightGreedyChain G [] := by trivial

@[simp] theorem isRightGreedyChain_singleton (G : GarsideMonoid M) (s : M) :
    IsRightGreedyChain G [s] ↔ IsProperSimple G s := by rfl

@[simp] theorem isRightGreedyChain_cons_cons (G : GarsideMonoid M) (s₁ s₂ : M) (rest : List M) :
    IsRightGreedyChain G (s₁ :: s₂ :: rest) ↔ IsProperSimple G s₁ ∧
      Monoid.rightGcd s₁ (leftComplement G s₂) = 1 ∧ IsRightGreedyChain G (s₂ :: rest) := by rfl

/-- All entries of a right-greedy chain are proper simple elements. -/
theorem isProperSimple_of_mem_isRightGreedyChain {G : GarsideMonoid M} {l : List M}
    (hl : IsRightGreedyChain G l) {s : M} (hs : s ∈ l) : IsProperSimple G s := by
  induction l with
  | nil => simp at hs
  | cons a t ih =>
    cases t with
    | nil => simp only [List.mem_singleton] at hs; subst hs; exact hl
    | cons b r =>
      rcases List.mem_cons.mp hs with rfl | ht
      · exact hl.1
      · exact ih hl.2.2 ht

private theorem isLeftGreedyChain_append_two {N : Type u} [Monoid N] (H : GarsideMonoid N)
    (x y : N) : ∀ r : List N, IsLeftGreedyChain H (r ++ [x, y]) ↔
      IsLeftGreedyChain H (r ++ [x]) ∧ Monoid.leftGcd (rightComplement H x) y = 1 ∧
        IsProperSimple H y
  | [] => by simp [IsLeftGreedyChain]
  | [a] => by simp [IsLeftGreedyChain, and_assoc]
  | a :: b :: t => by
    dsimp only [IsLeftGreedyChain, List.cons_append]
    rw [← List.cons_append, isLeftGreedyChain_append_two H x y (b :: t), List.cons_append,
      and_assoc, and_assoc]

private theorem isProperSimple_op_iff (G : GarsideMonoid M) (s : M) :
    IsProperSimple G.op (MulOpposite.op s) ↔ IsProperSimple G s := by
  have hop : G.op.delta = MulOpposite.op G.delta := rfl
  rw [isProperSimple_iff, isProperSimple_iff, Monoid.mem_leftDivisors_iff, hop,
    op_leftDvd_op_iff, ← mem_leftDivisors_delta_iff_rightDvd G, ← MulOpposite.op_one]
  simp only [ne_eq, MulOpposite.op_inj]

private theorem isRightGreedyChain_iff_op (G : GarsideMonoid M) :
    ∀ l : List M, IsRightGreedyChain G l ↔ IsLeftGreedyChain G.op (l.reverse.map MulOpposite.op)
  | [] => by simp [IsRightGreedyChain]
  | [s] => (isProperSimple_op_iff G s).symm
  | s₁ :: s₂ :: rest => by
    have ih := isRightGreedyChain_iff_op G (s₂ :: rest)
    have hrev : ((s₁ :: s₂ :: rest).reverse.map MulOpposite.op) =
        (rest.reverse.map MulOpposite.op) ++ [MulOpposite.op s₂, MulOpposite.op s₁] := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    have hrev₂ : ((s₂ :: rest).reverse.map MulOpposite.op) =
        (rest.reverse.map MulOpposite.op) ++ [MulOpposite.op s₂] := by
      simp [List.reverse_cons, List.map_append]
    rw [hrev, isLeftGreedyChain_append_two, ← hrev₂, ← ih]
    simp only [IsRightGreedyChain]
    refine ⟨fun ⟨hs₁, hwt, hrest⟩ ↦ ⟨hrest, ?_, (isProperSimple_op_iff G s₁).mpr hs₁⟩,
      fun ⟨hrest, hwt, hs₁⟩ ↦ ⟨(isProperSimple_op_iff G s₁).mp hs₁, ?_, hrest⟩⟩
    · rw [rightComplement_op G
        (isProperSimple_of_mem_isRightGreedyChain hrest List.mem_cons_self).1,
        leftGcd_op_eq_one_iff G]
      exact hwt
    · rw [rightComplement_op G
        (isProperSimple_of_mem_isRightGreedyChain hrest List.mem_cons_self).1,
        leftGcd_op_eq_one_iff G] at hwt
      exact hwt

private theorem prod_map_op_reverse (l : List M) :
    (l.reverse.map MulOpposite.op).prod = MulOpposite.op l.prod := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, List.prod_cons, MulOpposite.op_mul]

/-- Right greedy tail of the product of a nonempty right-greedy chain is its last element. -/
theorem rightGreedyTail_prod_of_isRightGreedyChain (G : GarsideMonoid M) {s : M} {t : List M}
    (h : IsRightGreedyChain G (s :: t)) :
    rightGreedyTail G (s :: t).prod = (s :: t).getLast (List.cons_ne_nil s t) := by
  have hop := (isRightGreedyChain_iff_op G (s :: t)).mp h
  have hne : ((s :: t).reverse.map MulOpposite.op) ≠ [] := by simp
  obtain ⟨h0, t0, hsplit⟩ := List.exists_cons_of_ne_nil hne
  have hhead : h0 = MulOpposite.op ((s :: t).getLast (List.cons_ne_nil s t)) := by
    have h1 := congrArg List.head? hsplit
    rw [List.head?_cons, List.head?_map, List.head?_reverse,
      List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil s t)] at h1
    exact Option.some.inj h1.symm
  rw [hsplit] at hop
  have hh := leftGreedyHead_prod_of_isLeftGreedyChain G.op hop
  rw [← hsplit, prod_map_op_reverse, leftGreedyHead_op, hhead, MulOpposite.op_inj] at hh
  exact hh

/-- A right-greedy normal form `(p, l)` of an element `x ∈ M` (`x = l.prod * Δ^p`). -/
def IsRightGreedyMonoidNormalForm (G : GarsideMonoid M) (p : ℕ) (l : List M) (x : M) :
    Prop := IsRightGreedyChain G l ∧ x = l.prod * G.delta ^ p

@[simp] theorem isRightGreedyMonoidNormalForm_iff (G : GarsideMonoid M) (p : ℕ) (l : List M)
    (x : M) : IsRightGreedyMonoidNormalForm G p l x ↔
      IsRightGreedyChain G l ∧ x = l.prod * G.delta ^ p := by rfl

/-- A right-greedy normal form `(p, l)` of an element `g ∈ G(M)` (`g = ι(l.prod) * ι(Δ)^p`). -/
def IsRightGreedyNormalForm (G : GarsideMonoid M) (p : ℤ) (l : List M)
    (g : Semigroup.EnvelopingGroup M) : Prop :=
  IsRightGreedyChain G l ∧
    g = Semigroup.EnvelopingGroup.ofMonoidHom l.prod *
      (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p

@[simp] theorem isRightGreedyNormalForm_iff (G : GarsideMonoid M) (p : ℤ) (l : List M)
    (g : Semigroup.EnvelopingGroup M) : IsRightGreedyNormalForm G p l g ↔
      IsRightGreedyChain G l ∧ g = Semigroup.EnvelopingGroup.ofMonoidHom l.prod *
        (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p := by rfl

/-- Existence of right-greedy normal form in the monoid `M`. -/
theorem exists_rightGreedyMonoidNormalForm (G : GarsideMonoid M) (x : M) :
    ∃ (p : ℕ) (l : List M), IsRightGreedyMonoidNormalForm G p l x := by
  rcases exists_leftGreedyMonoidNormalForm G.op (MulOpposite.op x) with ⟨p, l, hl, hx⟩
  refine ⟨p, (l.map MulOpposite.unop).reverse,
    (isRightGreedyChain_iff_op G _).mpr (by simpa [List.reverse_reverse, List.map_map]), ?_⟩
  apply MulOpposite.op_injective; rw [MulOpposite.op_mul, MulOpposite.op_pow,
    ← prod_map_op_reverse, List.reverse_reverse, List.map_map]; simpa [GarsideMonoid.op] using hx

/-- Existence and uniqueness of canonical right-greedy normal form in `M` when `[Nontrivial M]`. -/
theorem garside_uniqueRightGreedyNormalForm_monoid (G : GarsideMonoid M) [Nontrivial M]
    (x : M) : ∃! pl : ℕ × List M, IsRightGreedyMonoidNormalForm G pl.1 pl.2 x := by
  have _ : Nontrivial Mᵐᵒᵖ := ⟨⟨MulOpposite.op (exists_pair_ne M).choose,
    MulOpposite.op (exists_pair_ne M).choose_spec.choose,
    fun h ↦ (exists_pair_ne M).choose_spec.choose_spec (MulOpposite.op_injective h)⟩⟩
  let e : (ℕ × List M) ≃ (ℕ × List Mᵐᵒᵖ) :=
    ⟨fun pl ↦ (pl.1, pl.2.reverse.map MulOpposite.op),
     fun pl ↦ (pl.1, (pl.2.map MulOpposite.unop).reverse),
     fun ⟨p, l⟩ ↦ by simp [List.map_map], fun ⟨p, l⟩ ↦ by simp [List.map_map]⟩
  have hiff : ∀ ab : ℕ × List M, IsRightGreedyMonoidNormalForm G ab.1 ab.2 x ↔
      IsLeftGreedyMonoidNormalForm G.op (e ab).1 (e ab).2 (MulOpposite.op x) := fun ⟨p, l⟩ ↦ by
    simp only [IsRightGreedyMonoidNormalForm, IsLeftGreedyMonoidNormalForm,
      isRightGreedyChain_iff_op, e, GarsideMonoid.op]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg MulOpposite.op h
      rw [MulOpposite.op_mul, MulOpposite.op_pow, ← prod_map_op_reverse] at h'; simpa using h'
    · apply MulOpposite.op_injective
      rw [MulOpposite.op_mul, MulOpposite.op_pow, ← prod_map_op_reverse]; simpa using h
  rcases garside_uniqueLeftGreedyNormalForm_monoid G.op (MulOpposite.op x) with ⟨pl, hpl, huniq⟩
  exact ⟨e.symm pl, (hiff (e.symm pl)).mpr (by simpa using hpl),
    fun ab hab ↦ e.eq_symm_apply.mpr (huniq (e ab) ((hiff ab).mp hab))⟩

private noncomputable def envelopingGroupOpEquiv :
    Semigroup.EnvelopingGroup Mᵐᵒᵖ ≃* (Semigroup.EnvelopingGroup M)ᵐᵒᵖ where
  toFun := Semigroup.EnvelopingGroup.lift
    ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of x.unop),
     fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩
  invFun w := (Semigroup.EnvelopingGroup.lift
    ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of (MulOpposite.op x)),
     fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩ w.unop).unop
  left_inv w := by
    let φ : Semigroup.EnvelopingGroup Mᵐᵒᵖ →* Semigroup.EnvelopingGroup Mᵐᵒᵖ :=
      { toFun := fun z ↦ (Semigroup.EnvelopingGroup.lift
          ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of (MulOpposite.op x)),
           fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩
          (Semigroup.EnvelopingGroup.lift
            ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of x.unop),
             fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩ z).unop).unop
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [MulOpposite.unop_mul, map_mul] }
    exact congrFun (congrArg DFunLike.coe (Semigroup.EnvelopingGroup.hom_ext (φ := φ)
      (ψ := MonoidHom.id _) fun x ↦ by simp [φ, Semigroup.EnvelopingGroup.lift_of])) w
  right_inv w := by
    let ψ : Semigroup.EnvelopingGroup M →* Semigroup.EnvelopingGroup M :=
      { toFun := fun z ↦ (Semigroup.EnvelopingGroup.lift
          ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of x.unop),
           fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩
          (Semigroup.EnvelopingGroup.lift
            ⟨fun x ↦ MulOpposite.op (Semigroup.EnvelopingGroup.of (MulOpposite.op x)),
             fun x y ↦ by simp [MulOpposite.op_mul, map_mul]⟩ z).unop).unop
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [MulOpposite.unop_mul, map_mul] }
    have hψ := congrFun (congrArg DFunLike.coe (Semigroup.EnvelopingGroup.hom_ext (φ := ψ)
      (ψ := MonoidHom.id _) fun x ↦ by simp [ψ, Semigroup.EnvelopingGroup.lift_of])) w.unop
    exact MulOpposite.unop_injective (by simpa [ψ] using hψ)
  map_mul' := map_mul _

/-- Existence and uniqueness of canonical right-greedy normal form in
`Semigroup.EnvelopingGroup M` when `[Nontrivial M]`. -/
theorem garside_uniqueRightGreedyNormalForm (G : GarsideMonoid M) [Nontrivial M]
    (g : Semigroup.EnvelopingGroup M) :
    ∃! pl : ℤ × List M, IsRightGreedyNormalForm G pl.1 pl.2 g := by
  have _ : Nontrivial Mᵐᵒᵖ := ⟨⟨MulOpposite.op (exists_pair_ne M).choose,
    MulOpposite.op (exists_pair_ne M).choose_spec.choose,
    fun h ↦ (exists_pair_ne M).choose_spec.choose_spec (MulOpposite.op_injective h)⟩⟩
  let e : (ℤ × List M) ≃ (ℤ × List Mᵐᵒᵖ) :=
    ⟨fun pl ↦ (pl.1, pl.2.reverse.map MulOpposite.op),
     fun pl ↦ (pl.1, (pl.2.map MulOpposite.unop).reverse),
     fun ⟨p, l⟩ ↦ by simp [List.map_map], fun ⟨p, l⟩ ↦ by simp [List.map_map]⟩
  let gop := (envelopingGroupOpEquiv (M := M)).symm (MulOpposite.op g)
  have hop_of : ∀ x : M, (envelopingGroupOpEquiv (M := M))
      (Semigroup.EnvelopingGroup.ofMonoidHom (MulOpposite.op x)) =
      MulOpposite.op (Semigroup.EnvelopingGroup.ofMonoidHom x) := fun x ↦ by
    simp [envelopingGroupOpEquiv, Semigroup.EnvelopingGroup.ofMonoidHom_apply,
      Semigroup.EnvelopingGroup.lift_of]
  have hiff : ∀ ab : ℤ × List M, IsRightGreedyNormalForm G ab.1 ab.2 g ↔
      IsLeftGreedyNormalForm G.op (e ab).1 (e ab).2 gop := fun ⟨p, l⟩ ↦ by
    simp only [IsRightGreedyNormalForm, IsLeftGreedyNormalForm, isRightGreedyChain_iff_op, e]
    refine and_congr_right fun _ ↦ ?_
    have heq : gop = (Semigroup.EnvelopingGroup.ofMonoidHom G.op.delta) ^ p *
        Semigroup.EnvelopingGroup.ofMonoidHom (l.reverse.map MulOpposite.op).prod ↔
        g = Semigroup.EnvelopingGroup.ofMonoidHom l.prod *
          (Semigroup.EnvelopingGroup.ofMonoidHom G.delta) ^ p := by
      rw [← (envelopingGroupOpEquiv (M := M)).apply_eq_iff_eq]
      simp only [gop, MulEquiv.apply_symm_apply, map_mul, map_zpow, prod_map_op_reverse,
        GarsideMonoid.op, hop_of, ← MulOpposite.op_zpow, ← MulOpposite.op_mul,
        MulOpposite.op_inj]
    exact heq.symm
  rcases garside_uniqueLeftGreedyNormalForm G.op gop with ⟨pl, hpl, huniq⟩
  exact ⟨e.symm pl, (hiff (e.symm pl)).mpr (by simpa using hpl),
    fun ab hab ↦ e.eq_symm_apply.mpr (huniq (e ab) ((hiff ab).mp hab))⟩

end RightGreedyNormalForm

end Dynamics.SoficSturmianGarside
