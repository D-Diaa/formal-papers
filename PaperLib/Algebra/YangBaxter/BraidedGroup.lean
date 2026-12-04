module

public import PaperLib.Algebra.YangBaxter.SkewBrace

import Mathlib.GroupTheory.Perm.Fin

/-!
# Lu--Yan--Zhu Braided Groups and Ghobadi Group Drinfeld Twists

This module formalizes Lu--Yan--Zhu **braided groups** $(G, r)$ on canonical `Group` carriers,
their equivalence with compatible left/right group actions and with Guarnieri--Vendramin
`SkewLeftBrace` structures, the characterization of involutive and rack-type braidings,
Kulish--Mudrov / Ghobadi set-theoretic **Drinfeld twists**, and Ghobadi **group Drinfeld twists**
including the twisted braided group $(G^F, F r F^{-1})$ and groupoid closure under identities,
composition, and inversion.

## Main declarations

- `YangBaxter.IsBraiding`, `YangBaxter.isBraiding_def`, `YangBaxter.isBraiding_iff`,
  `YangBaxter.isBraiding_iff_actions`, `YangBaxter.IsBraiding.isYBESolution`,
  `YangBaxter.IsBraiding.isNondegenerateYBESolution`, `YangBaxter.IsBraiding.ybeLeft_inv_right`,
  `YangBaxter.IsBraiding.ybeRight_inv_left`: Lu--Yan--Zhu braidings, action laws, inverse
  formulas, Yang--Baxter non-degeneracy, and compatible-action characterization.
- `SkewLeftBrace.isBraiding_toBraidSolution`, `YangBaxter.braidingAdd`,
  `YangBaxter.IsBraiding.toSkewLeftBrace`, `YangBaxter.IsBraiding.toBraidSolution_toSkewLeftBrace`,
  `SkewLeftBrace.braidingAdd_toBraidSolution`, `YangBaxter.IsBraiding.isInvolutive_iff_add_comm`:
  Guarnieri--Vendramin / Rump correspondence between braided groups and skew left braces.
- `YangBaxter.trivialBraiding`, `YangBaxter.isBraiding_trivialBraiding`,
  `YangBaxter.isBraiding_swap_iff_comm`, `YangBaxter.IsBraiding.eq_trivialBraiding_iff_fst`:
  conjugation braiding of a trivial skew brace, abelian characterization of `Prod.swap`, and
  rack-type characterization.
- `YangBaxter.IsDrinfeldTwist`, `YangBaxter.HasDrinfeldTwist`, `YangBaxter.twistSol`,
  `YangBaxter.IsDrinfeldTwist.isYBESolution_twist`, `YangBaxter.IsDrinfeldTwist.id`,
  `YangBaxter.IsDrinfeldTwist.comp`, `YangBaxter.IsDrinfeldTwist.inv`:
  set-theoretic Drinfeld twists, twisted Yang--Baxter solutions, and groupoid closure.
- `YangBaxter.IsGroupDrinfeldTwist`, `YangBaxter.HasGroupDrinfeldTwist`,
  `YangBaxter.twistedGroup`, `YangBaxter.IsGroupDrinfeldTwist.isBraiding_twist`,
  `YangBaxter.IsGroupDrinfeldTwist.id`, `YangBaxter.IsGroupDrinfeldTwist.comp`,
  `YangBaxter.IsGroupDrinfeldTwist.inv`:
  Ghobadi group Drinfeld twists, twisted braided group $(G^F, F r F^{-1})$, and groupoid closure.
- Positive and negative nontrivial separation witnesses for `YangBaxter.IsBraiding`,
  `YangBaxter.IsDrinfeldTwist`, and `YangBaxter.IsGroupDrinfeldTwist`.
-/

@[expose] public section

namespace YangBaxter

/-! ### Section 1: Lu--Yan--Zhu Braided Groups -/

section BraidedGroup

variable {G : Type*} [Group G]

/-- A map $r : G \times G \to G \times G$ on a group $G$ is a Lu--Yan--Zhu **braiding** if $r$ is
bijective and satisfies $r(a, 1) = (1, a)$, $r(1, b) = (b, 1)$, the hexagon laws
$r \circ m_{23} = m_{12} \circ r_{23} \circ r_{12}$ and
$r \circ m_{12} = m_{23} \circ r_{12} \circ r_{23}$, and $m \circ r = m$. -/
def IsBraiding (r : G × G → G × G) : Prop :=
  Function.Bijective r ∧
    (∀ a : G, r (a, 1) = (1, a)) ∧ (∀ b : G, r (1, b) = (b, 1)) ∧
    (∀ a b c : G, r (a, b * c) =
      ((r (a, b)).1 * (r ((r (a, b)).2, c)).1, (r ((r (a, b)).2, c)).2)) ∧
    (∀ a b c : G, r (a * b, c) =
      ((r (a, (r (b, c)).1)).1, (r (a, (r (b, c)).1)).2 * (r (b, c)).2)) ∧
    (∀ a b : G, (r (a, b)).1 * (r (a, b)).2 = a * b)

/-- Definitional equality for `YangBaxter.IsBraiding`. -/
theorem isBraiding_def (r : G × G → G × G) :
    IsBraiding r =
      (Function.Bijective r ∧
        (∀ a : G, r (a, 1) = (1, a)) ∧ (∀ b : G, r (1, b) = (b, 1)) ∧
        (∀ a b c : G, r (a, b * c) =
          ((r (a, b)).1 * (r ((r (a, b)).2, c)).1, (r ((r (a, b)).2, c)).2)) ∧
        (∀ a b c : G, r (a * b, c) =
          ((r (a, (r (b, c)).1)).1, (r (a, (r (b, c)).1)).2 * (r (b, c)).2)) ∧
        (∀ a b : G, (r (a, b)).1 * (r (a, b)).2 = a * b)) := rfl

@[simp, grind =]
theorem isBraiding_iff (r : G × G → G × G) :
    IsBraiding r ↔
      Function.Bijective r ∧
        (∀ a : G, r (a, 1) = (1, a)) ∧ (∀ b : G, r (1, b) = (b, 1)) ∧
        (∀ a b c : G, r (a, b * c) =
          ((r (a, b)).1 * (r ((r (a, b)).2, c)).1, (r ((r (a, b)).2, c)).2)) ∧
        (∀ a b c : G, r (a * b, c) =
          ((r (a, (r (b, c)).1)).1, (r (a, (r (b, c)).1)).2 * (r (b, c)).2)) ∧
        (∀ a b : G, (r (a, b)).1 * (r (a, b)).2 = a * b) := Iff.rfl

/-- The additive operation $a +_r b = a \cdot (a^{-1} \rightharpoonup b)$ induced by a map
$r : G \times G \to G \times G$ on a group $G$. -/
def braidingAdd (r : G × G → G × G) (a b : G) : G := a * ybeLeft r a⁻¹ b

/-- Definitional equality for `YangBaxter.braidingAdd`. -/
theorem braidingAdd_def (r : G × G → G × G) (a : G) :
    braidingAdd r a = fun b ↦ a * ybeLeft r a⁻¹ b := rfl

@[simp, grind =]
theorem braidingAdd_apply (r : G × G → G × G) (a b : G) :
    braidingAdd r a b = a * ybeLeft r a⁻¹ b := rfl

private theorem braidingAdd_assoc_of_actions {r : G × G → G × G}
    (hl1 : ∀ b : G, ybeLeft r 1 b = b)
    (hlm : ∀ a b c : G, ybeLeft r (a * b) c = ybeLeft r a (ybeLeft r b c))
    (hhex1 : ∀ a b c : G, ybeLeft r a (b * c) = ybeLeft r a b * ybeLeft r (ybeRight r b a) c)
    (hprod : ∀ a b : G, ybeLeft r a b * ybeRight r b a = a * b) (a b c : G) :
    braidingAdd r (braidingAdd r a b) c = braidingAdd r a (braidingAdd r b c) := by
  simp only [braidingAdd_apply]
  have hl_inv : ∀ x y : G, ybeLeft r x⁻¹ (ybeLeft r x y) = y := fun x y ↦ by
    rw [← hlm, inv_mul_cancel, hl1]
  have hl_inv' : ∀ x y : G, ybeLeft r x (ybeLeft r x⁻¹ y) = y := fun x y ↦ by
    rw [← hlm, mul_inv_cancel, hl1]
  have h_rhs : ybeRight r (ybeLeft r a⁻¹ b) a = b⁻¹ * (a * ybeLeft r a⁻¹ b) := by
    have hp := hprod a (ybeLeft r a⁻¹ b); rw [hl_inv'] at hp; exact eq_inv_mul_of_mul_eq hp
  have h_inv_step : ybeLeft r (ybeRight r (ybeLeft r a⁻¹ b) a)⁻¹ (ybeLeft r b⁻¹ c) =
      ybeLeft r (a * ybeLeft r a⁻¹ b)⁻¹ c := by
    rw [h_rhs, mul_inv_rev, inv_inv, hlm, hl_inv']
  have h_hex := hhex1 a (ybeLeft r a⁻¹ b) (ybeLeft r (a * ybeLeft r a⁻¹ b)⁻¹ c)
  have h_hex2 : ybeLeft r a (ybeLeft r a⁻¹ b * ybeLeft r (a * ybeLeft r a⁻¹ b)⁻¹ c) =
      b * ybeLeft r b⁻¹ c := by
    rw [h_hex, hl_inv', ← h_inv_step, ← hlm, mul_inv_cancel, hl1]
  rw [show ybeLeft r a⁻¹ (b * ybeLeft r b⁻¹ c) =
    ybeLeft r a⁻¹ b * ybeLeft r (a * ybeLeft r a⁻¹ b)⁻¹ c by rw [← h_hex2, hl_inv], mul_assoc]

namespace IsBraiding

variable {r : G × G → G × G}

/-- The braiding map $r$ is bijective. -/
theorem bijective (hr : IsBraiding r) : Function.Bijective r := hr.1

/-- First unit axiom $r(a, 1) = (1, a)$. -/
theorem map_one_right (hr : IsBraiding r) (a : G) : r (a, 1) = (1, a) := hr.2.1 a

/-- Second unit axiom $r(1, b) = (b, 1)$. -/
theorem map_one_left (hr : IsBraiding r) (b : G) : r (1, b) = (b, 1) := hr.2.2.1 b

/-- First unit action identity $a \rightharpoonup 1 = 1$. -/
@[grind =]
theorem ybeLeft_one_right (hr : IsBraiding r) (a : G) : ybeLeft r a 1 = 1 :=
  congrArg Prod.fst (hr.2.1 a)

/-- Left action of the identity element: $1 \rightharpoonup b = b$. -/
@[grind =]
theorem ybeLeft_one_left (hr : IsBraiding r) (b : G) : ybeLeft r 1 b = b :=
  congrArg Prod.fst (hr.2.2.1 b)

/-- Second unit action identity $1 \leftharpoonup b = 1$. -/
@[grind =]
theorem ybeRight_one_left (hr : IsBraiding r) (b : G) : ybeRight r b 1 = 1 :=
  congrArg Prod.snd (hr.2.2.1 b)

/-- Right action of the identity element: $a \leftharpoonup 1 = a$. -/
@[grind =]
theorem ybeRight_one_right (hr : IsBraiding r) (a : G) : ybeRight r 1 a = a :=
  congrArg Prod.snd (hr.2.1 a)

/-- Left group action law:
$(a \cdot b) \rightharpoonup c = a \rightharpoonup (b \rightharpoonup c)$. -/
theorem ybeLeft_mul_left (hr : IsBraiding r) (a b c : G) :
    ybeLeft r (a * b) c = ybeLeft r a (ybeLeft r b c) := by
  simpa only [ybeLeft_apply] using congrArg Prod.fst (hr.2.2.2.2.1 a b c)

/-- Right group action law:
$a \leftharpoonup (b \cdot c) = (a \leftharpoonup b) \leftharpoonup c$. -/
theorem ybeRight_mul_right (hr : IsBraiding r) (a b c : G) :
    ybeRight r (b * c) a = ybeRight r c (ybeRight r b a) := by
  simpa only [ybeRight_apply] using congrArg Prod.snd (hr.2.2.2.1 a b c)

/-- First hexagon identity:
$a \rightharpoonup (b \cdot c) =
(a \rightharpoonup b) \cdot ((a \leftharpoonup b) \rightharpoonup c)$. -/
theorem ybeLeft_mul_right (hr : IsBraiding r) (a b c : G) :
    ybeLeft r a (b * c) = ybeLeft r a b * ybeLeft r (ybeRight r b a) c := by
  simpa only [ybeLeft_apply, ybeRight_apply] using congrArg Prod.fst (hr.2.2.2.1 a b c)

/-- Second hexagon identity:
$(a \cdot b) \leftharpoonup c =
(a \leftharpoonup (b \rightharpoonup c)) \cdot (b \leftharpoonup c)$. -/
theorem ybeRight_mul_left (hr : IsBraiding r) (a b c : G) :
    ybeRight r c (a * b) = ybeRight r (ybeLeft r b c) a * ybeRight r c b := by
  simpa only [ybeLeft_apply, ybeRight_apply] using congrArg Prod.snd (hr.2.2.2.2.1 a b c)

/-- Product preservation law: $(a \rightharpoonup b) \cdot (a \leftharpoonup b) = a \cdot b$. -/
theorem ybeLeft_mul_ybeRight (hr : IsBraiding r) (a b : G) :
    ybeLeft r a b * ybeRight r b a = a * b := hr.2.2.2.2.2 a b

/-- Left cancellation for the left action: $a^{-1} \rightharpoonup (a \rightharpoonup b) = b$. -/
@[grind =]
theorem ybeLeft_inv_ybeLeft (hr : IsBraiding r) (a b : G) :
    ybeLeft r a⁻¹ (ybeLeft r a b) = b := by
  rw [← hr.ybeLeft_mul_left, inv_mul_cancel, hr.ybeLeft_one_left]

/-- Right cancellation for the left action: $a \rightharpoonup (a^{-1} \rightharpoonup b) = b$. -/
@[grind =]
theorem ybeLeft_ybeLeft_inv (hr : IsBraiding r) (a b : G) :
    ybeLeft r a (ybeLeft r a⁻¹ b) = b := by
  rw [← hr.ybeLeft_mul_left, mul_inv_cancel, hr.ybeLeft_one_left]

/-- Cancellation for the right action: $(a \leftharpoonup b) \leftharpoonup b^{-1} = a$. -/
@[grind =]
theorem ybeRight_inv_ybeRight (hr : IsBraiding r) (a b : G) :
    ybeRight r b⁻¹ (ybeRight r b a) = a := by
  rw [← hr.ybeRight_mul_right, mul_inv_cancel, hr.ybeRight_one_right]

/-- Inverse cancellation for the right action: $(a \leftharpoonup b^{-1}) \leftharpoonup b = a$. -/
@[grind =]
theorem ybeRight_ybeRight_inv (hr : IsBraiding r) (a b : G) :
    ybeRight r b (ybeRight r b⁻¹ a) = a := by
  rw [← hr.ybeRight_mul_right, inv_mul_cancel, hr.ybeRight_one_right]

/-- Every left component map $b \mapsto a \rightharpoonup b$ of a braiding is bijective. -/
theorem bijective_ybeLeft (hr : IsBraiding r) (a : G) : Function.Bijective (ybeLeft r a) :=
  ⟨Function.LeftInverse.injective (hr.ybeLeft_inv_ybeLeft a),
    Function.RightInverse.surjective (hr.ybeLeft_ybeLeft_inv a)⟩

/-- Every right component map $a \mapsto a \leftharpoonup b$ of a braiding is bijective. -/
theorem bijective_ybeRight (hr : IsBraiding r) (b : G) : Function.Bijective (ybeRight r b) :=
  ⟨Function.LeftInverse.injective (fun a ↦ hr.ybeRight_inv_ybeRight a b),
    Function.RightInverse.surjective (fun a ↦ hr.ybeRight_ybeRight_inv a b)⟩

/-- Lu--Yan--Zhu inverse identity for the left action:
$a \rightharpoonup b^{-1} = ((a \leftharpoonup b^{-1}) \rightharpoonup b)^{-1}$. -/
theorem ybeLeft_inv_right (hr : IsBraiding r) (a b : G) :
    ybeLeft r a b⁻¹ = (ybeLeft r (ybeRight r b⁻¹ a) b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hr.ybeLeft_mul_right, inv_mul_cancel, hr.ybeLeft_one_right])

/-- Lu--Yan--Zhu inverse identity for the right action:
$a^{-1} \leftharpoonup b = (a \leftharpoonup (a^{-1} \rightharpoonup b))^{-1}$. -/
theorem ybeRight_inv_left (hr : IsBraiding r) (a b : G) :
    ybeRight r b a⁻¹ = (ybeRight r (ybeLeft r a⁻¹ b) a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← hr.ybeRight_mul_left, mul_inv_cancel, hr.ybeRight_one_left])

/-- Associativity of `YangBaxter.braidingAdd` for a braiding $r$. -/
theorem braidingAdd_assoc (hr : IsBraiding r) (a b c : G) :
    braidingAdd r (braidingAdd r a b) c = braidingAdd r a (braidingAdd r b c) :=
  braidingAdd_assoc_of_actions hr.ybeLeft_one_left hr.ybeLeft_mul_left hr.ybeLeft_mul_right
    hr.ybeLeft_mul_ybeRight a b c

/-- Left additive identity $1 +_r b = b$ for `YangBaxter.braidingAdd`. -/
@[grind =]
theorem braidingAdd_one_left (hr : IsBraiding r) (b : G) : braidingAdd r 1 b = b := by
  rw [braidingAdd_apply, inv_one, hr.ybeLeft_one_left, one_mul]

/-- Right additive identity $a +_r 1 = a$ for `YangBaxter.braidingAdd`. -/
@[grind =]
theorem braidingAdd_one_right (hr : IsBraiding r) (a : G) : braidingAdd r a 1 = a := by
  rw [braidingAdd_apply, hr.ybeLeft_one_right, mul_one]

/-- Left inverse identity for `YangBaxter.braidingAdd`: $(a \rightharpoonup a^{-1}) +_r a = 1$. -/
theorem braidingAdd_neg_left (hr : IsBraiding r) (a : G) :
    braidingAdd r (ybeLeft r a a⁻¹) a = 1 := by
  rw [braidingAdd_apply]
  have hp : ybeLeft r a a⁻¹ * ybeRight r a⁻¹ a = 1 := by
    rw [hr.ybeLeft_mul_ybeRight, mul_inv_cancel]
  rw [(eq_inv_of_mul_eq_one_right hp).symm, ← hr.ybeLeft_mul_right, inv_mul_cancel,
    hr.ybeLeft_one_right]

/-- Right inverse identity for `YangBaxter.braidingAdd`: $a +_r (a \rightharpoonup a^{-1}) = 1$. -/
theorem braidingAdd_neg_right (hr : IsBraiding r) (a : G) :
    braidingAdd r a (ybeLeft r a a⁻¹) = 1 := by
  rw [braidingAdd_apply, hr.ybeLeft_inv_ybeLeft, mul_inv_cancel]

/-- Distributivity of `ybeLeft` over `YangBaxter.braidingAdd`. -/
theorem ybeLeft_braidingAdd (hr : IsBraiding r) (a b c : G) :
    ybeLeft r a (braidingAdd r b c) = braidingAdd r (ybeLeft r a b) (ybeLeft r a c) := by
  simp only [braidingAdd_apply]
  rw [hr.ybeLeft_mul_right, ← hr.ybeLeft_mul_left,
    eq_inv_mul_of_mul_eq (hr.ybeLeft_mul_ybeRight a b), mul_assoc, mul_inv_cancel_right,
    hr.ybeLeft_mul_left]

/-- Skew-left distributivity identity for `YangBaxter.braidingAdd` and multiplication on $G$. -/
theorem mul_braidingAdd (hr : IsBraiding r) (a b c : G) :
    a * braidingAdd r b c =
      braidingAdd r (braidingAdd r (a * b) (ybeLeft r a a⁻¹)) (a * c) := by
  have h_mul : ∀ x y : G, x * y = braidingAdd r x (ybeLeft r x y) := fun x y ↦ by
    symm; rw [braidingAdd_apply, hr.ybeLeft_inv_ybeLeft]
  rw [h_mul a b, hr.braidingAdd_assoc, hr.braidingAdd_assoc, h_mul a c,
    ← hr.braidingAdd_assoc (ybeLeft r a a⁻¹), hr.braidingAdd_neg_left, hr.braidingAdd_one_left,
    ← hr.ybeLeft_braidingAdd, ← h_mul]

/-- Construct the Guarnieri--Vendramin `SkewLeftBrace` structure on $G$ associated to a braiding
$r : G \times G \to G \times G$, with additive operation
$a + b = a \cdot (a^{-1} \rightharpoonup b)$, zero $1$, additive inverse
$-a = a \rightharpoonup a^{-1}$, and the original `Group G` structure. -/
@[instance_reducible]
def toSkewLeftBrace {g : Group G} (hr : @IsBraiding G g r) : SkewLeftBrace G :=
  { g with
    add := @braidingAdd G g r, zero := 1, neg := fun a ↦ ybeLeft r a a⁻¹
    sub := fun a b ↦ @braidingAdd G g r a (ybeLeft r b b⁻¹)
    nsmul := @nsmulRec G ⟨1⟩ ⟨@braidingAdd G g r⟩
    zsmul := @zsmulRec G ⟨1⟩ ⟨@braidingAdd G g r⟩ ⟨fun a ↦ ybeLeft r a a⁻¹⟩
      (@nsmulRec G ⟨1⟩ ⟨@braidingAdd G g r⟩)
    add_assoc := hr.braidingAdd_assoc, zero_add := hr.braidingAdd_one_left
    add_zero := hr.braidingAdd_one_right, neg_add_cancel := hr.braidingAdd_neg_left
    sub_eq_add_neg := fun _ _ ↦ rfl, nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl
    mul_add := hr.mul_braidingAdd }

/-- Round-trip recovery: the Guarnieri--Vendramin braid solution of `hr.toSkewLeftBrace` equals
the original braiding $r$. -/
theorem toBraidSolution_toSkewLeftBrace (hr : IsBraiding r) :
    @SkewLeftBrace.toBraidSolution G hr.toSkewLeftBrace = r := by
  funext ⟨a, b⟩
  have hl : @SkewLeftBrace.lambdaFun G hr.toSkewLeftBrace a b = ybeLeft r a b := by
    change braidingAdd r (ybeLeft r a a⁻¹) (a * b) = ybeLeft r a b
    have h_ab : a * b = braidingAdd r a (ybeLeft r a b) := by
      symm; rw [braidingAdd_apply, hr.ybeLeft_inv_ybeLeft]
    rw [h_ab, ← hr.braidingAdd_assoc, hr.braidingAdd_neg_left, hr.braidingAdd_one_left]
  have hrho : @SkewLeftBrace.rhoFun G hr.toSkewLeftBrace b a = ybeRight r b a := by
    rw [@SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul G hr.toSkewLeftBrace, hl]
    exact (eq_inv_mul_of_mul_eq (hr.ybeLeft_mul_ybeRight a b)).symm
  exact Prod.ext hl hrho

/-- Every Lu--Yan--Zhu braiding satisfies the set-theoretic Yang--Baxter equation. -/
theorem isYBESolution (hr : IsBraiding r) : IsYBESolution r := by
  rw [← hr.toBraidSolution_toSkewLeftBrace]
  exact @SkewLeftBrace.isYBESolution_toBraidSolution G hr.toSkewLeftBrace

/-- Every Lu--Yan--Zhu braiding is a non-degenerate set-theoretic Yang--Baxter solution. -/
theorem isNondegenerateYBESolution (hr : IsBraiding r) : IsNondegenerateYBESolution r :=
  ⟨hr.isYBESolution, hr.bijective_ybeLeft, hr.bijective_ybeRight⟩

/-- Rump's theorem: a Lu--Yan--Zhu braiding $r$ is involutive if and only if its induced skew
brace addition `YangBaxter.braidingAdd r` is commutative. -/
theorem isInvolutive_iff_add_comm (hr : IsBraiding r) :
    Function.Involutive r ↔ ∀ a b : G, braidingAdd r a b = braidingAdd r b a := by
  constructor
  · intro hinv a b
    have hfst : ybeLeft r (ybeLeft r a (ybeLeft r a⁻¹ b))
        (ybeRight r (ybeLeft r a⁻¹ b) a) = a := congrArg Prod.fst (hinv (a, ybeLeft r a⁻¹ b))
    rw [hr.ybeLeft_ybeLeft_inv] at hfst
    have h_rhs : ybeRight r (ybeLeft r a⁻¹ b) a = ybeLeft r b⁻¹ a := by
      have h := congrArg (ybeLeft r b⁻¹) hfst; rw [hr.ybeLeft_inv_ybeLeft] at h; exact h
    have hp := hr.ybeLeft_mul_ybeRight a (ybeLeft r a⁻¹ b)
    rw [hr.ybeLeft_ybeLeft_inv, h_rhs] at hp
    simpa only [braidingAdd_apply] using hp.symm
  · intro hcomm ⟨a, b⟩
    have hp := hr.ybeLeft_mul_ybeRight a b
    have h1 : ybeLeft r (ybeLeft r a b) (ybeRight r b a) = a := by
      have hc := hcomm (ybeLeft r a b) a; simp only [braidingAdd_apply] at hc
      have h_ab : a * ybeLeft r a⁻¹ (ybeLeft r a b) = a * b := by rw [hr.ybeLeft_inv_ybeLeft]
      rw [h_ab] at hc; rw [mul_left_cancel (hp.trans hc.symm), hr.ybeLeft_ybeLeft_inv]
    have hp2 := hr.ybeLeft_mul_ybeRight (ybeLeft r a b) (ybeRight r b a)
    rw [h1, hp] at hp2
    exact Prod.ext h1 (mul_left_cancel hp2)

end IsBraiding

/-- Characterization of Lu--Yan--Zhu braidings in terms of compatible left and right group actions:
a map $r : G \times G \to G \times G$ is a braiding if and only if `ybeLeft r` is a left group
action, `ybeRight r` is a right group action, the two hexagon identities hold, and
$(a \rightharpoonup b)(a \leftharpoonup b) = ab$. Bijectivity of $r$ is automatic. -/
theorem isBraiding_iff_actions (r : G × G → G × G) :
    IsBraiding r ↔
      (∀ b : G, ybeLeft r 1 b = b) ∧
      (∀ a b c : G, ybeLeft r (a * b) c = ybeLeft r a (ybeLeft r b c)) ∧
      (∀ a : G, ybeRight r 1 a = a) ∧
      (∀ a b c : G, ybeRight r (b * c) a = ybeRight r c (ybeRight r b a)) ∧
      (∀ a b c : G, ybeLeft r a (b * c) = ybeLeft r a b * ybeLeft r (ybeRight r b a) c) ∧
      (∀ a b c : G, ybeRight r c (a * b) = ybeRight r (ybeLeft r b c) a * ybeRight r c b) ∧
      (∀ a b : G, ybeLeft r a b * ybeRight r b a = a * b) := by
  refine ⟨fun hr ↦ ⟨hr.ybeLeft_one_left, hr.ybeLeft_mul_left, hr.ybeRight_one_right,
    hr.ybeRight_mul_right, hr.ybeLeft_mul_right, hr.ybeRight_mul_left, hr.ybeLeft_mul_ybeRight⟩, ?_⟩
  rintro ⟨hl1, hlm, hr1, hrm, hhex1, hhex2, hprod⟩
  have hl_one_right : ∀ a : G, ybeLeft r a 1 = 1 := fun a ↦ by
    have h := hprod a 1; rw [hr1, mul_one] at h; exact mul_right_cancel (h.trans (one_mul a).symm)
  have hr_one_left : ∀ b : G, ybeRight r b 1 = 1 := fun b ↦ by
    have h := hprod 1 b; rw [hl1, one_mul] at h; exact mul_left_cancel (h.trans (mul_one b).symm)
  have hl_inv : ∀ a b : G, ybeLeft r a⁻¹ (ybeLeft r a b) = b := fun a b ↦ by
    rw [← hlm, inv_mul_cancel, hl1]
  have hl_inv' : ∀ a b : G, ybeLeft r a (ybeLeft r a⁻¹ b) = b := fun a b ↦ by
    rw [← hlm, mul_inv_cancel, hl1]
  have hadd_assoc := braidingAdd_assoc_of_actions hl1 hlm hhex1 hprod
  have hadd_neg_r : ∀ a : G, braidingAdd r a (ybeLeft r a a⁻¹) = 1 := fun a ↦ by
    rw [braidingAdd_apply, hl_inv, mul_inv_cancel]
  have hadd_neg_l : ∀ a : G, braidingAdd r (ybeLeft r a a⁻¹) a = 1 := fun a ↦ by
    rw [braidingAdd_apply]
    have hp : ybeLeft r a a⁻¹ * ybeRight r a⁻¹ a = 1 := by rw [hprod, mul_inv_cancel]
    rw [(eq_inv_of_mul_eq_one_right hp).symm, ← hhex1, inv_mul_cancel, hl_one_right]
  let rInv : G × G → G × G := fun p ↦
    let u := braidingAdd r (p.1 * p.2) (ybeLeft r p.1 p.1⁻¹); (u, u⁻¹ * (p.1 * p.2))
  have hL : Function.LeftInverse rInv r := fun ⟨a, b⟩ ↦ by
    have hu : braidingAdd r (ybeLeft r a b * ybeRight r b a)
        (ybeLeft r (ybeLeft r a b) (ybeLeft r a b)⁻¹) = a := by
      have hm : braidingAdd r a (ybeLeft r a b) = a * b := by rw [braidingAdd_apply, hl_inv]
      rw [hprod, ← hm, hadd_assoc, hadd_neg_r, braidingAdd_apply, hl_one_right, mul_one]
    refine Prod.ext hu ?_
    change (braidingAdd r (ybeLeft r a b * ybeRight r b a)
        (ybeLeft r (ybeLeft r a b) (ybeLeft r a b)⁻¹))⁻¹ *
        (ybeLeft r a b * ybeRight r b a) = b
    rw [hu, hprod, inv_mul_cancel_left]
  have hR : Function.RightInverse rInv r := fun ⟨x, y⟩ ↦ by
    let u := braidingAdd r (x * y) (ybeLeft r x x⁻¹)
    have h_add_ux : braidingAdd r u x = x * y := by
      change braidingAdd r (braidingAdd r (x * y) (ybeLeft r x x⁻¹)) x = x * y
      rw [hadd_assoc, hadd_neg_l, braidingAdd_apply, hl_one_right, mul_one]
    have hl_u : ybeLeft r u (u⁻¹ * (x * y)) = x := by
      rw [← eq_inv_mul_of_mul_eq h_add_ux, hl_inv']
    have h1 := hprod u (u⁻¹ * (x * y))
    rw [hl_u, mul_inv_cancel_left] at h1
    exact Prod.ext hl_u (mul_left_cancel h1)
  exact ⟨⟨hL.injective, hR.surjective⟩,
    fun a ↦ Prod.ext (hl_one_right a) (hr1 a), fun b ↦ Prod.ext (hl1 b) (hr_one_left b),
    fun a b c ↦ Prod.ext (hhex1 a b c) (hrm a b c),
    fun a b c ↦ Prod.ext (hlm a b c) (hhex2 a b c), hprod⟩

variable (G) in
/-- The trivial (conjugation) braiding $(a, b) \mapsto (b, b^{-1} a b)$ on a group $G$,
corresponding to the trivial skew left brace $(G, \cdot, \cdot)$. -/
def trivialBraiding : G × G → G × G := fun p ↦ (p.2, p.2⁻¹ * p.1 * p.2)

variable (G) in
/-- Definitional equality for `YangBaxter.trivialBraiding`. -/
theorem trivialBraiding_def : trivialBraiding G = fun p ↦ (p.2, p.2⁻¹ * p.1 * p.2) := rfl

@[simp, grind =]
theorem trivialBraiding_apply (a b : G) : trivialBraiding G (a, b) = (b, b⁻¹ * a * b) := rfl

/-- On any group $G$, `YangBaxter.trivialBraiding G` is a Lu--Yan--Zhu braiding. -/
theorem isBraiding_trivialBraiding : IsBraiding (trivialBraiding G) := by
  rw [isBraiding_iff_actions]
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun a ↦ by simp [ybeRight_apply],
    fun a b c ↦ by simp [ybeRight_apply, mul_assoc], fun _ _ _ ↦ rfl,
    fun a b c ↦ by simp [ybeRight_apply, ybeLeft_apply, mul_assoc],
    fun a b ↦ by simp [ybeLeft_apply, ybeRight_apply, mul_assoc]⟩

/-- The coordinate flip `Prod.swap` on a group $G$ is a Lu--Yan--Zhu braiding if and only if $G$
is commutative. -/
theorem isBraiding_swap_iff_comm :
    IsBraiding (Prod.swap : G × G → G × G) ↔ ∀ a b : G, a * b = b * a := by
  refine ⟨fun h a b ↦ (h.ybeLeft_mul_ybeRight a b).symm, fun hcomm ↦ ?_⟩
  have h_eq : (Prod.swap : G × G → G × G) = trivialBraiding G := funext fun ⟨a, b⟩ ↦
    Prod.ext rfl (by dsimp only [Prod.swap, trivialBraiding_apply]
                     rw [mul_assoc, hcomm a b, inv_mul_cancel_left])
  rw [h_eq]; exact isBraiding_trivialBraiding

/-- Rack-type characterization of braided groups: a braiding $r$ on a group $G$ satisfies
$(r(a, b))_1 = b$ for all $a, b \in G$ if and only if $r = \mathrm{trivialBraiding}\; G$. -/
theorem IsBraiding.eq_trivialBraiding_iff_fst {r : G × G → G × G} (hr : IsBraiding r) :
    (∀ a b : G, (r (a, b)).1 = b) ↔ r = trivialBraiding G := by
  refine ⟨fun hfst ↦ funext fun ⟨a, b⟩ ↦ Prod.ext (hfst a b) ?_, fun h ↦ by subst h; intro _ _; rfl⟩
  have hp := hr.ybeLeft_mul_ybeRight a b; rw [ybeLeft_apply, hfst a b] at hp
  have hsnd : (r (a, b)).2 = b⁻¹ * (a * b) := eq_inv_mul_of_mul_eq hp
  simpa only [trivialBraiding_apply, mul_assoc] using hsnd

end BraidedGroup

end YangBaxter

namespace SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- For every skew left brace $A$, its Guarnieri--Vendramin braid map
`SkewLeftBrace.toBraidSolution A` is a Lu--Yan--Zhu braiding on $(A, \cdot)$. -/
theorem isBraiding_toBraidSolution : YangBaxter.IsBraiding (toBraidSolution A) := by
  rw [YangBaxter.isBraiding_iff_actions]
  refine ⟨lambdaFun_one, lambdaFun_mul, rhoFun_one, rhoFun_mul, lambdaFun_mul_right, ?_,
    lambdaFun_mul_rhoFun⟩
  intro a b c; apply mul_left_cancel (a := lambdaFun a (lambdaFun b c))
  calc
    lambdaFun a (lambdaFun b c) * rhoFun c (a * b)
      = (a * b) * c := by rw [← lambdaFun_mul, lambdaFun_mul_rhoFun]
    _ = a * (lambdaFun b c * rhoFun c b) := by rw [mul_assoc, lambdaFun_mul_rhoFun]
    _ = lambdaFun a (lambdaFun b c) * (rhoFun (lambdaFun b c) a * rhoFun c b) := by
        rw [← mul_assoc, ← lambdaFun_mul_rhoFun a (lambdaFun b c), mul_assoc]

/-- On any skew left brace $A$, `YangBaxter.braidingAdd` of `toBraidSolution A` recovers `+`. -/
@[grind =]
theorem braidingAdd_toBraidSolution (a b : A) :
    YangBaxter.braidingAdd (toBraidSolution A) a b = a + b := by
  rw [YangBaxter.braidingAdd_apply, ybeLeft_toBraidSolution, ← add_eq_mul_lambdaFun_inv]

end SkewLeftBrace

namespace YangBaxter

/-! ### Section 2: Set-Theoretic Drinfeld Twists -/

section SetDrinfeldTwist

variable {X : Type*}

/-- A triple $(F, \Phi, \Psi)$ of maps $F : X \times X \to X \times X$ and
$\Phi, \Psi : X \times X \times X \to X \times X \times X$ is a **set-theoretic Drinfeld twist**
for $r : X \times X \to X \times X$ if $F, \Phi, \Psi$ are bijective and satisfy
$F_{12} \circ \Psi = F_{23} \circ \Phi$, $\Psi \circ r_{12} = r_{12} \circ \Psi$, and
$\Phi \circ r_{23} = r_{23} \circ \Phi$. -/
def IsDrinfeldTwist (r F : X × X → X × X) (Φ Ψ : X × X × X → X × X × X) : Prop :=
  Function.Bijective F ∧ Function.Bijective Φ ∧ Function.Bijective Ψ ∧
    map12 F ∘ Ψ = map23 F ∘ Φ ∧ Ψ ∘ map12 r = map12 r ∘ Ψ ∧ Φ ∘ map23 r = map23 r ∘ Φ

/-- Definitional equality for `YangBaxter.IsDrinfeldTwist`. -/
theorem isDrinfeldTwist_def (r F : X × X → X × X) (Φ Ψ : X × X × X → X × X × X) :
    IsDrinfeldTwist r F Φ Ψ =
      (Function.Bijective F ∧ Function.Bijective Φ ∧ Function.Bijective Ψ ∧
        map12 F ∘ Ψ = map23 F ∘ Φ ∧ Ψ ∘ map12 r = map12 r ∘ Ψ ∧ Φ ∘ map23 r = map23 r ∘ Φ) := rfl

@[simp, grind =]
theorem isDrinfeldTwist_iff (r F : X × X → X × X) (Φ Ψ : X × X × X → X × X × X) :
    IsDrinfeldTwist r F Φ Ψ ↔
      Function.Bijective F ∧ Function.Bijective Φ ∧ Function.Bijective Ψ ∧
        map12 F ∘ Ψ = map23 F ∘ Φ ∧ Ψ ∘ map12 r = map12 r ∘ Ψ ∧ Φ ∘ map23 r = map23 r ∘ Φ :=
  Iff.rfl

/-- Existential predicate asserting that $F : X \times X \to X \times X$ admits auxiliary maps
$\Phi, \Psi$ forming a set-theoretic Drinfeld twist for $r$. -/
def HasDrinfeldTwist (r F : X × X → X × X) : Prop :=
  ∃ Φ Ψ : X × X × X → X × X × X, IsDrinfeldTwist r F Φ Ψ

/-- Definitional equality for `YangBaxter.HasDrinfeldTwist`. -/
theorem hasDrinfeldTwist_def (r F : X × X → X × X) :
    HasDrinfeldTwist r F = (∃ Φ Ψ, IsDrinfeldTwist r F Φ Ψ) := rfl

@[simp, grind =]
theorem hasDrinfeldTwist_iff (r F : X × X → X × X) :
    HasDrinfeldTwist r F ↔ ∃ Φ Ψ, IsDrinfeldTwist r F Φ Ψ := Iff.rfl

/-- The Drinfeld-twisted solution $r^F = F \circ r \circ F^{-1}$ induced by an equivalence
$F : X \times X \simeq X \times X$. -/
def twistSol (r : X × X → X × X) (F : X × X ≃ X × X) : X × X → X × X := F ∘ r ∘ F.symm

/-- Definitional equality for `YangBaxter.twistSol`. -/
theorem twistSol_def (r : X × X → X × X) (F : X × X ≃ X × X) :
    twistSol r F = F ∘ r ∘ F.symm := rfl

@[simp, grind =]
theorem twistSol_apply (r : X × X → X × X) (F : X × X ≃ X × X) (p : X × X) :
    twistSol r F p = F (r (F.symm p)) := rfl

/-- Composition law for `YangBaxter.map12`. -/
theorem map12_comp (f g : X × X → X × X) : map12 (f ∘ g) = map12 f ∘ map12 g :=
  funext fun ⟨_, _, _⟩ ↦ rfl

/-- Composition law for `YangBaxter.map23`. -/
theorem map23_comp (f g : X × X → X × X) : map23 (f ∘ g) = map23 f ∘ map23 g :=
  funext fun ⟨_, _, _⟩ ↦ rfl

@[simp, grind =]
theorem map12_id : map12 (id : X × X → X × X) = id := funext fun ⟨_, _, _⟩ ↦ rfl

@[simp, grind =]
theorem map23_id : map23 (id : X × X → X × X) = id := funext fun ⟨_, _, _⟩ ↦ rfl

/-- Left inverse cancellation for `YangBaxter.map12` on an equivalence $F$. -/
theorem map12_symm_comp (F : X × X ≃ X × X) : map12 F.symm ∘ map12 F = id := by
  rw [← map12_comp, show (F.symm : X × X → X × X) ∘ F = id from funext F.symm_apply_apply, map12_id]

/-- Right inverse cancellation for `YangBaxter.map12` on an equivalence $F$. -/
theorem map12_comp_symm (F : X × X ≃ X × X) : map12 F ∘ map12 F.symm = id := by
  rw [← map12_comp, show (F : X × X → X × X) ∘ F.symm = id from funext F.apply_symm_apply, map12_id]

/-- Left inverse cancellation for `YangBaxter.map23` on an equivalence $F$. -/
theorem map23_symm_comp (F : X × X ≃ X × X) : map23 F.symm ∘ map23 F = id := by
  rw [← map23_comp, show (F.symm : X × X → X × X) ∘ F = id from funext F.symm_apply_apply, map23_id]

/-- Right inverse cancellation for `YangBaxter.map23` on an equivalence $F$. -/
theorem map23_comp_symm (F : X × X ≃ X × X) : map23 F ∘ map23 F.symm = id := by
  rw [← map23_comp, show (F : X × X → X × X) ∘ F.symm = id from funext F.apply_symm_apply, map23_id]

/-- `YangBaxter.map12` of an equivalence is bijective. -/
theorem bijective_map12 (F : X × X ≃ X × X) : Function.Bijective (map12 F) :=
  ⟨Function.LeftInverse.injective (congrFun (map12_symm_comp F)),
    Function.RightInverse.surjective (congrFun (map12_comp_symm F))⟩

/-- `YangBaxter.map23` of an equivalence is bijective. -/
theorem bijective_map23 (F : X × X ≃ X × X) : Function.Bijective (map23 F) :=
  ⟨Function.LeftInverse.injective (congrFun (map23_symm_comp F)),
    Function.RightInverse.surjective (congrFun (map23_comp_symm F))⟩

/-- Twisting by a composition of equivalences equals sequential twisting. -/
theorem twistSol_trans (r : X × X → X × X) (F K : X × X ≃ X × X) :
    twistSol r (F.trans K) = twistSol (twistSol r F) K := by
  funext p; simp only [twistSol_apply, Equiv.trans_apply, Equiv.symm_trans_apply]

/-- Twisting by the inverse equivalence recovers the original solution. -/
theorem twistSol_symm (r : X × X → X × X) (F : X × X ≃ X × X) :
    twistSol (twistSol r F) F.symm = r := by
  funext p; simp only [twistSol_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

private theorem comm_symm_of_comm {α : Type*} (e : α ≃ α) (f : α → α)
    (h : (e : α → α) ∘ f = f ∘ e) : (e.symm : α → α) ∘ f = f ∘ e.symm := by
  funext x; apply e.injective
  rw [Function.comp_apply, e.apply_symm_apply, Function.comp_apply,
    ← Function.comp_apply (f := e), h, Function.comp_apply, e.apply_symm_apply]

namespace IsDrinfeldTwist

/-- The identity triple $(\mathrm{id}, \mathrm{id}, \mathrm{id})$ is a set-theoretic Drinfeld twist
for any map $r$. -/
theorem id (r : X × X → X × X) :
    IsDrinfeldTwist r (Equiv.refl (X × X)) _root_.id _root_.id :=
  ⟨Function.bijective_id, Function.bijective_id, Function.bijective_id,
    by rw [Equiv.coe_refl, map12_id, map23_id], rfl, rfl⟩

/-- Kulish--Mudrov / Ghobadi theorem: if $r$ is a set-theoretic Yang--Baxter solution and
$(F, \Phi, \Psi)$ is a Drinfeld twist for $r$, then the twisted map $r^F = F \circ r \circ F^{-1}$
is also a set-theoretic Yang--Baxter solution. -/
theorem isYBESolution_twist {r : X × X → X × X} {F : X × X ≃ X × X}
    {Φ Ψ : X × X × X → X × X × X}
    (hr : IsYBESolution r) (ht : IsDrinfeldTwist r F Φ Ψ) :
    IsYBESolution (twistSol r F) := by
  obtain ⟨_, hΦb, hΨb, hdt1, hdt2, hdt3⟩ := ht
  rw [isYBESolution_iff] at hr ⊢
  let Φe := Equiv.ofBijective Φ hΦb; let Ψe := Equiv.ofBijective Ψ hΨb
  have hΦi : (Φe.symm : _ → _) ∘ Φ = _root_.id := funext Φe.symm_apply_apply
  have hΨi : (Ψe.symm : _ → _) ∘ Ψ = _root_.id := funext Ψe.symm_apply_apply
  have h12 : map12 (twistSol r F) = map12 F ∘ map12 r ∘ map12 F.symm := by
    rw [twistSol_def, map12_comp, map12_comp]
  have h23 : map23 (twistSol r F) = map23 F ∘ map23 r ∘ map23 F.symm := by
    rw [twistSol_def, map23_comp, map23_comp]
  have hrel1 : map23 F.symm ∘ map12 F = Φ ∘ Ψe.symm := funext fun t ↦ by
    have h := congrArg (map23 F.symm) (congrFun hdt1 (Ψe.symm t))
    dsimp only [Function.comp_apply] at h ⊢
    have hΨt : Ψ (Ψe.symm t) = t := Ψe.apply_symm_apply t
    have hL : map23 F.symm (map23 F (Φ (Ψe.symm t))) = Φ (Ψe.symm t) :=
      congrFun (map23_symm_comp F) (Φ (Ψe.symm t))
    rw [hΨt, hL] at h; exact h
  have hrel2 : map12 F.symm ∘ map23 F = Ψ ∘ Φe.symm := funext fun t ↦ by
    have h := congrArg (map12 F.symm) (congrFun hdt1.symm (Φe.symm t))
    dsimp only [Function.comp_apply] at h ⊢
    have hΦt : Φ (Φe.symm t) = t := Φe.apply_symm_apply t
    have hL : map12 F.symm (map12 F (Ψ (Φe.symm t))) = Ψ (Φe.symm t) :=
      congrFun (map12_symm_comp F) (Ψ (Φe.symm t))
    rw [hΦt, hL] at h; exact h
  have hdt2' := comm_symm_of_comm Ψe _ hdt2; have hdt3' := comm_symm_of_comm Φe _ hdt3
  have htail : (Ψe.symm : _ → _) ∘ map12 F.symm = Φe.symm ∘ map23 F.symm := funext fun t ↦ by
    have h := congrArg Ψe.symm (congrFun hrel2 (map23 F.symm t))
    dsimp only [Function.comp_apply] at h ⊢
    have h1 : map23 F (map23 F.symm t) = t := congrFun (map23_comp_symm F) t
    have h2 : Ψe.symm (Ψ (Φe.symm (map23 F.symm t))) = Φe.symm (map23 F.symm t) :=
      Ψe.symm_apply_apply _
    rw [h1, h2] at h; exact h
  have hlhs : map12 (twistSol r F) ∘ map23 (twistSol r F) ∘ map12 (twistSol r F) =
      (map12 F ∘ Ψ) ∘ (map12 r ∘ map23 r ∘ map12 r) ∘ (Ψe.symm ∘ map12 F.symm) := by
    rw [h12, h23]
    calc
      (map12 F ∘ map12 r ∘ map12 F.symm) ∘ (map23 F ∘ map23 r ∘ map23 F.symm) ∘
          (map12 F ∘ map12 r ∘ map12 F.symm)
        = map12 F ∘ (map12 r ∘ Ψ) ∘ (Φe.symm ∘ map23 r) ∘ Φ ∘
            (Ψe.symm ∘ map12 r) ∘ map12 F.symm := by
          change map12 F ∘ map12 r ∘ (map12 F.symm ∘ map23 F) ∘ map23 r ∘
            (map23 F.symm ∘ map12 F) ∘ map12 r ∘ map12 F.symm = _; rw [hrel2, hrel1]; rfl
      _ = (map12 F ∘ Ψ) ∘ (map12 r ∘ map23 r ∘ map12 r) ∘ (Ψe.symm ∘ map12 F.symm) := by
          rw [← hdt2, hdt3', hdt2']
          change map12 F ∘ Ψ ∘ map12 r ∘ map23 r ∘ (Φe.symm ∘ Φ) ∘ map12 r ∘
            Ψe.symm ∘ map12 F.symm = _; rw [hΦi, Function.id_comp]; rfl
  have hrhs : map23 (twistSol r F) ∘ map12 (twistSol r F) ∘ map23 (twistSol r F) =
      (map23 F ∘ Φ) ∘ (map23 r ∘ map12 r ∘ map23 r) ∘ (Φe.symm ∘ map23 F.symm) := by
    rw [h12, h23]
    calc
      (map23 F ∘ map23 r ∘ map23 F.symm) ∘ (map12 F ∘ map12 r ∘ map12 F.symm) ∘
          (map23 F ∘ map23 r ∘ map23 F.symm)
        = map23 F ∘ (map23 r ∘ Φ) ∘ (Ψe.symm ∘ map12 r) ∘ Ψ ∘
            (Φe.symm ∘ map23 r) ∘ map23 F.symm := by
          change map23 F ∘ map23 r ∘ (map23 F.symm ∘ map12 F) ∘ map12 r ∘
            (map12 F.symm ∘ map23 F) ∘ map23 r ∘ map23 F.symm = _; rw [hrel1, hrel2]; rfl
      _ = (map23 F ∘ Φ) ∘ (map23 r ∘ map12 r ∘ map23 r) ∘ (Φe.symm ∘ map23 F.symm) := by
          rw [← hdt3, hdt2', hdt3']
          change map23 F ∘ Φ ∘ map23 r ∘ map12 r ∘ (Ψe.symm ∘ Ψ) ∘ map23 r ∘
            Φe.symm ∘ map23 F.symm = _; rw [hΨi, Function.id_comp]; rfl
  rw [hlhs, hrhs, hdt1, hr, htail]

/-- Composition of set-theoretic Drinfeld twists: if $(F, \Phi, \Psi)$ is a Drinfeld twist for $r$
and $(K, \phi, \psi)$ is a Drinfeld twist for $r^F$, then
$(K \circ F, F_{23}^{-1} \circ \phi \circ F_{23} \circ \Phi,
F_{12}^{-1} \circ \psi \circ F_{12} \circ \Psi)$ is a Drinfeld twist for $r$. -/
theorem comp {r : X × X → X × X} {F K : X × X ≃ X × X}
    {Φ Ψ φ ψ : X × X × X → X × X × X}
    (h1 : IsDrinfeldTwist r F Φ Ψ) (h2 : IsDrinfeldTwist (twistSol r F) K φ ψ) :
    IsDrinfeldTwist r (F.trans K)
      (map23 F.symm ∘ φ ∘ map23 F ∘ Φ) (map12 F.symm ∘ ψ ∘ map12 F ∘ Ψ) := by
  obtain ⟨_, hΦb, hΨb, hdt1, hdt2, hdt3⟩ := h1
  obtain ⟨_, hφb, hψb, hdt1', hdt2', hdt3'⟩ := h2
  have h12K : map12 (F.trans K) = map12 K ∘ map12 F := map12_comp K F
  have h23K : map23 (F.trans K) = map23 K ∘ map23 F := map23_comp K F
  refine ⟨(F.trans K).bijective,
    (bijective_map23 F.symm).comp (hφb.comp ((bijective_map23 F).comp hΦb)),
    (bijective_map12 F.symm).comp (hψb.comp ((bijective_map12 F).comp hΨb)), ?_, ?_, ?_⟩
  · calc
      map12 (F.trans K) ∘ (map12 F.symm ∘ ψ ∘ map12 F ∘ Ψ)
        = (map12 K ∘ ψ) ∘ (map12 F ∘ Ψ) := by
          rw [h12K]; change map12 K ∘ (map12 F ∘ map12 F.symm) ∘ ψ ∘ map12 F ∘ Ψ = _
          rw [map12_comp_symm F, Function.id_comp]; rfl
      _ = (map23 K ∘ φ) ∘ (map23 F ∘ Φ) := by rw [hdt1', hdt1]
      _ = map23 (F.trans K) ∘ (map23 F.symm ∘ φ ∘ map23 F ∘ Φ) := by
          rw [h23K]; change _ = map23 K ∘ (map23 F ∘ map23 F.symm) ∘ φ ∘ map23 F ∘ Φ
          rw [map23_comp_symm F, Function.id_comp]; rfl
  · rw [twistSol_def, map12_comp, map12_comp] at hdt2'; funext t
    have hs1 : Ψ (map12 r t) = map12 r (Ψ t) := congrFun hdt2 t
    have hs2 : map12 F.symm (map12 F (Ψ t)) = Ψ t := congrFun (map12_symm_comp F) (Ψ t)
    have hs3 : ψ (map12 F (map12 r (map12 F.symm (map12 F (Ψ t))))) =
        map12 F (map12 r (map12 F.symm (ψ (map12 F (Ψ t))))) := congrFun hdt2' (map12 F (Ψ t))
    have hs4 : map12 F.symm (map12 F (map12 r (map12 F.symm (ψ (map12 F (Ψ t)))))) =
        map12 r (map12 F.symm (ψ (map12 F (Ψ t)))) := congrFun (map12_symm_comp F) _
    dsimp only [Function.comp_apply]; rw [hs1, ← hs2, hs3, hs4, hs2]
  · rw [twistSol_def, map23_comp, map23_comp] at hdt3'; funext t
    have hs1 : Φ (map23 r t) = map23 r (Φ t) := congrFun hdt3 t
    have hs2 : map23 F.symm (map23 F (Φ t)) = Φ t := congrFun (map23_symm_comp F) (Φ t)
    have hs3 : φ (map23 F (map23 r (map23 F.symm (map23 F (Φ t))))) =
        map23 F (map23 r (map23 F.symm (φ (map23 F (Φ t))))) := congrFun hdt3' (map23 F (Φ t))
    have hs4 : map23 F.symm (map23 F (map23 r (map23 F.symm (φ (map23 F (Φ t)))))) =
        map23 r (map23 F.symm (φ (map23 F (Φ t)))) := congrFun (map23_symm_comp F) _
    dsimp only [Function.comp_apply]; rw [hs1, ← hs2, hs3, hs4, hs2]

/-- Inversion of a set-theoretic Drinfeld twist: if $(F, \Phi, \Psi)$ is a Drinfeld twist for $r$,
then $(F^{-1}, F_{23} \circ \Phi^{-1} \circ F_{23}^{-1},
F_{12} \circ \Psi^{-1} \circ F_{12}^{-1})$ is a Drinfeld twist for $r^F$. -/
theorem inv {r : X × X → X × X} {F : X × X ≃ X × X}
    {Φ Ψ : X × X × X ≃ X × X × X} (ht : IsDrinfeldTwist r F Φ Ψ) :
    IsDrinfeldTwist (twistSol r F) F.symm
      (map23 F ∘ Φ.symm ∘ map23 F.symm) (map12 F ∘ Ψ.symm ∘ map12 F.symm) := by
  obtain ⟨_, _, _, hdt1, hdt2, hdt3⟩ := ht
  refine ⟨F.symm.bijective,
    (bijective_map23 F).comp (Φ.symm.bijective.comp (bijective_map23 F.symm)),
    (bijective_map12 F).comp (Ψ.symm.bijective.comp (bijective_map12 F.symm)), ?_, ?_, ?_⟩
  · funext t
    have h1 : map12 F (Ψ (Φ.symm (map23 F.symm t))) = t := by
      have h := congrFun hdt1 (Φ.symm (map23 F.symm t)); dsimp only [Function.comp_apply] at h
      have hR : map23 F (map23 F.symm t) = t := congrFun (map23_comp_symm F) t
      rw [Φ.apply_symm_apply, hR] at h; exact h
    have h2 : Ψ.symm (map12 F.symm t) = Φ.symm (map23 F.symm t) := by
      have h := congrArg (fun z ↦ Ψ.symm (map12 F.symm z)) h1
      have hL : map12 F.symm (map12 F (Ψ (Φ.symm (map23 F.symm t)))) =
          Ψ (Φ.symm (map23 F.symm t)) := congrFun (map12_symm_comp F) _
      rw [hL, Ψ.symm_apply_apply] at h; exact h.symm
    have hL : map12 F.symm (map12 F (Ψ.symm (map12 F.symm t))) = Ψ.symm (map12 F.symm t) :=
      congrFun (map12_symm_comp F) _
    have hR : map23 F.symm (map23 F (Φ.symm (map23 F.symm t))) = Φ.symm (map23 F.symm t) :=
      congrFun (map23_symm_comp F) _
    dsimp only [Function.comp_apply]; rw [hL, hR, h2]
  · have hdt2' := comm_symm_of_comm Ψ (map12 r) hdt2
    rw [twistSol_def, map12_comp, map12_comp]; funext t
    have hs1 : map12 F.symm (map12 F (map12 r (map12 F.symm t))) = map12 r (map12 F.symm t) :=
      congrFun (map12_symm_comp F) _
    have hs2 : Ψ.symm (map12 r (map12 F.symm t)) = map12 r (Ψ.symm (map12 F.symm t)) :=
      congrFun hdt2' (map12 F.symm t)
    have hs3 : map12 F.symm (map12 F (Ψ.symm (map12 F.symm t))) = Ψ.symm (map12 F.symm t) :=
      congrFun (map12_symm_comp F) _
    dsimp only [Function.comp_apply]; rw [hs1, hs2, hs3]
  · have hdt3' := comm_symm_of_comm Φ (map23 r) hdt3
    rw [twistSol_def, map23_comp, map23_comp]; funext t
    have hs1 : map23 F.symm (map23 F (map23 r (map23 F.symm t))) = map23 r (map23 F.symm t) :=
      congrFun (map23_symm_comp F) _
    have hs2 : Φ.symm (map23 r (map23 F.symm t)) = map23 r (Φ.symm (map23 F.symm t)) :=
      congrFun hdt3' (map23 F.symm t)
    have hs3 : map23 F.symm (map23 F (Φ.symm (map23 F.symm t))) = Φ.symm (map23 F.symm t) :=
      congrFun (map23_symm_comp F) _
    dsimp only [Function.comp_apply]; rw [hs1, hs2, hs3]

end IsDrinfeldTwist

end SetDrinfeldTwist

/-! ### Section 3: Ghobadi Group Drinfeld Twists and Twisted Braided Groups -/

section GroupDrinfeldTwist

variable {G : Type*} [Group G]

/-- A triple $(F, \Phi, \Psi)$ is a Ghobadi **group Drinfeld twist** for a braided group $(G, r)$
if it is a set-theoretic Drinfeld twist for $r$ satisfying $\Phi(1, b, c) = (1, b, c)$,
$\Psi(a, b, 1) = (a, b, 1)$, $F(a, 1) = (a, 1)$, $F(1, b) = (1, b)$,
$m_{23} \circ \Phi = F \circ m_{23}$, and $m_{12} \circ \Psi = F \circ m_{12}$. -/
def IsGroupDrinfeldTwist (r F : G × G → G × G) (Φ Ψ : G × G × G → G × G × G) : Prop :=
  IsDrinfeldTwist r F Φ Ψ ∧
    (∀ b c : G, Φ (1, b, c) = (1, b, c)) ∧ (∀ a b : G, Ψ (a, b, 1) = (a, b, 1)) ∧
    (∀ a : G, F (a, 1) = (a, 1)) ∧ (∀ b : G, F (1, b) = (1, b)) ∧
    (∀ a b c : G, ((Φ (a, b, c)).1, (Φ (a, b, c)).2.1 * (Φ (a, b, c)).2.2) = F (a, b * c)) ∧
    (∀ a b c : G, ((Ψ (a, b, c)).1 * (Ψ (a, b, c)).2.1, (Ψ (a, b, c)).2.2) = F (a * b, c))

/-- Definitional equality for `YangBaxter.IsGroupDrinfeldTwist`. -/
theorem isGroupDrinfeldTwist_def (r F : G × G → G × G) (Φ Ψ : G × G × G → G × G × G) :
    IsGroupDrinfeldTwist r F Φ Ψ =
      (IsDrinfeldTwist r F Φ Ψ ∧
        (∀ b c : G, Φ (1, b, c) = (1, b, c)) ∧ (∀ a b : G, Ψ (a, b, 1) = (a, b, 1)) ∧
        (∀ a : G, F (a, 1) = (a, 1)) ∧ (∀ b : G, F (1, b) = (1, b)) ∧
        (∀ a b c : G, ((Φ (a, b, c)).1, (Φ (a, b, c)).2.1 * (Φ (a, b, c)).2.2) = F (a, b * c)) ∧
        (∀ a b c : G, ((Ψ (a, b, c)).1 * (Ψ (a, b, c)).2.1, (Ψ (a, b, c)).2.2) = F (a * b, c))) :=
  rfl

@[simp, grind =]
theorem isGroupDrinfeldTwist_iff (r F : G × G → G × G) (Φ Ψ : G × G × G → G × G × G) :
    IsGroupDrinfeldTwist r F Φ Ψ ↔
      IsDrinfeldTwist r F Φ Ψ ∧
        (∀ b c : G, Φ (1, b, c) = (1, b, c)) ∧ (∀ a b : G, Ψ (a, b, 1) = (a, b, 1)) ∧
        (∀ a : G, F (a, 1) = (a, 1)) ∧ (∀ b : G, F (1, b) = (1, b)) ∧
        (∀ a b c : G, ((Φ (a, b, c)).1, (Φ (a, b, c)).2.1 * (Φ (a, b, c)).2.2) = F (a, b * c)) ∧
        (∀ a b c : G, ((Ψ (a, b, c)).1 * (Ψ (a, b, c)).2.1, (Ψ (a, b, c)).2.2) = F (a * b, c)) :=
  Iff.rfl

/-- Existential predicate asserting that $F : G \times G \to G \times G$ admits auxiliary maps
$\Phi, \Psi$ forming a Ghobadi group Drinfeld twist for $(G, r)$. -/
def HasGroupDrinfeldTwist (r F : G × G → G × G) : Prop :=
  ∃ Φ Ψ : G × G × G → G × G × G, IsGroupDrinfeldTwist r F Φ Ψ

/-- Definitional equality for `YangBaxter.HasGroupDrinfeldTwist`. -/
theorem hasGroupDrinfeldTwist_def (r F : G × G → G × G) :
    HasGroupDrinfeldTwist r F = (∃ Φ Ψ, IsGroupDrinfeldTwist r F Φ Ψ) := rfl

@[simp, grind =]
theorem hasGroupDrinfeldTwist_iff (r F : G × G → G × G) :
    HasGroupDrinfeldTwist r F ↔ ∃ Φ Ψ, IsGroupDrinfeldTwist r F Φ Ψ := Iff.rfl

/-- Associativity of the twisted multiplication $(a, b) \mapsto m(F^{-1}(a, b))$ induced by a
Ghobadi group Drinfeld twist. -/
theorem IsGroupDrinfeldTwist.twistedMul_assoc {r : G × G → G × G} {F : G × G ≃ G × G}
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) (a b c : G) :
    (F.symm ((F.symm (a, b)).1 * (F.symm (a, b)).2, c)).1 *
        (F.symm ((F.symm (a, b)).1 * (F.symm (a, b)).2, c)).2 =
      (F.symm (a, (F.symm (b, c)).1 * (F.symm (b, c)).2)).1 *
        (F.symm (a, (F.symm (b, c)).1 * (F.symm (b, c)).2)).2 := by
  obtain ⟨⟨_, _, hΨb, hdt1, _, _⟩, _, _, _, _, hbdt3, hbdt4⟩ := ht
  let Ψe := Equiv.ofBijective Ψ hΨb; let u := F.symm (a, b); let t := Ψe.symm (u.1, u.2, c)
  have hΨt : Ψ t = (u.1, u.2, c) := Ψe.apply_symm_apply (u.1, u.2, c)
  have hF23 : map23 F (Φ t) = (a, b, c) := by
    have hF12 : map12 F (Ψ t) = (a, b, c) := by
      rw [hΨt, map12_apply, show F (u.1, u.2) = (a, b) from F.apply_symm_apply (a, b)]
    simpa only [Function.comp_apply, hF12] using (congrFun hdt1 t).symm
  have hΦt1 : (Φ t).1 = a := congrArg Prod.fst hF23
  have hΦt2 : (Φ t).2 = F.symm (b, c) :=
    (F.symm_apply_eq.mpr (congrArg Prod.snd hF23).symm).symm
  have hΦt : Φ t = (a, (F.symm (b, c)).1, (F.symm (b, c)).2) := Prod.ext hΦt1 hΦt2
  have hL : F.symm (u.1 * u.2, c) = (t.1 * t.2.1, t.2.2) := F.injective (by
    rw [F.apply_symm_apply]; have h := hbdt4 t.1 t.2.1 t.2.2
    rw [show (t.1, t.2.1, t.2.2) = t from rfl, hΨt] at h; exact h)
  have hR : F.symm (a, (F.symm (b, c)).1 * (F.symm (b, c)).2) = (t.1, t.2.1 * t.2.2) :=
    F.injective (by
      rw [F.apply_symm_apply]; have h := hbdt3 t.1 t.2.1 t.2.2
      rw [show (t.1, t.2.1, t.2.2) = t from rfl, hΦt] at h; exact h)
  rw [hL, hR, mul_assoc]

/-- Left inverse cancellation for the twisted multiplication induced by a Ghobadi group Drinfeld
twist, with explicit inverse $a \mapsto (F((\Phi(a, a^{-1}, a))_{23}))_1$. -/
theorem IsGroupDrinfeldTwist.twistedMul_inv_left {r : G × G → G × G} {F : G × G ≃ G × G}
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) (a : G) :
    (F.symm ((F (Φ (a, a⁻¹, a)).2).1, a)).1 * (F.symm ((F (Φ (a, a⁻¹, a)).2).1, a)).2 = 1 := by
  obtain ⟨⟨_, _, _, hdt1, _, _⟩, _, _, hFa1, hF1b, hbdt3, hbdt4⟩ := ht
  have hm23 := hbdt3 a a⁻¹ a; rw [inv_mul_cancel, hFa1] at hm23
  have hm12 := hbdt4 a a⁻¹ a; rw [mul_inv_cancel, hF1b] at hm12
  have hc : (F (Φ (a, a⁻¹, a)).2).2 = a := by
    have h3 := congrArg (fun t : G × G × G ↦ t.2.2) (congrFun hdt1 (a, a⁻¹, a)).symm
    simpa only [Function.comp_apply, map23_def, map12_def, congrArg Prod.snd hm12] using h3
  rw [show ((F (Φ (a, a⁻¹, a)).2).1, a) = F (Φ (a, a⁻¹, a)).2 from Prod.ext rfl hc.symm,
    F.symm_apply_apply]
  exact congrArg Prod.snd hm23

/-- Ghobadi's twisted group $G^F = (G, m \circ F^{-1}, 1)$ determined by a group Drinfeld twist
$(F, \Phi, \Psi)$ for $(G, r)$. -/
@[instance_reducible]
def twistedGroup {r : G × G → G × G} (F : G × G ≃ G × G)
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) : Group G :=
  let mulF : G → G → G := fun a b ↦ (F.symm (a, b)).1 * (F.symm (a, b)).2
  let invF : G → G := fun a ↦ (F (Φ (a, a⁻¹, a)).2).1
  have hassoc : ∀ a b c : G, mulF (mulF a b) c = mulF a (mulF b c) := ht.twistedMul_assoc
  have hone_mul : ∀ a : G, mulF 1 a = a := fun a ↦ by
    dsimp only [mulF]; rw [F.symm_apply_eq.mpr (ht.2.2.2.2.1 a).symm, one_mul]
  have hinv_mul : ∀ a : G, mulF (invF a) a = 1 := ht.twistedMul_inv_left
  have hmul_inv : ∀ a : G, mulF a (invF a) = 1 := fun a ↦
    calc
      mulF a (invF a) = mulF 1 (mulF a (invF a)) := (hone_mul _).symm
      _ = mulF (mulF (invF (mulF a (invF a))) (mulF a (invF a))) (mulF a (invF a)) := by
          rw [hinv_mul]
      _ = mulF (invF (mulF a (invF a))) (mulF a (mulF (mulF (invF a) a) (invF a))) := by
          simp only [hassoc]
      _ = 1 := by rw [hinv_mul, hone_mul, hinv_mul]
  have hmul_one : ∀ a : G, mulF a 1 = a := fun a ↦ by
    rw [← hinv_mul a, ← hassoc, hmul_inv a, hone_mul]
  { mul := mulF, one := 1, inv := invF, div := fun a b ↦ mulF a (invF b)
    npow := @npowRec G ⟨1⟩ ⟨mulF⟩
    zpow := @zpowRec G ⟨1⟩ ⟨mulF⟩ ⟨invF⟩ (@npowRec G ⟨1⟩ ⟨mulF⟩)
    mul_assoc := hassoc, one_mul := hone_mul, mul_one := hmul_one
    inv_mul_cancel := hinv_mul, div_eq_mul_inv := fun _ _ ↦ rfl
    npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl
    zpow_zero' := fun _ ↦ rfl, zpow_succ' := fun _ _ ↦ rfl, zpow_neg' := fun _ _ ↦ rfl }

/-- Evaluation of multiplication in `YangBaxter.twistedGroup`. -/
theorem twistedGroup_mul {r : G × G → G × G} (F : G × G ≃ G × G)
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) (a b : G) :
    (twistedGroup F ht).mul a b = (F.symm (a, b)).1 * (F.symm (a, b)).2 := rfl

/-- Evaluation of the identity element in `YangBaxter.twistedGroup`. -/
theorem twistedGroup_one {r : G × G → G × G} (F : G × G ≃ G × G)
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) :
    (twistedGroup F ht).one = 1 := rfl

/-- Multiplication in `YangBaxter.twistedGroup` cancels $F$: $m^F(F(a, b)) = a \cdot b$. -/
theorem twistedGroup_mul_apply {r : G × G → G × G} (F : G × G ≃ G × G)
    {Φ Ψ : G × G × G → G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) (a b : G) :
    (twistedGroup F ht).mul (F (a, b)).1 (F (a, b)).2 = a * b := by
  rw [twistedGroup_mul, show ((F (a, b)).1, (F (a, b)).2) = F (a, b) from rfl, F.symm_apply_apply]

namespace IsGroupDrinfeldTwist

/-- The identity triple $(\mathrm{id}, \mathrm{id}, \mathrm{id})$ is a group Drinfeld twist
for any braided group $(G, r)$. -/
theorem id (r : G × G → G × G) :
    IsGroupDrinfeldTwist r (Equiv.refl (G × G)) _root_.id _root_.id :=
  ⟨IsDrinfeldTwist.id r, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Ghobadi's theorem: for any braiding $r$ on a group $G$ and any group Drinfeld twist
$(F, \Phi, \Psi)$ for $(G, r)$, the twisted map $r^F = F \circ r \circ F^{-1}$ is a Lu--Yan--Zhu
braiding on `YangBaxter.twistedGroup F ht`. -/
theorem isBraiding_twist {r : G × G → G × G} {F : G × G ≃ G × G}
    {Φ Ψ : G × G × G → G × G × G} (hr : IsBraiding r) (ht : IsGroupDrinfeldTwist r F Φ Ψ) :
    @IsBraiding G (twistedGroup F ht) (twistSol r F) := by
  have ⟨⟨_, hΦb, hΨb, hdt1, hdt2, hdt3⟩, _, _, hFa1, hF1b, hbdt3, hbdt4⟩ := ht
  let Φe := Equiv.ofBijective Φ hΦb; let Ψe := Equiv.ofBijective Ψ hΨb
  refine ⟨F.bijective.comp (hr.bijective.comp F.symm.bijective),
    fun a ↦ by rw [twistSol_apply, F.symm_apply_eq.mpr (hFa1 a).symm, hr.map_one_right, hF1b],
    fun b ↦ by rw [twistSol_apply, F.symm_apply_eq.mpr (hF1b b).symm, hr.map_one_left, hFa1],
    ?_, ?_, ?_⟩
  · intro a b c
    let p := F.symm (b, c); let t := Φe.symm (a, p.1, p.2)
    have hΦt : Φ t = (a, p.1, p.2) := Φe.apply_symm_apply (a, p.1, p.2)
    have hF12 : map12 F (Ψ t) = (a, b, c) := by
      have hF23 : map23 F (Φ t) = (a, b, c) := by
        rw [hΦt, map23_apply, show F (p.1, p.2) = (b, c) from F.apply_symm_apply (b, c)]
      simpa only [Function.comp_apply, hF23] using congrFun hdt1 t
    have h_m23 : F (t.1, t.2.1 * t.2.2) = (a, p.1 * p.2) := by
      have h := hbdt3 t.1 t.2.1 t.2.2
      rw [show (t.1, t.2.1, t.2.2) = t from rfl, hΦt] at h; exact h.symm
    let u := map23 r (map12 r t)
    have h_lhs : twistSol r F (a, p.1 * p.2) = ((Ψ u).1 * (Ψ u).2.1, (Ψ u).2.2) := by
      rw [twistSol_apply, ← h_m23, F.symm_apply_apply,
        show r (t.1, t.2.1 * t.2.2) = (u.1 * u.2.1, u.2.2) from hr.2.2.2.1 t.1 t.2.1 t.2.2,
        ← hbdt4 u.1 u.2.1 u.2.2]
    have h_step1 : map12 (twistSol r F) (a, b, c) = map12 F (Ψ (map12 r t)) := by
      rw [← hF12, twistSol_def, map12_comp, map12_comp]
      have h1 : (map12 F ∘ map12 r ∘ map12 F.symm) (map12 F (Ψ t)) = map12 F (map12 r (Ψ t)) :=
        congrArg (fun z ↦ map12 F (map12 r z)) (congrFun (map12_symm_comp F) (Ψ t))
      rw [h1]; exact congrArg (map12 F) (congrFun hdt2.symm t)
    have h_step2 : map23 (twistSol r F) (map12 (twistSol r F) (a, b, c)) = map12 F (Ψ u) := by
      have hdt1_m : map12 F (Ψ (map12 r t)) = map23 F (Φ (map12 r t)) := congrFun hdt1 (map12 r t)
      have h2 : map23 (twistSol r F) (map23 F (Φ (map12 r t))) =
          map23 F (map23 r (Φ (map12 r t))) := by
        rw [twistSol_def, map23_comp, map23_comp]
        exact congrArg (fun z ↦ map23 F (map23 r z)) (congrFun (map23_symm_comp F) (Φ (map12 r t)))
      rw [h_step1, hdt1_m, h2]
      exact (congrArg (map23 F) (congrFun hdt3.symm (map12 r t))).trans (congrFun hdt1 u).symm
    have h1 := congrArg Prod.fst h_step2
    have h2 := congrArg (fun q : G × G × G ↦ q.2.1) h_step2
    have h3 := congrArg (fun q : G × G × G ↦ q.2.2) h_step2
    simp only [map23_apply, map12_def] at h1 h2 h3
    have h_fst_pair : ((twistSol r F (a, b)).1,
          (twistSol r F ((twistSol r F (a, b)).2, c)).1) = F ((Ψ u).1, (Ψ u).2.1) :=
      Prod.ext h1 h2
    change twistSol r F (a, p.1 * p.2) =
      ((F.symm ((twistSol r F (a, b)).1, (twistSol r F ((twistSol r F (a, b)).2, c)).1)).1 *
          (F.symm ((twistSol r F (a, b)).1, (twistSol r F ((twistSol r F (a, b)).2, c)).1)).2,
        (twistSol r F ((twistSol r F (a, b)).2, c)).2)
    rw [h_lhs, h_fst_pair, F.symm_apply_apply, h3]
  · intro a b c
    let p := F.symm (a, b); let t := Ψe.symm (p.1, p.2, c)
    have hΨt : Ψ t = (p.1, p.2, c) := Ψe.apply_symm_apply (p.1, p.2, c)
    have hF23 : map23 F (Φ t) = (a, b, c) := by
      have hF12 : map12 F (Ψ t) = (a, b, c) := by
        rw [hΨt, map12_apply, show F (p.1, p.2) = (a, b) from F.apply_symm_apply (a, b)]
      simpa only [Function.comp_apply, hF12] using (congrFun hdt1 t).symm
    have h_m12 : F (t.1 * t.2.1, t.2.2) = (p.1 * p.2, c) := by
      have h := hbdt4 t.1 t.2.1 t.2.2
      rw [show (t.1, t.2.1, t.2.2) = t from rfl, hΨt] at h; exact h.symm
    let u := map12 r (map23 r t)
    have h_lhs : twistSol r F (p.1 * p.2, c) = ((Φ u).1, (Φ u).2.1 * (Φ u).2.2) := by
      rw [twistSol_apply, ← h_m12, F.symm_apply_apply,
        show r (t.1 * t.2.1, t.2.2) = (u.1, u.2.1 * u.2.2) from hr.2.2.2.2.1 t.1 t.2.1 t.2.2,
        ← hbdt3 u.1 u.2.1 u.2.2]
    have h_step1 : map23 (twistSol r F) (a, b, c) = map23 F (Φ (map23 r t)) := by
      rw [← hF23, twistSol_def, map23_comp, map23_comp]
      have h1 : (map23 F ∘ map23 r ∘ map23 F.symm) (map23 F (Φ t)) = map23 F (map23 r (Φ t)) :=
        congrArg (fun z ↦ map23 F (map23 r z)) (congrFun (map23_symm_comp F) (Φ t))
      rw [h1]; exact congrArg (map23 F) (congrFun hdt3.symm t)
    have h_step2 : map12 (twistSol r F) (map23 (twistSol r F) (a, b, c)) = map23 F (Φ u) := by
      have hdt1_m : map23 F (Φ (map23 r t)) = map12 F (Ψ (map23 r t)) :=
        (congrFun hdt1 (map23 r t)).symm
      have h2 : map12 (twistSol r F) (map12 F (Ψ (map23 r t))) =
          map12 F (map12 r (Ψ (map23 r t))) := by
        rw [twistSol_def, map12_comp, map12_comp]
        exact congrArg (fun z ↦ map12 F (map12 r z)) (congrFun (map12_symm_comp F) (Ψ (map23 r t)))
      rw [h_step1, hdt1_m, h2]
      exact (congrArg (map12 F) (congrFun hdt2.symm (map23 r t))).trans (congrFun hdt1 u)
    have h_step2' := h_step2; rw [map23_apply, map12_apply, map23_def] at h_step2'
    have h_fst : (twistSol r F (a, (twistSol r F (b, c)).1)).1 = (Φ u).1 :=
      congrArg Prod.fst h_step2'
    have h_snd_pair : ((twistSol r F (a, (twistSol r F (b, c)).1)).2,
          (twistSol r F (b, c)).2) = F ((Φ u).2.1, (Φ u).2.2) :=
      congrArg Prod.snd h_step2'
    change twistSol r F (p.1 * p.2, c) =
      ((twistSol r F (a, (twistSol r F (b, c)).1)).1,
        (F.symm ((twistSol r F (a, (twistSol r F (b, c)).1)).2, (twistSol r F (b, c)).2)).1 *
          (F.symm ((twistSol r F (a, (twistSol r F (b, c)).1)).2, (twistSol r F (b, c)).2)).2)
    rw [h_lhs, h_fst, h_snd_pair, F.symm_apply_apply]
  · intro a b
    change (F.symm (twistSol r F (a, b))).1 * (F.symm (twistSol r F (a, b))).2 =
      (F.symm (a, b)).1 * (F.symm (a, b)).2
    rw [twistSol_apply, F.symm_apply_apply]
    exact hr.ybeLeft_mul_ybeRight (F.symm (a, b)).1 (F.symm (a, b)).2

/-- Groupoid composition for Ghobadi group Drinfeld twists: if $(F, \Phi, \Psi)$ is a group
Drinfeld twist for $(G, r)$ and $(K, \phi, \psi)$ is a group Drinfeld twist for $(G^F, r^F)$, then
$(K \circ F, F_{23}^{-1} \circ \phi \circ F_{23} \circ \Phi,
F_{12}^{-1} \circ \psi \circ F_{12} \circ \Psi)$ is a group Drinfeld twist for $(G, r)$. -/
theorem comp {r : G × G → G × G} {F K : G × G ≃ G × G}
    {Φ Ψ φ ψ : G × G × G → G × G × G}
    (h1 : IsGroupDrinfeldTwist r F Φ Ψ)
    (h2 : @IsGroupDrinfeldTwist G (twistedGroup F h1) (twistSol r F) K φ ψ) :
    IsGroupDrinfeldTwist r (F.trans K)
      (map23 F.symm ∘ φ ∘ map23 F ∘ Φ) (map12 F.symm ∘ ψ ∘ map12 F ∘ Ψ) := by
  have ⟨hdt1, hΦ1, hΨ1, hFa1, hF1b, hbdt3, hbdt4⟩ := h1
  have ⟨hdt2, hφ1, hψ1, hKa1, hK1b, h2bdt3, h2bdt4⟩ := h2
  refine ⟨IsDrinfeldTwist.comp hdt1 hdt2, ?_, ?_,
    fun a ↦ by rw [Equiv.trans_apply, hFa1]; exact hKa1 a,
    fun b ↦ by rw [Equiv.trans_apply, hF1b]; exact hK1b b, ?_, ?_⟩
  · intro b c
    change map23 F.symm (φ (map23 F (Φ (1, b, c)))) = (1, b, c)
    have hs1 : map23 F (Φ (1, b, c)) = (1, (F (b, c)).1, (F (b, c)).2) := by
      rw [hΦ1 b c, map23_apply]
    have hs2 : φ (1, (F (b, c)).1, (F (b, c)).2) = (1, (F (b, c)).1, (F (b, c)).2) :=
      hφ1 (F (b, c)).1 (F (b, c)).2
    rw [hs1, hs2, map23_apply, F.symm_apply_apply]
  · intro a b
    change map12 F.symm (ψ (map12 F (Ψ (a, b, 1)))) = (a, b, 1)
    have hs1 : map12 F (Ψ (a, b, 1)) = ((F (a, b)).1, (F (a, b)).2, 1) := by
      rw [hΨ1 a b, map12_apply]
    have hs2 : ψ ((F (a, b)).1, (F (a, b)).2, 1) = ((F (a, b)).1, (F (a, b)).2, 1) :=
      hψ1 (F (a, b)).1 (F (a, b)).2
    rw [hs1, hs2, map12_apply, F.symm_apply_apply]
  · intro a b c; dsimp only [Function.comp_apply, map23_def, Equiv.trans_apply]
    let p := Φ (a, b, c); have h := h2bdt3 p.1 (F p.2).1 (F p.2).2
    change ((φ (p.1, (F p.2).1, (F p.2).2)).1,
        (F.symm ((φ (p.1, (F p.2).1, (F p.2).2)).2.1, (φ (p.1, (F p.2).1, (F p.2).2)).2.2)).1 *
          (F.symm ((φ (p.1, (F p.2).1, (F p.2).2)).2.1, (φ (p.1, (F p.2).1, (F p.2).2)).2.2)).2) =
      K (p.1, (F.symm ((F p.2).1, (F p.2).2)).1 * (F.symm ((F p.2).1, (F p.2).2)).2) at h
    rw [show ((F p.2).1, (F p.2).2) = F p.2 from rfl, F.symm_apply_apply, hbdt3 a b c] at h
    exact h
  · intro a b c; dsimp only [Function.comp_apply, map12_def, Equiv.trans_apply]
    let p := Ψ (a, b, c); have h := h2bdt4 (F (p.1, p.2.1)).1 (F (p.1, p.2.1)).2 p.2.2
    change ((F.symm ((ψ ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2, p.2.2)).1,
          (ψ ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2, p.2.2)).2.1)).1 *
        (F.symm ((ψ ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2, p.2.2)).1,
          (ψ ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2, p.2.2)).2.1)).2,
        (ψ ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2, p.2.2)).2.2) =
      K ((F.symm ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2)).1 *
        (F.symm ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2)).2, p.2.2) at h
    rw [show ((F (p.1, p.2.1)).1, (F (p.1, p.2.1)).2) = F (p.1, p.2.1) from rfl,
      F.symm_apply_apply, hbdt4 a b c] at h
    exact h

/-- Groupoid inversion for Ghobadi group Drinfeld twists: if $(F, \Phi, \Psi)$ is a group Drinfeld
twist for $(G, r)$, then $(F^{-1}, F_{23} \circ \Phi^{-1} \circ F_{23}^{-1},
F_{12} \circ \Psi^{-1} \circ F_{12}^{-1})$ is a group Drinfeld twist for $(G^F, r^F)$. -/
theorem inv {r : G × G → G × G} {F : G × G ≃ G × G}
    {Φ Ψ : G × G × G ≃ G × G × G} (ht : IsGroupDrinfeldTwist r F Φ Ψ) :
    @IsGroupDrinfeldTwist G (twistedGroup F ht) (twistSol r F) F.symm
      (map23 F ∘ Φ.symm ∘ map23 F.symm) (map12 F ∘ Ψ.symm ∘ map12 F.symm) := by
  have ⟨hdt, hΦ1, hΨ1, hFa1, hF1b, hbdt3, hbdt4⟩ := ht
  refine ⟨IsDrinfeldTwist.inv hdt, ?_, ?_,
    fun a ↦ F.symm_apply_eq.mpr (hFa1 a).symm, fun b ↦ F.symm_apply_eq.mpr (hF1b b).symm, ?_, ?_⟩
  · intro b c
    change map23 F (Φ.symm (map23 F.symm (1, b, c))) = (1, b, c)
    have hs1 := map23_apply F.symm 1 b c
    have hs2 : Φ.symm (1, (F.symm (b, c)).1, (F.symm (b, c)).2) =
        (1, (F.symm (b, c)).1, (F.symm (b, c)).2) :=
      Φ.symm_apply_eq.mpr (hΦ1 (F.symm (b, c)).1 (F.symm (b, c)).2).symm
    rw [hs1, hs2, map23_apply, F.apply_symm_apply]
  · intro a b
    change map12 F (Ψ.symm (map12 F.symm (a, b, 1))) = (a, b, 1)
    have hs1 := map12_apply F.symm a b 1
    have hs2 : Ψ.symm ((F.symm (a, b)).1, (F.symm (a, b)).2, 1) =
        ((F.symm (a, b)).1, (F.symm (a, b)).2, 1) :=
      Ψ.symm_apply_eq.mpr (hΨ1 (F.symm (a, b)).1 (F.symm (a, b)).2).symm
    rw [hs1, hs2, map12_apply, F.apply_symm_apply]
  · intro a b c; dsimp only [Function.comp_apply, map23_def]
    let t := Φ.symm (a, F.symm (b, c)); have hm := hbdt3 t.1 t.2.1 t.2.2
    rw [show (t.1, t.2.1, t.2.2) = t from rfl, Φ.apply_symm_apply (a, F.symm (b, c))] at hm
    change (t.1, (F.symm (F t.2)).1 * (F.symm (F t.2)).2) =
      F.symm (a, (F.symm (b, c)).1 * (F.symm (b, c)).2)
    simpa only [F.symm_apply_apply] using (F.symm_apply_eq.mpr hm).symm
  · intro a b c; dsimp only [Function.comp_apply, map12_def]
    let t := Ψ.symm ((F.symm (a, b)).1, (F.symm (a, b)).2, c); have hm := hbdt4 t.1 t.2.1 t.2.2
    rw [show (t.1, t.2.1, t.2.2) = t from rfl,
      Ψ.apply_symm_apply ((F.symm (a, b)).1, (F.symm (a, b)).2, c)] at hm
    change ((F.symm ((F (t.1, t.2.1)).1, (F (t.1, t.2.1)).2)).1 *
        (F.symm ((F (t.1, t.2.1)).1, (F (t.1, t.2.1)).2)).2, t.2.2) =
      F.symm ((F.symm (a, b)).1 * (F.symm (a, b)).2, c)
    simpa only [F.symm_apply_apply] using (F.symm_apply_eq.mpr hm).symm

end IsGroupDrinfeldTwist

end GroupDrinfeldTwist

/-! ### Section 4: Positive and Negative Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness for `YangBaxter.IsBraiding` on a nontrivial non-abelian group. -/
theorem exists_nontrivial_isBraiding :
    ∃ (G : Type) (_ : Group G) (r : G × G → G × G), Nontrivial G ∧ IsBraiding r :=
  ⟨Equiv.Perm (Fin 3), inferInstance, trivialBraiding (Equiv.Perm (Fin 3)),
    inferInstance, isBraiding_trivialBraiding⟩

/-- Negative separation witness for `YangBaxter.IsBraiding`: `Prod.swap` on `Equiv.Perm (Fin 3)`. -/
theorem exists_nontrivial_not_isBraiding :
    ∃ (G : Type) (_ : Group G) (r : G × G → G × G), Nontrivial G ∧ ¬ IsBraiding r := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, Prod.swap, inferInstance, ?_⟩
  rw [isBraiding_swap_iff_comm]; intro hcomm
  have h := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2))
  revert h; decide

/-- Positive witness for `YangBaxter.IsDrinfeldTwist` on a nontrivial carrier. -/
theorem exists_nontrivial_isDrinfeldTwist :
    ∃ (X : Type) (r F : X × X → X × X) (Φ Ψ : X × X × X → X × X × X),
      Nontrivial X ∧ IsDrinfeldTwist r F Φ Ψ :=
  ⟨Equiv.Perm (Fin 3), Prod.swap, Equiv.refl _, id, id, inferInstance, IsDrinfeldTwist.id Prod.swap⟩

/-- Negative separation witness for `YangBaxter.IsDrinfeldTwist` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isDrinfeldTwist :
    ∃ (X : Type) (r F : X × X → X × X), Nontrivial X ∧ ¬ HasDrinfeldTwist r F := by
  refine ⟨Bool, Prod.swap, fun _ ↦ (false, false), inferInstance, ?_⟩
  rintro ⟨_, _, hF, _⟩
  exact Bool.false_ne_true
    (congrArg Prod.fst (hF.1 (a₁ := (false, false)) (a₂ := (true, true)) rfl))

/-- Positive witness for `YangBaxter.IsGroupDrinfeldTwist` on
`(Equiv.Perm (Fin 3), trivialBraiding)`. -/
theorem exists_nontrivial_isGroupDrinfeldTwist :
    ∃ (G : Type) (_ : Group G) (r F : G × G → G × G) (Φ Ψ : G × G × G → G × G × G),
      Nontrivial G ∧ IsBraiding r ∧ IsGroupDrinfeldTwist r F Φ Ψ :=
  ⟨Equiv.Perm (Fin 3), inferInstance, trivialBraiding (Equiv.Perm (Fin 3)),
    Equiv.refl _, id, id, inferInstance, isBraiding_trivialBraiding,
    IsGroupDrinfeldTwist.id (trivialBraiding (Equiv.Perm (Fin 3)))⟩

/-- Negative separation witness for `YangBaxter.IsGroupDrinfeldTwist`: on the nontrivial abelian
braided group `(Multiplicative (ZMod 2), Prod.swap)`, uniform translation by the non-identity
element is a set-theoretic Drinfeld twist yet fails $F(a, 1) = (a, 1)$. -/
theorem exists_nontrivial_not_isGroupDrinfeldTwist :
    ∃ (G : Type) (_ : Group G) (r F : G × G → G × G),
      Nontrivial G ∧ IsBraiding r ∧ HasDrinfeldTwist r F ∧ ¬ HasGroupDrinfeldTwist r F := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let F : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := fun p ↦ (g * p.1, g * p.2)
  let Φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    fun t ↦ (g * t.1, t.2.1, t.2.2)
  let Ψ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    fun t ↦ (t.1, t.2.1, g * t.2.2)
  have hg2 : g * g = 1 := by decide
  have hF : Function.Involutive F := fun ⟨_, _⟩ ↦ by simp only [F, ← mul_assoc, hg2, one_mul]
  have hΦ : Function.Involutive Φ := fun ⟨_, _, _⟩ ↦ by simp only [Φ, ← mul_assoc, hg2, one_mul]
  have hΨ : Function.Involutive Ψ := fun ⟨_, _, _⟩ ↦ by simp only [Ψ, ← mul_assoc, hg2, one_mul]
  refine ⟨Multiplicative (ZMod 2), inferInstance, Prod.swap, F, inferInstance,
    isBraiding_swap_iff_comm.mpr mul_comm,
    ⟨Φ, Ψ, hF.bijective, hΦ.bijective, hΨ.bijective,
      funext fun ⟨_, _, _⟩ ↦ rfl, funext fun ⟨_, _, _⟩ ↦ rfl, funext fun ⟨_, _, _⟩ ↦ rfl⟩, ?_⟩
  rintro ⟨_, _, _, _, _, hFa1, _⟩
  have h := congrArg Prod.fst (hFa1 1); change g * 1 = 1 at h
  rw [mul_one] at h; revert h; decide

end Witnesses

end YangBaxter
