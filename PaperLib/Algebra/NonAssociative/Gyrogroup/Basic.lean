module

public import Mathlib.Analysis.Complex.Basic

/-!
# Additive Gyrogroups and the Complex Möbius Disk

Foundational theory of additive gyrogroups `(G, +, 0, -, gyr)` in the sense of Ungar, covering
the defining axioms `(G1)`--`(G4)`, embeddings of additive groups (`AddGroup.toAddGyrogroup`),
direct products (`Prod.instAddGyrogroup`), all fundamental cancellation and gyration identities,
the characterization of additive groups by trivial gyrations
(`AddGyrogroup.isAddGroup_iff_forall_gyr_eq_refl`), and the canonical `[Nontrivial]`
non-associative complex Möbius unit-disk witness `MobiusDisk`.

## Main definitions

- `PaperLib.AddGyrogroup`: additive gyrogroup typeclass `(G, +, 0, -, gyr)`.
- `PaperLib.AddGroup.toAddGyrogroup`, `PaperLib.Prod.instAddGyrogroup`: additive group inclusion
  and binary products of additive gyrogroups.
- `PaperLib.AddGyrogroup.addGroupOfAddAssoc`: induced `AddGroup` structure for associative
  gyrogroups.
- `PaperLib.MobiusDisk`, `PaperLib.MobiusDisk.gyrEquiv`, `PaperLib.MobiusDisk.instAddGyrogroup`:
  canonical nontrivial non-associative gyrogroup on the open complex unit disk.

## Main results

- `PaperLib.AddGyrogroup.gyr_zero_left`, `PaperLib.AddGyrogroup.gyr_neg_self`,
  `PaperLib.AddGyrogroup.gyr_self_neg`, `PaperLib.AddGyrogroup.neg_add_cancel_left`,
  `PaperLib.AddGyrogroup.add_neg_cancel_left`, `PaperLib.AddGyrogroup.add_left_cancel`,
  `PaperLib.AddGyrogroup.gyr_apply_eq`, `PaperLib.AddGyrogroup.gyr_zero_right`,
  `PaperLib.AddGyrogroup.gyr_self`, `PaperLib.AddGyrogroup.gyr_map_zero`,
  `PaperLib.AddGyrogroup.neg_zero`, `PaperLib.AddGyrogroup.neg_neg`,
  `PaperLib.AddGyrogroup.gyr_map_neg`, `PaperLib.AddGyrogroup.add_neg_add_gyr_cancel_right`,
  `PaperLib.AddGyrogroup.add_right_cancel`, `PaperLib.AddGyrogroup.gyr_symm_eq`,
  `PaperLib.AddGyrogroup.add_gyr_neg_add_cancel_right`: fundamental algebraic cancellation,
  inverse, and gyration identities derived from `(G1)`--`(G4)`.
- `PaperLib.AddGyrogroup.isAddGroup_iff_forall_gyr_eq_refl`: group characterization for
  additive gyrogroups.
- `PaperLib.MobiusDisk.not_add_assoc_mobiusDisk`, `PaperLib.MobiusDisk.not_forall_gyr_eq_refl`:
  non-associativity of the complex Möbius unit disk.

## References

- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI: `10.1142/9789812772305`, ISBN: `978-981-277-229-9`.
- T. Suksumran, *The Algebra of Gyrogroups: Cayley's Theorem, Lagrange's Theorem, and
  Isomorphism Theorems*, in *Essays in Mathematics and its Applications*, Springer, 2016,
  pp. 369--437, DOI: `10.1007/978-3-319-31338-2_15`.
-/

public section

namespace PaperLib

/-! ### Additive Gyrogroups -/

/-- An **additive gyrogroup** is a type `G` equipped with a two-sided identity `0`, negation `-`,
addition `+`, and a family of gyration automorphisms `gyr x y : G ≃+ G` satisfying the left and
right inverse laws, the left gyroassociative law `x + (y + z) = (x + y) + gyr x y z`, and the
left loop property `gyr (x + y) y = gyr x y`. -/
class AddGyrogroup (G : Type*) [AddZeroClass G] [Neg G] where
  /-- The Thomas gyration automorphism `gyr x y : G ≃+ G` associated to `x, y : G`. -/
  gyr : G → G → (G ≃+ G)
  /-- Left additive inverse law: `(-x) + x = 0`. -/
  neg_add_cancel : ∀ x : G, (-x) + x = 0
  /-- Right additive inverse law: `x + (-x) = 0`. -/
  add_neg_cancel : ∀ x : G, x + (-x) = 0
  /-- Left gyroassociative law: `x + (y + z) = (x + y) + gyr x y z`. -/
  add_assoc_gyr : ∀ x y z : G, x + (y + z) = (x + y) + gyr x y z
  /-- Left loop property: `gyr (x + y) y = gyr x y`. -/
  gyr_add_left : ∀ x y : G, gyr (x + y) y = gyr x y

attribute [simp, grind =] AddGyrogroup.neg_add_cancel AddGyrogroup.add_neg_cancel

/-- Every additive group is an additive gyrogroup with trivial gyration `AddEquiv.refl G`. -/
instance (priority := 100) AddGroup.toAddGyrogroup {G : Type*} [AddGroup G] : AddGyrogroup G where
  gyr _ _ := AddEquiv.refl G
  neg_add_cancel := _root_.neg_add_cancel
  add_neg_cancel := _root_.add_neg_cancel
  add_assoc_gyr x y z := by rw [AddEquiv.refl_apply, add_assoc]
  gyr_add_left _ _ := rfl

namespace AddGroup

/-- On an `AddGroup`, every gyration `AddGyrogroup.gyr x y` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_eq_refl {G : Type*} [AddGroup G] (x y : G) :
    AddGyrogroup.gyr x y = AddEquiv.refl G :=
  rfl

end AddGroup

/-- Direct product of two additive gyrogroups, with coordinatewise operations and gyrations. -/
instance Prod.instAddGyrogroup {G H : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [AddZeroClass H] [Neg H] [AddGyrogroup H] :
    AddGyrogroup (G × H) where
  gyr p q := (AddGyrogroup.gyr p.1 q.1).prodCongr (AddGyrogroup.gyr p.2 q.2)
  neg_add_cancel _ := Prod.ext (AddGyrogroup.neg_add_cancel _) (AddGyrogroup.neg_add_cancel _)
  add_neg_cancel _ := Prod.ext (AddGyrogroup.add_neg_cancel _) (AddGyrogroup.add_neg_cancel _)
  add_assoc_gyr _ _ _ :=
    Prod.ext (AddGyrogroup.add_assoc_gyr _ _ _) (AddGyrogroup.add_assoc_gyr _ _ _)
  gyr_add_left _ _ := by
    ext u
    · exact congrArg (fun e : G ≃+ G ↦ e u.1) (AddGyrogroup.gyr_add_left _ _)
    · exact congrArg (fun e : H ≃+ H ↦ e u.2) (AddGyrogroup.gyr_add_left _ _)

namespace Prod

variable {G H : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]
  [AddZeroClass H] [Neg H] [AddGyrogroup H]

/-- Definitional characterization of `AddGyrogroup.gyr` on a product `G × H`. -/
theorem gyr_def (p q : G × H) :
    AddGyrogroup.gyr p q = (AddGyrogroup.gyr p.1 q.1).prodCongr (AddGyrogroup.gyr p.2 q.2) :=
  rfl

/-- First coordinate of `AddGyrogroup.gyr p q u` in `G × H`. -/
@[simp, grind =]
theorem fst_gyr (p q u : G × H) :
    (AddGyrogroup.gyr p q u).1 = AddGyrogroup.gyr p.1 q.1 u.1 :=
  rfl

/-- Second coordinate of `AddGyrogroup.gyr p q u` in `G × H`. -/
@[simp, grind =]
theorem snd_gyr (p q u : G × H) :
    (AddGyrogroup.gyr p q u).2 = AddGyrogroup.gyr p.2 q.2 u.2 :=
  rfl

/-- First coordinate of `(AddGyrogroup.gyr p q).symm u` in `G × H`. -/
@[simp, grind =]
theorem fst_gyr_symm (p q u : G × H) :
    ((AddGyrogroup.gyr p q).symm u).1 = (AddGyrogroup.gyr p.1 q.1).symm u.1 :=
  rfl

/-- Second coordinate of `(AddGyrogroup.gyr p q).symm u` in `G × H`. -/
@[simp, grind =]
theorem snd_gyr_symm (p q u : G × H) :
    ((AddGyrogroup.gyr p q).symm u).2 = (AddGyrogroup.gyr p.2 q.2).symm u.2 :=
  rfl

end Prod

/-! ### Fundamental Algebraic Laws of Additive Gyrogroups -/

namespace AddGyrogroup

section Basic

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- Gyration at `(0, y)` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_zero_left (y : G) : gyr 0 y = AddEquiv.refl G := by
  have hneg : gyr (-y) y = gyr 0 y := by
    calc gyr (-y) y = gyr (-y + y) y := (gyr_add_left (-y) y).symm
      _ = gyr 0 y := by rw [neg_add_cancel]
  have hstep : ∀ w : G, -y + (y + w) = gyr 0 y w := fun w ↦ by
    rw [add_assoc_gyr, neg_add_cancel, zero_add, hneg]
  refine AddEquiv.ext fun z ↦ (gyr 0 y).injective ?_
  calc gyr 0 y (gyr 0 y z) = -y + (y + gyr 0 y z) := (hstep (gyr 0 y z)).symm
    _ = -y + ((0 + y) + gyr 0 y z) := by rw [zero_add]
    _ = -y + (0 + (y + z)) := by rw [← add_assoc_gyr]
    _ = -y + (y + z) := by rw [zero_add]
    _ = gyr 0 y z := hstep z

/-- Gyration at `(-x, x)` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_neg_self (x : G) : gyr (-x) x = AddEquiv.refl G := by
  calc gyr (-x) x = gyr (-x + x) x := (gyr_add_left (-x) x).symm
    _ = gyr 0 x := by rw [neg_add_cancel]
    _ = AddEquiv.refl G := gyr_zero_left x

/-- Gyration at `(x, -x)` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_self_neg (x : G) : gyr x (-x) = AddEquiv.refl G := by
  calc gyr x (-x) = gyr (x + -x) (-x) := (gyr_add_left x (-x)).symm
    _ = gyr 0 (-x) := by rw [add_neg_cancel]
    _ = AddEquiv.refl G := gyr_zero_left (-x)

/-- Left cancellation law: `-x + (x + y) = y`. -/
@[simp, grind =]
theorem neg_add_cancel_left (x y : G) : -x + (x + y) = y := by
  rw [add_assoc_gyr, neg_add_cancel, zero_add, gyr_neg_self, AddEquiv.refl_apply]

/-- Dual left cancellation law: `x + (-x + y) = y`. -/
@[simp, grind =]
theorem add_neg_cancel_left (x y : G) : x + (-x + y) = y := by
  rw [add_assoc_gyr, add_neg_cancel, zero_add, gyr_self_neg, AddEquiv.refl_apply]

/-- Left additive cancellation in an additive gyrogroup. -/
theorem add_left_cancel {x y z : G} (h : x + y = x + z) : y = z := by
  have h' := congrArg (fun w ↦ -x + w) h
  simpa only [neg_add_cancel_left] using h'

/-- Every additive gyrogroup is left-cancellative. -/
scoped instance (priority := 100) instIsLeftCancelAdd : IsLeftCancelAdd G where
  add_left_cancel _ _ _ := add_left_cancel

/-- Explicit gyrator identity: `gyr x y z = -(x + y) + (x + (y + z))`. -/
theorem gyr_apply_eq (x y z : G) : gyr x y z = -(x + y) + (x + (y + z)) := by
  rw [add_assoc_gyr x y z, neg_add_cancel_left]

/-- Gyration at `(x, 0)` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_zero_right (x : G) : gyr x 0 = AddEquiv.refl G :=
  AddEquiv.ext fun z ↦ by
    rw [gyr_apply_eq, add_zero, zero_add, neg_add_cancel_left, AddEquiv.refl_apply]

/-- Gyration at `(x, x)` is the identity automorphism. -/
@[simp, grind =]
theorem gyr_self (x : G) : gyr x x = AddEquiv.refl G := by
  calc gyr x x = gyr (0 + x) x := by rw [zero_add]
    _ = gyr 0 x := gyr_add_left 0 x
    _ = AddEquiv.refl G := gyr_zero_left x

/-- Every gyration fixes `0`: `gyr x y 0 = 0`. -/
@[simp, grind =]
theorem gyr_map_zero (x y : G) : gyr x y 0 = 0 := by
  rw [gyr_apply_eq, add_zero, neg_add_cancel]

/-- Negation fixes `0`: `-(0 : G) = 0`. -/
@[simp, grind =]
theorem neg_zero : -(0 : G) = 0 := by
  calc -(0 : G) = -0 + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

/-- Negation is an involution: `-(-x) = x`. -/
@[simp, grind =]
theorem neg_neg (x : G) : -(-x) = x :=
  add_left_cancel (x := -x) <| by rw [add_neg_cancel, neg_add_cancel]

/-- Negation is injective. -/
theorem neg_inj {x y : G} (h : -x = -y) : x = y := by
  calc x = -(-x) := (neg_neg x).symm
    _ = -(-y) := congrArg Neg.neg h
    _ = y := neg_neg y

/-- Characterization of equality via negation. -/
@[simp, grind =]
theorem neg_inj_iff {x y : G} : -x = -y ↔ x = y :=
  ⟨neg_inj, congrArg Neg.neg⟩

/-- If `x + y = 0`, then `y = -x`. -/
theorem eq_neg_of_add_eq_zero_right {x y : G} (h : x + y = 0) : y = -x :=
  add_left_cancel (x := x) <| by rw [h, add_neg_cancel]

/-- If `x + y = 0`, then `x = -y`. -/
theorem eq_neg_of_add_eq_zero_left {x y : G} (h : x + y = 0) : x = -y := by
  rw [← neg_neg x, eq_neg_of_add_eq_zero_right h]

/-- Every gyration commutes with negation: `gyr x y (-z) = -gyr x y z`. -/
@[simp, grind =]
theorem gyr_map_neg (x y z : G) : gyr x y (-z) = -gyr x y z :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← map_add, add_neg_cancel, gyr_map_zero]

/-- Right cancellation law: `(x + (-y)) + gyr x (-y) y = x`. -/
@[simp, grind =]
theorem add_neg_add_gyr_cancel_right (x y : G) : (x + (-y)) + gyr x (-y) y = x := by
  rw [← add_assoc_gyr, neg_add_cancel, add_zero]

/-- Right additive cancellation in an additive gyrogroup. -/
theorem add_right_cancel {x y z : G} (h : x + z = y + z) : x = y := by
  have hgyr : gyr x z = gyr y z := by
    calc gyr x z = gyr (x + z) z := (gyr_add_left x z).symm
      _ = gyr (y + z) z := by rw [h]
      _ = gyr y z := gyr_add_left y z
  calc x = x + (z + -z) := by rw [add_neg_cancel, add_zero]
    _ = (x + z) + gyr x z (-z) := add_assoc_gyr x z (-z)
    _ = (y + z) + gyr y z (-z) := by rw [h, hgyr]
    _ = y + (z + -z) := (add_assoc_gyr y z (-z)).symm
    _ = y := by rw [add_neg_cancel, add_zero]

/-- Every additive gyrogroup is right-cancellative. -/
scoped instance (priority := 100) instIsRightCancelAdd : IsRightCancelAdd G where
  add_right_cancel _ _ _ := add_right_cancel

/-- Inversion formula for gyrations: `(gyr x y).symm = gyr x (gyr x y (-y))`. -/
theorem gyr_symm_eq (x y : G) : (gyr x y).symm = gyr x (gyr x y (-y)) := by
  have h1 : (x + y) + gyr x y (-y) = x := by
    rw [← add_assoc_gyr, add_neg_cancel, add_zero]
  have h2 : gyr (x + y) (gyr x y (-y)) = gyr x (gyr x y (-y)) := by
    calc gyr (x + y) (gyr x y (-y))
        = gyr ((x + y) + gyr x y (-y)) (gyr x y (-y)) := (gyr_add_left _ _).symm
      _ = gyr x (gyr x y (-y)) := by rw [h1]
  have hleft : ∀ z : G, gyr x (gyr x y (-y)) (gyr x y z) = z := fun z ↦ by
    apply add_left_cancel (x := x)
    calc x + gyr x (gyr x y (-y)) (gyr x y z)
        = x + gyr (x + y) (gyr x y (-y)) (gyr x y z) := by rw [h2]
      _ = ((x + y) + gyr x y (-y)) + gyr (x + y) (gyr x y (-y)) (gyr x y z) := by rw [h1]
      _ = (x + y) + (gyr x y (-y) + gyr x y z) := (add_assoc_gyr _ _ _).symm
      _ = (x + y) + gyr x y (-y + z) := by rw [map_add]
      _ = x + (y + (-y + z)) := (add_assoc_gyr _ _ _).symm
      _ = x + z := by rw [add_neg_cancel_left]
  refine AddEquiv.ext fun w ↦ ?_
  have hw := hleft ((gyr x y).symm w)
  rw [AddEquiv.apply_symm_apply] at hw
  exact hw.symm

/-- Dual right cancellation law: `(x + gyr x y (-y)) + y = x`. -/
@[grind =]
theorem add_gyr_neg_add_cancel_right (x y : G) : (x + gyr x y (-y)) + y = x := by
  have hinv : gyr x (gyr x y (-y)) (-(gyr x y (-y))) = y := by
    calc gyr x (gyr x y (-y)) (-(gyr x y (-y)))
        = (gyr x y).symm (-(gyr x y (-y))) := by rw [← gyr_symm_eq]
      _ = (gyr x y).symm (gyr x y y) := by rw [← gyr_map_neg, neg_neg]
      _ = y := AddEquiv.symm_apply_apply (gyr x y) y
  calc (x + gyr x y (-y)) + y
      = (x + gyr x y (-y)) + gyr x (gyr x y (-y)) (-(gyr x y (-y))) := by rw [hinv]
    _ = x + (gyr x y (-y) + -(gyr x y (-y))) := (add_assoc_gyr _ _ _).symm
    _ = x := by rw [add_neg_cancel, add_zero]

/-- Uniqueness of the left additive identity: if `x + y = y`, then `x = 0`. -/
theorem eq_zero_of_add_left {x y : G} (h : x + y = y) : x = 0 :=
  add_right_cancel (z := y) <| by rw [h, zero_add]

/-- Uniqueness of the right additive identity: if `x + y = x`, then `y = 0`. -/
theorem eq_zero_of_add_right {x y : G} (h : x + y = x) : y = 0 :=
  add_left_cancel (x := x) <| by rw [h, add_zero]

/-- An additive gyrogroup has associative addition if and only if every gyration is the identity
automorphism. -/
theorem isAddGroup_iff_forall_gyr_eq_refl :
    (∀ x y z : G, (x + y) + z = x + (y + z)) ↔ ∀ x y : G, gyr x y = AddEquiv.refl G := by
  constructor
  · intro hassoc x y
    refine AddEquiv.ext fun z ↦ add_left_cancel (x := x + y) ?_
    rw [← add_assoc_gyr, ← hassoc, AddEquiv.refl_apply]
  · intro hgyr x y z
    rw [eq_comm, add_assoc_gyr, hgyr x y, AddEquiv.refl_apply]

/-- An associative additive gyrogroup carries a canonical `AddGroup` structure sharing
`AddZeroClass` and `Neg`. -/
@[expose, instance_reducible]
def addGroupOfAddAssoc (h : ∀ x y z : G, (x + y) + z = x + (y + z)) : AddGroup G where
  add_assoc := h
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel

end Basic

end AddGyrogroup

/-! ### Canonical Non-Associative Witness: the Complex Möbius Disk -/

/-- The open complex unit disk `{z : ℂ | ‖z‖ < 1}` equipped with Möbius addition
`(z + w) / (1 + \bar{z} w)` and Thomas gyration `((1 + z \bar{w}) / (1 + \bar{z} w)) * u`,
forming a canonical nontrivial non-associative additive gyrogroup. -/
@[ext]
structure MobiusDisk where
  /-- Underlying complex coordinate in the open unit disk. -/
  val : ℂ
  /-- Strict unit-disk norm bound `‖val‖ < 1`. -/
  norm_lt_one : ‖val‖ < 1

namespace MobiusDisk

private lemma one_add_mul_ne_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : 1 + a * b ≠ 0 := by
  intro h
  have hab : a * b = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖a * b‖ = 1 := by rw [hab, norm_neg, norm_one]
  rw [norm_mul] at hnorm
  have hlt : ‖a‖ * ‖b‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  exact hlt.ne hnorm

private lemma one_add_conj_mul_ne_zero (z w : MobiusDisk) :
    1 + starRingEnd ℂ z.val * w.val ≠ 0 :=
  one_add_mul_ne_zero (by simpa only [Complex.norm_conj] using z.norm_lt_one) w.norm_lt_one

private lemma one_add_mul_conj_ne_zero (z w : MobiusDisk) :
    1 + z.val * starRingEnd ℂ w.val ≠ 0 :=
  one_add_mul_ne_zero z.norm_lt_one (by simpa only [Complex.norm_conj] using w.norm_lt_one)

/-- Closure of the open unit disk under Möbius addition `(z + w) / (1 + \bar{z} w)`. -/
theorem norm_add_lt_one (z w : MobiusDisk) :
    ‖(z.val + w.val) / (1 + starRingEnd ℂ z.val * w.val)‖ < 1 := by
  have hden_ne : 1 + starRingEnd ℂ z.val * w.val ≠ 0 := one_add_conj_mul_ne_zero z w
  have hden_pos : 0 < Complex.normSq (1 + starRingEnd ℂ z.val * w.val) :=
    Complex.normSq_pos.mpr hden_ne
  have hz_sq : Complex.normSq z.val < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.val, z.norm_lt_one]
  have hw_sq : Complex.normSq w.val < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w.val, w.norm_lt_one]
  have hdiff_c :
      ((Complex.normSq (1 + starRingEnd ℂ z.val * w.val) -
          Complex.normSq (z.val + w.val) : ℝ) : ℂ) =
        (((1 - Complex.normSq z.val) * (1 - Complex.normSq w.val) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_add, map_one, map_mul, Complex.conj_conj]
    ring
  have hdiff :
      Complex.normSq (1 + starRingEnd ℂ z.val * w.val) - Complex.normSq (z.val + w.val) =
        (1 - Complex.normSq z.val) * (1 - Complex.normSq w.val) :=
    Complex.ofReal_inj.mp hdiff_c
  have hlt : Complex.normSq (z.val + w.val) < Complex.normSq (1 + starRingEnd ℂ z.val * w.val) :=
    sub_pos.mp <| by rw [hdiff]; exact mul_pos (sub_pos.mpr hz_sq) (sub_pos.mpr hw_sq)
  have hnormSq_lt :
      Complex.normSq ((z.val + w.val) / (1 + starRingEnd ℂ z.val * w.val)) < 1 := by
    rw [Complex.normSq_div]
    exact (div_lt_one hden_pos).mpr hlt
  rw [Complex.normSq_eq_norm_sq] at hnormSq_lt
  nlinarith [norm_nonneg ((z.val + w.val) / (1 + starRingEnd ℂ z.val * w.val))]

/-- Closure of the open unit disk under multiplication by the Thomas gyration phase. -/
theorem norm_gyr_mul_lt_one (z w u : MobiusDisk) :
    ‖((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) * u.val‖ < 1 := by
  have hden_ne : 1 + starRingEnd ℂ z.val * w.val ≠ 0 := one_add_conj_mul_ne_zero z w
  have hconj :
      1 + z.val * starRingEnd ℂ w.val = starRingEnd ℂ (1 + starRingEnd ℂ z.val * w.val) := by
    simp only [map_add, map_one, map_mul, Complex.conj_conj]
  have hnorm_num : ‖1 + z.val * starRingEnd ℂ w.val‖ = ‖1 + starRingEnd ℂ z.val * w.val‖ := by
    rw [hconj, Complex.norm_conj]
  have hdiv :
      ‖(1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)‖ = 1 := by
    rw [Complex.norm_div, hnorm_num, div_self (norm_ne_zero_iff.mpr hden_ne)]
  rw [norm_mul, hdiv, one_mul]
  exact u.norm_lt_one

/-- Additive zero element `0` in `MobiusDisk`. -/
instance instZero : Zero MobiusDisk where
  zero := ⟨0, by norm_num⟩

/-- Additive negation `-z` in `MobiusDisk`. -/
instance instNeg : Neg MobiusDisk where
  neg z := ⟨-z.val, by simpa only [norm_neg] using z.norm_lt_one⟩

/-- Möbius addition `z + w = (z + w) / (1 + \bar{z} w)` on `MobiusDisk`. -/
noncomputable instance instAdd : Add MobiusDisk where
  add z w := ⟨(z.val + w.val) / (1 + starRingEnd ℂ z.val * w.val), norm_add_lt_one z w⟩

/-- Underlying complex coordinate of `0` in `MobiusDisk`. -/
@[simp, grind =]
theorem val_zero : (0 : MobiusDisk).val = 0 :=
  rfl

/-- Underlying complex coordinate of `-z` in `MobiusDisk`. -/
@[simp, grind =]
theorem val_neg (z : MobiusDisk) : (-z).val = -z.val :=
  rfl

/-- Underlying complex coordinate of `z + w` in `MobiusDisk`. -/
@[simp, grind =]
theorem val_add (z w : MobiusDisk) :
    (z + w).val = (z.val + w.val) / (1 + starRingEnd ℂ z.val * w.val) :=
  rfl

/-- Additive identity laws (`AddZeroClass`) on `MobiusDisk` with Möbius addition. -/
noncomputable instance instAddZeroClass : AddZeroClass MobiusDisk where
  zero_add z := MobiusDisk.ext <| by
    simp only [val_add, val_zero, zero_add, map_zero, zero_mul, add_zero, div_one]
  add_zero z := MobiusDisk.ext <| by
    simp only [val_add, val_zero, add_zero, mul_zero, div_one]

/-- Thomas gyration automorphism `gyrEquiv z w : MobiusDisk ≃+ MobiusDisk` on the unit disk. -/
@[expose]
noncomputable def gyrEquiv (z w : MobiusDisk) : MobiusDisk ≃+ MobiusDisk where
  toFun u :=
    ⟨((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) * u.val,
      norm_gyr_mul_lt_one z w u⟩
  invFun u :=
    ⟨((1 + w.val * starRingEnd ℂ z.val) / (1 + starRingEnd ℂ w.val * z.val)) * u.val,
      norm_gyr_mul_lt_one w z u⟩
  left_inv u := by
    apply MobiusDisk.ext
    have h1 := one_add_conj_mul_ne_zero z w
    have h2 := one_add_conj_mul_ne_zero w z
    dsimp only
    rw [← mul_assoc, div_mul_div_comm]
    have hnum :
        (1 + w.val * starRingEnd ℂ z.val) * (1 + z.val * starRingEnd ℂ w.val) =
          (1 + starRingEnd ℂ w.val * z.val) * (1 + starRingEnd ℂ z.val * w.val) := by
      ring
    rw [hnum, div_self (mul_ne_zero h2 h1), one_mul]
  right_inv u := by
    apply MobiusDisk.ext
    have h1 := one_add_conj_mul_ne_zero z w
    have h2 := one_add_conj_mul_ne_zero w z
    dsimp only
    rw [← mul_assoc, div_mul_div_comm]
    have hnum :
        (1 + z.val * starRingEnd ℂ w.val) * (1 + w.val * starRingEnd ℂ z.val) =
          (1 + starRingEnd ℂ z.val * w.val) * (1 + starRingEnd ℂ w.val * z.val) := by
      ring
    rw [hnum, div_self (mul_ne_zero h1 h2), one_mul]
  map_add' u v := by
    apply MobiusDisk.ext
    have hzw := one_add_conj_mul_ne_zero z w
    have hzw' := one_add_mul_conj_ne_zero z w
    have huv := one_add_conj_mul_ne_zero u v
    have hrot :
        starRingEnd ℂ ((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) =
          (1 + starRingEnd ℂ z.val * w.val) / (1 + z.val * starRingEnd ℂ w.val) := by
      simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_conj]
    have hden_eq :
        1 +
            starRingEnd ℂ
                (((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) *
                  u.val) *
              (((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) *
                v.val) =
          1 + starRingEnd ℂ u.val * v.val := by
      rw [map_mul, hrot]
      field_simp [hzw, hzw']
    simp only [val_add]
    rw [hden_eq, ← mul_add, mul_div_assoc']

private lemma gyrEquiv_val (z w u : MobiusDisk) :
    (gyrEquiv z w u).val =
      ((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) * u.val :=
  rfl

/-- Additive gyrogroup structure on `MobiusDisk` with Möbius addition and Thomas gyration. -/
noncomputable instance instAddGyrogroup : AddGyrogroup MobiusDisk where
  gyr := gyrEquiv
  neg_add_cancel z := MobiusDisk.ext <| by
    simp only [val_add, val_neg, neg_add_cancel, zero_div, val_zero]
  add_neg_cancel z := MobiusDisk.ext <| by
    simp only [val_add, val_neg, add_neg_cancel, zero_div, val_zero]
  add_assoc_gyr x y z := by
    apply MobiusDisk.ext
    have hxy : 1 + starRingEnd ℂ x.val * y.val ≠ 0 := one_add_conj_mul_ne_zero x y
    have hxy' : 1 + x.val * starRingEnd ℂ y.val ≠ 0 := one_add_mul_conj_ne_zero x y
    have hyz : 1 + starRingEnd ℂ y.val * z.val ≠ 0 := one_add_conj_mul_ne_zero y z
    have hprod :
        starRingEnd ℂ (x + y).val * (gyrEquiv x y z).val =
          ((starRingEnd ℂ x.val + starRingEnd ℂ y.val) /
            (1 + starRingEnd ℂ x.val * y.val)) * z.val := by
      simp only [val_add, gyrEquiv_val, map_div₀, map_add, map_one, map_mul, Complex.conj_conj]
      rw [← mul_assoc, div_mul_div_cancel₀ hxy']
    have hlhs_num :
        (x.val + (y + z).val) * (1 + starRingEnd ℂ y.val * z.val) =
          x.val + y.val + z.val + x.val * starRingEnd ℂ y.val * z.val := by
      rw [val_add, add_mul, div_mul_cancel₀ _ hyz]
      ring
    have hlhs_den :
        (1 + starRingEnd ℂ x.val * (y + z).val) * (1 + starRingEnd ℂ y.val * z.val) =
          1 + starRingEnd ℂ x.val * y.val + starRingEnd ℂ x.val * z.val +
            starRingEnd ℂ y.val * z.val := by
      rw [val_add, add_mul, mul_assoc, div_mul_cancel₀ _ hyz]
      ring
    have hrhs_num :
        ((x + y).val + (gyrEquiv x y z).val) * (1 + starRingEnd ℂ x.val * y.val) =
          x.val + y.val + z.val + x.val * starRingEnd ℂ y.val * z.val := by
      rw [val_add, gyrEquiv_val, add_mul, div_mul_cancel₀ _ hxy, mul_assoc, mul_comm z.val,
        ← mul_assoc, div_mul_cancel₀ _ hxy]
      ring
    have hrhs_den :
        (1 + starRingEnd ℂ (x + y).val * (gyrEquiv x y z).val) *
            (1 + starRingEnd ℂ x.val * y.val) =
          1 + starRingEnd ℂ x.val * y.val + starRingEnd ℂ x.val * z.val +
            starRingEnd ℂ y.val * z.val := by
      rw [hprod, add_mul, mul_assoc, mul_comm z.val, ← mul_assoc, div_mul_cancel₀ _ hxy]
      ring
    change (x + (y + z)).val = ((x + y) + gyrEquiv x y z).val
    calc (x + (y + z)).val
        = (x.val + (y + z).val) / (1 + starRingEnd ℂ x.val * (y + z).val) := val_add _ _
      _ = ((x.val + (y + z).val) * (1 + starRingEnd ℂ y.val * z.val)) /
            ((1 + starRingEnd ℂ x.val * (y + z).val) * (1 + starRingEnd ℂ y.val * z.val)) :=
          (mul_div_mul_right _ _ hyz).symm
      _ = (x.val + y.val + z.val + x.val * starRingEnd ℂ y.val * z.val) /
            (1 + starRingEnd ℂ x.val * y.val + starRingEnd ℂ x.val * z.val +
              starRingEnd ℂ y.val * z.val) := by rw [hlhs_num, hlhs_den]
      _ = (((x + y).val + (gyrEquiv x y z).val) * (1 + starRingEnd ℂ x.val * y.val)) /
            ((1 + starRingEnd ℂ (x + y).val * (gyrEquiv x y z).val) *
              (1 + starRingEnd ℂ x.val * y.val)) := by rw [hrhs_num, hrhs_den]
      _ = ((x + y).val + (gyrEquiv x y z).val) /
            (1 + starRingEnd ℂ (x + y).val * (gyrEquiv x y z).val) :=
          mul_div_mul_right _ _ hxy
      _ = ((x + y) + gyrEquiv x y z).val := (val_add _ _).symm
  gyr_add_left x y := by
    apply AddEquiv.ext
    intro u
    apply MobiusDisk.ext
    have hxy : 1 + starRingEnd ℂ x.val * y.val ≠ 0 := one_add_conj_mul_ne_zero x y
    have hxy' : 1 + x.val * starRingEnd ℂ y.val ≠ 0 := one_add_mul_conj_ne_zero x y
    have hadd_y : 1 + starRingEnd ℂ (x + y).val * y.val ≠ 0 :=
      one_add_conj_mul_ne_zero (x + y) y
    change (gyrEquiv (x + y) y u).val = (gyrEquiv x y u).val
    rw [gyrEquiv_val, gyrEquiv_val]
    congr 1
    rw [div_eq_div_iff hadd_y hxy]
    have hlhs :
        (1 + (x + y).val * starRingEnd ℂ y.val) * (1 + starRingEnd ℂ x.val * y.val) =
          (1 + starRingEnd ℂ x.val * y.val) + (x.val + y.val) * starRingEnd ℂ y.val := by
      rw [val_add, add_mul, one_mul, mul_assoc, mul_comm (starRingEnd ℂ y.val), ← mul_assoc,
        div_mul_cancel₀ _ hxy]
    have hrhs :
        (1 + x.val * starRingEnd ℂ y.val) * (1 + starRingEnd ℂ (x + y).val * y.val) =
          (1 + x.val * starRingEnd ℂ y.val) +
            (starRingEnd ℂ x.val + starRingEnd ℂ y.val) * y.val := by
      rw [val_add]
      simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_conj]
      rw [mul_add, mul_one, mul_comm (1 + x.val * starRingEnd ℂ y.val) (_ * y.val), mul_assoc,
        mul_comm y.val, ← mul_assoc, div_mul_cancel₀ _ hxy']
    rw [hlhs, hrhs]
    ring

/-- Underlying complex coordinate of `AddGyrogroup.gyr z w u` in `MobiusDisk`. -/
@[simp, grind =]
theorem val_gyr (z w u : MobiusDisk) :
    (AddGyrogroup.gyr z w u).val =
      ((1 + z.val * starRingEnd ℂ w.val) / (1 + starRingEnd ℂ z.val * w.val)) * u.val :=
  rfl

/-- Underlying complex coordinate of `(AddGyrogroup.gyr z w).symm u` in `MobiusDisk`. -/
@[simp, grind =]
theorem val_gyr_symm (z w u : MobiusDisk) :
    ((AddGyrogroup.gyr z w).symm u).val =
      ((1 + w.val * starRingEnd ℂ z.val) / (1 + starRingEnd ℂ w.val * z.val)) * u.val :=
  rfl

/-- `MobiusDisk` is nontrivial (contains distinct elements `0` and `1 / 2`). -/
instance instNontrivial : Nontrivial MobiusDisk :=
  ⟨⟨0, ⟨(1 : ℂ) / 2, by norm_num⟩, fun h ↦ by
    have hv := congrArg MobiusDisk.val h
    norm_num at hv⟩⟩

/-- `MobiusDisk` is not associative under Möbius addition, witnessing that gyrogroups strictly
generalize groups. -/
theorem not_add_assoc_mobiusDisk :
    ∃ x y z : MobiusDisk, (x + y) + z ≠ x + (y + z) := by
  let x : MobiusDisk := ⟨(1 : ℂ) / 2, by norm_num⟩
  let y : MobiusDisk := ⟨Complex.I / 2, by norm_num⟩
  let z : MobiusDisk := ⟨(1 : ℂ) / 2, by norm_num⟩
  refine ⟨x, y, z, fun hassoc ↦ ?_⟩
  have hgyr : AddGyrogroup.gyr x y z = z :=
    AddGyrogroup.add_left_cancel (x := x + y) <| by
      rw [← AddGyrogroup.add_assoc_gyr, hassoc]
  have hval := congrArg MobiusDisk.val hgyr
  rw [val_gyr] at hval
  have hden : 1 + starRingEnd ℂ x.val * y.val ≠ 0 := one_add_conj_mul_ne_zero x y
  have hz_ne : z.val ≠ 0 := by dsimp only [z]; norm_num
  have hfac : (1 + x.val * starRingEnd ℂ y.val) / (1 + starRingEnd ℂ x.val * y.val) = 1 :=
    mul_right_cancel₀ hz_ne (by simpa only [one_mul] using hval)
  have hnum : 1 + x.val * starRingEnd ℂ y.val = 1 + starRingEnd ℂ x.val * y.val :=
    (div_eq_one_iff_eq hden).mp hfac
  dsimp only [x, y] at hnum
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I] at hnum
  have him := congrArg Complex.im hnum
  norm_num at him

/-- Not every gyration on `MobiusDisk` is the identity automorphism. -/
theorem not_forall_gyr_eq_refl :
    ¬ ∀ x y : MobiusDisk, AddGyrogroup.gyr x y = AddEquiv.refl MobiusDisk := by
  intro h
  obtain ⟨x, y, z, hne⟩ := not_add_assoc_mobiusDisk
  exact hne ((AddGyrogroup.isAddGroup_iff_forall_gyr_eq_refl.mpr h) x y z)

end MobiusDisk

end PaperLib
