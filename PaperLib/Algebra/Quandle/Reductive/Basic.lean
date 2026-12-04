module

public import PaperLib.Algebra.Quandle.HomQuandle

import Mathlib.Tactic.Group

/-!
# Iterated Rack Actions, Power Quandles, and $2$-Reductive Quandles

Building on `PaperLib.Algebra.Quandle.Basic`, `PaperLib.Algebra.Quandle.Constructions`,
`PaperLib.Algebra.Quandle.Composition`, and `PaperLib.Algebra.Quandle.HomQuandle`, this
module develops integer-iterated rack actions `PaperLib.Rack.powAct`, the $n$-th power rack and
quandle constructions `PaperLib.Quandle.Power Q n`, functoriality and distinguished exponent
isomorphisms ($n = 0, 1, -1$), inner-automorphism subgroup containment
$\mathrm{Inn}(Q^{[n]}) \le \mathrm{Inn}(Q)$ inside $\mathrm{Sym}(Q)$, and the theory of
$2$-reductive racks and quandles (`PaperLib.Rack.IsTwoReductive`) under standard Lean axioms.

In the left-action convention, a rack $R$ is $2$-reductive when
$(z \triangleright y) \triangleright x = (u \triangleright y) \triangleright x$ for all
$x, y, z, u \in R$ (corresponding to $x * (y * z) = x * (y * u)$ under
$a * b := b \triangleright a$). We prove the equivalence between $2$-reductivity, single-step
absorption $(z \triangleright y) \triangleright x = y \triangleright x$, pairwise commutativity of
elementary inner automorphisms $L_x \circ L_y = L_y \circ L_x$, and commutativity of the inner
automorphism subgroup $\mathrm{Inn}(Q)$; deduce mediality and closure under power quandles,
products, and quotients; and separate $2$-reductive quandles from trivial and medial quandles via
`Dihedral 4` and `Dihedral 3`.

## Main definitions

- `PaperLib.Rack.powAct`: integer-iterated left rack action $x \triangleright^n y = L_x^n(y)$.
- `PaperLib.Quandle.Power`, `PaperLib.Quandle.Power.equiv`, `PaperLib.Quandle.Power.instRack`,
  `PaperLib.Quandle.Power.instQuandle`, `PaperLib.Quandle.Power.map`,
  `PaperLib.Quandle.Power.mapEquiv`: the $n$-th power rack and quandle wrapper and functoriality.
- `PaperLib.Quandle.powerZeroEquivTrivial`, `PaperLib.Quandle.powerOneEquiv`,
  `PaperLib.Quandle.powerNegOneEquivOpposite`, `PaperLib.Quandle.powerMulEquiv`: canonical power
  isomorphisms at exponents $0, 1, -1$ and nested power composition.
- `PaperLib.Rack.IsTwoReductive`: $2$-reductive rack and quandle predicate.

## Main results

- `PaperLib.Rack.powAct_add`, `PaperLib.Rack.powAct_mul`, `PaperLib.Rack.powAct_neg`,
  `PaperLib.Rack.powAct_eq_iterate`, `PaperLib.Rack.powAct_self_eq`,
  `PaperLib.Rack.act_powAct_comm`, `PaperLib.Rack.powAct_self_distrib`,
  `PaperLib.ShelfHom.map_powAct`: exponent laws, conjugation-based self-distributivity, and
  preservation by shelf homomorphisms.
- `PaperLib.Rack.innerAutSubgroup_power_le`,
  `PaperLib.Quandle.innerAut_power_mem_innerAutSubgroup`,
  `PaperLib.Rack.isMulCommutative_innerAutSubgroup_power`: inner automorphism subgroup inclusion
  and commutativity inheritance for power racks.
- `PaperLib.Quandle.isTwoReductive_iff_act_act_eq`,
  `PaperLib.Quandle.isTwoReductive_iff_comm_innerAut`,
  `PaperLib.Quandle.isTwoReductive_iff_isMulCommutative_innerAutSubgroup`,
  `PaperLib.Quandle.IsTwoReductive.isAbelian`, `PaperLib.Quandle.IsTwoReductive.medial`,
  `PaperLib.Quandle.IsTwoReductive.powAct_act_eq`, `PaperLib.Quandle.IsTwoReductive.power`,
  `PaperLib.Quandle.exists_nontrivial_isTwoReductive_and_not`: inner-automorphism characterizations
  of $2$-reductive quandles, mediality, power stability, and `Dihedral 4` / `Dihedral 3` witnesses.

## References

- D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra **23**
  (1982), no. 1, 37–65, `doi:10.1016/0022-4049(82)90077-9`.
- S. V. Matveev, *Distributive groupoids in knot theory*, Math. USSR-Sbornik **47** (1984),
  no. 1, 73–83, `doi:10.1070/sm1984v047n01abeh002630`.
- J. S. Carter, D. Jelsovsky, S. Kamada, L. Langford, and M. Saito, *Quandle cohomology and
  state-sum invariants of knotted curves and surfaces*, Trans. Amer. Math. Soc. **355** (2003),
  3947–3989, `doi:10.1090/s0002-9947-03-03046-0`.
- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics **192**, Birkhäuser
  Basel, 2000, `doi:10.1007/978-3-0348-8442-6`.
- P. M. Cohn, *Universal Algebra*, Mathematics and Its Applications **6**, Springer Netherlands,
  1981, `doi:10.1007/978-94-009-8399-1`.

## Tags

rack, quandle, power quandle, 2-reductive quandle, inner automorphism group
-/

public section

open scoped Quandles

namespace PaperLib

/-! ### Iterated Rack Actions -/

namespace Rack

open _root_.Rack

section PowAct

variable {R : Type*} [Rack R]

/-- The `n`-th integer-iterated left rack action of `x` on `y`, defined by applying the `n`-th
integer power of the left translation permutation `Rack.act' x` to `y`. -/
@[expose] def powAct (n : ℤ) (x y : R) : R := ((act' x) ^ n) y

/-- Definitional unfolding of `PaperLib.Rack.powAct`. -/
theorem powAct_def (n : ℤ) (x y : R) : powAct n x y = ((act' x) ^ n) y := rfl

/-- Evaluating `Rack.powAct` at exponent `0` is the identity `y`. -/
@[simp, grind =] theorem powAct_zero (x y : R) : powAct 0 x y = y := by
  simp [powAct]

/-- Evaluating `Rack.powAct` at exponent `1` recovers the forward rack action `x ◃ y`. -/
@[simp, grind =] theorem powAct_one (x y : R) : powAct 1 x y = x ◃ y := by
  simp [powAct]

/-- Evaluating `Rack.powAct` at exponent `-1` recovers the inverse rack action `x ◃⁻¹ y`. -/
@[simp, grind =] theorem powAct_neg_one (x y : R) : powAct (-1) x y = x ◃⁻¹ y := by
  simp [powAct]

/-- Additive exponent law for `Rack.powAct`:
`powAct (m + n) x y = powAct m x (powAct n x y)`. -/
theorem powAct_add (m n : ℤ) (x y : R) : powAct (m + n) x y = powAct m x (powAct n x y) := by
  simp only [powAct, zpow_add, Equiv.Perm.mul_apply]

/-- Multiplicative exponent law for `Rack.powAct`:
`powAct (m * n) x y = (((act' x) ^ m) ^ n) y`. -/
theorem powAct_mul (m n : ℤ) (x y : R) :
    powAct (m * n) x y = (((act' x) ^ m) ^ n) y := by
  simp only [powAct, zpow_mul]

/-- Negation law for `Rack.powAct`: `powAct (-n) x y = ((act' x) ^ n)⁻¹ y`. -/
theorem powAct_neg (n : ℤ) (x y : R) : powAct (-n) x y = ((act' x) ^ n)⁻¹ y := by
  simp only [powAct, zpow_neg]

/-- Cancellation `powAct (-n) x (powAct n x y) = y`. -/
@[simp, grind =] theorem powAct_neg_powAct (n : ℤ) (x y : R) :
    powAct (-n) x (powAct n x y) = y := by
  rw [← powAct_add, neg_add_cancel, powAct_zero]

/-- Cancellation `powAct n x (powAct (-n) x y) = y`. -/
@[simp, grind =] theorem powAct_powAct_neg (n : ℤ) (x y : R) :
    powAct n x (powAct (-n) x y) = y := by
  rw [← powAct_add, add_neg_cancel, powAct_zero]

/-- For a natural exponent `n : ℕ`, `Rack.powAct (n : ℤ) x y` equals the `n`-fold iterate
`(x ◃ ·)^[n] y`. -/
theorem powAct_eq_iterate (n : ℕ) (x y : R) : powAct (n : ℤ) x y = (x ◃ ·)^[n] y := by
  simp only [powAct, zpow_natCast, Equiv.Perm.coe_pow]
  rfl

/-- Stepping law `powAct (n + 1) x y = x ◃ powAct n x y`. -/
theorem powAct_add_one (n : ℤ) (x y : R) : powAct (n + 1) x y = x ◃ powAct n x y := by
  rw [add_comm, powAct_add, powAct_one]

/-- Stepping law `powAct (1 + n) x y = x ◃ powAct n x y`. -/
theorem powAct_one_add (n : ℤ) (x y : R) : powAct (1 + n) x y = x ◃ powAct n x y := by
  rw [powAct_add, powAct_one]

/-- Forward left translation commutes with every iterated action `powAct n x`. -/
theorem act_powAct_comm (n : ℤ) (x y : R) : x ◃ powAct n x y = powAct n x (x ◃ y) := by
  rw [← powAct_one_add, add_comm, powAct_add, powAct_one]

/-- Iterated actions with the same actor commute:
`powAct m x (powAct n x y) = powAct n x (powAct m x y)`. -/
theorem powAct_comm (m n : ℤ) (x y : R) :
    powAct m x (powAct n x y) = powAct n x (powAct m x y) := by
  rw [← powAct_add, add_comm, powAct_add]

/-- Every elementary inner automorphism raised to an integer power acts via `Rack.powAct`. -/
theorem innerAut_zpow_apply (n : ℤ) (x y : R) :
    (innerAut x ^ n) y = powAct n x y := by
  induction n using Int.induction_on generalizing y with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ShelfEquiv.mul_apply, ih, innerAut_apply, ← powAct_one, ← powAct_add]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ShelfEquiv.mul_apply, ih, innerAut_inv_apply,
      ← powAct_neg_one, ← powAct_add]

/-- Conjugation formula for `Rack.act' (powAct m x y)` in `Equiv.Perm R`. -/
theorem act'_powAct (m : ℤ) (x y : R) :
    act' (powAct m x y) = (act' x) ^ m * act' y * ((act' x) ^ m)⁻¹ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, powAct_add, powAct_one, ad_conj, ih, add_comm, zpow_add_one]
    simp only [mul_assoc, mul_inv_rev]
    rw [← mul_assoc (act' y), ← mul_assoc (act' x)]
    group
  | pred k ih =>
    have hinv : act' (x ◃⁻¹ powAct (-k) x y) = (act' x)⁻¹ * act' (powAct (-k) x y) * act' x := by
      have hconj := ad_conj x (x ◃⁻¹ powAct (-k) x y)
      rw [act_invAct_eq] at hconj
      calc act' (x ◃⁻¹ powAct (-k) x y)
          = (act' x)⁻¹ * (act' x * act' (x ◃⁻¹ powAct (-k) x y) * (act' x)⁻¹) * act' x := by
            group
        _ = (act' x)⁻¹ * act' (powAct (-k) x y) * act' x := by rw [← hconj]
    rw [sub_eq_add_neg, add_comm, powAct_add, powAct_neg_one, hinv, ih, add_comm (-1 : ℤ),
      zpow_add, zpow_neg_one]
    group

/-- Mutual self-distributivity of iterated rack actions:
`powAct m x (powAct n y z) = powAct n (powAct m x y) (powAct m x z)`. -/
theorem powAct_self_distrib (m n : ℤ) (x y z : R) :
    powAct m x (powAct n y z) = powAct n (powAct m x y) (powAct m x z) := by
  have hconj : act' (powAct m x y) ^ n = (act' x) ^ m * act' y ^ n * ((act' x) ^ m)⁻¹ := by
    rw [act'_powAct, conj_zpow]
  have hmul : act' (powAct m x y) ^ n * (act' x) ^ m = (act' x) ^ m * act' y ^ n := by
    rw [hconj]; group
  simpa only [powAct, Equiv.Perm.mul_apply] using (Equiv.Perm.congr_fun hmul z).symm

end PowAct

section QuandlePowAct

variable {Q : Type*} [Quandle Q]

/-- Every quandle element is fixed by all integer-iterated self-actions `Rack.powAct n x x = x`. -/
@[simp, grind =] theorem powAct_self_eq (n : ℤ) (x : Q) : powAct n x x = x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm, powAct_add, powAct_one, ih, Quandle.fix]
  | pred k ih => rw [sub_eq_add_neg, add_comm, powAct_add, powAct_neg_one, ih, Quandle.fix_inv]

end QuandlePowAct

end Rack

namespace ShelfHom

/-- Every shelf homomorphism between racks automatically preserves `Rack.powAct` for all
integer exponents `n : ℤ`. -/
@[simp, grind =] theorem map_powAct {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (f : R₁ →◃ R₂) (n : ℤ) (x y : R₁) : f (Rack.powAct n x y) = Rack.powAct n (f x) (f y) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm, Rack.powAct_add, Rack.powAct_one, f.map_act, ih,
      ← Rack.powAct_one_add, add_comm]
  | pred k ih => rw [sub_eq_add_neg, add_comm, Rack.powAct_add, Rack.powAct_neg_one,
      f.map_invAct, ih, ← Rack.powAct_neg_one, ← Rack.powAct_add, add_comm (-1 : ℤ)]

end ShelfHom

/-! ### Power Racks and Power Quandles -/

namespace Quandle

open _root_.Quandle

/-- Type wrapper equipping a rack or quandle `Q` with the `n`-th iterated power operation
`x ◃ y = PaperLib.Rack.powAct n x y` for `n : ℤ`. -/
@[ext] structure Power (Q : Type*) (n : ℤ) where
  /-- Wraps an element of `Q` into `PaperLib.Quandle.Power Q n`. -/
  ofVal ::
  /-- Extracts the underlying element of `Q`. -/
  val : Q

namespace Power

section Carrier

variable {Q : Type*} {n : ℤ}

/-- Extracting `.val` after `PaperLib.Quandle.Power.ofVal` recovers `q`. -/
@[simp] theorem val_ofVal (q : Q) : (ofVal q : Power Q n).val = q := rfl

/-- Wrapping `x.val` via `PaperLib.Quandle.Power.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Power Q n) : ofVal x.val = x := rfl

variable (Q n) in
/-- Canonical bijection between `PaperLib.Quandle.Power Q n` and `Q`. -/
@[expose] def equiv : Power Q n ≃ Q := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.Quandle.Power.equiv Q n`. -/
@[simp, grind =] theorem equiv_apply (x : Power Q n) : equiv Q n x = x.val := rfl

/-- Evaluation of `(PaperLib.Quandle.Power.equiv Q n).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (q : Q) : (equiv Q n).symm q = ofVal q := rfl

/-- `PaperLib.Quandle.Power Q n` is nonempty whenever `Q` is nonempty. -/
instance instNonempty [h : Nonempty Q] : Nonempty (Power Q n) := h.map ofVal

/-- `PaperLib.Quandle.Power Q n` is inhabited whenever `Q` is inhabited. -/
instance instInhabited [Inhabited Q] : Inhabited (Power Q n) := ⟨ofVal default⟩

/-- `PaperLib.Quandle.Power Q n` is a subsingleton whenever `Q` is a subsingleton. -/
instance instSubsingleton [Subsingleton Q] : Subsingleton (Power Q n) :=
  (equiv Q n).injective.subsingleton

/-- `PaperLib.Quandle.Power Q n` is nontrivial whenever `Q` is nontrivial. -/
instance instNontrivial [Nontrivial Q] : Nontrivial (Power Q n) :=
  (equiv Q n).symm.injective.nontrivial

/-- `PaperLib.Quandle.Power Q n` is finite whenever `Q` is finite. -/
instance instFinite [Finite Q] : Finite (Power Q n) := Finite.of_equiv Q (equiv Q n).symm

/-- `PaperLib.Quandle.Power Q n` carries a canonical `Fintype` structure whenever `Q` does. -/
instance instFintype [Fintype Q] : Fintype (Power Q n) := Fintype.ofEquiv Q (equiv Q n).symm

/-- `PaperLib.Quandle.Power Q n` inherits decidable equality from `Q`. -/
instance instDecidableEq [DecidableEq Q] : DecidableEq (Power Q n) := (equiv Q n).decidableEq

end Carrier

section Rack

variable {R R₁ R₂ R₃ : Type*} [Rack R] [Rack R₁] [Rack R₂] [Rack R₃]

/-- The `n`-th power rack structure on `PaperLib.Quandle.Power R n`, with forward action
`PaperLib.Rack.powAct n` and inverse action `PaperLib.Rack.powAct (-n)`. -/
instance instRack (n : ℤ) : Rack (Power R n) where
  act x y := ofVal (Rack.powAct n x.val y.val)
  invAct x y := ofVal (Rack.powAct (-n) x.val y.val)
  self_distrib := Power.ext (Rack.powAct_self_distrib n n _ _ _)
  left_inv _ _ := Power.ext (Rack.powAct_neg_powAct n _ _)
  right_inv _ _ := Power.ext (Rack.powAct_powAct_neg n _ _)

/-- Forward operation on `Quandle.Power R n`: `Rack.powAct n x.val y.val`. -/
@[simp, grind =] theorem act_eq {n : ℤ} (x y : Power R n) :
    x ◃ y = ofVal (Rack.powAct n x.val y.val) := rfl

/-- Inverse operation on `Quandle.Power R n`: `Rack.powAct (-n) x.val y.val`. -/
@[simp, grind =] theorem invAct_eq {n : ℤ} (x y : Power R n) :
    x ◃⁻¹ y = ofVal (Rack.powAct (-n) x.val y.val) := rfl

/-- Functorial action of `Quandle.Power` on shelf homomorphisms `f : R₁ →◃ R₂`. -/
def map (n : ℤ) (f : R₁ →◃ R₂) : Power R₁ n →◃ Power R₂ n where
  toFun x := ofVal (f x.val)
  map_act' {x y} := by ext; simp

/-- Evaluation of `Quandle.Power.map n f`. -/
@[simp, grind =] theorem map_apply (n : ℤ) (f : R₁ →◃ R₂) (x : Power R₁ n) :
    map n f x = ofVal (f x.val) := by rfl

/-- `Quandle.Power.map n` sends `ShelfHom.id R₁` to `ShelfHom.id (Power R₁ n)`. -/
@[simp] theorem map_id (n : ℤ) :
    map n (ShelfHom.id R₁) = ShelfHom.id (Power R₁ n) := by ext x; rfl

/-- Functoriality of `Quandle.Power.map n` under composition. -/
theorem map_comp (n : ℤ) (g : R₂ →◃ R₃) (f : R₁ →◃ R₂) :
    map n (g.comp f) = (map n g).comp (map n f) := by ext x; rfl

/-- Every rack isomorphism `e : R₁ ≃◃ R₂` induces a rack isomorphism
`Power R₁ n ≃◃ Power R₂ n`. -/
def mapEquiv (n : ℤ) (e : R₁ ≃◃ R₂) : Power R₁ n ≃◃ Power R₂ n :=
  { (equiv R₁ n).trans (e.toEquiv.trans (equiv R₂ n).symm) with
    map_act' := by
      intro x y
      ext
      exact ShelfHom.map_powAct e.toShelfHom n x.val y.val }

/-- Evaluation of `Quandle.Power.mapEquiv n e`. -/
@[simp, grind =] theorem mapEquiv_apply (n : ℤ) (e : R₁ ≃◃ R₂) (x : Power R₁ n) :
    mapEquiv n e x = ofVal (e x.val) := by rfl

/-- Evaluation of `(Quandle.Power.mapEquiv n e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (n : ℤ) (e : R₁ ≃◃ R₂) (y : Power R₂ n) :
    (mapEquiv n e).symm y = ofVal (e.symm y.val) := by rfl

/-- `Quandle.Power.mapEquiv n` preserves `ShelfEquiv.refl R₁`. -/
@[simp] theorem mapEquiv_refl (n : ℤ) :
    mapEquiv n (ShelfEquiv.refl R₁) = ShelfEquiv.refl (Power R₁ n) := by ext x; rfl

/-- Functoriality of `Quandle.Power.mapEquiv n` under equivalence composition. -/
theorem mapEquiv_trans (n : ℤ) (e₁ : R₁ ≃◃ R₂) (e₂ : R₂ ≃◃ R₃) :
    mapEquiv n (e₁.trans e₂) = (mapEquiv n e₁).trans (mapEquiv n e₂) := by ext x; rfl

end Rack

section Quandle

variable {Q : Type*} [Quandle Q]

/-- The `n`-th power quandle structure on `PaperLib.Quandle.Power Q n`. -/
instance instQuandle (n : ℤ) : Quandle (Power Q n) where
  fix {x} := Power.ext (Rack.powAct_self_eq n x.val)

end Quandle

end Power

/-- Canonical rack/quandle isomorphism `Power Q 0 ≃◃ Shelf.Trivial Q` at exponent `n = 0`. -/
def powerZeroEquivTrivial (Q : Type*) [Rack Q] : Power Q 0 ≃◃ Shelf.Trivial Q :=
  { (Power.equiv Q 0).trans (Shelf.Trivial.equiv Q).symm with
    map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.powerZeroEquivTrivial Q`. -/
@[simp, grind =] theorem powerZeroEquivTrivial_apply {Q : Type*} [Rack Q] (x : Power Q 0) :
    powerZeroEquivTrivial Q x = Shelf.Trivial.ofVal x.val := by rfl

/-- Evaluation of `(Quandle.powerZeroEquivTrivial Q).symm`. -/
@[simp, grind =] theorem powerZeroEquivTrivial_symm_apply {Q : Type*} [Rack Q]
    (y : Shelf.Trivial Q) : (powerZeroEquivTrivial Q).symm y = Power.ofVal y.val := by rfl

/-- Canonical rack/quandle isomorphism `Power Q 1 ≃◃ Q` at exponent `n = 1`. -/
def powerOneEquiv (Q : Type*) [Rack Q] : Power Q 1 ≃◃ Q :=
  { Power.equiv Q 1 with map_act' := by intro x y; simp }

/-- Evaluation of `Quandle.powerOneEquiv Q`. -/
@[simp, grind =] theorem powerOneEquiv_apply {Q : Type*} [Rack Q] (x : Power Q 1) :
    powerOneEquiv Q x = x.val := by rfl

/-- Evaluation of `(Quandle.powerOneEquiv Q).symm`. -/
@[simp, grind =] theorem powerOneEquiv_symm_apply {Q : Type*} [Rack Q] (y : Q) :
    (powerOneEquiv Q).symm y = Power.ofVal y := by rfl

/-- Canonical rack/quandle isomorphism `Power Q (-1) ≃◃ Qᵐᵒᵖ` at exponent `n = -1`. -/
def powerNegOneEquivOpposite (Q : Type*) [Rack Q] : Power Q (-1) ≃◃ Qᵐᵒᵖ where
  toFun x := MulOpposite.op x.val
  invFun y := Power.ofVal (MulOpposite.unop y)
  left_inv _ := rfl
  right_inv y := MulOpposite.rec' (fun _ ↦ rfl) y
  map_act' {x y} := by simp

/-- Evaluation of `Quandle.powerNegOneEquivOpposite Q`. -/
@[simp, grind =] theorem powerNegOneEquivOpposite_apply {Q : Type*} [Rack Q]
    (x : Power Q (-1)) : powerNegOneEquivOpposite Q x = MulOpposite.op x.val := by rfl

/-- Evaluation of `(Quandle.powerNegOneEquivOpposite Q).symm`. -/
@[simp, grind =] theorem powerNegOneEquivOpposite_symm_apply {Q : Type*} [Rack Q]
    (y : Qᵐᵒᵖ) : (powerNegOneEquivOpposite Q).symm y = Power.ofVal (MulOpposite.unop y) := by rfl

/-- Canonical nested power isomorphism `Power (Power R m) n ≃◃ Power R (m * n)`. -/
def powerMulEquiv (R : Type*) [Rack R] (m n : ℤ) : Power (Power R m) n ≃◃ Power R (m * n) where
  toFun x := Power.ofVal x.val.val
  invFun y := Power.ofVal (Power.ofVal y.val)
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' {x y} := by
    have hact (k : ℤ) (a b : Power R m) :
        (Rack.powAct k a b).val = Rack.powAct (m * k) a.val b.val := by
      have hconj :
          (Power.equiv R m).permCongrHom (ShelfEquiv.toPermHom (Power R m) (Rack.innerAut a)) =
            ShelfEquiv.toPermHom R (Rack.innerAut a.val ^ m) := by
        ext z
        simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Power.equiv_apply,
          Power.equiv_symm_apply, ShelfEquiv.toPermHom_apply, Rack.innerAut_apply,
          Power.act_eq, Rack.innerAut_zpow_apply]
      have hzpow := congrArg (· ^ k) hconj
      rw [← map_zpow, ← map_zpow, ← map_zpow] at hzpow
      have hev := Equiv.Perm.congr_fun hzpow b.val
      simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Power.equiv_apply,
        Power.equiv_symm_apply, ShelfEquiv.toPermHom_apply, Rack.innerAut_zpow_apply] at hev
      change (((Rack.act' a) ^ k) b).val = Rack.powAct (m * k) a.val b.val
      calc (((Rack.act' a) ^ k) b).val
          = (((ShelfEquiv.toPermHom (Power R m) (Rack.innerAut a)) ^ k) b).val := rfl
        _ = ((Rack.innerAut a.val ^ m) ^ k) b.val := hev
        _ = (Rack.innerAut a.val ^ (m * k)) b.val := by rw [← zpow_mul]
        _ = Rack.powAct (m * k) a.val b.val := Rack.innerAut_zpow_apply (m * k) a.val b.val
    exact Power.ext (hact n x.val y.val)

/-- Evaluation of `Quandle.powerMulEquiv R m n`. -/
@[simp, grind =] theorem powerMulEquiv_apply {R : Type*} [Rack R] (m n : ℤ)
    (x : Power (Power R m) n) : powerMulEquiv R m n x = Power.ofVal x.val.val := by rfl

/-- Evaluation of `(Quandle.powerMulEquiv R m n).symm`. -/
@[simp, grind =] theorem powerMulEquiv_symm_apply {R : Type*} [Rack R] (m n : ℤ)
    (y : Power R (m * n)) :
    (powerMulEquiv R m n).symm y = Power.ofVal (Power.ofVal y.val) := by rfl

/-- Every elementary inner automorphism of `Quandle.Power Q n`, transported along
`Power.equiv Q n`, equals `(Rack.innerAut x) ^ n` as a permutation of `Q`. -/
theorem permCongrHom_innerAut_power (Q : Type*) [Rack Q] (n : ℤ) (x : Q) :
    (Power.equiv Q n).permCongrHom.toMonoidHom
      (ShelfEquiv.toPermHom (Power Q n) (Rack.innerAut (Power.ofVal x))) =
      ShelfEquiv.toPermHom Q (Rack.innerAut x ^ n) := by
  ext y
  simp only [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
    Power.equiv_apply, Power.equiv_symm_apply, ShelfEquiv.toPermHom_apply, Rack.innerAut_apply,
    Power.act_eq, Rack.innerAut_zpow_apply]

/-- Under the faithful embedding into `Equiv.Perm Q` via `Power.equiv Q n`, the image of
`Rack.innerAut (Power.ofVal x)` lies in the image of `Rack.innerAutSubgroup Q`. -/
theorem innerAut_power_mem_innerAutSubgroup (Q : Type*) [Rack Q] (n : ℤ) (x : Q) :
    (Power.equiv Q n).permCongrHom.toMonoidHom
      (ShelfEquiv.toPermHom (Power Q n) (Rack.innerAut (Power.ofVal x))) ∈
      (Rack.innerAutSubgroup Q).map (ShelfEquiv.toPermHom Q) := by
  rw [permCongrHom_innerAut_power]
  exact ⟨Rack.innerAut x ^ n,
    Subgroup.zpow_mem _ (Rack.innerAut_mem_innerAutSubgroup x) n, rfl⟩

end Quandle

namespace Rack

open _root_.Rack

/-- Under the underlying carrier identification
`PaperLib.Quandle.Power.equiv R n : Power R n ≃ R`, the inner automorphism subgroup of
`PaperLib.Quandle.Power R n` embeds into `Rack.innerAutSubgroup R` inside `Equiv.Perm R`. -/
theorem innerAutSubgroup_power_le (R : Type*) [Rack R] (n : ℤ) :
    (innerAutSubgroup (Quandle.Power R n)).map
      ((Quandle.Power.equiv R n).permCongrHom.toMonoidHom.comp
        (ShelfEquiv.toPermHom (Quandle.Power R n))) ≤
      (innerAutSubgroup R).map (ShelfEquiv.toPermHom R) := by
  rw [innerAutSubgroup_def, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [← Quandle.Power.ofVal_val x]
  exact Quandle.innerAut_power_mem_innerAutSubgroup R n x.val

/-- If `Rack.innerAutSubgroup R` is commutative, then
`Rack.innerAutSubgroup (PaperLib.Quandle.Power R n)` is commutative for every `n : ℤ`. -/
theorem isMulCommutative_innerAutSubgroup_power (R : Type*) [Rack R] (n : ℤ)
    (hR : IsMulCommutative (innerAutSubgroup R)) :
    IsMulCommutative (innerAutSubgroup (Quandle.Power R n)) := by
  let ι₁ : (R ≃◃ R) →* Equiv.Perm R := ShelfEquiv.toPermHom R
  let φ : (Quandle.Power R n ≃◃ Quandle.Power R n) →* Equiv.Perm R :=
    (Quandle.Power.equiv R n).permCongrHom.toMonoidHom.comp
      (ShelfEquiv.toPermHom (Quandle.Power R n))
  have hφ_inj : Function.Injective φ :=
    (Quandle.Power.equiv R n).permCongrHom.injective.comp
      (ShelfEquiv.toPermHom_injective (Quandle.Power R n))
  have hsub := innerAutSubgroup_power_le R n
  have _ : IsMulCommutative ((innerAutSubgroup R).map ι₁) := Subgroup.map_isMulCommutative _ ι₁
  refine .of_setLike_mul_comm fun a ha b hb ↦ hφ_inj ?_
  rw [map_mul, map_mul]
  exact congrArg Subtype.val
    (mul_comm' (⟨φ a, hsub ⟨a, ha, rfl⟩⟩ : ((innerAutSubgroup R).map ι₁))
      ⟨φ b, hsub ⟨b, hb, rfl⟩⟩)

end Rack

/-! ### $2$-Reductive Racks and Quandles -/

namespace Rack

section TwoReductive

/-- A rack `R` is **$2$-reductive** if `(z ◃ y) ◃ x = (u ◃ y) ◃ x` for all `x, y, z, u : R`.
In the right-acting convention `a * b := b ◃ a`, this is the $2$-reductive law
`x * (y * z) = x * (y * u)`. -/
@[expose] def IsTwoReductive (R : Type*) [Rack R] : Prop :=
  ∀ x y z u : R, (z ◃ y) ◃ x = (u ◃ y) ◃ x

/-- Definitional unfolding of `PaperLib.Rack.IsTwoReductive`. -/
theorem isTwoReductive_def (R : Type*) [Rack R] :
    IsTwoReductive R = ∀ x y z u : R, (z ◃ y) ◃ x = (u ◃ y) ◃ x := rfl

/-- Characterization of `PaperLib.Rack.IsTwoReductive R` by the defining $2$-reductive identity. -/
@[grind =] theorem isTwoReductive_iff {R : Type*} [Rack R] :
    IsTwoReductive R ↔ ∀ x y z u : R, (z ◃ y) ◃ x = (u ◃ y) ◃ x := Iff.rfl

variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

/-- $2$-reductivity descends along surjective shelf homomorphisms between racks. -/
theorem IsTwoReductive.of_surjective (h : IsTwoReductive R₁) (f : R₁ →◃ R₂)
    (hf : Function.Surjective f) : IsTwoReductive R₂ := by
  intro a b c d
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  obtain ⟨z, rfl⟩ := hf c
  obtain ⟨u, rfl⟩ := hf d
  simp only [← f.map_act, h x y z u]

/-- $2$-reductivity is invariant under rack isomorphism. -/
theorem isTwoReductive_congr (e : R₁ ≃◃ R₂) : IsTwoReductive R₁ ↔ IsTwoReductive R₂ :=
  ⟨fun h ↦ h.of_surjective e.toShelfHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toShelfHom e.symm.surjective⟩

/-- Binary Cartesian product of $2$-reductive racks is $2$-reductive. -/
theorem IsTwoReductive.prod (h₁ : IsTwoReductive R₁) (h₂ : IsTwoReductive R₂) :
    IsTwoReductive (R₁ × R₂) :=
  fun x y z u ↦ Prod.ext (h₁ x.1 y.1 z.1 u.1) (h₂ x.2 y.2 z.2 u.2)

/-- Indexed direct product of $2$-reductive racks is $2$-reductive. -/
theorem IsTwoReductive.pi {ι : Type*} {S : ι → Type*} [∀ i, Rack (S i)]
    (h : ∀ i, IsTwoReductive (S i)) : IsTwoReductive (∀ i, S i) :=
  fun x y z u ↦ funext fun i ↦ h i (x i) (y i) (z i) (u i)

/-- Every trivial rack is $2$-reductive. -/
theorem isTwoReductive_of_isTrivial (hR : Shelf.IsTrivial R) : IsTwoReductive R := by
  intro x y z u
  simp only [hR _ x]

/-- Every trivial quandle `Shelf.Trivial X` is $2$-reductive. -/
theorem isTwoReductive_trivial (X : Type*) : IsTwoReductive (Shelf.Trivial X) :=
  isTwoReductive_of_isTrivial (Shelf.Trivial.isTrivial X)

end TwoReductive

end Rack

namespace Quandle

open _root_.Quandle

section TwoReductive

variable {Q : Type*} [Quandle Q]

/-- A quandle `Q` is $2$-reductive iff `(z ◃ y) ◃ x = y ◃ x` holds for all `x, y, z : Q`. -/
theorem isTwoReductive_iff_act_act_eq :
    Rack.IsTwoReductive Q ↔ ∀ x y z : Q, (z ◃ y) ◃ x = y ◃ x := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z u ↦ by rw [h x y z, h x y u]⟩
  have hy := h x y z y
  rwa [Quandle.fix] at hy

/-- A quandle `Q` is $2$-reductive iff its elementary inner automorphisms commute pairwise:
`Rack.innerAut x * Rack.innerAut y = Rack.innerAut y * Rack.innerAut x`. -/
theorem isTwoReductive_iff_comm_innerAut :
    Rack.IsTwoReductive Q ↔
      ∀ x y : Q, Rack.innerAut x * Rack.innerAut y = Rack.innerAut y * Rack.innerAut x := by
  rw [isTwoReductive_iff_act_act_eq]
  refine ⟨fun h x y ↦ ShelfEquiv.ext fun w ↦ ?_, fun h x y z ↦ ?_⟩
  · change x ◃ (y ◃ w) = y ◃ (x ◃ w)
    rw [Shelf.self_distrib, h (x ◃ w) y x]
  · have hzy : (z ◃ y) ◃ x = (Rack.innerAut z * Rack.innerAut y * (Rack.innerAut z)⁻¹) x := by
      rw [← Rack.innerAut_act z y, Rack.innerAut_apply]
    rw [hzy, h z y, mul_assoc, mul_inv_cancel, mul_one, Rack.innerAut_apply]

/-- A quandle `Q` is $2$-reductive iff its inner automorphism group `Rack.innerAutSubgroup Q`
is commutative (`IsMulCommutative`). -/
theorem isTwoReductive_iff_isMulCommutative_innerAutSubgroup :
    Rack.IsTwoReductive Q ↔ IsMulCommutative (Rack.innerAutSubgroup Q) := by
  rw [isTwoReductive_iff_comm_innerAut]
  refine ⟨fun hcomm ↦ ?_, fun hmul x y ↦ ?_⟩
  · have hleft :
        ∀ x : Q, ∀ b ∈ Rack.innerAutSubgroup Q, Rack.innerAut x * b = b * Rack.innerAut x := by
      intro x b hb
      induction hb using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨y, rfl⟩ := hu
        exact hcomm x y
      | one => simp
      | mul u v _ _ ihu ihv =>
        calc Rack.innerAut x * (u * v)
            = (Rack.innerAut x * u) * v := (mul_assoc _ _ _).symm
          _ = (u * Rack.innerAut x) * v := by rw [ihu]
          _ = u * (Rack.innerAut x * v) := mul_assoc _ _ _
          _ = u * (v * Rack.innerAut x) := by rw [ihv]
          _ = (u * v) * Rack.innerAut x := (mul_assoc _ _ _).symm
      | inv u _ ihu =>
        calc Rack.innerAut x * u⁻¹
            = u⁻¹ * (u * Rack.innerAut x) * u⁻¹ := by group
          _ = u⁻¹ * (Rack.innerAut x * u) * u⁻¹ := by rw [ihu]
          _ = u⁻¹ * Rack.innerAut x := by group
    have hall :
        ∀ a ∈ Rack.innerAutSubgroup Q, ∀ b ∈ Rack.innerAutSubgroup Q, a * b = b * a := by
      intro a ha
      induction ha using Subgroup.closure_induction with
      | mem u hu =>
        obtain ⟨x, rfl⟩ := hu
        exact hleft x
      | one => intro b _; simp
      | mul u v _ _ ihu ihv =>
        intro b hb
        calc (u * v) * b
            = u * (v * b) := mul_assoc _ _ _
          _ = u * (b * v) := by rw [ihv b hb]
          _ = (u * b) * v := (mul_assoc _ _ _).symm
          _ = (b * u) * v := by rw [ihu b hb]
          _ = b * (u * v) := mul_assoc _ _ _
      | inv u _ ihu =>
        intro b hb
        calc u⁻¹ * b
            = u⁻¹ * (b * u) * u⁻¹ := by group
          _ = u⁻¹ * (u * b) * u⁻¹ := by rw [ihu b hb]
          _ = b * u⁻¹ := by group
    exact IsMulCommutative.of_setLike_mul_comm hall
  · exact congrArg Subtype.val
      (mul_comm' (⟨Rack.innerAut x, Rack.innerAut_mem_innerAutSubgroup x⟩ :
        Rack.innerAutSubgroup Q)
        ⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩)

/-- Every $2$-reductive quandle is medial (`Rack.IsAbelian`). -/
theorem IsTwoReductive.isAbelian (h : Rack.IsTwoReductive Q) : Rack.IsAbelian Q := by
  have hact := isTwoReductive_iff_act_act_eq.mp h
  have hcomm := isTwoReductive_iff_comm_innerAut.mp h
  intro x y z w
  have hzy : y ◃ (z ◃ w) = z ◃ (y ◃ w) := by
    simpa only [ShelfEquiv.mul_apply, Rack.innerAut_apply] using
      DFunLike.congr_fun (hcomm y z) w
  rw [hact _ y x, hact _ z x, hzy]

/-- Every $2$-reductive quandle satisfies the `Shelf.Medial` typeclass predicate. -/
theorem IsTwoReductive.medial (h : Rack.IsTwoReductive Q) : Shelf.Medial Q :=
  Shelf.Medial.of_isAbelian (IsTwoReductive.isAbelian h)

/-- In a $2$-reductive quandle, iterated self-actions satisfy
`Rack.powAct m (Rack.powAct k y x) z = Rack.powAct m x z` for all `m, k : ℤ`. -/
theorem IsTwoReductive.powAct_act_eq (h : Rack.IsTwoReductive Q) (m k : ℤ) (x y z : Q) :
    Rack.powAct m (Rack.powAct k y x) z = Rack.powAct m x z := by
  have hcomm := isTwoReductive_iff_comm_innerAut.mp h
  have hconj : Rack.innerAut (Rack.powAct k y x) = Rack.innerAut x := by
    ext w
    have hc : Commute (Rack.innerAut y ^ k) (Rack.innerAut x) :=
      Commute.zpow_left (hcomm y x) k
    have hc' : Rack.innerAut y ^ k * Rack.innerAut x * (Rack.innerAut y ^ k)⁻¹ =
        Rack.innerAut x := by
      rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    have heq := DFunLike.congr_fun hc' w
    simp only [ShelfEquiv.mul_apply, ← zpow_neg, Rack.innerAut_zpow_apply,
      Rack.innerAut_apply] at heq
    have hinv_cancel :
        Rack.powAct k y (Rack.powAct (-k) y w) = w := Rack.powAct_powAct_neg k y w
    change Rack.powAct k y x ◃ w = x ◃ w
    calc Rack.powAct k y x ◃ w
        = Rack.powAct k y x ◃ Rack.powAct k y (Rack.powAct (-k) y w) := by rw [hinv_cancel]
      _ = Rack.powAct k y (x ◃ Rack.powAct (-k) y w) := by
          simpa only [Rack.powAct_one] using
            (Rack.powAct_self_distrib k 1 y x (Rack.powAct (-k) y w)).symm
      _ = x ◃ w := heq
  have hzpow : Rack.innerAut (Rack.powAct k y x) ^ m = Rack.innerAut x ^ m :=
    congrArg (· ^ m) hconj
  simpa only [Rack.innerAut_zpow_apply] using DFunLike.congr_fun hzpow z

/-- Every integer power quandle `Quandle.Power Q n` of a $2$-reductive quandle `Q` is
$2$-reductive. -/
theorem IsTwoReductive.power (h : Rack.IsTwoReductive Q) (n : ℤ) :
    Rack.IsTwoReductive (Power Q n) := by
  have hcomm : IsMulCommutative (Rack.innerAutSubgroup Q) :=
    isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mp h
  have hcomm_pow : IsMulCommutative (Rack.innerAutSubgroup (Power Q n)) :=
    Rack.isMulCommutative_innerAutSubgroup_power Q n hcomm
  exact isTwoReductive_iff_isMulCommutative_innerAutSubgroup.mpr hcomm_pow

end TwoReductive

/-! ### Separating Witnesses (`Dihedral 4` and `Dihedral 3`) -/

/-- The four-element dihedral quandle `Quandle.Dihedral 4` is $2$-reductive. -/
theorem isTwoReductive_dihedral_four : Rack.IsTwoReductive (Dihedral 4) := by
  intro x y z u
  ext
  simp only [Dihedral.toZMod_act]
  have h4 : (4 : ZMod 4) = 0 := by decide
  calc 2 * (2 * Dihedral.toZMod z - Dihedral.toZMod y) - Dihedral.toZMod x
      = 4 * Dihedral.toZMod z - 2 * Dihedral.toZMod y - Dihedral.toZMod x := by ring
    _ = -2 * Dihedral.toZMod y - Dihedral.toZMod x := by rw [h4, zero_mul, zero_sub]; ring
    _ = 4 * Dihedral.toZMod u - 2 * Dihedral.toZMod y - Dihedral.toZMod x := by
        rw [h4, zero_mul, zero_sub]; ring
    _ = 2 * (2 * Dihedral.toZMod u - Dihedral.toZMod y) - Dihedral.toZMod x := by ring

/-- The three-element dihedral quandle `Quandle.Dihedral 3` is not $2$-reductive (even though
it is medial). -/
theorem not_isTwoReductive_dihedral_three : ¬ Rack.IsTwoReductive (Dihedral 3) := by
  intro h
  have h01 := congrArg Dihedral.toZMod
    (h (Dihedral.ofZMod 0) (Dihedral.ofZMod 0) (Dihedral.ofZMod 1) (Dihedral.ofZMod 0))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at h01
  exact absurd h01 (by decide)

/-- Nontrivial separating witnesses for $2$-reductivity: `Dihedral 4` is a nontrivial
non-trivial-$1$-reductive $2$-reductive quandle, whereas `Dihedral 3` is a nontrivial medial
quandle that is not $2$-reductive. -/
theorem exists_nontrivial_isTwoReductive_and_not :
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Rack.IsTwoReductive Q ∧ ¬ Shelf.IsTrivial Q) ∧
    (∃ (Q : Type) (_ : Quandle Q) (_ : Nontrivial Q),
      Shelf.Medial Q ∧ ¬ Rack.IsTwoReductive Q) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⟨Dihedral 4, inferInstance, inferInstance, isTwoReductive_dihedral_four, ?_⟩,
    ⟨Dihedral 3, inferInstance, inferInstance, inferInstance, not_isTwoReductive_dihedral_three⟩⟩
  intro htriv
  have h10 := congrArg Dihedral.toZMod (htriv (Dihedral.ofZMod 1) (Dihedral.ofZMod 0))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at h10
  exact absurd h10 (by decide)

end Quandle

end PaperLib

end
