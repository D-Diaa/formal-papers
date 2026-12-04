module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Setoid.Basic

/-!
# Right Normal Bands, Green's $\mathcal{R}$-Quotient, Natural Order, and Category

This module develops the algebraic, order-theoretic, and categorical foundations of right normal
bands (idempotent semigroups satisfying $x y z = y x z$), Green's $\mathcal{R}$-relation $\gamma$
as the minimum semilattice congruence and its quotient meet-semilattice $S / \gamma$, the natural
partial order $x \le y \iff x = x y$, compatibility $x \sim y \iff x y = y x$, bundled morphisms
and equivalences, the category `PaperLib.RightNormalBandCat`, canonical constructions from
meet-semilattices and right zero bands, and concrete nontrivial separation witnesses.

## Main definitions

- `PaperLib.RightNormalBand`: typeclass of right normal bands (`Semigroup` with `mul_idem` and
  `mul_right_comm_band`).
- `PaperLib.RightNormalBand.GreensR`, `PaperLib.RightNormalBand.greensRSetoid`,
  `PaperLib.RightNormalBand.IsSemilatticeCongr`, `PaperLib.RightNormalBand.Quotient`,
  `PaperLib.RightNormalBand.proj`, `PaperLib.RightNormalBand.Quotient.instSemilatticeInf`:
  Green's $\mathcal{R}$-relation and quotient meet-semilattice $S / \gamma$.
- `PaperLib.RightNormalBand.NatLE`, `PaperLib.RightNormalBand.toPartialOrder`,
  `PaperLib.RightNormalBand.Compatible`: natural partial order and compatibility relation.
- `PaperLib.RightNormalBandHom`, `PaperLib.RightNormalBandHom.quotientInfHom`,
  `PaperLib.RightNormalBandEquiv`, `PaperLib.RightNormalBandCat`,
  `PaperLib.RightNormalBandCat.of`, `PaperLib.RightNormalBandCat.isoOfEquiv`: morphisms,
  equivalences, and the category of right normal bands.
- `PaperLib.SemilatticeInf.toRightNormalBand`, `PaperLib.RightZeroBand`: canonical examples from
  meet-semilattices and right zero bands.

## Main results

- `PaperLib.RightNormalBand.mul_left_comm_band`, `PaperLib.RightNormalBand.mul_mid_absorb`,
  `PaperLib.RightNormalBand.mul_mul_mul_comm_right`: equational identities in right normal bands.
- `PaperLib.RightNormalBand.isSemilatticeCongr_greensRSetoid`,
  `PaperLib.RightNormalBand.greensR_le_of_isSemilatticeCongr`,
  `PaperLib.RightNormalBand.greensR_iff_forall_isSemilatticeCongr`,
  `PaperLib.RightNormalBand.isLeast_greensRSetoid`: Green's $\mathcal{R}$-relation is the least
  semilattice congruence.
- `PaperLib.RightNormalBand.Compatible.of_natLE_of_natLE`,
  `PaperLib.RightNormalBand.Compatible.natLE_of_proj_le`,
  `PaperLib.RightNormalBand.NatLE.eq_of_proj_eq`,
  `PaperLib.RightNormalBand.compatible_iff_exists_natLE_proj_inf`: order and compatibility
  characterizations.
- `PaperLib.RightNormalBand.exists_ne_greensR_and_not_compatible`,
  `PaperLib.RightNormalBand.not_isSemilatticeCongr_eqSetoid`,
  `PaperLib.RightNormalBand.exists_ne_compatible_natLE_and_not_greensR`: separation witnesses.

## References

- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
- Jonathan Leech, *Skew lattices in rings*, Algebra Universalis **26** (1989), no. 1, 48–72,
  doi:10.1007/bf01243872.
- Jonathan Leech, *Normal skew lattices*, Semigroup Forum **44** (1992), no. 1, 1–8,
  doi:10.1007/bf02574320.
-/

public section

namespace PaperLib

universe u

/-! ### Right normal bands and equational identities -/

/-- A right normal band is an idempotent semigroup satisfying `x * y * z = y * x * z`. -/
class RightNormalBand (S : Type*) where
  /-- Underlying `Semigroup` structure. -/
  toSemigroup : Semigroup S := by infer_instance
  /-- Every element is idempotent. -/
  mul_idem : ∀ x : S, @HMul.hMul S S S (@instHMul S toSemigroup.toMul) x x = x
  /-- Multiplication is right normal: the first two factors in a triple product commute. -/
  mul_right_comm_band : ∀ x y z : S,
    @HMul.hMul S S S (@instHMul S toSemigroup.toMul)
      (@HMul.hMul S S S (@instHMul S toSemigroup.toMul) x y) z =
      @HMul.hMul S S S (@instHMul S toSemigroup.toMul)
        (@HMul.hMul S S S (@instHMul S toSemigroup.toMul) y x) z

/-- Underlying `Semigroup` of a `RightNormalBand` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def RightNormalBand.instSemigroup
    {S : Type*} [h : RightNormalBand S] : Semigroup S :=
  h.toSemigroup

scoped[PaperLib] attribute [instance 100] RightNormalBand.instSemigroup

namespace RightNormalBand

section Basic
variable {S : Type*} [RightNormalBand S]

/-- Idempotence in a right normal band: `x * x = x`. -/
@[simp, grind =] theorem mul_self (x : S) : x * x = x := RightNormalBand.mul_idem x

/-- Right normality: `x * y * z = y * x * z`. -/
theorem right_normal (x y z : S) : x * y * z = y * x * z :=
  RightNormalBand.mul_right_comm_band x y z

/-- Left-commutativity in a right normal band: `x * (y * z) = y * (x * z)`. -/
theorem mul_left_comm_band (x y z : S) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, right_normal, mul_assoc]

/-- Right absorption of a repeated factor: `x * y * y = x * y`. -/
@[simp, grind =] theorem mul_self_right (x y : S) : x * y * y = x * y := by rw [mul_assoc, mul_self]

/-- Left absorption of a repeated factor: `x * (x * y) = x * y`. -/
@[simp, grind =] theorem mul_self_left (x y : S) : x * (x * y) = x * y := by
  rw [← mul_assoc, mul_self]

/-- Middle absorption law in a right normal band: `x * y * x = y * x`. -/
@[simp, grind =] theorem mul_mid_absorb (x y : S) : x * y * x = y * x := by
  rw [right_normal, mul_self_right]

/-- Medial (entropic) interchange law: `w * x * (y * z) = w * y * (x * z)`. -/
theorem mul_mul_mul_comm_right (w x y z : S) : w * x * (y * z) = w * y * (x * z) := by
  rw [mul_assoc, mul_left_comm_band x y z, ← mul_assoc]

end Basic

/-! ### Green's $\mathcal{R}$-relation and minimum semilattice congruence -/

section GreensR

/-- Green's $\mathcal{R}$-relation $\gamma$ on a multiplicative magma: `x * y = y ∧ y * x = x`.
In a right normal band, this coincides with the minimum semilattice congruence. -/
@[expose] def GreensR {S : Type*} [Mul S] (x y : S) : Prop := x * y = y ∧ y * x = x

@[simp, grind =] theorem greensR_iff {S : Type*} [Mul S] {x y : S} :
    GreensR x y ↔ x * y = y ∧ y * x = x := Iff.rfl

/-- A setoid `c` on a multiplicative magma is a semilattice congruence if it is a multiplicative
congruence identifying `x * y` with `y * x` for all `x, y`. -/
@[expose] def IsSemilatticeCongr {S : Type*} [Mul S] (c : Setoid S) : Prop :=
  (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, c x₁ x₂ → c y₁ y₂ → c (x₁ * y₁) (x₂ * y₂)) ∧
    ∀ x y : S, c (x * y) (y * x)

@[grind =] theorem isSemilatticeCongr_iff {S : Type*} [Mul S] {c : Setoid S} :
    IsSemilatticeCongr c ↔
      (∀ ⦃x₁ x₂ y₁ y₂ : S⦄, c x₁ x₂ → c y₁ y₂ → c (x₁ * y₁) (x₂ * y₂)) ∧
        ∀ x y : S, c (x * y) (y * x) := Iff.rfl

/-- Symmetry of Green's $\mathcal{R}$-relation. -/
theorem greensR_symm {S : Type*} [Mul S] {x y : S} (h : GreensR x y) : GreensR y x := ⟨h.2, h.1⟩

section RightNormal
variable {S : Type*} [RightNormalBand S]

/-- Reflexivity of Green's $\mathcal{R}$-relation in a right normal band. -/
theorem greensR_refl (x : S) : GreensR x x := ⟨mul_self x, mul_self x⟩

/-- Transitivity of Green's $\mathcal{R}$-relation in a right normal band. -/
theorem greensR_trans {x y z : S} (hxy : GreensR x y) (hyz : GreensR y z) : GreensR x z :=
  ⟨by rw [← hyz.1, ← mul_assoc, hxy.1], by rw [← hxy.2, ← mul_assoc, hyz.2]⟩

/-- Green's $\mathcal{R}$-relation is compatible with multiplication in a right normal band. -/
theorem greensR_mul {x₁ x₂ y₁ y₂ : S} (hx : GreensR x₁ x₂) (hy : GreensR y₁ y₂) :
    GreensR (x₁ * y₁) (x₂ * y₂) :=
  ⟨by rw [mul_mul_mul_comm_right, hx.1, hy.1], by rw [mul_mul_mul_comm_right, hx.2, hy.2]⟩

/-- Left multiplication preserves Green's $\mathcal{R}$-relation. -/
theorem greensR_mul_left (z : S) {x y : S} (h : GreensR x y) : GreensR (z * x) (z * y) :=
  greensR_mul (greensR_refl z) h

/-- Right multiplication preserves Green's $\mathcal{R}$-relation. -/
theorem greensR_mul_right {x y : S} (h : GreensR x y) (z : S) : GreensR (x * z) (y * z) :=
  greensR_mul h (greensR_refl z)

/-- Every product `x * y` is $\mathcal{R}$-equivalent to `y * x`. -/
theorem greensR_mul_comm (x y : S) : GreensR (x * y) (y * x) :=
  ⟨by rw [← mul_assoc, mul_self_right, mul_mid_absorb],
    by rw [← mul_assoc, mul_self_right, mul_mid_absorb]⟩

end RightNormal

/-- Green's $\mathcal{R}$-relation is an equivalence relation on any right normal band. -/
theorem greensR_equivalence (S : Type*) [RightNormalBand S] :
    Equivalence (GreensR (S := S)) := ⟨greensR_refl, greensR_symm, greensR_trans⟩

/-- Green's $\mathcal{R}$-relation packaged as a `Setoid` on a right normal band. -/
@[expose] def greensRSetoid (S : Type*) [RightNormalBand S] : Setoid S where
  r := GreensR
  iseqv := greensR_equivalence S

section RightNormalCongr
variable {S : Type*} [RightNormalBand S]

@[simp, grind =] theorem greensRSetoid_iff {x y : S} : greensRSetoid S x y ↔ GreensR x y := Iff.rfl

/-- Green's $\mathcal{R}$-setoid is a semilattice congruence on any right normal band. -/
theorem isSemilatticeCongr_greensRSetoid : IsSemilatticeCongr (greensRSetoid S) :=
  ⟨fun _ _ _ _ hx hy ↦ greensR_mul hx hy, greensR_mul_comm⟩

/-- Green's $\mathcal{R}$-setoid is below every semilattice congruence on a right normal band. -/
theorem greensR_le_of_isSemilatticeCongr {c : Setoid S} (hc : IsSemilatticeCongr c) :
    greensRSetoid S ≤ c := fun x y hxy ↦ by
  have hcomm := hc.2 y x
  rwa [hxy.2, hxy.1] at hcomm

/-- Two elements of a right normal band are $\mathcal{R}$-equivalent iff they are identified by
every semilattice congruence. -/
theorem greensR_iff_forall_isSemilatticeCongr {x y : S} :
    GreensR x y ↔ ∀ c : Setoid S, IsSemilatticeCongr c → c x y :=
  ⟨fun hxy _ hc ↦ greensR_le_of_isSemilatticeCongr hc hxy,
    fun h ↦ h (greensRSetoid S) isSemilatticeCongr_greensRSetoid⟩

/-- `greensRSetoid S` is the least semilattice congruence on `S`. -/
theorem isLeast_greensRSetoid :
    IsLeast {c : Setoid S | IsSemilatticeCongr c} (greensRSetoid S) :=
  ⟨isSemilatticeCongr_greensRSetoid, fun _ hc ↦ greensR_le_of_isSemilatticeCongr hc⟩

end RightNormalCongr
end GreensR

/-! ### Quotient meet-semilattice $S / \gamma$ -/

section Quotient

/-- The quotient of a right normal band `S` by Green's $\mathcal{R}$-relation $\gamma$. -/
@[expose] def Quotient (S : Type*) [RightNormalBand S] : Type _ := _root_.Quotient (greensRSetoid S)

/-- Canonical quotient projection $S \to S / \gamma$. -/
@[expose] def proj {S : Type*} [RightNormalBand S] (x : S) : Quotient S :=
  _root_.Quotient.mk (greensRSetoid S) x

/-- The quotient projection $S \to S / \gamma$ is surjective. -/
theorem proj_surjective (S : Type*) [RightNormalBand S] :
    Function.Surjective (proj (S := S)) := _root_.Quotient.mk_surjective

section QuotientOps
variable {S : Type*} [RightNormalBand S]

@[simp, grind =] theorem proj_eq_iff {x y : S} : proj x = proj y ↔ GreensR x y :=
  _root_.Quotient.eq (r := greensRSetoid S)

/-- Induction principle on `RightNormalBand.Quotient S` along `proj`. -/
@[elab_as_elim]
theorem Quotient.ind {motive : Quotient S → Prop} (h : ∀ x : S, motive (proj x))
    (q : Quotient S) : motive q := _root_.Quotient.ind h q

/-- Binary induction principle on `RightNormalBand.Quotient S` along `proj`. -/
@[elab_as_elim]
theorem Quotient.ind₂ {motive : Quotient S → Quotient S → Prop}
    (h : ∀ x y : S, motive (proj x) (proj y)) (q₁ q₂ : Quotient S) : motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

/-- Lift an $\mathcal{R}$-invariant function on `S` to `RightNormalBand.Quotient S`. -/
@[expose] def Quotient.lift {α : Sort*} (f : S → α) (hf : ∀ x y : S, GreensR x y → f x = f y) :
    Quotient S → α := _root_.Quotient.lift f hf

@[simp, grind =] theorem Quotient.lift_proj {α : Sort*} (f : S → α)
    (hf : ∀ x y : S, GreensR x y → f x = f y) (x : S) : Quotient.lift f hf (proj x) = f x := rfl

/-- Binary meet on `RightNormalBand.Quotient S` descended from multiplication on `S`. -/
@[expose] def Quotient.inf (q₁ q₂ : Quotient S) : Quotient S :=
  _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ proj (x * y))
    (fun _ _ _ _ hx hy ↦ proj_eq_iff.mpr (greensR_mul hx hy))

private theorem quotientInf_idem (q : Quotient S) : Quotient.inf q q = q := by
  induction q using Quotient.ind with
  | h x => exact congrArg proj (mul_self x)

private theorem quotientInf_comm (q₁ q₂ : Quotient S) :
    Quotient.inf q₁ q₂ = Quotient.inf q₂ q₁ := by
  induction q₁, q₂ using Quotient.ind₂ with
  | h x y => exact proj_eq_iff.mpr (greensR_mul_comm x y)

private theorem quotientInf_assoc (q₁ q₂ q₃ : Quotient S) :
    Quotient.inf (Quotient.inf q₁ q₂) q₃ = Quotient.inf q₁ (Quotient.inf q₂ q₃) := by
  induction q₁, q₂ using Quotient.ind₂ with
  | h x y =>
    induction q₃ using Quotient.ind with
    | h z => exact congrArg proj (mul_assoc x y z)

/-- Canonical meet-semilattice structure on $S / \gamma$, with `proj x ⊓ proj y = proj (x * y)`
and order `q₁ ≤ q₂ ↔ q₁ ⊓ q₂ = q₁`. -/
instance Quotient.instSemilatticeInf : SemilatticeInf (Quotient S) where
  inf := Quotient.inf
  le q₁ q₂ := Quotient.inf q₁ q₂ = q₁
  le_refl q := by exact quotientInf_idem q
  le_trans a b c hab hbc := by
    calc
      Quotient.inf a c = Quotient.inf (Quotient.inf a b) c := by rw [hab]
      _ = Quotient.inf a (Quotient.inf b c) := quotientInf_assoc a b c
      _ = Quotient.inf a b := by rw [hbc]
      _ = a := hab
  le_antisymm a b hab hba := by
    calc
      a = Quotient.inf a b := hab.symm
      _ = Quotient.inf b a := quotientInf_comm a b
      _ = b := hba
  inf_le_left a b := by
    calc
      Quotient.inf (Quotient.inf a b) a = Quotient.inf a (Quotient.inf b a) :=
        quotientInf_assoc a b a
      _ = Quotient.inf a (Quotient.inf a b) := by rw [quotientInf_comm b a]
      _ = Quotient.inf (Quotient.inf a a) b := (quotientInf_assoc a a b).symm
      _ = Quotient.inf a b := by rw [quotientInf_idem a]
  inf_le_right a b := by rw [quotientInf_assoc, quotientInf_idem]
  le_inf a b c hab hac := by rw [← quotientInf_assoc, hab, hac]

/-- The quotient projection sends multiplication in `S` to binary meet in $S / \gamma$. -/
@[simp, grind =] theorem proj_mul (x y : S) : proj (x * y) = proj x ⊓ proj y := rfl

/-- Characterization of the quotient order via `proj (x * y) = proj x`. -/
theorem proj_le_iff_proj_mul {x y : S} : proj x ≤ proj y ↔ proj (x * y) = proj x := Iff.rfl

/-- Characterization of the quotient order via left multiplication:
`proj x ≤ proj y ↔ y * x = x`. -/
theorem proj_le_iff_mul_eq {x y : S} : proj x ≤ proj y ↔ y * x = x := by
  rw [proj_le_iff_proj_mul, proj_eq_iff, greensR_iff, mul_mid_absorb, mul_self_left]
  simp

end QuotientOps
end Quotient

/-! ### Natural partial order and compatibility -/

section OrderAndCompatibility

/-- The natural partial order on a right normal band: `NatLE x y` means `x = x * y`. -/
@[expose] def NatLE {S : Type*} [Mul S] (x y : S) : Prop := x = x * y

@[simp, grind =] theorem natLE_iff {S : Type*} [Mul S] {x y : S} :
    NatLE x y ↔ x = x * y := Iff.rfl

/-- Compatibility in a right normal band: `Compatible x y` means `x * y = y * x`. -/
@[expose] def Compatible {S : Type*} [Mul S] (x y : S) : Prop := x * y = y * x

@[simp, grind =] theorem compatible_iff {S : Type*} [Mul S] {x y : S} :
    Compatible x y ↔ x * y = y * x := Iff.rfl

/-- Reflexivity of compatibility. -/
theorem Compatible.refl {S : Type*} [Mul S] (x : S) : Compatible x x := rfl

/-- Symmetry of compatibility. -/
theorem Compatible.symm {S : Type*} [Mul S] {x y : S} (h : Compatible x y) : Compatible y x :=
  Eq.symm h

section RightNormal
variable {S : Type*} [RightNormalBand S]

/-- Reflexivity of the natural partial order. -/
theorem NatLE.refl (x : S) : NatLE x x := (mul_self x).symm

/-- Transitivity of the natural partial order. -/
theorem NatLE.trans {x y z : S} (hxy : NatLE x y) (hyz : NatLE y z) : NatLE x z := by
  calc
    x = x * y := hxy
    _ = x * (y * z) := by rw [← hyz]
    _ = x * y * z := (mul_assoc x y z).symm
    _ = x * z := by rw [← hxy]

/-- In a right normal band, `NatLE x y` implies `y * x = x`. -/
theorem NatLE.mul_left_eq {x y : S} (h : NatLE x y) : y * x = x := by
  calc
    y * x = y * (x * y) := by rw [← h]
    _ = y * x * y := (mul_assoc y x y).symm
    _ = x * y := mul_mid_absorb y x
    _ = x := h.symm

/-- Antisymmetry of the natural partial order. -/
theorem NatLE.antisymm {x y : S} (hxy : NatLE x y) (hyx : NatLE y x) : x = y :=
  Eq.trans hxy hyx.mul_left_eq

/-- The quotient projection $S \to S / \gamma$ is monotone for the natural partial order. -/
theorem NatLE.proj_le {x y : S} (h : NatLE x y) : proj x ≤ proj y :=
  proj_le_iff_mul_eq.mpr h.mul_left_eq

/-- Two elements below a common upper bound with the same $\gamma$-class are equal. -/
theorem NatLE.eq_of_proj_eq {x y z : S} (hxz : NatLE x z) (hyz : NatLE y z)
    (hproj : proj x = proj y) : x = y := by
  have hxy : GreensR x y := proj_eq_iff.mp hproj
  calc
    x = x * z := hxz
    _ = y * x * z := by rw [hxy.2]
    _ = x * y * z := right_normal y x z
    _ = y * z := by rw [hxy.1]
    _ = y := hyz.symm

/-- Every product `x * y` lies below its right factor `y` in the natural partial order. -/
theorem natLE_mul_right (x y : S) : NatLE (x * y) y := (mul_self_right x y).symm

/-- Elements with a common upper bound in the natural partial order are compatible. -/
theorem Compatible.of_natLE_of_natLE {x y z : S} (hxz : NatLE x z) (hyz : NatLE y z) :
    Compatible x y := by
  calc
    x * y = x * (y * z) := by rw [← hyz]
    _ = x * y * z := (mul_assoc x y z).symm
    _ = y * x * z := right_normal x y z
    _ = y * (x * z) := mul_assoc y x z
    _ = y * x := by rw [← hxz]

/-- Compatible elements whose projections satisfy `proj x ≤ proj y` satisfy `NatLE x y`. -/
theorem Compatible.natLE_of_proj_le {x y : S} (hcompat : Compatible x y)
    (hle : proj x ≤ proj y) : NatLE x y :=
  (hcompat.trans (proj_le_iff_mul_eq.mp hle)).symm

/-- Comparable elements in the natural partial order are compatible. -/
theorem NatLE.compatible {x y : S} (h : NatLE x y) : Compatible x y :=
  h.symm.trans h.mul_left_eq.symm

/-- A product `x * y` lies below its left factor `x` iff `x` and `y` are compatible. -/
theorem natLE_mul_left_iff_compatible {x y : S} : NatLE (x * y) x ↔ Compatible x y := by
  rw [natLE_iff, mul_mid_absorb, compatible_iff]

/-- For compatible `x` and `y`, their product `x * y` is their greatest lower bound in the
natural partial order. -/
theorem natLE_mul_iff_of_compatible {x y z : S} (h : Compatible x y) :
    NatLE z (x * y) ↔ NatLE z x ∧ NatLE z y := by
  refine ⟨fun hz ↦
      ⟨hz.trans (natLE_mul_left_iff_compatible.mpr h), hz.trans (natLE_mul_right x y)⟩,
    fun ⟨hzx, hzy⟩ ↦ ?_⟩
  rw [natLE_iff, ← mul_assoc, ← hzx, ← hzy]

/-- Two elements of a right normal band are compatible iff they admit a common lower bound `m`
with `proj m = proj x ⊓ proj y`. -/
theorem compatible_iff_exists_natLE_proj_inf {x y : S} :
    Compatible x y ↔ ∃ m : S, NatLE m x ∧ NatLE m y ∧ proj m = proj x ⊓ proj y := by
  refine ⟨fun h ↦
      ⟨x * y, natLE_mul_left_iff_compatible.mpr h, natLE_mul_right x y, rfl⟩, ?_⟩
  rintro ⟨m, hmx, hmy, hmproj⟩
  have h1 : m = x * y :=
    hmy.eq_of_proj_eq (natLE_mul_right x y) (hmproj.trans (proj_mul x y).symm)
  have h2 : m = y * x :=
    hmx.eq_of_proj_eq (natLE_mul_right y x)
      (hmproj.trans (by rw [inf_comm, ← proj_mul]))
  exact h1.symm.trans h2

end RightNormal

/-- The natural partial order packaged as a `PartialOrder` on a right normal band.
Declared as `@[instance_reducible] def` (not a global `instance`) to avoid `PartialOrder`
diamonds on types carrying `SemilatticeInf`. -/
@[expose, instance_reducible]
def toPartialOrder (S : Type*) [RightNormalBand S] : PartialOrder S where
  le := NatLE
  le_refl := NatLE.refl
  le_trans _ _ _ := NatLE.trans
  le_antisymm _ _ := NatLE.antisymm

end OrderAndCompatibility
end RightNormalBand

/-! ### Morphisms, equivalences, and the category `RightNormalBandCat` -/

/-- Bundled homomorphism of multiplicative magmas / right normal bands. -/
@[ext]
structure RightNormalBandHom (S T : Type*) [Mul S] [Mul T] where
  /-- The underlying function. -/
  toFun : S → T
  /-- Multiplication is preserved. -/
  map_mul' : ∀ x y : S, toFun (x * y) = toFun x * toFun y

namespace RightNormalBandHom

/-- The identity morphism on `S`. -/
@[expose] def id (S : Type*) [Mul S] : RightNormalBandHom S S where
  toFun := _root_.id
  map_mul' _ _ := rfl

section Magma
variable {R S T U : Type*} [Mul R] [Mul S] [Mul T] [Mul U]

/-- `FunLike` instance for `RightNormalBandHom`. -/
instance instFunLike : FunLike (RightNormalBandHom S T) S T where
  coe := RightNormalBandHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- `MulHomClass` instance for `RightNormalBandHom`. -/
instance instMulHomClass : MulHomClass (RightNormalBandHom S T) S T where
  map_mul f := f.map_mul'

/-- Two right normal band homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext_fun {f g : RightNormalBandHom S T} (h : ∀ x : S, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem coe_mk (f : S → T) (hf : ∀ x y : S, f (x * y) = f x * f y) :
    ⇑(RightNormalBandHom.mk f hf) = f := rfl

@[simp, grind =] theorem id_apply (x : S) : id S x = x := rfl

/-- Composition of right normal band homomorphisms. -/
@[expose] def comp (g : RightNormalBandHom S T) (f : RightNormalBandHom R S) :
    RightNormalBandHom R T where
  toFun x := g (f x)
  map_mul' x y := by rw [map_mul, map_mul]

@[simp, grind =] theorem comp_apply (g : RightNormalBandHom S T) (f : RightNormalBandHom R S)
    (x : R) : g.comp f x = g (f x) := rfl

@[simp] theorem comp_id (f : RightNormalBandHom S T) : f.comp (id S) = f := ext_fun fun _ ↦ rfl

@[simp] theorem id_comp (f : RightNormalBandHom S T) : (id T).comp f = f := ext_fun fun _ ↦ rfl

theorem comp_assoc (h : RightNormalBandHom T U) (g : RightNormalBandHom S T)
    (f : RightNormalBandHom R S) : (h.comp g).comp f = h.comp (g.comp f) := ext_fun fun _ ↦ rfl

/-- Right normal band homomorphisms preserve Green's $\mathcal{R}$-relation. -/
theorem map_greensR (f : RightNormalBandHom S T) {x y : S} (h : RightNormalBand.GreensR x y) :
    RightNormalBand.GreensR (f x) (f y) := ⟨by rw [← map_mul, h.1], by rw [← map_mul, h.2]⟩

/-- Right normal band homomorphisms preserve the natural partial order. -/
theorem map_natLE (f : RightNormalBandHom S T) {x y : S} (h : RightNormalBand.NatLE x y) :
    RightNormalBand.NatLE (f x) (f y) := by rw [RightNormalBand.natLE_iff, ← map_mul, ← h]

/-- Right normal band homomorphisms preserve compatibility. -/
theorem map_compatible (f : RightNormalBandHom S T) {x y : S}
    (h : RightNormalBand.Compatible x y) : RightNormalBand.Compatible (f x) (f y) := by
  rw [RightNormalBand.compatible_iff, ← map_mul, ← map_mul, h]

end Magma

section Quotient
variable {R S T : Type*} [RightNormalBand R] [RightNormalBand S] [RightNormalBand T]

/-- Meet-semilattice homomorphism $S / \gamma \to T / \gamma$ induced by a right normal band
homomorphism $S \to T$. -/
@[expose] def quotientInfHom (f : RightNormalBandHom S T) :
    InfHom (RightNormalBand.Quotient S) (RightNormalBand.Quotient T) where
  toFun := RightNormalBand.Quotient.lift (fun x ↦ RightNormalBand.proj (f x))
    (fun _ _ h ↦ RightNormalBand.proj_eq_iff.mpr (f.map_greensR h))
  map_inf' q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y =>
      rw [← RightNormalBand.proj_mul, RightNormalBand.Quotient.lift_proj,
        RightNormalBand.Quotient.lift_proj, RightNormalBand.Quotient.lift_proj,
        map_mul, RightNormalBand.proj_mul]

@[simp, grind =] theorem quotientInfHom_proj (f : RightNormalBandHom S T) (x : S) :
    f.quotientInfHom (RightNormalBand.proj x) = RightNormalBand.proj (f x) := rfl

@[simp, grind =] theorem quotientInfHom_comp (g : RightNormalBandHom S T)
    (f : RightNormalBandHom R S) :
    (g.comp f).quotientInfHom = g.quotientInfHom.comp f.quotientInfHom := by
  ext q; induction q using RightNormalBand.Quotient.ind with | h x => rfl

end Quotient

@[simp, grind =] theorem quotientInfHom_id (S : Type*) [RightNormalBand S] :
    (RightNormalBandHom.id S).quotientInfHom = InfHom.id (RightNormalBand.Quotient S) := by
  ext q; induction q using RightNormalBand.Quotient.ind with | h x => rfl

end RightNormalBandHom

/-- Bundled isomorphism of multiplicative magmas / right normal bands. -/
@[ext]
structure RightNormalBandEquiv (S T : Type*) [Mul S] [Mul T] extends S ≃ T where
  /-- Multiplication is preserved. -/
  map_mul' : ∀ x y : S, toFun (x * y) = toFun x * toFun y

namespace RightNormalBandEquiv

/-- The identity equivalence of a right normal band. -/
@[expose] def refl (S : Type*) [Mul S] : RightNormalBandEquiv S S where
  toEquiv := Equiv.refl S
  map_mul' _ _ := rfl

section Ops
variable {R S T : Type*} [Mul R] [Mul S] [Mul T]

/-- `EquivLike` instance for `RightNormalBandEquiv`. -/
instance instEquivLike : EquivLike (RightNormalBandEquiv S T) S T where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `MulEquivClass` instance for `RightNormalBandEquiv`. -/
instance instMulEquivClass : MulEquivClass (RightNormalBandEquiv S T) S T where
  map_mul e := e.map_mul'

/-- Two right normal band equivalences are equal if they agree pointwise. -/
@[ext] theorem ext_fun {e₁ e₂ : RightNormalBandEquiv S T} (h : ∀ x : S, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying `RightNormalBandHom` of a `RightNormalBandEquiv`. -/
@[expose] def toHom (e : RightNormalBandEquiv S T) : RightNormalBandHom S T where
  toFun := e
  map_mul' := map_mul e

@[simp, grind =] theorem toHom_apply (e : RightNormalBandEquiv S T) (x : S) : e.toHom x = e x := rfl

@[simp, grind =] theorem refl_apply (x : S) : refl S x = x := rfl

/-- Inverse of a right normal band equivalence. -/
@[expose] def symm (e : RightNormalBandEquiv S T) : RightNormalBandEquiv T S where
  toEquiv := e.toEquiv.symm
  map_mul' x y := by
    apply EquivLike.injective e
    change e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y)
    rw [e.map_mul', e.right_inv, e.right_inv, e.right_inv]

@[simp, grind =] theorem symm_symm (e : RightNormalBandEquiv S T) : e.symm.symm = e :=
  ext_fun fun _ ↦ rfl

@[simp, grind =] theorem symm_apply_apply (e : RightNormalBandEquiv S T) (x : S) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : RightNormalBandEquiv S T) (y : T) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of right normal band equivalences. -/
@[expose] def trans (e₁ : RightNormalBandEquiv R S) (e₂ : RightNormalBandEquiv S T) :
    RightNormalBandEquiv R T where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mul' x y := by
    change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y)
    rw [map_mul, map_mul]

@[simp, grind =] theorem trans_apply (e₁ : RightNormalBandEquiv R S)
    (e₂ : RightNormalBandEquiv S T) (x : R) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem toHom_trans (e₁ : RightNormalBandEquiv R S) (e₂ : RightNormalBandEquiv S T) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

@[simp] theorem toHom_comp_symm (e : RightNormalBandEquiv S T) :
    e.toHom.comp e.symm.toHom = RightNormalBandHom.id T :=
  RightNormalBandHom.ext_fun e.apply_symm_apply

@[simp] theorem symm_toHom_comp (e : RightNormalBandEquiv S T) :
    e.symm.toHom.comp e.toHom = RightNormalBandHom.id S :=
  RightNormalBandHom.ext_fun e.symm_apply_apply

/-- Construct a `RightNormalBandEquiv` from mutually inverse `RightNormalBandHom`s. -/
@[expose] def ofHomInverse (f : RightNormalBandHom S T) (g : RightNormalBandHom T S)
    (hleft : g.comp f = RightNormalBandHom.id S)
    (hright : f.comp g = RightNormalBandHom.id T) : RightNormalBandEquiv S T where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun hleft x
  right_inv y := DFunLike.congr_fun hright y
  map_mul' := map_mul f

@[simp, grind =] theorem ofHomInverse_apply (f : RightNormalBandHom S T)
    (g : RightNormalBandHom T S) (hleft : g.comp f = RightNormalBandHom.id S)
    (hright : f.comp g = RightNormalBandHom.id T) (x : S) :
    ofHomInverse f g hleft hright x = f x := rfl

@[simp, grind =] theorem ofHomInverse_symm_apply (f : RightNormalBandHom S T)
    (g : RightNormalBandHom T S) (hleft : g.comp f = RightNormalBandHom.id S)
    (hright : f.comp g = RightNormalBandHom.id T) (y : T) :
    (ofHomInverse f g hleft hright).symm y = g y := rfl

end Ops

@[simp] theorem toHom_refl (S : Type*) [Mul S] : (refl S).toHom = RightNormalBandHom.id S := rfl

end RightNormalBandEquiv

/-- The category of right normal bands and their homomorphisms. -/
structure RightNormalBandCat : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The right normal band structure on `carrier`. -/
  [str : RightNormalBand carrier]

attribute [instance] RightNormalBandCat.str

namespace RightNormalBandCat

open CategoryTheory

/-- Coercion from an object of `RightNormalBandCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort RightNormalBandCat.{u} (Type u) :=
  ⟨RightNormalBandCat.carrier⟩

attribute [coe] RightNormalBandCat.carrier

/-- Bundle a right normal band as an object of `RightNormalBandCat`. -/
abbrev of (S : Type u) [RightNormalBand S] : RightNormalBandCat.{u} := ⟨S⟩

/-- Underlying carrier of `RightNormalBandCat.of S`. -/
theorem coe_of (S : Type u) [RightNormalBand S] : (of S : Type u) = S := rfl

/-- Category structure on `RightNormalBandCat` with `RightNormalBandHom` morphisms. -/
instance instLargeCategory : LargeCategory.{u} RightNormalBandCat.{u} where
  Hom S T := RightNormalBandHom S T
  id S := RightNormalBandHom.id S
  comp f g := g.comp f
  id_comp _ := RightNormalBandHom.comp_id _
  comp_id _ := RightNormalBandHom.id_comp _
  assoc _ _ _ := RightNormalBandHom.comp_assoc _ _ _

/-- Identity morphism in `RightNormalBandCat` as a `RightNormalBandHom`. -/
@[simp, grind =] theorem id_eq (S : RightNormalBandCat.{u}) :
    (𝟙 S : S ⟶ S) = RightNormalBandHom.id S := rfl

/-- Composition in `RightNormalBandCat` as `RightNormalBandHom.comp`. -/
@[simp, grind =] theorem comp_eq {R S T : RightNormalBandCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    f ≫ g = g.comp f := rfl

/-- Build an isomorphism in `RightNormalBandCat` from a `RightNormalBandEquiv`. -/
@[expose] def isoOfEquiv {S T : Type u} [RightNormalBand S] [RightNormalBand T]
    (e : RightNormalBandEquiv S T) : of S ≅ of T where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := e.symm_toHom_comp
  inv_hom_id := e.toHom_comp_symm

@[simp, grind =] theorem isoOfEquiv_hom {S T : Type u} [RightNormalBand S] [RightNormalBand T]
    (e : RightNormalBandEquiv S T) : (isoOfEquiv e).hom = e.toHom := rfl

@[simp, grind =] theorem isoOfEquiv_inv {S T : Type u} [RightNormalBand S] [RightNormalBand T]
    (e : RightNormalBandEquiv S T) : (isoOfEquiv e).inv = e.symm.toHom := rfl

/-- Extract a `RightNormalBandEquiv` from an isomorphism in `RightNormalBandCat`. -/
@[expose] def equivOfIso {S T : RightNormalBandCat.{u}} (i : S ≅ T) : RightNormalBandEquiv S T :=
  RightNormalBandEquiv.ofHomInverse i.hom i.inv i.hom_inv_id i.inv_hom_id

@[simp, grind =] theorem equivOfIso_toHom {S T : RightNormalBandCat.{u}} (i : S ≅ T) :
    (equivOfIso i).toHom = i.hom := rfl

@[simp, grind =] theorem equivOfIso_symm_toHom {S T : RightNormalBandCat.{u}} (i : S ≅ T) :
    (equivOfIso i).symm.toHom = i.inv := rfl

@[simp] theorem equivOfIso_isoOfEquiv {S T : Type u} [RightNormalBand S] [RightNormalBand T]
    (e : RightNormalBandEquiv S T) : equivOfIso (isoOfEquiv e) = e :=
  RightNormalBandEquiv.ext_fun fun _ ↦ rfl

@[simp] theorem isoOfEquiv_equivOfIso {S T : RightNormalBandCat.{u}} (i : S ≅ T) :
    isoOfEquiv (equivOfIso i) = i :=
  CategoryTheory.Iso.ext (RightNormalBandHom.ext_fun fun _ ↦ rfl)

end RightNormalBandCat

/-! ### Canonical constructions and nontrivial separation witnesses -/

/-- Every meet-semilattice `(E, ⊓)` is a (commutative) right normal band.
Declared as `@[instance_reducible] def` (not a global `instance`) to avoid `Mul`/`Semigroup`
diamonds on types with an existing multiplication. -/
@[expose, instance_reducible]
def SemilatticeInf.toRightNormalBand (E : Type*) [SemilatticeInf E] : RightNormalBand E where
  toSemigroup := { mul := (· ⊓ ·), mul_assoc := inf_assoc }
  mul_idem := inf_idem
  mul_right_comm_band x y z := by
    change x ⊓ y ⊓ z = y ⊓ x ⊓ z
    rw [inf_comm x y]

/-- Multiplication in `SemilatticeInf.toRightNormalBand E` is binary meet. -/
theorem SemilatticeInf.toRightNormalBand_mul {E : Type*} [SemilatticeInf E] (x y : E) :
    @HMul.hMul E E E (@instHMul E (SemilatticeInf.toRightNormalBand E).toSemigroup.toMul) x y =
      x ⊓ y := rfl

/-- On a meet-semilattice viewed as a right normal band, Green's $\mathcal{R}$-relation is
equality. -/
theorem SemilatticeInf.toRightNormalBand_greensR_iff {E : Type*} [SemilatticeInf E] {x y : E} :
    @RightNormalBand.GreensR E (SemilatticeInf.toRightNormalBand E).toSemigroup.toMul x y ↔
      x = y := by
  change (x ⊓ y = y ∧ y ⊓ x = x) ↔ x = y
  rw [inf_eq_right, inf_eq_right]
  exact ⟨fun ⟨hyx, hxy⟩ ↦ le_antisymm hxy hyx, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- On a meet-semilattice viewed as a right normal band, the natural partial order agrees with
the semilattice order. -/
theorem SemilatticeInf.toRightNormalBand_natLE_iff {E : Type*} [SemilatticeInf E] {x y : E} :
    @RightNormalBand.NatLE E (SemilatticeInf.toRightNormalBand E).toSemigroup.toMul x y ↔
      x ≤ y := by
  change x = x ⊓ y ↔ x ≤ y
  exact left_eq_inf

/-- Every pair of elements in a meet-semilattice viewed as a right normal band is compatible. -/
theorem SemilatticeInf.toRightNormalBand_compatible {E : Type*} [SemilatticeInf E] (x y : E) :
    @RightNormalBand.Compatible E (SemilatticeInf.toRightNormalBand E).toSemigroup.toMul x y :=
  inf_comm x y

/-- The equality relation is a semilattice congruence on any meet-semilattice viewed as a right
normal band. -/
theorem SemilatticeInf.toRightNormalBand_isSemilatticeCongr_bot (E : Type*) [SemilatticeInf E] :
    @RightNormalBand.IsSemilatticeCongr E (SemilatticeInf.toRightNormalBand E).toSemigroup.toMul
      (⊥ : Setoid E) := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy ↦ ?_, fun x y ↦ inf_comm x y⟩
  change x₁ = x₂ at hx; change y₁ = y₂ at hy; change x₁ ⊓ y₁ = x₂ ⊓ y₂
  rw [hx, hy]

/-- Wrapper equipping any type `α` with the right zero band multiplication `x * y = y`. -/
@[ext]
structure RightZeroBand (α : Type*) where
  /-- The underlying element of `α`. -/
  val : α

namespace RightZeroBand

/-- The right zero band structure (`x * y = y`) on `RightZeroBand α`. -/
instance instRightNormalBand (α : Type*) : RightNormalBand (RightZeroBand α) where
  toSemigroup := { mul := fun _ y ↦ y, mul_assoc := fun _ _ _ ↦ rfl }
  mul_idem _ := rfl
  mul_right_comm_band _ _ _ := rfl

@[grind =] theorem mul_def {α : Type*} (x y : RightZeroBand α) : x * y = y := rfl

/-- `RightZeroBand α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (RightZeroBand α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg RightZeroBand.val h)⟩⟩

/-- Any two elements of a right zero band are $\mathcal{R}$-equivalent. -/
theorem greensR_all {α : Type*} (x y : RightZeroBand α) : RightNormalBand.GreensR x y :=
  ⟨rfl, rfl⟩

@[grind =] theorem natLE_iff {α : Type*} {x y : RightZeroBand α} :
    RightNormalBand.NatLE x y ↔ x = y := Iff.rfl

@[grind =] theorem compatible_iff {α : Type*} {x y : RightZeroBand α} :
    RightNormalBand.Compatible x y ↔ x = y := eq_comm

/-- The $\gamma$-quotient of any right zero band is a subsingleton. -/
instance instSubsingletonQuotient (α : Type*) :
    Subsingleton (RightNormalBand.Quotient (RightZeroBand α)) where
  allEq q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y => exact RightNormalBand.proj_eq_iff.mpr (greensR_all x y)

end RightZeroBand

/-- Default object `RightNormalBandCat.of (RightZeroBand PUnit)` in `RightNormalBandCat`. -/
instance RightNormalBandCat.instInhabited : Inhabited RightNormalBandCat.{u} :=
  ⟨RightNormalBandCat.of (RightZeroBand PUnit.{u + 1})⟩

namespace RightNormalBand

/-- Separation witness on the nontrivial right zero band `RightZeroBand Bool`: there exist distinct
elements that are $\mathcal{R}$-equivalent yet neither compatible nor comparable in the natural
partial order. -/
theorem exists_ne_greensR_and_not_compatible :
    ∃ x y : RightZeroBand Bool,
      x ≠ y ∧ GreensR x y ∧ ¬ Compatible x y ∧ ¬ NatLE x y := by
  refine ⟨⟨false⟩, ⟨true⟩, (fun h ↦ by cases h), RightZeroBand.greensR_all _ _, ?_, ?_⟩
  · intro h; cases congrArg RightZeroBand.val h
  · intro h; cases congrArg RightZeroBand.val h

/-- Negative witness for `IsSemilatticeCongr`: on the nontrivial right normal band
`RightZeroBand Bool`, the equality setoid `⊥` is not a semilattice congruence. -/
theorem not_isSemilatticeCongr_eqSetoid :
    ¬ IsSemilatticeCongr (⊥ : Setoid (RightZeroBand Bool)) := by
  intro hc
  have hcomm := hc.2 ⟨false⟩ ⟨true⟩
  change (⟨true⟩ : RightZeroBand Bool) = ⟨false⟩ at hcomm
  cases hcomm

/-- Separation witness on the nontrivial meet-semilattice `Bool` viewed as a right normal band:
there exist distinct elements that are compatible and comparable in the natural partial order,
yet not $\mathcal{R}$-equivalent. -/
theorem exists_ne_compatible_natLE_and_not_greensR :
    let _ : RightNormalBand Bool := SemilatticeInf.toRightNormalBand Bool
    ∃ x y : Bool, x ≠ y ∧ Compatible x y ∧ NatLE x y ∧ ¬ GreensR x y := by
  let _ : RightNormalBand Bool := SemilatticeInf.toRightNormalBand Bool
  refine ⟨false, true, Bool.false_ne_true,
    SemilatticeInf.toRightNormalBand_compatible false true,
    SemilatticeInf.toRightNormalBand_natLE_iff.mpr (by decide), ?_⟩
  intro h
  exact Bool.false_ne_true (SemilatticeInf.toRightNormalBand_greensR_iff.mp h)

/-- Positive witness for `IsSemilatticeCongr`: on the nontrivial meet-semilattice `Bool` viewed
as a right normal band, the equality setoid `⊥` is a semilattice congruence. -/
theorem isSemilatticeCongr_bot_bool :
    let _ : RightNormalBand Bool := SemilatticeInf.toRightNormalBand Bool
    IsSemilatticeCongr (⊥ : Setoid Bool) :=
  SemilatticeInf.toRightNormalBand_isSemilatticeCongr_bot Bool

end RightNormalBand

end PaperLib
