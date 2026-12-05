module

public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Kakutani–Krein–Yosida Representation for Archimedean Riesz Spaces with Order Units

This module develops the Kakutani–Krein–Yosida representation theorem for Archimedean real vector
lattices (Riesz spaces) equipped with a strong order unit:

1. **Principal Riesz ideals (`principalRieszIdeal`)**: for any element `e` of a Riesz space `E`,
   the submodule `{x : E | ∃ n : ℕ, |x| ≤ n • |e|}` inherits a Riesz-space structure (`Lattice`,
   `IsOrderedAddMonoid`, `PosSMulMono ℝ`), preserves `Archimedean`, and admits `⟨|e|, ...⟩` (and
   `⟨e, ...⟩` when `0 ≤ e`) as a strong order unit (`Order.IsStrongOrderUnit`).
2. **Unit Riesz spectrum (`UnitRieszSpectrum E e`)**: the space of unital Riesz homomorphisms
   `φ : E →ₗ[ℝ] ℝ` satisfying `φ (x ⊔ y) = max (φ x) (φ y)` and `φ e = 1`, endowed with the
   weak$^*$ topology induced from `E → ℝ`. It is always Hausdorff (`T2Space`), and whenever
   `Order.IsStrongOrderUnit e`, Tychonoff's theorem yields `CompactSpace (UnitRieszSpectrum E e)`.
3. **Kakutani–Krein–Yosida representation (`yosidaUnitHom`)**: the canonical evaluation map
   `E →ₗ[ℝ] C(UnitRieszSpectrum E e, ℝ)` sending `x` to `φ ↦ φ x` is a unital Riesz
   homomorphism (`yosidaUnitHom_one`, `yosidaUnitHom_sup`, `yosidaUnitHom_inf`,
   `yosidaUnitHom_abs`), is injective and order-reflecting when `E` is Archimedean
   (`yosidaUnitHom_injective`, `yosidaUnitHom_nonneg_iff`) via prime $\ell$-ideal separation and
   Dedekind cuts in totally ordered quotient Riesz spaces, and has uniform norm-dense range
   (`denseRange_yosidaUnitHom`) by the lattice Stone–Weierstrass theorem, yielding a surjective
   linear lattice isometry `yosidaUnitEquiv` for complete abstract `M`-spaces with unit.

## Main declarations

- `principalRieszIdeal`, `principalRieszIdeal_def`, `mem_principalRieszIdeal_iff`,
  `mem_principalRieszIdeal_self`, `abs_mem_principalRieszIdeal_self`,
  `principalRieszIdeal_eq_top_of_isStrongOrderUnit`, `principalRieszIdeal.instLattice`,
  `principalRieszIdeal.instIsOrderedAddMonoid`, `principalRieszIdeal.instPosSMulMono`,
  `principalRieszIdeal.instArchimedean`, `principalRieszIdeal.isStrongOrderUnit_abs_unit`,
  `principalRieszIdeal.isStrongOrderUnit_unit`: principal Riesz ideals and inherited order-unit
  structures.
- `UnitRieszSpectrum`, `UnitRieszSpectrum.instT2Space`,
  `UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit`,
  `UnitRieszSpectrum.nonempty_of_archimedean`, `UnitRieszSpectrum.unique_real_one`: weak$^*$-compact
  Hausdorff unit Riesz spectrum and non-vacuity witnesses.
- `yosidaUnitHom`, `yosidaUnitHom_one`, `yosidaUnitHom_sup`, `yosidaUnitHom_inf`,
  `yosidaUnitHom_abs`, `exists_unitRieszSpectrum_pos_of_pos`, `yosidaUnitHom_injective`,
  `yosidaUnitHom_nonneg_iff`, `yosidaUnitHom_le_iff`, `denseRange_yosidaUnitHom`,
  `norm_yosidaUnitHom_le_iff`, `yosidaUnitEquiv`: Kakutani–Krein–Yosida representation theorem.
-/

@[expose] public section

open Filter Function Order Set Topology

section ScalarOrderHelpers

private lemma smul_sup_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 ≤ c) (x y : E) :
    c • (x ⊔ y) = (c • x) ⊔ (c • y) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · refine le_antisymm ?_ (sup_le (smul_le_smul_of_nonneg_left le_sup_left hc)
      (smul_le_smul_of_nonneg_left le_sup_right hc))
    have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc
    have hx : x ≤ c⁻¹ • ((c • x) ⊔ (c • y)) :=
      calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hpos.ne' x).symm
        _ ≤ c⁻¹ • ((c • x) ⊔ (c • y)) := smul_le_smul_of_nonneg_left le_sup_left hinv
    have hy : y ≤ c⁻¹ • ((c • x) ⊔ (c • y)) :=
      calc y = c⁻¹ • (c • y) := (inv_smul_smul₀ hpos.ne' y).symm
        _ ≤ c⁻¹ • ((c • x) ⊔ (c • y)) := smul_le_smul_of_nonneg_left le_sup_right hinv
    calc c • (x ⊔ y) ≤ c • (c⁻¹ • ((c • x) ⊔ (c • y))) :=
          smul_le_smul_of_nonneg_left (sup_le hx hy) hc
      _ = (c • x) ⊔ (c • y) := smul_inv_smul₀ hpos.ne' _

private lemma abs_smul_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 ≤ c) (x : E) :
    |c • x| = c • |x| := by
  rw [abs, abs, smul_sup_of_nonneg hc, smul_neg]

private lemma abs_smul_real {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] (c : ℝ) (x : E) :
    |c • x| = |c| • |x| := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, abs_smul_of_nonneg hc]
  · have hneg : 0 ≤ -c := neg_nonneg.mpr hc
    rw [abs_of_nonpos hc, ← abs_neg (c • x), ← neg_smul, abs_smul_of_nonneg hneg]

private lemma smul_le_smul_of_nonneg_right' {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {a b : ℝ} (hab : a ≤ b)
    {x : E} (hx : 0 ≤ x) : a • x ≤ b • x := by
  have h : 0 ≤ (b - a) • x := smul_nonneg (sub_nonneg.mpr hab) hx
  rw [sub_smul, sub_nonneg] at h
  exact h

private lemma abs_sup_le_sup_abs {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x y : E) : |x ⊔ y| ≤ |x| ⊔ |y| := by
  refine sup_le (sup_le ((le_abs_self x).trans le_sup_left) ((le_abs_self y).trans le_sup_right)) ?_
  rw [neg_sup]
  exact inf_le_of_left_le ((neg_le_abs x).trans le_sup_left)

private lemma abs_inf_le_sup_abs {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (x y : E) : |x ⊓ y| ≤ |x| ⊔ |y| := by
  have h : x ⊓ y = -((-x) ⊔ (-y)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [h, abs_neg]
  simpa only [abs_neg] using abs_sup_le_sup_abs (-x) (-y)

end ScalarOrderHelpers

/-! ### 1. Principal Riesz Ideals -/

section PrincipalRieszIdeal

variable (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- The **principal Riesz ideal** generated by `e : E` in a Riesz space `E`, consisting of all
elements `x : E` dominated in absolute value by a natural multiple `n • |e|`. -/
def principalRieszIdeal (e : E) : Submodule ℝ E where
  carrier := {x : E | ∃ n : ℕ, |x| ≤ n • |e|}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (abs_add_le x y).trans ((add_le_add hm hn).trans_eq (add_nsmul |e| m n).symm)⟩
  smul_mem' c {x} := by
    rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := exists_nat_ge |c|
    refine ⟨m * n, ?_⟩
    calc |c • x| = |c| • |x| := abs_smul_real c x
      _ ≤ (m : ℝ) • |x| := smul_le_smul_of_nonneg_right' hm (abs_nonneg x)
      _ = m • |x| := Nat.cast_smul_eq_nsmul ℝ m |x|
      _ ≤ m • (n • |e|) := nsmul_le_nsmul_right hn m
      _ = (m * n) • |e| := (mul_nsmul' |e| m n).symm

/-- Definitional unfolding of `principalRieszIdeal E e`. -/
lemma principalRieszIdeal_def (e : E) : principalRieszIdeal E e =
    { carrier := {x : E | ∃ n : ℕ, |x| ≤ n • |e|}
      zero_mem' := (principalRieszIdeal E e).zero_mem'
      add_mem' := (principalRieszIdeal E e).add_mem'
      smul_mem' := (principalRieszIdeal E e).smul_mem' } := rfl

variable {E}

/-- Membership characterization of `principalRieszIdeal E e`. -/
@[simp, grind =]
theorem mem_principalRieszIdeal_iff {e x : E} :
    x ∈ principalRieszIdeal E e ↔ ∃ n : ℕ, |x| ≤ n • |e| := Iff.rfl

/-- The underlying `AddSubgroup` of `principalRieszIdeal E e` coincides with
`AddSubgroup.principalLatticeIdeal e`. -/
lemma toAddSubgroup_principalRieszIdeal (e : E) :
    (principalRieszIdeal E e).toAddSubgroup = AddSubgroup.principalLatticeIdeal e := by
  ext x; rfl

/-- The generator `e` belongs to `principalRieszIdeal E e`. -/
theorem mem_principalRieszIdeal_self (e : E) : e ∈ principalRieszIdeal E e :=
  mem_principalRieszIdeal_iff.mpr ⟨1, by rw [one_nsmul]⟩

/-- The absolute value `|e|` belongs to `principalRieszIdeal E e`. -/
theorem abs_mem_principalRieszIdeal_self (e : E) : |e| ∈ principalRieszIdeal E e :=
  mem_principalRieszIdeal_iff.mpr ⟨1, by rw [one_nsmul, abs_abs]⟩

/-- When `e` is a strong order unit of `E`, `principalRieszIdeal E e = ⊤`. -/
theorem principalRieszIdeal_eq_top_of_isStrongOrderUnit {e : E} (he : Order.IsStrongOrderUnit e) :
    principalRieszIdeal E e = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, hn⟩ := he.2 x
  exact mem_principalRieszIdeal_iff.mpr ⟨n, by rwa [abs_of_nonneg he.1]⟩

namespace principalRieszIdeal

/-- Order-solidity of `principalRieszIdeal E e`: `|x| ≤ |y|` and `y ∈ principalRieszIdeal E e`
imply `x ∈ principalRieszIdeal E e`. -/
theorem mem_of_abs_le {e x y : E} (hxy : |x| ≤ |y|) (hy : y ∈ principalRieszIdeal E e) :
    x ∈ principalRieszIdeal E e := by
  obtain ⟨n, hn⟩ := mem_principalRieszIdeal_iff.mp hy
  exact mem_principalRieszIdeal_iff.mpr ⟨n, hxy.trans hn⟩

/-- `principalRieszIdeal E e` is closed under absolute values. -/
theorem abs_mem {e x : E} (hx : x ∈ principalRieszIdeal E e) :
    |x| ∈ principalRieszIdeal E e :=
  mem_of_abs_le (by rw [abs_abs]) hx

/-- `principalRieszIdeal E e` is closed under binary joins `⊔`. -/
theorem sup_mem {e x y : E} (hx : x ∈ principalRieszIdeal E e) (hy : y ∈ principalRieszIdeal E e) :
    x ⊔ y ∈ principalRieszIdeal E e := by
  obtain ⟨m, hm⟩ := mem_principalRieszIdeal_iff.mp hx
  obtain ⟨n, hn⟩ := mem_principalRieszIdeal_iff.mp hy
  refine mem_principalRieszIdeal_iff.mpr ⟨max m n, (abs_sup_le_sup_abs x y).trans (sup_le ?_ ?_)⟩
  · exact hm.trans (nsmul_le_nsmul_left (abs_nonneg e) (le_max_left m n))
  · exact hn.trans (nsmul_le_nsmul_left (abs_nonneg e) (le_max_right m n))

/-- `principalRieszIdeal E e` is closed under binary meets `⊓`. -/
theorem inf_mem {e x y : E} (hx : x ∈ principalRieszIdeal E e) (hy : y ∈ principalRieszIdeal E e) :
    x ⊓ y ∈ principalRieszIdeal E e := by
  obtain ⟨m, hm⟩ := mem_principalRieszIdeal_iff.mp hx
  obtain ⟨n, hn⟩ := mem_principalRieszIdeal_iff.mp hy
  refine mem_principalRieszIdeal_iff.mpr ⟨max m n, (abs_inf_le_sup_abs x y).trans (sup_le ?_ ?_)⟩
  · exact hm.trans (nsmul_le_nsmul_left (abs_nonneg e) (le_max_left m n))
  · exact hn.trans (nsmul_le_nsmul_left (abs_nonneg e) (le_max_right m n))

instance instMax (e : E) : Max (principalRieszIdeal E e) :=
  ⟨fun x y ↦ ⟨x.1 ⊔ y.1, sup_mem x.2 y.2⟩⟩

instance instMin (e : E) : Min (principalRieszIdeal E e) :=
  ⟨fun x y ↦ ⟨x.1 ⊓ y.1, inf_mem x.2 y.2⟩⟩

/-- Induced `Lattice` structure on `principalRieszIdeal E e`. -/
instance instLattice (e : E) : Lattice (principalRieszIdeal E e) :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, norm_cast] lemma coe_sup {e : E} (x y : principalRieszIdeal E e) :
    ((x ⊔ y : principalRieszIdeal E e) : E) = (x : E) ⊔ (y : E) := rfl

@[simp, norm_cast] lemma coe_inf {e : E} (x y : principalRieszIdeal E e) :
    ((x ⊓ y : principalRieszIdeal E e) : E) = (x : E) ⊓ (y : E) := rfl

@[simp, norm_cast] lemma coe_abs {e : E} (x : principalRieszIdeal E e) :
    ((|x| : principalRieszIdeal E e) : E) = |(x : E)| := rfl

/-- Translation-invariant ordered additive monoid structure inherited by
`principalRieszIdeal E e`. -/
instance instIsOrderedAddMonoid (e : E) : IsOrderedAddMonoid (principalRieszIdeal E e) :=
  Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl

/-- Nonnegative scalar monotonicity inherited by `principalRieszIdeal E e`. -/
instance instPosSMulMono (e : E) : PosSMulMono ℝ (principalRieszIdeal E e) :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

/-- Every principal Riesz ideal of an `Archimedean` Riesz space is `Archimedean`. -/
instance instArchimedean [Archimedean E] (e : E) : Archimedean (principalRieszIdeal E e) where
  arch x y hy := by
    obtain ⟨n, hn⟩ := Archimedean.arch (x : E) (Subtype.coe_lt_coe.mpr hy)
    exact ⟨n, Subtype.coe_le_coe.mp hn⟩

/-- In `principalRieszIdeal E e`, the element `⟨|e|, ...⟩` is always a strong order unit. -/
theorem isStrongOrderUnit_abs_unit (e : E) :
    Order.IsStrongOrderUnit (⟨|e|, abs_mem_principalRieszIdeal_self e⟩ : principalRieszIdeal E e) :=
  ⟨Subtype.coe_le_coe.mp (abs_nonneg e), fun x ↦ by
    obtain ⟨n, hn⟩ := mem_principalRieszIdeal_iff.mp x.2
    exact ⟨n, Subtype.coe_le_coe.mp hn⟩⟩

/-- When `0 ≤ e`, the generator `⟨e, ...⟩` is a strong order unit of `principalRieszIdeal E e`. -/
theorem isStrongOrderUnit_unit {e : E} (he : 0 ≤ e) :
    Order.IsStrongOrderUnit (⟨e, mem_principalRieszIdeal_self e⟩ : principalRieszIdeal E e) :=
  ⟨Subtype.coe_le_coe.mp he, fun x ↦ by
    obtain ⟨n, hn⟩ := mem_principalRieszIdeal_iff.mp x.2
    exact ⟨n, Subtype.coe_le_coe.mp (by simpa [abs_of_nonneg he] using hn)⟩⟩

end principalRieszIdeal

end PrincipalRieszIdeal

/-! ### 2. Unit Riesz Spectrum and Weak$^*$ Compactness -/

/-- A **unital Riesz character** on a Riesz space `E` with distinguished unit `e : E`: an
`ℝ`-linear lattice homomorphism `φ : E →ₗ[ℝ] ℝ` normalized by `φ e = 1`. The collection of all
such characters carries the weak$^*$ topology induced from `E → ℝ`. -/
@[ext]
structure UnitRieszSpectrum (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (e : E) extends E →ₗ[ℝ] ℝ where
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : E, toLinearMap (x ⊔ y) = max (toLinearMap x) (toLinearMap y)
  /-- Normalization at the distinguished unit `e`. -/
  map_unit' : toLinearMap e = 1

namespace UnitRieszSpectrum

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] {e : E}

instance instFunLike : FunLike (UnitRieszSpectrum E e) E ℝ where
  coe φ := φ.toLinearMap
  coe_injective
    | ⟨f, _, _⟩, ⟨g, _, _⟩, h => by
      have hfg : f = g := DFunLike.coe_injective h
      subst hfg; rfl

@[ext] lemma ext_apply {φ ψ : UnitRieszSpectrum E e} (h : ∀ x : E, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] lemma coe_toLinearMap (φ : UnitRieszSpectrum E e) : (φ.toLinearMap : E → ℝ) = φ := rfl

@[simp] lemma map_add (φ : UnitRieszSpectrum E e) (x y : E) : φ (x + y) = φ x + φ y :=
  φ.toLinearMap.map_add x y

@[simp] lemma map_smul (φ : UnitRieszSpectrum E e) (c : ℝ) (x : E) : φ (c • x) = c * φ x :=
  φ.toLinearMap.map_smul c x

@[simp] lemma map_sup (φ : UnitRieszSpectrum E e) (x y : E) : φ (x ⊔ y) = max (φ x) (φ y) :=
  φ.map_sup' x y

@[simp] lemma map_unit (φ : UnitRieszSpectrum E e) : φ e = 1 := φ.map_unit'

@[simp] lemma map_zero (φ : UnitRieszSpectrum E e) : φ 0 = 0 := φ.toLinearMap.map_zero

@[simp] lemma map_neg (φ : UnitRieszSpectrum E e) (x : E) : φ (-x) = -φ x :=
  φ.toLinearMap.map_neg x

@[simp] lemma map_sub (φ : UnitRieszSpectrum E e) (x y : E) : φ (x - y) = φ x - φ y :=
  φ.toLinearMap.map_sub x y

@[simp] lemma map_inf (φ : UnitRieszSpectrum E e) (x y : E) : φ (x ⊓ y) = min (φ x) (φ y) := by
  have h : x ⊓ y = -((-x) ⊔ (-y)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [h, map_neg, map_sup, map_neg, map_neg]
  simp only [min_def, max_def]; split_ifs <;> linarith

@[simp] lemma map_abs (φ : UnitRieszSpectrum E e) (x : E) : φ |x| = |φ x| := by
  rw [abs, map_sup, map_neg, abs_eq_max_neg]

@[simp] lemma map_posPart (φ : UnitRieszSpectrum E e) (x : E) : φ x⁺ = (φ x)⁺ := by
  rw [posPart_def, map_sup, map_zero]; rfl

@[simp] lemma map_negPart (φ : UnitRieszSpectrum E e) (x : E) : φ x⁻ = (φ x)⁻ := by
  rw [negPart_def, map_sup, map_neg, map_zero]; rfl

/-- Every unital Riesz character is monotone. -/
theorem monotone (φ : UnitRieszSpectrum E e) : Monotone φ := fun x y hxy ↦ by
  have h : max (φ x) (φ y) = φ y := by rw [← φ.map_sup, sup_eq_right.mpr hxy]
  exact max_eq_right_iff.mp h

/-- If `|x| ≤ n • e`, then `|φ x| ≤ n` for every `φ : UnitRieszSpectrum E e`. -/
theorem abs_apply_le_of_abs_le_nsmul (φ : UnitRieszSpectrum E e) {x : E} {n : ℕ}
    (hx : |x| ≤ n • e) : |φ x| ≤ (n : ℝ) := by
  calc |φ x| = φ |x| := (φ.map_abs x).symm
    _ ≤ φ (n • e) := φ.monotone hx
    _ = (n : ℝ) := by rw [← Nat.cast_smul_eq_nsmul ℝ n e, φ.map_smul, φ.map_unit, mul_one]

/-- Weak$^*$ topology on `UnitRieszSpectrum E e`, induced from the product space `E → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (UnitRieszSpectrum E e) :=
  TopologicalSpace.induced (DFunLike.coe : UnitRieszSpectrum E e → (E → ℝ)) inferInstance

lemma isInducing_coe :
    Topology.IsInducing (DFunLike.coe : UnitRieszSpectrum E e → (E → ℝ)) := ⟨rfl⟩

theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → UnitRieszSpectrum E e} :
    Continuous g ↔ ∀ x : E, Continuous fun t ↦ g t x := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

@[continuity, fun_prop]
theorem continuous_eval (e : E) (x : E) :
    Continuous fun φ : UnitRieszSpectrum E e ↦ φ x :=
  (continuous_apply x).comp isInducing_coe.continuous

instance instT2Space : T2Space (UnitRieszSpectrum E e) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- Whenever `e` is a strong order unit of `E`, `UnitRieszSpectrum E e` is weak$^*$-compact. -/
theorem compactSpace_of_isStrongOrderUnit (he : Order.IsStrongOrderUnit e) :
    CompactSpace (UnitRieszSpectrum E e) := by
  constructor
  rw [isInducing_coe.isCompact_iff, image_univ]
  choose n hn using he.2
  let box : Set (E → ℝ) := Set.pi Set.univ fun x : E ↦ Set.Icc (-(n x : ℝ)) (n x : ℝ)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Set.range (DFunLike.coe : UnitRieszSpectrum E e → (E → ℝ)) ⊆ box := by
    rintro _ ⟨φ, rfl⟩ x -
    exact abs_le.mp (φ.abs_apply_le_of_abs_le_nsmul (hn x))
  let S_unit : Set (E → ℝ) := {Φ | Φ e = 1}
  let S_add : Set (E → ℝ) := ⋂ (x : E) (y : E), {Φ | Φ (x + y) = Φ x + Φ y}
  let S_smul : Set (E → ℝ) := ⋂ (c : ℝ) (x : E), {Φ | Φ (c • x) = c * Φ x}
  let S_sup : Set (E → ℝ) := ⋂ (x : E) (y : E), {Φ | Φ (x ⊔ y) = max (Φ x) (Φ y)}
  have hrange : Set.range (DFunLike.coe : UnitRieszSpectrum E e → (E → ℝ)) =
      S_unit ∩ S_add ∩ S_smul ∩ S_sup := by
    ext Φ
    simp only [mem_range, S_unit, S_add, S_smul, S_sup, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨⟨⟨φ.map_unit, φ.map_add⟩, φ.map_smul⟩, φ.map_sup⟩
    · rintro ⟨⟨⟨h1, hadd⟩, hsmul⟩, hsup⟩
      refine ⟨⟨{ toFun := Φ, map_add' := hadd, map_smul' := hsmul }, hsup, h1⟩, rfl⟩
  have hclosed : IsClosed (Set.range (DFunLike.coe : UnitRieszSpectrum E e → (E → ℝ))) := by
    rw [hrange]
    refine (((isClosed_eq (continuous_apply e) continuous_const).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x ⊔ y)) ((continuous_apply x).max (continuous_apply y))
  exact hbox.of_isClosed_subset hclosed hsub

end Basic

end UnitRieszSpectrum

/-! ### 3. Kakutani–Krein–Yosida Representation Theorem -/

section DedekindCutQuotient

private noncomputable def dedekindCutFunctional {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    [LinearOrder Q] [IsOrderedAddMonoid Q] [PosSMulMono ℝ Q]
    {u₀ : Q} (hu₀ : Order.IsStrongOrderUnit u₀) (hu₀_pos : 0 < u₀) :
    UnitRieszSpectrum Q u₀ := by
  have hsmul_strict : StrictMono (fun r : ℝ ↦ r • u₀) := by
    intro r₁ r₂ hr
    have hd : 0 < r₂ - r₁ := sub_pos.mpr hr
    have hnn : 0 ≤ (r₂ - r₁) • u₀ := smul_nonneg hd.le hu₀_pos.le
    have hne : (r₂ - r₁) • u₀ ≠ 0 := fun h0 ↦ hu₀_pos.ne' <| by
      calc u₀ = (r₂ - r₁)⁻¹ • ((r₂ - r₁) • u₀) := (inv_smul_smul₀ hd.ne' u₀).symm
        _ = (r₂ - r₁)⁻¹ • 0 := by rw [h0]
        _ = 0 := smul_zero _
    have hpos : 0 < (r₂ - r₁) • u₀ := lt_of_le_of_ne hnn (Ne.symm hne)
    simpa [sub_smul] using add_lt_add_right hpos (r₁ • u₀)
  let S : Q → Set ℝ := fun z ↦ {r : ℝ | r • u₀ ≤ z}
  have hS_ne : ∀ z : Q, (S z).Nonempty := fun z ↦ by
    obtain ⟨n, hn⟩ := hu₀.2 z
    refine ⟨-(n : ℝ), ?_⟩
    dsimp only [S, Set.mem_ofPred_eq]
    have h1 : -(n • u₀) ≤ -|z| := neg_le_neg hn
    have h2 : -|z| ≤ z := neg_le.mp (neg_le_abs z)
    rw [neg_smul, Nat.cast_smul_eq_nsmul]
    exact h1.trans h2
  have hS_bdd : ∀ z : Q, BddAbove (S z) := fun z ↦ by
    obtain ⟨n, hn⟩ := hu₀.2 z
    refine ⟨(n : ℝ), fun r hr ↦ hsmul_strict.le_iff_le.mp ?_⟩
    calc r • u₀ ≤ z := hr
      _ ≤ |z| := le_abs_self z
      _ ≤ n • u₀ := hn
      _ = (n : ℝ) • u₀ := (Nat.cast_smul_eq_nsmul ℝ n u₀).symm
  let ψ : Q → ℝ := fun z ↦ sSup (S z)
  have hlt_cut : ∀ {z : Q} {r : ℝ}, r < ψ z → r • u₀ < z := fun {z r} hr ↦ by
    obtain ⟨r', hr'S, hrr'⟩ := (lt_csSup_iff (hS_bdd z) (hS_ne z)).mp hr
    exact (hsmul_strict hrr').trans_le hr'S
  have hcut_lt : ∀ {z : Q} {r : ℝ}, ψ z < r → z < r • u₀ := fun {z r} hr ↦ by
    by_contra hle
    rw [not_lt] at hle
    exact hr.not_ge (le_csSup (hS_bdd z) hle)
  have hψ_unit : ψ u₀ = 1 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le (hS_ne u₀) fun r (hr : r • u₀ ≤ u₀) ↦ hsmul_strict.le_iff_le.mp <| by
        simpa only [one_smul] using hr
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, h1, h2⟩ := exists_between hlt
      have hmem : r ∈ S u₀ := by
        dsimp only [S, Set.mem_ofPred_eq]
        simpa only [one_smul] using (hsmul_strict h2).le
      have hle : r ≤ ψ u₀ := le_csSup (hS_bdd u₀) hmem
      linarith
  have hψ_add : ∀ z₁ z₂ : Q, ψ (z₁ + z₂) = ψ z₁ + ψ z₂ := fun z₁ z₂ ↦ by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, h1, h2⟩ := exists_between hlt
      set ε : ℝ := (r - (ψ z₁ + ψ z₂)) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr h1)
      have hz₁ : z₁ < (ψ z₁ + ε) • u₀ := hcut_lt (lt_add_of_pos_right _ hε)
      have hz₂ : z₂ < (ψ z₂ + ε) • u₀ := hcut_lt (lt_add_of_pos_right _ hε)
      have hsum : z₁ + z₂ < r • u₀ := by
        have h : r = (ψ z₁ + ε) + (ψ z₂ + ε) := by simp [ε]; ring
        rw [h, add_smul]
        exact add_lt_add hz₁ hz₂
      have hle : ψ (z₁ + z₂) ≤ r := csSup_le (hS_ne (z₁ + z₂)) fun t (ht : t • u₀ ≤ z₁ + z₂) ↦
        hsmul_strict.le_iff_le.mp (ht.trans hsum.le)
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, h1, h2⟩ := exists_between hlt
      set ε : ℝ := (ψ z₁ + ψ z₂ - r) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr h2)
      have hz₁ : (ψ z₁ - ε) • u₀ < z₁ := hlt_cut (sub_lt_self _ hε)
      have hz₂ : (ψ z₂ - ε) • u₀ < z₂ := hlt_cut (sub_lt_self _ hε)
      have hsum : r • u₀ < z₁ + z₂ := by
        have h : r = (ψ z₁ - ε) + (ψ z₂ - ε) := by simp [ε]; ring
        rw [h, add_smul]
        exact add_lt_add hz₁ hz₂
      have hle : r ≤ ψ (z₁ + z₂) := le_csSup (hS_bdd (z₁ + z₂)) hsum.le
      linarith
  have hψ_neg : ∀ z : Q, ψ (-z) = -ψ z := fun z ↦ by
    have h0 : ψ (z + -z) = ψ z + ψ (-z) := hψ_add z (-z)
    have hzero : ψ 0 = 0 := by
      have h := hψ_add 0 0
      rw [add_zero] at h
      linarith
    rw [add_neg_cancel, hzero] at h0
    linarith
  have hψ_smul_pos : ∀ {c : ℝ}, 0 < c → ∀ z : Q, ψ (c • z) = c * ψ z := fun {c} hc z ↦ by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, h1, h2⟩ := exists_between hlt
      have hcr : ψ z < c⁻¹ * r := (lt_inv_mul_iff₀ hc).mpr h1
      have hz : z < (c⁻¹ * r) • u₀ := hcut_lt hcr
      have hcz_le : c • z ≤ r • u₀ := by
        calc c • z ≤ c • ((c⁻¹ * r) • u₀) := smul_le_smul_of_nonneg_left hz.le hc.le
          _ = r • u₀ := by rw [← mul_smul, mul_inv_cancel_left₀ hc.ne']
      have hcz_ne : c • z ≠ r • u₀ := fun heq ↦ hz.ne <| by
        calc z = c⁻¹ • (c • z) := (inv_smul_smul₀ hc.ne' z).symm
          _ = c⁻¹ • (r • u₀) := by rw [heq]
          _ = (c⁻¹ * r) • u₀ := by rw [← mul_smul]
      have hcz : c • z < r • u₀ := lt_of_le_of_ne hcz_le hcz_ne
      have hle : ψ (c • z) ≤ r := csSup_le (hS_ne (c • z)) fun t (ht : t • u₀ ≤ c • z) ↦
        hsmul_strict.le_iff_le.mp (ht.trans hcz.le)
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, h1, h2⟩ := exists_between hlt
      have hcr : c⁻¹ * r < ψ z := (inv_mul_lt_iff₀ hc).mpr h2
      have hz : (c⁻¹ * r) • u₀ < z := hlt_cut hcr
      have hmem : r • u₀ ≤ c • z :=
        calc r • u₀ = c • ((c⁻¹ * r) • u₀) := by rw [← mul_smul, mul_inv_cancel_left₀ hc.ne']
          _ ≤ c • z := smul_le_smul_of_nonneg_left hz.le hc.le
      have hle : r ≤ ψ (c • z) := le_csSup (hS_bdd (c • z)) hmem
      linarith
  have hψ_smul : ∀ (c : ℝ) (z : Q), ψ (c • z) = c * ψ z := fun c z ↦ by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hpos : 0 < -c := neg_pos.mpr hc
      have hneg : c • z = -((-c) • z) := by rw [neg_smul, neg_neg]
      rw [hneg, hψ_neg, hψ_smul_pos hpos, neg_mul, neg_neg]
    · simp only [zero_smul, zero_mul]
      have h := hψ_add 0 0; rw [add_zero] at h; linarith
    · exact hψ_smul_pos hc z
  have hψ_mono : Monotone ψ := fun z₁ z₂ hz ↦
    csSup_le_csSup (hS_bdd z₂) (hS_ne z₁) fun r hr ↦ hr.trans hz
  have hψ_sup : ∀ z₁ z₂ : Q, ψ (z₁ ⊔ z₂) = max (ψ z₁) (ψ z₂) := fun z₁ z₂ ↦ by
    rcases le_total z₁ z₂ with h | h
    · rw [sup_eq_right.mpr h, max_eq_right (hψ_mono h)]
    · rw [sup_eq_left.mpr h, max_eq_left (hψ_mono h)]
  exact
    { toFun := ψ
      map_add' := hψ_add
      map_smul' := hψ_smul
      map_sup' := hψ_sup
      map_unit' := hψ_unit }

end DedekindCutQuotient

section YosidaUnitRepresentation

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- The **Kakutani–Krein–Yosida representation map** `E →ₗ[ℝ] C(UnitRieszSpectrum E e, ℝ)` sending
each `x : E` to the continuous evaluation functional `φ ↦ φ x`. -/
def yosidaUnitHom (e : E) (_he : Order.IsStrongOrderUnit e) :
    E →ₗ[ℝ] C(UnitRieszSpectrum E e, ℝ) where
  toFun x := ⟨fun φ ↦ φ x, UnitRieszSpectrum.continuous_eval e x⟩
  map_add' x y := by ext φ; exact φ.map_add x y
  map_smul' c x := by ext φ; exact φ.map_smul c x

/-- Definitional unfolding of `yosidaUnitHom`. -/
lemma yosidaUnitHom_def (e : E) (he : Order.IsStrongOrderUnit e) :
    yosidaUnitHom e he =
      { toFun := fun x ↦ ⟨fun φ ↦ φ x, UnitRieszSpectrum.continuous_eval e x⟩
        map_add' := fun x y ↦ by ext φ; exact φ.map_add x y
        map_smul' := fun c x ↦ by ext φ; exact φ.map_smul c x } := rfl

/-- Pointwise evaluation of `yosidaUnitHom e he x` at `φ : UnitRieszSpectrum E e`. -/
@[simp, grind =]
lemma yosidaUnitHom_apply (e : E) (he : Order.IsStrongOrderUnit e) (x : E)
    (φ : UnitRieszSpectrum E e) : yosidaUnitHom e he x φ = φ x := rfl

/-- `yosidaUnitHom e he` sends the strong order unit `e` to the constant function `1`. -/
@[simp]
theorem yosidaUnitHom_one (e : E) (he : Order.IsStrongOrderUnit e) :
    yosidaUnitHom e he e = 1 := by
  ext φ; exact φ.map_unit

/-- `yosidaUnitHom e he` preserves binary joins `⊔`. -/
@[simp]
theorem yosidaUnitHom_sup (e : E) (he : Order.IsStrongOrderUnit e) (x y : E) :
    yosidaUnitHom e he (x ⊔ y) = yosidaUnitHom e he x ⊔ yosidaUnitHom e he y := by
  ext φ; exact φ.map_sup x y

/-- `yosidaUnitHom e he` preserves binary meets `⊓`. -/
@[simp]
theorem yosidaUnitHom_inf (e : E) (he : Order.IsStrongOrderUnit e) (x y : E) :
    yosidaUnitHom e he (x ⊓ y) = yosidaUnitHom e he x ⊓ yosidaUnitHom e he y := by
  ext φ; exact φ.map_inf x y

/-- `yosidaUnitHom e he` preserves absolute values `|·|`. -/
@[simp]
theorem yosidaUnitHom_abs (e : E) (he : Order.IsStrongOrderUnit e) (x : E) :
    yosidaUnitHom e he |x| = |yosidaUnitHom e he x| := by
  ext φ; exact φ.map_abs x

/-- `yosidaUnitHom e he` preserves positive parts `·⁺`. -/
@[simp]
theorem yosidaUnitHom_posPart (e : E) (he : Order.IsStrongOrderUnit e) (x : E) :
    yosidaUnitHom e he x⁺ = (yosidaUnitHom e he x)⁺ := by
  ext φ; exact φ.map_posPart x

/-- `yosidaUnitHom e he` preserves negative parts `·⁻`. -/
@[simp]
theorem yosidaUnitHom_negPart (e : E) (he : Order.IsStrongOrderUnit e) (x : E) :
    yosidaUnitHom e he x⁻ = (yosidaUnitHom e he x)⁻ := by
  ext φ; exact φ.map_negPart x

/-- `yosidaUnitHom e he` is monotone. -/
theorem yosidaUnitHom_monotone (e : E) (he : Order.IsStrongOrderUnit e) :
    Monotone (yosidaUnitHom e he) := fun _ _ hxy φ ↦ φ.monotone hxy

/-- **Strict Positivity Separation**: in an `Archimedean` Riesz space `E` with strong order unit
`e`, for every strictly positive element `0 < u` there exists a unital Riesz character
`φ : UnitRieszSpectrum E e` with `0 < φ u`. -/
theorem exists_unitRieszSpectrum_pos_of_pos [Archimedean E] {e : E} (he : Order.IsStrongOrderUnit e)
    {u : E} (hu : 0 < u) : ∃ φ : UnitRieszSpectrum E e, 0 < φ u := by
  classical
  obtain ⟨n₀, hn₀⟩ := Archimedean.arch e hu
  let n : ℕ := n₀ + 1
  have hn_pos : 0 < n := Nat.succ_pos n₀
  have he_lt : e < n • u := by
    have hlt : n₀ • u < n₀ • u + u := lt_add_of_pos_right _ hu
    rw [← succ_nsmul] at hlt
    exact hn₀.trans_lt hlt
  let w : E := (n • u - e)⁺
  have hw_eq : w = n • u - e := sup_eq_left.mpr (sub_nonneg.mpr he_lt.le)
  have hw_pos : 0 < w := by rw [hw_eq]; exact sub_pos.mpr he_lt
  have hw_notMem : w ∉ (⊥ : AddSubgroup E) := by
    rw [AddSubgroup.mem_bot]; exact hw_pos.ne'
  obtain ⟨P, hP, _, hwP⟩ := AddSubgroup.exists_isPrimeLatticeIdeal_notMem hw_notMem
  let _ : AddSubgroup.IsPrimeLatticeIdeal E P := hP
  let Psub : Submodule ℝ E :=
    { toAddSubmonoid := P.toAddSubmonoid
      smul_mem' := fun c x hx ↦ by
        obtain ⟨m, hm⟩ := exists_nat_ge |c|
        have hbound : |c • x| ≤ m • |x| := by
          calc |c • x| = |c| • |x| := abs_smul_real c x
            _ ≤ (m : ℝ) • |x| := smul_le_smul_of_nonneg_right' hm (abs_nonneg x)
            _ = m • |x| := Nat.cast_smul_eq_nsmul ℝ m |x|
        exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le
          (hbound.trans (le_abs_self _))
          (P.nsmul_mem (AddSubgroup.IsConvexLatticeSubgroup.abs_mem hx) m) }
  let _ : Module ℝ (E ⧸ P) := Submodule.Quotient.module Psub
  let _ : PosSMulMono ℝ (E ⧸ P) :=
    { smul_le_smul_of_nonneg_left := fun c hc x y hxy ↦ by
        have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
        have hsmul : 0 ≤ c • (y - x) :=
          QuotientAddGroup.induction_on (y - x) (fun a ha ↦ by
            rw [QuotientAddGroup.nonneg_iff_negPart_mem] at ha
            change 0 ≤ ((c • a : E) : E ⧸ P)
            rw [QuotientAddGroup.nonneg_iff_negPart_mem]
            have hneg : (c • a)⁻ = c • a⁻ := by
              rw [negPart_def, negPart_def, smul_sup_of_nonneg hc, smul_neg, smul_zero]
            rw [hneg]
            exact Psub.smul_mem c ha) hdiff
        rw [smul_sub, sub_nonneg] at hsmul
        exact hsmul }
  let _ : LinearOrder (E ⧸ P) := Lattice.toLinearOrder (E ⧸ P)
  let π : LatticeAddMonoidHom E (E ⧸ P) := LatticeAddMonoidHom.mkQ P
  have hu₀_unit : Order.IsStrongOrderUnit (π e) :=
    he.map_surjective π QuotientAddGroup.mk_surjective
  have hu₀_pos : 0 < π e := hu₀_unit.pos
  have hw_quot_pos : 0 < π w := by
    have hnn : 0 ≤ π w := by simpa using OrderHomClass.mono π hw_pos.le
    have hne : π w ≠ 0 := fun h0 ↦ hwP ((QuotientAddGroup.eq_zero_iff w).mp h0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hquot_lt : π e < n • π u := by
    have hw_quot : π w = (n • π u - π e)⁺ := by
      have harg : π (n • u - e) = n • π u - π e := by
        rw [map_sub, map_nsmul]
      rw [← harg]
      change (((n • u - e) ⊔ 0 : E) : E ⧸ P) = max ((n • u - e : E) : E ⧸ P) 0
      rw [QuotientAddGroup.mk_sup, QuotientAddGroup.mk_zero]
    rw [hw_quot] at hw_quot_pos
    have hsub_pos : 0 < n • π u - π e := by
      by_contra hle
      rw [not_lt] at hle
      have h0 : (n • π u - π e)⁺ = 0 := sup_eq_right.mpr hle
      rw [h0] at hw_quot_pos
      exact lt_irrefl 0 hw_quot_pos
    exact sub_pos.mp hsub_pos
  let ψ : UnitRieszSpectrum (E ⧸ P) (π e) := dedekindCutFunctional hu₀_unit hu₀_pos
  let φ : UnitRieszSpectrum E e :=
    { toFun := fun x ↦ ψ (π x)
      map_add' := fun x y ↦ by
        change ψ ((x + y : E) : E ⧸ P) = ψ (x : E ⧸ P) + ψ (y : E ⧸ P)
        rw [QuotientAddGroup.mk_add, ψ.map_add]
      map_smul' := fun c x ↦ by
        change ψ (c • (x : E ⧸ P)) = c * ψ (x : E ⧸ P)
        rw [ψ.map_smul]
      map_sup' := fun x y ↦ by
        change ψ ((x ⊔ y : E) : E ⧸ P) = max (ψ (x : E ⧸ P)) (ψ (y : E ⧸ P))
        rw [QuotientAddGroup.mk_sup, ψ.map_sup]
      map_unit' := ψ.map_unit }
  refine ⟨φ, ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) * φ u := by
    calc (1 : ℝ) = ψ (π e) := ψ.map_unit.symm
      _ ≤ ψ (n • π u) := ψ.monotone hquot_lt.le
      _ = (n : ℝ) * φ u := by
        rw [← Nat.cast_smul_eq_nsmul ℝ n (π u), ψ.map_smul]
        rfl
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  nlinarith

/-- In a nontrivial `Archimedean` Riesz space `E` with strong order unit `e`, the unit Riesz
spectrum `UnitRieszSpectrum E e` is nonempty. -/
theorem UnitRieszSpectrum.nonempty_of_archimedean [Archimedean E] [Nontrivial E]
    (e : E) (he : Order.IsStrongOrderUnit e) : Nonempty (UnitRieszSpectrum E e) := by
  obtain ⟨φ, _⟩ := exists_unitRieszSpectrum_pos_of_pos he he.pos
  exact ⟨φ⟩

/-- **Injectivity of the Kakutani–Krein–Yosida Representation**: in an `Archimedean` Riesz space `E`
with strong order unit `e`, `yosidaUnitHom e he : E →ₗ[ℝ] C(UnitRieszSpectrum E e, ℝ)` is
injective. -/
theorem yosidaUnitHom_injective [Archimedean E] (e : E) (he : Order.IsStrongOrderUnit e) :
    Function.Injective (yosidaUnitHom e he) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have habs_pos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) fun h0 ↦
    hx0 (le_antisymm ((le_abs_self x).trans h0.symm.le)
      (neg_nonpos.mp ((neg_le_abs x).trans h0.symm.le)))
  obtain ⟨φ, hφ⟩ := exists_unitRieszSpectrum_pos_of_pos he habs_pos
  have hzero : yosidaUnitHom e he |x| φ = 0 := by
    rw [yosidaUnitHom_abs, hx, abs_zero]; rfl
  rw [yosidaUnitHom_apply] at hzero
  linarith

/-- Order reflection of `yosidaUnitHom e he` in an `Archimedean` Riesz space:
`0 ≤ yosidaUnitHom e he x ↔ 0 ≤ x`. -/
theorem yosidaUnitHom_nonneg_iff [Archimedean E] (e : E) (he : Order.IsStrongOrderUnit e) (x : E) :
    0 ≤ yosidaUnitHom e he x ↔ 0 ≤ x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa using yosidaUnitHom_monotone e he hx⟩
  have hneg_zero : yosidaUnitHom e he x⁻ = yosidaUnitHom e he 0 := by
    rw [yosidaUnitHom_negPart, map_zero]
    exact sup_eq_right.mpr (neg_nonpos.mpr hx)
  have hx_neg : x⁻ = 0 := yosidaUnitHom_injective e he hneg_zero
  have hle : -x ≤ 0 := sup_eq_right.mp hx_neg
  exact neg_nonpos.mp hle

/-- Full order embedding characterization of `yosidaUnitHom e he` in an `Archimedean` Riesz space:
`yosidaUnitHom e he x ≤ yosidaUnitHom e he y ↔ x ≤ y`. -/
theorem yosidaUnitHom_le_iff [Archimedean E] (e : E) (he : Order.IsStrongOrderUnit e) (x y : E) :
    yosidaUnitHom e he x ≤ yosidaUnitHom e he y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub, yosidaUnitHom_nonneg_iff, sub_nonneg]

/-- **Uniform Density of the Kakutani–Krein–Yosida Representation**: for any Riesz space `E` with a
strong order unit `e`, the range of `yosidaUnitHom e he` is norm-dense in
`C(UnitRieszSpectrum E e, ℝ)`. -/
theorem denseRange_yosidaUnitHom (e : E) (he : Order.IsStrongOrderUnit e) :
    have : CompactSpace (UnitRieszSpectrum E e) :=
      UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
    DenseRange (yosidaUnitHom e he) := by
  have : CompactSpace (UnitRieszSpectrum E e) :=
    UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
  let L : Set C(UnitRieszSpectrum E e, ℝ) := Set.range (yosidaUnitHom e he)
  have hone : (1 : C(UnitRieszSpectrum E e, ℝ)) ∈ L := ⟨e, yosidaUnitHom_one e he⟩
  have hinf : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, yosidaUnitHom_inf e he x y⟩
  have hsup : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, yosidaUnitHom_sup e he x y⟩
  have hsep : L.SeparatesPointsStrongly := by
    intro v φ ψ
    by_cases hφψ : φ = ψ
    · subst hφψ
      refine ⟨yosidaUnitHom e he (v φ • e), ⟨v φ • e, rfl⟩, ?_, ?_⟩
      · simp
      · simp
    · obtain ⟨x, hx⟩ := not_forall.mp (mt UnitRieszSpectrum.ext_apply hφψ)
      have hsub : φ x - ψ x ≠ 0 := sub_ne_zero.mpr hx
      let c : ℝ := (v φ - v ψ) / (φ x - ψ x)
      let d : ℝ := v ψ - c * ψ x
      refine ⟨yosidaUnitHom e he (c • x + d • e), ⟨c • x + d • e, rfl⟩, ?_, ?_⟩
      · simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          yosidaUnitHom_apply, yosidaUnitHom_one, ContinuousMap.one_apply, smul_eq_mul,
          mul_one, d]
        have hmul : c * φ x - c * ψ x = v φ - v ψ := by
          rw [← mul_sub]; exact div_mul_cancel₀ _ hsub
        linarith
      · simp [d]
  have htop := ContinuousMap.sublattice_closure_eq_top L ⟨1, hone⟩ hinf hsup hsep
  rw [denseRange_iff_closure_range, htop]
  rfl

/-- If `|x| ≤ c • e` for `0 ≤ c`, then `‖yosidaUnitHom e he x‖ ≤ c` in
`C(UnitRieszSpectrum E e, ℝ)`. -/
theorem norm_yosidaUnitHom_le_of_abs_le (e : E) (he : Order.IsStrongOrderUnit e) {x : E} {c : ℝ}
    (hc : 0 ≤ c) (hxc : |x| ≤ c • e) :
    have : CompactSpace (UnitRieszSpectrum E e) :=
      UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
    ‖yosidaUnitHom e he x‖ ≤ c := by
  have : CompactSpace (UnitRieszSpectrum E e) :=
    UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
  refine (ContinuousMap.norm_le _ hc).mpr fun φ ↦ ?_
  calc |yosidaUnitHom e he x φ| = φ |x| := (φ.map_abs x).symm
    _ ≤ φ (c • e) := φ.monotone hxc
    _ = c := by rw [φ.map_smul, φ.map_unit, mul_one]

/-- In an `Archimedean` Riesz space with strong order unit `e`, `|x| ≤ ‖yosidaUnitHom e he x‖ • e`
for every `x : E`. -/
theorem abs_le_norm_yosidaUnitHom_smul [Archimedean E] (e : E) (he : Order.IsStrongOrderUnit e)
    (x : E) :
    have : CompactSpace (UnitRieszSpectrum E e) :=
      UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
    |x| ≤ ‖yosidaUnitHom e he x‖ • e := by
  have : CompactSpace (UnitRieszSpectrum E e) :=
    UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
  rw [← yosidaUnitHom_le_iff e he, ContinuousMap.le_def]
  intro φ
  calc yosidaUnitHom e he |x| φ = |yosidaUnitHom e he x φ| := φ.map_abs x
    _ ≤ ‖yosidaUnitHom e he x‖ := (yosidaUnitHom e he x).norm_coe_le_norm φ
    _ = yosidaUnitHom e he (‖yosidaUnitHom e he x‖ • e) φ := by
      simp

/-- Order-unit norm characterization: in an `Archimedean` Riesz space with strong order unit `e`,
for `0 ≤ c`, `‖yosidaUnitHom e he x‖ ≤ c ↔ |x| ≤ c • e`. -/
theorem norm_yosidaUnitHom_le_iff [Archimedean E] (e : E) (he : Order.IsStrongOrderUnit e)
    {x : E} {c : ℝ} (hc : 0 ≤ c) :
    have : CompactSpace (UnitRieszSpectrum E e) :=
      UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
    ‖yosidaUnitHom e he x‖ ≤ c ↔ |x| ≤ c • e := by
  have : CompactSpace (UnitRieszSpectrum E e) :=
    UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
  refine ⟨fun h ↦ (abs_le_norm_yosidaUnitHom_smul e he x).trans ?_,
    norm_yosidaUnitHom_le_of_abs_le e he hc⟩
  exact smul_le_smul_of_nonneg_right' h he.1

/-- **Kakutani–Krein–Yosida Isometric Representation for Abstract `M`-Spaces with Unit**: if `E`
is a complete normed `Archimedean` Riesz space whose norm agrees with the order-unit gauge of `e`
(`∀ x c, 0 ≤ c → (‖x‖ ≤ c ↔ |x| ≤ c • e)`), then `yosidaUnitHom e he` upgrades to a surjective
linear isometry `E ≃ₗᵢ[ℝ] C(UnitRieszSpectrum E e, ℝ)`. -/
noncomputable def yosidaUnitEquiv {M : Type*} [NormedAddCommGroup M] [Lattice M]
    [IsOrderedAddMonoid M] [NormedSpace ℝ M] [PosSMulMono ℝ M] [Archimedean M] [CompleteSpace M]
    (e : M) (he : Order.IsStrongOrderUnit e)
    (hunitNorm : ∀ (x : M) (c : ℝ), 0 ≤ c → (‖x‖ ≤ c ↔ |x| ≤ c • e)) :
    have : CompactSpace (UnitRieszSpectrum M e) :=
      UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
    M ≃ₗᵢ[ℝ] C(UnitRieszSpectrum M e, ℝ) := by
  have : CompactSpace (UnitRieszSpectrum M e) :=
    UnitRieszSpectrum.compactSpace_of_isStrongOrderUnit he
  let Φ : M →ₗᵢ[ℝ] C(UnitRieszSpectrum M e, ℝ) :=
    { toLinearMap := yosidaUnitHom e he
      norm_map' := fun x ↦ le_antisymm
        ((norm_yosidaUnitHom_le_iff e he (norm_nonneg x)).mpr
          ((hunitNorm x ‖x‖ (norm_nonneg x)).mp le_rfl))
        ((hunitNorm x ‖yosidaUnitHom e he x‖ (norm_nonneg _)).mpr
          (abs_le_norm_yosidaUnitHom_smul e he x)) }
  have hclosed : IsClosed (Set.range Φ) :=
    Φ.isometry.isUniformInducing.isComplete_range.isClosed
  have hsurj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← hclosed.closure_eq]
    exact (denseRange_yosidaUnitHom e he).closure_eq
  exact LinearIsometryEquiv.ofSurjective Φ hsurj

end YosidaUnitRepresentation

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- On `ℝ` with strong order unit `1`, the identity map is the unique unital Riesz character. -/
instance UnitRieszSpectrum.instUniqueRealOne : Unique (UnitRieszSpectrum ℝ (1 : ℝ)) where
  default :=
    { toLinearMap := LinearMap.id
      map_sup' := fun _ _ ↦ rfl
      map_unit' := rfl }
  uniq φ := UnitRieszSpectrum.ext_apply fun x ↦ by
    calc φ x = φ (x • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = x * φ 1 := φ.map_smul x 1
      _ = x := by rw [φ.map_unit, mul_one]

/-- First coordinate projection in `UnitRieszSpectrum (ℝ × ℝ) (1, 1)`. -/
def UnitRieszSpectrum.fstProdOneOne : UnitRieszSpectrum (ℝ × ℝ) (1, 1) where
  toLinearMap := LinearMap.fst ℝ ℝ ℝ
  map_sup' _ _ := rfl
  map_unit' := rfl

/-- Second coordinate projection in `UnitRieszSpectrum (ℝ × ℝ) (1, 1)`. -/
def UnitRieszSpectrum.sndProdOneOne : UnitRieszSpectrum (ℝ × ℝ) (1, 1) where
  toLinearMap := LinearMap.snd ℝ ℝ ℝ
  map_sup' _ _ := rfl
  map_unit' := rfl

/-- The two coordinate characters on `ℝ × ℝ` are distinct points of
`UnitRieszSpectrum (ℝ × ℝ) (1, 1)`. -/
theorem UnitRieszSpectrum.fst_ne_snd_prod_one_one :
    UnitRieszSpectrum.fstProdOneOne ≠ UnitRieszSpectrum.sndProdOneOne := by
  intro h
  have h10 : UnitRieszSpectrum.fstProdOneOne (1, 0) =
      UnitRieszSpectrum.sndProdOneOne (1, 0) :=
    congrArg (fun φ ↦ φ (1, 0)) h
  change (1 : ℝ) = (0 : ℝ) at h10
  exact one_ne_zero h10

end Witnesses
