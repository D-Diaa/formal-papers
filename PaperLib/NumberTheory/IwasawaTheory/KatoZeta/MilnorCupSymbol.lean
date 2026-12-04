module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Steinberg Symbols, Milnor $K_2$, and Beilinson Cup-Product Smoothing

This module develops the algebraic theory of Steinberg bimultiplicative symbols over commutative
rings and fields, constructs the universal Milnor $K_2$ symbol group $K_2^{\mathrm{symb}}(R)$
together with its covariant functoriality, product-ring surjectivity, and evaluation
$K_2^{\mathrm{symb}}(\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$, and establishes Beilinson's
$(c, d)$-smoothed cup-product operators and Kato's bilinear elimination identities (Milnor,
*Introduction to Algebraic K-Theory*, §§9–11, Beilinson, 1984, and Kato, *Astérisque* 295,
§§1.3, 1.9–1.10).

## Main declarations

- `NumberTheory.IwasawaTheory.KatoZeta.IsSteinbergBimult`
- `NumberTheory.IwasawaTheory.KatoZeta.map_neg_self_of_field_steinberg`
- `NumberTheory.IwasawaTheory.KatoZeta.isSteinbergBimult_of_field_steinberg`
- `NumberTheory.IwasawaTheory.KatoZeta.SteinbergRelGen`
- `NumberTheory.IwasawaTheory.KatoZeta.steinbergRelSubgroup`
- `NumberTheory.IwasawaTheory.KatoZeta.MilnorSymbK2`
- `NumberTheory.IwasawaTheory.KatoZeta.milnorSymb`
- `NumberTheory.IwasawaTheory.KatoZeta.MilnorSymbK2.lift`
- `NumberTheory.IwasawaTheory.KatoZeta.MilnorSymbK2.map`
- `NumberTheory.IwasawaTheory.KatoZeta.MilnorSymbK2.prodHom`
- `NumberTheory.IwasawaTheory.KatoZeta.milnorSymbK2IntEquiv`
- `NumberTheory.IwasawaTheory.KatoZeta.ringActUnit`
- `NumberTheory.IwasawaTheory.KatoZeta.smoothUnit`
- `NumberTheory.IwasawaTheory.KatoZeta.smoothedCup`
- `NumberTheory.IwasawaTheory.KatoZeta.smoothedCupPair`
- `NumberTheory.IwasawaTheory.KatoZeta.beilinsonElim`
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.KatoZeta

section FileLocal

universe u v w

/-! ### 1. Steinberg Bimultiplicative Maps and Classical Symbol Calculus -/

section SteinbergBimult

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A]

/-- A map `φ : Rˣ × Rˣ → A` into an additive commutative group `A` is a *Steinberg
bimultiplicative symbol* if it is additive in each argument and vanishes on `(u, -u)` and on
`(u, 1 - u)` whenever `1 - u` is a unit of `R`. -/
structure IsSteinbergBimult (φ : Rˣ × Rˣ → A) : Prop where
  /-- Multiplicativity in the left unit argument. -/
  map_mul_left : ∀ u₁ u₂ v : Rˣ, φ (u₁ * u₂, v) = φ (u₁, v) + φ (u₂, v)
  /-- Multiplicativity in the right unit argument. -/
  map_mul_right : ∀ u v₁ v₂ : Rˣ, φ (u, v₁ * v₂) = φ (u, v₁) + φ (u, v₂)
  /-- Antisymmetry relation `φ(u, -u) = 0` for every unit `u`. -/
  map_neg_self : ∀ (u : Rˣ) (h : IsUnit (-(u : R))), φ (u, h.unit) = 0
  /-- Steinberg relation `φ(u, 1 - u) = 0` whenever `1 - u` is a unit of `R`. -/
  map_steinberg : ∀ (u : Rˣ) (h : IsUnit (1 - (u : R))), φ (u, h.unit) = 0

namespace IsSteinbergBimult

/-- The identically zero map is a Steinberg bimultiplicative symbol. -/
protected theorem zero : IsSteinbergBimult (0 : Rˣ × Rˣ → A) :=
  ⟨fun _ _ _ ↦ (add_zero 0).symm, fun _ _ _ ↦ (add_zero 0).symm, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Pointwise sum of two Steinberg bimultiplicative symbols. -/
protected theorem add {φ ψ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ)
    (hψ : IsSteinbergBimult ψ) : IsSteinbergBimult (φ + ψ) where
  map_mul_left u₁ u₂ v := by
    simp only [Pi.add_apply, hφ.map_mul_left, hψ.map_mul_left]
    abel
  map_mul_right u v₁ v₂ := by
    simp only [Pi.add_apply, hφ.map_mul_right, hψ.map_mul_right]
    abel
  map_neg_self u h := by simp [hφ.map_neg_self, hψ.map_neg_self]
  map_steinberg u h := by simp [hφ.map_steinberg, hψ.map_steinberg]

/-- Pointwise negation of a Steinberg bimultiplicative symbol. -/
protected theorem neg {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) :
    IsSteinbergBimult (-φ) where
  map_mul_left u₁ u₂ v := by
    simp only [Pi.neg_apply, hφ.map_mul_left, neg_add_rev, add_comm]
  map_mul_right u v₁ v₂ := by
    simp only [Pi.neg_apply, hφ.map_mul_right, neg_add_rev, add_comm]
  map_neg_self u h := by simp [hφ.map_neg_self]
  map_steinberg u h := by simp [hφ.map_steinberg]

/-- Post-composition of a Steinberg bimultiplicative symbol with an additive homomorphism. -/
protected theorem comp_hom {B : Type w} [AddCommGroup B] {φ : Rˣ × Rˣ → A}
    (hφ : IsSteinbergBimult φ) (g : A →+ B) : IsSteinbergBimult (fun p ↦ g (φ p)) :=
  ⟨fun u₁ u₂ v ↦ by rw [hφ.map_mul_left, map_add],
    fun u v₁ v₂ ↦ by rw [hφ.map_mul_right, map_add],
    fun u h ↦ by rw [hφ.map_neg_self, map_zero],
    fun u h ↦ by rw [hφ.map_steinberg, map_zero]⟩

/-- Constructor from `φ (u, -u) = 0` written directly using `-u : Rˣ`. -/
theorem of_neg_unit {φ : Rˣ × Rˣ → A}
    (hmul_l : ∀ u₁ u₂ v : Rˣ, φ (u₁ * u₂, v) = φ (u₁, v) + φ (u₂, v))
    (hmul_r : ∀ u v₁ v₂ : Rˣ, φ (u, v₁ * v₂) = φ (u, v₁) + φ (u, v₂))
    (hneg : ∀ u : Rˣ, φ (u, -u) = 0)
    (hstein : ∀ (u : Rˣ) (h : IsUnit (1 - (u : R))), φ (u, h.unit) = 0) :
    IsSteinbergBimult φ :=
  ⟨hmul_l, hmul_r, fun u h ↦ by
    have heq : h.unit = -u := Units.ext (by simp)
    rw [heq, hneg], hstein⟩

/-- Left identity normalization `φ (1, v) = 0`. -/
theorem one_left {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (v : Rˣ) : φ (1, v) = 0 := by
  have h := hφ.map_mul_left 1 1 v
  rw [one_mul] at h
  exact left_eq_add.mp h

/-- Right identity normalization `φ (u, 1) = 0`. -/
theorem one_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u : Rˣ) : φ (u, 1) = 0 := by
  have h := hφ.map_mul_right u 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

/-- Left inversion identity `φ (u⁻¹, v) = -φ (u, v)`. -/
theorem inv_left {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) :
    φ (u⁻¹, v) = -φ (u, v) :=
  eq_neg_of_add_eq_zero_left (by rw [← hφ.map_mul_left, inv_mul_cancel, hφ.one_left])

/-- Right inversion identity `φ (u, v⁻¹) = -φ (u, v)`. -/
theorem inv_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) :
    φ (u, v⁻¹) = -φ (u, v) :=
  eq_neg_of_add_eq_zero_left (by rw [← hφ.map_mul_right, inv_mul_cancel, hφ.one_right])

/-- Left division identity `φ (u₁ / u₂, v) = φ (u₁, v) - φ (u₂, v)`. -/
theorem div_left {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u₁ u₂ v : Rˣ) :
    φ (u₁ / u₂, v) = φ (u₁, v) - φ (u₂, v) := by
  rw [div_eq_mul_inv, hφ.map_mul_left, hφ.inv_left, sub_eq_add_neg]

/-- Right division identity `φ (u, v₁ / v₂) = φ (u, v₁) - φ (u, v₂)`. -/
theorem div_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v₁ v₂ : Rˣ) :
    φ (u, v₁ / v₂) = φ (u, v₁) - φ (u, v₂) := by
  rw [div_eq_mul_inv, hφ.map_mul_right, hφ.inv_right, sub_eq_add_neg]

/-- Direct unit-negation form `φ (u, -u) = 0` of antisymmetry. -/
theorem neg_right_self {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u : Rˣ) :
    φ (u, -u) = 0 := by
  have hu : IsUnit (-(u : R)) := (-u).isUnit
  have heq : hu.unit = -u := Units.ext (by simp)
  rw [← heq]
  exact hφ.map_neg_self u hu

/-- Left natural-power linearity `φ (u ^ n, v) = n • φ (u, v)`. -/
theorem pow_left {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) (n : ℕ) :
    φ (u ^ n, v) = n • φ (u, v) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, hφ.one_left]
  | succ k ih => rw [pow_succ, hφ.map_mul_left, ih, succ_nsmul]

/-- Right natural-power linearity `φ (u, v ^ n) = n • φ (u, v)`. -/
theorem pow_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) (n : ℕ) :
    φ (u, v ^ n) = n • φ (u, v) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, hφ.one_right]
  | succ k ih => rw [pow_succ, hφ.map_mul_right, ih, succ_nsmul]

/-- Left integer-power linearity `φ (u ^ m, v) = m • φ (u, v)`. -/
theorem zpow_left {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) (m : ℤ) :
    φ (u ^ m, v) = m • φ (u, v) := by
  cases m with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, hφ.pow_left]
  | negSucc k => rw [zpow_negSucc, hφ.inv_left, hφ.pow_left, negSucc_zsmul]

/-- Right integer-power linearity `φ (u, v ^ n) = n • φ (u, v)`. -/
theorem zpow_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) (n : ℤ) :
    φ (u, v ^ n) = n • φ (u, v) := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, hφ.pow_right]
  | negSucc k => rw [zpow_negSucc, hφ.inv_right, hφ.pow_right, negSucc_zsmul]

/-- Joint `ℤ`-power bilinearity `φ (u ^ m, v ^ n) = (m * n) • φ (u, v)`. -/
theorem zpow_zpow {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) (m n : ℤ) :
    φ (u ^ m, v ^ n) = (m * n) • φ (u, v) := by
  rw [hφ.zpow_left, hφ.zpow_right, mul_zsmul]

/-- Diagonal reduction `φ (u, u) = φ (u, -1)` deduced from `u = (-1) * (-u)`. -/
theorem self_eq_neg_one_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u : Rˣ) :
    φ (u, u) = φ (u, -1) := by
  have hu : (-1 : Rˣ) * (-u) = u := Units.ext (by simp)
  have hmul := hφ.map_mul_right u (-1) (-u)
  rwa [hu, hφ.neg_right_self, add_zero] at hmul

/-- Two-torsion `2 • φ (u, -1) = 0`. -/
theorem two_nsmul_neg_one_right {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u : Rˣ) :
    2 • φ (u, -1) = 0 := by
  have hsq : (-1 : Rˣ) ^ 2 = 1 := Units.ext (by simp)
  rw [← hφ.pow_right, hsq, hφ.one_right]

/-- Two-torsion of diagonal values `2 • φ (u, u) = 0`. -/
theorem two_nsmul_self {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u : Rˣ) :
    2 • φ (u, u) = 0 := by
  rw [hφ.self_eq_neg_one_right, hφ.two_nsmul_neg_one_right]

/-- Graded skew-symmetry `φ (u, v) + φ (v, u) = 0` over any commutative ring `R`. -/
theorem add_swap {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) :
    φ (u, v) + φ (v, u) = 0 := by
  have h1 : φ (u * v, u * v) = φ (u, u) + φ (v, v) := by
    rw [hφ.self_eq_neg_one_right (u * v), hφ.map_mul_left,
      ← hφ.self_eq_neg_one_right u, ← hφ.self_eq_neg_one_right v]
  have h2 : φ (u * v, u * v) = (φ (u, u) + φ (u, v)) + (φ (v, u) + φ (v, v)) := by
    rw [hφ.map_mul_left, hφ.map_mul_right, hφ.map_mul_right]
  calc
    φ (u, v) + φ (v, u)
        = ((φ (u, u) + φ (u, v)) + (φ (v, u) + φ (v, v))) - (φ (u, u) + φ (v, v)) := by abel
    _ = 0 := by rw [h2.symm.trans h1, sub_self]

/-- Skew-symmetry `φ (v, u) = -φ (u, v)` over any commutative ring `R`. -/
theorem swap {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) (u v : Rˣ) :
    φ (v, u) = -φ (u, v) :=
  eq_neg_of_add_eq_zero_right (hφ.add_swap u v)

/-- Pointwise difference of two Steinberg bimultiplicative symbols. -/
protected theorem sub {φ ψ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ)
    (hψ : IsSteinbergBimult ψ) : IsSteinbergBimult (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hφ.add hψ.neg

/-- Natural-number scalar multiple of a Steinberg bimultiplicative symbol. -/
protected theorem nsmul (n : ℕ) {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) :
    IsSteinbergBimult (n • φ) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    exact IsSteinbergBimult.zero
  | succ k ih =>
    rw [succ_nsmul]
    exact ih.add hφ

/-- Integer scalar multiple of a Steinberg bimultiplicative symbol. -/
protected theorem zsmul (n : ℤ) {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) :
    IsSteinbergBimult (n • φ) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact hφ.nsmul k
  | negSucc k =>
    rw [negSucc_zsmul]
    exact (hφ.nsmul (k + 1)).neg

end IsSteinbergBimult

end SteinbergBimult

/-- Additive commutative group structure on `{φ : Rˣ × Rˣ → A // IsSteinbergBimult φ}`. -/
local instance instAddCommGroupSteinbergSubtype {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] :
    AddCommGroup {φ : Rˣ × Rˣ → A // IsSteinbergBimult φ} where
  zero := ⟨0, IsSteinbergBimult.zero⟩
  add a b := ⟨a.1 + b.1, a.2.add b.2⟩
  neg a := ⟨-a.1, a.2.neg⟩
  sub a b := ⟨a.1 - b.1, a.2.sub b.2⟩
  nsmul n a := ⟨n • a.1, a.2.nsmul n⟩
  zsmul n a := ⟨n • a.1, a.2.zsmul n⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)

section SteinbergField

variable {F : Type u} [Field F] {A : Type v} [AddCommGroup A]

/-- Over a field `F`, any bimultiplicative map satisfying `φ (u, 1 - u) = 0` (`u ≠ 1`) satisfies
`φ (u, -u) = 0` via `(1 - u⁻¹)(-u) = 1 - u` (Milnor, Lemma 9.8). -/
theorem map_neg_self_of_field_steinberg (φ : Fˣ × Fˣ → A)
    (hmul_l : ∀ u₁ u₂ v : Fˣ, φ (u₁ * u₂, v) = φ (u₁, v) + φ (u₂, v))
    (hmul_r : ∀ u v₁ v₂ : Fˣ, φ (u, v₁ * v₂) = φ (u, v₁) + φ (u, v₂))
    (hstein : ∀ (u : Fˣ) (hu : (u : F) ≠ 1),
      φ (u, Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr hu.symm)) = 0)
    (u : Fˣ) : φ (u, -u) = 0 := by
  have hone_l : ∀ v : Fˣ, φ (1, v) = 0 := fun v ↦ by
    have h := hmul_l 1 1 v
    rw [one_mul] at h
    exact left_eq_add.mp h
  by_cases hu1 : u = 1
  · rw [hu1]
    exact hone_l (-1)
  · have hval1 : (u : F) ≠ 1 := fun h ↦ hu1 (Units.ext h)
    have huinv1 : ((u⁻¹ : Fˣ) : F) ≠ 1 := fun h ↦ hval1 (inv_eq_one.mp (by simpa using h))
    let w₁ : Fˣ := Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr hval1.symm)
    let w₂ : Fˣ := Units.mk0 (1 - ((u⁻¹ : Fˣ) : F)) (sub_ne_zero.mpr huinv1.symm)
    have hw₂ : φ (u, w₂) = 0 := by
      have hsum : φ (u⁻¹, w₂) + φ (u, w₂) = 0 := by
        rw [← hmul_l, inv_mul_cancel]
        exact hone_l w₂
      rwa [hstein u⁻¹ huinv1, zero_add] at hsum
    have hident : w₂ * (-u) = w₁ := Units.ext <| by
      simp only [w₁, w₂, Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
      calc
        (1 - (u : F)⁻¹) * -(u : F) = -(u : F) + (u : F)⁻¹ * (u : F) := by ring
        _ = 1 - (u : F) := by
          rw [inv_mul_cancel₀ u.ne_zero]
          ring
    have hsum_r : φ (u, w₂) + φ (u, -u) = φ (u, w₁) := by rw [← hmul_r, hident]
    rwa [hstein u hval1, hw₂, zero_add] at hsum_r

/-- Over a field `F`, bimultiplicativity and `φ (u, 1 - u) = 0` (`u ≠ 1`) imply
`IsSteinbergBimult φ`. -/
theorem isSteinbergBimult_of_field_steinberg (φ : Fˣ × Fˣ → A)
    (hmul_l : ∀ u₁ u₂ v : Fˣ, φ (u₁ * u₂, v) = φ (u₁, v) + φ (u₂, v))
    (hmul_r : ∀ u v₁ v₂ : Fˣ, φ (u, v₁ * v₂) = φ (u, v₁) + φ (u, v₂))
    (hstein : ∀ (u : Fˣ) (hu : (u : F) ≠ 1),
      φ (u, Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr hu.symm)) = 0) :
    IsSteinbergBimult φ := by
  refine IsSteinbergBimult.of_neg_unit hmul_l hmul_r
    (map_neg_self_of_field_steinberg φ hmul_l hmul_r hstein) (fun u h ↦ ?_)
  have hval1 : (u : F) ≠ 1 := fun heq ↦ not_isUnit_zero (by rwa [heq, sub_self] at h)
  have heq_unit : h.unit = Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr hval1.symm) :=
    Units.ext (by simp)
  rw [heq_unit]
  exact hstein u hval1

/-- Over a field `F`, diagonal Steinberg values satisfy `φ (u, u) = φ (u, Units.mk0 (-1) ...)`. -/
theorem IsSteinbergBimult.self_eq_mk0_neg_one {φ : Fˣ × Fˣ → A} (hφ : IsSteinbergBimult φ)
    (u : Fˣ) : φ (u, u) = φ (u, Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero)) := by
  have heq : Units.mk0 (-1 : F) (neg_ne_zero.mpr one_ne_zero) = (-1 : Fˣ) := Units.ext rfl
  rw [heq]
  exact hφ.self_eq_neg_one_right u

end SteinbergField

/-! ### 2. Universal Symbol Group `MilnorSymbK2 R`, Functoriality, and Product Additivity -/

section MilnorSymbK2

/-- Generating relations inside `FreeAbelianGroup (Rˣ × Rˣ)` cutting out `MilnorSymbK2 R`. -/
inductive SteinbergRelGen (R : Type u) [CommRing R] :
    FreeAbelianGroup (Rˣ × Rˣ) → Prop where
  /-- Left multiplicativity generator `[u₁ u₂, v] - [u₁, v] - [u₂, v]`. -/
  | mul_left (u₁ u₂ v : Rˣ) :
      SteinbergRelGen R (FreeAbelianGroup.of (u₁ * u₂, v) - FreeAbelianGroup.of (u₁, v) -
        FreeAbelianGroup.of (u₂, v))
  /-- Right multiplicativity generator `[u, v₁ v₂] - [u, v₁] - [u, v₂]`. -/
  | mul_right (u v₁ v₂ : Rˣ) :
      SteinbergRelGen R (FreeAbelianGroup.of (u, v₁ * v₂) - FreeAbelianGroup.of (u, v₁) -
        FreeAbelianGroup.of (u, v₂))
  /-- Antisymmetry generator `[u, -u]`. -/
  | neg_self (u : Rˣ) (h : IsUnit (-(u : R))) :
      SteinbergRelGen R (FreeAbelianGroup.of (u, h.unit))
  /-- Steinberg generator `[u, 1 - u]` for `1 - u ∈ Rˣ`. -/
  | steinberg (u : Rˣ) (h : IsUnit (1 - (u : R))) :
      SteinbergRelGen R (FreeAbelianGroup.of (u, h.unit))

/-- Additive subgroup of `FreeAbelianGroup (Rˣ × Rˣ)` generated by Steinberg relations. -/
def steinbergRelSubgroup (R : Type u) [CommRing R] :
    AddSubgroup (FreeAbelianGroup (Rˣ × Rˣ)) :=
  AddSubgroup.closure {x | SteinbergRelGen R x}

/-- Universal Milnor $K_2$ symbol group $K_2^{\mathrm{symb}}(R)$ of a commutative ring `R`,
defined as the quotient `FreeAbelianGroup (Rˣ × Rˣ) ⧸ steinbergRelSubgroup R`. -/
@[ext]
structure MilnorSymbK2 (R : Type u) [CommRing R] : Type u where
  /-- Construct an element of `MilnorSymbK2 R` from the defining quotient group. -/
  ofQuot ::
  /-- Underlying class in `FreeAbelianGroup (Rˣ × Rˣ) ⧸ steinbergRelSubgroup R`. -/
  toQuot : FreeAbelianGroup (Rˣ × Rˣ) ⧸ steinbergRelSubgroup R

/-- Additive commutative group structure on `MilnorSymbK2 R`. -/
instance instAddCommGroupMilnorSymbK2 {R : Type u} [CommRing R] :
    AddCommGroup (MilnorSymbK2 R) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuot + y.toQuot⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul n x := ⟨n • x.toQuot⟩
  add_assoc x y z := congrArg MilnorSymbK2.ofQuot (add_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := congrArg MilnorSymbK2.ofQuot (zero_add x.toQuot)
  add_zero x := congrArg MilnorSymbK2.ofQuot (add_zero x.toQuot)
  add_comm x y := congrArg MilnorSymbK2.ofQuot (add_comm x.toQuot y.toQuot)
  sub_eq_add_neg x y := congrArg MilnorSymbK2.ofQuot (sub_eq_add_neg x.toQuot y.toQuot)
  nsmul_zero x := congrArg MilnorSymbK2.ofQuot (zero_nsmul x.toQuot)
  nsmul_succ n x := congrArg MilnorSymbK2.ofQuot (succ_nsmul x.toQuot n)
  zsmul_zero' x := congrArg MilnorSymbK2.ofQuot (zero_zsmul x.toQuot)
  zsmul_succ' n x := congrArg MilnorSymbK2.ofQuot (SubNegMonoid.zsmul_succ' n x.toQuot)
  zsmul_neg' n x := congrArg MilnorSymbK2.ofQuot (SubNegMonoid.zsmul_neg' n x.toQuot)
  neg_add_cancel x := congrArg MilnorSymbK2.ofQuot (neg_add_cancel x.toQuot)

/-- Canonical additive isomorphism between `MilnorSymbK2 R` and its defining quotient. -/
def MilnorSymbK2.quotEquiv (R : Type u) [CommRing R] :
    MilnorSymbK2 R ≃+ (FreeAbelianGroup (Rˣ × Rˣ) ⧸ steinbergRelSubgroup R) where
  toFun := MilnorSymbK2.toQuot
  invFun := MilnorSymbK2.ofQuot
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Universal Milnor symbol `{u, v} ∈ MilnorSymbK2 R` attached to units `u, v : Rˣ`. -/
def milnorSymb {R : Type u} [CommRing R] (u v : Rˣ) : MilnorSymbK2 R :=
  ⟨QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u, v))⟩

/-- The universal symbol `(u, v) ↦ milnorSymb u v` is a Steinberg bimultiplicative map. -/
theorem isSteinbergBimult_milnorSymb (R : Type u) [CommRing R] :
    IsSteinbergBimult (fun p : Rˣ × Rˣ ↦ milnorSymb p.1 p.2) where
  map_mul_left u₁ u₂ v := MilnorSymbK2.ext <| by
    change QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u₁ * u₂, v)) =
      QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u₁, v)) +
        QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u₂, v))
    rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    have h : FreeAbelianGroup.of (u₁ * u₂, v) - FreeAbelianGroup.of (u₁, v) -
        FreeAbelianGroup.of (u₂, v) ∈ steinbergRelSubgroup R :=
      AddSubgroup.subset_closure (SteinbergRelGen.mul_left u₁ u₂ v)
    convert neg_mem h using 1
    abel
  map_mul_right u v₁ v₂ := MilnorSymbK2.ext <| by
    change QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u, v₁ * v₂)) =
      QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u, v₁)) +
        QuotientAddGroup.mk' (steinbergRelSubgroup R) (FreeAbelianGroup.of (u, v₂))
    rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
    have h : FreeAbelianGroup.of (u, v₁ * v₂) - FreeAbelianGroup.of (u, v₁) -
        FreeAbelianGroup.of (u, v₂) ∈ steinbergRelSubgroup R :=
      AddSubgroup.subset_closure (SteinbergRelGen.mul_right u v₁ v₂)
    convert neg_mem h using 1
    abel
  map_neg_self u h := MilnorSymbK2.ext <|
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (SteinbergRelGen.neg_self u h))
  map_steinberg u h := MilnorSymbK2.ext <|
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (SteinbergRelGen.steinberg u h))

section MilnorSymbLemmas

variable {R : Type u} [CommRing R]

@[simp]
theorem milnorSymb_one_left (v : Rˣ) : milnorSymb (1 : Rˣ) v = 0 :=
  (isSteinbergBimult_milnorSymb R).one_left v

@[simp]
theorem milnorSymb_one_right (u : Rˣ) : milnorSymb u (1 : Rˣ) = 0 :=
  (isSteinbergBimult_milnorSymb R).one_right u

/-- Left multiplicativity `{u₁ * u₂, v} = {u₁, v} + {u₂, v}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_mul_left (u₁ u₂ v : Rˣ) :
    milnorSymb (u₁ * u₂) v = milnorSymb u₁ v + milnorSymb u₂ v :=
  (isSteinbergBimult_milnorSymb R).map_mul_left u₁ u₂ v

/-- Right multiplicativity `{u, v₁ * v₂} = {u, v₁} + {u, v₂}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_mul_right (u v₁ v₂ : Rˣ) :
    milnorSymb u (v₁ * v₂) = milnorSymb u v₁ + milnorSymb u v₂ :=
  (isSteinbergBimult_milnorSymb R).map_mul_right u v₁ v₂

@[simp]
theorem milnorSymb_inv_left (u v : Rˣ) : milnorSymb u⁻¹ v = -milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).inv_left u v

@[simp]
theorem milnorSymb_inv_right (u v : Rˣ) : milnorSymb u v⁻¹ = -milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).inv_right u v

@[simp]
theorem milnorSymb_neg_self (u : Rˣ) : milnorSymb u (-u) = 0 :=
  (isSteinbergBimult_milnorSymb R).neg_right_self u

/-- Steinberg vanishing `{u, 1 - u} = 0` in `MilnorSymbK2 R`. -/
theorem milnorSymb_steinberg (u : Rˣ) (h : IsUnit (1 - (u : R))) : milnorSymb u h.unit = 0 :=
  (isSteinbergBimult_milnorSymb R).map_steinberg u h

/-- Graded skew-symmetry `{u, v} + {v, u} = 0` in `MilnorSymbK2 R`. -/
theorem milnorSymb_add_swap (u v : Rˣ) : milnorSymb u v + milnorSymb v u = 0 :=
  (isSteinbergBimult_milnorSymb R).add_swap u v

/-- Graded skew-symmetry `{v, u} = -{u, v}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_swap (u v : Rˣ) : milnorSymb v u = -milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).swap u v

/-- Diagonal identity `{u, u} = {u, -1}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_self (u : Rˣ) : milnorSymb u u = milnorSymb u (-1) :=
  (isSteinbergBimult_milnorSymb R).self_eq_neg_one_right u

/-- Two-torsion `2 • {u, -1} = 0` in `MilnorSymbK2 R`. -/
theorem two_nsmul_milnorSymb_neg_one (u : Rˣ) : 2 • milnorSymb u (-1) = 0 :=
  (isSteinbergBimult_milnorSymb R).two_nsmul_neg_one_right u

/-- Left integer-power linearity `{u ^ m, v} = m • {u, v}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_zpow_left (u v : Rˣ) (m : ℤ) :
    milnorSymb (u ^ m) v = m • milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).zpow_left u v m

/-- Right integer-power linearity `{u, v ^ n} = n • {u, v}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_zpow_right (u v : Rˣ) (n : ℤ) :
    milnorSymb u (v ^ n) = n • milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).zpow_right u v n

/-- Joint integer-power bilinearity `{u ^ m, v ^ n} = (m * n) • {u, v}` in `MilnorSymbK2 R`. -/
theorem milnorSymb_zpow_zpow (u v : Rˣ) (m n : ℤ) :
    milnorSymb (u ^ m) (v ^ n) = (m * n) • milnorSymb u v :=
  (isSteinbergBimult_milnorSymb R).zpow_zpow u v m n

/-- Additive induction principle for `MilnorSymbK2 R` from symbol generators `milnorSymb u v`. -/
theorem MilnorSymbK2.induction_on {P : MilnorSymbK2 R → Prop} (x : MilnorSymbK2 R)
    (h0 : P 0) (hsymb : ∀ u v : Rˣ, P (milnorSymb u v))
    (hneg : ∀ y, P y → P (-y)) (hadd : ∀ y z, P y → P z → P (y + z)) : P x := by
  rcases x with ⟨q⟩
  refine QuotientAddGroup.induction_on q (fun g ↦
    FreeAbelianGroup.induction_on g h0 (fun p ↦ hsymb p.1 p.2) (fun p _ ↦ ?_) (fun a b ha hb ↦ ?_))
  · rw [show (⟨↑(-FreeAbelianGroup.of p)⟩ : MilnorSymbK2 R) = -milnorSymb p.1 p.2 from
      MilnorSymbK2.ext (QuotientAddGroup.mk_neg _ _)]
    exact hneg _ (hsymb p.1 p.2)
  · rw [show (⟨↑(a + b)⟩ : MilnorSymbK2 R) = ⟨↑a⟩ + ⟨↑b⟩ from
      MilnorSymbK2.ext (QuotientAddGroup.mk_add _ a b)]
    exact hadd _ _ ha hb

/-- Two additive homomorphisms out of `MilnorSymbK2 R` agree iff they agree on `milnorSymb u v`. -/
theorem MilnorSymbK2.hom_ext {A : Type v} [AddCommGroup A] {f g : MilnorSymbK2 R →+ A}
    (h : ∀ u v : Rˣ, f (milnorSymb u v) = g (milnorSymb u v)) : f = g := by
  ext x
  refine MilnorSymbK2.induction_on (P := fun z ↦ f z = g z) x (by simp) h
    (fun y hy ↦ by rw [map_neg, map_neg, hy])
    (fun y z hy hz ↦ by rw [map_add, map_add, hy, hz])

private theorem steinbergRelSubgroup_le_ker {A : Type v} [AddCommGroup A]
    {φ : Rˣ × Rˣ → A} (hφ : IsSteinbergBimult φ) :
    steinbergRelSubgroup R ≤ (FreeAbelianGroup.lift φ).ker := by
  rw [steinbergRelSubgroup, AddSubgroup.closure_le]
  intro x hx
  change FreeAbelianGroup.lift φ x = 0
  rcases hx with ⟨u₁, u₂, v⟩ | ⟨u, v₁, v₂⟩ | ⟨u, h⟩ | ⟨u, h⟩
  · simp only [map_sub, FreeAbelianGroup.lift_apply_of, hφ.map_mul_left]
    abel
  · simp only [map_sub, FreeAbelianGroup.lift_apply_of, hφ.map_mul_right]
    abel
  · rw [FreeAbelianGroup.lift_apply_of, hφ.map_neg_self]
  · rw [FreeAbelianGroup.lift_apply_of, hφ.map_steinberg]

/-- Universal property of `MilnorSymbK2 R`: additive isomorphism between Steinberg bimultiplicative
maps `φ : Rˣ × Rˣ → A` and group homomorphisms `MilnorSymbK2 R →+ A`. -/
def MilnorSymbK2.lift {A : Type v} [AddCommGroup A] :
    {φ : Rˣ × Rˣ → A // IsSteinbergBimult φ} ≃+ (MilnorSymbK2 R →+ A) where
  toFun φ :=
    (QuotientAddGroup.lift (steinbergRelSubgroup R) (FreeAbelianGroup.lift φ.1)
      (by exact steinbergRelSubgroup_le_ker φ.2)).comp (MilnorSymbK2.quotEquiv R).toAddMonoidHom
  invFun f := ⟨fun p ↦ f (milnorSymb p.1 p.2), (isSteinbergBimult_milnorSymb R).comp_hom f⟩
  left_inv φ := by
    ext ⟨u, v⟩
    exact FreeAbelianGroup.lift_apply_of φ.1 (u, v)
  right_inv f := MilnorSymbK2.hom_ext (fun u v ↦
    FreeAbelianGroup.lift_apply_of (fun p : Rˣ × Rˣ ↦ f (milnorSymb p.1 p.2)) (u, v))
  map_add' φ ψ := MilnorSymbK2.hom_ext (fun u v ↦
    (FreeAbelianGroup.lift_apply_of (φ.1 + ψ.1) (u, v)).trans
      (congrArg₂ (· + ·) (FreeAbelianGroup.lift_apply_of φ.1 (u, v)).symm
        (FreeAbelianGroup.lift_apply_of ψ.1 (u, v)).symm))

/-- Evaluation of `MilnorSymbK2.lift φ` on `milnorSymb u v`. -/
theorem MilnorSymbK2.lift_milnorSymb {A : Type v} [AddCommGroup A]
    (φ : {φ : Rˣ × Rˣ → A // IsSteinbergBimult φ}) (u v : Rˣ) :
    MilnorSymbK2.lift φ (milnorSymb u v) = φ.1 (u, v) :=
  FreeAbelianGroup.lift_apply_of φ.1 (u, v)

end MilnorSymbLemmas

section FunctorialityAndProducts

private theorem isSteinbergBimult_map_units {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) :
    IsSteinbergBimult (fun p : Rˣ × Rˣ ↦
      milnorSymb (Units.map f.toMonoidHom p.1) (Units.map f.toMonoidHom p.2)) := by
  refine IsSteinbergBimult.of_neg_unit
    (fun u₁ u₂ v ↦ by rw [map_mul, milnorSymb_mul_left])
    (fun u v₁ v₂ ↦ by rw [map_mul, milnorSymb_mul_right])
    (fun u ↦ by
      rw [show Units.map f.toMonoidHom (-u) = -Units.map f.toMonoidHom u from
        Units.ext (map_neg f _), milnorSymb_neg_self])
    (fun u h ↦ ?_)
  have hwS_val : ((Units.map f.toMonoidHom h.unit : Sˣ) : S) =
      1 - (Units.map f.toMonoidHom u : S) := by
    change f (h.unit : R) = 1 - f (u : R)
    rw [IsUnit.unit_spec, map_sub, map_one]
  have hwS : IsUnit (1 - (Units.map f.toMonoidHom u : S)) :=
    hwS_val ▸ (Units.map f.toMonoidHom h.unit).isUnit
  have heq : Units.map f.toMonoidHom h.unit = hwS.unit :=
    Units.ext (hwS_val.trans (IsUnit.unit_spec hwS).symm)
  change milnorSymb (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom h.unit) = 0
  rw [heq, milnorSymb_steinberg]

/-- Covariant functoriality `MilnorSymbK2.map f : MilnorSymbK2 R →+ MilnorSymbK2 S`. -/
def MilnorSymbK2.map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : MilnorSymbK2 R →+ MilnorSymbK2 S :=
  MilnorSymbK2.lift ⟨fun p ↦ milnorSymb (Units.map f.toMonoidHom p.1) (Units.map f.toMonoidHom p.2),
    by exact isSteinbergBimult_map_units f⟩

/-- Evaluation of `MilnorSymbK2.map f` on `milnorSymb u v`. -/
theorem MilnorSymbK2.map_milnorSymb {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : Rˣ) :
    MilnorSymbK2.map f (milnorSymb u v) =
      milnorSymb (Units.map f.toMonoidHom u) (Units.map f.toMonoidHom v) :=
  MilnorSymbK2.lift_milnorSymb _ u v

/-- Identity functoriality law `MilnorSymbK2.map (RingHom.id R) = AddMonoidHom.id _`. -/
@[simp]
theorem MilnorSymbK2.map_id (R : Type u) [CommRing R] :
    MilnorSymbK2.map (RingHom.id R) = AddMonoidHom.id (MilnorSymbK2 R) :=
  MilnorSymbK2.hom_ext (fun _ _ ↦ MilnorSymbK2.map_milnorSymb (RingHom.id R) _ _)

/-- Composition functoriality law `MilnorSymbK2.map (g.comp f) = (map g).comp (map f)`. -/
theorem MilnorSymbK2.map_comp {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S) :
    MilnorSymbK2.map (g.comp f) = (MilnorSymbK2.map g).comp (MilnorSymbK2.map f) :=
  MilnorSymbK2.hom_ext (fun u v ↦ by
    simp only [AddMonoidHom.comp_apply, MilnorSymbK2.map_milnorSymb]
    rfl)

private theorem map_symm_comp_toRingHom {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    (MilnorSymbK2.map e.symm.toRingHom).comp (MilnorSymbK2.map e.toRingHom) =
      AddMonoidHom.id (MilnorSymbK2 R) :=
  MilnorSymbK2.hom_ext (fun u v ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, MilnorSymbK2.map_milnorSymb]
    rw [show Units.map e.symm.toRingHom.toMonoidHom (Units.map e.toRingHom.toMonoidHom u) = u from
      Units.ext (e.symm_apply_apply u)]
    rw [show Units.map e.symm.toRingHom.toMonoidHom (Units.map e.toRingHom.toMonoidHom v) = v from
      Units.ext (e.symm_apply_apply v)])

/-- Ring isomorphism induces an additive isomorphism on `MilnorSymbK2`. -/
def MilnorSymbK2.congrEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : MilnorSymbK2 R ≃+ MilnorSymbK2 S where
  toFun := MilnorSymbK2.map e.toRingHom
  invFun := MilnorSymbK2.map e.symm.toRingHom
  left_inv x := by exact DFunLike.congr_fun (map_symm_comp_toRingHom e) x
  right_inv y := by exact DFunLike.congr_fun (map_symm_comp_toRingHom e.symm) y
  map_add' := map_add (MilnorSymbK2.map e.toRingHom)

/-- Left unit embedding `u ↦ (u, 1)` from `Rˣ` into `(R × S)ˣ`. -/
def MilnorSymbK2.inlUnit {R : Type u} {S : Type v} [CommRing R] [CommRing S] :
    Rˣ →* (R × S)ˣ :=
  { toFun := fun u ↦ MulEquiv.prodUnits.symm (u, 1)
    map_one' := by simp
    map_mul' := fun _ _ ↦ by simp [← map_mul] }

/-- Right unit embedding `v ↦ (1, v)` from `Sˣ` into `(R × S)ˣ`. -/
def MilnorSymbK2.inrUnit {R : Type u} {S : Type v} [CommRing R] [CommRing S] :
    Sˣ →* (R × S)ˣ :=
  { toFun := fun v ↦ MulEquiv.prodUnits.symm (1, v)
    map_one' := by simp
    map_mul' := fun _ _ ↦ by simp [← map_mul] }

/-- Canonical projection homomorphism `MilnorSymbK2 (R × S) →+ MilnorSymbK2 R × MilnorSymbK2 S`. -/
def MilnorSymbK2.prodHom (R : Type u) (S : Type v) [CommRing R] [CommRing S] :
    MilnorSymbK2 (R × S) →+ MilnorSymbK2 R × MilnorSymbK2 S :=
  AddMonoidHom.prod (MilnorSymbK2.map (RingHom.fst R S)) (MilnorSymbK2.map (RingHom.snd R S))

/-- Coordinate evaluation of `MilnorSymbK2.prodHom` on a symbol in `MilnorSymbK2 (R × S)`. -/
theorem MilnorSymbK2.prodHom_milnorSymb {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (w₁ w₂ : (R × S)ˣ) :
    MilnorSymbK2.prodHom R S (milnorSymb w₁ w₂) =
      (milnorSymb (MulEquiv.prodUnits w₁).1 (MulEquiv.prodUnits w₂).1,
        milnorSymb (MulEquiv.prodUnits w₁).2 (MulEquiv.prodUnits w₂).2) :=
  Prod.ext (MilnorSymbK2.map_milnorSymb (RingHom.fst R S) w₁ w₂)
    (MilnorSymbK2.map_milnorSymb (RingHom.snd R S) w₁ w₂)

/-- Four-term bilinear decomposition of a product-ring symbol along `inlUnit` and `inrUnit`. -/
theorem MilnorSymbK2.milnorSymb_prod_decomp {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (u₁ u₂ : Rˣ) (v₁ v₂ : Sˣ) :
    milnorSymb (MulEquiv.prodUnits.symm (u₁, v₁)) (MulEquiv.prodUnits.symm (u₂, v₂)) =
      milnorSymb (MilnorSymbK2.inlUnit u₁) (MilnorSymbK2.inlUnit u₂) +
        milnorSymb (MilnorSymbK2.inlUnit u₁) (MilnorSymbK2.inrUnit v₂) +
        milnorSymb (MilnorSymbK2.inrUnit v₁) (MilnorSymbK2.inlUnit u₂) +
        milnorSymb (MilnorSymbK2.inrUnit v₁) (MilnorSymbK2.inrUnit v₂) := by
  have hf : ∀ (u : Rˣ) (v : Sˣ),
      MulEquiv.prodUnits.symm (u, v) = MilnorSymbK2.inlUnit u * MilnorSymbK2.inrUnit v :=
    fun u v ↦ by simp [MilnorSymbK2.inlUnit, MilnorSymbK2.inrUnit, ← map_mul]
  rw [hf u₁ v₁, hf u₂ v₂, milnorSymb_mul_left, milnorSymb_mul_right, milnorSymb_mul_right]
  abel

/-- Product ring additivity: `MilnorSymbK2.prodHom R S` is surjective for all `R` and `S`. -/
theorem MilnorSymbK2.prodHom_surjective (R : Type u) (S : Type v) [CommRing R] [CommRing S] :
    Function.Surjective (MilnorSymbK2.prodHom R S) := by
  rintro ⟨x, y⟩
  have hx : ∃ a : MilnorSymbK2 (R × S), MilnorSymbK2.prodHom R S a = (x, 0) := by
    refine MilnorSymbK2.induction_on (P := fun z ↦
      ∃ a : MilnorSymbK2 (R × S), MilnorSymbK2.prodHom R S a = (z, 0)) x
      ⟨0, map_zero _⟩ (fun u₁ u₂ ↦ ?_) (fun z ⟨a, ha⟩ ↦ ⟨-a, ?_⟩)
      (fun z₁ z₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, ?_⟩)
    · refine ⟨milnorSymb (MilnorSymbK2.inlUnit u₁) (MilnorSymbK2.inlUnit u₂), ?_⟩
      rw [MilnorSymbK2.prodHom_milnorSymb]
      simp [MilnorSymbK2.inlUnit]
    · rw [map_neg, ha, Prod.neg_mk, neg_zero]
    · rw [map_add, ha₁, ha₂, Prod.mk_add_mk, add_zero]
  have hy : ∃ b : MilnorSymbK2 (R × S), MilnorSymbK2.prodHom R S b = (0, y) := by
    refine MilnorSymbK2.induction_on (P := fun z ↦
      ∃ b : MilnorSymbK2 (R × S), MilnorSymbK2.prodHom R S b = (0, z)) y
      ⟨0, map_zero _⟩ (fun v₁ v₂ ↦ ?_) (fun z ⟨b, hb⟩ ↦ ⟨-b, ?_⟩)
      (fun z₁ z₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ⟨b₁ + b₂, ?_⟩)
    · refine ⟨milnorSymb (MilnorSymbK2.inrUnit v₁) (MilnorSymbK2.inrUnit v₂), ?_⟩
      rw [MilnorSymbK2.prodHom_milnorSymb]
      simp [MilnorSymbK2.inrUnit]
    · rw [map_neg, hb, Prod.neg_mk, neg_zero]
    · rw [map_add, hb₁, hb₂, Prod.mk_add_mk, add_zero]
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  exact ⟨a + b, by rw [map_add, ha, hb, Prod.mk_add_mk, add_zero, zero_add]⟩

/-- Sign-bit projection `ℤˣ → ZMod 2` sending `1 ↦ 0` and `-1 ↦ 1`. -/
def intSignBit (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

private theorem intSignBit_mul (u v : ℤˣ) : intSignBit (u * v) = intSignBit u + intSignBit v := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [intSignBit]
  · rcases Int.units_eq_one_or v with rfl | rfl
    · decide
    · decide

private theorem isSteinbergBimult_intSignPairing :
    IsSteinbergBimult (fun p : ℤˣ × ℤˣ ↦ intSignBit p.1 * intSignBit p.2) := by
  refine IsSteinbergBimult.of_neg_unit
    (fun u₁ u₂ v ↦ by simp only [intSignBit_mul, add_mul])
    (fun u v₁ v₂ ↦ by simp only [intSignBit_mul, mul_add])
    (fun u ↦ ?_) (fun u h ↦ ?_)
  · rcases Int.units_eq_one_or u with rfl | rfl
    · decide
    · decide
  · rcases Int.units_eq_one_or u with rfl | rfl
    · simp at h
    · rcases Int.isUnit_iff.mp (show IsUnit (2 : ℤ) by simpa using h) with h2 | h2
      · omega
      · omega

private theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private def intSymbLift : ZMod 2 →+ MilnorSymbK2 ℤ where
  toFun a := if a = 0 then 0 else milnorSymb (-1 : ℤˣ) (-1 : ℤˣ)
  map_zero' := by simp
  map_add' a b := by
    rcases zmod_two_cases a with rfl | rfl
    · simp
    · rcases zmod_two_cases b with rfl | rfl
      · simp
      · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h11, h10, ↓reduceIte, ← two_nsmul]
        exact (two_nsmul_milnorSymb_neg_one (-1 : ℤˣ)).symm

/-- Canonical additive isomorphism `MilnorSymbK2 ℤ ≃+ ZMod 2` sending `{-1, -1}` to `1`. -/
def milnorSymbK2IntEquiv : MilnorSymbK2 ℤ ≃+ ZMod 2 where
  toFun := MilnorSymbK2.lift
    ⟨fun p ↦ intSignBit p.1 * intSignBit p.2, by exact isSteinbergBimult_intSignPairing⟩
  invFun a := if a = 0 then 0 else milnorSymb (-1 : ℤˣ) (-1 : ℤˣ)
  left_inv x := by
    have heq : intSymbLift.comp (MilnorSymbK2.lift
        ⟨fun p ↦ intSignBit p.1 * intSignBit p.2, isSteinbergBimult_intSignPairing⟩) =
        AddMonoidHom.id (MilnorSymbK2 ℤ) := MilnorSymbK2.hom_ext (fun u v ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, MilnorSymbK2.lift_milnorSymb]
      rcases Int.units_eq_one_or u with rfl | rfl
      · simp [intSignBit]
      · rcases Int.units_eq_one_or v with rfl | rfl
        · simp [intSignBit]
        · have ho : intSignBit (-1) * intSignBit (-1) = 1 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [ho, intSymbLift, h10])
    exact DFunLike.congr_fun heq x
  right_inv a := by
    rcases zmod_two_cases a with rfl | rfl
    · simp
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, MilnorSymbK2.lift_milnorSymb]
      decide
  map_add' := map_add _

/-- Over `ℤ`, the diagonal symbol `milnorSymb (-1) (-1)` is nonzero of exact order `2`. -/
theorem milnorSymb_neg_one_int_ne_zero : milnorSymb (-1 : ℤˣ) (-1 : ℤˣ) ≠ 0 := fun h0 ↦ by
  let ψ : MilnorSymbK2 ℤ →+ ZMod 2 :=
    MilnorSymbK2.lift ⟨fun p ↦ intSignBit p.1 * intSignBit p.2, isSteinbergBimult_intSignPairing⟩
  have h1 : ψ (milnorSymb (-1 : ℤˣ) (-1 : ℤˣ)) = 1 := by
    rw [MilnorSymbK2.lift_milnorSymb]
    decide
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end FunctorialityAndProducts

end MilnorSymbK2

/-! ### 3. Beilinson's Smoothed Cup-Product Operator and `(c, d)`-Elimination -/

section BeilinsonSmoothing

/-- Induced multiplicative action of `σ : G` on `Rˣ` when `G` acts on `R` by ring endomorphisms. -/
def ringActUnit {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (σ : G) (u : Rˣ) : Rˣ :=
  Units.map (MulSemiringAction.toRingHom G R σ).toMonoidHom u

/-- Distributive action of `G` on `MilnorSymbK2 R` induced by `[MulSemiringAction G R]`. -/
instance instDistribMulActionMilnorSymbK2 {G : Type w} {R : Type u}
    [Monoid G] [CommRing R] [MulSemiringAction G R] :
    DistribMulAction G (MilnorSymbK2 R) where
  smul σ z := MilnorSymbK2.map (MulSemiringAction.toRingHom G R σ) z
  one_smul z := by
    change MilnorSymbK2.map (MulSemiringAction.toRingHom G R (1 : G)) z = z
    rw [show MulSemiringAction.toRingHom G R (1 : G) = RingHom.id R from RingHom.ext (one_smul G),
      MilnorSymbK2.map_id, AddMonoidHom.id_apply]
  mul_smul σ τ z := by
    change MilnorSymbK2.map (MulSemiringAction.toRingHom G R (σ * τ)) z =
      MilnorSymbK2.map (MulSemiringAction.toRingHom G R σ)
        (MilnorSymbK2.map (MulSemiringAction.toRingHom G R τ) z)
    rw [show MulSemiringAction.toRingHom G R (σ * τ) =
      (MulSemiringAction.toRingHom G R σ).comp (MulSemiringAction.toRingHom G R τ) from
      RingHom.ext (mul_smul σ τ), MilnorSymbK2.map_comp, AddMonoidHom.comp_apply]
  smul_zero _ := map_zero _
  smul_add _ := map_add _

/-- Galois / automorphism equivariance `σ • {u, v} = {σ • u, σ • v}` in `MilnorSymbK2 R`. -/
theorem smul_milnorSymb {G : Type w} {R : Type u}
    [Monoid G] [CommRing R] [MulSemiringAction G R] (σ : G) (u v : Rˣ) :
    σ • milnorSymb u v = milnorSymb (ringActUnit σ u) (ringActUnit σ v) :=
  MilnorSymbK2.map_milnorSymb (MulSemiringAction.toRingHom G R σ) u v

/-- Kato's `c`-smoothing operator `_c u = u^(c^2) * (σ • u)⁻¹` on units `Rˣ` (Kato, §1.3 & §1.9). -/
def smoothUnit {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (u : Rˣ) : Rˣ :=
  u ^ (c ^ 2) * (ringActUnit σ u)⁻¹

/-- Definitional expansion of `smoothUnit`. -/
theorem smoothUnit_def {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (u : Rˣ) : smoothUnit c σ u = u ^ (c ^ 2) * (ringActUnit σ u)⁻¹ :=
  rfl

/-- Kato's `c`-smoothing operator on `G`-indexed unit families `g : G → Rˣ`. -/
def smoothFamily {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (c : ℤ) (γ : G) (g : G → Rˣ) (x : G) : Rˣ :=
  (g x) ^ (c ^ 2) * (g (γ * x))⁻¹

/-- Beilinson's `(c, d)`-smoothed cup-product element `{_c g₁, _d g₂} ∈ MilnorSymbK2 R`. -/
def smoothedCup {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Rˣ) : MilnorSymbK2 R :=
  milnorSymb (smoothUnit c σ g₁) (smoothUnit d τ g₂)

/-- Definitional expansion of `smoothedCup`. -/
theorem smoothedCup_def {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Rˣ) :
    smoothedCup c σ d τ g₁ g₂ = milnorSymb (smoothUnit c σ g₁) (smoothUnit d τ g₂) :=
  rfl

/-- Unsmoothed two-variable cup-product pairing `(x, y) ↦ {g₁ x, g₂ y}` on unit families. -/
def cupPair {G : Type w} {R : Type u} [CommRing R] (g₁ g₂ : G → Rˣ) (x y : G) : MilnorSymbK2 R :=
  milnorSymb (g₁ x) (g₂ y)

/-- Beilinson's `(c, d)`-smoothed cup-product pairing `(x, y) ↦ {_c g₁(x), _d g₂(y)}`. -/
def smoothedCupPair {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (c : ℤ) (γ : G) (d : ℤ) (δ : G) (g₁ g₂ : G → Rˣ) (x y : G) : MilnorSymbK2 R :=
  milnorSymb (smoothFamily c γ g₁ x) (smoothFamily d δ g₂ y)

/-- First-factor `(c^2 - γ •₁ ·)` elimination operator on two-variable `MilnorSymbK2 R` families. -/
def firstFactorElim {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (c : ℤ) (γ : G) (P : G → G → MilnorSymbK2 R) (x y : G) : MilnorSymbK2 R :=
  (c ^ 2) • P x y - P (γ * x) y

/-- Second-factor `(d^2 - δ •₂ ·)` elimination operator on two-variable symbol families. -/
def secondFactorElim {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (d : ℤ) (δ : G) (P : G → G → MilnorSymbK2 R) (x y : G) : MilnorSymbK2 R :=
  (d ^ 2) • P x y - P x (δ * y)

/-- Beilinson–Kato `(c^2 - σ • ·)` operator acting directly on `MilnorSymbK2 R`. -/
def beilinsonElim {G : Type w} {R : Type u} [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (z : MilnorSymbK2 R) : MilnorSymbK2 R :=
  (c ^ 2) • z - σ • z

section SmoothingTheorems

/-- Commutativity of `ringActUnit` with `smoothUnit` over a commutative monoid `G`. -/
theorem ringActUnit_smoothUnit {G : Type w} {R : Type u}
    [CommMonoid G] [CommRing R] [MulSemiringAction G R] (ρ σ : G) (c : ℤ) (u : Rˣ) :
    ringActUnit ρ (smoothUnit c σ u) = smoothUnit c σ (ringActUnit ρ u) := by
  unfold smoothUnit ringActUnit
  rw [map_mul, map_zpow, map_inv]
  congr 2
  ext
  change ρ • (σ • (u : R)) = σ • (ρ • (u : R))
  rw [← mul_smul, mul_comm ρ σ, mul_smul]

/-- Commutativity of unit smoothing `_c (_c' u) = _c' (_c u)` over a commutative monoid `G`. -/
theorem smoothUnit_comm {G : Type w} {R : Type u}
    [CommMonoid G] [CommRing R] [MulSemiringAction G R] (c c' : ℤ) (σ σ' : G) (u : Rˣ) :
    smoothUnit c σ (smoothUnit c' σ' u) = smoothUnit c' σ' (smoothUnit c σ u) := by
  have hact : ringActUnit σ (ringActUnit σ' u) = ringActUnit σ' (ringActUnit σ u) := by
    ext
    change σ • (σ' • (u : R)) = σ' • (σ • (u : R))
    rw [← mul_smul, mul_comm σ σ', mul_smul]
  have expand : ∀ (a b : ℤ) (α β : G), smoothUnit a α (smoothUnit b β u) =
      (u ^ (b ^ 2 * a ^ 2) * (ringActUnit β u ^ (a ^ 2))⁻¹) *
        (ringActUnit β (ringActUnit α u) * (ringActUnit α u ^ (b ^ 2))⁻¹) := fun a b α β ↦ by
    rw [smoothUnit, ringActUnit_smoothUnit]
    unfold smoothUnit
    rw [mul_zpow, ← zpow_mul, inv_zpow, mul_inv_rev, inv_inv]
  rw [expand c c' σ σ', expand c' c σ' σ, mul_comm (c' ^ 2) (c ^ 2), hact.symm,
    mul_mul_mul_comm, mul_comm ((ringActUnit σ' u ^ (c ^ 2))⁻¹), mul_mul_mul_comm]

/-- Four-term bilinear expansion of Beilinson's `(c, d)`-smoothed cup symbol `{_c g₁, _d g₂}`. -/
theorem smoothedCup_eq_bilinear {G : Type w} {R : Type u}
    [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Rˣ) :
    smoothedCup c σ d τ g₁ g₂ =
      (c ^ 2 * d ^ 2) • milnorSymb g₁ g₂ - (c ^ 2) • milnorSymb g₁ (ringActUnit τ g₂) -
        (d ^ 2) • milnorSymb (ringActUnit σ g₁) g₂ +
        milnorSymb (ringActUnit σ g₁) (ringActUnit τ g₂) := by
  unfold smoothedCup smoothUnit
  rw [milnorSymb_mul_left, milnorSymb_mul_right, milnorSymb_mul_right,
    milnorSymb_inv_left, milnorSymb_inv_left, milnorSymb_inv_right, milnorSymb_inv_right,
    milnorSymb_zpow_zpow, milnorSymb_zpow_left, milnorSymb_zpow_right,
    neg_neg, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Graded skew-symmetry `{_d g₂, _c g₁} = -{_c g₁, _d g₂}`. -/
theorem smoothedCup_swap {G : Type w} {R : Type u}
    [Monoid G] [CommRing R] [MulSemiringAction G R]
    (c : ℤ) (σ : G) (d : ℤ) (τ : G) (g₁ g₂ : Rˣ) :
    smoothedCup d τ c σ g₂ g₁ = -smoothedCup c σ d τ g₁ g₂ :=
  milnorSymb_swap (smoothUnit c σ g₁) (smoothUnit d τ g₂)

/-- `firstFactorElim` and `secondFactorElim` commute on any two-variable symbol family. -/
theorem firstFactorElim_comm_secondFactorElim {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (c : ℤ) (γ : G) (d : ℤ) (δ : G) (P : G → G → MilnorSymbK2 R) (x y : G) :
    firstFactorElim c γ (secondFactorElim d δ P) x y =
      secondFactorElim d δ (firstFactorElim c γ P) x y := by
  unfold firstFactorElim secondFactorElim
  rw [zsmul_sub, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (c ^ 2) (d ^ 2)]
  exact sub_sub_sub_comm _ _ _ _

private theorem firstFactorElim_comm {G : Type w} {R : Type u} [CommMonoid G] [CommRing R]
    (c c' : ℤ) (γ γ' : G) (P : G → G → MilnorSymbK2 R) (x y : G) :
    firstFactorElim c' γ' (firstFactorElim c γ P) x y =
      firstFactorElim c γ (firstFactorElim c' γ' P) x y := by
  unfold firstFactorElim
  rw [zsmul_sub, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (c' ^ 2) (c ^ 2),
    ← mul_assoc γ' γ x, mul_comm γ' γ, mul_assoc γ γ' x]
  exact sub_sub_sub_comm _ _ _ _

private theorem secondFactorElim_comm {G : Type w} {R : Type u} [CommMonoid G] [CommRing R]
    (d d' : ℤ) (δ δ' : G) (P : G → G → MilnorSymbK2 R) (x y : G) :
    secondFactorElim d' δ' (secondFactorElim d δ P) x y =
      secondFactorElim d δ (secondFactorElim d' δ' P) x y := by
  unfold secondFactorElim
  rw [zsmul_sub, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (d' ^ 2) (d ^ 2),
    ← mul_assoc δ' δ y, mul_comm δ' δ, mul_assoc δ δ' y]
  exact sub_sub_sub_comm _ _ _ _

private theorem sub_sub_rearrange {α : Type u} [AddCommGroup α] (a b c d : α) :
    (a - b) - (c - d) = (a + -b) + (-c + d) := by abel

/-- Applying `firstFactorElim` and `secondFactorElim` to `cupPair g₁ g₂` yields
`smoothedCupPair`. -/
theorem firstFactorElim_secondFactorElim_cupPair {G : Type w} {R : Type u} [Monoid G] [CommRing R]
    (c : ℤ) (γ : G) (d : ℤ) (δ : G) (g₁ g₂ : G → Rˣ) (x y : G) :
    firstFactorElim c γ (secondFactorElim d δ (cupPair g₁ g₂)) x y =
      smoothedCupPair c γ d δ g₁ g₂ x y := by
  unfold firstFactorElim secondFactorElim cupPair smoothedCupPair smoothFamily
  rw [milnorSymb_mul_left, milnorSymb_mul_right, milnorSymb_mul_right,
    milnorSymb_inv_left, milnorSymb_inv_left, milnorSymb_inv_right, milnorSymb_inv_right,
    milnorSymb_zpow_zpow, milnorSymb_zpow_left, milnorSymb_zpow_right,
    zsmul_sub, ← mul_zsmul, neg_neg]
  exact sub_sub_rearrange _ _ _ _

/-- Kato's cross-parameter `(c, d)`-elimination identity on unit families over a commutative
monoid `G`. -/
theorem smoothedCupPair_elimination_comm {G : Type w} {R : Type u} [CommMonoid G] [CommRing R]
    (c c' : ℤ) (γ γ' : G) (d d' : ℤ) (δ δ' : G) (g₁ g₂ : G → Rˣ) (x y : G) :
    firstFactorElim c' γ' (secondFactorElim d' δ' (smoothedCupPair c γ d δ g₁ g₂)) x y =
      firstFactorElim c γ (secondFactorElim d δ (smoothedCupPair c' γ' d' δ' g₁ g₂)) x y := by
  have hl : smoothedCupPair c γ d δ g₁ g₂ =
      firstFactorElim c γ (secondFactorElim d δ (cupPair g₁ g₂)) :=
    funext fun x₀ ↦ funext fun y₀ ↦
      (firstFactorElim_secondFactorElim_cupPair c γ d δ g₁ g₂ x₀ y₀).symm
  have hr : smoothedCupPair c' γ' d' δ' g₁ g₂ =
      firstFactorElim c' γ' (secondFactorElim d' δ' (cupPair g₁ g₂)) :=
    funext fun x₀ ↦ funext fun y₀ ↦
      (firstFactorElim_secondFactorElim_cupPair c' γ' d' δ' g₁ g₂ x₀ y₀).symm
  have hc_s_c :
      secondFactorElim d' δ' (firstFactorElim c γ (secondFactorElim d δ (cupPair g₁ g₂))) =
        firstFactorElim c γ (secondFactorElim d' δ' (secondFactorElim d δ (cupPair g₁ g₂))) :=
    funext fun x₀ ↦ funext fun y₀ ↦
      (firstFactorElim_comm_secondFactorElim c γ d' δ' _ x₀ y₀).symm
  have hs_comm : secondFactorElim d' δ' (secondFactorElim d δ (cupPair g₁ g₂)) =
      secondFactorElim d δ (secondFactorElim d' δ' (cupPair g₁ g₂)) :=
    funext fun x₀ ↦ funext fun y₀ ↦ secondFactorElim_comm d d' δ δ' _ x₀ y₀
  have hc_inner :
      firstFactorElim c' γ' (secondFactorElim d δ (secondFactorElim d' δ' (cupPair g₁ g₂))) =
        secondFactorElim d δ (firstFactorElim c' γ' (secondFactorElim d' δ' (cupPair g₁ g₂))) :=
    funext fun x₀ ↦ funext fun y₀ ↦ firstFactorElim_comm_secondFactorElim c' γ' d δ _ x₀ y₀
  rw [hl, hr, hc_s_c, hs_comm, firstFactorElim_comm c c' γ γ', hc_inner]

/-- Commutativity of Beilinson–Kato elimination operators `beilinsonElim` on `MilnorSymbK2 R`. -/
theorem beilinsonElim_comm {G : Type w} {R : Type u}
    [CommMonoid G] [CommRing R] [MulSemiringAction G R]
    (c d : ℤ) (σ τ : G) (z : MilnorSymbK2 R) :
    beilinsonElim c σ (beilinsonElim d τ z) = beilinsonElim d τ (beilinsonElim c σ z) := by
  unfold beilinsonElim
  rw [zsmul_sub, zsmul_sub, smul_sub, smul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (c ^ 2) (d ^ 2),
    smul_comm σ (d ^ 2) z, smul_comm τ (c ^ 2) z, ← mul_smul, ← mul_smul, mul_comm σ τ]
  exact sub_sub_sub_comm _ _ _ _

/-- Factor-invariant Kato elimination law: when `σ` fixes `g₂` and `τ` fixes `g₁`, applying
`(d^2 - τ • ·)(c^2 - σ • ·)` in `MilnorSymbK2 R` produces `{_c g₁, _d g₂}`. -/
theorem beilinsonElim_milnorSymb_eq_smoothedCup {G : Type w} {R : Type u}
    [CommMonoid G] [CommRing R] [MulSemiringAction G R]
    (c d : ℤ) (σ τ : G) {g₁ g₂ : Rˣ}
    (hσ : ringActUnit σ g₂ = g₂) (hτ : ringActUnit τ g₁ = g₁) :
    beilinsonElim d τ (beilinsonElim c σ (milnorSymb g₁ g₂)) = smoothedCup c σ d τ g₁ g₂ := by
  have hstep1 : beilinsonElim c σ (milnorSymb g₁ g₂) = milnorSymb (smoothUnit c σ g₁) g₂ := by
    unfold beilinsonElim smoothUnit
    rw [smul_milnorSymb, hσ, milnorSymb_mul_left, milnorSymb_zpow_left, milnorSymb_inv_left,
      sub_eq_add_neg]
  have hstep2 : ∀ u : Rˣ, ringActUnit τ u = u →
      beilinsonElim d τ (milnorSymb u g₂) = milnorSymb u (smoothUnit d τ g₂) := fun u hu ↦ by
    unfold beilinsonElim smoothUnit
    rw [smul_milnorSymb, hu, milnorSymb_mul_right, milnorSymb_zpow_right, milnorSymb_inv_right,
      sub_eq_add_neg]
  rw [hstep1, hstep2 (smoothUnit c σ g₁) (by rw [ringActUnit_smoothUnit, hτ])]
  rfl

/-- Kato's `(c, d)` vs `(c', d')` elimination symmetry directly inside `MilnorSymbK2 R`. -/
theorem beilinsonElim_smoothedCup_comm {G : Type w} {R : Type u}
    [CommMonoid G] [CommRing R] [MulSemiringAction G R]
    (c c' d d' : ℤ) (σ σ' τ τ' : G) {g₁ g₂ : Rˣ}
    (hσ : ringActUnit σ g₂ = g₂) (hσ' : ringActUnit σ' g₂ = g₂)
    (hτ : ringActUnit τ g₁ = g₁) (hτ' : ringActUnit τ' g₁ = g₁) :
    beilinsonElim d' τ' (beilinsonElim c' σ' (smoothedCup c σ d τ g₁ g₂)) =
      beilinsonElim d τ (beilinsonElim c σ (smoothedCup c' σ' d' τ' g₁ g₂)) := by
  rw [← beilinsonElim_milnorSymb_eq_smoothedCup c d σ τ hσ hτ,
    ← beilinsonElim_milnorSymb_eq_smoothedCup c' d' σ' τ' hσ' hτ',
    beilinsonElim_comm c' d σ' τ, beilinsonElim_comm c' c σ' σ,
    beilinsonElim_comm d' d τ' τ, beilinsonElim_comm d' c τ' σ]

end SmoothingTheorems

end BeilinsonSmoothing

end FileLocal

end NumberTheory.IwasawaTheory.KatoZeta
