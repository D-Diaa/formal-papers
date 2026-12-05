module

public import PaperLib.NumberTheory.UnitaryShimura.LocalEulerFactor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Data.ZMod.Count

/-!
# Modular Quadratic Integer Rings and Mod-$c$ Hermitian Forms

This module develops the quotient rings $\mathcal{O}_D / c\mathcal{O}_D$
($\cong \mathbb{Z}[\omega]/(c)$) of imaginary quadratic orders of odd discriminant $-D$
($D \equiv 3 \pmod 4$, where $\omega^2 = \omega - \frac{1 + D}{4}$), general (possibly
non-diagonal) Hermitian and unimodular Hermitian matrices over $\mathcal{O}_D / c\mathcal{O}_D$,
their quadratic forms, Hermitian congruence, general Hermitian Gauss sums, local representation
counts, and local Euler series.

## Main declarations

* `UnitaryShimura.QuadIntMod`, `UnitaryShimura.ofZMod`, `UnitaryShimura.quadConj`,
  `UnitaryShimura.quadTrace`, `UnitaryShimura.quadNorm`, `UnitaryShimura.homOfAdjoinOmega`,
  `UnitaryShimura.equivOfAdjoinOmega`: the commutative ring $\mathbb{Z}[\omega]/(c)$, its
  involutive conjugation, trace, and norm maps, unit-norm criterion, and ring isomorphism from
  $R / (c)$ for any ring $R$ with $\mathbb{Z}$-basis $\{1, \omega\}$.
* `UnitaryShimura.IsHermitianMod`, `UnitaryShimura.IsUnimodularHermitianMod`,
  `UnitaryShimura.hermitianQuadMod`, `UnitaryShimura.HermitianCongruent`,
  `UnitaryShimura.diagHermitianMod`: Hermitian and unimodular Hermitian matrices over
  `QuadIntMod D c`, the induced quadratic form on `(Fin n → QuadIntMod D c)`, Hermitian congruence,
  and diagonal Hermitian matrices.
* `UnitaryShimura.hermitianGaussSum`, `UnitaryShimura.hermitianRepCount`,
  `UnitaryShimura.hermitianLocalEulerSeries`, `UnitaryShimura.hermitianLocalEulerSeriesFamily`:
  general Hermitian Gauss sums, local representation counts, and local Euler series, together with
  congruence invariance and specialization to diagonal forms.
-/

@[expose] public section

namespace UnitaryShimura

open Complex Finset
open scoped Real Matrix
/-! ### Mod-$c$ quadratic integer ring `QuadIntMod` -/

section QuadIntModRing

/-- The quotient ring $\mathbb{Z}[\omega] / c\mathbb{Z}[\omega]$ where
$\omega^2 = \omega - \lfloor (1 + D)/4 \rfloor$ modulo $c$ (and $\mathbb{Z}[\omega]$ itself when
$c = 0$). -/
@[ext]
structure QuadIntMod (D c : ℕ) where
  /-- Rational (`1`-basis) coordinate in `ZMod c`. -/
  re : ZMod c
  /-- Quadratic (`\omega`-basis) coordinate in `ZMod c`. -/
  im : ZMod c
  deriving DecidableEq

/-- Coordinate equivalence between `QuadIntMod D c` and `ZMod c × ZMod c`. -/
def QuadIntMod.equivProd (D c : ℕ) : QuadIntMod D c ≃ ZMod c × ZMod c where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem QuadIntMod.equivProd_apply (D c : ℕ) (z : QuadIntMod D c) :
    QuadIntMod.equivProd D c z = (z.re, z.im) := rfl

@[simp, grind =]
theorem QuadIntMod.equivProd_symm_apply (D c : ℕ) (p : ZMod c × ZMod c) :
    (QuadIntMod.equivProd D c).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite-type instance on `QuadIntMod D c` for nonzero modulus `c`. -/
instance instFintypeQuadIntMod (D c : ℕ) [NeZero c] : Fintype (QuadIntMod D c) :=
  Fintype.ofEquiv (ZMod c × ZMod c) (QuadIntMod.equivProd D c).symm

/-- For nonzero `c`, `QuadIntMod D c` has cardinality `c ^ 2`. -/
@[simp, grind =]
theorem QuadIntMod.card (D c : ℕ) [NeZero c] : Fintype.card (QuadIntMod D c) = c ^ 2 := by
  rw [Fintype.card_congr (QuadIntMod.equivProd D c), Fintype.card_prod, ZMod.card, sq]

/-- Zero element of `QuadIntMod D c`. -/
instance instZeroQuadIntMod (D c : ℕ) : Zero (QuadIntMod D c) := ⟨⟨0, 0⟩⟩

/-- Multiplicative identity of `QuadIntMod D c`. -/
instance instOneQuadIntMod (D c : ℕ) : One (QuadIntMod D c) := ⟨⟨1, 0⟩⟩

/-- Addition on `QuadIntMod D c`. -/
instance instAddQuadIntMod (D c : ℕ) : Add (QuadIntMod D c) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩⟩

/-- Negation on `QuadIntMod D c`. -/
instance instNegQuadIntMod (D c : ℕ) : Neg (QuadIntMod D c) := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

/-- Subtraction on `QuadIntMod D c`. -/
instance instSubQuadIntMod (D c : ℕ) : Sub (QuadIntMod D c) :=
  ⟨fun z₁ z₂ ↦ ⟨z₁.re - z₂.re, z₁.im - z₂.im⟩⟩

/-- Multiplication on `QuadIntMod D c` induced by $\omega^2 = \omega - \lfloor (1 + D)/4 \rfloor$.
-/
instance instMulQuadIntMod (D c : ℕ) : Mul (QuadIntMod D c) :=
  ⟨fun z₁ z₂ ↦
    ⟨z₁.re * z₂.re - (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * z₁.im * z₂.im,
      z₁.re * z₂.im + z₁.im * z₂.re + z₁.im * z₂.im⟩⟩

/-- Natural-number scalar multiplication on `QuadIntMod D c`. -/
instance instSMulNatQuadIntMod (D c : ℕ) : SMul ℕ (QuadIntMod D c) :=
  ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

/-- Integer scalar multiplication on `QuadIntMod D c`. -/
instance instSMulIntQuadIntMod (D c : ℕ) : SMul ℤ (QuadIntMod D c) :=
  ⟨fun n z ↦ ⟨n • z.re, n • z.im⟩⟩

/-- Natural-number cast into `QuadIntMod D c`. -/
instance instNatCastQuadIntMod (D c : ℕ) : NatCast (QuadIntMod D c) := ⟨fun n ↦ ⟨n, 0⟩⟩

/-- Integer cast into `QuadIntMod D c`. -/
instance instIntCastQuadIntMod (D c : ℕ) : IntCast (QuadIntMod D c) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem QuadIntMod.zero_re (D c : ℕ) : (0 : QuadIntMod D c).re = 0 := rfl

@[simp, grind =] theorem QuadIntMod.zero_im (D c : ℕ) : (0 : QuadIntMod D c).im = 0 := rfl

@[simp, grind =] theorem QuadIntMod.one_re (D c : ℕ) : (1 : QuadIntMod D c).re = 1 := rfl

@[simp, grind =] theorem QuadIntMod.one_im (D c : ℕ) : (1 : QuadIntMod D c).im = 0 := rfl

@[simp, grind =]
theorem QuadIntMod.add_re {D c : ℕ} (z₁ z₂ : QuadIntMod D c) : (z₁ + z₂).re = z₁.re + z₂.re := rfl

@[simp, grind =]
theorem QuadIntMod.add_im {D c : ℕ} (z₁ z₂ : QuadIntMod D c) : (z₁ + z₂).im = z₁.im + z₂.im := rfl

@[simp, grind =]
theorem QuadIntMod.neg_re {D c : ℕ} (z : QuadIntMod D c) : (-z).re = -z.re := rfl

@[simp, grind =]
theorem QuadIntMod.neg_im {D c : ℕ} (z : QuadIntMod D c) : (-z).im = -z.im := rfl

@[simp, grind =]
theorem QuadIntMod.sub_re {D c : ℕ} (z₁ z₂ : QuadIntMod D c) : (z₁ - z₂).re = z₁.re - z₂.re := rfl

@[simp, grind =]
theorem QuadIntMod.sub_im {D c : ℕ} (z₁ z₂ : QuadIntMod D c) : (z₁ - z₂).im = z₁.im - z₂.im := rfl

@[simp, grind =]
theorem QuadIntMod.mul_re {D c : ℕ} (z₁ z₂ : QuadIntMod D c) :
    (z₁ * z₂).re = z₁.re * z₂.re - (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * z₁.im * z₂.im := rfl

@[simp, grind =]
theorem QuadIntMod.mul_im {D c : ℕ} (z₁ z₂ : QuadIntMod D c) :
    (z₁ * z₂).im = z₁.re * z₂.im + z₁.im * z₂.re + z₁.im * z₂.im := rfl

@[simp, grind =]
theorem QuadIntMod.natCast_re {D c : ℕ} (n : ℕ) : (n : QuadIntMod D c).re = n := rfl

@[simp, grind =]
theorem QuadIntMod.natCast_im {D c : ℕ} (n : ℕ) : (n : QuadIntMod D c).im = 0 := rfl

@[simp, grind =]
theorem QuadIntMod.intCast_re {D c : ℕ} (n : ℤ) : (n : QuadIntMod D c).re = n := rfl

@[simp, grind =]
theorem QuadIntMod.intCast_im {D c : ℕ} (n : ℤ) : (n : QuadIntMod D c).im = 0 := rfl

@[simp, grind =]
theorem QuadIntMod.nsmul_re {D c : ℕ} (n : ℕ) (z : QuadIntMod D c) : (n • z).re = n • z.re := rfl

@[simp, grind =]
theorem QuadIntMod.nsmul_im {D c : ℕ} (n : ℕ) (z : QuadIntMod D c) : (n • z).im = n • z.im := rfl

@[simp, grind =]
theorem QuadIntMod.zsmul_re {D c : ℕ} (n : ℤ) (z : QuadIntMod D c) : (n • z).re = n • z.re := rfl

@[simp, grind =]
theorem QuadIntMod.zsmul_im {D c : ℕ} (n : ℤ) (z : QuadIntMod D c) : (n • z).im = n • z.im := rfl

/-- Commutative ring structure on `QuadIntMod D c` modeling $\mathbb{Z}[\omega] / (c)$ with
$\omega^2 = \omega - \lfloor (1 + D) / 4 \rfloor$. -/
instance instCommRingQuadIntMod (D c : ℕ) : CommRing (QuadIntMod D c) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n z := n • z
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul n z := n • z
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> [exact Int.cast_negSucc _; simp]
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp]
theorem QuadIntMod.sum_re {ι : Type*} {D c : ℕ} (s : Finset ι) (f : ι → QuadIntMod D c) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, QuadIntMod.add_re, ih]

@[simp]
theorem QuadIntMod.sum_im {ι : Type*} {D c : ℕ} (s : Finset ι) (f : ι → QuadIntMod D c) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, QuadIntMod.add_im, ih]

/-- Canonical scalar embedding `ZMod c →+* QuadIntMod D c` sending `r ↦ ⟨r, 0⟩`. -/
def ofZMod {D c : ℕ} : ZMod c →+* QuadIntMod D c where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp, grind =]
theorem ofZMod_re {D c : ℕ} (r : ZMod c) : (ofZMod (D := D) r).re = r := rfl

@[simp, grind =]
theorem ofZMod_im {D c : ℕ} (r : ZMod c) : (ofZMod (D := D) r).im = 0 := rfl

/-- `ofZMod` is injective for all `D, c : ℕ`. -/
theorem ofZMod_injective {D c : ℕ} : Function.Injective (ofZMod (D := D) (c := c)) :=
  fun _ _ h ↦ congrArg QuadIntMod.re h

/-- The generator $\omega = \langle 0, 1 \rangle \in \mathrm{QuadIntMod}\,D\,c$. -/
def QuadIntMod.omega (D c : ℕ) : QuadIntMod D c := ⟨0, 1⟩

@[simp, grind =] theorem QuadIntMod.omega_re (D c : ℕ) : (QuadIntMod.omega D c).re = 0 := rfl

@[simp, grind =] theorem QuadIntMod.omega_im (D c : ℕ) : (QuadIntMod.omega D c).im = 1 := rfl

/-- In `QuadIntMod D c`, $\omega^2 = \omega - \lfloor (1 + D)/4 \rfloor$. -/
theorem QuadIntMod.omega_sq (D c : ℕ) :
    (QuadIntMod.omega D c) ^ 2 =
      QuadIntMod.omega D c - ofZMod (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) := by
  ext <;> simp [sq]

/-- Coordinate decomposition $z = \mathrm{ofZMod}(z.\mathrm{re}) +
\mathrm{ofZMod}(z.\mathrm{im}) \cdot \omega$. -/
theorem QuadIntMod.eq_ofZMod_add_mul_omega {D c : ℕ} (z : QuadIntMod D c) :
    z = ofZMod z.re + ofZMod z.im * QuadIntMod.omega D c := by
  ext <;> simp

/-- Canonical reduction homomorphism `QuadIntMod D c₁ →+* QuadIntMod D c₂` when `c₂ ∣ c₁`. -/
def QuadIntMod.castHom {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) : QuadIntMod D c₁ →+* QuadIntMod D c₂ where
  toFun z := ⟨ZMod.castHom h (ZMod c₂) z.re, ZMod.castHom h (ZMod c₂) z.im⟩
  map_one' := by
    ext
    · change ZMod.castHom h (ZMod c₂) 1 = 1; exact map_one _
    · change ZMod.castHom h (ZMod c₂) 0 = 0; exact map_zero _
  map_mul' z₁ z₂ := by
    let φ := ZMod.castHom h (ZMod c₂)
    have hk : φ (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c₁) = (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c₂) :=
      map_intCast φ _
    ext
    · change φ (z₁.re * z₂.re - _ * z₁.im * z₂.im) =
        φ z₁.re * φ z₂.re - _ * φ z₁.im * φ z₂.im
      rw [map_sub, map_mul, map_mul, map_mul, hk]
    · change φ (z₁.re * z₂.im + z₁.im * z₂.re + z₁.im * z₂.im) =
        φ z₁.re * φ z₂.im + φ z₁.im * φ z₂.re + φ z₁.im * φ z₂.im
      rw [map_add, map_add, map_mul, map_mul, map_mul]
  map_zero' := by
    ext
    · change ZMod.castHom h (ZMod c₂) 0 = 0; exact map_zero _
    · change ZMod.castHom h (ZMod c₂) 0 = 0; exact map_zero _
  map_add' z₁ z₂ := by
    ext
    · exact map_add (ZMod.castHom h (ZMod c₂)) z₁.re z₂.re
    · exact map_add (ZMod.castHom h (ZMod c₂)) z₁.im z₂.im

@[simp, grind =]
theorem QuadIntMod.castHom_re {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (z : QuadIntMod D c₁) :
    (QuadIntMod.castHom h z).re = ZMod.castHom h (ZMod c₂) z.re := rfl

@[simp, grind =]
theorem QuadIntMod.castHom_im {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (z : QuadIntMod D c₁) :
    (QuadIntMod.castHom h z).im = ZMod.castHom h (ZMod c₂) z.im := rfl

@[simp, grind =]
theorem QuadIntMod.castHom_ofZMod {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (r : ZMod c₁) :
    QuadIntMod.castHom (D := D) h (ofZMod r) = ofZMod (ZMod.castHom h (ZMod c₂) r) := by
  ext
  · rfl
  · exact map_zero (ZMod.castHom h (ZMod c₂))

/-- Reduction homomorphism from the integral ring `QuadIntMod D 0` modulo `c`. -/
def QuadIntMod.modHom (D c : ℕ) : QuadIntMod D 0 →+* QuadIntMod D c :=
  QuadIntMod.castHom (dvd_zero c)

@[simp]
theorem QuadIntMod.modHom_eq_castHom (D c : ℕ) :
    QuadIntMod.modHom D c = QuadIntMod.castHom (dvd_zero c) := rfl

/-- Involutive quadratic conjugation endomorphism on `QuadIntMod D c`, sending
$\langle x, y \rangle = x + y \omega \mapsto x + y(1 - \omega) = \langle x + y, -y \rangle$. -/
def quadConj {D c : ℕ} : QuadIntMod D c →+* QuadIntMod D c where
  toFun z := ⟨z.re + z.im, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring

@[simp, grind =]
theorem quadConj_re {D c : ℕ} (z : QuadIntMod D c) : (quadConj z).re = z.re + z.im := rfl

@[simp, grind =]
theorem quadConj_im {D c : ℕ} (z : QuadIntMod D c) : (quadConj z).im = -z.im := rfl

/-- `quadConj` is an involution: `quadConj (quadConj z) = z`. -/
@[simp, grind =]
theorem quadConj_quadConj {D c : ℕ} (z : QuadIntMod D c) : quadConj (quadConj z) = z := by
  ext <;> simp

/-- `quadConj` fixes the image of `ofZMod`. -/
@[simp, grind =]
theorem quadConj_ofZMod {D c : ℕ} (r : ZMod c) : quadConj (ofZMod (D := D) r) = ofZMod r := by
  ext <;> simp

/-- Fixed-subring characterization of `quadConj` (valid in all characteristics, including $2^\nu$):
`quadConj z = z` if and only if `z.im = 0`. -/
theorem quadConj_eq_self_iff {D c : ℕ} (z : QuadIntMod D c) : quadConj z = z ↔ z.im = 0 := by
  refine ⟨fun h ↦ ?_, fun him ↦ by ext <;> simp [him]⟩
  have hre := congrArg QuadIntMod.re h
  rw [quadConj_re] at hre
  linear_combination hre

/-- An element `z : QuadIntMod D c` is fixed by `quadConj` if and only if it lies in `ofZMod`. -/
theorem quadConj_eq_self_iff_exists_ofZMod {D c : ℕ} (z : QuadIntMod D c) :
    quadConj z = z ↔ ∃ r : ZMod c, z = ofZMod r := by
  rw [quadConj_eq_self_iff]
  exact ⟨fun him ↦ ⟨z.re, by ext <;> simp [him]⟩, by rintro ⟨r, rfl⟩; simp⟩

/-- `quadConj` commutes with `QuadIntMod.castHom`. -/
theorem quadConj_castHom {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (z : QuadIntMod D c₁) :
    quadConj (QuadIntMod.castHom h z) = QuadIntMod.castHom h (quadConj z) := by
  ext
  · simp only [quadConj_re, QuadIntMod.castHom_re, QuadIntMod.castHom_im, map_add]
  · simp only [quadConj_im, QuadIntMod.castHom_im, map_neg]

/-- Mod-$c$ quadratic trace $\mathrm{Tr}(x + y\omega) = 2x + y \in \mathrm{ZMod}\,c$. -/
def quadTrace {D c : ℕ} (z : QuadIntMod D c) : ZMod c := 2 * z.re + z.im

/-- Defining formula for `UnitaryShimura.quadTrace`. -/
theorem quadTrace_def {D c : ℕ} (z : QuadIntMod D c) : quadTrace z = 2 * z.re + z.im := rfl

/-- For every `z : QuadIntMod D c`, `z + quadConj z = ofZMod (quadTrace z)`. -/
theorem add_quadConj_eq_ofZMod_quadTrace {D c : ℕ} (z : QuadIntMod D c) :
    z + quadConj z = ofZMod (quadTrace z) := by
  ext
  · simp only [QuadIntMod.add_re, quadConj_re, ofZMod_re, quadTrace_def]; ring
  · simp only [QuadIntMod.add_im, quadConj_im, ofZMod_im]; ring

@[simp, grind =]
theorem quadTrace_zero (D c : ℕ) : quadTrace (0 : QuadIntMod D c) = 0 := by simp [quadTrace_def]

@[simp, grind =]
theorem quadTrace_add {D c : ℕ} (z₁ z₂ : QuadIntMod D c) :
    quadTrace (z₁ + z₂) = quadTrace z₁ + quadTrace z₂ := by
  simp only [quadTrace_def, QuadIntMod.add_re, QuadIntMod.add_im]; ring

@[simp, grind =]
theorem quadTrace_neg {D c : ℕ} (z : QuadIntMod D c) : quadTrace (-z) = -quadTrace z := by
  simp only [quadTrace_def, QuadIntMod.neg_re, QuadIntMod.neg_im]; ring

@[simp, grind =]
theorem quadTrace_quadConj {D c : ℕ} (z : QuadIntMod D c) :
    quadTrace (quadConj z) = quadTrace z := by
  simp only [quadTrace_def, quadConj_re, quadConj_im]; ring

@[simp, grind =]
theorem quadTrace_ofZMod_mul {D c : ℕ} (r : ZMod c) (z : QuadIntMod D c) :
    quadTrace (ofZMod r * z) = r * quadTrace z := by
  simp only [quadTrace_def, QuadIntMod.mul_re, QuadIntMod.mul_im, ofZMod_re, ofZMod_im]; ring

/-- `quadTrace` commutes with `QuadIntMod.castHom`. -/
theorem quadTrace_castHom {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (z : QuadIntMod D c₁) :
    quadTrace (QuadIntMod.castHom h z) = ZMod.castHom h (ZMod c₂) (quadTrace z) := by
  simp only [quadTrace_def, QuadIntMod.castHom_re, QuadIntMod.castHom_im, map_add, map_mul,
    map_ofNat]

/-- Mod-$c$ quadratic norm
$\mathrm{N}(x + y\omega) = x^2 + xy + \lfloor (1 + D)/4 \rfloor y^2 \in \mathrm{ZMod}\,c$. -/
def quadNorm {D c : ℕ} (z : QuadIntMod D c) : ZMod c :=
  z.re ^ 2 + z.re * z.im + (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * z.im ^ 2

/-- Defining formula for `UnitaryShimura.quadNorm`. -/
theorem quadNorm_def {D c : ℕ} (z : QuadIntMod D c) :
    quadNorm z = z.re ^ 2 + z.re * z.im + (((1 + (D : ℤ)) / 4 : ℤ) : ZMod c) * z.im ^ 2 := rfl

/-- For every `z : QuadIntMod D c`, `z * quadConj z = ofZMod (quadNorm z)`. -/
theorem mul_quadConj_eq_ofZMod_quadNorm {D c : ℕ} (z : QuadIntMod D c) :
    z * quadConj z = ofZMod (quadNorm z) := by
  ext
  · simp only [QuadIntMod.mul_re, quadConj_re, quadConj_im, ofZMod_re, quadNorm_def]; ring
  · simp only [QuadIntMod.mul_im, quadConj_re, quadConj_im, ofZMod_im]; ring

@[simp, grind =]
theorem quadNorm_zero (D c : ℕ) : quadNorm (0 : QuadIntMod D c) = 0 := by simp [quadNorm_def]

@[simp, grind =]
theorem quadNorm_one (D c : ℕ) : quadNorm (1 : QuadIntMod D c) = 1 := by simp [quadNorm_def]

@[simp, grind =]
theorem quadNorm_ofZMod {D c : ℕ} (r : ZMod c) : quadNorm (ofZMod (D := D) r) = r ^ 2 := by
  simp [quadNorm_def]

@[simp, grind =]
theorem quadNorm_quadConj {D c : ℕ} (z : QuadIntMod D c) :
    quadNorm (quadConj z) = quadNorm z := by
  simp only [quadNorm_def, quadConj_re, quadConj_im]; ring

@[simp, grind =]
theorem quadNorm_neg {D c : ℕ} (z : QuadIntMod D c) : quadNorm (-z) = quadNorm z := by
  simp only [quadNorm_def, QuadIntMod.neg_re, QuadIntMod.neg_im]; ring

/-- Multiplicativity of `quadNorm`. -/
@[simp, grind =]
theorem quadNorm_mul {D c : ℕ} (z₁ z₂ : QuadIntMod D c) :
    quadNorm (z₁ * z₂) = quadNorm z₁ * quadNorm z₂ := by
  simp only [quadNorm_def, QuadIntMod.mul_re, QuadIntMod.mul_im]; ring

/-- `quadNorm` commutes with `QuadIntMod.castHom`. -/
theorem quadNorm_castHom {D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (z : QuadIntMod D c₁) :
    quadNorm (QuadIntMod.castHom h z) = ZMod.castHom h (ZMod c₂) (quadNorm z) := by
  simp only [quadNorm_def, QuadIntMod.castHom_re, QuadIntMod.castHom_im, map_add, map_mul,
    map_pow, map_intCast]

/-- Agreement of `quadNorm` with `quadNormForm` on canonical `ZMod c` representatives. -/
theorem quadNorm_eq_quadNormForm {D c : ℕ} [NeZero c] (z : QuadIntMod D c) :
    quadNorm z = (quadNormForm D z.re.val z.im.val : ZMod c) := by
  rw [quadNormForm_cast_zmod, quadNorm_def]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- An element `z : QuadIntMod D c` is a unit if and only if `quadNorm z` is a unit in `ZMod c`. -/
theorem isUnit_iff_isUnit_quadNorm {D c : ℕ} (z : QuadIntMod D c) :
    IsUnit z ↔ IsUnit (quadNorm z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact IsUnit.of_mul_eq_one (quadNorm (↑u⁻¹ : QuadIntMod D c))
      (by rw [← quadNorm_mul, Units.mul_inv, quadNorm_one])
  · rintro ⟨v, hv⟩
    refine IsUnit.of_mul_eq_one (quadConj z * ofZMod (↑v⁻¹ : ZMod c)) ?_
    rw [← mul_assoc, mul_quadConj_eq_ofZMod_quadNorm, ← map_mul, ← hv, Units.mul_inv, map_one]

/-- Universal quotient homomorphism `R →+* QuadIntMod D c` from any commutative ring `R` with
$\mathbb{Z}$-basis $\{1, \omega\}$ satisfying $\omega^2 = \omega - \lfloor (1 + D)/4 \rfloor$. -/
noncomputable def homOfAdjoinOmega {R : Type*} [CommRing R] (D c : ℕ) (ω : R)
    (hω : ω ^ 2 = ω - (((1 + (D : ℤ)) / 4 : ℤ) : R))
    (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω)
    (hlin : ∀ a b : ℤ, (a : R) + (b : R) * ω = 0 → a = 0 ∧ b = 0) :
    R →+* QuadIntMod D c :=
  let coordA : R → ℤ := fun r ↦ Classical.choose (hgen r)
  let coordB : R → ℤ := fun r ↦ Classical.choose (Classical.choose_spec (hgen r))
  have hspec : ∀ r : R, r = coordA r + coordB r * ω :=
    fun r ↦ Classical.choose_spec (Classical.choose_spec (hgen r))
  have huniq : ∀ r : R, ∀ a b : ℤ, r = a + b * ω → coordA r = a ∧ coordB r = b := fun r a b hr ↦ by
    have hd : ((coordA r - a : ℤ) : R) + ((coordB r - b : ℤ) : R) * ω = 0 := by
      push_cast
      linear_combination (hspec r).symm.trans hr
    obtain ⟨ha, hb⟩ := hlin _ _ hd
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  { toFun := fun r ↦ ⟨(coordA r : ZMod c), (coordB r : ZMod c)⟩
    map_one' := by
      obtain ⟨ha, hb⟩ := huniq 1 1 0 (by simp)
      ext <;> simp [ha, hb]
    map_zero' := by
      obtain ⟨ha, hb⟩ := huniq 0 0 0 (by simp)
      ext <;> simp [ha, hb]
    map_add' := fun r₁ r₂ ↦ by
      obtain ⟨ha, hb⟩ := huniq (r₁ + r₂) (coordA r₁ + coordA r₂) (coordB r₁ + coordB r₂) (by
        conv_lhs => rw [hspec r₁, hspec r₂]
        push_cast; ring)
      ext <;> simp [ha, hb]
    map_mul' := fun r₁ r₂ ↦ by
      set k : ℤ := (1 + (D : ℤ)) / 4
      obtain ⟨ha, hb⟩ := huniq (r₁ * r₂)
        (coordA r₁ * coordA r₂ - k * coordB r₁ * coordB r₂)
        (coordA r₁ * coordB r₂ + coordB r₁ * coordA r₂ + coordB r₁ * coordB r₂) (by
          conv_lhs => rw [hspec r₁, hspec r₂]
          push_cast
          linear_combination (coordB r₁ : R) * (coordB r₂ : R) * hω)
      ext <;> simp [ha, hb, k] }

/-- On `a + b * ω`, `homOfAdjoinOmega` evaluates to `⟨a, b⟩`. -/
theorem homOfAdjoinOmega_apply_decomp {R : Type*} [CommRing R] (D c : ℕ) (ω : R)
    (hω : ω ^ 2 = ω - (((1 + (D : ℤ)) / 4 : ℤ) : R))
    (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω)
    (hlin : ∀ a b : ℤ, (a : R) + (b : R) * ω = 0 → a = 0 ∧ b = 0) (a b : ℤ) :
    homOfAdjoinOmega D c ω hω hgen hlin ((a : R) + (b : R) * ω) = ⟨a, b⟩ := by
  let r : R := (a : R) + (b : R) * ω
  have hspec : r = Classical.choose (hgen r) +
      Classical.choose (Classical.choose_spec (hgen r)) * ω :=
    Classical.choose_spec (Classical.choose_spec (hgen r))
  have hd : ((Classical.choose (hgen r) - a : ℤ) : R) +
      ((Classical.choose (Classical.choose_spec (hgen r)) - b : ℤ) : R) * ω = 0 := by
    push_cast; linear_combination hspec.symm
  obtain ⟨ha, hb⟩ := hlin _ _ hd
  have ha' : (Classical.choose (hgen r) : ℤ) = a := sub_eq_zero.mp ha
  have hb' : (Classical.choose (Classical.choose_spec (hgen r)) : ℤ) = b := sub_eq_zero.mp hb
  dsimp only [homOfAdjoinOmega, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  ext
  · change ((Classical.choose (hgen r) : ℤ) : ZMod c) = (a : ZMod c); rw [ha']
  · change ((Classical.choose (Classical.choose_spec (hgen r)) : ℤ) : ZMod c) = (b : ZMod c)
    rw [hb']

/-- The kernel of `homOfAdjoinOmega D c ω ...` is `Ideal.span {(c : R)}`. -/
theorem ker_homOfAdjoinOmega {R : Type*} [CommRing R] (D c : ℕ) (ω : R)
    (hω : ω ^ 2 = ω - (((1 + (D : ℤ)) / 4 : ℤ) : R))
    (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω)
    (hlin : ∀ a b : ℤ, (a : R) + (b : R) * ω = 0 → a = 0 ∧ b = 0) :
    RingHom.ker (homOfAdjoinOmega D c ω hω hgen hlin) = Ideal.span {(c : R)} := by
  ext r
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  obtain ⟨a, b, rfl⟩ := hgen r
  rw [homOfAdjoinOmega_apply_decomp]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ha : (c : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a c).mp (congrArg QuadIntMod.re h)
    have hb : (c : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b c).mp (congrArg QuadIntMod.im h)
    obtain ⟨qa, rfl⟩ := ha; obtain ⟨qb, rfl⟩ := hb
    exact ⟨(qa : R) + (qb : R) * ω, by push_cast; ring⟩
  · rintro ⟨s, hs⟩
    obtain ⟨qa, qb, rfl⟩ := hgen s
    have hd : ((a - (c : ℤ) * qa : ℤ) : R) + ((b - (c : ℤ) * qb : ℤ) : R) * ω = 0 := by
      push_cast; linear_combination hs
    obtain ⟨ha, hb⟩ := hlin _ _ hd
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
    ext <;> simp

/-- Canonical ring isomorphism `(R ⧸ Ideal.span {(c : R)}) ≃+* QuadIntMod D c` for any commutative
ring `R` with $\mathbb{Z}$-basis $\{1, \omega\}$ satisfying
$\omega^2 = \omega - \lfloor (1 + D)/4 \rfloor$. -/
noncomputable def equivOfAdjoinOmega {R : Type*} [CommRing R] (D c : ℕ) (ω : R)
    (hω : ω ^ 2 = ω - (((1 + (D : ℤ)) / 4 : ℤ) : R))
    (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω)
    (hlin : ∀ a b : ℤ, (a : R) + (b : R) * ω = 0 → a = 0 ∧ b = 0) :
    (R ⧸ Ideal.span {(c : R)}) ≃+* QuadIntMod D c :=
  (Ideal.quotEquivOfEq (ker_homOfAdjoinOmega D c ω hω hgen hlin).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := homOfAdjoinOmega D c ω hω hgen hlin) fun z ↦ by
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective z.re
      obtain ⟨b, hb⟩ := ZMod.intCast_surjective z.im
      exact ⟨(a : R) + (b : R) * ω, by
        rw [homOfAdjoinOmega_apply_decomp, ha, hb]⟩)

/-- Evaluation of `equivOfAdjoinOmega` on the quotient class of `a + b * ω`. -/
theorem equivOfAdjoinOmega_mk {R : Type*} [CommRing R] (D c : ℕ) (ω : R)
    (hω : ω ^ 2 = ω - (((1 + (D : ℤ)) / 4 : ℤ) : R))
    (hgen : ∀ r : R, ∃ a b : ℤ, r = a + b * ω)
    (hlin : ∀ a b : ℤ, (a : R) + (b : R) * ω = 0 → a = 0 ∧ b = 0) (a b : ℤ) :
    equivOfAdjoinOmega D c ω hω hgen hlin (Ideal.Quotient.mk _ ((a : R) + (b : R) * ω)) =
      ⟨a, b⟩ :=
  homOfAdjoinOmega_apply_decomp D c ω hω hgen hlin a b

end QuadIntModRing

/-! ### General mod-$c$ Hermitian matrices, Gauss sums, and representation counts -/

section HermitianMatricesAndGauss

/-- A matrix `A` over `QuadIntMod D c` is Hermitian if $A_{j i} = \overline{A_{i j}}$ and its
diagonal entries have vanishing $\omega$-coordinate. -/
def IsHermitianMod {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) : Prop :=
  (∀ i j, A j i = quadConj (A i j)) ∧ ∀ i, (A i i).im = 0

/-- Defining characterization of `UnitaryShimura.IsHermitianMod`. -/
theorem isHermitianMod_def {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    IsHermitianMod A ↔ (∀ i j, A j i = quadConj (A i j)) ∧ ∀ i, (A i i).im = 0 := Iff.rfl

/-- Because `quadConj ⟨x, y⟩ = ⟨x + y, -y⟩` has fixed subring `ofZMod (ZMod c)` in every
characteristic, conjugate-symmetry alone implies `(A i i).im = 0`. -/
theorem isHermitianMod_iff {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    IsHermitianMod A ↔ ∀ i j, A j i = quadConj (A i j) := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ (quadConj_eq_self_iff (A i i)).mp (h i i).symm⟩⟩

/-- Diagonal entries of a Hermitian matrix have vanishing `.im`. -/
theorem IsHermitianMod.im_diag_eq_zero {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) (i : Fin n) : (A i i).im = 0 := hA.2 i

/-- Diagonal entries of a Hermitian matrix lie in `ofZMod`. -/
theorem IsHermitianMod.diag_eq_ofZMod {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) (i : Fin n) : A i i = ofZMod (A i i).re := by
  ext <;> simp [hA.2 i]

/-- Matrix form of `IsHermitianMod`: `Aᵀ = A.map quadConj`. -/
theorem IsHermitianMod.transpose_eq_map_quadConj {n D c : ℕ}
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)} (hA : IsHermitianMod A) :
    Aᵀ = A.map quadConj :=
  Matrix.ext fun i j ↦ by simp [Matrix.transpose_apply, Matrix.map_apply, hA.1 i j]

/-- The determinant of any Hermitian matrix over `QuadIntMod D c` has vanishing `.im`. -/
theorem IsHermitianMod.det_im_eq_zero {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) : (A.det).im = 0 := by
  refine (quadConj_eq_self_iff A.det).mp ?_
  have hdet : quadConj A.det = (A.map quadConj).det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det quadConj A)
  rw [hdet, ← hA.transpose_eq_map_quadConj, Matrix.det_transpose]

/-- The determinant of any Hermitian matrix over `QuadIntMod D c` equals `ofZMod (A.det).re`. -/
theorem IsHermitianMod.det_eq_ofZMod {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) : A.det = ofZMod (A.det).re := by
  ext <;> simp [hA.det_im_eq_zero]

/-- `IsHermitianMod` is preserved under `QuadIntMod.castHom`. -/
theorem IsHermitianMod.map_castHom {n D c₁ c₂ : ℕ} (h : c₂ ∣ c₁)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D c₁)} (hA : IsHermitianMod A) :
    IsHermitianMod (A.map (QuadIntMod.castHom h)) :=
  (isHermitianMod_iff _).mpr fun i j ↦ by
    simp only [Matrix.map_apply, quadConj_castHom, hA.1 i j]

/-- A matrix `A` over `QuadIntMod D c` is unimodular Hermitian if it is Hermitian and `A.det` is a
unit in `QuadIntMod D c`. -/
def IsUnimodularHermitianMod {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) : Prop :=
  IsHermitianMod A ∧ IsUnit A.det

/-- Defining characterization of `UnitaryShimura.IsUnimodularHermitianMod`. -/
theorem isUnimodularHermitianMod_def {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    IsUnimodularHermitianMod A ↔ IsHermitianMod A ∧ IsUnit A.det := Iff.rfl

/-- `IsUnimodularHermitianMod` is preserved under `QuadIntMod.castHom`. -/
theorem IsUnimodularHermitianMod.map_castHom {n D c₁ c₂ : ℕ} (h : c₂ ∣ c₁)
    {A : Matrix (Fin n) (Fin n) (QuadIntMod D c₁)} (hA : IsUnimodularHermitianMod A) :
    IsUnimodularHermitianMod (A.map (QuadIntMod.castHom h)) := by
  refine ⟨hA.1.map_castHom h, ?_⟩
  have hdet : (A.map (QuadIntMod.castHom h)).det = QuadIntMod.castHom h A.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (QuadIntMod.castHom h) A).symm
  rw [hdet]
  exact hA.2.map _

/-- Canonical `ZMod c`-valued Hermitian quadratic form attached to `A`:
$Q_A(x) = \sum_i (A_{ii})_{\mathrm{re}}\,\mathrm{N}(x_i) +
\sum_{i < j} \mathrm{Tr}(\overline{x_i} A_{ij} x_j)$. -/
def hermitianQuadMod {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c))
    (x : Fin n → QuadIntMod D c) : ZMod c :=
  (∑ i : Fin n, (A i i).re * quadNorm (x i)) +
    ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), quadTrace (quadConj (x i) * A i j * x j)

/-- Defining formula for `UnitaryShimura.hermitianQuadMod`. -/
theorem hermitianQuadMod_def {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c))
    (x : Fin n → QuadIntMod D c) :
    hermitianQuadMod A x =
      (∑ i : Fin n, (A i i).re * quadNorm (x i)) +
        ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), quadTrace (quadConj (x i) * A i j * x j) := rfl

/-- When `IsHermitianMod A`, the full Hermitian inner product $\sum_{i,j} \overline{x_i} A_{ij} x_j$
equals `ofZMod (hermitianQuadMod A x)`. -/
theorem ofZMod_hermitianQuadMod {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) (x : Fin n → QuadIntMod D c) :
    ofZMod (hermitianQuadMod A x) =
      ∑ i : Fin n, ∑ j : Fin n, quadConj (x i) * A i j * x j := by
  let f : Fin n → Fin n → QuadIntMod D c := fun i j ↦ quadConj (x i) * A i j * x j
  have hrow (i : Fin n) : ∑ j : Fin n, f i j =
      f i i + (∑ j ∈ univ.filter (i < ·), f i j) + ∑ j ∈ univ.filter (· < i), f i j := by
    have hsplit := (sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ j = i) (f i)).symm
    have hdiag : ∑ j ∈ univ.filter (fun j : Fin n ↦ j = i), f i j = f i i := by
      have heq : univ.filter (fun j : Fin n ↦ j = i) = {i} := by ext j; simp
      rw [heq, sum_singleton]
    have hoff : ∑ j ∈ univ.filter (fun j : Fin n ↦ ¬ j = i), f i j =
        (∑ j ∈ univ.filter (i < ·), f i j) + ∑ j ∈ univ.filter (· < i), f i j := by
      rw [← sum_union (disjoint_filter.mpr fun j _ hlt hgt ↦ lt_asymm hlt hgt)]
      congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
      exact ne_iff_lt_or_gt.trans or_comm
    rw [hsplit, hdiag, hoff, add_assoc]
  change ofZMod (hermitianQuadMod A x) = ∑ i : Fin n, ∑ j : Fin n, f i j
  simp_rw [hrow, sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ univ.filter (· < i), f i j) =
      ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), f j i := by
    simp_rw [sum_filter]; exact sum_comm
  rw [hswap, add_assoc, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  have hdiag_term (i : Fin n) : f i i = ofZMod ((A i i).re * quadNorm (x i)) := by
    dsimp only [f]
    conv_lhs => rw [hA.diag_eq_ofZMod i]
    rw [show quadConj (x i) * ofZMod (A i i).re * x i =
        ofZMod (A i i).re * (x i * quadConj (x i)) by ring,
      mul_quadConj_eq_ofZMod_quadNorm, ← map_mul]
  have hoff_term (i j : Fin n) : f i j + f j i =
      ofZMod (quadTrace (quadConj (x i) * A i j * x j)) := by
    dsimp only [f]
    have hji : quadConj (x j) * A j i * x i = quadConj (quadConj (x i) * A i j * x j) := by
      rw [hA.1 i j, map_mul, map_mul, quadConj_quadConj]; ring
    rw [hji, add_quadConj_eq_ofZMod_quadTrace]
  simp_rw [hdiag_term, hoff_term]
  rw [hermitianQuadMod_def, map_add, map_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]

/-- Coordinate extraction for `hermitianQuadMod`: when `IsHermitianMod A`, `hermitianQuadMod A x` is
the `.re` part of $\sum_{i,j} \overline{x_i} A_{ij} x_j$. -/
theorem hermitianQuadMod_eq_re_sum {n D c : ℕ} {A : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (hA : IsHermitianMod A) (x : Fin n → QuadIntMod D c) :
    hermitianQuadMod A x = (∑ i : Fin n, ∑ j : Fin n, quadConj (x i) * A i j * x j).re := by
  have h := congrArg QuadIntMod.re (ofZMod_hermitianQuadMod hA x)
  simpa using h

/-- Conjugate-transpose congruence preserves `IsHermitianMod` (including `.im = 0` on the
diagonal). -/
theorem IsHermitianMod.conjTranspose_mul_self {m n D c : ℕ}
    {A : Matrix (Fin m) (Fin m) (QuadIntMod D c)} (hA : IsHermitianMod A)
    (P : Matrix (Fin m) (Fin n) (QuadIntMod D c)) :
    IsHermitianMod (Pᵀ * A * P.map quadConj) := by
  refine (isHermitianMod_iff _).mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, sum_mul, map_sum,
    map_mul, quadConj_quadConj]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [hA.1 l k]; ring

/-- Transformation law for `hermitianQuadMod` under `Pᵀ * A * P.map quadConj`. -/
theorem hermitianQuadMod_conjTranspose_mul_self {m n D c : ℕ}
    {A : Matrix (Fin m) (Fin m) (QuadIntMod D c)} (hA : IsHermitianMod A)
    (P : Matrix (Fin m) (Fin n) (QuadIntMod D c)) (x : Fin n → QuadIntMod D c) :
    hermitianQuadMod (Pᵀ * A * P.map quadConj) x =
      hermitianQuadMod A ((P.map quadConj).mulVec x) := by
  apply ofZMod_injective (D := D)
  rw [ofZMod_hermitianQuadMod (hA.conjTranspose_mul_self P), ofZMod_hermitianQuadMod hA]
  let T : Fin m → Fin m → Fin n → Fin n → QuadIntMod D c :=
    fun k l i j ↦ quadConj (x i) * P k i * A k l * quadConj (P l j) * x j
  have hL : ∑ i : Fin n, ∑ j : Fin n,
        quadConj (x i) * (Pᵀ * A * P.map quadConj) i j * x j =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin m, T k l i j := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by dsimp [T]; ring
  have hR : ∑ k : Fin m, ∑ l : Fin m,
        quadConj (((P.map quadConj).mulVec x) k) * A k l * ((P.map quadConj).mulVec x) l =
      ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n, T k l i j := by
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, quadConj_quadConj,
      sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by dsimp [T]; ring
  rw [hL, hR, sum_comm]
  calc
    (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, T k l i j)
      = ∑ j : Fin n, ∑ k : Fin m, ∑ i : Fin n, ∑ l : Fin m, T k l i j :=
          sum_congr rfl fun j _ ↦ sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin n, ∑ i : Fin n, ∑ l : Fin m, T k l i j := sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin m, ∑ i : Fin n, T k l i j :=
          sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ sum_comm
    _ = ∑ k : Fin m, ∑ l : Fin m, ∑ j : Fin n, ∑ i : Fin n, T k l i j :=
          sum_congr rfl fun k _ ↦ sum_comm
    _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n, T k l i j :=
          sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ sum_comm

/-- Hermitian congruence of $n \times n$ matrices over `QuadIntMod D c`:
$B = P^{\mathsf{T}} A \overline{P}$ for some $P \in \mathrm{GL}_n(\mathrm{QuadIntMod}\,D\,c)$. -/
def HermitianCongruent {n D c : ℕ} (A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)) : Prop :=
  ∃ P : (Matrix (Fin n) (Fin n) (QuadIntMod D c))ˣ,
    (P : Matrix (Fin n) (Fin n) (QuadIntMod D c))ᵀ * A *
      (P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj = B

/-- Defining characterization of `UnitaryShimura.HermitianCongruent`. -/
theorem hermitianCongruent_def {n D c : ℕ} (A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    HermitianCongruent A B ↔
      ∃ P : (Matrix (Fin n) (Fin n) (QuadIntMod D c))ˣ,
        (P : Matrix (Fin n) (Fin n) (QuadIntMod D c))ᵀ * A *
          (P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj = B := Iff.rfl

/-- Mapping `quadConj` over the identity matrix gives the identity matrix. -/
theorem map_quadConj_one (n D c : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj) = 1 := by
  ext i j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Reflexivity of `HermitianCongruent`. -/
@[refl]
theorem HermitianCongruent.refl {n D c : ℕ} (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    HermitianCongruent A A :=
  ⟨1, by rw [Units.val_one, Matrix.transpose_one, map_quadConj_one, Matrix.one_mul,
    Matrix.mul_one]⟩

/-- Symmetry of `HermitianCongruent`. -/
@[symm]
theorem HermitianCongruent.symm {n D c : ℕ} {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (h : HermitianCongruent A B) : HermitianCongruent B A := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P⁻¹, ?_⟩
  have h1 : ((↑P⁻¹ : Matrix (Fin n) (Fin n) (QuadIntMod D c))ᵀ *
      (P : Matrix (Fin n) (Fin n) (QuadIntMod D c))ᵀ) = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have h2 : ((P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, map_quadConj_one]
  calc
    (↑P⁻¹ : Matrix _ _ _)ᵀ * ((P : Matrix _ _ _)ᵀ * A * (P : Matrix _ _ _).map quadConj) *
        (↑P⁻¹ : Matrix _ _ _).map quadConj
      = ((↑P⁻¹ : Matrix _ _ _)ᵀ * (P : Matrix _ _ _)ᵀ) * A *
          ((P : Matrix _ _ _).map quadConj * (↑P⁻¹ : Matrix _ _ _).map quadConj) := by
        simp only [Matrix.mul_assoc]
    _ = A := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `HermitianCongruent`. -/
theorem HermitianCongruent.trans {n D c : ℕ} {A B C : Matrix (Fin n) (Fin n) (QuadIntMod D c)}
    (h₁ : HermitianCongruent A B) (h₂ : HermitianCongruent B C) : HermitianCongruent A C := by
  obtain ⟨P₁, rfl⟩ := h₁; obtain ⟨P₂, rfl⟩ := h₂
  refine ⟨P₁ * P₂, ?_⟩
  rw [Units.val_mul, Matrix.transpose_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

/-- `HermitianCongruent` is an equivalence relation. -/
theorem equivalence_hermitianCongruent (n D c : ℕ) :
    Equivalence (@HermitianCongruent n D c) :=
  ⟨HermitianCongruent.refl, HermitianCongruent.symm, HermitianCongruent.trans⟩

/-- `HermitianCongruent` is preserved under `QuadIntMod.castHom`. -/
theorem HermitianCongruent.map_castHom {n D c₁ c₂ : ℕ} (h : c₂ ∣ c₁)
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c₁)} (hAB : HermitianCongruent A B) :
    HermitianCongruent (A.map (QuadIntMod.castHom h)) (B.map (QuadIntMod.castHom h)) := by
  obtain ⟨P, rfl⟩ := hAB
  let φ : Matrix (Fin n) (Fin n) (QuadIntMod D c₁) →+* Matrix (Fin n) (Fin n) (QuadIntMod D c₂) :=
    RingHom.mapMatrix (QuadIntMod.castHom h)
  refine ⟨Units.map φ.toMonoidHom P, ?_⟩
  have htr : (φ P)ᵀ = φ (P : Matrix (Fin n) (Fin n) (QuadIntMod D c₁))ᵀ := by ext i j <;> rfl
  have hconj : (φ P).map quadConj = φ ((P : Matrix _ _ _).map quadConj) := by
    ext i j <;> exact congrArg _ (quadConj_castHom h _)
  change (φ P)ᵀ * φ A * (φ P).map quadConj =
    φ ((P : Matrix _ _ _)ᵀ * A * (P : Matrix _ _ _).map quadConj)
  rw [htr, hconj, ← map_mul, ← map_mul]

/-- Determinant identity under `Pᵀ * A * P.map quadConj`. -/
theorem det_conjTranspose_mul_self {n D c : ℕ} (A P : Matrix (Fin n) (Fin n) (QuadIntMod D c)) :
    (Pᵀ * A * P.map quadConj).det = A.det * ofZMod (quadNorm P.det) := by
  have hmap : (P.map quadConj).det = quadConj P.det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap,
    show P.det * A.det * quadConj P.det = A.det * (P.det * quadConj P.det) by ring,
    mul_quadConj_eq_ofZMod_quadNorm]

/-- `HermitianCongruent` preserves `IsHermitianMod`. -/
theorem HermitianCongruent.isHermitianMod_iff {n D c : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)} (h : HermitianCongruent A B) :
    IsHermitianMod A ↔ IsHermitianMod B := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨P, hP⟩ := h
    rw [← hP]
    exact hA.conjTranspose_mul_self (P : Matrix (Fin n) (Fin n) (QuadIntMod D c))
  · obtain ⟨P, hP⟩ := h.symm
    rw [← hP]
    exact hB.conjTranspose_mul_self (P : Matrix (Fin n) (Fin n) (QuadIntMod D c))

/-- `HermitianCongruent` preserves `IsUnimodularHermitianMod`. -/
theorem HermitianCongruent.isUnimodularHermitianMod_iff {n D c : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)} (h : HermitianCongruent A B) :
    IsUnimodularHermitianMod A ↔ IsUnimodularHermitianMod B := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨P, hP⟩ := h
    rw [← hP, isUnimodularHermitianMod_def, det_conjTranspose_mul_self]
    have hPdet : IsUnit (P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    exact ⟨hA.1.conjTranspose_mul_self _,
      hA.2.mul (((isUnit_iff_isUnit_quadNorm _).mp hPdet).map ofZMod)⟩
  · obtain ⟨P, hP⟩ := h.symm
    rw [← hP, isUnimodularHermitianMod_def, det_conjTranspose_mul_self]
    have hPdet : IsUnit (P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    exact ⟨hB.1.conjTranspose_mul_self _,
      hB.2.mul (((isUnit_iff_isUnit_quadNorm _).mp hPdet).map ofZMod)⟩

/-- Diagonal Hermitian matrix over `QuadIntMod D c` with integer diagonal entries `u : Fin n → ℤ`.
-/
def diagHermitianMod {n : ℕ} (D c : ℕ) (u : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) (QuadIntMod D c) :=
  Matrix.diagonal fun i ↦ ofZMod (u i : ZMod c)

/-- Defining formula for `UnitaryShimura.diagHermitianMod`. -/
theorem diagHermitianMod_def {n : ℕ} (D c : ℕ) (u : Fin n → ℤ) :
    diagHermitianMod D c u = Matrix.diagonal fun i ↦ ofZMod (u i : ZMod c) := rfl

/-- `diagHermitianMod D c u` is always Hermitian. -/
theorem isHermitianMod_diagHermitianMod {n : ℕ} (D c : ℕ) (u : Fin n → ℤ) :
    IsHermitianMod (diagHermitianMod D c u) :=
  (isHermitianMod_iff _).mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [diagHermitianMod]
    · simp [diagHermitianMod, hij, Ne.symm hij]

/-- `diagHermitianMod D c u` is unimodular if and only if every `(u i : ZMod c)` is a unit. -/
theorem isUnimodularHermitianMod_diagHermitianMod {n : ℕ} (D c : ℕ) {u : Fin n → ℤ}
    (hu : ∀ i, IsUnit (u i : ZMod c)) :
    IsUnimodularHermitianMod (diagHermitianMod D c u) := by
  refine ⟨isHermitianMod_diagHermitianMod D c u, ?_⟩
  rw [diagHermitianMod_def, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i ↦ (hu i).map ofZMod

/-- `diagHermitianMod` commutes with `QuadIntMod.castHom`. -/
@[simp]
theorem map_castHom_diagHermitianMod {n D c₁ c₂ : ℕ} (h : c₂ ∣ c₁) (u : Fin n → ℤ) :
    (diagHermitianMod D c₁ u).map (QuadIntMod.castHom h) = diagHermitianMod D c₂ u := by
  ext i j <;> by_cases hij : i = j <;> simp [diagHermitianMod, hij]

/-- On `diagHermitianMod D c u`, `hermitianQuadMod` reduces to $\sum_i u_i \mathrm{N}(x_i)$. -/
@[simp, grind =]
theorem hermitianQuadMod_diagHermitianMod {n : ℕ} (D c : ℕ) (u : Fin n → ℤ)
    (x : Fin n → QuadIntMod D c) :
    hermitianQuadMod (diagHermitianMod D c u) x = ∑ i : Fin n, (u i : ZMod c) * quadNorm (x i) := by
  rw [hermitianQuadMod_def]
  have hoff : ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
      quadTrace (quadConj (x i) * diagHermitianMod D c u i j * x j) = 0 :=
    sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ by
      rw [diagHermitianMod_def, Matrix.diagonal_apply_ne _ (ne_of_lt (mem_filter.mp hj).2)]
      simp
  rw [hoff, add_zero]
  exact sum_congr rfl fun i _ ↦ by simp [diagHermitianMod]

/-- General mod-$c$ Hermitian Gauss sum
$G_{D, A}(a, c) = \sum_{x \in (\mathcal{O}_D / c\mathcal{O}_D)^n} e(a\,Q_A(x) / c)$. -/
noncomputable def hermitianGaussSum {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) (a : ℤ) : ℂ :=
  ∑ x : Fin n → QuadIntMod D c, (ZMod.stdAddChar ((a : ZMod c) * hermitianQuadMod A x) : ℂ)

/-- Defining sum formula for `UnitaryShimura.hermitianGaussSum`. -/
theorem hermitianGaussSum_def {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) (a : ℤ) :
    hermitianGaussSum A a =
      ∑ x : Fin n → QuadIntMod D c,
        (ZMod.stdAddChar ((a : ZMod c) * hermitianQuadMod A x) : ℂ) := rfl

/-- At modulus `c = 1`, `hermitianGaussSum A a = 1`. -/
@[simp, grind =]
theorem hermitianGaussSum_one_modulus {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D 1)) (a : ℤ) :
    hermitianGaussSum A a = 1 := by
  rw [hermitianGaussSum_def]
  have h1 : ∀ z : ZMod 1, (ZMod.stdAddChar z : ℂ) = 1 :=
    fun z ↦ by rw [Subsingleton.elim z 0, AddChar.map_zero_eq_one]
  simp_rw [h1]
  simp [QuadIntMod.card]

/-- `hermitianGaussSum A a` depends on `a` only modulo `c`. -/
theorem hermitianGaussSum_congr_right {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) {a₁ a₂ : ℤ} (h : a₁ ≡ a₂ [ZMOD c]) :
    hermitianGaussSum A a₁ = hermitianGaussSum A a₂ :=
  sum_congr rfl fun x _ ↦ by rw [(ZMod.intCast_eq_intCast_iff a₁ a₂ c).mpr h]

/-- Equivalence `x ↦ (P.map quadConj).mulVec x` attached to a unit matrix `P`. -/
private def mulVecMapConjEquiv {n D c : ℕ}
    (P : (Matrix (Fin n) (Fin n) (QuadIntMod D c))ˣ) :
    (Fin n → QuadIntMod D c) ≃ (Fin n → QuadIntMod D c) where
  toFun x := ((P : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj).mulVec x
  invFun y := ((↑P⁻¹ : Matrix (Fin n) (Fin n) (QuadIntMod D c)).map quadConj).mulVec y
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, map_quadConj_one, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, map_quadConj_one, Matrix.one_mulVec]

/-- Congruence invariance of `hermitianGaussSum` for Hermitian matrices. -/
theorem HermitianCongruent.hermitianGaussSum_eq {n D c : ℕ} [NeZero c]
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)} (hA : IsHermitianMod A)
    (h : HermitianCongruent A B) (a : ℤ) :
    hermitianGaussSum A a = hermitianGaussSum B a := by
  obtain ⟨P, rfl⟩ := h
  rw [hermitianGaussSum_def, hermitianGaussSum_def]
  symm
  refine Fintype.sum_equiv (mulVecMapConjEquiv P) _ _ fun x ↦ ?_
  rw [hermitianQuadMod_conjTranspose_mul_self hA]
  rfl

/-- For `diagHermitianMod D c u`, `hermitianGaussSum` agrees with `diagHermitianGaussSum`. -/
@[simp]
theorem hermitianGaussSum_diagHermitianMod {n D c : ℕ} [NeZero c] (u : Fin n → ℤ) (a : ℤ) :
    hermitianGaussSum (diagHermitianMod D c u) a = diagHermitianGaussSum D u a c := by
  rw [hermitianGaussSum_def, diagHermitianGaussSum_eq_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ QuadIntMod.equivProd D c) _ _ fun x ↦ ?_
  congr 2
  rw [hermitianQuadMod_diagHermitianMod, Int.cast_mul]
  congr 1
  symm
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, quadNorm_eq_quadNormForm]; rfl

/-- General mod-$c$ Hermitian representation count
$N_{D, A}(m; c) = \#\{x \in (\mathcal{O}_D / c\mathcal{O}_D)^n \mid Q_A(x) \equiv m \pmod c\}$. -/
def hermitianRepCount {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) (m : ℤ) : ℕ :=
  Fintype.card {x : Fin n → QuadIntMod D c // hermitianQuadMod A x = (m : ZMod c)}

/-- Defining cardinality formula for `UnitaryShimura.hermitianRepCount`. -/
theorem hermitianRepCount_def {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) (m : ℤ) :
    hermitianRepCount A m =
      Fintype.card {x : Fin n → QuadIntMod D c // hermitianQuadMod A x = (m : ZMod c)} := rfl

/-- At modulus `c = 1`, `hermitianRepCount A m = 1`. -/
@[simp, grind =]
theorem hermitianRepCount_one_modulus {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D 1)) (m : ℤ) :
    hermitianRepCount A m = 1 := by
  rw [hermitianRepCount_def, Fintype.card_subtype]
  have hall : (univ.filter (fun x : Fin n → QuadIntMod D 1 ↦
      hermitianQuadMod A x = (m : ZMod 1))) = univ := by
    ext x; simp [Subsingleton.elim _ (m : ZMod 1)]
  rw [hall, card_univ, Fintype.card_fun, Fintype.card_fin, QuadIntMod.card]
  norm_num

/-- Finite Fourier inversion for `hermitianRepCount`. -/
theorem hermitianRepCount_eq_fourier {n D c : ℕ} [NeZero c]
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D c)) (m : ℤ) :
    (hermitianRepCount A m : ℂ) =
      (c : ℂ)⁻¹ * ∑ a : ZMod c,
        hermitianGaussSum A a.val * (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hsum : ∑ a : ZMod c,
        hermitianGaussSum A a.val * (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) =
      (c : ℂ) * (hermitianRepCount A m : ℂ) := by
    simp_rw [hermitianGaussSum_def, sum_mul]; rw [sum_comm]
    have hinner (x : Fin n → QuadIntMod D c) :
        ∑ a : ZMod c,
            (ZMod.stdAddChar (((a.val : ℕ) : ZMod c) * hermitianQuadMod A x) : ℂ) *
              (ZMod.stdAddChar (-a * (m : ZMod c)) : ℂ) =
          if hermitianQuadMod A x = (m : ZMod c) then (c : ℂ) else 0 := by
      simp_rw [ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul,
        show ∀ a : ZMod c, a * hermitianQuadMod A x + -a * (m : ZMod c) =
          a * (hermitianQuadMod A x - (m : ZMod c)) from fun a ↦ by ring]
      rw [AddChar.sum_mulShift (hermitianQuadMod A x - (m : ZMod c))
        (ZMod.isPrimitive_stdAddChar c), ZMod.card]
      by_cases hx : hermitianQuadMod A x = (m : ZMod c)
      · rw [ite_eq_left (sub_eq_zero.mpr hx), ite_eq_left hx]
      · rw [ite_eq_right (sub_ne_zero.mpr hx), ite_eq_right hx, Nat.cast_zero]
    simp_rw [show ∀ a : ZMod c, (((a.val : ℕ) : ℤ) : ZMod c) = ((a.val : ℕ) : ZMod c) from
      fun _ ↦ by rw [Int.cast_natCast], hinner]
    rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm,
      hermitianRepCount_def, Fintype.card_subtype]
  rw [hsum, inv_mul_cancel_left₀ hc0]

/-- Congruence invariance of `hermitianRepCount` for Hermitian matrices. -/
theorem HermitianCongruent.hermitianRepCount_eq {n D c : ℕ} [NeZero c]
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D c)} (hA : IsHermitianMod A)
    (h : HermitianCongruent A B) (m : ℤ) :
    hermitianRepCount A m = hermitianRepCount B m := by
  exact_mod_cast (by
    rw [hermitianRepCount_eq_fourier, hermitianRepCount_eq_fourier]
    congr 1; refine sum_congr rfl fun a _ ↦ ?_
    rw [h.hermitianGaussSum_eq hA] : (hermitianRepCount A m : ℂ) = (hermitianRepCount B m : ℂ))

/-- For `diagHermitianMod D c u`, `hermitianRepCount` agrees with `diagRepCount`. -/
@[simp]
theorem hermitianRepCount_diagHermitianMod {n D c : ℕ} [NeZero c] (u : Fin n → ℤ) (m : ℤ) :
    hermitianRepCount (diagHermitianMod D c u) m = diagRepCount D u m c := by
  exact_mod_cast (by
    rw [hermitianRepCount_eq_fourier, diagRepCount_eq_fourier]
    congr 1; refine sum_congr rfl fun a _ ↦ ?_
    rw [hermitianGaussSum_diagHermitianMod] :
    (hermitianRepCount (diagHermitianMod D c u) m : ℂ) = (diagRepCount D u m c : ℂ))

/-- Local Euler series attached to a prime-power family of Hermitian matrices
`A : ∀ ν : ℕ, Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))`. -/
noncomputable def hermitianLocalEulerSeriesFamily {n D p : ℕ} [Fact p.Prime]
    (A : ∀ ν : ℕ, Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))) (m : ℤ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
    ∑' ν : ℕ, (hermitianRepCount (A ν) m : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s)

/-- Defining series formula for `UnitaryShimura.hermitianLocalEulerSeriesFamily`. -/
theorem hermitianLocalEulerSeriesFamily_def {n D p : ℕ} [Fact p.Prime]
    (A : ∀ ν : ℕ, Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))) (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeriesFamily A m s =
      (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
        ∑' ν : ℕ, (hermitianRepCount (A ν) m : ℂ) * (p : ℂ) ^ (-(ν : ℂ) * s) := rfl

/-- Levelwise congruence invariance of `hermitianLocalEulerSeriesFamily`. -/
theorem hermitianLocalEulerSeriesFamily_congr {n D p : ℕ} [Fact p.Prime]
    {A B : ∀ ν : ℕ, Matrix (Fin n) (Fin n) (QuadIntMod D (p ^ ν))}
    (hA : ∀ ν, 1 ≤ ν → IsHermitianMod (A ν))
    (h : ∀ ν, 1 ≤ ν → HermitianCongruent (A ν) (B ν)) (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeriesFamily A m s = hermitianLocalEulerSeriesFamily B m s := by
  rw [hermitianLocalEulerSeriesFamily_def, hermitianLocalEulerSeriesFamily_def]
  congr 1; refine tsum_congr fun ν ↦ ?_
  rcases eq_or_ne ν 0 with rfl | hν
  · have hA0 : hermitianRepCount (A 0) m = 1 := by
      have hp0 : p ^ 0 = 1 := pow_zero p
      let M : Matrix (Fin n) (Fin n) (QuadIntMod D 1) := hp0 ▸ A 0
      simpa [M] using hermitianRepCount_one_modulus M m
    have hB0 : hermitianRepCount (B 0) m = 1 := by
      have hp0 : p ^ 0 = 1 := pow_zero p
      let M : Matrix (Fin n) (Fin n) (QuadIntMod D 1) := hp0 ▸ B 0
      simpa [M] using hermitianRepCount_one_modulus M m
    rw [hA0, hB0]
  · rw [(h ν (Nat.pos_of_ne_zero hν)).hermitianRepCount_eq (hA ν (Nat.pos_of_ne_zero hν))]

/-- On `fun ν ↦ diagHermitianMod D (p ^ ν) u`, `hermitianLocalEulerSeriesFamily` agrees with
`localEulerSeries`. -/
@[simp]
theorem hermitianLocalEulerSeriesFamily_diagHermitianMod {n D p : ℕ} [Fact p.Prime]
    (u : Fin n → ℤ) (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeriesFamily (fun ν ↦ diagHermitianMod D (p ^ ν) u) m s =
      localEulerSeries D u m p s := by
  rw [hermitianLocalEulerSeriesFamily_def, localEulerSeries_def]
  simp_rw [hermitianRepCount_diagHermitianMod]

/-- Local Euler series
$L_{D, A}^{(p)}(m; s) = (1 - p^{2n - 1 - s}) \sum_{\nu = 0}^\infty N_{D, A}(m; p^\nu)\,p^{-\nu s}$
for an integral Hermitian matrix `A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)`. -/
noncomputable def hermitianLocalEulerSeries {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)) (m : ℤ) (p : ℕ) [Fact p.Prime] (s : ℂ) : ℂ :=
  hermitianLocalEulerSeriesFamily (p := p) (fun ν ↦ A.map (QuadIntMod.modHom D (p ^ ν))) m s

/-- Defining series formula for `UnitaryShimura.hermitianLocalEulerSeries`. -/
theorem hermitianLocalEulerSeries_def {n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (QuadIntMod D 0)) (m : ℤ) (p : ℕ) [Fact p.Prime] (s : ℂ) :
    hermitianLocalEulerSeries A m p s =
      (1 - (p : ℂ) ^ ((2 * n - 1 : ℂ) - s)) *
        ∑' ν : ℕ, (hermitianRepCount (A.map (QuadIntMod.modHom D (p ^ ν))) m : ℂ) *
          (p : ℂ) ^ (-(ν : ℂ) * s) := rfl

/-- Congruence invariance of `hermitianLocalEulerSeries` under mod-$p^\nu$ congruence. -/
theorem hermitianLocalEulerSeries_congr_mod {n D : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D 0)} (hA : IsHermitianMod A)
    (p : ℕ) [Fact p.Prime]
    (h : ∀ ν, 1 ≤ ν →
      HermitianCongruent (A.map (QuadIntMod.modHom D (p ^ ν)))
        (B.map (QuadIntMod.modHom D (p ^ ν))))
    (m : ℤ) (s : ℂ) :
    hermitianLocalEulerSeries A m p s = hermitianLocalEulerSeries B m p s :=
  hermitianLocalEulerSeriesFamily_congr (fun _ _ ↦ hA.map_castHom _) h m s

/-- Congruence invariance of `hermitianLocalEulerSeries` under integral `HermitianCongruent`. -/
theorem HermitianCongruent.hermitianLocalEulerSeries_eq {n D : ℕ}
    {A B : Matrix (Fin n) (Fin n) (QuadIntMod D 0)} (hA : IsHermitianMod A)
    (h : HermitianCongruent A B) (m : ℤ) (p : ℕ) [Fact p.Prime] (s : ℂ) :
    hermitianLocalEulerSeries A m p s = hermitianLocalEulerSeries B m p s :=
  hermitianLocalEulerSeries_congr_mod hA p (fun _ _ ↦ h.map_castHom _) m s

/-- For `diagHermitianMod D 0 u`, `hermitianLocalEulerSeries` agrees with `localEulerSeries`. -/
@[simp]
theorem hermitianLocalEulerSeries_diagHermitianMod {n D : ℕ} (u : Fin n → ℤ) (m : ℤ)
    (p : ℕ) [Fact p.Prime] (s : ℂ) :
    hermitianLocalEulerSeries (diagHermitianMod D 0 u) m p s = localEulerSeries D u m p s := by
  rw [hermitianLocalEulerSeries,
    show (fun ν : ℕ ↦ (diagHermitianMod D 0 u).map (QuadIntMod.modHom D (p ^ ν))) =
      fun ν : ℕ ↦ diagHermitianMod D (p ^ ν) u from funext fun ν ↦ by
        rw [QuadIntMod.modHom_eq_castHom, map_castHom_diagHermitianMod]]
  exact hermitianLocalEulerSeriesFamily_diagHermitianMod u m s

end HermitianMatricesAndGauss

end UnitaryShimura
