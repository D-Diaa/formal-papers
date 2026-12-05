module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Unramified Quadratic DVR Norm-Fiber Counting

For an unramified quadratic extension of a discrete valuation ring `A` with odd finite residue
field of cardinality `q`, proves unconditionally under standard Lean axioms by Cayley
parametrization and Hensel lifting that every unit norm fiber modulo `ϖ ^ d` (`d ≥ 1`) has
cardinality `(q + 1) * q ^ (d - 1)`, together with a concrete instance over `ℤ_[3]`.
-/

public section

namespace UnitaryEndoscopy

/-! ## Part B: Unramified Quadratic DVR Norm Counting and `U(1, 1)` Fundamental Lemma -/

section UnramifiedDVR

/-- An **unramified quadratic discrete valuation ring setup**: a discrete valuation ring `A` with
uniformizer `ϖ`, odd finite residue field `A ⧸ (ϖ)`, and a non-square unit `ε : Aˣ`. -/
structure UnramifiedQuadraticDVR where
  /-- The base discrete valuation ring. -/
  A : Type*
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [isDVR : IsDiscreteValuationRing A]
  /-- A uniformizer of `A`. -/
  ϖ : A
  /-- Irreducibility of `ϖ`. -/
  irreducible_ϖ : Irreducible ϖ
  /-- Odd residue characteristic: `2` is a unit in `A`. -/
  two_isUnit : IsUnit (2 : A)
  [fintypeResidue : Fintype (A ⧸ Ideal.span {ϖ})]
  /-- A unit of `A` whose residue class is non-square. -/
  ε : Aˣ
  /-- The image of `ε` in `A ⧸ (ϖ)` is not a square. -/
  not_isSquare_ε : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ϖ}) (ε : A))

attribute [instance] UnramifiedQuadraticDVR.commRing UnramifiedQuadraticDVR.isDomain
  UnramifiedQuadraticDVR.isDVR UnramifiedQuadraticDVR.fintypeResidue

namespace UnramifiedQuadraticDVR

/-- The finite residue field `k = A ⧸ (ϖ)`. -/
abbrev residueField (D : UnramifiedQuadraticDVR) := D.A ⧸ Ideal.span {D.ϖ}

/-- The cardinality `q = |A ⧸ (ϖ)|` of the residue field. -/
def residueCard (D : UnramifiedQuadraticDVR) : ℕ := Fintype.card D.residueField

/-- The residue field has strictly positive cardinality. -/
theorem residueCard_pos (D : UnramifiedQuadraticDVR) : 0 < D.residueCard :=
  Fintype.card_pos_iff.mpr ⟨0⟩

/-- The residue field has nonzero cardinality. -/
theorem residueCard_ne_zero (D : UnramifiedQuadraticDVR) : D.residueCard ≠ 0 :=
  D.residueCard_pos.ne'

/-- The quotient ring `A ⧸ (ϖ ^ d)`. -/
abbrev modPow (D : UnramifiedQuadraticDVR) (d : ℕ) := D.A ⧸ Ideal.span {D.ϖ ^ d}

/-- The quadratic algebra `QuadraticAlgebra (A ⧸ (ϖ ^ d)) ε̄ 0`. -/
abbrev quadModPow (D : UnramifiedQuadraticDVR) (d : ℕ) :=
  QuadraticAlgebra (D.modPow d) (Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (D.ε : D.A)) 0

/-- The unramified quadratic ring of integers `B = QuadraticAlgebra A ε 0`. -/
abbrev quadRing (D : UnramifiedQuadraticDVR) := QuadraticAlgebra D.A (D.ε : D.A) 0

/-- The unramified quadratic field extension `E = QuadraticAlgebra (FractionRing A) ε 0`. -/
abbrev quadField (D : UnramifiedQuadraticDVR) :=
  QuadraticAlgebra (FractionRing D.A) (algebraMap D.A (FractionRing D.A) (D.ε : D.A)) 0

/-- The uniformizer `ϖ` viewed in `D.quadRing`. -/
def ϖQuad (D : UnramifiedQuadraticDVR) : D.quadRing := algebraMap D.A D.quadRing D.ϖ

/-- Unfolding lemma for `D.ϖQuad`. -/
theorem ϖQuad_def (D : UnramifiedQuadraticDVR) : D.ϖQuad = algebraMap D.A D.quadRing D.ϖ := by
  rfl

@[simp] theorem re_ϖQuad (D : UnramifiedQuadraticDVR) : D.ϖQuad.re = D.ϖ := by rfl

@[simp] theorem im_ϖQuad (D : UnramifiedQuadraticDVR) : D.ϖQuad.im = 0 := by rfl

theorem ϖ_ne_zero (D : UnramifiedQuadraticDVR) : D.ϖ ≠ 0 := D.irreducible_ϖ.ne_zero

/-- Field structure on `D.residueField`. -/
noncomputable scoped instance instFieldResidueField (D : UnramifiedQuadraticDVR) :
    Field D.residueField :=
  have _ : (Ideal.span {D.ϖ}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible D.irreducible_ϖ
  Ideal.Quotient.field (Ideal.span {D.ϖ})

/-- Canonical ring homomorphism `D.quadRing →+* D.quadField`. -/
def quadToField (D : UnramifiedQuadraticDVR) : D.quadRing →+* D.quadField where
  toFun z := ⟨algebraMap D.A (FractionRing D.A) z.re, algebraMap D.A (FractionRing D.A) z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  map_zero' := QuadraticAlgebra.ext (map_zero _) (map_zero _)
  map_add' x y := by ext <;> simp

/-- Canonical `Algebra` structure making `D.quadField` a `D.quadRing`-algebra. -/
scoped instance instAlgebraQuadRingQuadField (D : UnramifiedQuadraticDVR) :
    Algebra D.quadRing D.quadField := D.quadToField.toAlgebra

@[simp] theorem re_algebraMap_quad (D : UnramifiedQuadraticDVR) (z : D.quadRing) :
    (algebraMap D.quadRing D.quadField z).re = algebraMap D.A (FractionRing D.A) z.re := by rfl

@[simp] theorem im_algebraMap_quad (D : UnramifiedQuadraticDVR) (z : D.quadRing) :
    (algebraMap D.quadRing D.quadField z).im = algebraMap D.A (FractionRing D.A) z.im := by rfl

theorem algebraMap_quad_injective (D : UnramifiedQuadraticDVR) :
    Function.Injective (algebraMap D.quadRing D.quadField) := fun _ _ h ↦
  QuadraticAlgebra.ext
    (IsFractionRing.injective D.A (FractionRing D.A) (congrArg QuadraticAlgebra.re h))
    (IsFractionRing.injective D.A (FractionRing D.A) (congrArg QuadraticAlgebra.im h))

/-- Canonical reduction homomorphism `D.quadRing →+* D.quadModPow d`. -/
def quadToModPow (D : UnramifiedQuadraticDVR) (d : ℕ) : D.quadRing →+* D.quadModPow d where
  toFun z := ⟨Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) z.re,
    Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  map_zero' := QuadraticAlgebra.ext (map_zero _) (map_zero _)
  map_add' x y := by ext <;> simp

@[simp] theorem re_quadToModPow (D : UnramifiedQuadraticDVR) (d : ℕ) (z : D.quadRing) :
    (D.quadToModPow d z).re = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) z.re := by rfl

@[simp] theorem im_quadToModPow (D : UnramifiedQuadraticDVR) (d : ℕ) (z : D.quadRing) :
    (D.quadToModPow d z).im = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) z.im := by rfl

theorem norm_quadToModPow (D : UnramifiedQuadraticDVR) (d : ℕ) (z : D.quadRing) :
    (D.quadToModPow d z).norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) z.norm := by
  simp [QuadraticAlgebra.norm_def]

theorem quadToModPow_surjective (D : UnramifiedQuadraticDVR) (d : ℕ) :
    Function.Surjective (D.quadToModPow d) := fun ⟨a, b⟩ ↦ by
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨⟨a₀, b₀⟩, rfl⟩

theorem pow_ϖQuad_re (D : UnramifiedQuadraticDVR) (n : ℕ) :
    (D.ϖQuad ^ n).re = D.ϖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => simp [pow_succ, QuadraticAlgebra.re_mul, ih]

theorem pow_ϖQuad_im (D : UnramifiedQuadraticDVR) (n : ℕ) :
    (D.ϖQuad ^ n).im = 0 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => simp [pow_succ, QuadraticAlgebra.im_mul, ih]

theorem quadToModPow_eq_iff (D : UnramifiedQuadraticDVR) (d : ℕ) {x y : D.quadRing} :
    D.quadToModPow d x = D.quadToModPow d y ↔ D.ϖQuad ^ d ∣ (x - y) := by
  constructor
  · intro h
    have hre0 : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (x.re - y.re) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg QuadraticAlgebra.re h
    have him0 : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (x.im - y.im) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg QuadraticAlgebra.im h
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hre0) with ⟨c, hc⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp him0) with ⟨e, he⟩
    refine ⟨⟨c, e⟩, QuadraticAlgebra.ext ?_ ?_⟩ <;>
      simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        D.pow_ϖQuad_re d, D.pow_ϖQuad_im d, hc, he]
  · rintro ⟨w, hw⟩
    refine QuadraticAlgebra.ext ?_ ?_
    · change Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) x.re =
        Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) y.re
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨w.re, by simpa [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re d, D.pow_ϖQuad_im d]
        using congrArg QuadraticAlgebra.re hw⟩
    · change Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) x.im =
        Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) y.im
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨w.im, by simpa [QuadraticAlgebra.im_mul, D.pow_ϖQuad_re d, D.pow_ϖQuad_im d]
        using congrArg QuadraticAlgebra.im hw⟩

theorem isUnit_of_not_dvd_ϖ (D : UnramifiedQuadraticDVR) {a : D.A} (ha : ¬ D.ϖ ∣ a) :
    IsUnit a := by
  by_cases ha0 : a = 0
  · subst ha0; exact (ha (dvd_zero _)).elim
  · obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 D.irreducible_ϖ
    cases n with
    | zero => rw [pow_zero] at hn; exact hn.isUnit_iff.mpr isUnit_one
    | succ k =>
      rcases hn.symm with ⟨u, hu⟩; exact (ha ⟨D.ϖ ^ k * u, by rw [← hu, pow_succ']; ring⟩).elim

theorem not_dvd_pow_succ_of_associated (D : UnramifiedQuadraticDVR) {a : D.A} {n : ℕ}
    (hn : Associated a (D.ϖ ^ n)) : ¬ D.ϖ ^ (n + 1) ∣ a := fun h ↦ by
  rcases (h.trans hn.dvd) with ⟨c, hc⟩
  exact D.irreducible_ϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c,
    mul_left_cancel₀ (pow_ne_zero n D.ϖ_ne_zero)
      (by rw [mul_one, ← mul_assoc, ← pow_succ]; exact hc.symm)⟩)

/-- Because `ε` is non-square modulo `ϖ`, `ϖ ∣ z.norm` implies `ϖ ∣ z.re` and `ϖ ∣ z.im`. -/
theorem dvd_re_and_im_of_dvd_norm (D : UnramifiedQuadraticDVR) {z : D.quadRing}
    (h : D.ϖ ∣ z.norm) : D.ϖ ∣ z.re ∧ D.ϖ ∣ z.im := by
  have hk : Ideal.Quotient.mk (Ideal.span {D.ϖ}) z.norm = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, map_sub, map_mul] at hk
  set a := Ideal.Quotient.mk (Ideal.span {D.ϖ}) z.re
  set b := Ideal.Quotient.mk (Ideal.span {D.ϖ}) z.im
  have hab : a * a = Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A) * b * b := sub_eq_zero.mp hk
  have hb0 : b = 0 := by
    by_contra hb; apply D.not_isSquare_ε; refine ⟨a / b, ?_⟩
    field_simp [hb]; linear_combination -hab
  have ha0 : a = 0 := mul_self_eq_zero.mp (by rwa [hb0, mul_zero] at hab)
  exact ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha0),
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb0)⟩

/-- Every nonzero element of `D.quadRing` factors as `D.ϖQuad ^ n * u` (`n : ℕ`, `u : D.quadRingˣ`).
-/
theorem exists_eq_pow_mul_unit_quadRing (D : UnramifiedQuadraticDVR) {z : D.quadRing}
    (hz : z ≠ 0) : ∃ (n : ℕ) (u : D.quadRingˣ), z = D.ϖQuad ^ n * (u : D.quadRing) := by
  have extract : ∀ n : ℕ, D.ϖ ^ n ∣ z.re → D.ϖ ^ n ∣ z.im →
      (¬ D.ϖ ^ (n + 1) ∣ z.re ∨ ¬ D.ϖ ^ (n + 1) ∣ z.im) →
      ∃ u : D.quadRingˣ, z = D.ϖQuad ^ n * (u : D.quadRing) := by
    intro n ⟨a', ha'⟩ ⟨b', hb'⟩ hmax
    let w : D.quadRing := ⟨a', b'⟩
    have hzw : z = D.ϖQuad ^ n * w := QuadraticAlgebra.ext
      (by simp [w, QuadraticAlgebra.re_mul, D.pow_ϖQuad_re n, D.pow_ϖQuad_im n, ha'])
      (by simp [w, QuadraticAlgebra.im_mul, D.pow_ϖQuad_re n, D.pow_ϖQuad_im n, hb'])
    have hndvd : ¬ D.ϖ ∣ w.norm := fun hd ↦ by
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := D.dvd_re_and_im_of_dvd_norm hd
      have hc₁' : a' = D.ϖ * c₁ := hc₁; have hc₂' : b' = D.ϖ * c₂ := hc₂
      rcases hmax with hnr | hni
      · exact hnr ⟨c₁, by rw [ha', hc₁', pow_succ]; ring⟩
      · exact hni ⟨c₂, by rw [hb', hc₂', pow_succ]; ring⟩
    exact ⟨(QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (D.isUnit_of_not_dvd_ϖ hndvd)).unit, hzw⟩
  by_cases hre0 : z.re = 0
  · obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (fun h ↦ hz (QuadraticAlgebra.ext hre0 h)) D.irreducible_ϖ
    obtain ⟨u, hu⟩ := extract n (by rw [hre0]; exact dvd_zero _) hn.symm.dvd
      (Or.inr (D.not_dvd_pow_succ_of_associated hn))
    exact ⟨n, u, hu⟩
  · obtain ⟨n₁, hn₁⟩ := IsDiscreteValuationRing.associated_pow_irreducible hre0 D.irreducible_ϖ
    by_cases him0 : z.im = 0
    · obtain ⟨u, hu⟩ := extract n₁ hn₁.symm.dvd (by rw [him0]; exact dvd_zero _)
        (Or.inl (D.not_dvd_pow_succ_of_associated hn₁))
      exact ⟨n₁, u, hu⟩
    · obtain ⟨n₂, hn₂⟩ := IsDiscreteValuationRing.associated_pow_irreducible him0 D.irreducible_ϖ
      by_cases hle : n₁ ≤ n₂
      · obtain ⟨u, hu⟩ := extract n₁ hn₁.symm.dvd ((pow_dvd_pow D.ϖ hle).trans hn₂.symm.dvd)
          (Or.inl (D.not_dvd_pow_succ_of_associated hn₁))
        exact ⟨n₁, u, hu⟩
      · obtain ⟨u, hu⟩ := extract n₂ ((pow_dvd_pow D.ϖ (Nat.le_of_not_ge hle)).trans hn₁.symm.dvd)
          hn₂.symm.dvd (Or.inr (D.not_dvd_pow_succ_of_associated hn₂))
        exact ⟨n₂, u, hu⟩

theorem not_isSquare_ε_fractionRing (D : UnramifiedQuadraticDVR) :
    ¬ IsSquare (algebraMap D.A (FractionRing D.A) (D.ε : D.A)) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, b, hb, hxb⟩ := IsFractionRing.div_surjective (A := D.A) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hab : a * a = (D.ε : D.A) * (b * b) := by
    apply IsFractionRing.injective D.A (FractionRing D.A)
    have hbm : algebraMap D.A (FractionRing D.A) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D.A (FractionRing D.A))).mpr hb0
    have hx' : (algebraMap D.A (FractionRing D.A) a / algebraMap D.A (FractionRing D.A) b) *
        (algebraMap D.A (FractionRing D.A) a / algebraMap D.A (FractionRing D.A) b) =
        algebraMap D.A (FractionRing D.A) (D.ε : D.A) := by rw [hxb]; exact hx.symm
    rw [map_mul, map_mul, map_mul]; field_simp [hbm] at hx'; linear_combination hx'
  let z : D.quadRing := ⟨a, b⟩
  obtain ⟨n, u, hzu⟩ := D.exists_eq_pow_mul_unit_quadRing
    (show z ≠ 0 from fun h ↦ hb0 (by simpa [z] using congrArg QuadraticAlgebra.im h))
  have hznorm : z.norm = 0 := by simp [z, QuadraticAlgebra.norm_def, hab]; ring
  rw [hzu, map_mul, map_pow] at hznorm
  have hϖn : D.ϖQuad.norm ^ n ≠ 0 := by
    rw [show D.ϖQuad.norm = D.ϖ ^ 2 from QuadraticAlgebra.norm_algebraMap D.ϖ]
    exact pow_ne_zero _ (pow_ne_zero _ D.ϖ_ne_zero)
  exact not_isUnit_zero (((mul_eq_zero.mp hznorm).resolve_left hϖn) ▸
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit)

/-- Field structure on `D.quadField`. -/
noncomputable scoped instance instFieldQuadField (D : UnramifiedQuadraticDVR) :
    Field D.quadField :=
  have _ : Fact (¬ IsSquare (algebraMap D.A (FractionRing D.A) (D.ε : D.A))) :=
    ⟨D.not_isSquare_ε_fractionRing⟩
  inferInstance

/-- The uniformizer `ϖ` viewed as a unit in `D.quadField`. -/
noncomputable def ϖUnit (D : UnramifiedQuadraticDVR) : D.quadFieldˣ :=
  Units.mk0 (algebraMap D.quadRing D.quadField D.ϖQuad) fun h ↦
    D.ϖ_ne_zero (IsFractionRing.injective D.A (FractionRing D.A)
      (by simpa [re_algebraMap_quad] using congrArg QuadraticAlgebra.re h))

@[simp] theorem coe_ϖUnit (D : UnramifiedQuadraticDVR) :
    (D.ϖUnit : D.quadField) = algebraMap D.quadRing D.quadField D.ϖQuad := by rfl

/-- Every nonzero element of `D.quadField` factors as `D.ϖUnit ^ n * algebraMap u`. -/
theorem exists_eq_zpow_mul_unit_quadField (D : UnramifiedQuadraticDVR) {w : D.quadField}
    (hw : w ≠ 0) :
    ∃ (n : ℤ) (u : D.quadRingˣ),
      w = (D.ϖUnit : D.quadField) ^ n * algebraMap D.quadRing D.quadField (u : D.quadRing) := by
  obtain ⟨a₁, b₁, hb₁, hre⟩ := IsFractionRing.div_surjective (A := D.A) w.re
  obtain ⟨a₂, b₂, hb₂, him⟩ := IsFractionRing.div_surjective (A := D.A) w.im
  let dQuad : D.quadRing := ⟨b₁ * b₂, 0⟩
  have hd0 : dQuad ≠ 0 := fun h ↦ mul_ne_zero (nonZeroDivisors.ne_zero hb₁)
    (nonZeroDivisors.ne_zero hb₂) (by simpa [dQuad] using congrArg QuadraticAlgebra.re h)
  let z : D.quadRing := ⟨a₁ * b₂, a₂ * b₁⟩
  have hmul : algebraMap D.quadRing D.quadField dQuad * w =
      algebraMap D.quadRing D.quadField z := by
    have hb₁' : algebraMap D.A (FractionRing D.A) b₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D.A (FractionRing D.A))).mpr
        (nonZeroDivisors.ne_zero hb₁)
    have hb₂' : algebraMap D.A (FractionRing D.A) b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D.A (FractionRing D.A))).mpr
        (nonZeroDivisors.ne_zero hb₂)
    ext
    · simp only [QuadraticAlgebra.re_mul, re_algebraMap_quad, im_algebraMap_quad, dQuad, z,
        map_zero, map_mul, mul_zero, zero_mul, add_zero, ← hre]; field_simp [hb₁']
    · simp only [QuadraticAlgebra.im_mul, re_algebraMap_quad, im_algebraMap_quad, dQuad, z,
        map_zero, map_mul, mul_zero, zero_mul, add_zero, ← him]; field_simp [hb₂']
  have hz0 : z ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hmul
    exact hw ((mul_eq_zero.mp hmul).resolve_left
      (fun h0 ↦ hd0 (D.algebraMap_quad_injective (by simpa using h0))))
  obtain ⟨m, u₁, hzu⟩ := D.exists_eq_pow_mul_unit_quadRing hz0
  obtain ⟨k, u₂, hdu⟩ := D.exists_eq_pow_mul_unit_quadRing hd0
  refine ⟨(m : ℤ) - (k : ℤ), u₁ * u₂⁻¹, ?_⟩
  have hu₂ : algebraMap D.quadRing D.quadField (u₂ : D.quadRing) ≠ 0 :=
    fun h0 ↦ u₂.ne_zero (D.algebraMap_quad_injective (by simpa using h0))
  have hϖ0 : (D.ϖUnit : D.quadField) ≠ 0 := D.ϖUnit.ne_zero
  rw [hzu, hdu, map_mul, map_mul, map_pow, map_pow, ← coe_ϖUnit] at hmul
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hϖ0) hu₂)
  rw [hmul, zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast]
  have hu_mul : algebraMap D.quadRing D.quadField ((u₁ * u₂⁻¹ : D.quadRingˣ) : D.quadRing) *
      algebraMap D.quadRing D.quadField (u₂ : D.quadRing) =
      algebraMap D.quadRing D.quadField (u₁ : D.quadRing) := by rw [← map_mul]; simp
  calc (D.ϖUnit : D.quadField) ^ m * algebraMap D.quadRing D.quadField (u₁ : D.quadRing)
      = (D.ϖUnit : D.quadField) ^ m *
        (algebraMap D.quadRing D.quadField ((u₁ * u₂⁻¹ : D.quadRingˣ) : D.quadRing) *
          algebraMap D.quadRing D.quadField (u₂ : D.quadRing)) := by rw [hu_mul]
    _ = _ := by field_simp [pow_ne_zero k hϖ0]

theorem zpow_ϖUnit_mem_range_iff (D : UnramifiedQuadraticDVR) (n : ℤ) :
    (D.ϖUnit : D.quadField) ^ n ∈ Set.range (algebraMap D.quadRing D.quadField) ↔ 0 ≤ n := by
  constructor
  · rintro ⟨z, hz⟩; by_contra hn; push Not at hn
    let m : ℕ := (-n).toNat; have hm1 : 1 ≤ m := by omega
    rw [show n = -(m : ℤ) by omega, _root_.zpow_neg, zpow_natCast] at hz
    have h1 : D.ϖQuad ^ m * z = 1 := D.algebraMap_quad_injective (by
      rw [map_mul, map_pow, ← coe_ϖUnit, hz, mul_inv_cancel₀ (pow_ne_zero m D.ϖUnit.ne_zero),
        map_one])
    have hre : D.ϖ ^ m * z.re = 1 := by
      have hre0 := congrArg QuadraticAlgebra.re h1
      change (D.ϖQuad ^ m * z).re = (1 : D.A) at hre0
      simpa [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re m, D.pow_ϖQuad_im m] using hre0
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1; rw [hk, pow_succ] at hre
    exact D.irreducible_ϖ.not_isUnit (isUnit_of_dvd_one ⟨D.ϖ ^ k * z.re, by rw [← hre]; ring⟩)
  · intro hn; exact ⟨D.ϖQuad ^ n.toNat, by
      rw [map_pow, ← coe_ϖUnit, ← zpow_natCast, Int.toNat_of_nonneg hn]⟩

private theorem mk_add_pow_inj (D : UnramifiedQuadraticDVR) (d : ℕ) (base : D.A)
    {x y : D.A} (h : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (base + D.ϖ ^ d * x) =
      Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (base + D.ϖ ^ d * y)) :
    Ideal.Quotient.mk (Ideal.span {D.ϖ}) x = Ideal.Quotient.mk (Ideal.span {D.ϖ}) y := by
  have hsub : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (D.ϖ ^ d * (x - y)) = 0 := by
    have h' : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (base + D.ϖ ^ d * x) -
        Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (base + D.ϖ ^ d * y) = 0 := sub_eq_zero.mpr h
    rw [← map_sub] at h'; simpa [add_sub_add_left_eq_sub, mul_sub] using h'
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub) with ⟨q, hq⟩
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨q, mul_left_cancel₀ (pow_ne_zero d D.ϖ_ne_zero) (by rw [hq, pow_succ, mul_assoc])⟩

private theorem mk_add_pow_surj (D : UnramifiedQuadraticDVR) (d : ℕ) (base a : D.A)
    (ha : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) a =
      Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) base) :
    ∃ t : D.residueField, Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)})
      (base + D.ϖ ^ d * (Ideal.Quotient.mk_surjective t).choose) =
      Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) a := by
  have h0 : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (a - base) = 0 := by rw [map_sub, ha, sub_self]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨r, hr⟩
  let t := Ideal.Quotient.mk (Ideal.span {D.ϖ}) r
  refine ⟨t, ?_⟩
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have h1 : Ideal.Quotient.mk (Ideal.span {D.ϖ}) ((Ideal.Quotient.mk_surjective t).choose - r) =
      0 := by rw [map_sub, (Ideal.Quotient.mk_surjective t).choose_spec, sub_self]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1) with ⟨q, hq⟩
  exact ⟨q, by
    have hstep : base + D.ϖ ^ d * (Ideal.Quotient.mk_surjective t).choose - a =
        D.ϖ ^ d * ((Ideal.Quotient.mk_surjective t).choose - r) := by linear_combination -hr
    rw [hstep, hq, pow_succ, mul_assoc]⟩

/-- Equivalence `A ⧸ (ϖ ^ (d + 1)) ≃ A ⧸ (ϖ ^ d) × A ⧸ (ϖ)`. -/
noncomputable def modPowSuccEquiv (D : UnramifiedQuadraticDVR) (d : ℕ) :
    D.modPow (d + 1) ≃ D.modPow d × D.residueField := by
  let π : D.modPow (d + 1) →+* D.modPow d := Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.ϖ (Nat.le_succ d)))
  let liftD : D.modPow d → D.A := fun a ↦ (Ideal.Quotient.mk_surjective a).choose
  let liftK : D.residueField → D.A := fun t ↦ (Ideal.Quotient.mk_surjective t).choose
  let toPair : D.modPow d × D.residueField → D.modPow (d + 1) :=
    fun p ↦ Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) (liftD p.1 + D.ϖ ^ d * liftK p.2)
  refine (Equiv.ofBijective toPair ⟨?_, ?_⟩).symm
  · intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
    have h1 : a₁ = a₂ := by
      have hp := congrArg π h
      have hz : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (D.ϖ ^ d) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      change Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (liftD a₁ + D.ϖ ^ d * liftK t₁) =
        Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (liftD a₂ + D.ϖ ^ d * liftK t₂) at hp
      rw [map_add, map_add, map_mul, map_mul, hz, zero_mul, zero_mul, add_zero, add_zero,
        (Ideal.Quotient.mk_surjective a₁).choose_spec,
        (Ideal.Quotient.mk_surjective a₂).choose_spec] at hp; exact hp
    subst h1
    have ht := D.mk_add_pow_inj d (liftD a₁) h
    rw [(Ideal.Quotient.mk_surjective t₁).choose_spec,
      (Ideal.Quotient.mk_surjective t₂).choose_spec] at ht
    exact Prod.ext rfl ht
  · intro y; obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
    let a := Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) y₀
    obtain ⟨t, ht⟩ := D.mk_add_pow_surj d (liftD a) y₀
      (Ideal.Quotient.mk_surjective a).choose_spec.symm
    exact ⟨(a, t), ht⟩

/-- Finiteness of `D.modPow d` for all `d : ℕ`. -/
noncomputable scoped instance instFintypeModPow (D : UnramifiedQuadraticDVR) :
    ∀ d : ℕ, Fintype (D.modPow d)
  | 0 => have _ : Subsingleton (D.modPow 0) := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        pow_zero]; exact one_dvd _⟩
    Fintype.ofSubsingleton (0 : D.modPow 0)
  | d + 1 => have _ := D.instFintypeModPow d
    Fintype.ofEquiv (D.modPow d × D.residueField) (D.modPowSuccEquiv d).symm

/-- Finiteness of `D.quadModPow d` for all `d : ℕ`. -/
noncomputable scoped instance instFintypeQuadModPow (D : UnramifiedQuadraticDVR) (d : ℕ) :
    Fintype (D.quadModPow d) :=
  Fintype.ofEquiv (D.modPow d × D.modPow d)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of the quadratic extension of `D.residueField`. -/
noncomputable scoped instance instFintypeQuadResidue (D : UnramifiedQuadraticDVR) :
    Fintype (QuadraticAlgebra D.residueField
      (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) 0) :=
  Fintype.ofEquiv (D.residueField × D.residueField)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of norm fibers in `D.quadModPow d`. -/
noncomputable scoped instance instFintypeQuadModPowFiber (D : UnramifiedQuadraticDVR) (d : ℕ)
    (α : D.modPow d) : Fintype {u : D.quadModPow d // u.norm = α} := by
  classical exact Subtype.fintype _

/-- Finiteness of norm fibers over `D.residueField`. -/
noncomputable scoped instance instFintypeQuadResidueFiber (D : UnramifiedQuadraticDVR)
    (α : D.residueField) :
    Fintype {u : QuadraticAlgebra D.residueField
      (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) 0 // u.norm = α} := by
  classical exact Subtype.fintype _

private theorem two_ne_zero_residueField (D : UnramifiedQuadraticDVR) :
    (2 : D.residueField) ≠ 0 := fun h ↦ by
  have h2 : Ideal.Quotient.mk (Ideal.span {D.ϖ}) (2 : D.A) = 0 := by simpa [map_ofNat] using h
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2) with ⟨c, hc⟩
  let u2 : D.Aˣ := D.two_isUnit.unit
  exact D.irreducible_ϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c * ((u2⁻¹ : D.Aˣ) : D.A),
    by rw [← mul_assoc, ← hc]; exact u2.val_inv⟩)

private theorem eps_ne_zero_residueField (D : UnramifiedQuadraticDVR) :
    Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A) ≠ 0 := fun h ↦
  not_isUnit_zero (h ▸ D.ε.isUnit.map (Ideal.Quotient.mk (Ideal.span {D.ϖ})))

private theorem card_norm_one_residueField (D : UnramifiedQuadraticDVR) :
    Fintype.card {u : QuadraticAlgebra D.residueField
      (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) 0 // u.norm = 1} =
      D.residueCard + 1 := by
  classical
  let e : D.residueField := Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)
  have h2 := D.two_ne_zero_residueField; have he0 := D.eps_ne_zero_residueField
  have hdenom : ∀ t : D.residueField, 1 - e * t ^ 2 ≠ 0 := fun t ht ↦ by
    apply D.not_isSquare_ε
    have ht0 : t ≠ 0 := fun h ↦ by rw [h] at ht; simp at ht
    refine ⟨t⁻¹, ?_⟩; change e = t⁻¹ * t⁻¹; field_simp [ht0]; exact (sub_eq_zero.mp ht).symm
  let cayley : Option D.residueField → {u : QuadraticAlgebra D.residueField e 0 // u.norm = 1}
    | none => ⟨⟨-1, 0⟩, by rw [QuadraticAlgebra.norm_def]; simp⟩
    | some t => ⟨⟨(1 + e * t ^ 2) / (1 - e * t ^ 2), (2 * t) / (1 - e * t ^ 2)⟩, by
        have hd := hdenom t; rw [QuadraticAlgebra.norm_def]; simp only [zero_mul, add_zero]
        field_simp [hd]; ring⟩
  let invCayley : {u : QuadraticAlgebra D.residueField e 0 // u.norm = 1} → Option D.residueField :=
    fun u ↦ if u.1.re = -1 then none else some (u.1.im / (u.1.re + 1))
  have hleft : Function.LeftInverse invCayley cayley := by
    rintro (_ | t)
    · change (if (-1 : D.residueField) = -1 then none else _) = none
      exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    · simp only [cayley, invCayley]; have hd := hdenom t
      have hsum : (1 + e * t ^ 2) / (1 - e * t ^ 2) + 1 =
          (2 : D.residueField) / (1 - e * t ^ 2) := by field_simp [hd]; ring
      have hne : (1 + e * t ^ 2) / (1 - e * t ^ 2) ≠ -1 := fun h ↦
        (div_ne_zero h2 hd) (by rw [← hsum, h, neg_add_cancel])
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]; congr 1; rw [hsum]
      rw [div_div_div_cancel_right₀ hd]; field_simp [h2]
  have hright : Function.RightInverse invCayley cayley := by
    intro ⟨⟨a, b⟩, hnorm⟩
    have hab : a * a - e * b * b = 1 := by simpa [QuadraticAlgebra.norm_def] using hnorm
    dsimp only [invCayley]
    by_cases ha : a = -1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h ha).elim)]; subst ha
      have hb0 : b = 0 := mul_self_eq_zero.mp
        ((mul_eq_zero.mp (show e * (b * b) = 0 by linear_combination -hab)).resolve_left he0)
      subst hb0; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (ha h).elim)]; apply Subtype.ext
      have ha1 : a + 1 ≠ 0 := fun h ↦ ha (by linear_combination h)
      set t := b / (a + 1)
      have hdt : 1 - e * t ^ 2 = (2 : D.residueField) / (a + 1) := by
        dsimp [t]; field_simp [ha1]; linear_combination hab
      ext
      · change (1 + e * t ^ 2) / (1 - e * t ^ 2) = a
        rw [hdt]; dsimp [t]; field_simp [ha1, h2]; linear_combination -hab
      · change (2 * t) / (1 - e * t ^ 2) = b
        rw [hdt]; dsimp [t]; field_simp [ha1, h2]
  have hc := Fintype.card_congr (⟨cayley, invCayley, hleft, hright⟩ :
    Option D.residueField ≃ {u : QuadraticAlgebra D.residueField e 0 // u.norm = 1})
  rw [Fintype.card_option] at hc; exact hc.symm

private theorem card_norm_unit_residueField (D : UnramifiedQuadraticDVR) (α : D.residueFieldˣ) :
    Fintype.card {u : QuadraticAlgebra D.residueField
      (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) 0 // u.norm = (α : D.residueField)} =
      D.residueCard + 1 := by
  classical
  let e : D.residueField := Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)
  have _ : Fact (¬ IsSquare e) := ⟨D.not_isSquare_ε⟩
  let Q := QuadraticAlgebra D.residueField e 0
  have hcardQ : Fintype.card Q = D.residueCard ^ 2 := by
    rw [Fintype.card_congr (⟨fun z ↦ (z.re, z.im), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩ : Q ≃ D.residueField × D.residueField), Fintype.card_prod, residueCard, sq]
  let N : Qˣ →* D.residueFieldˣ := Units.map QuadraticAlgebra.norm
  have hker_card : Fintype.card N.ker = D.residueCard + 1 :=
    (Fintype.card_congr (⟨fun u ↦ ⟨(u.1 : Q), congrArg Units.val u.2⟩,
      fun u ↦ ⟨(QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [u.2]; exact isUnit_one)).unit,
        Units.ext u.2⟩,
      fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ Subtype.ext rfl⟩ :
      N.ker ≃ {u : Q // u.norm = 1})).trans D.card_norm_one_residueField
  have hq_pos : 1 ≤ D.residueCard := Fintype.card_pos_iff.mpr ⟨0⟩
  have hprod : Fintype.card N.range * Fintype.card N.ker = Fintype.card Qˣ := by
    have h1 := Subgroup.card_mul_index N.ker
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv]
      at h1
    linarith
  have hrange_card : Nat.card N.range = Nat.card D.residueFieldˣ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
    rw [hker_card, Fintype.card_units, hcardQ] at hprod
    have hsq : D.residueCard ^ 2 - 1 = (D.residueCard - 1) * (D.residueCard + 1) := by
      zify [hq_pos, show 1 ≤ D.residueCard ^ 2 by nlinarith]; ring
    rw [hsq] at hprod; exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) hprod
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, N u₀ = α :=
    ((Subgroup.eq_top_of_card_eq _ hrange_card) ▸ Subgroup.mem_top α : α ∈ N.range)
  let efiber : N.ker ≃ {u : Q // u.norm = (α : D.residueField)} :=
    ⟨fun v ↦ ⟨((u₀ * v.1 : Qˣ) : Q), by
        have h1 : (u₀ : Q).norm = (α : D.residueField) := congrArg Units.val hu₀
        have h2 : (v.1 : Q).norm = 1 := congrArg Units.val v.2
        rw [Units.val_mul, map_mul, h1, h2, mul_one]⟩,
     fun u ↦ ⟨u₀⁻¹ * (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        (by rw [u.2]; exact α.isUnit)).unit,
        Units.ext (by rw [map_mul, map_inv, hu₀]; change (α⁻¹ : D.residueFieldˣ).val * u.1.norm = 1
                      rw [u.2]; exact α.inv_val)⟩,
     fun _ ↦ Subtype.ext (Units.ext (by simp)), fun _ ↦ Subtype.ext (by simp)⟩
  exact (Fintype.card_congr efiber).symm.trans hker_card

private theorem card_norm_unit_step (D : UnramifiedQuadraticDVR) (d : ℕ) (hd : 1 ≤ d)
    (α : (D.modPow (d + 1))ˣ) :
    let π : D.modPow (d + 1) →+* D.modPow d := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.ϖ (Nat.le_succ d)))
    Fintype.card {u : D.quadModPow (d + 1) // u.norm = (α : D.modPow (d + 1))} =
      Fintype.card {u₀ : D.quadModPow d // u₀.norm = (Units.map π.toMonoidHom α : D.modPow d)} *
        D.residueCard := by
  classical
  dsimp only
  let π : D.modPow (d + 1) →+* D.modPow d := Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow D.ϖ (Nat.le_succ d)))
  let α₀ : (D.modPow d)ˣ := Units.map π.toMonoidHom α
  let red : D.quadModPow (d + 1) →+* D.quadModPow d :=
    ⟨⟨⟨fun z ↦ ⟨π z.re, π z.im⟩, QuadraticAlgebra.ext (map_one _) (map_zero _)⟩,
      fun x y ↦ by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, π]⟩,
      QuadraticAlgebra.ext (map_zero _) (map_zero _), fun x y ↦ by ext <;> simp⟩
  let proj : {u : D.quadModPow (d + 1) // u.norm = (α : D.modPow (d + 1))} →
      {u₀ : D.quadModPow d // u₀.norm = (α₀ : D.modPow d)} :=
    fun u ↦ ⟨red u.1, by
      have hn : (red u.1).norm = π u.1.norm := by simp [red, QuadraticAlgebra.norm_def, π]
      rw [hn, u.2]; rfl⟩
  have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ] at hfib_sum; rw [hfib_sum]
  have hfiber : ∀ u₀ : {u₀ : D.quadModPow d // u₀.norm = (α₀ : D.modPow d)},
      (Finset.univ.filter fun u ↦ proj u = u₀).card = D.residueCard := by
    intro ⟨u₀, hu₀⟩; rw [← Fintype.card_subtype]
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective u₀.re
    obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective u₀.im
    obtain ⟨αA, hαA⟩ := Ideal.Quotient.mk_surjective (α : D.modPow (d + 1))
    have hα₀A : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) αA = (α₀ : D.modPow d) := by
      change π (Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)}) αA) = _; rw [hαA]; rfl
    rcases (show D.ϖ ^ d ∣ (αA - (a₀ * a₀ - (D.ε : D.A) * b₀ * b₀)) by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub,
        map_mul, map_mul, map_mul, hα₀A, ha₀, hb₀]
      have hnorm' : u₀.re * u₀.re -
          Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (D.ε : D.A) * u₀.im * u₀.im =
          (α₀ : D.modPow d) := by simpa [QuadraticAlgebra.norm_def] using hu₀
      rw [hnorm', sub_self]) with ⟨cA, hcA⟩
    let mkK : D.A →+* D.residueField := Ideal.Quotient.mk (Ideal.span {D.ϖ})
    let liftK : D.residueField → D.A := fun t ↦ (Ideal.Quotient.mk_surjective t).choose
    have hliftK : ∀ t, mkK (liftK t) = t := fun t ↦ (Ideal.Quotient.mk_surjective t).choose_spec
    let cK := mkK cA; let u₁ := mkK (2 * a₀); let u₂ := mkK (-(2 * (D.ε : D.A) * b₀))
    have hmk2 : mkK 2 = (2 : D.residueField) := map_ofNat mkK 2
    have hu_nz : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
      by_contra hboth; push Not at hboth
      have ha_zero : mkK a₀ = 0 :=
        (mul_eq_zero.mp (by simpa [u₁, map_mul, hmk2] using hboth.1)).resolve_left
          D.two_ne_zero_residueField
      have hb_zero : mkK b₀ = 0 := by
        have h2 : (2 * mkK (D.ε : D.A)) * mkK b₀ = 0 := by
          have h2' : -(2 * mkK (D.ε : D.A) * mkK b₀) = 0 := by
            simpa [u₂, map_neg, map_mul, hmk2] using hboth.2
          linear_combination -h2'
        exact (mul_eq_zero.mp h2).resolve_left
          (mul_ne_zero D.two_ne_zero_residueField D.eps_ne_zero_residueField)
      have hϖd0 : mkK (D.ϖ ^ d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr (dvd_pow_self D.ϖ (by omega)))
      have hα0 : mkK αA = 0 := by
        rw [show αA = a₀ * a₀ - (D.ε : D.A) * b₀ * b₀ + D.ϖ ^ d * cA by linear_combination hcA]
        simp [ha_zero, hb_zero, hϖd0]
      let π₁ : D.modPow (d + 1) →+* D.residueField := Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self D.ϖ (by omega)))
      exact not_isUnit_zero (hα0 ▸ (show mkK αA = π₁ (α : D.modPow (d + 1)) by rw [← hαA]; rfl) ▸
        α.isUnit.map π₁)
    let mkD1 := Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (d + 1)})
    have hnorm_cond : ∀ x y : D.residueField,
        (⟨mkD1 (a₀ + D.ϖ ^ d * liftK x), mkD1 (b₀ + D.ϖ ^ d * liftK y)⟩ :
          D.quadModPow (d + 1)).norm = (α : D.modPow (d + 1)) ↔ u₁ * x + u₂ * y = cK := by
      intro x y; rw [← hαA, QuadraticAlgebra.norm_def]; simp only [zero_mul, add_zero]
      change mkD1 (a₀ + D.ϖ ^ d * liftK x) * mkD1 (a₀ + D.ϖ ^ d * liftK x) -
          mkD1 (D.ε : D.A) * mkD1 (b₀ + D.ϖ ^ d * liftK y) * mkD1 (b₀ + D.ϖ ^ d * liftK y) =
          mkD1 αA ↔ u₁ * x + u₂ * y = cK
      rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, ← sub_eq_zero, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      rcases (show D.ϖ ^ (d + 1) ∣ D.ϖ ^ d * D.ϖ ^ d by
        rw [← pow_add]; exact pow_dvd_pow D.ϖ (by omega)) with ⟨r, hr⟩
      have hexp : (a₀ + D.ϖ ^ d * liftK x) * (a₀ + D.ϖ ^ d * liftK x) -
          (D.ε : D.A) * (b₀ + D.ϖ ^ d * liftK y) * (b₀ + D.ϖ ^ d * liftK y) - αA =
          D.ϖ ^ d * (2 * a₀ * liftK x + -(2 * (D.ε : D.A) * b₀) * liftK y - cA) +
          D.ϖ ^ (d + 1) * (r * (liftK x * liftK x - (D.ε : D.A) * liftK y * liftK y)) := by
        linear_combination -hcA + (liftK x * liftK x - (D.ε : D.A) * liftK y * liftK y) * hr
      rw [hexp, dvd_add_left (dvd_mul_right _ _)]
      constructor
      · rintro ⟨q, hq⟩
        have hdvd : D.ϖ ∣ (2 * a₀ * liftK x + -(2 * (D.ε : D.A) * b₀) * liftK y - cA) :=
          ⟨q, mul_left_cancel₀ (pow_ne_zero d D.ϖ_ne_zero) (by rw [hq, pow_succ, mul_assoc])⟩
        have hk0 : mkK (2 * a₀ * liftK x + -(2 * (D.ε : D.A) * b₀) * liftK y - cA) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
        simpa [u₁, u₂, cK, hliftK, sub_eq_zero] using hk0
      · intro hlin
        have hk0 : mkK (2 * a₀ * liftK x + -(2 * (D.ε : D.A) * b₀) * liftK y - cA) = 0 := by
          simpa [u₁, u₂, cK, hliftK, sub_eq_zero] using hlin
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk0) with ⟨q, hq⟩
        exact ⟨q, by rw [hq, pow_succ, mul_assoc]⟩
    let toFib : {p : D.residueField × D.residueField // u₁ * p.1 + u₂ * p.2 = cK} →
        {u : {u : D.quadModPow (d + 1) // u.norm = (α : D.modPow (d + 1))} //
          proj u = ⟨u₀, hu₀⟩} := fun ⟨⟨x, y⟩, hxy⟩ ↦
      ⟨⟨⟨mkD1 (a₀ + D.ϖ ^ d * liftK x), mkD1 (b₀ +
        D.ϖ ^ d * liftK y)⟩, (hnorm_cond x y).mpr hxy⟩, by
        have hz : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (D.ϖ ^ d) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        apply Subtype.ext; ext
        · change Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (a₀ + D.ϖ ^ d * liftK x) = u₀.re
          rw [map_add, map_mul, hz, zero_mul, add_zero, ha₀]
        · change Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (b₀ + D.ϖ ^ d * liftK y) = u₀.im
          rw [map_add, map_mul, hz, zero_mul, add_zero, hb₀]⟩
    have hbij : Function.Bijective toFib := by
      refine ⟨fun ⟨⟨x₁, y₁⟩, _⟩ ⟨⟨x₂, y₂⟩, _⟩ h ↦ Subtype.ext (Prod.ext ?_ ?_), ?_⟩
      · have hx := D.mk_add_pow_inj d a₀ (congrArg (fun v ↦ v.1.1.re) h)
        rwa [hliftK, hliftK] at hx
      · have hy := D.mk_add_pow_inj d b₀ (congrArg (fun v ↦ v.1.1.im) h)
        rwa [hliftK, hliftK] at hy
      · rintro ⟨⟨⟨uRe, uIm⟩, hunorm⟩, hproj⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective uRe
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective uIm
        obtain ⟨x, hx⟩ := D.mk_add_pow_surj d a₀ a
          (by rw [ha₀]; exact congrArg (fun v ↦ v.1.re) hproj)
        obtain ⟨y, hy⟩ := D.mk_add_pow_surj d b₀ b
          (by rw [hb₀]; exact congrArg (fun v ↦ v.1.im) hproj)
        exact ⟨⟨(x, y), (hnorm_cond x y).mp (by rw [hx, hy]; exact hunorm)⟩,
          Subtype.ext (Subtype.ext (QuadraticAlgebra.ext hx hy))⟩
    rw [← Fintype.card_congr (Equiv.ofBijective toFib hbij)]
    rcases hu_nz with h1 | h2
    · rw [← Fintype.card_congr (⟨fun y ↦ ⟨(u₁⁻¹ * (cK - u₂ * y), y), by field_simp [h1]; ring⟩,
        fun p ↦ p.1.2, fun _ ↦ rfl, fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext (Prod.ext
          (by field_simp [h1]; linear_combination -hxy) rfl)⟩ :
        D.residueField ≃ {p : D.residueField × D.residueField // u₁ * p.1 + u₂ * p.2 = cK}),
        residueCard]
    · rw [← Fintype.card_congr (⟨fun x ↦ ⟨(x, u₂⁻¹ * (cK - u₁ * x)), by field_simp [h2]; ring⟩,
        fun p ↦ p.1.1, fun _ ↦ rfl, fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext (Prod.ext rfl
          (by field_simp [h2]; linear_combination -hxy))⟩ :
        D.residueField ≃ {p : D.residueField × D.residueField // u₁ * p.1 + u₂ * p.2 = cK}),
        residueCard]
  rw [Finset.sum_congr rfl (fun u₀ _ ↦ hfiber u₀), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Exact congruence norm-fiber counting theorem**: for every `d ≥ 1` and every unit `α` of
`A ⧸ (ϖ ^ d)`, `Fintype.card {u : D.quadModPow d // u.norm = α} = (q + 1) * q ^ (d - 1)`. -/
theorem card_quadAlg_norm_eq_unit_mod_pow (D : UnramifiedQuadraticDVR) :
    ∀ (d : ℕ), 1 ≤ d → ∀ (α : (D.modPow d)ˣ),
      Fintype.card {u : D.quadModPow d // u.norm = (α : D.modPow d)} =
        (D.residueCard + 1) * D.residueCard ^ (d - 1) := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    intro α
    cases k with
    | zero =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      let eqR : D.modPow 1 ≃+* D.residueField := Ideal.quotEquivOfEq (by rw [pow_one])
      let αK : D.residueFieldˣ := Units.map eqR.toMonoidHom α
      let efib : {u : D.quadModPow 1 // u.norm = (α : D.modPow 1)} ≃
          {u : QuadraticAlgebra D.residueField
              (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) 0 //
            u.norm = (αK : D.residueField)} :=
        ⟨fun ⟨u, hu⟩ ↦ ⟨⟨eqR u.re, eqR u.im⟩, by
            have hε : eqR (Ideal.Quotient.mk (Ideal.span {D.ϖ ^ 1}) (D.ε : D.A)) =
                Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A) := rfl
            simpa [QuadraticAlgebra.norm_def, hε, αK] using congrArg eqR hu⟩,
         fun ⟨u, hu⟩ ↦ ⟨⟨eqR.symm u.re, eqR.symm u.im⟩, by
            have hε : eqR.symm (Ideal.Quotient.mk (Ideal.span {D.ϖ}) (D.ε : D.A)) =
                Ideal.Quotient.mk (Ideal.span {D.ϖ ^ 1}) (D.ε : D.A) := by
              apply eqR.injective; rw [RingEquiv.apply_symm_apply]; rfl
            simpa [QuadraticAlgebra.norm_def, hε, αK] using congrArg eqR.symm hu⟩,
         fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (QuadraticAlgebra.ext (eqR.symm_apply_apply _)
           (eqR.symm_apply_apply _)),
         fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (QuadraticAlgebra.ext (eqR.apply_symm_apply _)
           (eqR.apply_symm_apply _))⟩
      rw [Fintype.card_congr efib]; exact D.card_norm_unit_residueField αK
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rw [D.card_norm_unit_step (m + 1) hm1 α, ih hm1]
      simp only [Nat.add_sub_cancel]; rw [pow_succ, mul_assoc]

end UnramifiedQuadraticDVR

/-- Concrete zero-axiom instance of `UnramifiedQuadraticDVR` over `ℤ_[3]` (`ϖ = 3`, `q = 3`,
`ε = 2`). -/
noncomputable def padicIntThreeUnramifiedDVR : UnramifiedQuadraticDVR where
  A := ℤ_[3]
  ϖ := (3 : ℤ_[3])
  irreducible_ϖ := PadicInt.irreducible_p
  two_isUnit := PadicInt.isUnit_natCast_iff.mpr (by decide)
  fintypeResidue := by
    have hmax : Ideal.span {(3 : ℤ_[3])} = IsLocalRing.maximalIdeal ℤ_[3] :=
      (Irreducible.maximalIdeal_eq (R := ℤ_[3]) PadicInt.irreducible_p).symm
    let e : (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3])}) ≃+* ZMod 3 :=
      (Ideal.quotEquivOfEq hmax).trans PadicInt.residueField
    exact Fintype.ofEquiv (ZMod 3) e.symm.toEquiv
  ε := (show IsUnit (2 : ℤ_[3]) from PadicInt.isUnit_natCast_iff.mpr (by decide)).unit
  not_isSquare_ε := by
    intro hsq
    have hmax : Ideal.span {(3 : ℤ_[3])} = IsLocalRing.maximalIdeal ℤ_[3] :=
      (Irreducible.maximalIdeal_eq (R := ℤ_[3]) PadicInt.irreducible_p).symm
    let e : (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3])}) ≃+* ZMod 3 :=
      (Ideal.quotEquivOfEq hmax).trans PadicInt.residueField
    have h2 : IsSquare (e (Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3])}) (2 : ℤ_[3]))) :=
      hsq.map e.toRingHom
    have h2val : e (Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3])}) (2 : ℤ_[3])) = (2 : ZMod 3) := by
      rw [show (2 : ℤ_[3]) = 1 + 1 by norm_num, map_add, map_add, map_one, map_one]; rfl
    rw [h2val] at h2
    rcases h2 with ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide

theorem padicIntThreeUnramifiedDVR_residueCard :
    padicIntThreeUnramifiedDVR.residueCard = 3 := by
  have hmax : Ideal.span {(3 : ℤ_[3])} = IsLocalRing.maximalIdeal ℤ_[3] :=
    (Irreducible.maximalIdeal_eq (R := ℤ_[3]) PadicInt.irreducible_p).symm
  let e : padicIntThreeUnramifiedDVR.residueField ≃+* ZMod 3 :=
    (Ideal.quotEquivOfEq hmax).trans PadicInt.residueField
  unfold UnramifiedQuadraticDVR.residueCard
  rw [Fintype.card_congr e.toEquiv, ZMod.card 3]

end UnramifiedDVR

end UnitaryEndoscopy
