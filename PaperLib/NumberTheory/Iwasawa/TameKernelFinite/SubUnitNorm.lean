module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.DedekindDomain.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-!
# Sub-Unit Archimedean Euclidean Norm Data, Norm Filtrations, and Concrete Rings

Following Tate's classical Euclidean filtration method in Bass and Tate (1973, Chapter II), we
formalize sub-unit Archimedean Euclidean norm data on an integral domain $R$ with fraction field
$F$, prove that every such domain has finite cyclic unit group and is a Euclidean, principal ideal,
and Dedekind domain, construct the Bass--Tate Euclidean norm filtration
$L_M(D) \le K_2^{\mathrm{M}}(F)$, establish filtration exhaustion, level-$1$ finiteness
($|L_1(D)| \le 2$), vanishing when $4 \mid |R^\times|$, dyadic collapse $L_2(D) = L_1(D)$, the
integral Steinberg identity, and the Archimedean sub-half quotient norm bounds for all $M \ge 3$,
and instantiate the framework on $(\mathbb{Z}, \mathbb{Q})$ and on the Gaussian integers
$(\mathbb{Z}[i], \mathrm{Frac}(\mathbb{Z}[i]))$.

## Main declarations

- `KTheory.SubUnitNorm.SubUnitEuclideanNorm`: sub-unit Archimedean Euclidean norm datum on $(R, F)$,
  inducing `SubUnitEuclideanNorm.finite_units`, `SubUnitEuclideanNorm.isCyclic_units`,
  `SubUnitEuclideanNorm.toEuclideanDomain`, `SubUnitEuclideanNorm.isPrincipalIdealRing`,
  `SubUnitEuclideanNorm.isDedekindDomain`, and `SubUnitEuclideanNorm.prime_of_irreducible`.
- `KTheory.SubUnitNorm.intUnit`, `KTheory.SubUnitNorm.intMilnorSymbol`,
  `KTheory.SubUnitNorm.intMilnorSymbol_add_eq_zero`, `KTheory.SubUnitNorm.eucNormFiltration`:
  integral Milnor symbols, the integral Steinberg identity, and the Bass--Tate Euclidean norm
  filtration.
- `KTheory.SubUnitNorm.iSup_eucNormFiltration`,
  `KTheory.SubUnitNorm.finite_eucNormFiltration_one`,
  `KTheory.SubUnitNorm.card_eucNormFiltration_one_le_two`,
  `KTheory.SubUnitNorm.eucNormFiltration_one_eq_bot_of_four_dvd_card_units`,
  `KTheory.SubUnitNorm.eucNormFiltration_two_eq_one`: filtration exhaustion, level-$1$ cardinality
  bound, $4$-divisibility vanishing, and dyadic level collapse.
- `KTheory.SubUnitNorm.SubUnitEuclideanNorm.normNat_quot_le_two_of_sub_half`,
  `KTheory.SubUnitNorm.SubUnitEuclideanNorm.normNat_quot_le_two_of_sub_eq`,
  `KTheory.SubUnitNorm.SubUnitEuclideanNorm.normNat_quot_lt_of_mul_sub_half`: Archimedean sub-half
  quotient norm bounds for $M \ge 3$.
- `KTheory.SubUnitNorm.subUnitEuclideanNormInt`,
  `KTheory.SubUnitNorm.subUnitEuclideanNormGaussianInt`,
  `KTheory.SubUnitNorm.card_units_gaussianInt`, `KTheory.SubUnitNorm.milnorSymbol_gaussianI_self`:
  concrete norm data on $(\mathbb{Z}, \mathbb{Q})$ and
  $(\mathbb{Z}[i], \mathrm{Frac}(\mathbb{Z}[i]))$.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.SubUnitNorm

/-! ### Sub-Unit Archimedean Euclidean Norm Data and Induced Dedekind Structure -/

/-- A **sub-unit Archimedean Euclidean norm datum** on an integral domain `R` with fraction field
`F` consists of a multiplicative integer norm `normNat : R → ℕ` with finite norm balls, an extended
multiplicative nonnegative real norm `normReal : F → ℝ` whose square root satisfies the triangle
inequality, division with remainders of norm at most `normNat b / 2`, and cyclic-unit ramification
of elements of norm `2`. -/
structure SubUnitEuclideanNorm (R : Type*) [CommRing R] [IsDomain R]
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F] where
  /-- Multiplicative integer-valued norm on `R`. -/
  normNat : R → ℕ
  /-- Multiplicative real-valued extension of `normNat` to the fraction field `F`. -/
  normReal : F → ℝ
  /-- `normNat` vanishes only at `0`. -/
  normNat_eq_zero_iff : ∀ x : R, normNat x = 0 ↔ x = 0
  /-- `normNat` sends `1` to `1`. -/
  normNat_one : normNat 1 = 1
  /-- `normNat` is multiplicative on `R`. -/
  normNat_mul : ∀ x y : R, normNat (x * y) = normNat x * normNat y
  /-- Every norm ball `{x : R | normNat x ≤ M}` in `R` is finite. -/
  finite_normNat_le : ∀ M : ℕ, {x : R | normNat x ≤ M}.Finite
  /-- `normReal` restricts to `normNat` along `algebraMap R F`. -/
  normReal_algebraMap : ∀ x : R, normReal (algebraMap R F x) = (normNat x : ℝ)
  /-- `normReal` is nonnegative on `F`. -/
  normReal_nonneg : ∀ z : F, 0 ≤ normReal z
  /-- `normReal` is multiplicative on `F`. -/
  normReal_mul : ∀ z w : F, normReal (z * w) = normReal z * normReal w
  /-- Square-root Archimedean triangle inequality for `normReal` on `F`. -/
  sqrt_normReal_add_le : ∀ z w : F,
    Real.sqrt (normReal (z + w)) ≤ Real.sqrt (normReal z) + Real.sqrt (normReal w)
  /-- Sub-half Euclidean division: for `b ≠ 0`, `a = q * b + r` with `2 * normNat r ≤ normNat b`. -/
  exists_div_mod_sub_half : ∀ a b : R, b ≠ 0 →
    ∃ q r : R, a = q * b + r ∧ 2 * normNat r ≤ normNat b
  /-- Dyadic unit-generator ramification: if `R` has an element of norm `2`, a cyclic generator `g`
  of `Rˣ` satisfies `1 - g = w * y` up to a unit `w` for every `y` of norm `2`. -/
  norm_two_ramified : (∃ x : R, normNat x = 2) →
    ∃ g : Rˣ, (∀ u : Rˣ, u ∈ Subgroup.zpowers g) ∧
      ∀ y : R, normNat y = 2 → ∃ w : Rˣ, 1 - (g : R) = (w : R) * y

namespace SubUnitEuclideanNorm

section RingStructure

variable {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F]

@[simp]
theorem normNat_zero (D : SubUnitEuclideanNorm R F) : D.normNat 0 = 0 :=
  (D.normNat_eq_zero_iff 0).mpr rfl

theorem normNat_pos_iff (D : SubUnitEuclideanNorm R F) {x : R} : 0 < D.normNat x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr (D.normNat_eq_zero_iff x))

theorem one_le_normNat_of_ne_zero (D : SubUnitEuclideanNorm R F) {x : R} (hx : x ≠ 0) :
    1 ≤ D.normNat x :=
  D.normNat_pos_iff.mpr hx

/-- Every unit of `R` has integer norm `1`. -/
@[simp]
theorem normNat_units (D : SubUnitEuclideanNorm R F) (u : Rˣ) : D.normNat (u : R) = 1 :=
  Nat.eq_one_of_mul_eq_one_right (n := D.normNat ((u⁻¹ : Rˣ) : R)) <| by
    rw [← D.normNat_mul, Units.mul_inv]
    exact D.normNat_one

/-- An element `x : R` has `D.normNat x = 1` if and only if `IsUnit x`. -/
theorem normNat_eq_one_iff_isUnit (D : SubUnitEuclideanNorm R F) {x : R} :
    D.normNat x = 1 ↔ IsUnit x := by
  constructor
  · intro hx1
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, D.normNat_zero] at hx1
      omega
    obtain ⟨q, r, hqr, hr⟩ := D.exists_div_mod_sub_half 1 x hx0
    have r_eq : r = 0 := (D.normNat_eq_zero_iff r).mp (by omega)
    rw [r_eq, add_zero] at hqr
    exact ⟨⟨x, q, (mul_comm x q).trans hqr.symm, hqr.symm⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact D.normNat_units u

theorem normNat_neg_one (D : SubUnitEuclideanNorm R F) : D.normNat (-1 : R) = 1 :=
  D.normNat_units (-1 : Rˣ)

@[simp]
theorem normNat_neg (D : SubUnitEuclideanNorm R F) (x : R) : D.normNat (-x) = D.normNat x := by
  rw [neg_eq_neg_one_mul, D.normNat_mul, D.normNat_neg_one, one_mul]

theorem normReal_neg_one (D : SubUnitEuclideanNorm R F) : D.normReal (-1 : F) = 1 := by
  have hmap : (-1 : F) = algebraMap R F (-1 : R) := by simp
  rw [hmap, D.normReal_algebraMap, D.normNat_neg_one]
  norm_num

@[simp]
theorem normReal_neg (D : SubUnitEuclideanNorm R F) (z : F) : D.normReal (-z) = D.normReal z := by
  rw [neg_eq_neg_one_mul, D.normReal_mul, D.normReal_neg_one, one_mul]

theorem sqrt_normReal_sub_le (D : SubUnitEuclideanNorm R F) (z w : F) :
    Real.sqrt (D.normReal (z - w)) ≤ Real.sqrt (D.normReal z) + Real.sqrt (D.normReal w) := by
  rw [sub_eq_add_neg]
  simpa only [D.normReal_neg] using D.sqrt_normReal_add_le z (-w)

/-- The unit group `Rˣ` of a sub-unit Archimedean Euclidean ring is finite. -/
theorem finite_units (D : SubUnitEuclideanNorm R F) : Finite Rˣ := by
  have _ : Finite {x : R | D.normNat x ≤ 1} := D.finite_normNat_le 1
  exact Finite.of_injective
    (fun u : Rˣ ↦ (⟨(u : R), le_of_eq (D.normNat_units u)⟩ : {x : R | D.normNat x ≤ 1}))
    fun _ _ huv ↦ Units.ext (congrArg Subtype.val huv)

/-- The unit group `Rˣ` of a sub-unit Archimedean Euclidean ring is cyclic. -/
theorem isCyclic_units (D : SubUnitEuclideanNorm R F) : IsCyclic Rˣ := by
  have _ : Finite Rˣ := D.finite_units
  infer_instance

/-- Chosen sub-half Euclidean quotient associated with `D`. -/
@[expose]
noncomputable def quotChoice (D : SubUnitEuclideanNorm R F) (a b : R) : R :=
  let _ := Classical.decEq R
  if hb : b = 0 then 0 else (D.exists_div_mod_sub_half a b hb).choose

/-- Chosen sub-half Euclidean remainder associated with `D`. -/
@[expose]
noncomputable def remChoice (D : SubUnitEuclideanNorm R F) (a b : R) : R :=
  let _ := Classical.decEq R
  if hb : b = 0 then a else (D.exists_div_mod_sub_half a b hb).choose_spec.choose

theorem quot_mul_add_rem (D : SubUnitEuclideanNorm R F) (a b : R) :
    b * D.quotChoice a b + D.remChoice a b = a := by
  classical
  unfold quotChoice remChoice
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, ↓reduceDIte]
    rw [mul_comm]
    exact (D.exists_div_mod_sub_half a b hb).choose_spec.choose_spec.1.symm

theorem normNat_rem_lt (D : SubUnitEuclideanNorm R F) (a : R) {b : R} (hb : b ≠ 0) :
    D.normNat (D.remChoice a b) < D.normNat b := by
  classical
  unfold remChoice
  simp only [hb, ↓reduceDIte]
  have hr := (D.exists_div_mod_sub_half a b hb).choose_spec.choose_spec.2
  have hb_pos : 1 ≤ D.normNat b := D.one_le_normNat_of_ne_zero hb
  omega

/-- Noncomputable `EuclideanDomain` structure induced on `R` by `D.normNat` and sub-half
division. -/
@[instance_reducible, expose]
noncomputable def toEuclideanDomain (D : SubUnitEuclideanNorm R F) : EuclideanDomain R where
  __ := (inferInstance : CommRing R)
  __ := (inferInstance : Nontrivial R)
  quotient := D.quotChoice
  quotient_zero a := by
    classical
    unfold quotChoice
    simp
  remainder := D.remChoice
  quotient_mul_add_remainder_eq := D.quot_mul_add_rem
  r x y := D.normNat x < D.normNat y
  r_wellFounded := InvImage.wf D.normNat wellFounded_lt
  remainder_lt a b hb := D.normNat_rem_lt a hb
  mul_left_not_lt a b hb := by
    rw [D.normNat_mul]
    exact not_lt_of_ge (Nat.le_mul_of_pos_right (D.normNat a) (D.one_le_normNat_of_ne_zero hb))

/-- Every sub-unit Archimedean Euclidean domain is a principal ideal domain. -/
theorem isPrincipalIdealRing (D : SubUnitEuclideanNorm R F) : IsPrincipalIdealRing R := by
  let _ : EuclideanDomain R := D.toEuclideanDomain
  infer_instance

/-- Every sub-unit Archimedean Euclidean domain is a Dedekind domain. -/
theorem isDedekindDomain (D : SubUnitEuclideanNorm R F) : IsDedekindDomain R := by
  have _ : IsPrincipalIdealRing R := D.isPrincipalIdealRing
  infer_instance

/-- In a sub-unit Archimedean Euclidean domain, every irreducible element is prime. -/
theorem prime_of_irreducible (D : SubUnitEuclideanNorm R F) {π : R} (hπ : Irreducible π) :
    Prime π := by
  let _ : EuclideanDomain R := D.toEuclideanDomain
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ

/-- In a sub-unit Archimedean Euclidean domain, an irreducible element `π` and an element `a` not
divisible by `π` are Bézout-coprime. -/
theorem isCoprime_of_irreducible_of_not_dvd (D : SubUnitEuclideanNorm R F) {π a : R}
    (hπ : Irreducible π) (hnd : ¬ π ∣ a) : IsCoprime π a := by
  have _ : IsPrincipalIdealRing R := D.isPrincipalIdealRing
  exact hπ.coprime_iff_not_dvd.mpr hnd

end RingStructure

end SubUnitEuclideanNorm

/-! ### Integral Milnor Symbols and the Bass--Tate Euclidean Norm Filtration -/

section IntegralSymbols

variable {R : Type*} [CommRing R] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Nonzero elements of `R` map to nonzero elements of `F` along `algebraMap R F`. -/
theorem algebraMap_ne_zero_of_ne_zero {x : R} (hx : x ≠ 0) : algebraMap R F x ≠ 0 :=
  (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hx

/-- Unit in `Fˣ` attached to a nonzero element `x : R` via `algebraMap R F`. -/
@[expose]
noncomputable def intUnit {x : R} (hx : x ≠ 0) : Fˣ :=
  Units.mk0 (algebraMap R F x) (algebraMap_ne_zero_of_ne_zero F hx)

/-- Pure degree-`2` Milnor symbol `{ι(x), ι(y)} ∈ K₂ᴹ(F)` of two nonzero elements `x, y : R`. -/
@[expose]
noncomputable def intMilnorSymbol {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    TauCeti.MilnorKGroup F 2 :=
  TauCeti.milnorSymbolTwo F (intUnit F hx) (intUnit F hy)

@[simp]
theorem val_intUnit {x : R} (hx : x ≠ 0) : ((intUnit F hx : Fˣ) : F) = algebraMap R F x :=
  rfl

theorem intMilnorSymbol_def {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    intMilnorSymbol F hx hy = TauCeti.milnorSymbolTwo F (intUnit F hx) (intUnit F hy) :=
  rfl

@[simp]
theorem intUnit_one [Nontrivial R] : intUnit F (one_ne_zero (α := R)) = 1 := by
  ext
  simp [intUnit]

@[simp]
theorem intUnit_neg_one [Nontrivial R] :
    intUnit F (neg_ne_zero.mpr (one_ne_zero (α := R))) = -1 := by
  ext
  simp [intUnit]

theorem intUnit_mul [IsDomain R] {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    intUnit F (mul_ne_zero hx hy) = intUnit F hx * intUnit F hy := by
  ext
  simp [intUnit]

theorem intUnit_coe_unit [Nontrivial R] (u : Rˣ) :
    intUnit F u.ne_zero = Units.map (algebraMap R F : R →* F) u := by
  ext
  simp [intUnit]

@[simp]
theorem intMilnorSymbol_one_left [Nontrivial R] {y : R} (hy : y ≠ 0) :
    intMilnorSymbol F (one_ne_zero (α := R)) hy = 0 := by
  unfold intMilnorSymbol
  rw [intUnit_one]
  exact Multiplicative.ofAdd.injective
    ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_left (intUnit F hy))

@[simp]
theorem intMilnorSymbol_one_right [Nontrivial R] {x : R} (hx : x ≠ 0) :
    intMilnorSymbol F hx (one_ne_zero (α := R)) = 0 := by
  unfold intMilnorSymbol
  rw [intUnit_one]
  exact Multiplicative.ofAdd.injective
    ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_right (intUnit F hx))

theorem intMilnorSymbol_mul_left [IsDomain R] {x₁ x₂ y : R} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hy : y ≠ 0) :
    intMilnorSymbol F (mul_ne_zero hx₁ hx₂) hy =
      intMilnorSymbol F hx₁ hy + intMilnorSymbol F hx₂ hy := by
  unfold intMilnorSymbol
  rw [intUnit_mul, TauCeti.milnorSymbolTwo_mul_left]

theorem intMilnorSymbol_mul_right [IsDomain R] {x y₁ y₂ : R} (hx : x ≠ 0) (hy₁ : y₁ ≠ 0)
    (hy₂ : y₂ ≠ 0) :
    intMilnorSymbol F hx (mul_ne_zero hy₁ hy₂) =
      intMilnorSymbol F hx hy₁ + intMilnorSymbol F hx hy₂ := by
  unfold intMilnorSymbol
  rw [intUnit_mul, TauCeti.milnorSymbolTwo_mul_right]

theorem intMilnorSymbol_swap {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    intMilnorSymbol F hy hx = -intMilnorSymbol F hx hy :=
  eq_neg_of_add_eq_zero_right (TauCeti.milnorSymbolTwo_add_swap F (intUnit F hx) (intUnit F hy))

theorem intMilnorSymbol_self [Nontrivial R] {x : R} (hx : x ≠ 0) :
    intMilnorSymbol F hx hx = intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hx := by
  have h1 : intMilnorSymbol F hx hx = TauCeti.milnorSymbolTwo F (intUnit F hx) (-1) :=
    TauCeti.milnorSymbolTwo_self F (intUnit F hx)
  have h2 : TauCeti.milnorSymbolTwo F (-1) (intUnit F hx) =
      -TauCeti.milnorSymbolTwo F (intUnit F hx) (-1) :=
    eq_neg_of_add_eq_zero_right (TauCeti.milnorSymbolTwo_add_swap F (intUnit F hx) (-1))
  have h2_two : TauCeti.milnorSymbolTwo F (intUnit F hx) (-1) +
      TauCeti.milnorSymbolTwo F (intUnit F hx) (-1) = 0 := by
    rw [← TauCeti.milnorSymbolTwo_mul_right]
    have hsq : (-1 : Fˣ) * (-1 : Fˣ) = 1 := Units.ext (by norm_num)
    rw [hsq]
    exact Multiplicative.ofAdd.injective
      ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_right (intUnit F hx))
  rw [h1]
  unfold intMilnorSymbol
  rw [intUnit_neg_one, h2]
  exact (neg_eq_iff_add_eq_zero.mpr h2_two).symm

/-- **Integral Steinberg Identity**: if nonzero `a, b, c : R` satisfy `a + b = c`, then
`{ι(a), ι(b)} - {ι(a), ι(c)} + {ι(b), ι(c)} + {-1, ι(c)} = 0` in `K₂ᴹ(F)`. -/
theorem intMilnorSymbol_add_eq_zero [Nontrivial R] {a b c : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (habc : a + b = c) :
    intMilnorSymbol F ha hb - intMilnorSymbol F ha hc + intMilnorSymbol F hb hc +
      intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hc = 0 := by
  let ua := intUnit F ha
  let ub := intUnit F hb
  let uc := intUnit F hc
  have hsub : (1 : F) - (ua * uc⁻¹ : Fˣ) = (ub * uc⁻¹ : Fˣ) := by
    simp only [ua, ub, uc, intUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have hcF : algebraMap R F c ≠ 0 := algebraMap_ne_zero_of_ne_zero F hc
    have hmap : algebraMap R F b + algebraMap R F a = algebraMap R F c := by
      rw [← map_add, add_comm, habc]
    rw [sub_eq_iff_eq_add, ← add_mul, hmap, mul_inv_cancel₀ hcF]
  have h1 : (1 : F) - (ua * uc⁻¹ : Fˣ) ≠ 0 := hsub ▸ (ub * uc⁻¹).ne_zero
  have hst := TauCeti.milnorSymbolTwo_steinberg F (ua * uc⁻¹) h1
  rw [show Units.mk0 ((1 : F) - (ua * uc⁻¹ : Fˣ)) h1 = ub * uc⁻¹ from Units.ext hsub] at hst
  have hinv_r : ∀ u v : Fˣ,
      TauCeti.milnorSymbolTwo F u v⁻¹ = -TauCeti.milnorSymbolTwo F u v := fun u v ↦
    eq_neg_of_add_eq_zero_left <| by
      rw [← TauCeti.milnorSymbolTwo_mul_right, inv_mul_cancel]
      exact Multiplicative.ofAdd.injective
        ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_right u)
  have hinv_l : ∀ u v : Fˣ,
      TauCeti.milnorSymbolTwo F u⁻¹ v = -TauCeti.milnorSymbolTwo F u v := fun u v ↦
    eq_neg_of_add_eq_zero_left <| by
      rw [← TauCeti.milnorSymbolTwo_mul_left, inv_mul_cancel]
      exact Multiplicative.ofAdd.injective
        ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_left v)
  rw [TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right,
    TauCeti.milnorSymbolTwo_mul_right, hinv_l, hinv_l, hinv_r, hinv_r, neg_neg] at hst
  have hswap_cb : TauCeti.milnorSymbolTwo F uc ub = -intMilnorSymbol F hb hc :=
    intMilnorSymbol_swap F hb hc
  have hself_c : TauCeti.milnorSymbolTwo F uc uc =
      intMilnorSymbol F (neg_ne_zero.mpr (one_ne_zero (α := R))) hc :=
    intMilnorSymbol_self F hc
  change (intMilnorSymbol F ha hb + -intMilnorSymbol F ha hc) +
    (-TauCeti.milnorSymbolTwo F uc ub + TauCeti.milnorSymbolTwo F uc uc) = 0 at hst
  rw [hswap_cb, neg_neg, hself_c] at hst
  abel_nf at hst ⊢
  exact hst

end IntegralSymbols

section Filtration

variable {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- The **Bass--Tate Euclidean norm filtration** $L_M(D) \le K_2^{\mathrm{M}}(F)$, generated by
integral symbols `{ι(x), ι(y)}` for nonzero `x, y : R` with `D.normNat x ≤ M` and
`D.normNat y ≤ M`. -/
@[expose]
noncomputable def eucNormFiltration (D : SubUnitEuclideanNorm R F) (M : ℕ) :
    AddSubgroup (TauCeti.MilnorKGroup F 2) :=
  AddSubgroup.closure
    {s | ∃ (x y : R) (hx : x ≠ 0) (hy : y ≠ 0),
      D.normNat x ≤ M ∧ D.normNat y ≤ M ∧ intMilnorSymbol F hx hy = s}

theorem intMilnorSymbol_mem_eucNormFiltration (D : SubUnitEuclideanNorm R F) {M : ℕ} {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxM : D.normNat x ≤ M) (hyM : D.normNat y ≤ M) :
    intMilnorSymbol F hx hy ∈ eucNormFiltration D M :=
  AddSubgroup.subset_closure ⟨x, y, hx, hy, hxM, hyM, rfl⟩

theorem eucNormFiltration_le_iff (D : SubUnitEuclideanNorm R F) (M : ℕ)
    (H : AddSubgroup (TauCeti.MilnorKGroup F 2)) :
    eucNormFiltration D M ≤ H ↔
      ∀ ⦃x y : R⦄ (hx : x ≠ 0) (hy : y ≠ 0),
        D.normNat x ≤ M → D.normNat y ≤ M → intMilnorSymbol F hx hy ∈ H := by
  unfold eucNormFiltration
  rw [AddSubgroup.closure_le]
  constructor
  · intro h x y hx hy hxM hyM
    exact h ⟨x, y, hx, hy, hxM, hyM, rfl⟩
  · rintro h _ ⟨x, y, hx, hy, hxM, hyM, rfl⟩
    exact h hx hy hxM hyM

/-- `eucNormFiltration D M` is monotone in `M`. -/
theorem eucNormFiltration_mono (D : SubUnitEuclideanNorm R F) : Monotone (eucNormFiltration D) := by
  intro M M' hMM'
  unfold eucNormFiltration
  rw [AddSubgroup.closure_le]
  rintro _ ⟨x, y, hx, hy, hxM, hyM, rfl⟩
  exact intMilnorSymbol_mem_eucNormFiltration D hx hy (hxM.trans hMM') (hyM.trans hMM')

private lemma exists_fraction_rep (u : Fˣ) :
    ∃ (x s : R) (hx : x ≠ 0) (hs : s ≠ 0), u = intUnit F hx * (intUnit F hs)⁻¹ := by
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors R) (u : F)
  have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hsF : algebraMap R F (s : R) ≠ 0 := algebraMap_ne_zero_of_ne_zero F hs0
  have hx0 : x ≠ 0 := fun hx0 ↦ by
    rw [hx0, map_zero] at hxs
    exact u.ne_zero ((mul_eq_zero.mp hxs).resolve_right hsF)
  refine ⟨x, s, hx0, hs0, Units.ext ?_⟩
  simp only [intUnit, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact (eq_mul_inv_iff_mul_eq₀ hsF).mpr hxs

/-- The ascending Euclidean norm filtration `eucNormFiltration D` exhausts `K₂ᴹ(F)`. -/
theorem iSup_eucNormFiltration (D : SubUnitEuclideanNorm R F) :
    (⨆ M : ℕ, eucNormFiltration D M) = ⊤ := by
  let H : AddSubgroup (TauCeti.MilnorKGroup F 2) := ⨆ M : ℕ, eucNormFiltration D M
  have hsym : ∀ a b : Fˣ, TauCeti.milnorSymbolTwo F a b ∈ H := by
    intro a b
    obtain ⟨x₁, s₁, hx₁, hs₁, rfl⟩ := exists_fraction_rep (R := R) (F := F) a
    obtain ⟨x₂, s₂, hx₂, hs₂, rfl⟩ := exists_fraction_rep (R := R) (F := F) b
    let M := max (max (D.normNat x₁) (D.normNat s₁)) (max (D.normNat x₂) (D.normNat s₂))
    have hmem : ∀ {p q : R} (hp : p ≠ 0) (hq : q ≠ 0),
        D.normNat p ≤ M → D.normNat q ≤ M → intMilnorSymbol F hp hq ∈ H :=
      fun hp hq hpM hqM ↦
        le_iSup (eucNormFiltration D) M (intMilnorSymbol_mem_eucNormFiltration D hp hq hpM hqM)
    have hinv_r : ∀ u v : Fˣ,
        TauCeti.milnorSymbolTwo F u v⁻¹ = -TauCeti.milnorSymbolTwo F u v := fun u v ↦
      eq_neg_of_add_eq_zero_left <| by
        rw [← TauCeti.milnorSymbolTwo_mul_right, inv_mul_cancel]
        exact Multiplicative.ofAdd.injective
          ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_right u)
    have hinv_l : ∀ u v : Fˣ,
        TauCeti.milnorSymbolTwo F u⁻¹ v = -TauCeti.milnorSymbolTwo F u v := fun u v ↦
      eq_neg_of_add_eq_zero_left <| by
        rw [← TauCeti.milnorSymbolTwo_mul_left, inv_mul_cancel]
        exact Multiplicative.ofAdd.injective
          ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_left v)
    rw [TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right,
      TauCeti.milnorSymbolTwo_mul_right, hinv_l, hinv_l, hinv_r, hinv_r, neg_neg]
    refine H.add_mem (H.add_mem ?_ (H.neg_mem ?_)) (H.add_mem (H.neg_mem ?_) ?_)
    · exact hmem hx₁ hx₂ ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact hmem hx₁ hs₂ ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact hmem hs₁ hx₂ ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact hmem hs₁ hs₂ ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
  rw [eq_top_iff]
  intro z _
  let Q := TauCeti.MilnorKGroup F 2 ⧸ H
  let toMultAdd : Q →+ Additive (Multiplicative Q) :=
    AddMonoidHom.mk' (fun q ↦ Additive.ofMul (Multiplicative.ofAdd q)) (fun _ _ ↦ rfl)
  let qHom : TauCeti.MilnorKGroup F 2 →+ Additive (Multiplicative Q) :=
    toMultAdd.comp (QuotientAddGroup.mk' H)
  have hq_eq : TauCeti.milnorKTwoHomEquiv F (Multiplicative Q) qHom =
      TauCeti.milnorKTwoHomEquiv F (Multiplicative Q) 0 := by
    apply Subtype.ext
    funext a b
    simp only [TauCeti.milnorKTwoHomEquiv_apply, AddMonoidHom.zero_apply, toMul_zero]
    have hzero : QuotientAddGroup.mk' H (TauCeti.milnorSymbolTwo F a b) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (hsym a b)
    simp [qHom, toMultAdd, hzero]
  have hz0 : qHom z = 0 :=
    DFunLike.congr_fun ((TauCeti.milnorKTwoHomEquiv F (Multiplicative Q)).injective hq_eq) z
  exact (QuotientAddGroup.eq_zero_iff z).mp
    (Multiplicative.ofAdd.injective (Additive.ofMul.injective hz0))

private lemma milnorSymbolTwo_zpow_left {G : Type*} [Field G] (a b : Gˣ) (m : ℤ) :
    TauCeti.milnorSymbolTwo G (a ^ m) b = m • TauCeti.milnorSymbolTwo G a b :=
  Multiplicative.ofAdd.injective
    (((TauCeti.isSteinbergSymbol_milnorSymbolTwo G).map_zpow_left a b m).trans
      (ofAdd_zsmul _ _).symm)

private lemma milnorSymbolTwo_zpow_right {G : Type*} [Field G] (a b : Gˣ) (n : ℤ) :
    TauCeti.milnorSymbolTwo G a (b ^ n) = n • TauCeti.milnorSymbolTwo G a b :=
  Multiplicative.ofAdd.injective
    (((TauCeti.isSteinbergSymbol_milnorSymbolTwo G).map_zpow_right a b n).trans
      (ofAdd_zsmul _ _).symm)

private lemma intUnit_zpow (g : Rˣ) (m : ℤ) :
    intUnit F ((g ^ m).ne_zero) = (intUnit F g.ne_zero) ^ m := by
  rw [intUnit_coe_unit, intUnit_coe_unit, map_zpow]

private noncomputable def unitGenHom (g : Rˣ) : ZMod 2 →+ TauCeti.MilnorKGroup F 2 :=
  AddMonoidHom.mk'
    (fun x : ZMod 2 ↦ if x = 0 then 0 else intMilnorSymbol F g.ne_zero g.ne_zero)
    (fun a b ↦ by
      have h2 := TauCeti.milnorSymbolTwo_add_swap F (intUnit F g.ne_zero) (intUnit F g.ne_zero)
      have ha : a = 0 ∨ a = 1 := by decide +revert
      have hb : b = 0 ∨ b = 1 := by decide +revert
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl
        · simp
        · simp
      · rcases hb with rfl | rfl
        · simp
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [h11, h10, ↓reduceIte]
          exact h2.symm)

private lemma eucNormFiltration_one_eq_range_unitGenHom (D : SubUnitEuclideanNorm R F) (g : Rˣ)
    (hg : ∀ u : Rˣ, u ∈ Subgroup.zpowers g) :
    eucNormFiltration D 1 = (unitGenHom (F := F) g).range := by
  apply le_antisymm
  · unfold eucNormFiltration
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, y, hx, hy, hx1, hy1, rfl⟩
    obtain ⟨u, rfl⟩ :=
      D.normNat_eq_one_iff_isUnit.mp (le_antisymm hx1 (D.one_le_normNat_of_ne_zero hx))
    obtain ⟨w, rfl⟩ :=
      D.normNat_eq_one_iff_isUnit.mp (le_antisymm hy1 (D.one_le_normNat_of_ne_zero hy))
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
    have hsym : intMilnorSymbol F (g ^ m).ne_zero (g ^ n).ne_zero =
        (m * n) • intMilnorSymbol F g.ne_zero g.ne_zero := by
      unfold intMilnorSymbol
      rw [intUnit_zpow, intUnit_zpow, milnorSymbolTwo_zpow_left, milnorSymbolTwo_zpow_right,
        smul_smul]
    rw [hsym]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    exact (unitGenHom (F := F) g).range.zsmul_mem ⟨1, by simp [unitGenHom, h10]⟩ (m * n)
  · rintro _ ⟨a, rfl⟩
    have ha : a = 0 ∨ a = 1 := by decide +revert
    rcases ha with rfl | rfl
    · simp [unitGenHom]
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [unitGenHom, AddMonoidHom.mk'_apply, h10, ↓reduceIte]
      exact intMilnorSymbol_mem_eucNormFiltration D g.ne_zero g.ne_zero
        (le_of_eq (D.normNat_units g)) (le_of_eq (D.normNat_units g))

/-- Level `1` of the Euclidean norm filtration `eucNormFiltration D 1` is finite. -/
theorem finite_eucNormFiltration_one (D : SubUnitEuclideanNorm R F) :
    Finite (eucNormFiltration D 1) := by
  obtain ⟨g, hg⟩ := D.isCyclic_units.exists_generator
  rw [eucNormFiltration_one_eq_range_unitGenHom D g hg]
  exact Finite.of_surjective (unitGenHom (F := F) g).rangeRestrict
    (unitGenHom (F := F) g).rangeRestrict_surjective

/-- Level `1` of the Euclidean norm filtration has cardinality at most `2`. -/
theorem card_eucNormFiltration_one_le_two (D : SubUnitEuclideanNorm R F) :
    Nat.card (eucNormFiltration D 1) ≤ 2 := by
  obtain ⟨g, hg⟩ := D.isCyclic_units.exists_generator
  rw [eucNormFiltration_one_eq_range_unitGenHom D g hg]
  have hle := Nat.card_le_card_of_surjective (unitGenHom (F := F) g).rangeRestrict
    (unitGenHom (F := F) g).rangeRestrict_surjective
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  omega

/-- If `4` divides `Nat.card Rˣ`, then `eucNormFiltration D 1 = ⊥`. -/
theorem eucNormFiltration_one_eq_bot_of_four_dvd_card_units (D : SubUnitEuclideanNorm R F)
    (h4 : 4 ∣ Nat.card Rˣ) : eucNormFiltration D 1 = ⊥ := by
  have _ : Finite Rˣ := D.finite_units
  have _ : IsCyclic Rˣ := D.isCyclic_units
  obtain ⟨g, hord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Rˣ)
  have hcard_pos : 0 < Nat.card Rˣ := Nat.card_pos
  obtain ⟨k, hk⟩ := h4
  have hg_gen : ∀ u : Rˣ, u ∈ Subgroup.zpowers g := by
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord]
    intro u
    rw [htop]
    trivial
  let h : Rˣ := g ^ (2 * k)
  have hh_sq : h ^ 2 = 1 := by
    dsimp only [h]
    rw [← pow_mul, show 2 * k * 2 = Nat.card Rˣ by omega, ← hord, pow_orderOf_eq_one]
  have hh_ne_one : h ≠ 1 := fun hh1 ↦ by
    have hdvd : orderOf g ∣ 2 * k := orderOf_dvd_of_pow_eq_one hh1
    rw [hord, hk] at hdvd
    have hle : 4 * k ≤ 2 * k := Nat.le_of_dvd (by omega) hdvd
    omega
  have hh_neg_one : h = -1 := by
    have hmul0 : ((h : R) - 1) * ((h : R) + 1) = 0 := by
      have hval : ((h ^ 2 : Rˣ) : R) = 1 := congrArg Units.val hh_sq
      rw [Units.val_pow_eq_pow_val] at hval
      linear_combination hval
    rcases mul_eq_zero.mp hmul0 with hsub | hadd
    · exact False.elim (hh_ne_one (Units.ext (sub_eq_zero.mp hsub)))
    · exact Units.ext (eq_neg_of_add_eq_zero_left hadd)
  have hsym0 : intMilnorSymbol F g.ne_zero g.ne_zero = 0 := by
    have hself := TauCeti.milnorSymbolTwo_self F (intUnit F g.ne_zero)
    have hneg1 : (-1 : Fˣ) = (intUnit F g.ne_zero) ^ ((2 * k : ℕ) : ℤ) := by
      rw [← intUnit_zpow, zpow_natCast]
      ext
      simp [intUnit, show g ^ (2 * k) = (-1 : Rˣ) from hh_neg_one]
    change intMilnorSymbol F g.ne_zero g.ne_zero =
      TauCeti.milnorSymbolTwo F (intUnit F g.ne_zero) (-1) at hself
    rw [hneg1, milnorSymbolTwo_zpow_right] at hself
    change intMilnorSymbol F g.ne_zero g.ne_zero =
      ((2 * k : ℕ) : ℤ) • intMilnorSymbol F g.ne_zero g.ne_zero at hself
    have h2 : (2 : ℤ) • intMilnorSymbol F g.ne_zero g.ne_zero = 0 := by
      rw [two_zsmul]
      exact TauCeti.milnorSymbolTwo_add_swap F (intUnit F g.ne_zero) (intUnit F g.ne_zero)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_smul, h2, smul_zero] at hself
    exact hself
  rw [eucNormFiltration_one_eq_range_unitGenHom D g hg_gen, eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  simp [unitGenHom, hsym0]

/-- Dyadic filtration collapse: `eucNormFiltration D 2 = eucNormFiltration D 1`. -/
theorem eucNormFiltration_two_eq_one (D : SubUnitEuclideanNorm R F) :
    eucNormFiltration D 2 = eucNormFiltration D 1 := by
  apply le_antisymm
  · unfold eucNormFiltration
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, y, hx, hy, hx2, hy2, rfl⟩
    have hx_cases : D.normNat x = 1 ∨ D.normNat x = 2 := by
      have := D.one_le_normNat_of_ne_zero hx
      omega
    have hy_cases : D.normNat y = 1 ∨ D.normNat y = 2 := by
      have := D.one_le_normNat_of_ne_zero hy
      omega
    have hunit_two : ∀ {u : Rˣ} {z : R} (hz : z ≠ 0), D.normNat z = 2 →
        intMilnorSymbol F u.ne_zero hz ∈ eucNormFiltration D 1 := by
      intro u z hz hz2
      obtain ⟨g, hg_gen, hram⟩ := D.norm_two_ramified ⟨z, hz2⟩
      obtain ⟨w, hw⟩ := hram z hz2
      have h1_sub : (1 : F) - (intUnit F g.ne_zero : Fˣ) =
          (intUnit F w.ne_zero * intUnit F hz : Fˣ) := by
        simp only [intUnit, Units.val_mul, Units.val_mk0]
        simpa [map_sub, map_mul] using congrArg (algebraMap R F) hw
      have h1_ne : (1 : F) - (intUnit F g.ne_zero : Fˣ) ≠ 0 :=
        h1_sub ▸ (intUnit F w.ne_zero * intUnit F hz).ne_zero
      have hst := TauCeti.milnorSymbolTwo_steinberg F (intUnit F g.ne_zero) h1_ne
      rw [show Units.mk0 ((1 : F) - (intUnit F g.ne_zero : Fˣ)) h1_ne =
          intUnit F w.ne_zero * intUnit F hz from Units.ext h1_sub,
        TauCeti.milnorSymbolTwo_mul_right] at hst
      have hgz_eq : intMilnorSymbol F g.ne_zero hz = -intMilnorSymbol F g.ne_zero w.ne_zero :=
        eq_neg_of_add_eq_zero_right hst
      have hgz_mem : intMilnorSymbol F g.ne_zero hz ∈ eucNormFiltration D 1 := by
        rw [hgz_eq]
        exact (eucNormFiltration D 1).neg_mem
          (intMilnorSymbol_mem_eucNormFiltration D g.ne_zero w.ne_zero
            (le_of_eq (D.normNat_units g)) (le_of_eq (D.normNat_units w)))
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen u)
      have hum : intMilnorSymbol F (g ^ m).ne_zero hz = m • intMilnorSymbol F g.ne_zero hz := by
        unfold intMilnorSymbol
        rw [intUnit_zpow, milnorSymbolTwo_zpow_left]
      rw [hum]
      exact (eucNormFiltration D 1).zsmul_mem hgz_mem m
    rcases hx_cases with hx1 | hx2_eq
    · rcases hy_cases with hy1 | hy2_eq
      · exact intMilnorSymbol_mem_eucNormFiltration D hx hy (le_of_eq hx1) (le_of_eq hy1)
      · obtain ⟨u, rfl⟩ := D.normNat_eq_one_iff_isUnit.mp hx1
        exact hunit_two hy hy2_eq
    · rcases hy_cases with hy1 | hy2_eq
      · obtain ⟨w, rfl⟩ := D.normNat_eq_one_iff_isUnit.mp hy1
        rw [intMilnorSymbol_swap]
        exact (eucNormFiltration D 1).neg_mem (hunit_two hx hx2_eq)
      · obtain ⟨g, _, hram⟩ := D.norm_two_ramified ⟨x, hx2_eq⟩
        obtain ⟨wx, hwx⟩ := hram x hx2_eq
        obtain ⟨wy, hwy⟩ := hram y hy2_eq
        let v : Rˣ := wy⁻¹ * wx
        have hy_eq : y = (v : R) * x := by
          have hmul_eq : (wy : R) * y = (wx : R) * x := hwy.symm.trans hwx
          have hinv_wy : ((wy⁻¹ : Rˣ) : R) * (wy : R) = 1 := by exact_mod_cast wy.inv_mul
          calc
            y = (((wy⁻¹ : Rˣ) : R) * (wy : R)) * y := by rw [hinv_wy, one_mul]
            _ = ((wy⁻¹ : Rˣ) : R) * ((wx : R) * x) := by rw [mul_assoc, hmul_eq]
            _ = (v : R) * x := by
              dsimp only [v]
              rw [Units.val_mul, mul_assoc]
        have hsym_eq : intMilnorSymbol F hx hy =
            intMilnorSymbol F hx v.ne_zero + intMilnorSymbol F hx hx := by
          conv_lhs =>
            rw [show intMilnorSymbol F hx hy = intMilnorSymbol F hx (mul_ne_zero v.ne_zero hx) by
              congr 1]
          exact intMilnorSymbol_mul_right F hx v.ne_zero hx
        rw [hsym_eq, intMilnorSymbol_swap F v.ne_zero hx, intMilnorSymbol_self F hx]
        exact (eucNormFiltration D 1).add_mem
          ((eucNormFiltration D 1).neg_mem (hunit_two hx hx2_eq))
          (hunit_two (u := -1) hx hx2_eq)
  · exact eucNormFiltration_mono D (by omega)

end Filtration

/-! ### Archimedean Sub-Half Quotient Norm Bounds -/

namespace SubUnitEuclideanNorm

section QuotientBounds

variable {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (D : SubUnitEuclideanNorm R F)

private lemma sqrt_mul_normNat_quot_le {π q a b : R} (hsub : q * π = a - b) :
    Real.sqrt (D.normNat π : ℝ) * Real.sqrt (D.normNat q : ℝ) ≤
      Real.sqrt (D.normNat a : ℝ) + Real.sqrt (D.normNat b : ℝ) := by
  have h1 : (D.normNat (q * π) : ℝ) = D.normReal (algebraMap R F a - algebraMap R F b) := by
    rw [← D.normReal_algebraMap, ← map_sub, ← hsub]
  have h2 : Real.sqrt (D.normNat (q * π) : ℝ) ≤
      Real.sqrt (D.normNat a : ℝ) + Real.sqrt (D.normNat b : ℝ) := by
    rw [h1, ← D.normReal_algebraMap a, ← D.normReal_algebraMap b]
    exact D.sqrt_normReal_sub_le (algebraMap R F a) (algebraMap R F b)
  rwa [D.normNat_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_comm] at h2

/-- If `x = q * π + r` with `D.normNat π = M ≥ 3`, `D.normNat x ≤ M`, and `2 * D.normNat r ≤ M`,
then `D.normNat q ≤ 2`. -/
theorem normNat_quot_le_two_of_sub_half {M : ℕ} (hM : 3 ≤ M) {π x q r : R}
    (hπ : D.normNat π = M) (hx : D.normNat x ≤ M) (hr : 2 * D.normNat r ≤ M)
    (heq : x = q * π + r) : D.normNat q ≤ 2 := by
  have hle := D.sqrt_mul_normNat_quot_le (eq_sub_of_add_eq heq.symm)
  rw [hπ] at hle
  have hx_sqrt : Real.sqrt (D.normNat x : ℝ) ≤ Real.sqrt (M : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hx)
  have hr' : (2 * D.normNat r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
  have hr_sqrt : Real.sqrt (D.normNat r : ℝ) ≤ Real.sqrt ((M : ℝ) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsum : Real.sqrt (M : ℝ) * Real.sqrt (D.normNat q : ℝ) ≤
      Real.sqrt (M : ℝ) + Real.sqrt ((M : ℝ) / 2) := by linarith
  have hsq_le : (M : ℝ) * (D.normNat q : ℝ) ≤
      (Real.sqrt (M : ℝ) + Real.sqrt ((M : ℝ) / 2)) ^ 2 := by
    have hsq_lhs : (Real.sqrt (M : ℝ) * Real.sqrt (D.normNat q : ℝ)) ^ 2 =
        (M : ℝ) * (D.normNat q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← hsq_lhs]
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hcross : Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) / 2) < (M : ℝ) * (3 / 4) := by
    have hsq1 : (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) / 2)) ^ 2 = (M : ℝ) ^ 2 / 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (by positivity)]
      ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (hsq1.trans_lt (by nlinarith))
  have hrhs_expand : (Real.sqrt (M : ℝ) + Real.sqrt ((M : ℝ) / 2)) ^ 2 =
      (M : ℝ) + 2 * (Real.sqrt (M : ℝ) * Real.sqrt ((M : ℝ) / 2)) + (M : ℝ) / 2 := by
    have hs1 : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    have hs2 : Real.sqrt ((M : ℝ) / 2) ^ 2 = (M : ℝ) / 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have hq_lt3_real : (D.normNat q : ℝ) < 3 := lt_of_mul_lt_mul_left (by linarith) hM_pos.le
  have hq_lt3 : D.normNat q < 3 := by exact_mod_cast hq_lt3_real
  omega

/-- If `a - b = q * π` with `D.normNat π = M ≥ 3`, `2 * D.normNat a ≤ M`, and
`2 * D.normNat b ≤ M`, then `D.normNat q ≤ 2`. -/
theorem normNat_quot_le_two_of_sub_eq {M : ℕ} (hM : 3 ≤ M) {π a b q : R}
    (hπ : D.normNat π = M) (ha : 2 * D.normNat a ≤ M) (hb : 2 * D.normNat b ≤ M)
    (heq : a - b = q * π) : D.normNat q ≤ 2 :=
  D.normNat_quot_le_two_of_sub_half hM hπ (by omega) hb (eq_add_of_sub_eq heq)

/-- **Bass--Tate Multiplicative Quotient Bound**: if `a * b = q * π + r` with `D.normNat π = M ≥ 3`
and `2 * D.normNat a ≤ M`, `2 * D.normNat b ≤ M`, `2 * D.normNat r ≤ M`, then
`D.normNat q < M`. -/
theorem normNat_quot_lt_of_mul_sub_half {M : ℕ} (hM : 3 ≤ M) {π a b q r : R}
    (hπ : D.normNat π = M) (ha : 2 * D.normNat a ≤ M) (hb : 2 * D.normNat b ≤ M)
    (hr : 2 * D.normNat r ≤ M) (heq : a * b = q * π + r) : D.normNat q < M := by
  let k : ℕ := M / 2
  have hk_le : 2 * k ≤ M := by omega
  have hle := D.sqrt_mul_normNat_quot_le (eq_sub_of_add_eq heq.symm)
  rw [hπ, D.normNat_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at hle
  have ha_s : Real.sqrt (D.normNat a : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
  have hb_s : Real.sqrt (D.normNat b : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
  have hr_s : Real.sqrt (D.normNat r : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
  have hprod_s : Real.sqrt (D.normNat a : ℝ) * Real.sqrt (D.normNat b : ℝ) ≤ (k : ℝ) := by
    have hmul := mul_le_mul ha_s hb_s (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (Nat.cast_nonneg k)] at hmul
  have hk_lt_M : (k : ℝ) + Real.sqrt (k : ℝ) < (M : ℝ) := by
    by_cases hk1 : k ≤ 1
    · have hk_eq1 : k = 1 := by omega
      rw [hk_eq1]
      simp only [Nat.cast_one, Real.sqrt_one]
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    · have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      have hsqrt_lt : Real.sqrt (k : ℝ) < (k : ℝ) := by
        refine lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg k) ?_
        rw [Real.sq_sqrt (Nat.cast_nonneg k)]
        nlinarith
      have h2k_real : 2 * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
      linarith
  have hstrict : Real.sqrt (M : ℝ) * Real.sqrt (D.normNat q : ℝ) <
      Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]
    exact (by linarith : _ ≤ (k : ℝ) + Real.sqrt (k : ℝ)).trans_lt hk_lt_M
  have hM_sqrt_pos : 0 < Real.sqrt (M : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < M by omega))
  have hsqrt_q_lt : Real.sqrt (D.normNat q : ℝ) < Real.sqrt (M : ℝ) :=
    lt_of_mul_lt_mul_left hstrict hM_sqrt_pos.le
  have hq_real_lt : (D.normNat q : ℝ) < (M : ℝ) := by
    have hsq := pow_lt_pow_left₀ hsqrt_q_lt (Real.sqrt_nonneg _) (by omega : 2 ≠ 0)
    rwa [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast hq_real_lt

end QuotientBounds

end SubUnitEuclideanNorm

/-! ### Concrete Norm Data on Integers and Gaussian Integers -/

section ConcreteRings

/-- Every integer absolute-value ball `{x : ℤ | x.natAbs ≤ M}` is finite. -/
theorem finite_int_natAbs_le (M : ℕ) : {x : ℤ | x.natAbs ≤ M}.Finite :=
  (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun x (hx : x.natAbs ≤ M) ↦
    abs_le.mp (Int.natCast_natAbs x ▸ Int.ofNat_le.mpr hx)

/-- Centered Euclidean division on `ℤ` with remainder bounded by `|b| / 2`. -/
theorem exists_int_sub_half (a b : ℤ) (hb : b ≠ 0) :
    ∃ q r : ℤ, a = q * b + r ∧ 2 * r.natAbs ≤ b.natAbs := by
  let q : ℤ := round ((a : ℚ) / (b : ℚ))
  let r : ℤ := a - q * b
  refine ⟨q, r, by omega, ?_⟩
  have hb_rat : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hround : |(a : ℚ) / (b : ℚ) - (q : ℚ)| ≤ 1 / 2 := abs_sub_round ((a : ℚ) / (b : ℚ))
  have hr_rat : (r : ℚ) = (b : ℚ) * ((a : ℚ) / (b : ℚ) - (q : ℚ)) := by
    dsimp only [r]
    push_cast
    field_simp [hb_rat]
  have habs_r : |(r : ℚ)| ≤ |(b : ℚ)| * (1 / 2) := by
    rw [hr_rat, abs_mul]
    exact mul_le_mul_of_nonneg_left hround (abs_nonneg _)
  have hr_nat : ((r.natAbs : ℕ) : ℚ) = |(r : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb_nat : ((b.natAbs : ℕ) : ℚ) = |(b : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hq_le : ((2 * r.natAbs : ℕ) : ℚ) ≤ (b.natAbs : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq_le

/-- Sub-unit Archimedean Euclidean norm datum on `(ℤ, ℚ)` given by `|x|`. -/
@[expose]
noncomputable def subUnitEuclideanNormInt : SubUnitEuclideanNorm ℤ ℚ where
  normNat x := x.natAbs
  normReal z := |(z : ℝ)|
  normNat_eq_zero_iff _ := Int.natAbs_eq_zero
  normNat_one := rfl
  normNat_mul := Int.natAbs_mul
  finite_normNat_le := finite_int_natAbs_le
  normReal_algebraMap x := by
    change |((x : ℤ) : ℝ)| = ((x.natAbs : ℕ) : ℝ)
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  normReal_nonneg _ := abs_nonneg _
  normReal_mul z w := by
    push_cast
    exact abs_mul (z : ℝ) (w : ℝ)
  sqrt_normReal_add_le z w := by
    push_cast
    have htri : |(z : ℝ) + (w : ℝ)| ≤ |(z : ℝ)| + |(w : ℝ)| := abs_add_le (z : ℝ) (w : ℝ)
    have hsq : (Real.sqrt |(z : ℝ)| + Real.sqrt |(w : ℝ)|) ^ 2 =
        |(z : ℝ)| + 2 * (Real.sqrt |(z : ℝ)| * Real.sqrt |(w : ℝ)|) + |(w : ℝ)| := by
      have hs1 : Real.sqrt |(z : ℝ)| ^ 2 = |(z : ℝ)| := Real.sq_sqrt (abs_nonneg _)
      have hs2 : Real.sqrt |(w : ℝ)| ^ 2 = |(w : ℝ)| := Real.sq_sqrt (abs_nonneg _)
      nlinarith
    have hprod_nn : 0 ≤ Real.sqrt |(z : ℝ)| * Real.sqrt |(w : ℝ)| :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt
      (by linarith : |(z : ℝ) + (w : ℝ)| ≤ (Real.sqrt |(z : ℝ)| + Real.sqrt |(w : ℝ)|) ^ 2)
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsqrt
  exists_div_mod_sub_half := exists_int_sub_half
  norm_two_ramified _ := by
    refine ⟨-1, fun u ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨0, zpow_zero (-1 : ℤˣ)⟩
      · exact ⟨1, zpow_one (-1 : ℤˣ)⟩
    · have hy_c : y = 2 ∨ y = -2 := by omega
      rcases hy_c with rfl | rfl
      · exact ⟨1, by decide⟩
      · exact ⟨-1, by decide⟩

/-- Canonical ring embedding `FractionRing GaussianInt →+* ℂ` extending `GaussianInt.toComplex`. -/
@[expose]
noncomputable def gaussianFracToComplex : FractionRing GaussianInt →+* ℂ :=
  IsLocalization.lift (M := nonZeroDivisors GaussianInt) (g := GaussianInt.toComplex) fun s ↦
    isUnit_iff_ne_zero.mpr (GaussianInt.toComplex_eq_zero.not.mpr (nonZeroDivisors.ne_zero s.2))

@[simp]
theorem gaussianFracToComplex_algebraMap (x : GaussianInt) :
    gaussianFracToComplex (algebraMap GaussianInt (FractionRing GaussianInt) x) = (x : ℂ) :=
  IsLocalization.lift_eq _ x

/-- The primitive fourth-root-of-unity unit `i ∈ GaussianIntˣ`. -/
@[expose]
def gaussianUnitI : GaussianIntˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, -1⟩
  val_inv := Zsqrtd.ext (by decide) (by decide)
  inv_val := Zsqrtd.ext (by decide) (by decide)

/-- Every Gaussian-integer norm ball `{x : GaussianInt | x.norm.natAbs ≤ M}` is finite. -/
theorem finite_gaussianInt_norm_le (M : ℕ) :
    {x : GaussianInt | x.norm.natAbs ≤ M}.Finite := by
  let box : Set (ℤ × ℤ) := Set.Icc (-(M : ℤ)) M ×ˢ Set.Icc (-(M : ℤ)) M
  have _ : Finite box := (Set.finite_Icc (-(M : ℤ)) M).prod (Set.finite_Icc (-(M : ℤ)) M)
  refine Finite.of_injective
    (fun x : {x : GaussianInt | x.norm.natAbs ≤ M} ↦ (⟨(x.1.re, x.1.im), ?_⟩ : box)) ?_
  · have hnorm : x.1.re.natAbs * x.1.re.natAbs + x.1.im.natAbs * x.1.im.natAbs ≤ M :=
      GaussianInt.natAbs_norm_eq x.1 ▸ x.2
    have hre_abs : |x.1.re| ≤ (M : ℤ) :=
      Int.natCast_natAbs x.1.re ▸ Int.ofNat_le.mpr (by nlinarith)
    have him_abs : |x.1.im| ≤ (M : ℤ) :=
      Int.natCast_natAbs x.1.im ▸ Int.ofNat_le.mpr (by nlinarith)
    exact ⟨abs_le.mp hre_abs, abs_le.mp him_abs⟩
  · intro x y hxy
    have hp := congrArg Subtype.val hxy
    exact Subtype.ext (Zsqrtd.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp))

/-- Nearest-lattice Euclidean division in `ℤ[i]` yields remainders of norm at most `N(b) / 2`. -/
theorem exists_gaussianInt_sub_half (a b : GaussianInt) (hb : b ≠ 0) :
    ∃ q r : GaussianInt, a = q * b + r ∧ 2 * r.norm.natAbs ≤ b.norm.natAbs := by
  have hmod_eq : a = (a / b) * b + a % b := by
    rw [GaussianInt.mod_def]
    ring
  refine ⟨a / b, a % b, hmod_eq, ?_⟩
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
  have hre :
      |((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)).re| ≤
        |(1 / 2 + 1 / 2 * Complex.I).re| := by
    rw [Complex.sub_re, GaussianInt.toComplex_re_div]
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.div_ofNat_im, Complex.one_im, zero_div,
      mul_one, sub_zero, add_zero]
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact abs_sub_round (a / b : ℂ).re
  have him :
      |((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)).im| ≤
        |(1 / 2 + 1 / 2 * Complex.I).im| := by
    rw [Complex.sub_im, GaussianInt.toComplex_im_div]
    simp only [Complex.add_im, Complex.one_im, Complex.div_ofNat_im, zero_div, Complex.mul_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact abs_sub_round (a / b : ℂ).im
  have hnsq_diff : Complex.normSq ((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)) ≤ 1 / 2 := by
    have hle := GaussianInt.normSq_le_normSq_of_re_le_of_im_le hre him
    have hrhs : Complex.normSq (1 / 2 + 1 / 2 * Complex.I) = 1 / 2 := by
      simp [Complex.normSq_apply]
      norm_num
    linarith
  have hr_real : (((a % b).norm : ℤ) : ℝ) ≤ ((b.norm : ℤ) : ℝ) * (1 / 2) := by
    rw [GaussianInt.intCast_real_norm, GaussianInt.intCast_real_norm, GaussianInt.mod_def]
    have hcast : (((a - b * (a / b) : GaussianInt) : ℂ)) =
        (b : ℂ) * ((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)) := by
      push_cast [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
      rw [mul_sub, mul_div_cancel₀ _ hbC]
    rw [hcast, Complex.normSq_mul]
    exact mul_le_mul_of_nonneg_left hnsq_diff (Complex.normSq_nonneg _)
  have h2_real : 2 * (((a % b).norm.natAbs : ℕ) : ℝ) ≤ ((b.norm.natAbs : ℕ) : ℝ) := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.natCast_natAbs_norm]
    linarith
  exact_mod_cast h2_real

private lemma int_sq_eq_one_iff {n : ℤ} : n * n = 1 ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h1
    have hfac : (n - 1) * (n + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hb)
  · rintro (rfl | rfl)
    · rfl
    · rfl

private lemma int_sq_ne_two (n : ℤ) : n * n ≠ 2 := by
  intro h2
  have habs : n.natAbs * n.natAbs = 2 := by
    zify
    simpa using h2
  have hle : n.natAbs ≤ 1 := by nlinarith
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hz | ho
  · rw [hz] at habs
    omega
  · rw [ho] at habs
    omega

private lemma gaussianInt_units_cases (u : GaussianIntˣ) :
    u = 1 ∨ u = gaussianUnitI ∨ u = -1 ∨ u = -gaussianUnitI := by
  have hn : (u : GaussianInt).norm = 1 := by
    have hn1 : (u : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    have hnn := GaussianInt.norm_nonneg (u : GaussianInt)
    omega
  rw [Zsqrtd.norm_def] at hn
  have hsum : u.1.re * u.1.re + u.1.im * u.1.im = 1 := by linarith
  have hre_sq : u.1.re * u.1.re = 0 ∨ u.1.re * u.1.re = 1 := by
    have := mul_self_nonneg u.1.re
    have := mul_self_nonneg u.1.im
    omega
  rcases hre_sq with hre0 | hre1
  · have hre_eq0 : u.1.re = 0 := mul_self_eq_zero.mp hre0
    rcases int_sq_eq_one_iff.mp (by omega : u.1.im * u.1.im = 1) with him_p | him_n
    · exact Or.inr (Or.inl (Units.ext (Zsqrtd.ext hre_eq0 him_p)))
    · exact Or.inr (Or.inr (Or.inr (Units.ext (Zsqrtd.ext hre_eq0 him_n))))
  · have him_eq0 : u.1.im = 0 := mul_self_eq_zero.mp (by omega : u.1.im * u.1.im = 0)
    rcases int_sq_eq_one_iff.mp hre1 with hre_p | hre_n
    · exact Or.inl (Units.ext (Zsqrtd.ext hre_p him_eq0))
    · exact Or.inr (Or.inr (Or.inl (Units.ext (Zsqrtd.ext hre_n him_eq0))))

private lemma gaussianInt_mem_zpowers_I (u : GaussianIntˣ) :
    u ∈ Subgroup.zpowers gaussianUnitI := by
  rcases gaussianInt_units_cases u with rfl | rfl | rfl | rfl
  · exact ⟨0, zpow_zero gaussianUnitI⟩
  · exact ⟨1, zpow_one gaussianUnitI⟩
  · exact ⟨2, Units.ext (Zsqrtd.ext (by decide) (by decide))⟩
  · exact ⟨3, Units.ext (Zsqrtd.ext (by decide) (by decide))⟩

private lemma gaussianInt_norm_two_cases {y : GaussianInt} (hy : y.norm.natAbs = 2) :
    (y.re = 1 ∨ y.re = -1) ∧ (y.im = 1 ∨ y.im = -1) := by
  have hnn := GaussianInt.norm_nonneg y
  have hnorm2 : y.norm = 2 := by omega
  rw [Zsqrtd.norm_def] at hnorm2
  have hsum : y.re * y.re + y.im * y.im = 2 := by linarith
  have hre1 : y.re * y.re = 1 := by
    have := mul_self_nonneg y.re
    have := mul_self_nonneg y.im
    have hne0 : y.re * y.re ≠ 0 := fun h0 ↦ int_sq_ne_two y.im (by omega)
    have hne2 : y.re * y.re ≠ 2 := int_sq_ne_two y.re
    omega
  exact ⟨int_sq_eq_one_iff.mp hre1, int_sq_eq_one_iff.mp (by omega)⟩

/-- Sub-unit Archimedean Euclidean norm datum on `(GaussianInt, FractionRing GaussianInt)`. -/
@[expose]
noncomputable def subUnitEuclideanNormGaussianInt :
    SubUnitEuclideanNorm GaussianInt (FractionRing GaussianInt) where
  normNat x := x.norm.natAbs
  normReal z := Complex.normSq (gaussianFracToComplex z)
  normNat_eq_zero_iff _ := Int.natAbs_eq_zero.trans GaussianInt.norm_eq_zero
  normNat_one := rfl
  normNat_mul x y := by rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  finite_normNat_le := finite_gaussianInt_norm_le
  normReal_algebraMap x := by
    rw [gaussianFracToComplex_algebraMap, ← GaussianInt.intCast_real_norm,
      GaussianInt.natCast_natAbs_norm]
  normReal_nonneg _ := Complex.normSq_nonneg _
  normReal_mul z w := by rw [map_mul, Complex.normSq_mul]
  sqrt_normReal_add_le z w := by
    rw [map_add, ← Complex.norm_def, ← Complex.norm_def, ← Complex.norm_def]
    exact norm_add_le (gaussianFracToComplex z) (gaussianFracToComplex w)
  exists_div_mod_sub_half := exists_gaussianInt_sub_half
  norm_two_ramified _ := by
    refine ⟨gaussianUnitI, gaussianInt_mem_zpowers_I, fun y hy ↦ ?_⟩
    obtain ⟨hre, him⟩ := gaussianInt_norm_two_cases hy
    rcases hre with hre1 | hre_n1
    · rcases him with him1 | him_n1
      · refine ⟨-gaussianUnitI, ?_⟩
        have hy_eq : y = ⟨1, 1⟩ := Zsqrtd.ext hre1 him1
        rw [hy_eq]
        exact Zsqrtd.ext (by decide) (by decide)
      · refine ⟨1, ?_⟩
        have hy_eq : y = ⟨1, -1⟩ := Zsqrtd.ext hre1 him_n1
        rw [hy_eq]
        exact Zsqrtd.ext (by decide) (by decide)
    · rcases him with him1 | him_n1
      · refine ⟨-1, ?_⟩
        have hy_eq : y = ⟨-1, 1⟩ := Zsqrtd.ext hre_n1 him1
        rw [hy_eq]
        exact Zsqrtd.ext (by decide) (by decide)
      · refine ⟨gaussianUnitI, ?_⟩
        have hy_eq : y = ⟨-1, -1⟩ := Zsqrtd.ext hre_n1 him_n1
        rw [hy_eq]
        exact Zsqrtd.ext (by decide) (by decide)

/-- The unit group `GaussianIntˣ` of `ℤ[i]` has exact cardinality `4`. -/
theorem card_units_gaussianInt : Nat.card GaussianIntˣ = 4 := by
  have hi1 : gaussianUnitI ≠ 1 := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.re) (congrArg Units.val h)) (by decide)
  have hn1 : (-1 : GaussianIntˣ) ≠ 1 := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.re) (congrArg Units.val h)) (by decide)
  have hni : (-1 : GaussianIntˣ) ≠ gaussianUnitI := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.re) (congrArg Units.val h)) (by decide)
  have hmi1 : (-gaussianUnitI : GaussianIntˣ) ≠ 1 := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.im) (congrArg Units.val h)) (by decide)
  have hmii : (-gaussianUnitI : GaussianIntˣ) ≠ gaussianUnitI := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.im) (congrArg Units.val h)) (by decide)
  have hmin1 : (-gaussianUnitI : GaussianIntˣ) ≠ -1 := fun h ↦
    absurd (congrArg (fun z : GaussianInt ↦ z.im) (congrArg Units.val h)) (by decide)
  let e : Fin 4 ≃ GaussianIntˣ :=
    { toFun := ![1, gaussianUnitI, -1, -gaussianUnitI]
      invFun u :=
        if u = 1 then 0 else if u = gaussianUnitI then 1 else if u = -1 then 2 else 3
      left_inv i := by
        fin_cases i
        · simp
        · simp [hi1]
        · simp [hn1, hni]
        · simp [hmi1, hmii, hmin1]
      right_inv u := by
        rcases gaussianInt_units_cases u with rfl | rfl | rfl | rfl
        · simp
        · simp [hi1]
        · simp [hn1, hni]
        · simp [hmi1, hmii, hmin1] }
  rw [Nat.card_congr e.symm]
  simp

/-- Level `1` of the Euclidean norm filtration on `ℤ[i]` is trivial (`= ⊥`). -/
theorem eucNormFiltration_gaussianInt_one_eq_bot :
    eucNormFiltration subUnitEuclideanNormGaussianInt 1 = ⊥ :=
  eucNormFiltration_one_eq_bot_of_four_dvd_card_units subUnitEuclideanNormGaussianInt
    (by rw [card_units_gaussianInt])

/-- In `K₂ᴹ(Frac(ℤ[i]))`, the diagonal Gaussian unit symbol `{i, i}` vanishes. -/
theorem milnorSymbol_gaussianI_self :
    intMilnorSymbol (FractionRing GaussianInt) gaussianUnitI.ne_zero gaussianUnitI.ne_zero = 0 := by
  have hmem : intMilnorSymbol (FractionRing GaussianInt)
      gaussianUnitI.ne_zero gaussianUnitI.ne_zero ∈
      eucNormFiltration subUnitEuclideanNormGaussianInt 1 :=
    intMilnorSymbol_mem_eucNormFiltration subUnitEuclideanNormGaussianInt
      gaussianUnitI.ne_zero gaussianUnitI.ne_zero
      (le_of_eq (subUnitEuclideanNormGaussianInt.normNat_units gaussianUnitI))
      (le_of_eq (subUnitEuclideanNormGaussianInt.normNat_units gaussianUnitI))
  rwa [eucNormFiltration_gaussianInt_one_eq_bot, AddSubgroup.mem_bot] at hmem

end ConcreteRings

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.SubUnitNorm
