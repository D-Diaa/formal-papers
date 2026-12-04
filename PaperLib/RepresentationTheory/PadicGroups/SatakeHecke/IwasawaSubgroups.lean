module

public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Discrete Valuation Subgroups, Congruence Stabilization, and Iwasawa Decomposition

For a discrete valuation ring `𝒪` with finite residue field `𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪` of
cardinality `q ≥ 2`, fraction field `F`, and uniformizer `ϖ`, this module establishes the discrete
valuation invariants, congruence subgroup finiteness, double-coset left-coset finiteness, and
all-rank Iwasawa decomposition of `GL (Fin n) F` relative to `K_n = GL_n(𝒪)` and `B_n(F)` under
standard Lean axioms.

## Main declarations

* `SphericalHecke.residueCard`, `SphericalHecke.two_le_residueCard`,
  `SphericalHecke.natCard_quotient_span_pow`
* `SphericalHecke.uniformizerUnit`, `SphericalHecke.dvrValuation`,
  `SphericalHecke.dvrValuation_mul`, `SphericalHecke.dvrValuation_eq_zero_iff`
* `SphericalHecke.integralGL`, `SphericalHecke.borelGL`, `SphericalHecke.unipotentGL`,
  `SphericalHecke.integralUnipotentGL`, `SphericalHecke.uniformizerDiag`,
  `SphericalHecke.borelWeight`, `SphericalHecke.congruenceGL`, `SphericalHecke.glDoubleCoset`
* `SphericalHecke.finite_quotient_congruenceGL`, `SphericalHecke.exists_conj_congruenceGL_le`,
  `SphericalHecke.finite_leftCosets_of_doubleCoset`
* `SphericalHecke.exists_borel_mul_integralGL`, `SphericalHecke.iwasawaWeight`,
  `SphericalHecke.iwasawaWeight_smul_of_mem_borel`, `SphericalHecke.unipotentFiberEquiv`
* `SphericalHecke.padicTwo_iwasawaWeight_ne_zero`,
  `SphericalHecke.padicThree_iwasawaWeight_ne_zero`
-/

@[expose] public section

noncomputable section

open Finset Pointwise

namespace SphericalHecke

/-- Entrywise ring homomorphism compatibility with matrix multiplication. -/
theorem matrix_map_mul {R S : Type*} [Semiring R] [Semiring S] {n : ℕ}
    (f : R →+* S) (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-! ### 1. Discrete Valuation Invariants and Finite Quotients -/

section Valuation

/-- Cardinality `q = |𝒪 / 𝔪_𝒪|` of the residue field of a local ring `𝒪`. -/
def residueCard (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪] : ℕ :=
  Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)

/-- The residue field of a local ring with finite residue quotient has cardinality at least `2`. -/
theorem two_le_residueCard (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] :
    2 ≤ residueCard 𝒪 := by
  have hfin : Finite (IsLocalRing.ResidueField 𝒪) := by
    simpa [IsLocalRing.ResidueField]
  have hlt : 1 < Nat.card (IsLocalRing.ResidueField 𝒪) :=
    @Finite.one_lt_card (IsLocalRing.ResidueField 𝒪) hfin inferInstance
  change 2 ≤ Nat.card (IsLocalRing.ResidueField 𝒪)
  omega

private def stepQuotientMap {𝒪 : Type*} [CommRing 𝒪] (ϖ : 𝒪) (m : ℕ)
    (p : (𝒪 ⧸ Ideal.span {ϖ ^ m}) × (𝒪 ⧸ Ideal.span {ϖ})) :
    𝒪 ⧸ Ideal.span {ϖ ^ (m + 1)} :=
  Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)})
    (Quotient.out p.1 + ϖ ^ m * Quotient.out p.2)

private theorem stepQuotientMap_bijective {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    {ϖ : 𝒪} (hϖ : ϖ ≠ 0) (m : ℕ) :
    Function.Bijective (stepQuotientMap ϖ m) := by
  constructor
  · rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
    have hsub :
        (Quotient.out q₁ + ϖ ^ m * Quotient.out r₁) -
          (Quotient.out q₂ + ϖ ^ m * Quotient.out r₂) ∈ Ideal.span {ϖ ^ (m + 1)} :=
      Ideal.Quotient.eq.mp h
    rw [Ideal.mem_span_singleton] at hsub
    obtain ⟨c, hc⟩ := hsub
    have hpow : ϖ ^ (m + 1) = ϖ ^ m * ϖ := pow_succ ϖ m
    have hq_dvd : ϖ ^ m ∣ Quotient.out q₁ - Quotient.out q₂ := by
      refine ⟨ϖ * c - (Quotient.out r₁ - Quotient.out r₂), ?_⟩
      linear_combination hc - c * hpow
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hq_dvd)
    subst hq_eq
    have hr_mul : ϖ ^ m * (Quotient.out r₁ - Quotient.out r₂) = ϖ ^ m * (ϖ * c) := by
      linear_combination hc - c * hpow
    have hr_eq_mul : Quotient.out r₁ - Quotient.out r₂ = ϖ * c :=
      mul_left_cancel₀ (pow_ne_zero m hϖ) hr_mul
    have hr_eq : r₁ = r₂ := by
      rw [← Quotient.out_eq r₁, ← Quotient.out_eq r₂]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hr_eq_mul⟩)
    exact Prod.ext rfl hr_eq
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    let q : 𝒪 ⧸ Ideal.span {ϖ ^ m} := Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) x
    have hx_sub : x - Quotient.out q ∈ Ideal.span {ϖ ^ m} :=
      Ideal.Quotient.eq.mp (Quotient.out_eq q).symm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hx_sub
    let r : 𝒪 ⧸ Ideal.span {ϖ} := Ideal.Quotient.mk (Ideal.span {ϖ}) b
    have hb_sub : Quotient.out r - b ∈ Ideal.span {ϖ} :=
      Ideal.Quotient.eq.mp (Quotient.out_eq r)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hb_sub
    refine ⟨(q, r), Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨d, ?_⟩)⟩
    have hpow : ϖ ^ (m + 1) = ϖ ^ m * ϖ := pow_succ ϖ m
    linear_combination -hb + ϖ ^ m * hd - d * hpow

/-- For any uniformizer `ϖ` of a DVR `𝒪` with residue cardinality `q`, the quotient
`𝒪 ⧸ (ϖ ^ m)` has `Nat.card` equal to `q ^ m`. -/
theorem natCard_quotient_span_pow {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) :
    Nat.card (𝒪 ⧸ Ideal.span {ϖ ^ m}) = residueCard 𝒪 ^ m := by
  have hcard1 : Nat.card (𝒪 ⧸ Ideal.span {ϖ}) = residueCard 𝒪 :=
    Nat.card_congr (Ideal.quotEquivOfEq hϖ.maximalIdeal_eq.symm).toEquiv
  induction m with
  | zero =>
    rw [pow_zero]
    refine Nat.card_eq_one_iff_exists.mpr ⟨Ideal.Quotient.mk (Ideal.span {1}) 0, fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨x - 0, (one_mul (x - 0)).symm⟩)
  | succ m ih =>
    let e := Equiv.ofBijective (stepQuotientMap ϖ m) (stepQuotientMap_bijective hϖ.ne_zero m)
    have hcongr :
        Nat.card (𝒪 ⧸ Ideal.span {ϖ ^ (m + 1)}) =
          Nat.card ((𝒪 ⧸ Ideal.span {ϖ ^ m}) × (𝒪 ⧸ Ideal.span {ϖ})) :=
      Nat.card_congr e.symm
    rw [hcongr, Nat.card_prod, ih, hcard1, pow_succ]

/-- Every quotient `𝒪 ⧸ (ϖ ^ m)` of a DVR with finite residue field is finite. -/
theorem finite_quotient_span_pow {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) :
    Finite (𝒪 ⧸ Ideal.span {ϖ ^ m}) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_quotient_span_pow hϖ m]
  exact pow_ne_zero m (Nat.ne_zero_of_lt (two_le_residueCard 𝒪))

/-- A uniformizer `ϖ` of `𝒪` embedded as a unit in the fraction field `F`. -/
def uniformizerUnit {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {ϖ : 𝒪} (hϖ : Irreducible ϖ) : Fˣ :=
  Units.mk0 (algebraMap 𝒪 F ϖ)
    ((map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr hϖ.ne_zero)

@[scoped simp]
theorem val_uniformizerUnit {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    (uniformizerUnit F hϖ : F) = algebraMap 𝒪 F ϖ :=
  rfl

private theorem map_unit_zpow {𝒪 F : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    (u : 𝒪ˣ) (m : ℤ) :
    (algebraMap 𝒪 F u) ^ m = algebraMap 𝒪 F ((u ^ m : 𝒪ˣ) : 𝒪) := by
  let uF : Fˣ := Units.map (algebraMap 𝒪 F).toMonoidHom u
  have h1 : (uF : F) ^ m = ((uF ^ m : Fˣ) : F) := (Units.val_zpow_eq_zpow_val uF m).symm
  have h2 : uF ^ m = Units.map (algebraMap 𝒪 F).toMonoidHom (u ^ m) :=
    (map_zpow (Units.map (algebraMap 𝒪 F).toMonoidHom) u m).symm
  change (uF : F) ^ m = algebraMap 𝒪 F ((u ^ m : 𝒪ˣ) : 𝒪)
  rw [h1, h2]
  rfl

private theorem zpow_exponent_eq_of_unit_mul {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ₁ ϖ₂ : 𝒪} (hϖ₁ : Irreducible ϖ₁) (hϖ₂ : Irreducible ϖ₂)
    {u₁ u₂ : 𝒪ˣ} {m₁ m₂ : ℤ}
    (h : algebraMap 𝒪 F u₁ * (uniformizerUnit F hϖ₁ : F) ^ m₁ =
      algebraMap 𝒪 F u₂ * (uniformizerUnit F hϖ₂ : F) ^ m₂) :
    m₁ = m₂ := by
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪 hϖ₁ hϖ₂
  let wF : Fˣ := Units.map (algebraMap 𝒪 F).toMonoidHom w
  have hwF : uniformizerUnit F hϖ₂ = uniformizerUnit F hϖ₁ * wF := by
    apply Units.ext
    simp [wF, val_uniformizerUnit, ← hw, map_mul]
  have hwF_val : (wF : F) = algebraMap 𝒪 F w := rfl
  have hpowF : (uniformizerUnit F hϖ₂ : F) ^ m₂ =
      algebraMap 𝒪 F ((w ^ m₂ : 𝒪ˣ) : 𝒪) * (uniformizerUnit F hϖ₁ : F) ^ m₂ := by
    have hunit : (uniformizerUnit F hϖ₂ ^ m₂ : Fˣ) =
        uniformizerUnit F hϖ₁ ^ m₂ * wF ^ m₂ := by
      rw [hwF, mul_zpow]
    have hval := congrArg Units.val hunit
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val] at hval
    rw [hval, hwF_val, map_unit_zpow w m₂, mul_comm]
  let u₂' : 𝒪ˣ := u₂ * w ^ m₂
  have h' : algebraMap 𝒪 F u₁ * (uniformizerUnit F hϖ₁ : F) ^ m₁ =
      algebraMap 𝒪 F u₂' * (uniformizerUnit F hϖ₁ : F) ^ m₂ := by
    rw [h, hpowF, ← mul_assoc, ← map_mul]
    rfl
  let k : ℕ := Int.toNat (max (-m₁) (-m₂))
  have hk₁ : 0 ≤ m₁ + k := by
    have hmax : -m₁ ≤ max (-m₁) (-m₂) := le_max_left (-m₁) (-m₂)
    omega
  have hk₂ : 0 ≤ m₂ + k := by
    have hmax : -m₂ ≤ max (-m₁) (-m₂) := le_max_right (-m₁) (-m₂)
    omega
  set n₁ : ℕ := (m₁ + k).toNat
  set n₂ : ℕ := (m₂ + k).toNat
  have hn₁ : (n₁ : ℤ) = m₁ + k := Int.toNat_of_nonneg hk₁
  have hn₂ : (n₂ : ℤ) = m₂ + k := Int.toNat_of_nonneg hk₂
  have hmul :
      algebraMap 𝒪 F u₁ * (uniformizerUnit F hϖ₁ : F) ^ m₁ *
        (uniformizerUnit F hϖ₁ : F) ^ (k : ℤ) =
      algebraMap 𝒪 F u₂' * (uniformizerUnit F hϖ₁ : F) ^ m₂ *
        (uniformizerUnit F hϖ₁ : F) ^ (k : ℤ) :=
    congrArg (fun z : F ↦ z * (uniformizerUnit F hϖ₁ : F) ^ (k : ℤ)) h'
  rw [mul_assoc, ← zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ₁)),
    mul_assoc, ← zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ₁)),
    ← hn₁, ← hn₂, zpow_natCast, zpow_natCast, val_uniformizerUnit] at hmul
  simp only [← map_pow, ← map_mul] at hmul
  have hinj := IsFractionRing.injective 𝒪 F hmul
  have heq : n₁ = n₂ :=
    IsDiscreteValuationRing.unit_mul_pow_congr_pow hϖ₁ hϖ₁ u₁ u₂' n₁ n₂ hinj
  omega

/-- Normalized integer valuation `v_𝒪 : Fˣ → ℤ` on the unit group of the fraction field `F` of a
discrete valuation ring `𝒪`. -/
def dvrValuation (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x : Fˣ) : ℤ :=
  Classical.choose
    (IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      (Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪)) x.ne_zero)

/-- Uniqueness characterization of `dvrValuation`: if `x = u · ϖ ^ m` for a unit `u : 𝒪ˣ` and any
uniformizer `ϖ`, then `dvrValuation 𝒪 x = m`. -/
theorem eq_dvrValuation_of_eq_unit_mul_zpow {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {x : Fˣ} {u : 𝒪ˣ} {m : ℤ}
    (hx : (x : F) = algebraMap 𝒪 F u * (uniformizerUnit F hϖ : F) ^ m) :
    dvrValuation 𝒪 x = m := by
  let hϖ₀ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible 𝒪)
  obtain ⟨u₀, hu₀⟩ := Classical.choose_spec
    (IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ₀ x.ne_zero)
  have hu₀' : (x : F) =
      algebraMap 𝒪 F u₀ * (uniformizerUnit F hϖ₀ : F) ^ dvrValuation 𝒪 x := by
    simpa [dvrValuation, Units.smul_def, Algebra.smul_def, val_uniformizerUnit] using hu₀
  exact zpow_exponent_eq_of_unit_mul hϖ₀ hϖ (hu₀'.symm.trans hx)

/-- Every unit `x : Fˣ` factors as `u · ϖ ^ (dvrValuation 𝒪 x)` for some integral unit `u : 𝒪ˣ`. -/
theorem exists_unit_mul_zpow_dvrValuation {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (x : Fˣ) :
    ∃ u : 𝒪ˣ, (x : F) = algebraMap 𝒪 F u * (uniformizerUnit F hϖ : F) ^ dvrValuation 𝒪 x := by
  obtain ⟨m, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ x.ne_zero
  have hu' : (x : F) = algebraMap 𝒪 F u * (uniformizerUnit F hϖ : F) ^ m := by
    simpa [Units.smul_def, Algebra.smul_def, val_uniformizerUnit] using hu
  have hm := eq_dvrValuation_of_eq_unit_mul_zpow hϖ hu'
  exact ⟨u, hm ▸ hu'⟩

@[scoped simp]
theorem dvrValuation_one (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] :
    dvrValuation 𝒪 (1 : Fˣ) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  exact eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := 1) (by simp)

/-- Additivity of `dvrValuation` on products in `Fˣ`. -/
theorem dvrValuation_mul (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x y : Fˣ) :
    dvrValuation 𝒪 (x * y) = dvrValuation 𝒪 x + dvrValuation 𝒪 y := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨ux, hux⟩ := exists_unit_mul_zpow_dvrValuation hϖ x
  obtain ⟨uy, huy⟩ := exists_unit_mul_zpow_dvrValuation hϖ y
  refine eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := ux * uy) ?_
  rw [Units.val_mul, hux, huy, Units.val_mul, map_mul,
    zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ))]
  ring

@[scoped simp]
theorem dvrValuation_inv (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x : Fˣ) :
    dvrValuation 𝒪 x⁻¹ = -dvrValuation 𝒪 x := by
  have h := dvrValuation_mul 𝒪 x x⁻¹
  rw [mul_inv_cancel, dvrValuation_one] at h
  omega

/-- Valuation of an integer power in `Fˣ`. -/
theorem dvrValuation_zpow (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x : Fˣ) (m : ℤ) :
    dvrValuation 𝒪 (x ^ m) = m * dvrValuation 𝒪 x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨u, hu⟩ := exists_unit_mul_zpow_dvrValuation hϖ x
  refine eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := u ^ m) ?_
  have hunit : (x : F) ^ m =
      (algebraMap 𝒪 F u) ^ m * ((uniformizerUnit F hϖ : F) ^ dvrValuation 𝒪 x) ^ m := by
    conv_lhs => rw [hu]
    exact mul_zpow (algebraMap 𝒪 F u) ((uniformizerUnit F hϖ : F) ^ dvrValuation 𝒪 x) m
  rw [Units.val_zpow_eq_zpow_val, hunit, map_unit_zpow, ← zpow_mul, mul_comm (dvrValuation 𝒪 x) m]

@[scoped simp]
theorem dvrValuation_uniformizerUnit {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    dvrValuation 𝒪 (uniformizerUnit F hϖ) = 1 :=
  eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := 1) (by simp)

/-- Valuation of a finite product of units in `Fˣ`. -/
theorem dvrValuation_prod (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {F : Type*} [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ι : Type*} (s : Finset ι) (f : ι → Fˣ) :
    dvrValuation 𝒪 (∏ i ∈ s, f i) = ∑ i ∈ s, dvrValuation 𝒪 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, dvrValuation_mul, ih]

/-- A unit in `Fˣ` has valuation `0` if and only if it is the image of a unit in `𝒪ˣ`. -/
theorem dvrValuation_eq_zero_iff {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x : Fˣ) :
    dvrValuation 𝒪 x = 0 ↔ ∃ u : 𝒪ˣ, algebraMap 𝒪 F u = (x : F) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  constructor
  · intro h0
    obtain ⟨u, hu⟩ := exists_unit_mul_zpow_dvrValuation hϖ x
    refine ⟨u, ?_⟩
    simpa [h0] using hu.symm
  · rintro ⟨u, hu⟩
    exact eq_dvrValuation_of_eq_unit_mul_zpow hϖ (u := u) (m := 0) (by simpa using hu.symm)

/-- A unit in `Fˣ` has nonnegative valuation if and only if its value in `F` lies in the image of
`𝒪`. -/
theorem nonneg_dvrValuation_iff_mem_range {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] (x : Fˣ) :
    0 ≤ dvrValuation 𝒪 x ↔ (x : F) ∈ Set.range (algebraMap 𝒪 F) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  constructor
  · intro hnonneg
    obtain ⟨u, hu⟩ := exists_unit_mul_zpow_dvrValuation hϖ x
    set k : ℕ := (dvrValuation 𝒪 x).toNat
    have hk : (k : ℤ) = dvrValuation 𝒪 x := Int.toNat_of_nonneg hnonneg
    refine ⟨(u : 𝒪) * ϖ ^ k, ?_⟩
    rw [hu, ← hk, zpow_natCast, val_uniformizerUnit, map_mul, map_pow]
  · rintro ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by
      intro h0
      apply x.ne_zero
      rw [← ha, h0, map_zero]
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_ne hϖ
    have hx : (x : F) = algebraMap 𝒪 F u * (uniformizerUnit F hϖ : F) ^ (k : ℤ) := by
      rw [← ha, map_mul, map_pow, zpow_natCast, val_uniformizerUnit]
    rw [eq_dvrValuation_of_eq_unit_mul_zpow hϖ hx]
    exact Int.natCast_nonneg k

end Valuation

/-! ### 2. Standard Subgroups, Uniformizer Diagonals, and Congruence Stabilization -/

section Subgroups

/-- Maximal compact subgroup `K_n = GL_n(𝒪)` inside `GL_n(F)` defined as the range of entrywise
base change from `GL (Fin n) 𝒪`. -/
def integralGL (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ) :
    Subgroup (GL (Fin n) F) :=
  (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F)).range

/-- Standard upper-triangular Borel subgroup `B_n(F)` inside `GL_n(F)`. -/
def borelGL (F : Type*) [CommRing F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  TauCeti.upperTriangularGroup (Fin n) F

/-- Standard upper-unitriangular unipotent radical `N_n(F)` inside `GL_n(F)`. -/
def unipotentGL (F : Type*) [CommRing F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  TauCeti.upperUnitriangularGroup (Fin n) F

/-- Integral unipotent subgroup `N_n(𝒪) = N_n(F) ∩ GL_n(𝒪)` viewed inside `unipotentGL F n`. -/
def integralUnipotentGL (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] (n : ℕ) :
    Subgroup (unipotentGL F n) :=
  (integralGL 𝒪 F n).subgroupOf (unipotentGL F n)

/-- Two-sided `GL_n(𝒪)`-double coset `K_n g K_n` inside `GL_n(F)`. -/
def glDoubleCoset (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] {n : ℕ}
    (g : GL (Fin n) F) : Set (GL (Fin n) F) :=
  DoubleCoset.doubleCoset g (integralGL 𝒪 F n : Set (GL (Fin n) F))
    (integralGL 𝒪 F n : Set (GL (Fin n) F))

@[scoped simp]
theorem mem_borelGL_iff {F : Type*} [CommRing F] {n : ℕ} {g : GL (Fin n) F} :
    g ∈ borelGL F n ↔ (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular :=
  TauCeti.UpperTriangularGroup.mem_iff

@[scoped simp]
theorem mem_unipotentGL_iff {F : Type*} [CommRing F] {n : ℕ} {g : GL (Fin n) F} :
    g ∈ unipotentGL F n ↔ (g : Matrix (Fin n) (Fin n) F).IsUpperUnitriangular :=
  TauCeti.UpperUnitriangularGroup.mem_iff

/-- Every upper-unitriangular matrix lies in the Borel subgroup. -/
theorem unipotentGL_le_borelGL (F : Type*) [CommRing F] (n : ℕ) :
    unipotentGL F n ≤ borelGL F n :=
  TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup

/-- Characterization of `integralGL 𝒪 F n` by integrality of matrix entries of `g` and `g⁻¹`. -/
theorem mem_integralGL_iff_entries_and_inv {𝒪 F : Type*} [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} {g : GL (Fin n) F} :
    g ∈ integralGL 𝒪 F n ↔
      (∃ A : Matrix (Fin n) (Fin n) 𝒪, A.map (algebraMap 𝒪 F) = (g : Matrix (Fin n) (Fin n) F)) ∧
      (∃ B : Matrix (Fin n) (Fin n) 𝒪,
        B.map (algebraMap 𝒪 F) = ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨(k : Matrix (Fin n) (Fin n) 𝒪), ?_⟩,
      ⟨((k⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪), ?_⟩⟩
    · ext i j
      rfl
    · rw [← map_inv]
      ext i j
      rfl
  · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    have hinj := IsFractionRing.injective 𝒪 F
    have hAB : A * B = 1 := by
      apply Matrix.map_injective (f := algebraMap 𝒪 F) hinj
      dsimp only
      rw [matrix_map_mul, hA, hB, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      ext i j
      simp [Matrix.one_apply]
    have hBA : B * A = 1 := by
      apply Matrix.map_injective (f := algebraMap 𝒪 F) hinj
      dsimp only
      rw [matrix_map_mul, hB, hA, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      ext i j
      simp [Matrix.one_apply]
    refine ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

/-- Every matrix in `GL_n(𝒪)` has determinant of valuation `0`. -/
theorem dvrValuation_det_eq_zero_of_mem_integralGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {n : ℕ} {k : GL (Fin n) F} (hk : k ∈ integralGL 𝒪 F n) :
    dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det k) = 0 := by
  obtain ⟨k₀, rfl⟩ := hk
  rw [dvrValuation_eq_zero_iff]
  refine ⟨Matrix.GeneralLinearGroup.det k₀, ?_⟩
  simp [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]

/-- Uniformizer coweight diagonal matrix `ϖ ^ μ = diag(ϖ ^ μ_0, ..., ϖ ^ μ_{n-1})` in `GL_n(F)`. -/
def uniformizerDiag {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) : GL (Fin n) F :=
  TauCeti.diagGL (fun i ↦ uniformizerUnit F hϖ ^ μ i)

/-- Definitional characterization of `uniformizerDiag` via `TauCeti.diagGL`. -/
theorem uniformizerDiag_def {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    uniformizerDiag F hϖ μ = TauCeti.diagGL (fun i ↦ uniformizerUnit F hϖ ^ μ i) :=
  rfl

@[scoped simp]
theorem uniformizerDiag_zero {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    uniformizerDiag F hϖ (0 : Fin n → ℤ) = 1 := by
  apply Units.ext
  ext i j
  simp [uniformizerDiag, Matrix.one_apply]

/-- Additivity of coweight exponents under multiplication of `uniformizerDiag`. -/
theorem uniformizerDiag_add {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ ν : Fin n → ℤ) :
    uniformizerDiag F hϖ (μ + ν) = uniformizerDiag F hϖ μ * uniformizerDiag F hϖ ν := by
  rw [uniformizerDiag, uniformizerDiag, uniformizerDiag, ← map_mul]
  congr 1
  funext i
  exact zpow_add (uniformizerUnit F hϖ) (μ i) (ν i)

/-- Inversion of `uniformizerDiag` negates the coweight exponent vector. -/
theorem uniformizerDiag_neg {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    (uniformizerDiag F hϖ μ)⁻¹ = uniformizerDiag F hϖ (-μ) := by
  apply mul_left_cancel (a := uniformizerDiag F hϖ μ)
  rw [mul_inv_cancel, ← uniformizerDiag_add, add_neg_cancel, uniformizerDiag_zero]

/-- Every uniformizer diagonal matrix belongs to the Borel subgroup. -/
theorem uniformizerDiag_mem_borelGL {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    uniformizerDiag F hϖ μ ∈ borelGL F n := by
  rw [mem_borelGL_iff]
  intro i j hij
  change j < i at hij
  have hne : i ≠ j := hij.ne'
  simp [uniformizerDiag, hne]

/-- Scalar uniformizer diagonals `ϖ ^ (m, ..., m)` commute with every element of `GL_n(F)`. -/
theorem uniformizerDiag_const_mul_comm {𝒪 : Type*} (F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℤ) (g : GL (Fin n) F) :
    uniformizerDiag F hϖ (fun _ ↦ m) * g = g * uniformizerDiag F hϖ (fun _ ↦ m) := by
  rw [uniformizerDiag, TauCeti.diagGL_const]
  exact Matrix.GeneralLinearGroup.scalar_commute (uniformizerUnit F hϖ ^ m) g

/-- Valuation of the determinant of `uniformizerDiag F hϖ μ` equals `∑ i, μ i`. -/
theorem dvrValuation_det_uniformizerDiag {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    dvrValuation 𝒪 (Matrix.GeneralLinearGroup.det (uniformizerDiag F hϖ μ)) = ∑ i, μ i := by
  have hdet : Matrix.GeneralLinearGroup.det (uniformizerDiag F hϖ μ) =
      ∏ i : Fin n, uniformizerUnit F hϖ ^ μ i := by
    apply Units.ext
    simp [uniformizerDiag]
  rw [hdet, dvrValuation_prod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]

/-- Borel coweight map `ω_B(b)_i = v_𝒪(b_{ii})` on the upper-triangular Borel subgroup. -/
def borelWeight (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (b : borelGL F n) : Fin n → ℤ :=
  fun i ↦ dvrValuation 𝒪
    (TauCeti.UpperTriangularGroup.diag (⟨b.1, b.2⟩ : TauCeti.upperTriangularGroup (Fin n) F) i)

@[scoped simp]
theorem borelWeight_one (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} :
    borelWeight 𝒪 F (1 : borelGL F n) = 0 := by
  funext i
  have h1 :
      TauCeti.UpperTriangularGroup.diag
        (1 : TauCeti.upperTriangularGroup (Fin n) F) i = (1 : Fˣ) := by
    apply Units.ext
    simp
  change dvrValuation 𝒪
    (TauCeti.UpperTriangularGroup.diag (1 : TauCeti.upperTriangularGroup (Fin n) F) i) = 0
  rw [h1, dvrValuation_one]

/-- Additivity of `borelWeight` under multiplication in `borelGL F n`. -/
theorem borelWeight_mul (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (b₁ b₂ : borelGL F n) :
    borelWeight 𝒪 F (b₁ * b₂) = borelWeight 𝒪 F b₁ + borelWeight 𝒪 F b₂ := by
  funext i
  let b₁' : TauCeti.upperTriangularGroup (Fin n) F := ⟨b₁.1, b₁.2⟩
  let b₂' : TauCeti.upperTriangularGroup (Fin n) F := ⟨b₂.1, b₂.2⟩
  have hmul :
      TauCeti.UpperTriangularGroup.diag (b₁' * b₂') i =
        TauCeti.UpperTriangularGroup.diag b₁' i * TauCeti.UpperTriangularGroup.diag b₂' i := by
    rw [map_mul]
    rfl
  change dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag (b₁' * b₂') i) =
    dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b₁' i) +
    dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b₂' i)
  rw [hmul, dvrValuation_mul]

@[scoped simp]
theorem borelWeight_inv (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (b : borelGL F n) :
    borelWeight 𝒪 F b⁻¹ = -borelWeight 𝒪 F b := by
  have h := borelWeight_mul 𝒪 F b b⁻¹
  rw [mul_inv_cancel, borelWeight_one] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
  omega

@[scoped simp]
theorem borelWeight_uniformizerDiag {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    borelWeight 𝒪 F ⟨uniformizerDiag F hϖ μ, uniformizerDiag_mem_borelGL F hϖ μ⟩ = μ := by
  funext i
  let bu : TauCeti.upperTriangularGroup (Fin n) F :=
    ⟨uniformizerDiag F hϖ μ, uniformizerDiag_mem_borelGL F hϖ μ⟩
  have hdiag : TauCeti.UpperTriangularGroup.diag bu i = uniformizerUnit F hϖ ^ μ i := by
    apply Units.ext
    simp [bu, uniformizerDiag]
  change dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag bu i) = μ i
  rw [hdiag, dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]

@[scoped simp]
theorem borelWeight_of_mem_unipotentGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n) :
    borelWeight 𝒪 F ⟨u, unipotentGL_le_borelGL F n hu⟩ = 0 := by
  funext i
  let bu : TauCeti.upperTriangularGroup (Fin n) F := ⟨u, unipotentGL_le_borelGL F n hu⟩
  have hu_diag : (u : Matrix (Fin n) (Fin n) F) i i = 1 :=
    ((Matrix.isUpperUnitriangular_def _).mp (mem_unipotentGL_iff.mp hu)).2 i
  have hdiag : TauCeti.UpperTriangularGroup.diag bu i = 1 := by
    apply Units.ext
    simpa [bu] using hu_diag
  change dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag bu i) = 0
  rw [hdiag, dvrValuation_one]

/-- Every element in `B_n(F) ∩ K_n` has diagonal entries in `𝒪ˣ` and hence Borel coweight `0`. -/
theorem borelWeight_eq_zero_of_mem_integralGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (b : borelGL F n) (hbK : (b : GL (Fin n) F) ∈ integralGL 𝒪 F n) :
    borelWeight 𝒪 F b = 0 := by
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := mem_integralGL_iff_entries_and_inv.mp hbK
  funext i
  let b' : TauCeti.upperTriangularGroup (Fin n) F := ⟨b.1, b.2⟩
  have hpos : 0 ≤ dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b' i) := by
    rw [nonneg_dvrValuation_iff_mem_range]
    refine ⟨A i i, ?_⟩
    have h1 := congrFun (congrFun hA i) i
    simpa [b'] using h1
  let b_inv' : TauCeti.upperTriangularGroup (Fin n) F := ⟨(b.1)⁻¹, (borelGL F n).inv_mem b.2⟩
  have hb_inv_eq : b_inv' = b'⁻¹ := rfl
  have hneg : 0 ≤ dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b_inv' i) := by
    rw [nonneg_dvrValuation_iff_mem_range]
    refine ⟨B i i, ?_⟩
    have h2 := congrFun (congrFun hB i) i
    simpa [b_inv'] using h2
  have hinv : dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b_inv' i) =
      -dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b' i) := by
    rw [hb_inv_eq, map_inv, Pi.inv_apply, dvrValuation_inv]
  rw [hinv] at hneg
  change dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b' i) = 0
  omega

/-- Principal congruence subgroup `K_n(ϖ^m)` of `GL_n(𝒪)` consisting of integral invertible
matrices congruent to `1` modulo `ϖ ^ m`. -/
def congruenceGL (𝒪 F : Type*) [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    (ϖ : 𝒪) (n m : ℕ) : Subgroup (GL (Fin n) F) where
  carrier :=
    {g | ∃ k : GL (Fin n) 𝒪,
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k = g ∧
      ∀ i j : Fin n,
        (k : Matrix (Fin n) (Fin n) 𝒪) i j - (1 : Matrix (Fin n) (Fin n) 𝒪) i j ∈
          Ideal.span {ϖ ^ m}}
  one_mem' := ⟨1, map_one _, fun _ _ ↦ by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨k₁, rfl, hk₁⟩ ⟨k₂, rfl, hk₂⟩
    refine ⟨k₁ * k₂, map_mul _ k₁ k₂, fun i j ↦ ?_⟩
    let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
    have hmat₁ : (k₁ : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      ext a b
      simpa [Matrix.map_apply, Matrix.one_apply] using Ideal.Quotient.eq.mpr (hk₁ a b)
    have hmat₂ : (k₂ : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      ext a b
      simpa [Matrix.map_apply, Matrix.one_apply] using Ideal.Quotient.eq.mpr (hk₂ a b)
    have hprod :
        ((k₁ * k₂ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      rw [Units.val_mul, matrix_map_mul, hmat₁, hmat₂, mul_one]
    have hij := congrFun (congrFun hprod i) j
    exact Ideal.Quotient.eq.mp (by simpa [Matrix.map_apply, Matrix.one_apply] using hij)
  inv_mem' := by
    rintro g ⟨k, rfl, hk⟩
    refine ⟨k⁻¹, map_inv _ k, fun i j ↦ ?_⟩
    let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
    have hmat : (k : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      ext a b
      simpa [Matrix.map_apply, Matrix.one_apply] using Ideal.Quotient.eq.mpr (hk a b)
    have hinv_prod :
        ((k⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) *
          (k : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
      rw [← matrix_map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      ext a b
      simp [Matrix.one_apply]
    rw [hmat, mul_one] at hinv_prod
    have hij := congrFun (congrFun hinv_prod i) j
    exact Ideal.Quotient.eq.mp (by simpa [Matrix.map_apply, Matrix.one_apply] using hij)

/-- Explicit membership criterion for `congruenceGL 𝒪 F ϖ n m`. -/
theorem mem_congruenceGL_iff {𝒪 F : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} {n m : ℕ} {g : GL (Fin n) F} :
    g ∈ congruenceGL 𝒪 F ϖ n m ↔
      ∃ k : GL (Fin n) 𝒪,
        Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k = g ∧
        ∀ i j : Fin n,
          (k : Matrix (Fin n) (Fin n) 𝒪) i j - (1 : Matrix (Fin n) (Fin n) 𝒪) i j ∈
            Ideal.span {ϖ ^ m} :=
  Iff.rfl

/-- At level `m = 0`, `K_n(ϖ^0)` equals the full compact subgroup `K_n = GL_n(𝒪)`. -/
theorem congruenceGL_zero {𝒪 F : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    (ϖ : 𝒪) (n : ℕ) :
    congruenceGL 𝒪 F ϖ n 0 = integralGL 𝒪 F n := by
  ext g
  constructor
  · rintro ⟨k, rfl, -⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl, fun _ _ ↦ by simp⟩

/-- Every congruence subgroup `K_n(ϖ^m)` is contained in `GL_n(𝒪)`. -/
theorem congruenceGL_le_integralGL {𝒪 F : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    (ϖ : 𝒪) (n m : ℕ) :
    congruenceGL 𝒪 F ϖ n m ≤ integralGL 𝒪 F n :=
  fun _ ⟨k, hk, _⟩ ↦ ⟨k, hk⟩

/-- Antitonicity of the congruence filtration `K_n(ϖ^m)` in the level `m`. -/
theorem congruenceGL_antitone {𝒪 F : Type*} [CommRing 𝒪] [Field F] [Algebra 𝒪 F]
    (ϖ : 𝒪) (n : ℕ) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    congruenceGL 𝒪 F ϖ n m₂ ≤ congruenceGL 𝒪 F ϖ n m₁ := by
  rintro g ⟨k, rfl, hk⟩
  refine ⟨k, rfl, fun i j ↦ ?_⟩
  exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ϖ hle) (hk i j)

/-- The quotient of `GL_n(𝒪)` by `K_n(ϖ^m)` is finite whenever the residue field is finite. -/
theorem finite_quotient_congruenceGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (n m : ℕ) :
    Finite (integralGL 𝒪 F n ⧸ (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)) := by
  have hpre : ∀ x : integralGL 𝒪 F n,
      ∃ k : GL (Fin n) 𝒪, Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k = x.1 :=
    fun x ↦ x.2
  let redMat : integralGL 𝒪 F n → (Fin n → Fin n → (𝒪 ⧸ Ideal.span {ϖ ^ m})) :=
    fun x i j ↦ Ideal.Quotient.mk (Ideal.span {ϖ ^ m})
      (((Classical.choose (hpre x) : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) i j)
  have hker : ∀ x y : integralGL 𝒪 F n, redMat x = redMat y →
      (QuotientGroup.mk x :
        integralGL 𝒪 F n ⧸ (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)) =
      QuotientGroup.mk y := by
    intro x y hxy
    rw [QuotientGroup.eq]
    let kx : GL (Fin n) 𝒪 := Classical.choose (hpre x)
    let ky : GL (Fin n) 𝒪 := Classical.choose (hpre y)
    have hkx : Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) kx = x.1 :=
      Classical.choose_spec (hpre x)
    have hky : Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) ky = y.1 :=
      Classical.choose_spec (hpre y)
    refine ⟨kx⁻¹ * ky, ?_, ?_⟩
    · rw [map_mul, map_inv, hkx, hky]
      rfl
    · intro i j
      let I : Ideal 𝒪 := Ideal.span {ϖ ^ m}
      have hmat_xy : (kx : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) =
          (ky : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) := by
        ext a b
        exact congrFun (congrFun hxy a) b
      have hkx_inv :
          ((kx⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) *
            (kx : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) = 1 := by
        rw [← matrix_map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        ext a b
        simp [Matrix.one_apply]
      have hprod :
          ((kx⁻¹ * ky : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪).map (Ideal.Quotient.mk I) =
            1 := by
        rw [Units.val_mul, matrix_map_mul, ← hmat_xy, hkx_inv]
      have hij := congrFun (congrFun hprod i) j
      exact Ideal.Quotient.eq.mp (by simpa [Matrix.map_apply, Matrix.one_apply] using hij)
  let desc :
      (integralGL 𝒪 F n ⧸ (congruenceGL 𝒪 F ϖ n m).subgroupOf (integralGL 𝒪 F n)) →
        (Fin n → Fin n → (𝒪 ⧸ Ideal.span {ϖ ^ m})) :=
    fun q ↦ redMat (Quotient.out q)
  have hinj : Function.Injective desc := by
    intro q₁ q₂ h
    have heq := hker (Quotient.out q₁) (Quotient.out q₂) h
    simpa using heq
  have hfin_cod : Finite (Fin n → Fin n → (𝒪 ⧸ Ideal.span {ϖ ^ m})) :=
    @Pi.finite _ _ _ fun _ ↦ @Pi.finite _ _ _ fun _ ↦ finite_quotient_span_pow hϖ m
  exact @Finite.of_injective _ _ hfin_cod desc hinj

/-- Clearing matrix denominators over `F = Frac(𝒪)` by a power of a uniformizer `ϖ`. -/
theorem exists_pow_uniformizer_smul_integral {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    ∃ (m : ℕ) (A : Matrix (Fin n) (Fin n) 𝒪),
      (algebraMap 𝒪 F (ϖ ^ m)) • M = A.map (algebraMap 𝒪 F) := by
  classical
  let expEntry : Fin n × Fin n → ℕ := fun p ↦
    if hp : M p.1 p.2 = 0 then 0
    else Int.toNat (-dvrValuation 𝒪 (Units.mk0 (M p.1 p.2) hp))
  let m : ℕ := Finset.univ.sup expEntry
  have hentry : ∀ i j : Fin n, ∃ a : 𝒪,
      algebraMap 𝒪 F a = algebraMap 𝒪 F (ϖ ^ m) * M i j := by
    intro i j
    by_cases hij : M i j = 0
    · exact ⟨0, by simp [hij]⟩
    · let uF : Fˣ := Units.mk0 (M i j) hij
      have hle : expEntry (i, j) ≤ m := Finset.le_sup (Finset.mem_univ (i, j))
      have hexp : -dvrValuation 𝒪 uF ≤ (m : ℤ) := by
        have h1 : -dvrValuation 𝒪 uF ≤ (expEntry (i, j) : ℤ) := by
          simp only [expEntry, hij, dite_false]
          dsimp only [uF]
          omega
        have hm_le : (expEntry (i, j) : ℤ) ≤ (m : ℤ) := Nat.cast_le.mpr hle
        omega
      let prodUnit : Fˣ := uniformizerUnit F hϖ ^ (m : ℤ) * uF
      have hval : 0 ≤ dvrValuation 𝒪 prodUnit := by
        rw [dvrValuation_mul, dvrValuation_zpow, dvrValuation_uniformizerUnit, mul_one]
        omega
      obtain ⟨a, ha⟩ := (nonneg_dvrValuation_iff_mem_range prodUnit).mp hval
      refine ⟨a, ?_⟩
      simpa [prodUnit, uF, val_uniformizerUnit] using ha
  refine ⟨m, Matrix.of fun i j ↦ Classical.choose (hentry i j), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply,
    Classical.choose_spec (hentry i j)]

/-- Congruence conjugation stabilization: for every `g : GL (Fin n) F` and level `r : ℕ`, there
exists `M : ℕ` such that `g⁻¹ K_n(ϖ^M) g ≤ K_n(ϖ^r)` and `g K_n(ϖ^M) g⁻¹ ≤ K_n(ϖ^r)`. -/
theorem exists_conj_congruenceGL_le {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {n : ℕ} (g : GL (Fin n) F) (r : ℕ) :
    ∃ M : ℕ,
      (∀ k ∈ congruenceGL 𝒪 F ϖ n M, g⁻¹ * k * g ∈ congruenceGL 𝒪 F ϖ n r) ∧
      (∀ k ∈ congruenceGL 𝒪 F ϖ n M, g * k * g⁻¹ ∈ congruenceGL 𝒪 F ϖ n r) := by
  obtain ⟨m₁, A₁, hA₁⟩ :=
    exists_pow_uniformizer_smul_integral hϖ (g : Matrix (Fin n) (Fin n) F)
  obtain ⟨m₂, A₂, hA₂⟩ :=
    exists_pow_uniformizer_smul_integral hϖ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  let m₀ : ℕ := max m₁ m₂
  let Gpos : Matrix (Fin n) (Fin n) 𝒪 := ϖ ^ (m₀ - m₁) • A₁
  let Ginv : Matrix (Fin n) (Fin n) 𝒪 := ϖ ^ (m₀ - m₂) • A₂
  have hGpos : (algebraMap 𝒪 F (ϖ ^ m₀)) • (g : Matrix (Fin n) (Fin n) F) =
      Gpos.map (algebraMap 𝒪 F) := by
    have hpow : ϖ ^ m₀ = ϖ ^ (m₀ - m₁) * ϖ ^ m₁ := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_left m₁ m₂)]
    ext i j
    have hij := congrFun (congrFun hA₁ i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij ⊢
    rw [hpow, map_mul, mul_assoc, hij]
    simp [Gpos, Matrix.smul_apply, smul_eq_mul]
  have hGinv : (algebraMap 𝒪 F (ϖ ^ m₀)) • ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      Ginv.map (algebraMap 𝒪 F) := by
    have hpow : ϖ ^ m₀ = ϖ ^ (m₀ - m₂) * ϖ ^ m₂ := by
      rw [← pow_add, Nat.sub_add_cancel (le_max_right m₁ m₂)]
    ext i j
    have hij := congrFun (congrFun hA₂ i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij ⊢
    rw [hpow, map_mul, mul_assoc, hij]
    simp [Ginv, Matrix.smul_apply, smul_eq_mul]
  have conj_helper :
      ∀ (h : GL (Fin n) F) (H₁ H₂ : Matrix (Fin n) (Fin n) 𝒪),
        (algebraMap 𝒪 F (ϖ ^ m₀)) • ((h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
          H₁.map (algebraMap 𝒪 F) →
        (algebraMap 𝒪 F (ϖ ^ m₀)) • (h : Matrix (Fin n) (Fin n) F) =
          H₂.map (algebraMap 𝒪 F) →
        ∀ k ∈ congruenceGL 𝒪 F ϖ n (r + 2 * m₀),
          h⁻¹ * k * h ∈ congruenceGL 𝒪 F ϖ n r := by
    intro h H₁ H₂ hH₁ hH₂ k hk
    obtain ⟨k₀, rfl, hk₀⟩ := hk
    have hentry : ∀ i j : Fin n, ∃ x : 𝒪,
        (k₀ : Matrix (Fin n) (Fin n) 𝒪) i j - (1 : Matrix (Fin n) (Fin n) 𝒪) i j =
          ϖ ^ (r + 2 * m₀) * x :=
      fun i j ↦ Ideal.mem_span_singleton.mp (hk₀ i j)
    let X : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j ↦ Classical.choose (hentry i j)
    have hX : (k₀ : Matrix (Fin n) (Fin n) 𝒪) = 1 + ϖ ^ (r + 2 * m₀) • X := by
      ext i j
      have hij := Classical.choose_spec (hentry i j)
      simp only [Matrix.add_apply, Matrix.smul_apply, X, Matrix.of_apply, smul_eq_mul]
      linear_combination hij
    have hk₀_inv : ∀ i j : Fin n,
        ((k₀⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) i j -
          (1 : Matrix (Fin n) (Fin n) 𝒪) i j ∈ Ideal.span {ϖ ^ (r + 2 * m₀)} := by
      have hk_inv_mem := (congruenceGL 𝒪 F ϖ n (r + 2 * m₀)).inv_mem ⟨k₀, rfl, hk₀⟩
      obtain ⟨k₁, hk₁_eq, hk₁_mod⟩ := hk_inv_mem
      have hinj_gl : k₁ = k₀⁻¹ := by
        apply Units.ext
        apply Matrix.map_injective (f := algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)
        have hm := congrArg Units.val hk₁_eq
        simpa [← map_inv] using hm
      subst hinj_gl
      exact hk₁_mod
    have hentryY : ∀ i j : Fin n, ∃ y : 𝒪,
        ((k₀⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) i j -
          (1 : Matrix (Fin n) (Fin n) 𝒪) i j = ϖ ^ (r + 2 * m₀) * y :=
      fun i j ↦ Ideal.mem_span_singleton.mp (hk₀_inv i j)
    let Y : Matrix (Fin n) (Fin n) 𝒪 := Matrix.of fun i j ↦ Classical.choose (hentryY i j)
    have hY : ((k₀⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) =
        1 + ϖ ^ (r + 2 * m₀) • Y := by
      ext i j
      have hij := Classical.choose_spec (hentryY i j)
      simp only [Matrix.add_apply, Matrix.smul_apply, Y, Matrix.of_apply, smul_eq_mul]
      linear_combination hij
    let A_conj : Matrix (Fin n) (Fin n) 𝒪 := 1 + ϖ ^ r • (H₁ * X * H₂)
    let B_conj : Matrix (Fin n) (Fin n) 𝒪 := 1 + ϖ ^ r • (H₁ * Y * H₂)
    have hmap_eq : ∀ (Z k_mat : Matrix (Fin n) (Fin n) 𝒪),
        k_mat = 1 + ϖ ^ (r + 2 * m₀) • Z →
        (1 + ϖ ^ r • (H₁ * Z * H₂)).map (algebraMap 𝒪 F) =
          ((h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * k_mat.map (algebraMap 𝒪 F) *
            (h : Matrix (Fin n) (Fin n) F) := by
      intro Z k_mat hk_mat
      have hpow : ϖ ^ (r + 2 * m₀) = ϖ ^ r * (ϖ ^ m₀ * ϖ ^ m₀) := by
        ring
      have hmap_k : k_mat.map (algebraMap 𝒪 F) =
          1 + algebraMap 𝒪 F (ϖ ^ r) •
            ((algebraMap 𝒪 F (ϖ ^ m₀) * algebraMap 𝒪 F (ϖ ^ m₀)) • Z.map (algebraMap 𝒪 F)) := by
        rw [hk_mat]
        ext i j
        simp [hpow, Matrix.one_apply, mul_assoc]
      rw [hmap_k]
      have hdist :
          ((h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
            (1 + algebraMap 𝒪 F (ϖ ^ r) •
              ((algebraMap 𝒪 F (ϖ ^ m₀) * algebraMap 𝒪 F (ϖ ^ m₀)) •
                Z.map (algebraMap 𝒪 F))) *
            (h : Matrix (Fin n) (Fin n) F) =
          1 + algebraMap 𝒪 F (ϖ ^ r) •
            (((algebraMap 𝒪 F (ϖ ^ m₀)) • ((h⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) *
              Z.map (algebraMap 𝒪 F) *
              ((algebraMap 𝒪 F (ϖ ^ m₀)) • (h : Matrix (Fin n) (Fin n) F))) := by
        rw [mul_add, mul_one, add_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        congr 1
        ext i j
        simp only [Matrix.smul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hdist, hH₁, hH₂]
      have hmprod : (H₁ * Z * H₂).map (algebraMap 𝒪 F) =
          H₁.map (algebraMap 𝒪 F) * Z.map (algebraMap 𝒪 F) * H₂.map (algebraMap 𝒪 F) := by
        rw [matrix_map_mul, matrix_map_mul]
      ext i j
      have hij := congrFun (congrFun hmprod i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        smul_eq_mul, map_add, map_mul, map_pow] at hij ⊢
      rw [hij]
      by_cases hij_eq : i = j
      · subst hij_eq
        simp
      · simp [hij_eq]
    have hA_map : A_conj.map (algebraMap 𝒪 F) =
        ((h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀ * h : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) :=
      hmap_eq X (k₀ : Matrix (Fin n) (Fin n) 𝒪) hX
    have hB_map : B_conj.map (algebraMap 𝒪 F) =
        (((h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀ * h)⁻¹ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F) := by
      have hinv_conj : (h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀ * h)⁻¹ =
          h⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀⁻¹ * h := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, ← map_inv]
        simp [mul_assoc]
      rw [hinv_conj]
      exact hmap_eq Y ((k₀⁻¹ : GL (Fin n) 𝒪) : Matrix (Fin n) (Fin n) 𝒪) hY
    have hinj := IsFractionRing.injective 𝒪 F
    have hAB : A_conj * B_conj = 1 := by
      apply Matrix.map_injective (f := algebraMap 𝒪 F) hinj
      dsimp only
      rw [matrix_map_mul, hA_map, hB_map, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      ext i j
      simp [Matrix.one_apply]
    have hBA : B_conj * A_conj = 1 := by
      apply Matrix.map_injective (f := algebraMap 𝒪 F) hinj
      dsimp only
      rw [matrix_map_mul, hB_map, hA_map, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      ext i j
      simp [Matrix.one_apply]
    refine ⟨⟨A_conj, B_conj, hAB, hBA⟩, Units.ext hA_map, fun i j ↦ ?_⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨(H₁ * X * H₂) i j, ?_⟩
    simp [A_conj]
  refine ⟨r + 2 * m₀, conj_helper g Ginv Gpos hGinv hGpos, ?_⟩
  intro k hk
  simpa using conj_helper g⁻¹ Gpos Ginv (by simpa using hGpos) hGinv k hk

/-- Every double coset `K_n g K_n` in `GL_n(F)` is a finite union of left `K_n`-cosets. -/
theorem finite_leftCosets_of_doubleCoset {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} (g : GL (Fin n) F) :
    Set.Finite
      {q : GL (Fin n) F ⧸ integralGL 𝒪 F n |
        ∃ x : GL (Fin n) F, QuotientGroup.mk x = q ∧ x ∈ glDoubleCoset 𝒪 F g} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨M, hM, -⟩ := exists_conj_congruenceGL_le hϖ g 0
  let H_sub := (congruenceGL 𝒪 F ϖ n M).subgroupOf (integralGL 𝒪 F n)
  have hfin_Q : Finite (integralGL 𝒪 F n ⧸ H_sub) := finite_quotient_congruenceGL hϖ n M
  let φ : (integralGL 𝒪 F n ⧸ H_sub) → (GL (Fin n) F ⧸ integralGL 𝒪 F n) :=
    Quotient.lift (fun k : integralGL 𝒪 F n ↦ QuotientGroup.mk (k.1 * g))
      (fun k₁ k₂ hrel ↦ by
        rw [QuotientGroup.eq]
        have hk12_sub : k₁⁻¹ * k₂ ∈ H_sub := QuotientGroup.leftRel_apply.mp hrel
        have hk12 : k₁.1⁻¹ * k₂.1 ∈ congruenceGL 𝒪 F ϖ n M := hk12_sub
        have hconj := hM (k₁.1⁻¹ * k₂.1) hk12
        rw [congruenceGL_zero ϖ n] at hconj
        have heq : (k₁.1 * g)⁻¹ * (k₂.1 * g) = g⁻¹ * (k₁.1⁻¹ * k₂.1) * g := by
          simp [mul_assoc]
        rw [heq]
        exact hconj)
  have hfin_range : Set.Finite (Set.range φ) := @Set.finite_range _ _ φ hfin_Q
  refine hfin_range.subset ?_
  rintro q ⟨x, rfl, hx⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  refine ⟨QuotientGroup.mk ⟨k₁, hk₁⟩, ?_⟩
  change QuotientGroup.mk (k₁ * g) = QuotientGroup.mk (k₁ * g * k₂)
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using hk₂

end Subgroups

/-! ### 3. All-Rank Iwasawa Decomposition and Unipotent Fiber Bijection -/

section Iwasawa

private def liftBlockGL {R : Type*} [CommRing R] {n : ℕ} (k : GL (Fin n) R) :
    GL (Fin (n + 1)) R where
  val := Matrix.of (Fin.lastCases (Pi.single (Fin.last n) 1)
    fun i ↦ Fin.lastCases 0 (fun j ↦ (k : Matrix (Fin n) (Fin n) R) i j))
  inv := Matrix.of (Fin.lastCases (Pi.single (Fin.last n) 1)
    fun i ↦ Fin.lastCases 0 (fun j ↦ ((k⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j))
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · simp [(Fin.castSucc_lt_last _).ne']
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [(Fin.castSucc_lt_last _).ne]
      · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero,
          Matrix.one_apply, Fin.castSucc_inj]
        have hij := congrFun (congrFun (Units.mul_inv k) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp
      · simp [(Fin.castSucc_lt_last _).ne']
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [(Fin.castSucc_lt_last _).ne]
      · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero,
          Matrix.one_apply, Fin.castSucc_inj]
        have hij := congrFun (congrFun (Units.inv_mul k) i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply] using hij

private theorem map_liftBlockGL {𝒪 F : Type*} [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {n : ℕ} (k : GL (Fin n) 𝒪) :
    Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) (liftBlockGL k) =
      liftBlockGL (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k) := by
  apply Units.ext
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [liftBlockGL]
    · simp [liftBlockGL]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [liftBlockGL]
    · simp [liftBlockGL]

/-- All-rank Iwasawa decomposition `GL_n(F) = B_n(F) · GL_n(𝒪)` over the fraction field `F` of a
discrete valuation ring `𝒪`. -/
theorem exists_borel_mul_integralGL {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] :
    ∀ {n : ℕ} (g : GL (Fin n) F),
      ∃ b ∈ borelGL F n, ∃ k ∈ integralGL 𝒪 F n, g = b * k
  | 0, g => by
    refine ⟨1, (borelGL F 0).one_mem, 1, (integralGL 𝒪 F 0).one_mem, ?_⟩
    exact Subsingleton.elim g (1 * 1)
  | n + 1, g => by
    classical
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
    obtain ⟨m, A, hA⟩ :=
      exists_pow_uniformizer_smul_integral hϖ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    have hϖF : algebraMap 𝒪 F (ϖ ^ m) ≠ 0 :=
      (map_ne_zero_iff (algebraMap 𝒪 F) (IsFractionRing.injective 𝒪 F)).mpr
        (pow_ne_zero m hϖ.ne_zero)
    have hAdet : A.det ≠ 0 := by
      intro h0
      have hdetA : (A.map (algebraMap 𝒪 F)).det = algebraMap 𝒪 F A.det :=
        (RingHom.map_det (algebraMap 𝒪 F) A).symm
      rw [h0, map_zero, ← hA, Matrix.det_smul, Fintype.card_fin] at hdetA
      exact mul_ne_zero (pow_ne_zero (n + 1) hϖF)
        (Matrix.GeneralLinearGroup.det g).ne_zero hdetA
    have hrow_ne : ∃ j : Fin (n + 1), A (Fin.last n) j ≠ 0 := by
      by_contra! hall
      exact hAdet (Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) hall)
    let S_nz : Finset (Fin (n + 1)) :=
      Finset.univ.filter (fun j ↦ A (Fin.last n) j ≠ 0)
    have hS_ne : S_nz.Nonempty := by
      obtain ⟨j, hj⟩ := hrow_ne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀S, hj₀_min⟩ :=
      Finset.exists_min_image S_nz
        (fun j ↦ (IsDiscreteValuationRing.addVal 𝒪 (A (Fin.last n) j)).toNat) hS_ne
    have hj₀_ne : A (Fin.last n) j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hdvd : ∀ j : Fin (n + 1), A (Fin.last n) j₀ ∣ A (Fin.last n) j := by
      intro j
      by_cases hj : A (Fin.last n) j = 0
      · rw [hj]
        exact dvd_zero (A (Fin.last n) j₀)
      · have hjS : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hle_nat := hj₀_min j hjS
        have hv₀_ne : IsDiscreteValuationRing.addVal 𝒪 (A (Fin.last n) j₀) ≠ ⊤ :=
          (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hj₀_ne
        have hv_ne : IsDiscreteValuationRing.addVal 𝒪 (A (Fin.last n) j) ≠ ⊤ :=
          (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hj
        rw [← IsDiscreteValuationRing.addVal_le_iff_dvd]
        rw [← ENat.natCast_toNat hv₀_ne, ← ENat.natCast_toNat hv_ne]
        exact Nat.cast_le.mpr hle_nat
    let s : Fin (n + 1) → 𝒪 := fun j ↦
      if j = j₀ then 1 else Classical.choose (hdvd j)
    have hs_mul : ∀ j : Fin (n + 1), A (Fin.last n) j = A (Fin.last n) j₀ * s j := by
      intro j
      by_cases hj : j = j₀
      · subst hj
        simp [s]
      · simp only [s, hj, ite_false]
        exact Classical.choose_spec (hdvd j)
    let V_mat : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪 :=
      Matrix.of (Fin.lastCases s fun i ↦ Pi.single (j₀.succAbove i) 1)
    have hV_cast : ∀ i : Fin n, V_mat i.castSucc = Pi.single (j₀.succAbove i) 1 :=
      fun i ↦ funext fun _ ↦ by simp [V_mat]
    have hV_last : ∀ b : Fin (n + 1), V_mat (Fin.last n) b = s b :=
      fun b ↦ by simp [V_mat]
    have hV_det : IsUnit V_mat.det := by
      have hne : ∀ i : Fin n, (j₀ = j₀.succAbove i) = False :=
        fun i ↦ eq_false (Fin.succAbove_ne j₀ i).symm
      have hsub : V_mat.submatrix Fin.castSucc j₀.succAbove = 1 := by
        ext a b
        simp [hV_cast, Pi.single_apply, Matrix.one_apply, eq_comm]
      rw [Matrix.det_succ_column V_mat j₀, Fin.sum_univ_castSucc]
      simp only [hV_cast, Pi.single_apply, hne, ite_false, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, hV_last, s, ite_true, Fin.succAbove_last, hsub,
        Matrix.det_one, mul_one]
      exact IsUnit.pow (Fin.last n + j₀.val) isUnit_one.neg
    let V_gl : GL (Fin (n + 1)) 𝒪 := Matrix.nonsingInvUnit V_mat hV_det
    let V_F : GL (Fin (n + 1)) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) V_gl
    let g₁ : GL (Fin (n + 1)) F := g * V_F⁻¹
    have hg₁_last :
        ∀ j : Fin n, (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) j.castSucc = 0 := by
      intro j
      let V_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪 :=
        ((V_gl⁻¹ : GL (Fin (n + 1)) 𝒪) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝒪)
      have hAV : (A * V_inv) (Fin.last n) j.castSucc = 0 := by
        have hmul_inv : (V_mat * V_inv) (Fin.last n) j.castSucc = 0 := by
          have h1 : V_mat * V_inv = 1 := Units.mul_inv V_gl
          rw [h1]
          simp [(Fin.castSucc_lt_last j).ne']
        rw [Matrix.mul_apply] at hmul_inv ⊢
        have hterm : ∀ c : Fin (n + 1),
            A (Fin.last n) c * V_inv c j.castSucc =
              A (Fin.last n) j₀ * (V_mat (Fin.last n) c * V_inv c j.castSucc) := by
          intro c
          rw [hs_mul c, hV_last c, mul_assoc]
        simp_rw [hterm, ← Finset.mul_sum, hmul_inv, mul_zero]
      have hmap_AV :
          ((algebraMap 𝒪 F (ϖ ^ m)) • (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F))
            (Fin.last n) j.castSucc = 0 := by
        have hm_eq : (algebraMap 𝒪 F (ϖ ^ m)) • (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
            (A * V_inv).map (algebraMap 𝒪 F) := by
          have hm1 : (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
              (g : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * V_inv.map (algebraMap 𝒪 F) := by
            simp only [g₁, V_F, V_inv, Units.val_mul, ← map_inv]
            rfl
          rw [hm1, ← smul_mul_assoc, hA, matrix_map_mul]
        rw [hm_eq, Matrix.map_apply, hAV, map_zero]
      simp only [Matrix.smul_apply, smul_eq_mul] at hmap_AV
      exact (mul_eq_zero.mp hmap_AV).resolve_left hϖF
    let g_tl_mat : Matrix (Fin n) (Fin n) F :=
      (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F).submatrix Fin.castSucc Fin.castSucc
    have hg_tl_det : IsUnit g_tl_mat.det := by
      have hdet_g₁ : (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F).det ≠ 0 :=
        (Matrix.GeneralLinearGroup.det g₁).ne_zero
      rw [Matrix.det_succ_row (g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n),
        Fin.sum_univ_castSucc] at hdet_g₁
      simp only [hg₁_last, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
        Fin.succAbove_last] at hdet_g₁
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet_g₁)
    let g_tl : GL (Fin n) F := Matrix.nonsingInvUnit g_tl_mat hg_tl_det
    obtain ⟨b', hb', k', hk', hbk'⟩ := exists_borel_mul_integralGL (𝒪 := 𝒪) g_tl
    obtain ⟨k₀', rfl⟩ := hk'
    let k_lift_O : GL (Fin (n + 1)) 𝒪 := liftBlockGL k₀'
    let k_lift_F : GL (Fin (n + 1)) F :=
      Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k_lift_O
    let b : GL (Fin (n + 1)) F := g₁ * k_lift_F⁻¹
    have hb_borel : b ∈ borelGL F (n + 1) := by
      rw [mem_borelGL_iff]
      intro i j hij
      change j < i at hij
      have hkl : k_lift_F = liftBlockGL (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀') :=
        map_liftBlockGL k₀'
      let kF' : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀'
      have hkl_inv :
          ((k_lift_F⁻¹ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
            (liftBlockGL kF').inv := by
        rw [hkl]
        rfl
      change ((g₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) F) *
        ((k_lift_F⁻¹ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) i j = 0
      rw [hkl_inv, Matrix.mul_apply, Fin.sum_univ_castSucc]
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij
          exact False.elim (lt_irrefl _ hij)
        · intro _
          simp [hg₁_last, liftBlockGL]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hij
          exact False.elim ((Fin.castSucc_lt_last i').not_gt hij)
        · intro hij
          have hij' : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hij
          have hprod_tl :
              (g_tl_mat * ((kF'⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) i' j' =
                (b' : Matrix (Fin n) (Fin n) F) i' j' := by
            have hb'_eq : g_tl * kF'⁻¹ = b' := by
              change g_tl * (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) k₀')⁻¹ = b'
              rw [hbk', mul_assoc, mul_inv_cancel, mul_one]
            have hb'_mat :
                ((g_tl * kF'⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
                  (b' : Matrix (Fin n) (Fin n) F) :=
              congrArg Units.val hb'_eq
            rw [Units.val_mul] at hb'_mat
            exact congrFun (congrFun hb'_mat i') j'
          simp only [liftBlockGL, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
            Pi.single_apply, (Fin.castSucc_lt_last j').ne, ite_false, mul_zero, add_zero]
          have hb'_zero : (b' : Matrix (Fin n) (Fin n) F) i' j' = 0 :=
            (mem_borelGL_iff.mp hb') hij'
          rw [← hb'_zero, ← hprod_tl, Matrix.mul_apply]
          rfl
    refine ⟨b, hb_borel, k_lift_F * V_F,
      (integralGL 𝒪 F (n + 1)).mul_mem ⟨k_lift_O, rfl⟩ ⟨V_gl, rfl⟩, ?_⟩
    simp [b, g₁, mul_assoc]

/-- Canonical Iwasawa coweight `ω : GL_n(F) ⧸ GL_n(𝒪) → (Fin n → ℤ)` on left `K_n`-cosets. -/
def iwasawaWeight (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) : Fin n → ℤ :=
  let h := exists_borel_mul_integralGL (𝒪 := 𝒪) (Quotient.out q)
  borelWeight 𝒪 F ⟨Classical.choose h, (Classical.choose_spec h).1⟩

/-- On the left coset of an upper-triangular matrix `b ∈ B_n(F)`, `iwasawaWeight` equals
`borelWeight 𝒪 F b`. -/
theorem iwasawaWeight_mk_of_mem_borel {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {b : GL (Fin n) F} (hb : b ∈ borelGL F n) :
    iwasawaWeight 𝒪 F (QuotientGroup.mk b : GL (Fin n) F ⧸ integralGL 𝒪 F n) =
      borelWeight 𝒪 F ⟨b, hb⟩ := by
  let q : GL (Fin n) F ⧸ integralGL 𝒪 F n := QuotientGroup.mk b
  let h := exists_borel_mul_integralGL (𝒪 := 𝒪) (Quotient.out q)
  let b₀ : GL (Fin n) F := Classical.choose h
  have hb₀ : b₀ ∈ borelGL F n := (Classical.choose_spec h).1
  obtain ⟨k₀, hk₀, hbk₀⟩ := (Classical.choose_spec h).2
  change Quotient.out q = b₀ * k₀ at hbk₀
  have hq : QuotientGroup.mk (Quotient.out q) = q := Quotient.out_eq q
  have hrel : (Quotient.out q)⁻¹ * b ∈ integralGL 𝒪 F n :=
    QuotientGroup.eq.mp hq
  have hb_diff : b₀⁻¹ * b ∈ integralGL 𝒪 F n := by
    have heq : b₀⁻¹ * b = k₀ * ((Quotient.out q)⁻¹ * b) := by
      rw [hbk₀, mul_inv_rev, mul_assoc k₀⁻¹ b₀⁻¹ b, ← mul_assoc k₀ k₀⁻¹, mul_inv_cancel, one_mul]
    rw [heq]
    exact (integralGL 𝒪 F n).mul_mem hk₀ hrel
  have hzero := borelWeight_eq_zero_of_mem_integralGL
    ((⟨b₀, hb₀⟩ : borelGL F n)⁻¹ * ⟨b, hb⟩) hb_diff
  rw [borelWeight_mul, borelWeight_inv] at hzero
  change borelWeight 𝒪 F ⟨b₀, hb₀⟩ = borelWeight 𝒪 F ⟨b, hb⟩
  funext i
  have hi := congrFun hzero i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
  omega

@[scoped simp]
theorem iwasawaWeight_one (𝒪 F : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ} :
    iwasawaWeight 𝒪 F (QuotientGroup.mk (1 : GL (Fin n) F)) = 0 := by
  rw [iwasawaWeight_mk_of_mem_borel (borelGL F n).one_mem]
  exact borelWeight_one 𝒪 F

/-- Left `B_n(F)`-equivariance of `iwasawaWeight`: `ω(b • q) = ω_B(b) + ω(q)`. -/
theorem iwasawaWeight_smul_of_mem_borel {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {b : GL (Fin n) F} (hb : b ∈ borelGL F n)
    (q : GL (Fin n) F ⧸ integralGL 𝒪 F n) :
    iwasawaWeight 𝒪 F (b • q) = borelWeight 𝒪 F ⟨b, hb⟩ + iwasawaWeight 𝒪 F q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨bx, hbx, kx, hkx, rfl⟩ := exists_borel_mul_integralGL (𝒪 := 𝒪) x
  have hmk₁ : (QuotientGroup.mk (bx * kx) : GL (Fin n) F ⧸ integralGL 𝒪 F n) =
      QuotientGroup.mk bx := by
    rw [QuotientGroup.eq]
    simpa using (integralGL 𝒪 F n).inv_mem hkx
  have hmk₂ : b • (QuotientGroup.mk bx : GL (Fin n) F ⧸ integralGL 𝒪 F n) =
      QuotientGroup.mk (b * bx) :=
    rfl
  rw [hmk₁, hmk₂, iwasawaWeight_mk_of_mem_borel ((borelGL F n).mul_mem hb hbx),
    iwasawaWeight_mk_of_mem_borel hbx]
  exact borelWeight_mul 𝒪 F ⟨b, hb⟩ ⟨bx, hbx⟩

/-- Coweight of a coset `ϖ ^ μ · u · K_n` (`u ∈ N_n(F)`) is `μ`. -/
theorem iwasawaWeight_uniformizerDiag_mul_unipotent {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) {u : GL (Fin n) F} (hu : u ∈ unipotentGL F n) :
    iwasawaWeight 𝒪 F (QuotientGroup.mk (uniformizerDiag F hϖ μ * u)) = μ := by
  have hb : uniformizerDiag F hϖ μ * u ∈ borelGL F n :=
    (borelGL F n).mul_mem (uniformizerDiag_mem_borelGL F hϖ μ) (unipotentGL_le_borelGL F n hu)
  rw [iwasawaWeight_mk_of_mem_borel hb]
  change borelWeight 𝒪 F (⟨uniformizerDiag F hϖ μ, uniformizerDiag_mem_borelGL F hϖ μ⟩ *
    ⟨u, unipotentGL_le_borelGL F n hu⟩) = μ
  rw [borelWeight_mul, borelWeight_uniformizerDiag hϖ μ,
    borelWeight_of_mem_unipotentGL hu, add_zero]

/-- Canonical bijection `N_n(F) ⧸ N_n(𝒪) ≃ {q ∈ GL_n(F) ⧸ GL_n(𝒪) // ω(q) = μ}` parametrizing the
Iwasawa fiber over every coweight `μ : Fin n → ℤ`. -/
def unipotentFiberEquiv {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F] {n : ℕ}
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (μ : Fin n → ℤ) :
    (unipotentGL F n ⧸ integralUnipotentGL 𝒪 F n) ≃
      {q : GL (Fin n) F ⧸ integralGL 𝒪 F n // iwasawaWeight 𝒪 F q = μ} := by
  refine Equiv.ofBijective
    (Quotient.lift
      (fun u : unipotentGL F n ↦
        ⟨QuotientGroup.mk (uniformizerDiag F hϖ μ * u.1),
          iwasawaWeight_uniformizerDiag_mul_unipotent hϖ μ u.2⟩)
      (fun u₁ u₂ hrel ↦ by
        apply Subtype.ext
        rw [QuotientGroup.eq]
        have hu12_sub : u₁⁻¹ * u₂ ∈ integralUnipotentGL 𝒪 F n :=
          QuotientGroup.leftRel_apply.mp hrel
        have hu12 : u₁.1⁻¹ * u₂.1 ∈ integralGL 𝒪 F n := hu12_sub
        have heq : (uniformizerDiag F hϖ μ * u₁.1)⁻¹ * (uniformizerDiag F hϖ μ * u₂.1) =
            u₁.1⁻¹ * u₂.1 := by
          simp [mul_assoc]
        rwa [heq]))
    ?_
  constructor
  · intro q₁ q₂ h
    obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    rw [QuotientGroup.eq]
    have hq := QuotientGroup.eq.mp (congrArg Subtype.val h)
    have heq : (uniformizerDiag F hϖ μ * u₁.1)⁻¹ * (uniformizerDiag F hϖ μ * u₂.1) =
        u₁.1⁻¹ * u₂.1 := by
      simp [mul_assoc]
    rw [heq] at hq
    exact hq
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb, k, hk, rfl⟩ := exists_borel_mul_integralGL (𝒪 := 𝒪) x
    have hmk : (QuotientGroup.mk (b * k) : GL (Fin n) F ⧸ integralGL 𝒪 F n) =
        QuotientGroup.mk b := by
      rw [QuotientGroup.eq]
      simpa using (integralGL 𝒪 F n).inv_mem hk
    rw [hmk, iwasawaWeight_mk_of_mem_borel hb] at hq
    let b_ut : TauCeti.upperTriangularGroup (Fin n) F := ⟨b, hb⟩
    have hunit : ∀ i : Fin n, ∃ t : 𝒪ˣ,
        ((TauCeti.UpperTriangularGroup.diag b_ut i : Fˣ) : F) =
          algebraMap 𝒪 F t * (uniformizerUnit F hϖ : F) ^ μ i := by
      intro i
      have hi : dvrValuation 𝒪 (TauCeti.UpperTriangularGroup.diag b_ut i) = μ i :=
        congrFun hq i
      obtain ⟨t, ht⟩ := exists_unit_mul_zpow_dvrValuation hϖ
        (TauCeti.UpperTriangularGroup.diag b_ut i)
      exact ⟨t, hi ▸ ht⟩
    let t : Fin n → 𝒪ˣ := fun i ↦ Classical.choose (hunit i)
    let d_O : GL (Fin n) 𝒪 := TauCeti.diagGL t
    let d_F : GL (Fin n) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) d_O
    have hd_eq : d_F = TauCeti.diagGL (fun i ↦ Units.map (algebraMap 𝒪 F).toMonoidHom (t i)) := by
      apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [d_F, d_O]
      · simp [d_F, d_O, hij]
    let w_ut : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨(uniformizerDiag F hϖ μ)⁻¹, (borelGL F n).inv_mem (uniformizerDiag_mem_borelGL F hϖ μ)⟩
    let wb_ut : TauCeti.upperTriangularGroup (Fin n) F := w_ut * b_ut
    let u_val : GL (Fin n) F := wb_ut.1 * d_F⁻¹
    have hu_unip : u_val ∈ unipotentGL F n := by
      change wb_ut.1 * d_F⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) F
      rw [hd_eq, TauCeti.UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff]
      funext i
      apply Units.ext
      have hwb : TauCeti.UpperTriangularGroup.diag wb_ut i =
          (uniformizerUnit F hϖ ^ μ i)⁻¹ * TauCeti.UpperTriangularGroup.diag b_ut i := by
        have hw : TauCeti.UpperTriangularGroup.diag w_ut i = (uniformizerUnit F hϖ ^ μ i)⁻¹ := by
          have hw0 :
              TauCeti.UpperTriangularGroup.diag
                (⟨uniformizerDiag F hϖ μ, uniformizerDiag_mem_borelGL F hϖ μ⟩ :
                  TauCeti.upperTriangularGroup (Fin n) F) i =
              uniformizerUnit F hϖ ^ μ i := by
            apply Units.ext
            simp [uniformizerDiag]
          have hinv_ut :
              w_ut =
                (⟨uniformizerDiag F hϖ μ, uniformizerDiag_mem_borelGL F hϖ μ⟩ :
                  TauCeti.upperTriangularGroup (Fin n) F)⁻¹ :=
            rfl
          rw [hinv_ut, map_inv, Pi.inv_apply, hw0]
        rw [map_mul, Pi.mul_apply, hw]
      rw [hwb, Units.val_mul, Classical.choose_spec (hunit i)]
      have hw_inv : (((uniformizerUnit F hϖ ^ μ i)⁻¹ : Fˣ) : F) =
          ((uniformizerUnit F hϖ : F) ^ μ i)⁻¹ := by
        simp [Units.val_zpow_eq_zpow_val]
      rw [hw_inv]
      have hw_ne : (uniformizerUnit F hϖ : F) ^ μ i ≠ 0 :=
        zpow_ne_zero (μ i) (Units.ne_zero (uniformizerUnit F hϖ))
      change ((uniformizerUnit F hϖ : F) ^ μ i)⁻¹ *
        (algebraMap 𝒪 F (t i) * (uniformizerUnit F hϖ : F) ^ μ i) = algebraMap 𝒪 F (t i)
      field_simp [hw_ne]
    refine ⟨QuotientGroup.mk ⟨u_val, hu_unip⟩, ?_⟩
    apply Subtype.ext
    change QuotientGroup.mk (uniformizerDiag F hϖ μ * u_val) = QuotientGroup.mk (b * k)
    rw [hmk, QuotientGroup.eq]
    have heq : (uniformizerDiag F hϖ μ * u_val)⁻¹ * b = d_F := by
      change (uniformizerDiag F hϖ μ * ((uniformizerDiag F hϖ μ)⁻¹ * b * d_F⁻¹))⁻¹ * b = d_F
      simp [mul_assoc]
    rw [heq]
    exact ⟨d_O, rfl⟩

/-- Concrete `p`-adic Iwasawa ground check at rank `n = 2`: for any prime `p`,
`residueCard ℤ_[p] = p` and the first miniscule coset in `GL_2(ℚ_[p]) ⧸ GL_2(ℤ_[p])` has coweight
`(1, 0) ≠ (0, 0)`. -/
theorem padicPrime_iwasawaWeight_ne_zero (p : ℕ) [Fact p.Prime] :
    residueCard ℤ_[p] = p ∧
      iwasawaWeight ℤ_[p] ℚ_[p]
        (QuotientGroup.mk
          (uniformizerDiag ℚ_[p] (PadicInt.irreducible_p (p := p))
            (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0))) ≠ 0 := by
  refine ⟨(Nat.card_congr (PadicInt.residueField (p := p)).toEquiv).trans (Nat.card_zmod p), ?_⟩
  let hϖ := PadicInt.irreducible_p (p := p)
  let ω₁ : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 1 else 0
  rw [iwasawaWeight_mk_of_mem_borel (uniformizerDiag_mem_borelGL ℚ_[p] hϖ ω₁),
    borelWeight_uniformizerDiag]
  intro h0
  have h1 := congrFun h0 0
  simp [ω₁] at h1

/-- Concrete `2`-adic rank-`2` Iwasawa ground check (`q = 2`). -/
theorem padicTwo_iwasawaWeight_ne_zero :
    residueCard ℤ_[2] = 2 ∧
      iwasawaWeight ℤ_[2] ℚ_[2]
        (QuotientGroup.mk
          (uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
            (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0))) ≠ 0 :=
  @padicPrime_iwasawaWeight_ne_zero 2 ⟨Nat.prime_two⟩

/-- Concrete `3`-adic rank-`2` Iwasawa ground check (`q = 3`). -/
theorem padicThree_iwasawaWeight_ne_zero :
    residueCard ℤ_[3] = 3 ∧
      iwasawaWeight ℤ_[3] ℚ_[3]
        (QuotientGroup.mk
          (uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
            (fun i : Fin 2 ↦ if i.val = 0 then 1 else 0))) ≠ 0 :=
  @padicPrime_iwasawaWeight_ne_zero 3 ⟨Nat.prime_three⟩

end Iwasawa

end SphericalHecke
