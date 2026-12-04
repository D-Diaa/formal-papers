module

public import PaperLib.NumberTheory.DiophantineApproximation.DyadicUnitEquation
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve

import PaperLib.NumberTheory.GaloisDeformation.EllipticConductorBound
import PaperLib.NumberTheory.GaloisDeformation.EllipticDyadicInertia
import PaperLib.NumberTheory.GaloisDeformation.EllipticTateInertia
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.Valuation
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.Multiquadratic.Three.Basic
import TauCeti.NumberTheory.Multiquadratic.Three.ClassNumber
import TauCeti.NumberTheory.Multiquadratic.Three.TwoRank
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# Elliptic Curve Two-Torsion Descent, Inertia Bounds, and Class-Field Ramification

Reusable elliptic-curve and class-field-theoretic prerequisites for residual Galois
representations and Fermat-type modularity arguments over number fields, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Short $2$-torsion Weierstrass models**:
   `PaperLib.NumberTheory.shortTwoTorsionModel K c d` ($Y^2 = X^3 + c X^2 + d X$) with its
   standard Weierstrass invariants (`shortTwoTorsionModel_c₄`, `shortTwoTorsionModel_Δ`,
   `shortTwoTorsionModel_j`) and the reduction
   `PaperLib.NumberTheory.exists_shortTwoTorsionModel_of_twoTorsion` from any elliptic curve over
   a field of characteristic $\neq 2$ possessing a $K$-rational $2$-torsion point.
2. **Diophantine $S$-unit descent**:
   `PaperLib.NumberTheory.exists_sUnit_mul_sq_of_shortTwoTorsionModel` and
   `PaperLib.NumberTheory.j_shortTwoTorsionModel_zero_valuation`, converting good reduction away
   from $S$ for a curve in short $2$-torsion form with $2$-torsion-free $S$-class group into an
   $S$-unit equation $\alpha + \beta = \gamma^2$ controlling dyadic valuations of $j$.
3. **Class-field total ramification criterion**:
   `PaperLib.NumberTheory.isTotallyRamified_of_pExtension_of_not_dvd_narrowClassNumber`, showing
   that any Galois $p$-extension of number fields unramified outside a single prime $\mathfrak{q}$
   is totally ramified at every prime above $\mathfrak{q}$ whenever $p \nmid h^+(K)$.
4. **Proved inertia and conductor bounds**:
   - `PaperLib.NumberTheory.silverman_algorithmicOggExponent_le` (via
     `PaperLib.NumberTheory.algorithmicOggExponent_le` from
     `GaloisDeformation.EllipticConductorBound`),
   - `PaperLib.NumberTheory.freitas_siksek_inertia_dvd_iff_potentialMultiplicative` (via
     `PaperLib.NumberTheory.inertia_dvd_iff_potentialMultiplicative` from
     `GaloisDeformation.EllipticTateInertia`),
   - `PaperLib.NumberTheory.freitas_siksek_three_dvd_inertia_iff` (via
     `PaperLib.NumberTheory.three_dvd_inertia_iff_of_dyadic` from
     `GaloisDeformation.EllipticDyadicInertia`).
5. **Base-case witness, sharpness counterexample, and corollaries**:
   - `PaperLib.NumberTheory.shortTwoTorsionModel_zero_neg_one_rat`,
   - `PaperLib.NumberTheory.quadraticSqrtThree_unramified_even_narrowClass`,
   - `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_mem`,
     `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_notMem`,
     `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_notMem_of_three_notMem`.

## Main definitions

- `PaperLib.NumberTheory.shortTwoTorsionModel`

## Main results

- `PaperLib.NumberTheory.shortTwoTorsionModel_def`, `PaperLib.NumberTheory.shortTwoTorsionModel_c₄`,
  `PaperLib.NumberTheory.shortTwoTorsionModel_Δ`, `PaperLib.NumberTheory.shortTwoTorsionModel_j`,
  `PaperLib.NumberTheory.exists_shortTwoTorsionModel_of_twoTorsion`
- `PaperLib.NumberTheory.exists_sUnit_mul_sq_of_shortTwoTorsionModel`,
  `PaperLib.NumberTheory.j_shortTwoTorsionModel_zero_valuation`
- `PaperLib.NumberTheory.isTotallyRamified_of_pExtension_of_not_dvd_narrowClassNumber`
- `PaperLib.NumberTheory.silverman_algorithmicOggExponent_le`,
  `PaperLib.NumberTheory.freitas_siksek_inertia_dvd_iff_potentialMultiplicative`,
  `PaperLib.NumberTheory.freitas_siksek_three_dvd_inertia_iff`
- `PaperLib.NumberTheory.shortTwoTorsionModel_zero_neg_one_rat`,
  `PaperLib.NumberTheory.quadraticSqrtThree_unramified_even_narrowClass`,
  `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_mem`,
  `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_notMem`,
  `PaperLib.NumberTheory.algorithmicOggExponent_le_of_two_notMem_of_three_notMem`

## References

- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) 88 (1968),
  no. 3, 492–517, §2, Theorem 2 and Corollary 3.
- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), no. 4, 259–331, §5.6.
- A. Kraus, *Sur le défaut de semi-stabilité des courbes elliptiques à réduction additive*,
  Manuscripta Math. 69 (1990), no. 4, 353–385.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer
  (1994), Theorems IV.10.4 and IV.11.1.
- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), no. 8, 1395–1415, Lemmas 3.4 and 3.6.
-/

public section

universe u

open scoped NumberField nonZeroDivisors

namespace PaperLib.NumberTheory

/-! ### Section 1: Short 2-Torsion Weierstrass Models and Invariants -/

section ShortTwoTorsion

open WeierstrassCurve

/-- Short Weierstrass model `Y² = X³ + c X² + d X` with `(0, 0)` as a `2`-torsion point. -/
def shortTwoTorsionModel (K : Type u) [CommRing K] (c d : K) : WeierstrassCurve K :=
  ⟨0, c, 0, d, 0⟩

/-- Unfolding formula for `PaperLib.NumberTheory.shortTwoTorsionModel`. -/
theorem shortTwoTorsionModel_def (K : Type u) [CommRing K] (c d : K) :
    shortTwoTorsionModel K c d = ⟨0, c, 0, d, 0⟩ := by
  rfl

@[simp]
theorem shortTwoTorsionModel_a₁ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).a₁ = 0 := by
  rw [shortTwoTorsionModel_def]

@[simp]
theorem shortTwoTorsionModel_a₂ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).a₂ = c := by
  rw [shortTwoTorsionModel_def]

@[simp]
theorem shortTwoTorsionModel_a₃ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).a₃ = 0 := by
  rw [shortTwoTorsionModel_def]

@[simp]
theorem shortTwoTorsionModel_a₄ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).a₄ = d := by
  rw [shortTwoTorsionModel_def]

@[simp]
theorem shortTwoTorsionModel_a₆ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).a₆ = 0 := by
  rw [shortTwoTorsionModel_def]

@[simp]
theorem shortTwoTorsionModel_b₂ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).b₂ = 4 * c := by
  simp [b₂]

@[simp]
theorem shortTwoTorsionModel_b₄ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).b₄ = 2 * d := by
  simp [b₄]

@[simp]
theorem shortTwoTorsionModel_b₆ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).b₆ = 0 := by
  simp [b₆]

@[simp]
theorem shortTwoTorsionModel_b₈ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).b₈ = -d ^ 2 := by
  simp [b₈]

@[simp]
theorem shortTwoTorsionModel_c₄ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).c₄ = 16 * (c ^ 2 - 3 * d) := by
  simp only [c₄, shortTwoTorsionModel_b₂, shortTwoTorsionModel_b₄]
  ring

@[simp]
theorem shortTwoTorsionModel_Δ (K : Type u) [CommRing K] (c d : K) :
    (shortTwoTorsionModel K c d).Δ = 16 * d ^ 2 * (c ^ 2 - 4 * d) := by
  simp only [Δ, shortTwoTorsionModel_b₂, shortTwoTorsionModel_b₄, shortTwoTorsionModel_b₆,
    shortTwoTorsionModel_b₈]
  ring

@[simp]
theorem shortTwoTorsionModel_j {K : Type u} [Field K] (c d : K)
    [h : (shortTwoTorsionModel K c d).IsElliptic] :
    (shortTwoTorsionModel K c d).j = 256 * (c ^ 2 - 3 * d) ^ 3 / (d ^ 2 * (c ^ 2 - 4 * d)) := by
  have hΔ : (shortTwoTorsionModel K c d).Δ ≠ 0 := h.isUnit.ne_zero
  rw [shortTwoTorsionModel_Δ] at hΔ
  have h16 : (16 : K) ≠ 0 := fun h0 ↦ hΔ (by rw [h0, zero_mul, zero_mul])
  have hd : d ≠ 0 := fun h0 ↦ hΔ (by rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hdisc : c ^ 2 - 4 * d ≠ 0 := fun h0 ↦ hΔ (by rw [h0, mul_zero])
  rw [j_eq, shortTwoTorsionModel_Δ, shortTwoTorsionModel_c₄]
  field_simp [h16, hd, hdisc]
  ring

/-- Any elliptic curve over a field of characteristic `≠ 2` admitting a nonzero `2`-torsion point
is isomorphic by a variable change to a short model `Y² = X³ + c X² + d X` with `d ≠ 0` and
`c² - 4d ≠ 0`. -/
theorem exists_shortTwoTorsionModel_of_twoTorsion
    {K : Type u} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (W : WeierstrassCurve K)
    [W.IsElliptic] (htor : ∃ P : W.toAffine.Point, P ≠ 0 ∧ (2 : ℤ) • P = 0) :
    ∃ (c d : K) (D : WeierstrassCurve.VariableChange K),
      D • W = shortTwoTorsionModel K c d ∧ d ≠ 0 ∧ c ^ 2 - 4 * d ≠ 0 := by
  obtain ⟨P, hP0, h2P⟩ := htor
  rcases P with _ | ⟨x₀, y₀, hns⟩
  · exact absurd rfl hP0
  have hsum : Affine.Point.some x₀ y₀ hns + Affine.Point.some x₀ y₀ hns = 0 := by
    rwa [← two_zsmul]
  have hy : y₀ = W.toAffine.negY x₀ y₀ := by
    by_contra hne
    rw [Affine.Point.add_self_of_Y_ne hne] at hsum
    exact Affine.Point.some_ne_zero _ hsum
  have h2y : 2 * y₀ + W.a₁ * x₀ + W.a₃ = 0 := by
    rw [Affine.negY] at hy
    linear_combination hy
  have heq :
      y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ =
        x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆ :=
    (Affine.equation_iff ..).mp hns.1
  let D : VariableChange K := ⟨1, x₀, -W.a₁ / 2, y₀⟩
  let c : K := (D • W).a₂
  let d : K := (D • W).a₄
  have ha1 : (D • W).a₁ = 0 := by
    rw [variableChange_a₁]
    simp [D]
    field_simp [h2]
    ring
  have ha3 : (D • W).a₃ = 0 := by
    rw [variableChange_a₃]
    simp [D]
    linear_combination h2y
  have ha6 : (D • W).a₆ = 0 := by
    rw [variableChange_a₆]
    simp [D]
    linear_combination -heq
  have hDW : D • W = shortTwoTorsionModel K c d := by
    rw [shortTwoTorsionModel_def]
    ext
    · exact ha1
    · rfl
    · exact ha3
    · rfl
    · exact ha6
  have hEll : (shortTwoTorsionModel K c d).IsElliptic := by
    rw [← hDW]
    infer_instance
  have hΔ : (shortTwoTorsionModel K c d).Δ ≠ 0 := hEll.isUnit.ne_zero
  rw [shortTwoTorsionModel_Δ] at hΔ
  refine ⟨c, d, D, hDW, ?_, ?_⟩
  · intro hd
    apply hΔ
    rw [hd, zero_pow two_ne_zero, mul_zero, zero_mul]
  · intro hcd
    apply hΔ
    rw [hcd, mul_zero]

end ShortTwoTorsion

/-! ### Section 2: Diophantine $S$-Unit Descent -/

section SUnitDescent

open WeierstrassCurve

private lemma ordVal_eq_valuation_ord {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    NumberField.ordVal v x = (v.valuation K).ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [NumberField.ordVal_zero, Valuation.ord_zero]
  · have hv : v.valuation K x ≠ 0 := (v.valuation K).ne_zero_iff.mpr hx
    obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hv
    rw [NumberField.ordVal_def, Valuation.ord_def, ← hu]
    rfl

private lemma ordVal_nonneg_of_isInteger_localizationAtPrime
    {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K}
    (hx : IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) x) :
    0 ≤ NumberField.ordVal v x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · obtain ⟨a, ha⟩ := hx
    have hint : (v.valuation K).Integers (Localization.AtPrime v.asIdeal) :=
      IsDedekindDomain.HeightOneSpectrum.integers_valuation_of_isLocalizationAtPrime v
        (Localization.AtPrime v.asIdeal)
    have hle : v.valuation K x ≤ 1 := ha ▸ hint.map_le_one a
    have hv0 : v.valuation K x ≠ 0 := (v.valuation K).ne_zero_iff.mpr hx0
    rw [Valuation.valuation_eq_exp_neg_ord (v.valuation K) hv0, ← WithZero.exp_zero,
      WithZero.exp_le_exp, ← ordVal_eq_valuation_ord] at hle
    omega

private lemma ordVal_two_pow_eq_zero_of_notMem_dyadic {K : Type u} [Field K] [NumberField K]
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ NumberField.dyadicPrimes K)
    (n : ℕ) :
    NumberField.ordVal v ((2 : K) ^ n) = 0 := by
  have h2 : NumberField.ordVal v (2 : K) = 0 := by
    rw [NumberField.ordVal_two_eq_ramificationIdxNat,
      NumberField.ramificationIdxNat_of_notMem
        (by simpa [NumberField.mem_dyadicPrimes_iff] using hv),
      Nat.cast_zero]
  rw [NumberField.ordVal_pow, h2, mul_zero]

private lemma ordVal_add_eq_left_of_lt {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : NumberField.ordVal v x < NumberField.ordVal v y) :
    x + y ≠ 0 ∧ NumberField.ordVal v (x + y) = NumberField.ordVal v x := by
  have hmin := NumberField.ordVal_add_eq_min_of_ne v hx hy (ne_of_lt hxy)
  rw [min_eq_left hxy.le] at hmin
  refine ⟨fun h0 ↦ ?_, hmin⟩
  rw [h0, NumberField.ordVal_zero] at hmin
  by_cases hy0 : NumberField.ordVal v y = 0
  · omega
  · have hsum : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [hsum, NumberField.ordVal_neg] at hxy
    exact (lt_irrefl _) hxy

/-- Under `2`-torsion-free `S`-class group, a short `2`-torsion elliptic curve with good
reduction away from `S ⊇ dyadicPrimes K` gives an `S`-unit equation `α + β = γ^2` whose ratio
`μ = 4 α / β` recovers `j = 256 (μ + 1)^3 / μ` and controls dyadic valuations of `j`. -/
theorem exists_sUnit_mul_sq_of_shortTwoTorsionModel
    {K : Type u} [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hdyad : NumberField.dyadicPrimes K ⊆ S)
    (hCl : ∀ cl : ClassGroup (S.integer K), cl ^ 2 = 1 → cl = 1)
    {c d : K} [hW : (shortTwoTorsionModel K c d).IsElliptic]
    (hc : c ≠ 0)
    (hgood : ∀ v ∉ S,
      ((shortTwoTorsionModel K c d).minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal)) :
    ∃ (α β : S.unit K) (γ : S.integer K),
      ((α : Kˣ) : K) + ((β : Kˣ) : K) = (γ : K) ^ 2 ∧
      let μ : K := ((α : Kˣ) : K) / ((β : Kˣ) : K) * 4
      μ ≠ 0 ∧
      (shortTwoTorsionModel K c d).j = 256 * (μ + 1) ^ 3 / μ ∧
      (∀ P ∈ NumberField.dyadicPrimes K,
        |NumberField.ordVal P (((α : Kˣ) : K) / ((β : Kˣ) : K))| ≤
          6 * (NumberField.ramificationIdxNat K 2 P : ℤ) →
        0 ≤ NumberField.ordVal P (shortTwoTorsionModel K c d).j) ∧
      (∀ P ∈ NumberField.dyadicPrimes K,
        ¬ 3 ∣ NumberField.idealVal P (2 : 𝓞 K) →
        |NumberField.ordVal P (((α : Kˣ) : K) / ((β : Kˣ) : K))| ≤
          6 * (NumberField.ramificationIdxNat K 2 P : ℤ) →
        (3 : ℤ) ∣ NumberField.ordVal P (((α : Kˣ) : K) / ((β : Kˣ) : K)) →
        (3 : ℤ) ∣ NumberField.ordVal P (shortTwoTorsionModel K c d).j) := by
  let W := shortTwoTorsionModel K c d
  have hΔ0 : W.Δ ≠ 0 := hW.isUnit.ne_zero
  rw [shortTwoTorsionModel_Δ] at hΔ0
  have hd : d ≠ 0 := fun h0 ↦ hΔ0 (by rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hc4d : c ^ 2 - 4 * d ≠ 0 := fun h0 ↦ hΔ0 (by rw [h0, mul_zero])
  let lam : K := c ^ 2 / d
  let μ : K := lam - 4
  have hlam : lam ≠ 0 := div_ne_zero (pow_ne_zero 2 hc) hd
  have hμ_eq : μ = (c ^ 2 - 4 * d) / d := by
    dsimp [μ, lam]
    field_simp [hd]
  have hμ0 : μ ≠ 0 := by
    rw [hμ_eq]
    exact div_ne_zero hc4d hd
  have hW_c4 : W.c₄ = 16 * d * (μ + 1) := by
    rw [shortTwoTorsionModel_c₄, hμ_eq]
    field_simp [hd]
    ring
  have hW_Δ : W.Δ = 16 * d ^ 3 * μ := by
    rw [shortTwoTorsionModel_Δ, hμ_eq]
    field_simp [hd]
  have hW_j : W.j = 256 * (μ + 1) ^ 3 / μ := by
    rw [shortTwoTorsionModel_j, hμ_eq]
    field_simp [hd, hc4d]
    ring
  have hμ_ord : ∀ v ∉ S, NumberField.ordVal v μ = 0 := by
    intro v hvS
    have hv2 : v ∉ NumberField.dyadicPrimes K := fun h ↦ hvS (hdyad h)
    have h16_ord : NumberField.ordVal v (16 : K) = 0 := by
      simpa [show (16 : K) = (2 : K) ^ 4 by norm_num]
        using ordVal_two_pow_eq_zero_of_notMem_dyadic hv2 4
    have h256_ord : NumberField.ordVal v (256 : K) = 0 := by
      simpa [show (256 : K) = (2 : K) ^ 8 by norm_num]
        using ordVal_two_pow_eq_zero_of_notMem_dyadic hv2 8
    let Rv := Localization.AtPrime v.asIdeal
    have hmin_good : (W.minimal Rv).HasGoodReduction Rv := hgood v hvS
    have _ : IsMinimal Rv (W.minimal Rv) := hmin_good.toIsMinimal
    obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal Rv
    have hpg : W.HasPotentialGoodReduction Rv := by
      have hCpg : (C • W).HasPotentialGoodReduction Rv := by
        rw [hC]
        exact hmin_good.hasPotentialGoodReduction
      exact (hasPotentialGoodReduction_smul Rv C W).mp hCpg
    have hj_ord : 0 ≤ NumberField.ordVal v W.j :=
      ordVal_nonneg_of_isInteger_localizationAtPrime v hpg.isInteger_j
    have hΔ_min : NumberField.ordVal v (C • W).Δ = 0 := by
      rw [hC, ordVal_eq_valuation_ord,
        WeierstrassCurve.ord_Δ_eq_localMinimalDiscriminantValuation (𝓞 K) v W C hC,
        (WeierstrassCurve.localMinimalDiscriminantValuation_eq_zero_iff Rv W).mpr hmin_good,
        Nat.cast_zero]
    have hΔ_rel : 12 * NumberField.ordVal v (C.u : K) =
        3 * NumberField.ordVal v d + NumberField.ordVal v μ := by
      have hord := ord_Δ_smul (v.valuation K) C W
      rw [← ordVal_eq_valuation_ord, ← ordVal_eq_valuation_ord, ← ordVal_eq_valuation_ord,
        hΔ_min] at hord
      have hWΔ_ord : NumberField.ordVal v W.Δ = 3 * NumberField.ordVal v d +
          NumberField.ordVal v μ := by
        rw [hW_Δ, NumberField.ordVal_mul v (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd)) hμ0,
          NumberField.ordVal_mul v (by norm_num) (pow_ne_zero 3 hd), h16_ord,
          NumberField.ordVal_pow, zero_add]
        norm_cast
      omega
    have hc4_min : 0 ≤ NumberField.ordVal v (C • W).c₄ := by
      have _ : IsIntegral Rv (W.minimal Rv) := inferInstance
      refine ordVal_nonneg_of_isInteger_localizationAtPrime v ?_
      rw [hC]
      exact ⟨((W.minimal Rv).integralModel Rv).c₄, integralModel_c₄_eq Rv (W.minimal Rv)⟩
    rcases lt_trichotomy (NumberField.ordVal v μ) 0 with hlt | heq | hgt
    · have hμ1 := ordVal_add_eq_left_of_lt v hμ0 one_ne_zero
        (by simpa [NumberField.ordVal_one] using hlt)
      have hj_calc : NumberField.ordVal v W.j = 2 * NumberField.ordVal v μ := by
        rw [hW_j, NumberField.ordVal_div v
            (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1.1)) hμ0,
          NumberField.ordVal_mul v (by norm_num) (pow_ne_zero 3 hμ1.1), h256_ord,
          NumberField.ordVal_pow, hμ1.2]
        ring
      omega
    · exact heq
    · have h1μ : (1 : K) + μ ≠ 0 ∧ NumberField.ordVal v (1 + μ) = NumberField.ordVal v (1 : K) :=
        ordVal_add_eq_left_of_lt v one_ne_zero hμ0
          (by simpa [NumberField.ordVal_one] using hgt)
      have hμ1_ne : μ + 1 ≠ 0 := by simpa [add_comm] using h1μ.1
      have hμ1_ord : NumberField.ordVal v (μ + 1) = 0 := by
        rw [add_comm, h1μ.2, NumberField.ordVal_one]
      have hc4_rel : NumberField.ordVal v (C • W).c₄ =
          NumberField.ordVal v d - 4 * NumberField.ordVal v (C.u : K) := by
        have hcu_inv : ((C.u⁻¹ : Kˣ) : K) ≠ 0 := C.u⁻¹.ne_zero
        have hc4_ne : W.c₄ ≠ 0 := by
          rw [hW_c4]
          exact mul_ne_zero (mul_ne_zero (by norm_num) hd) hμ1_ne
        rw [variableChange_c₄,
          NumberField.ordVal_mul v (pow_ne_zero 4 hcu_inv) hc4_ne,
          NumberField.ordVal_pow, Units.val_inv_eq_inv_val, NumberField.ordVal_inv, hW_c4,
          NumberField.ordVal_mul v (mul_ne_zero (by norm_num) hd) hμ1_ne,
          NumberField.ordVal_mul v (by norm_num) hd, h16_ord, hμ1_ord]
        ring
      omega
  have hlam_even : ∀ v ∉ S, ∃ m : ℤ, NumberField.ordVal v lam = 2 * m := by
    intro v hvS
    have hv2 : v ∉ NumberField.dyadicPrimes K := fun h ↦ hvS (hdyad h)
    have h16_ord : NumberField.ordVal v (16 : K) = 0 := by
      simpa [show (16 : K) = (2 : K) ^ 4 by norm_num]
        using ordVal_two_pow_eq_zero_of_notMem_dyadic hv2 4
    let Rv := Localization.AtPrime v.asIdeal
    have hmin_good : (W.minimal Rv).HasGoodReduction Rv := hgood v hvS
    have _ : IsMinimal Rv (W.minimal Rv) := hmin_good.toIsMinimal
    obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal Rv
    have hΔ_min : NumberField.ordVal v (C • W).Δ = 0 := by
      rw [hC, ordVal_eq_valuation_ord,
        WeierstrassCurve.ord_Δ_eq_localMinimalDiscriminantValuation (𝓞 K) v W C hC,
        (WeierstrassCurve.localMinimalDiscriminantValuation_eq_zero_iff Rv W).mpr hmin_good,
        Nat.cast_zero]
    have hord := ord_Δ_smul (v.valuation K) C W
    rw [← ordVal_eq_valuation_ord, ← ordVal_eq_valuation_ord, ← ordVal_eq_valuation_ord,
      hΔ_min] at hord
    have hWΔ_ord : NumberField.ordVal v W.Δ = 3 * NumberField.ordVal v d := by
      rw [hW_Δ, NumberField.ordVal_mul v (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd)) hμ0,
        NumberField.ordVal_mul v (by norm_num) (pow_ne_zero 3 hd), h16_ord,
        NumberField.ordVal_pow, hμ_ord v hvS]
      norm_cast
      ring
    have hd_eq : NumberField.ordVal v d = 4 * NumberField.ordVal v (C.u : K) := by omega
    refine ⟨NumberField.ordVal v c - 2 * NumberField.ordVal v (C.u : K), ?_⟩
    dsimp [lam]
    rw [NumberField.ordVal_div v (pow_ne_zero 2 hc) hd, NumberField.ordVal_pow, hd_eq]
    ring
  have hlam_nonneg : ∀ v ∉ S, 0 ≤ NumberField.ordVal v lam := by
    intro v hvS
    have hv2 : v ∉ NumberField.dyadicPrimes K := fun h ↦ hvS (hdyad h)
    have h4_ord : NumberField.ordVal v (4 : K) = 0 := by
      simpa [show (4 : K) = (2 : K) ^ 2 by norm_num]
        using ordVal_two_pow_eq_zero_of_notMem_dyadic hv2 2
    have hlam_eq : lam = μ + 4 := by dsimp [μ]; ring
    rw [hlam_eq]
    have hge := NumberField.ordVal_add_ge_min v hμ0 (by norm_num : (4 : K) ≠ 0)
      (by rw [← hlam_eq]; exact hlam)
    rw [hμ_ord v hvS, h4_ord, min_self] at hge
    exact hge
  let lam_u : Kˣ := Units.mk0 lam hlam
  have hsel : (QuotientGroup.mk lam_u : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) ∈
      IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) := by
    intro v hvS
    rw [IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    obtain ⟨m, hm⟩ := hlam_even v hvS
    have htoAdd :
        Multiplicative.toAdd (v.valuationOfNeZero lam_u) = -NumberField.ordVal v lam := by
      rw [NumberField.ordVal_of_ne_zero v hlam]
      change Multiplicative.toAdd (v.valuationOfNeZero lam_u) =
        -(-Multiplicative.toAdd (v.valuationOfNeZero lam_u))
      ring
    rw [htoAdd, hm]
    exact ⟨-m, by ring⟩
  let x_sel : IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K) (S := S) (n := 2) :=
    ⟨QuotientGroup.mk lam_u, hsel⟩
  have hcl_pow : (IsDedekindDomain.selmerGroup.toClassGroup K S 2 x_sel) ^ 2 = 1 := by
    have hmem : IsDedekindDomain.selmerGroup.toClassGroup K S 2 x_sel ∈
        (IsDedekindDomain.selmerGroup.toClassGroup K S 2).range := ⟨x_sel, rfl⟩
    rw [IsDedekindDomain.selmerGroup.range_toClassGroup K S 2] at hmem
    exact hmem
  have hcl_one : IsDedekindDomain.selmerGroup.toClassGroup K S 2 x_sel = 1 := hCl _ hcl_pow
  have hker : x_sel ∈ (IsDedekindDomain.selmerGroup.toClassGroup K S 2).ker := hcl_one
  rw [IsDedekindDomain.selmerGroup.ker_toClassGroup K S 2] at hker
  obtain ⟨u, hu⟩ := hker
  have hu_eq : (QuotientGroup.mk (u : Kˣ) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
      QuotientGroup.mk lam_u := by
    have hsub := congrArg Subtype.val hu
    simpa [IsDedekindDomain.selmerGroup.coe_fromSUnit, x_sel] using hsub
  obtain ⟨γ_u, hγ_u⟩ := (QuotientGroup.eq).mp hu_eq
  have hlam_factor : lam_u = (u : Kˣ) * γ_u ^ 2 := by
    have hpow : γ_u ^ 2 = (u : Kˣ)⁻¹ * lam_u := by
      simpa [powMonoidHom_apply] using hγ_u
    calc
      lam_u = (u : Kˣ) * ((u : Kˣ)⁻¹ * lam_u) := by group
      _ = (u : Kˣ) * γ_u ^ 2 := by rw [← hpow]
  have hlam_val : lam = ((u : Kˣ) : K) * (γ_u : K) ^ 2 := by
    simpa [lam_u] using congrArg Units.val hlam_factor
  have hγ_int : (γ_u : K) ∈ S.integer K := by
    intro v hvS
    have h2γ : 2 * NumberField.ordVal v (γ_u : K) = NumberField.ordVal v lam := by
      rw [hlam_val, NumberField.ordVal_mul v (u : Kˣ).ne_zero (pow_ne_zero 2 γ_u.ne_zero),
        NumberField.ordVal_eq_zero_of_notMem_unit u hvS, zero_add, NumberField.ordVal_pow]
      norm_cast
    have hγ_nonneg : 0 ≤ NumberField.ordVal v (γ_u : K) := by
      have := hlam_nonneg v hvS
      omega
    have hv0 : v.valuation K (γ_u : K) ≠ 0 := (v.valuation K).ne_zero_iff.mpr γ_u.ne_zero
    rw [Valuation.valuation_eq_exp_neg_ord (v.valuation K) hv0, ← WithZero.exp_zero,
      WithZero.exp_le_exp, ← ordVal_eq_valuation_ord]
    omega
  have hμ_unit : Units.mk0 μ hμ0 ∈ S.unit K := by
    rw [Set.mem_unit_iff]
    intro v hvS
    have hv0 : v.valuation K μ ≠ 0 := (v.valuation K).ne_zero_iff.mpr hμ0
    rw [Units.val_mk0, Valuation.valuation_eq_exp_neg_ord (v.valuation K) hv0,
      ← ordVal_eq_valuation_ord, hμ_ord v hvS, neg_zero, WithZero.exp_zero]
  have h4_unit : Units.mk0 (4 : K) (by norm_num) ∈ S.unit K := by
    rw [Set.mem_unit_iff]
    intro v hvS
    have hv2 : v ∉ NumberField.dyadicPrimes K := fun h ↦ hvS (hdyad h)
    have h4_ord : NumberField.ordVal v (4 : K) = 0 := by
      simpa [show (4 : K) = (2 : K) ^ 2 by norm_num]
        using ordVal_two_pow_eq_zero_of_notMem_dyadic hv2 2
    have hv0 : v.valuation K (4 : K) ≠ 0 := (v.valuation K).ne_zero_iff.mpr (by norm_num)
    rw [Units.val_mk0, Valuation.valuation_eq_exp_neg_ord (v.valuation K) hv0,
      ← ordVal_eq_valuation_ord, h4_ord, neg_zero, WithZero.exp_zero]
  let α : S.unit K := ⟨Units.mk0 μ hμ0, hμ_unit⟩ * u⁻¹
  let β : S.unit K := ⟨Units.mk0 4 (by norm_num), h4_unit⟩ * u⁻¹
  let γ : S.integer K := ⟨(γ_u : K), hγ_int⟩
  have hαβ : ((α : Kˣ) : K) / ((β : Kˣ) : K) * 4 = μ := by
    dsimp [α, β]
    have hu0 : ((u : Kˣ) : K) ≠ 0 := (u : Kˣ).ne_zero
    field_simp [hu0]
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [α, β, γ]
    have hu0 : ((u : Kˣ) : K) ≠ 0 := (u : Kˣ).ne_zero
    have hsum : μ + 4 = lam := by dsimp [μ]; ring
    rw [Units.val_inv_eq_inv_val]
    calc
      μ * ((u : Kˣ) : K)⁻¹ + 4 * ((u : Kˣ) : K)⁻¹ = (μ + 4) * ((u : Kˣ) : K)⁻¹ := by ring
      _ = lam * ((u : Kˣ) : K)⁻¹ := by rw [hsum]
      _ = ((u : Kˣ) : K) * (γ_u : K) ^ 2 * ((u : Kˣ) : K)⁻¹ := by rw [hlam_val]
      _ = (γ_u : K) ^ 2 := by field_simp [hu0]
  · rw [hαβ]
    exact hμ0
  · change W.j = 256 * (((α : Kˣ) : K) / ((β : Kˣ) : K) * 4 + 1) ^ 3 /
      (((α : Kˣ) : K) / ((β : Kˣ) : K) * 4)
    rw [hαβ]
    exact hW_j
  · intro P _ hbound
    change 0 ≤ NumberField.ordVal P W.j
    set e : ℤ := (NumberField.ramificationIdxNat K 2 P : ℤ)
    set q : K := ((α : Kˣ) : K) / ((β : Kˣ) : K)
    set x : ℤ := NumberField.ordVal P q
    have hq0 : q ≠ 0 := div_ne_zero (α : Kˣ).ne_zero (β : Kˣ).ne_zero
    have h4_ord : NumberField.ordVal P (4 : K) = 2 * e := by
      rw [show (4 : K) = (2 : K) ^ 2 by norm_num, NumberField.ordVal_pow,
        NumberField.ordVal_two_eq_ramificationIdxNat]
      ring
    have h256_ord : NumberField.ordVal P (256 : K) = 8 * e := by
      rw [show (256 : K) = (2 : K) ^ 8 by norm_num, NumberField.ordVal_pow,
        NumberField.ordVal_two_eq_ramificationIdxNat]
      ring
    have hμ_calc : NumberField.ordVal P μ = x + 2 * e := by
      have hμ_q : μ = q * 4 := hαβ.symm
      rw [hμ_q, NumberField.ordVal_mul P hq0 (by norm_num), h4_ord]
    by_cases hμ1_zero : μ + 1 = 0
    · have hj0 : W.j = 0 := by rw [hW_j, hμ1_zero, zero_pow three_ne_zero, mul_zero, zero_div]
      rw [hj0, NumberField.ordVal_zero]
    · rcases lt_trichotomy (NumberField.ordVal P μ) 0 with hlt | heq | hgt
      · have hμ1 := ordVal_add_eq_left_of_lt P hμ0 one_ne_zero
          (by simpa [NumberField.ordVal_one] using hlt)
        have hj_ord : NumberField.ordVal P W.j = 12 * e + 2 * x := by
          rw [hW_j, NumberField.ordVal_div P
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1_zero)) hμ0,
            NumberField.ordVal_mul P (by norm_num) (pow_ne_zero 3 hμ1_zero), h256_ord,
            NumberField.ordVal_pow, hμ1.2, hμ_calc]
          ring
        have hlo : -6 * e ≤ x := (abs_le.mp hbound).1
        omega
      · have hμ1_nonneg : 0 ≤ NumberField.ordVal P (μ + 1) := by
          have hge := NumberField.ordVal_add_ge_min P hμ0 one_ne_zero hμ1_zero
          rw [heq, NumberField.ordVal_one, min_self] at hge
          exact hge
        have hj_ord : NumberField.ordVal P W.j = 8 * e + 3 * NumberField.ordVal P (μ + 1) := by
          rw [hW_j, NumberField.ordVal_div P
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1_zero)) hμ0,
            NumberField.ordVal_mul P (by norm_num) (pow_ne_zero 3 hμ1_zero), h256_ord,
            NumberField.ordVal_pow, heq]
          ring
        omega
      · have h1μ := ordVal_add_eq_left_of_lt P one_ne_zero hμ0
          (by simpa [NumberField.ordVal_one] using hgt)
        have hμ1_ord : NumberField.ordVal P (μ + 1) = 0 := by
          rw [add_comm, h1μ.2, NumberField.ordVal_one]
        have hj_ord : NumberField.ordVal P W.j = 6 * e - x := by
          rw [hW_j, NumberField.ordVal_div P
              (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1_zero)) hμ0,
            NumberField.ordVal_mul P (by norm_num) (pow_ne_zero 3 hμ1_zero), h256_ord,
            NumberField.ordVal_pow, hμ1_ord, hμ_calc]
          ring
        have hhi : x ≤ 6 * e := (abs_le.mp hbound).2
        omega
  · intro P _ hnot3 hbound h3dvd
    change (3 : ℤ) ∣ NumberField.ordVal P W.j
    set e : ℤ := (NumberField.ramificationIdxNat K 2 P : ℤ)
    set q : K := ((α : Kˣ) : K) / ((β : Kˣ) : K)
    set x : ℤ := NumberField.ordVal P q
    have hq0 : q ≠ 0 := div_ne_zero (α : Kˣ).ne_zero (β : Kˣ).ne_zero
    have he_eq : NumberField.idealVal P (2 : 𝓞 K) = NumberField.ramificationIdxNat K 2 P := by
      simpa using NumberField.idealVal_natCast_eq_ramificationIdxNat P 2
    have hnot3e : ¬ (3 : ℤ) ∣ e := by
      intro h3e
      apply hnot3
      rw [he_eq]
      exact Int.ofNat_dvd.mp h3e
    have h4_ord : NumberField.ordVal P (4 : K) = 2 * e := by
      rw [show (4 : K) = (2 : K) ^ 2 by norm_num, NumberField.ordVal_pow,
        NumberField.ordVal_two_eq_ramificationIdxNat]
      ring
    have h256_ord : NumberField.ordVal P (256 : K) = 8 * e := by
      rw [show (256 : K) = (2 : K) ^ 8 by norm_num, NumberField.ordVal_pow,
        NumberField.ordVal_two_eq_ramificationIdxNat]
      ring
    have hμ_calc : NumberField.ordVal P μ = x + 2 * e := by
      have hμ_q : μ = q * 4 := hαβ.symm
      rw [hμ_q, NumberField.ordVal_mul P hq0 (by norm_num), h4_ord]
    have hμ_ne_zero : NumberField.ordVal P μ ≠ 0 := by
      intro h0
      rw [hμ_calc] at h0
      obtain ⟨t, ht⟩ := h3dvd
      have h2e : 2 * e = 3 * (-t) := by omega
      have h3dvd2e : (3 : ℤ) ∣ 2 * e := ⟨-t, h2e⟩
      have hcop : IsCoprime (3 : ℤ) 2 := by
        refine ⟨1, -1, by ring⟩
      exact hnot3e (hcop.dvd_of_dvd_mul_left h3dvd2e)
    have hμ1_zero : μ + 1 ≠ 0 := by
      intro h0
      have hneg1 : μ = -1 := eq_neg_of_add_eq_zero_left h0
      apply hμ_ne_zero
      rw [hneg1, NumberField.ordVal_neg, NumberField.ordVal_one]
    rcases lt_trichotomy (NumberField.ordVal P μ) 0 with hlt | heq | hgt
    · have hμ1 := ordVal_add_eq_left_of_lt P hμ0 one_ne_zero
        (by simpa [NumberField.ordVal_one] using hlt)
      have hj_ord : NumberField.ordVal P W.j = 12 * e + 2 * x := by
        rw [hW_j, NumberField.ordVal_div P
            (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1_zero)) hμ0,
          NumberField.ordVal_mul P (by norm_num) (pow_ne_zero 3 hμ1_zero), h256_ord,
          NumberField.ordVal_pow, hμ1.2, hμ_calc]
        ring
      rw [hj_ord]
      exact dvd_add ⟨4 * e, by ring⟩ (dvd_mul_of_dvd_right h3dvd 2)
    · exact absurd heq hμ_ne_zero
    · have h1μ := ordVal_add_eq_left_of_lt P one_ne_zero hμ0
        (by simpa [NumberField.ordVal_one] using hgt)
      have hμ1_ord : NumberField.ordVal P (μ + 1) = 0 := by
        rw [add_comm, h1μ.2, NumberField.ordVal_one]
      have hj_ord : NumberField.ordVal P W.j = 6 * e - x := by
        rw [hW_j, NumberField.ordVal_div P
            (mul_ne_zero (by norm_num) (pow_ne_zero 3 hμ1_zero)) hμ0,
          NumberField.ordVal_mul P (by norm_num) (pow_ne_zero 3 hμ1_zero), h256_ord,
          NumberField.ordVal_pow, hμ1_ord, hμ_calc]
        ring
      rw [hj_ord]
      exact dvd_sub ⟨2 * e, by ring⟩ h3dvd

/-- Companion lemma for `c = 0`: `shortTwoTorsionModel K 0 d` has `j = 1728`, nonnegative `ordVal`
at every dyadic prime `P`, and `3 ∣ ordVal P j`. -/
theorem j_shortTwoTorsionModel_zero_valuation
    {K : Type u} [Field K] [NumberField K] {d : K}
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [hW : (shortTwoTorsionModel K 0 d).IsElliptic]
    (hP : P ∈ NumberField.dyadicPrimes K) :
    (shortTwoTorsionModel K 0 d).j = 1728 ∧
    0 ≤ NumberField.ordVal P (shortTwoTorsionModel K 0 d).j ∧
    (3 : ℤ) ∣ NumberField.ordVal P (shortTwoTorsionModel K 0 d).j := by
  have hΔ : (shortTwoTorsionModel K 0 d).Δ ≠ 0 := hW.isUnit.ne_zero
  rw [shortTwoTorsionModel_Δ] at hΔ
  have hd : d ≠ 0 := fun h0 ↦ hΔ (by rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul])
  have hj : (shortTwoTorsionModel K 0 d).j = 1728 := by
    rw [shortTwoTorsionModel_j]
    field_simp [hd]
    ring
  have h2mem : (2 : 𝓞 K) ∈ P.asIdeal := by
    have hlt : P.valuation K (2 : K) < 1 :=
      NumberField.mem_dyadicPrimes_iff_valuation_lt_one.mp hP
    rw [show (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) from (map_ofNat _ 2).symm] at hlt
    exact (P.valuation_lt_one_iff_mem (2 : 𝓞 K)).mp hlt
  have h3not : (3 : 𝓞 K) ∉ P.asIdeal := by
    intro h3
    have h1 : (1 : 𝓞 K) ∈ P.asIdeal := by
      have := P.asIdeal.sub_mem h3 h2mem
      norm_num at this
      exact this
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have h3val : NumberField.ordVal P (3 : K) = 0 := by
    have h3eq : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := (map_ofNat _ 3).symm
    have hv3 : P.valuation K (3 : K) = 1 := by
      rw [h3eq]
      exact (P.valuation_eq_one_iff_notMem).mpr h3not
    rw [ordVal_eq_valuation_ord, Valuation.ord_def, hv3]
    simp
  have hj_ord : NumberField.ordVal P (shortTwoTorsionModel K 0 d).j =
      6 * (NumberField.ramificationIdxNat K 2 P : ℤ) := by
    rw [hj, show (1728 : K) = (2 : K) ^ 6 * (3 : K) ^ 3 by norm_num,
      NumberField.ordVal_mul P (pow_ne_zero 6 (by norm_num)) (pow_ne_zero 3 (by norm_num)),
      NumberField.ordVal_pow, NumberField.ordVal_pow, h3val, mul_zero, add_zero,
      NumberField.ordVal_two_eq_ramificationIdxNat]
    norm_cast
  refine ⟨hj, ?_, ?_⟩
  · rw [hj_ord]
    exact mul_nonneg (by norm_num) (Int.natCast_nonneg _)
  · rw [hj_ord]
    exact ⟨2 * (NumberField.ramificationIdxNat K 2 P : ℤ), by ring⟩

end SUnitDescent

/-! ### Section 3: Class Field Theory Total Ramification Criterion -/

section CFTTotallyRamified

open NumberField

private lemma narrowClassGroup_card_eq_of_ringEquiv
    {K K₀ : Type*} [Field K] [NumberField K] [Field K₀] [NumberField K₀] (e : K ≃+* K₀) :
    Nat.card (NarrowClassGroup K) = Nat.card (NarrowClassGroup K₀) := by
  let eO : 𝓞 K ≃+* 𝓞 K₀ := RingOfIntegers.mapRingEquiv e
  let F : FractionalIdeal (𝓞 K)⁰ K ≃+* FractionalIdeal (𝓞 K₀)⁰ K₀ :=
    FractionalIdeal.ringEquivOfRingEquiv K K₀ eO
  have heq : (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K₀) eO : K ≃+* K₀) = e :=
    RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv e
  have hprincipal (x : Kˣ) :
      Units.mapEquiv F.toMulEquiv (toPrincipalIdeal (𝓞 K) K x) =
        toPrincipalIdeal (𝓞 K₀) K₀ (Units.map e.toMonoidHom x) := by
    apply Units.ext
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only [Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv]
    rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal]
    change (F (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) : Submodule (𝓞 K₀) K₀) =
      (FractionalIdeal.spanSingleton (𝓞 K₀)⁰ (e (x : K)) : Submodule (𝓞 K₀) K₀)
    have hF_span : F (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) =
        FractionalIdeal.spanSingleton (𝓞 K₀)⁰
          (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K₀) eO (x : K)) :=
      FractionalIdeal.ringEquivOfRingEquiv_spanSingleton K K₀ eO (x : K)
    rw [hF_span, heq]
  have hker : narrowPrincipalSubgroup K ≤
      MonoidHom.ker
        ((NarrowClassGroup.mk (K := K₀)).comp (Units.mapEquiv F.toMulEquiv).toMonoidHom) := by
    intro I hI
    rw [mem_narrowPrincipalSubgroup] at hI
    obtain ⟨x, hxpos, rfl⟩ := hI
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hprincipal,
      NarrowClassGroup.mk_eq_one_iff, mem_narrowPrincipalSubgroup]
    exact ⟨Units.map e.toMonoidHom x, IsTotallyPositive.map (e : K →+* K₀) hxpos, rfl⟩
  have hker_symm : narrowPrincipalSubgroup K₀ ≤
      MonoidHom.ker ((NarrowClassGroup.mk (K := K)).comp
        (Units.mapEquiv F.toMulEquiv).symm.toMonoidHom) := by
    intro I hI
    rw [mem_narrowPrincipalSubgroup] at hI
    obtain ⟨x, hxpos, rfl⟩ := hI
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hsymm_principal :
        (Units.mapEquiv F.toMulEquiv).symm (toPrincipalIdeal (𝓞 K₀) K₀ x) =
          toPrincipalIdeal (𝓞 K) K (Units.map e.symm.toMonoidHom x) := by
      apply (Units.mapEquiv F.toMulEquiv).injective
      rw [MulEquiv.apply_symm_apply, hprincipal]
      congr 1
      apply Units.ext
      simp
    rw [hsymm_principal, NarrowClassGroup.mk_eq_one_iff, mem_narrowPrincipalSubgroup]
    exact ⟨Units.map e.symm.toMonoidHom x,
      IsTotallyPositive.map (e.symm : K₀ →+* K) hxpos, rfl⟩
  let φ : NarrowClassGroup K →* NarrowClassGroup K₀ :=
    NarrowClassGroup.lift _ hker
  let ψ : NarrowClassGroup K₀ →* NarrowClassGroup K :=
    NarrowClassGroup.lift _ hker_symm
  have hleft : Function.LeftInverse ψ φ := by
    intro c
    induction c using NarrowClassGroup.induction with
    | h I =>
      rw [NarrowClassGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        NarrowClassGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
  have hright : Function.RightInverse ψ φ := by
    intro c
    induction c using NarrowClassGroup.induction with
    | h I =>
      rw [NarrowClassGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        NarrowClassGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply]
  exact Nat.card_congr ⟨φ, ψ, hleft, hright⟩

private lemma finrank_dvd_of_algHom {F A B : Type*} [Field F] [Field A] [Field B]
    [Algebra F A] [Algebra F B] (f : A →ₐ[F] B) :
    Module.finrank F A ∣ Module.finrank F B := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have _ : IsScalarTower F A B := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨Module.finrank A B, (Module.finrank_mul_finrank F A B).symm⟩

private lemma finrank_dvd_card_narrowClassGroup_type0
    {K₀ E₀ : Type} [Field K₀] [NumberField K₀] [Field E₀] [NumberField E₀]
    [Algebra K₀ E₀] [IsAbelianGalois K₀ E₀]
    (hunram0 : ∀ w₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 E₀),
      Algebra.IsUnramifiedAt (𝓞 K₀) w₀.asIdeal) :
    Module.finrank K₀ E₀ ∣ Nat.card (NarrowClassGroup K₀) := by
  let ι : E₀ →ₐ[K₀] SeparableClosure K₀ := IsSepClosed.lift
  have hle : ι.fieldRange ≤ TauCeti.ClassFieldTheory.narrowHilbertClassField K₀ :=
    (TauCeti.ClassFieldTheory.fieldRange_le_narrowHilbertClassField_iff ι).mpr hunram0
  have hdvd : Module.finrank K₀ ι.fieldRange ∣
      Module.finrank K₀ (TauCeti.ClassFieldTheory.narrowHilbertClassField K₀) :=
    finrank_dvd_of_algHom (IntermediateField.inclusion hle)
  rw [ι.equivFieldRange.symm.toLinearEquiv.finrank_eq,
    TauCeti.ClassFieldTheory.finrank_narrowHilbertClassField] at hdvd
  exact hdvd

private lemma finrank_dvd_card_narrowClassGroup_of_isAbelianGalois
    {K E : Type u} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    (hunram : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Module.finrank K E ∣ Nat.card (NarrowClassGroup K) := by
  let φ : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let K₀ : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (φ.comp (IsScalarTower.toAlgHom ℚ K E)).fieldRange
  let E₀ : IntermediateField ℚ (AlgebraicClosure ℚ) := φ.fieldRange
  have hKE₀ : K₀ ≤ E₀ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K E x, rfl⟩
  let _ : Algebra K₀ E₀ := (IntermediateField.inclusion hKE₀).toAlgebra
  have _ : IsScalarTower ℚ K₀ E₀ :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eK : K ≃ₐ[ℚ] K₀ := (φ.comp (IsScalarTower.toAlgHom ℚ K E)).equivFieldRange
  let eE : E ≃ₐ[ℚ] E₀ := φ.equivFieldRange
  have heK_compat : ∀ x : K, (algebraMap K₀ E₀ (eK x) : AlgebraicClosure ℚ) =
      (eE (algebraMap K E x) : AlgebraicClosure ℚ) := fun _ ↦ rfl
  have hcomm : ∀ x : K, algebraMap K₀ E₀ (eK x) = eE (algebraMap K E x) :=
    fun x ↦ Subtype.ext (heK_compat x)
  have _ : Module.Finite ℚ K₀ := Module.Finite.equiv eK.toLinearEquiv
  have _ : Module.Finite ℚ E₀ := Module.Finite.equiv eE.toLinearEquiv
  have _ : NumberField K₀ := NumberField.of_module_finite ℚ K₀
  have _ : NumberField E₀ := NumberField.of_module_finite ℚ E₀
  have _ : Module.Free ℚ K₀ := Module.Free.of_divisionRing ℚ K₀
  have _ : Module.Free K₀ E₀ := Module.Free.of_divisionRing K₀ E₀
  have hdeg_eq : Module.finrank K₀ E₀ = Module.finrank K E := by
    have hK_eq : Module.finrank ℚ K₀ = Module.finrank ℚ K := eK.symm.toLinearEquiv.finrank_eq
    have hE_eq : Module.finrank ℚ E₀ = Module.finrank ℚ E := eE.symm.toLinearEquiv.finrank_eq
    have hK_mul : Module.finrank ℚ K * Module.finrank K E = Module.finrank ℚ E :=
      Module.finrank_mul_finrank ℚ K E
    have hK0_mul : Module.finrank ℚ K₀ * Module.finrank K₀ E₀ = Module.finrank ℚ E₀ :=
      Module.finrank_mul_finrank ℚ K₀ E₀
    rw [hK_eq, hE_eq] at hK0_mul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (hK0_mul.trans hK_mul.symm)
  have hAb0 : IsAbelianGalois K₀ E₀ := by
    let _ : Algebra K K₀ := eK.toRingHom.toAlgebra
    let _ : Algebra K E₀ := ((algebraMap K₀ E₀).comp eK.toRingHom).toAlgebra
    have _ : IsScalarTower K K₀ E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let ψ : E ≃ₐ[K] E₀ :=
      { toRingEquiv := eE.toRingEquiv
        commutes' := fun x ↦ (hcomm x).symm }
    have _ : IsAbelianGalois K E₀ := IsAbelianGalois.of_algHom ψ.symm.toAlgHom
    exact IsAbelianGalois.tower_top K K₀ E₀
  have hunram0 : ∀ w₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 E₀),
      Algebra.IsUnramifiedAt (𝓞 K₀) w₀.asIdeal := by
    intro w₀
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K₀) (L := E₀) w₀.asIdeal,
      Subgroup.eq_bot_iff_forall]
    intro σ₀ hσ₀
    let σ_re : E ≃+* E := eE.toRingEquiv.trans (σ₀.toRingEquiv.trans eE.toRingEquiv.symm)
    have hσ_comm : ∀ x : K, σ_re (algebraMap K E x) = algebraMap K E x := fun x ↦ by
      dsimp [σ_re]
      change eE.toRingEquiv.symm (σ₀ (eE (algebraMap K E x))) = algebraMap K E x
      rw [← hcomm x, σ₀.commutes, hcomm x]
      exact eE.toRingEquiv.symm_apply_apply (algebraMap K E x)
    let σ : E ≃ₐ[K] E := { toRingEquiv := σ_re, commutes' := hσ_comm }
    have hσ_eE : ∀ y : E, eE (σ y) = σ₀ (eE y) := fun y ↦ by
      change eE (eE.symm (σ₀ (eE y))) = σ₀ (eE y)
      exact eE.apply_symm_apply _
    let eOE : 𝓞 E ≃+* 𝓞 E₀ := RingOfIntegers.mapRingEquiv eE.toRingEquiv
    let P : Ideal (𝓞 E) := w₀.asIdeal.comap (eOE : 𝓞 E →+* 𝓞 E₀)
    have hP_prime : P.IsPrime := w₀.isPrime.comap _
    have hP_ne : P ≠ ⊥ :=
      (Ideal.comap_mapRingEquiv_eq_bot_iff w₀.asIdeal eE.toRingEquiv).not.mpr w₀.ne_bot
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P, hP_prime, hP_ne⟩
    have hσ_mem : σ ∈ w.asIdeal.inertia (E ≃ₐ[K] E) := by
      intro b
      change σ • b - b ∈ P
      rw [Ideal.mem_comap]
      have h_sub : eOE (σ • b - b) = σ₀ • (eOE b) - eOE b := by
        apply RingOfIntegers.ext
        change eE (σ (b : E) - (b : E)) = σ₀ (eE (b : E)) - eE (b : E)
        rw [map_sub, hσ_eE]
      change (eOE : 𝓞 E →+* 𝓞 E₀) (σ • b - b) ∈ w₀.asIdeal
      change eOE (σ • b - b) ∈ w₀.asIdeal
      rw [h_sub]
      exact hσ₀ (eOE b)
    have hw_bot : w.asIdeal.inertia (E ≃ₐ[K] E) = ⊥ :=
      (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K) (L := E) w.asIdeal).mp (hunram w)
    rw [hw_bot, Subgroup.mem_bot] at hσ_mem
    ext y₀
    obtain ⟨y, rfl⟩ := eE.surjective y₀
    rw [← hσ_eE y, hσ_mem, AlgEquiv.one_apply, AlgEquiv.one_apply]
  have hdvd_0 := finrank_dvd_card_narrowClassGroup_type0 (K₀ := K₀) (E₀ := E₀) hunram0
  rwa [hdeg_eq, ← narrowClassGroup_card_eq_of_ringEquiv eK.toRingEquiv] at hdvd_0

/-- **Class-field criterion for total ramification `[FKS20, Thm. 9(b)]`**: if `L/K` is a Galois
extension of number fields of prime-power degree `p ^ k`, unramified at every finite prime outside
those lying over `q`, and `p ∤ Nat.card (NarrowClassGroup K)`, then `L/K` is totally ramified at
every prime `w` lying over `q`. -/
theorem isTotallyRamified_of_pExtension_of_not_dvd_narrowClassNumber
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    {p k : ℕ} [Fact p.Prime] (hdeg : Module.finrank K L = p ^ k)
    (hodd : ¬ p ∣ Nat.card (NumberField.NarrowClassGroup K))
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hunram : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ q.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal →
      Ideal.ramificationIdx w.asIdeal (𝓞 K) = Module.finrank K L := by
  intro w hwq
  let G := L ≃ₐ[K] L
  have hinertia_top : w.asIdeal.inertia G = ⊤ := by
    by_contra hne
    have hlt : w.asIdeal.inertia G < ⊤ := lt_top_iff_ne_top.mpr hne
    let Ssub : Set (Subgroup G) := {H : Subgroup G | H < ⊤}
    obtain ⟨M₀, hM₀_le, hM₀_mem, hM₀_max⟩ :=
      (Set.toFinite Ssub).exists_le_maximal (a := w.asIdeal.inertia G) hlt
    have hM₀_coatom : IsCoatom M₀ := by
      refine ⟨ne_of_lt hM₀_mem, fun H hltH ↦ ?_⟩
      by_contra hHne
      exact absurd (hM₀_max (lt_top_iff_ne_top.mpr hHne) hltH.le) (not_le_of_gt hltH)
    have hGp : IsPGroup p G := IsPGroup.of_card (by rw [IsGalois.card_aut_eq_finrank, hdeg])
    have _ : Group.IsNilpotent G := hGp.isNilpotent
    have hM₀_idx : M₀.index = p := (hGp.isCoatom_iff_index_eq_prime).mp hM₀_coatom
    have hM₀_norm : M₀.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom M₀
        Group.normalizerCondition_of_isNilpotent hM₀_coatom
    have h_all_le : ∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 L), u.asIdeal.inertia G ≤ M₀ := by
      intro u
      by_cases huq : u.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal
      · have _ : u.asIdeal.LiesOver q.asIdeal := ⟨huq.symm⟩
        have _ : w.asIdeal.LiesOver q.asIdeal := ⟨hwq.symm⟩
        have hunder : u.asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) := by
          change u.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) =
            w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))
          rw [huq, hwq]
        obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_under_eq (A := 𝓞 K) (B := 𝓞 L) (G := G)
          w.asIdeal u.asIdeal hunder.symm
        intro τ hτ
        rw [hσ, Ideal.mem_inertia_pointwise_smul_iff] at hτ
        have hconj : σ * (σ⁻¹ * τ * σ) * σ⁻¹ ∈ M₀ := hM₀_norm.conj_mem _ (hM₀_le hτ) σ
        simpa [mul_assoc] using hconj
      · have hur := hunram u huq
        rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K) (L := L) u.asIdeal] at hur
        rw [hur]
        exact bot_le
    let E := IntermediateField.fixedField M₀
    have _ : NumberField E := NumberField.of_module_finite K E
    have hcyc_q : IsCyclic (G ⧸ M₀) := isCyclic_of_prime_card (by
      rw [← Subgroup.index_eq_card, hM₀_idx])
    have hcyc_E : IsCyclic (E ≃ₐ[K] E) :=
      isCyclic_of_surjective (IsGalois.normalAutEquivQuotient M₀).toMonoidHom
        (IsGalois.normalAutEquivQuotient M₀).surjective
    have _ : IsAbelianGalois K E := IsAbelianGalois.of_isCyclic K E
    have hE_unram : ∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        Algebra.IsUnramifiedAt (𝓞 K) u.asIdeal := by
      intro u
      obtain ⟨Q, hQp, hQL⟩ := (inferInstance : Nonempty (u.asIdeal.primesOver (𝓞 L)))
      have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q
      let wQ : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, hQ_ne⟩
      have hram1 : (Q.under (𝓞 E)).ramificationIdx (𝓞 K) = 1 :=
        (Ideal.ramificationIdx_under_fixedField_eq_one_iff Q M₀).mpr (h_all_le wQ)
      have hQ_under : Q.under (𝓞 E) = u.asIdeal := hQL.over.symm
      rw [hQ_under] at hram1
      exact Ideal.ramificationIdx_eq_one_iff.mp hram1
    have hdvd := finrank_dvd_card_narrowClassGroup_of_isAbelianGalois (K := K) (E := E) hE_unram
    have hE_deg : Module.finrank K E = p := by
      rw [← IsGalois.card_aut_eq_finrank K E,
        ← Nat.card_congr (IsGalois.normalAutEquivQuotient M₀).toEquiv,
        ← Subgroup.index_eq_card, hM₀_idx]
    rw [hE_deg] at hdvd
    exact hodd hdvd
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) G w.asIdeal, hinertia_top,
    Nat.card_congr Subgroup.topEquiv.toEquiv, IsGalois.card_aut_eq_finrank K L]

end CFTTotallyRamified

/-! ### Section 4: Proved Inertia and Conductor Bounds -/

section InertiaAndConductorBounds

/-- Silverman (*Advanced Topics*, Theorem IV.10.4) combined with Ogg's formula (IV.11.1): at any
height-one prime `v` of `𝓞 K`, the algorithmic Ogg conductor exponent satisfies
`f_v(W) ≤ 2 + 3 * v(3) + 6 * v(2)`. -/
theorem silverman_algorithmicOggExponent_le
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤
      2 + 3 * NumberField.idealVal v (3 : 𝓞 K) + 6 * NumberField.idealVal v (2 : 𝓞 K) :=
  algorithmicOggExponent_le W v

/-- Freitas–Siksek (2015, *Compos. Math.* 151, Lemma 3.4): at a prime `v ∤ p` (`p ≥ 5`),
`p ∣ #ρ̄_{E,p}(I_v)` iff `E` has potential multiplicative reduction at `v` and `p ∤ v(j_E)`. -/
theorem freitas_siksek_inertia_dvd_iff_potentialMultiplicative
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    p ∣ Nat.card (W.modPInertiaImage v p) ↔
      (¬ W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal) ∧
        ¬ (p : ℤ) ∣ (v.valuation K).ord W.j) :=
  inertia_dvd_iff_potentialMultiplicative W v hp hp5 hvp

/-- Freitas–Siksek (2015, *Compos. Math.* 151, Lemma 3.6): at a dyadic prime `v ∣ 2` of potential
good reduction with `p ≥ 3`, `3 ∤ v(Δ_W)` iff `3 ∣ #ρ̄_{E,p}(I_v)`. -/
theorem freitas_siksek_three_dvd_inertia_iff
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv2 : v ∈ NumberField.dyadicPrimes K)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal)) :
    ¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ ↔
      3 ∣ Nat.card (W.modPInertiaImage v p) :=
  three_dvd_inertia_iff_of_dyadic W v hv2 hp hp3 hpg

end InertiaAndConductorBounds

/-! ### Section 5: Base-Case Witness, Sharpness Counterexample, and Inertia Corollary -/

section WitnessesAndCorollaries

/-- Base-case witness over `ℚ`: `shortTwoTorsionModel ℚ 0 (-1)` (`Y² = X³ - X`) has `Δ = 64`,
`c₄ = 48`, `j = 1728`, and satisfies `ordVal v₂ j = 6 ≥ 0` and `3 ∣ ordVal v₂ j` at the unique
dyadic prime `v₂` of `𝓞 ℚ`. -/
theorem shortTwoTorsionModel_zero_neg_one_rat :
    let W := shortTwoTorsionModel ℚ 0 (-1)
    W.Δ = 64 ∧ W.c₄ = 48 ∧ ∃ (_hW : W.IsElliptic),
      W.j = 1728 ∧
      ∃! v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        v₂ ∈ NumberField.dyadicPrimes ℚ ∧
        NumberField.ordVal v₂ W.j = 6 ∧
        0 ≤ NumberField.ordVal v₂ W.j ∧
        (3 : ℤ) ∣ NumberField.ordVal v₂ W.j := by
  dsimp only
  have hΔ : (shortTwoTorsionModel ℚ 0 (-1)).Δ = 64 := by
    rw [shortTwoTorsionModel_Δ]; norm_num
  have hc4 : (shortTwoTorsionModel ℚ 0 (-1)).c₄ = 48 := by
    rw [shortTwoTorsionModel_c₄]; norm_num
  have hEll : (shortTwoTorsionModel ℚ 0 (-1)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (by rw [hΔ]; norm_num)⟩
  obtain ⟨v₂, hv₂mem, hv₂uniq, he₁, _⟩ := NumberField.exists_primesOverNat_rat_witness 2
  have hv₂dyad : v₂ ∈ NumberField.dyadicPrimes ℚ :=
    NumberField.mem_dyadicPrimes_iff.mpr hv₂mem
  have hv₂j := j_shortTwoTorsionModel_zero_valuation (d := (-1 : ℚ)) v₂ hv₂dyad
  have hv₂6 : NumberField.ordVal v₂ (shortTwoTorsionModel ℚ 0 (-1)).j = 6 := by
    rw [hv₂j.1, show (1728 : ℚ) = (2 : ℚ) ^ 6 * (3 : ℚ) ^ 3 by norm_num,
      NumberField.ordVal_mul v₂ (pow_ne_zero 6 (by norm_num)) (pow_ne_zero 3 (by norm_num)),
      NumberField.ordVal_pow, NumberField.ordVal_pow,
      NumberField.ordVal_two_eq_ramificationIdxNat, he₁]
    have h2mem : (2 : 𝓞 ℚ) ∈ v₂.asIdeal := by
      have hlt := NumberField.mem_dyadicPrimes_iff_valuation_lt_one.mp hv₂dyad
      rw [show (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) from (map_ofNat _ 2).symm] at hlt
      exact (v₂.valuation_lt_one_iff_mem (2 : 𝓞 ℚ)).mp hlt
    have h3not : (3 : 𝓞 ℚ) ∉ v₂.asIdeal := by
      intro h3
      have h1 : (1 : 𝓞 ℚ) ∈ v₂.asIdeal := by
        have := v₂.asIdeal.sub_mem h3 h2mem
        norm_num at this
        exact this
      exact v₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have h3val : NumberField.ordVal v₂ (3 : ℚ) = 0 := by
      have hv3 : v₂.valuation ℚ (3 : ℚ) = 1 := by
        rw [show (3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (3 : 𝓞 ℚ) from (map_ofNat _ 3).symm]
        exact (v₂.valuation_eq_one_iff_notMem).mpr h3not
      rw [ordVal_eq_valuation_ord, Valuation.ord_def, hv3]
      simp
    rw [h3val]
    norm_num
  refine ⟨hΔ, hc4, hEll, hv₂j.1, v₂, ⟨hv₂dyad, hv₂6, hv₂j.2.1, hv₂j.2.2⟩, fun w hw ↦ ?_⟩
  have hwmem : w ∈ NumberField.primesOverNat ℚ 2 :=
    NumberField.mem_dyadicPrimes_iff.mp hw.1
  rw [hv₂uniq, Finset.mem_singleton] at hwmem
  exact hwmem

private lemma idealVal_eq_zero_of_notMem {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0)
    (hnot : x ∉ v.asIdeal) : NumberField.idealVal v x = 0 := by
  have hv1 : v.valuation K (x : K) = 1 :=
    (v.valuation_eq_one_iff_notMem).mpr hnot
  have hord : NumberField.ordVal v (x : K) = 0 := by
    rw [ordVal_eq_valuation_ord, Valuation.ord_def, hv1]
    simp
  rw [NumberField.ordVal_coe_ringOfIntegers v hx] at hord
  exact Int.ofNat.inj hord

/-- At a dyadic prime `v` (`2 ∈ v`), the algorithmic Ogg conductor exponent is bounded by
`2 + 6 * v(2)`. -/
theorem algorithmicOggExponent_le_of_two_mem
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∈ v.asIdeal) :
    W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤
      2 + 6 * NumberField.idealVal v (2 : 𝓞 K) := by
  have h3not : (3 : 𝓞 K) ∉ v.asIdeal := fun h3 ↦ by
    have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem h3 h2
      norm_num at this
      exact this
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have h30 : NumberField.idealVal v (3 : 𝓞 K) = 0 :=
    idealVal_eq_zero_of_notMem v (by norm_num) h3not
  have hle := silverman_algorithmicOggExponent_le W v
  omega

/-- At a non-dyadic prime `v` (`2 ∉ v`), the algorithmic Ogg conductor exponent is bounded by
`2 + 3 * v(3)`. -/
theorem algorithmicOggExponent_le_of_two_notMem
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤
      2 + 3 * NumberField.idealVal v (3 : 𝓞 K) := by
  have h20 : NumberField.idealVal v (2 : 𝓞 K) = 0 :=
    idealVal_eq_zero_of_notMem v (by norm_num) h2
  have hle := silverman_algorithmicOggExponent_le W v
  omega

/-- Away from residue characteristics `2` and `3`, the algorithmic Ogg conductor exponent is at
most `2`. -/
theorem algorithmicOggExponent_le_of_two_notMem_of_three_notMem
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (h3 : (3 : 𝓞 K) ∉ v.asIdeal) :
    W.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 2 := by
  have h30 : NumberField.idealVal v (3 : 𝓞 K) = 0 :=
    idealVal_eq_zero_of_notMem v (by norm_num) h3
  have hle := algorithmicOggExponent_le_of_two_notMem W v h2
  omega

end WitnessesAndCorollaries

section Sharpness

open NumberField

/-- Sharpness counterexample for `isTotallyRamified_of_pExtension_of_not_dvd_narrowClassNumber`:
`K = ℚ(√3)` has class number `1` (`Odd (Nat.card (ClassGroup (𝓞 K)))`), yet admits a quadratic
Galois extension `L` unramified at all finite primes (and `Even (Nat.card (NarrowClassGroup K))`),
showing `¬ p ∣ Nat.card (NarrowClassGroup K)` cannot be weakened to `¬ p ∣ classNumber K`. -/
theorem quadraticSqrtThree_unramified_even_narrowClass :
    ∃ (K L : Type) (_ : Field K) (_ : NumberField K) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L) (_ : IsGalois K L),
      Module.finrank ℚ K = 2 ∧ Module.finrank K L = 2 ∧
      IsPrincipalIdealRing (𝓞 K) ∧ Odd (Nat.card (ClassGroup (𝓞 K))) ∧
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
      Even (Nat.card (NumberField.NarrowClassGroup K)) := by
  let K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))
  obtain ⟨θ, hmin, hgen⟩ := TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_three_and_adjoin_eq_top
  have hθ_sq : (θ : K) ^ 2 = 3 := by
    simpa using NumberField.coe_gen_sq_ratCast hmin
  let σ : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 3) (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sub_self])
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (θ : K) * Polynomial.X + 1
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree!
  have hp_irr : Irreducible p := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hp_deg]; decide)
      fun r hr ↦ ?_
    have hr_eval : r ^ 2 - (θ : K) * r + 1 = 0 := by
      simpa [p, Polynomial.IsRoot] using hr
    have hsq : (2 * r - (θ : K)) ^ 2 = -1 := by
      linear_combination 4 * hr_eval + hθ_sq
    have hR : (σ (2 * r - (θ : K))) ^ 2 = -1 := by
      rw [← map_pow, hsq, map_neg, map_one]
    nlinarith [sq_nonneg (σ (2 * r - (θ : K)))]
  have _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p
  have hL_deg : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hp_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hp_deg]
  have _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have _ : NumberField L := NumberField.of_module_finite K L
  have _ : Algebra.IsQuadraticExtension K L := ⟨hL_deg⟩
  have _ : IsGalois K L := Algebra.IsQuadraticExtension.isGalois K L
  let α : L := AdjoinRoot.root p
  have hα_eq : α ^ 2 - algebraMap K L (θ : K) * α + 1 = 0 := by
    have hev := AdjoinRoot.eval₂_root p
    simpa [p, α, ← AdjoinRoot.algebraMap_eq, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Polynomial.eval₂_one] using hev
  let pO : Polynomial (𝓞 K) := Polynomial.X ^ 2 - Polynomial.C θ * Polynomial.X + 1
  have hpO_monic : pO.Monic := by
    dsimp [pO]
    monicity!
  have hα_aeval_O : Polynomial.aeval α pO = 0 := by
    simp only [pO, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C]
    change α ^ 2 - algebraMap K L ((θ : 𝓞 K) : K) * α + 1 = 0
    exact hα_eq
  have hα_int_OK : IsIntegral (𝓞 K) α := ⟨pO, hpO_monic, hα_aeval_O⟩
  have hα_int_Z : IsIntegral ℤ α := isIntegral_trans α hα_int_OK
  let α₀ : 𝓞 L := ⟨α, hα_int_Z⟩
  have hadj : Algebra.adjoin K {algebraMap (𝓞 L) L α₀} = ⊤ := by
    change Algebra.adjoin K {α} = ⊤
    exact (AdjoinRoot.powerBasis hp_irr.ne_zero).adjoin_gen_eq_top
  have hα0_aeval : Polynomial.aeval α₀ pO = 0 := by
    simp only [pO, map_add, map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C]
    apply RingOfIntegers.ext
    push_cast
    change α ^ 2 - algebraMap K L (θ : K) * α + 1 = 0
    exact hα_eq
  have hdiff_mem : Polynomial.aeval α₀ (Polynomial.derivative pO) ∈
      differentIdeal (𝓞 K) (𝓞 L) :=
    TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero hadj hα0_aeval
  have hderiv_eq : Polynomial.aeval α₀ (Polynomial.derivative pO) =
      2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ := by
    have hdp : Polynomial.derivative pO = 2 * Polynomial.X - Polynomial.C θ := by
      simp [pO]
      ring
    rw [hdp]
    simp [map_sub, map_mul, map_ofNat]
  have hsq_unit : (2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ) ^ 2 = -1 := by
    apply RingOfIntegers.ext
    push_cast
    change (2 * α - algebraMap K L (θ : K)) ^ 2 = -1
    have hθ_L : algebraMap K L (θ : K) ^ 2 = 3 := by
      rw [← map_pow, hθ_sq, map_ofNat]
    linear_combination 4 * hα_eq + hθ_L
  have hone_mem : (1 : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [hderiv_eq] at hdiff_mem
    have hsq_mem := Ideal.mul_mem_left (differentIdeal (𝓞 K) (𝓞 L))
      (-(2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ)) hdiff_mem
    have hid : -(2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ) *
        (2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ) = 1 := by
      calc
        -(2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ) * (2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ)
            = -((2 * α₀ - algebraMap (𝓞 K) (𝓞 L) θ) ^ 2) := by ring
        _ = -(-1) := by rw [hsq_unit]
        _ = 1 := neg_neg 1
    rwa [hid] at hsq_mem
  have hdiff_top : differentIdeal (𝓞 K) (𝓞 L) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hone_mem isUnit_one
  have hunram : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    intro w
    rw [← not_dvd_differentIdeal_iff, hdiff_top]
    intro hdvd
    exact w.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hdvd))
  have hK_deg : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have hK_pir : IsPrincipalIdealRing (𝓞 K) :=
    NumberField.classNumber_eq_one_iff.mp
      TauCeti.NumberField.classNumber_adjoinRoot_sqrt_three_eq_one
  have hK_odd : Odd (Nat.card (ClassGroup (𝓞 K))) := by
    have hcl1 : NumberField.classNumber K = 1 :=
      TauCeti.NumberField.classNumber_adjoinRoot_sqrt_three_eq_one
    rw [NumberField.classNumber] at hcl1
    rw [Nat.card_eq_fintype_card, hcl1]
    exact odd_one
  have hK_even : Even (Nat.card (NumberField.NarrowClassGroup K)) := by
    have h2 : Nat.card (NumberField.NarrowClassGroup K) = 2 :=
      TauCeti.Multiquadratic.natCard_narrowClassGroup_eq_two_of_minpoly_eq_X_sq_sub_three
        hmin hgen
    rw [h2]
    exact even_two
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hK_deg, hL_deg, hK_pir, hK_odd, hunram, hK_even⟩

end Sharpness

end PaperLib.NumberTheory
