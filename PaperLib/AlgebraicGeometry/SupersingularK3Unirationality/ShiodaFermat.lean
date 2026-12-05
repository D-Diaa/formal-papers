module

public import PaperLib.AlgebraicGeometry.K3Surface.Quartic
public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import Mathlib.FieldTheory.Relrank

import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# General Fermat Surfaces and Shioda's Hermitian Fermat Unirational Parametrization

Jacobian smoothness, Fermat power covers, Shioda's Hermitian binary identity, and Shioda's
rational parametrization and exact degree-`q` Frobenius sandwich for Fermat surfaces.

## Main declarations

* `fermatSurfaceHomogPoly`, `fermatSurfaceChartPoly`, `fermatSurfaceChartScheme`,
  `fermatPowerCoverAlgHom`, `fermatPowerCoverHom`, `shiodaHermitianPoly`, `shiodaHermitianScheme`,
  `shiodaSubfield`, `bivarFrobeniusSubfield`, `shiodaFermatParam`, `shiodaFermatChartToRatFunc`.
* `smoothOfRelativeDimension_fermatSurfaceChartToSpec`,
  `smoothOfRelativeDimension_shiodaHermitianToSpec`, `shiodaPair_pow_add_eq`,
  `finrank_bivarFrobeniusSubfield`, `finrank_shiodaSubfield_top`,
  `finrank_bivarFrobeniusSubfield_shiodaSubfield`, `isPurelyInseparable_shiodaSubfield_top`,
  `trdeg_shiodaSubfield`, `irreducible_fermatSurfaceChartPoly`, `shiodaFermatFractionAlgEquiv`,
  `fermatQuarticFractionToRatFunc`.
-/

@[expose] public section
open CategoryTheory IntermediateField MvPolynomial PaperLib.MvPolynomial
open PaperLib.AlgebraicGeometry (fermatQuarticHomogPoly fermatQuarticHomogPoly_def
  fermatQuarticChartPoly fermatQuarticChartPoly_def fermatQuarticChartRing)
open scoped IntermediateField
universe u

namespace AlgebraicGeometry

section FermatSurfaceAndPowerCover
variable (R : Type u) [CommRing R]
private lemma pderiv_sum_X_pow {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) (i : ι) :
    pderiv i (∑ j : ι, (X j : MvPolynomial ι R) ^ m) = (m : MvPolynomial ι R) * X i ^ (m - 1) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  have h (j : ι) : pderiv i ((X j : MvPolynomial ι R) ^ (n + 1)) =
      if j = i then ((n + 1 : ℕ) : MvPolynomial ι R) * X i ^ n else 0 := by
    rw [pderiv_pow, pderiv_X]; split_ifs with hji <;> [subst hji; skip] <;> simp [*]
  rw [map_sum]; simp_rw [h]; simp

/-- The degree-`m` homogeneous Fermat surface polynomial `∑ᵢ Xᵢ^m ∈ R[X₀, X₁, X₂, X₃]`. -/
noncomputable def fermatSurfaceHomogPoly (m : ℕ) : MvPolynomial (Fin 4) R := ∑ i, X i ^ m

/-- Unfolding equality for `fermatSurfaceHomogPoly R m`. -/
theorem fermatSurfaceHomogPoly_def (m : ℕ) :
    fermatSurfaceHomogPoly R m = ∑ i : Fin 4, (X i : MvPolynomial (Fin 4) R) ^ m := rfl

/-- At degree `m = 4`, `fermatSurfaceHomogPoly R 4` coincides with `fermatQuarticHomogPoly R`. -/
@[simp, grind =] theorem fermatSurfaceHomogPoly_four :
    fermatSurfaceHomogPoly R 4 = fermatQuarticHomogPoly R := fermatQuarticHomogPoly_def R ▸ rfl

/-- For every `m : ℕ`, `fermatSurfaceHomogPoly R m` is homogeneous of degree `m`. -/
theorem isHomogeneous_fermatSurfaceHomogPoly (m : ℕ) :
    (fermatSurfaceHomogPoly R m).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i m

/-- For `1 ≤ m`, `∂F_m/∂Xᵢ = m * Xᵢ^(m - 1)`. -/
@[simp, grind =] theorem pderiv_fermatSurfaceHomogPoly {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) :
    pderiv i (fermatSurfaceHomogPoly R m) = (m : MvPolynomial (Fin 4) R) * X i ^ (m - 1) :=
  pderiv_sum_X_pow R hm i

/-- The affine Fermat surface chart polynomial `1 + Y₀^m + Y₁^m + Y₂^m ∈ R[Y₀, Y₁, Y₂]`. -/
noncomputable def fermatSurfaceChartPoly (m : ℕ) : MvPolynomial (Fin 3) R := 1 + ∑ j, X j ^ m

/-- Unfolding equality for `fermatSurfaceChartPoly R m`. -/
theorem fermatSurfaceChartPoly_def (m : ℕ) : fermatSurfaceChartPoly R m =
    1 + ∑ j : Fin 3, (X j : MvPolynomial (Fin 3) R) ^ m := rfl

/-- Explicit three-variable expansion of `fermatSurfaceChartPoly R m`. -/
theorem fermatSurfaceChartPoly_eq (m : ℕ) : fermatSurfaceChartPoly R m =
    1 + (X 0 ^ m + X 1 ^ m + X 2 ^ m) := by rw [fermatSurfaceChartPoly_def, Fin.sum_univ_three]

/-- At degree `m = 4`, `fermatSurfaceChartPoly R 4` coincides with `fermatQuarticChartPoly R`. -/
@[simp, grind =] theorem fermatSurfaceChartPoly_four :
    fermatSurfaceChartPoly R 4 = fermatQuarticChartPoly R := fermatQuarticChartPoly_def R ▸ rfl

/-- Evaluation of `fermatSurfaceChartPoly R m` at `y : Fin 3 → A` in any `R`-algebra `A`. -/
@[simp, grind =] theorem aeval_fermatSurfaceChartPoly {A : Type*} [CommRing A] [Algebra R A]
    (m : ℕ) (y : Fin 3 → A) :
    aeval y (fermatSurfaceChartPoly R m) = 1 + (y 0 ^ m + y 1 ^ m + y 2 ^ m) := by
  rw [fermatSurfaceChartPoly_eq]; simp

/-- For `1 ≤ m`, `∂f_m/∂Yⱼ = m * Yⱼ^(m - 1)`. -/
@[simp, grind =] theorem pderiv_fermatSurfaceChartPoly {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) :
    pderiv j (fermatSurfaceChartPoly R m) = (m : MvPolynomial (Fin 3) R) * X j ^ (m - 1) := by
  rw [fermatSurfaceChartPoly_def, map_add, pderiv_one, zero_add]; exact pderiv_sum_X_pow R hm j

/-- Polynomial Euler identity `m * f_m - ∑ⱼ Yⱼ (∂f_m/∂Yⱼ) = m` for `1 ≤ m`. -/
theorem mul_fermatSurfaceChartPoly_sub_sum_pderiv {m : ℕ} (hm : 1 ≤ m) :
    (m : MvPolynomial (Fin 3) R) * fermatSurfaceChartPoly R m -
      ∑ j : Fin 3, X j * pderiv j (fermatSurfaceChartPoly R m) = (m : MvPolynomial (Fin 3) R) := by
  simp_rw [pderiv_fermatSurfaceChartPoly R hm]; rw [fermatSurfaceChartPoly_eq, Fin.sum_univ_three]
  have hexp (j : Fin 3) : (X j : MvPolynomial (Fin 3) R) *
      ((m : MvPolynomial (Fin 3) R) * X j ^ (m - 1)) = (m : MvPolynomial (Fin 3) R) * X j ^ m := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
  rw [hexp 0, hexp 1, hexp 2]; ring

/-- For `1 ≤ m` and `IsUnit (m : R)`, `f_m` and its partial derivatives generate `⊤`. -/
theorem span_insert_pderiv_fermatSurfaceChartPoly_eq_top {m : ℕ} (hm : 1 ≤ m)
    (hm_unit : IsUnit (m : R)) : Ideal.span (insert (fermatSurfaceChartPoly R m)
      (Set.range fun j : Fin 3 ↦ pderiv j (fermatSurfaceChartPoly R m))) = ⊤ := by
  rcases hm_unit with ⟨u, hu⟩
  have heuler : fermatSurfaceChartPoly R m - ∑ j : Fin 3, (C (↑u⁻¹ : R) * X j) *
      pderiv j (fermatSurfaceChartPoly R m) = 1 := by
    have hmul := congrArg (C (↑u⁻¹ : R) * ·) (mul_fermatSurfaceChartPoly_sub_sum_pderiv R hm)
    have hum : C (↑u⁻¹ : R) * (m : MvPolynomial (Fin 3) R) = 1 := by
      rw [← map_natCast C m, ← map_mul, ← hu, Units.inv_mul, map_one]
    rw [mul_sub, ← mul_assoc, hum, one_mul, Finset.mul_sum] at hmul
    simpa only [mul_assoc] using hmul
  rw [Ideal.eq_top_iff_one, ← heuler]
  exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (Ideal.sum_mem _ fun j _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))

/-- Negative Jacobian witness: whenever `(m : R) = 0`, `∂f_m/∂Yⱼ = 0`. -/
theorem pderiv_fermatSurfaceChartPoly_eq_zero_of_cast_eq_zero {m : ℕ} (hm0 : (m : R) = 0)
    (j : Fin 3) : pderiv j (fermatSurfaceChartPoly R m) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [fermatSurfaceChartPoly_eq]; simp [pow_zero]
  · rw [pderiv_fermatSurfaceChartPoly R (Nat.one_le_iff_ne_zero.mpr hm) j, ← map_natCast C m, hm0,
      map_zero, zero_mul]

/-- Coordinate ring `R[Y₀, Y₁, Y₂] ⧸ (1 + Y₀^m + Y₁^m + Y₂^m)` of the degree-`m` Fermat chart. -/
abbrev fermatSurfaceChartRing (m : ℕ) : Type u :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {fermatSurfaceChartPoly R m}

/-- Affine Fermat surface chart scheme `Spec (R[Y₀, Y₁, Y₂] ⧸ (1 + Y₀^m + Y₁^m + Y₂^m))`. -/
noncomputable def fermatSurfaceChartScheme (m : ℕ) := Spec (.of (fermatSurfaceChartRing R m))

/-- Unfolding equality for `fermatSurfaceChartScheme R m`. -/
theorem fermatSurfaceChartScheme_def (m : ℕ) :
    fermatSurfaceChartScheme R m = Spec (.of (fermatSurfaceChartRing R m)) := rfl

/-- Structure morphism `fermatSurfaceChartScheme R m ⟶ Spec R`. -/
noncomputable def fermatSurfaceChartToSpec (m : ℕ) : fermatSurfaceChartScheme R m ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (fermatSurfaceChartRing R m)))

/-- Unfolding equality for `fermatSurfaceChartToSpec R m`. -/
theorem fermatSurfaceChartToSpec_def (m : ℕ) : fermatSurfaceChartToSpec R m =
    Spec.map (CommRingCat.ofHom (algebraMap R (fermatSurfaceChartRing R m))) := rfl

/-- For `1 ≤ m` and `IsUnit (m : R)`, `fermatSurfaceChartToSpec R m` is smooth of rel. dim. `2`. -/
theorem smoothOfRelativeDimension_fermatSurfaceChartToSpec {m : ℕ} (hm : 1 ≤ m)
    (hm_unit : IsUnit (m : R)) : SmoothOfRelativeDimension 2 (fermatSurfaceChartToSpec R m) := by
  change SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom (algebraMap R _)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  simpa using locally_isStandardSmoothOfRelativeDimension_quotient _
    (span_insert_pderiv_fermatSurfaceChartPoly_eq_top R hm hm_unit)

/-- Whenever `(p : R) = 0` and `1 ≤ ν`, `fermatSurfaceChartToSpec R (p ^ ν + 1)` is smooth. -/
theorem smoothOfRelativeDimension_fermatSurfaceChartToSpec_pow_add_one {p ν : ℕ} (hν : 1 ≤ ν)
    (hp0 : (p : R) = 0) : SmoothOfRelativeDimension 2 (fermatSurfaceChartToSpec R (p ^ ν + 1)) :=
  smoothOfRelativeDimension_fermatSurfaceChartToSpec R (by omega) (by
    rw [Nat.cast_add, Nat.cast_pow, hp0, zero_pow (by omega : ν ≠ 0), zero_add, Nat.cast_one]
    exact isUnit_one)

/-- The Fermat power-cover `R`-algebra homomorphism `Yⱼ ↦ Yⱼ^k` on Fermat chart rings. -/
noncomputable def fermatPowerCoverAlgHom (d k : ℕ) :
    fermatSurfaceChartRing R d →ₐ[R] fermatSurfaceChartRing R (d * k) :=
  Ideal.Quotient.liftₐ (Ideal.span {fermatSurfaceChartPoly R d})
    (aeval fun j : Fin 3 ↦
      Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R (d * k)}) (X j ^ k))
    (fun g hg ↦ by
      rcases Ideal.mem_span_singleton.mp hg with ⟨c, rfl⟩
      rw [map_mul, aeval_fermatSurfaceChartPoly]
      let π := Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R (d * k)})
      have hpow (j : Fin 3) : (π (X j ^ k)) ^ d = π (X j ^ (d * k)) := by
        rw [← map_pow]; exact congrArg π (by rw [← pow_mul, mul_comm])
      change (1 + ((π (X 0 ^ k)) ^ d + (π (X 1 ^ k)) ^ d + (π (X 2 ^ k)) ^ d)) * _ = 0
      rw [hpow 0, hpow 1, hpow 2, ← map_one π, ← map_add π, ← map_add π, ← map_add π,
        ← fermatSurfaceChartPoly_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul])

/-- Action of `fermatPowerCoverAlgHom R d k` on a quotient class `P` modulo `f_d`. -/
@[simp, grind =] theorem fermatPowerCoverAlgHom_mk (d k : ℕ) (P : MvPolynomial (Fin 3) R) :
    fermatPowerCoverAlgHom R d k (Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R d}) P) =
      aeval (fun j : Fin 3 ↦
        Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R (d * k)}) (X j ^ k)) P := rfl

/-- `fermatPowerCoverAlgHom R d k` sends the `j`-th coordinate class to `(X j) ^ k`. -/
@[grind =] theorem fermatPowerCoverAlgHom_mk_X (d k : ℕ) (j : Fin 3) :
    fermatPowerCoverAlgHom R d k
        (Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R d}) (X j)) =
      Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly R (d * k)}) (X j ^ k) := by
  rw [fermatPowerCoverAlgHom_mk, aeval_X]

/-- Power-cover morphism `fermatSurfaceChartScheme R (d * k) ⟶ fermatSurfaceChartScheme R d`. -/
noncomputable def fermatPowerCoverHom (d k : ℕ) :
    fermatSurfaceChartScheme R (d * k) ⟶ fermatSurfaceChartScheme R d :=
  Spec.map (CommRingCat.ofHom (fermatPowerCoverAlgHom R d k).toRingHom)

/-- Unfolding equality for `fermatPowerCoverHom R d k`. -/
theorem fermatPowerCoverHom_def (d k : ℕ) : fermatPowerCoverHom R d k =
    Spec.map (CommRingCat.ofHom (fermatPowerCoverAlgHom R d k).toRingHom) := rfl

/-- `fermatPowerCoverHom R d k` commutes with the structure morphisms to `Spec (.of R)`. -/
@[simp, grind =] theorem fermatPowerCoverHom_comp_toSpec (d k : ℕ) :
    fermatPowerCoverHom R d k ≫ fermatSurfaceChartToSpec R d =
      fermatSurfaceChartToSpec R (d * k) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]; congr 1; ext r; exact (fermatPowerCoverAlgHom R d k).commutes r
end FermatSurfaceAndPowerCover

section ShiodaHermitianSurface
variable (R : Type u) [CommRing R]
/-- Shioda's affine Hermitian surface polynomial `X Y^q + X^q Y + Z^q + Z ∈ R[X, Y, Z]`. -/
noncomputable def shiodaHermitianPoly (q : ℕ) : MvPolynomial (Fin 3) R :=
  X 0 * X 1 ^ q + X 0 ^ q * X 1 + X 2 ^ q + X 2

/-- Unfolding equality for `shiodaHermitianPoly R q`. -/
theorem shiodaHermitianPoly_def (q : ℕ) : shiodaHermitianPoly R q =
    X 0 * X 1 ^ q + X 0 ^ q * X 1 + X 2 ^ q + X 2 := rfl

/-- Evaluation of `shiodaHermitianPoly R q` at `v : Fin 3 → A` in any `R`-algebra `A`. -/
@[simp, grind =] theorem aeval_shiodaHermitianPoly {A : Type*} [CommRing A] [Algebra R A] (q : ℕ)
    (v : Fin 3 → A) : aeval v (shiodaHermitianPoly R q) =
      v 0 * v 1 ^ q + v 0 ^ q * v 1 + v 2 ^ q + v 2 := by rw [shiodaHermitianPoly_def]; simp

/-- Whenever `1 ≤ q` and `(q : R) = 0`, `∂H_q/∂Z = 1` in `R[X, Y, Z]`. -/
theorem pderiv_two_shiodaHermitianPoly_of_cast_eq_zero {q : ℕ} (hq : 1 ≤ q) (hq0 : (q : R) = 0) :
    pderiv 2 (shiodaHermitianPoly R q) = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨n, rfl⟩
  rw [shiodaHermitianPoly_def]; simp only [map_add, Derivation.leibniz, pderiv_pow, pderiv_X]
  rw [Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2) 1,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2) 1,
    Pi.single_eq_same 2 1, ← map_natCast C (n + 1), hq0, map_zero]; ring

/-- Whenever `1 ≤ ν` and `(p : R) = 0`, `H_{p^ν}` and its partial derivatives generate `⊤`. -/
theorem span_insert_pderiv_shiodaHermitianPoly_eq_top {p ν : ℕ} (hν : 1 ≤ ν) (hp0 : (p : R) = 0) :
    Ideal.span (insert (shiodaHermitianPoly R (p ^ ν))
      (Set.range fun j : Fin 3 ↦ pderiv j (shiodaHermitianPoly R (p ^ ν)))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Set.mem_of_eq_of_mem ?_ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨2, rfl⟩))
  rcases eq_or_ne p 0 with rfl | hp_ne
  · rw [zero_pow (by omega : ν ≠ 0), shiodaHermitianPoly_def]; simp
  · exact (pderiv_two_shiodaHermitianPoly_of_cast_eq_zero R
      (Nat.one_le_pow ν p (Nat.pos_of_ne_zero hp_ne))
      (by rw [Nat.cast_pow, hp0, zero_pow (by omega : ν ≠ 0)])).symm

/-- Coordinate ring `R[X, Y, Z] ⧸ (H_q)` of Shioda's affine Hermitian surface. -/
abbrev shiodaHermitianRing (q : ℕ) : Type u :=
  MvPolynomial (Fin 3) R ⧸ Ideal.span {shiodaHermitianPoly R q}

/-- Affine scheme `Spec (R[X, Y, Z] ⧸ (H_q))` of Shioda's Hermitian surface. -/
noncomputable def shiodaHermitianScheme (q : ℕ) : Scheme.{u} := Spec (.of (shiodaHermitianRing R q))

/-- Unfolding equality for `shiodaHermitianScheme R q`. -/
theorem shiodaHermitianScheme_def (q : ℕ) :
    shiodaHermitianScheme R q = Spec (.of (shiodaHermitianRing R q)) := rfl

/-- Structure morphism `shiodaHermitianScheme R q ⟶ Spec R`. -/
noncomputable def shiodaHermitianToSpec (q : ℕ) : shiodaHermitianScheme R q ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (shiodaHermitianRing R q)))

/-- Unfolding equality for `shiodaHermitianToSpec R q`. -/
theorem shiodaHermitianToSpec_def (q : ℕ) : shiodaHermitianToSpec R q =
    Spec.map (CommRingCat.ofHom (algebraMap R (shiodaHermitianRing R q))) := rfl

/-- Whenever `1 ≤ ν` and `(p : R) = 0`, `shiodaHermitianToSpec R (p ^ ν)` is smooth over `R`. -/
theorem smoothOfRelativeDimension_shiodaHermitianToSpec {p ν : ℕ} (hν : 1 ≤ ν) (hp0 : (p : R) = 0) :
    SmoothOfRelativeDimension 2 (shiodaHermitianToSpec R (p ^ ν)) := by
  change SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom (algebraMap R _)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 2)]
  simpa using locally_isStandardSmoothOfRelativeDimension_quotient _
    (span_insert_pderiv_shiodaHermitianPoly_eq_top R hν hp0)
end ShiodaHermitianSurface

section HermitianBinaryTransform
section Module
variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
/-- First component `U₀(u, v) = ζ₁ ((ζ₂ (1 - ζ₂)⁻¹) u + v)` of Shioda's binary transform. -/
def shiodaPair₀ (ζ₁ ζ₂ : K) (u v : A) : A := ζ₁ • ((ζ₂ * (1 - ζ₂)⁻¹) • u + v)

/-- Unfolding equality for `shiodaPair₀ ζ₁ ζ₂ u v`. -/
theorem shiodaPair₀_def (ζ₁ ζ₂ : K) (u v : A) :
    shiodaPair₀ ζ₁ ζ₂ u v = ζ₁ • ((ζ₂ * (1 - ζ₂)⁻¹) • u + v) := rfl

/-- Second component `U₁(u, v) = (1 - ζ₂)⁻¹ u + v` of Shioda's binary transform. -/
def shiodaPair₁ (ζ₂ : K) (u v : A) : A := (1 - ζ₂)⁻¹ • u + v

/-- Unfolding equality for `shiodaPair₁ ζ₂ u v`. -/
theorem shiodaPair₁_def (ζ₂ : K) (u v : A) : shiodaPair₁ ζ₂ u v = (1 - ζ₂)⁻¹ • u + v := rfl

/-- Inverse recovery of the first variable `u = U₁(u, v) - ζ₁⁻¹ U₀(u, v)`. -/
@[simp, grind =] theorem shiodaPair_recover_fst {ζ₁ ζ₂ : K} (hζ₁ : ζ₁ ≠ 0) (hne : ζ₂ ≠ 1)
    (u v : A) : shiodaPair₁ ζ₂ u v - ζ₁⁻¹ • shiodaPair₀ ζ₁ ζ₂ u v = u := by
  rw [shiodaPair₀_def, shiodaPair₁_def, inv_smul_smul₀ hζ₁, add_sub_add_right_eq_sub, ← sub_smul,
    show (1 - ζ₂)⁻¹ - ζ₂ * (1 - ζ₂)⁻¹ = (1 - ζ₂) * (1 - ζ₂)⁻¹ by ring,
    mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm), one_smul]

/-- Inverse recovery of the second variable `v = (1 - ζ₂)⁻¹ (ζ₁⁻¹ U₀(u, v) - ζ₂ U₁(u, v))`. -/
@[simp, grind =] theorem shiodaPair_recover_snd {ζ₁ ζ₂ : K} (hζ₁ : ζ₁ ≠ 0) (hne : ζ₂ ≠ 1)
    (u v : A) : (1 - ζ₂)⁻¹ • (ζ₁⁻¹ • shiodaPair₀ ζ₁ ζ₂ u v - ζ₂ • shiodaPair₁ ζ₂ u v) = v := by
  rw [shiodaPair₀_def, shiodaPair₁_def, inv_smul_smul₀ hζ₁, smul_add, smul_smul,
    add_sub_add_left_eq_sub, show v - ζ₂ • v = (1 - ζ₂) • v by rw [sub_smul, one_smul],
    inv_smul_smul₀ (sub_ne_zero.mpr hne.symm)]
end Module
/-- Hermitian norm identity `U₀^(p^ν + 1) + U₁^(p^ν + 1) = u^(p^ν) v + u v^(p^ν)`. -/
theorem shiodaPair_pow_add_eq {K A : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime] (ν : ℕ)
    [CommRing A] [Algebra K A] {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1) (u v : A) :
    (shiodaPair₀ ζ₁ ζ₂ u v) ^ (p ^ ν + 1) + (shiodaPair₁ ζ₂ u v) ^ (p ^ ν + 1) =
      u ^ (p ^ ν) * v + u * v ^ (p ^ ν) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set lam := (1 - ζ₂)⁻¹
  have hlam : (1 - ζ₂) * lam = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm)
  have hlamq : (1 - ζ₂ ^ (p ^ ν)) * lam ^ (p ^ ν) = 1 := by
    simpa only [mul_pow, sub_pow_char_pow, one_pow] using congrArg (· ^ (p ^ ν)) hlam
  rw [shiodaPair₀_def, shiodaPair₁_def]; simp only [Algebra.smul_def]
  rw [mul_pow, ← map_pow, hζ₁, map_neg, map_one, neg_one_mul,
    pow_succ (_ * u + v) (p ^ ν), pow_succ (_ * u + v) (p ^ ν),
    add_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, map_mul, mul_pow, ← map_pow, ← map_pow]
  have hring : -((algebraMap K A (ζ₂ ^ (p ^ ν)) * algebraMap K A (lam ^ (p ^ ν)) * u ^ (p ^ ν) +
      v ^ (p ^ ν)) * ((algebraMap K A ζ₂ * algebraMap K A lam) * u + v)) +
    (algebraMap K A (lam ^ (p ^ ν)) * u ^ (p ^ ν) + v ^ (p ^ ν)) * (algebraMap K A lam * u + v) =
      algebraMap K A ((1 - ζ₂ ^ (p ^ ν + 1)) * (lam ^ (p ^ ν) * lam)) * u ^ (p ^ ν + 1) +
        algebraMap K A ((1 - ζ₂ ^ (p ^ ν)) * lam ^ (p ^ ν)) * (u ^ (p ^ ν) * v) +
        algebraMap K A ((1 - ζ₂) * lam) * (u * v ^ (p ^ ν)) := by
    simp only [pow_succ _ (p ^ ν), map_mul, map_sub, map_one]; ring
  rw [hring, hζ₂, sub_self, zero_mul, map_zero, zero_mul, zero_add, hlamq, hlam, map_one, one_mul,
    one_mul]
end HermitianBinaryTransform

section ShiodaRationalParamDefs
variable (K : Type u) [Field K]
/-- Shioda's denominator `D_q(s) = s^(q^2) - s` in `FractionRing (MvPolynomial (Fin 2) K)`. -/
noncomputable def shiodaDenom (q : ℕ) := (fractionRingX K (Fin 2) 0) ^ (q ^ 2) -
  fractionRingX K (Fin 2) 0

/-- Unfolding equality for `shiodaDenom K q`. -/
theorem shiodaDenom_def (q : ℕ) :
    shiodaDenom K q = (fractionRingX K (Fin 2) 0) ^ (q ^ 2) - fractionRingX K (Fin 2) 0 := rfl

/-- First coordinate `x_q(s, w) = -(w^q + w) / (s^(q^2) - s)` in `K(s, w)`. -/
noncomputable def shiodaParamX (q : ℕ) :=
  -(fractionRingX K (Fin 2) 1 ^ q + fractionRingX K (Fin 2) 1) / shiodaDenom K q

/-- Unfolding equality for `shiodaParamX K q`. -/
theorem shiodaParamX_def (q : ℕ) : shiodaParamX K q =
    -(fractionRingX K (Fin 2) 1 ^ q + fractionRingX K (Fin 2) 1) / shiodaDenom K q := rfl

/-- Second coordinate `y_q(s, w) = s^q` in `K(s, w)`. -/
noncomputable def shiodaParamY (q : ℕ) := fractionRingX K (Fin 2) 0 ^ q

/-- Unfolding equality for `shiodaParamY K q`. -/
theorem shiodaParamY_def (q : ℕ) : shiodaParamY K q = (fractionRingX K (Fin 2) 0) ^ q := rfl

/-- Third coordinate `z_q(s, w) = (w s^(q^2) + s w^q) / (s^(q^2) - s)` in `K(s, w)`. -/
noncomputable def shiodaParamZ (q : ℕ) : FractionRing (MvPolynomial (Fin 2) K) :=
  (fractionRingX K (Fin 2) 1 * (fractionRingX K (Fin 2) 0) ^ (q ^ 2) +
    fractionRingX K (Fin 2) 0 * (fractionRingX K (Fin 2) 1) ^ q) / shiodaDenom K q

/-- Unfolding equality for `shiodaParamZ K q`. -/
theorem shiodaParamZ_def (q : ℕ) : shiodaParamZ K q =
    (fractionRingX K (Fin 2) 1 * (fractionRingX K (Fin 2) 0) ^ (q ^ 2) +
      fractionRingX K (Fin 2) 0 * (fractionRingX K (Fin 2) 1) ^ q) / shiodaDenom K q := rfl

/-- Shioda's Hermitian function subfield `L_q = K(x_q, y_q, z_q)` inside `K(s, w)`. -/
noncomputable def shiodaSubfield (q : ℕ) :=
  adjoin K {shiodaParamX K q, shiodaParamY K q, shiodaParamZ K q}

/-- Unfolding equality for `shiodaSubfield K q`. -/
theorem shiodaSubfield_def (q : ℕ) :
    shiodaSubfield K q = adjoin K {shiodaParamX K q, shiodaParamY K q, shiodaParamZ K q} := rfl

/-- `s^q = y_q` belongs to `shiodaSubfield K q`. -/
theorem s_pow_mem_shiodaSubfield (q : ℕ) : (fractionRingX K (Fin 2) 0) ^ q ∈ shiodaSubfield K q :=
  subset_adjoin K _ (Or.inr (Or.inl rfl))

/-- The `q`-power coordinate subfield `F_q = K(s^q, w^q)` inside `K(s, w)`. -/
noncomputable def bivarFrobeniusSubfield (q : ℕ) :=
  adjoin K {fractionRingX K (Fin 2) 0 ^ q, fractionRingX K (Fin 2) 1 ^ q}

/-- Unfolding equality for `bivarFrobeniusSubfield K q`. -/
theorem bivarFrobeniusSubfield_def (q : ℕ) : bivarFrobeniusSubfield K q =
    adjoin K {(fractionRingX K (Fin 2) 0) ^ q, (fractionRingX K (Fin 2) 1) ^ q} := rfl

/-- Shioda's rational parametrization triple `(Ỹ₀, Ỹ₁, Ỹ₂)` for `f_{q+1} = 0`. -/
noncomputable def shiodaFermatParam (q : ℕ) (ζ₁ ζ₂ : K) :
    Fin 3 → FractionRing (MvPolynomial (Fin 2) K) :=
  ![shiodaPair₀ ζ₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1,
    shiodaPair₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1,
    shiodaPair₀ ζ₁ ζ₂ (shiodaParamZ K q) 1 / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1]

/-- Unfolding equality for `shiodaFermatParam K q ζ₁ ζ₂`. -/
theorem shiodaFermatParam_def (q : ℕ) (ζ₁ ζ₂ : K) : shiodaFermatParam K q ζ₁ ζ₂ =
    ![shiodaPair₀ ζ₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1,
      shiodaPair₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1,
      shiodaPair₀ ζ₁ ζ₂ (shiodaParamZ K q) 1 / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1] := rfl

/-- Zeroth coordinate (`j = 0`) of `shiodaFermatParam K q ζ₁ ζ₂`. -/
@[simp, grind =] theorem shiodaFermatParam_zero (q : ℕ) (ζ₁ ζ₂ : K) :
    shiodaFermatParam K q ζ₁ ζ₂ 0 = shiodaPair₀ ζ₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) /
      shiodaPair₁ ζ₂ (shiodaParamZ K q) 1 := rfl

/-- First coordinate (`j = 1`) of `shiodaFermatParam K q ζ₁ ζ₂`. -/
@[simp, grind =] theorem shiodaFermatParam_one (q : ℕ) (ζ₁ ζ₂ : K) :
    shiodaFermatParam K q ζ₁ ζ₂ 1 = shiodaPair₁ ζ₂ (shiodaParamX K q) (shiodaParamY K q) /
      shiodaPair₁ ζ₂ (shiodaParamZ K q) 1 := rfl

/-- Second coordinate (`j = 2`) of `shiodaFermatParam K q ζ₁ ζ₂`. -/
@[simp, grind =] theorem shiodaFermatParam_two (q : ℕ) (ζ₁ ζ₂ : K) : shiodaFermatParam K q ζ₁ ζ₂ 2 =
    shiodaPair₀ ζ₁ ζ₂ (shiodaParamZ K q) 1 / shiodaPair₁ ζ₂ (shiodaParamZ K q) 1 := rfl
end ShiodaRationalParamDefs

section ShiodaPrimePowRelations
variable (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
/-- For a prime `p` and `1 ≤ ν`, `shiodaDenom K (p ^ ν) ≠ 0` in `K(s, w)`. -/
theorem shiodaDenom_ne_zero {ν : ℕ} (hν : 1 ≤ ν) : shiodaDenom K (p ^ ν) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p ^ ν := (pow_one p ▸ hp.two_le).trans (Nat.pow_le_pow_right hp.pos hν)
  have hq2 : 2 ≤ (p ^ ν) ^ 2 := by nlinarith
  rw [shiodaDenom_def, fractionRingX_apply, ← map_pow, ← map_sub]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
  have hc := congrArg (fun f : Polynomial K ↦ f.coeff 1)
    (congrArg (aeval ![(Polynomial.X : Polynomial K), (0 : Polynomial K)]) h0)
  simp only [map_sub, map_pow, aeval_X, Matrix.cons_val_zero, map_zero, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
  rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega), zero_sub, neg_eq_zero] at hc
  exact one_ne_zero hc

/-- First linear elimination relation `z_q + x_q * s = w` in `K(s, w)` (`q = p^ν`, `1 ≤ ν`). -/
theorem shiodaParamZ_add_mul_s {ν : ℕ} (hν : 1 ≤ ν) :
    shiodaParamZ K (p ^ ν) + shiodaParamX K (p ^ ν) * fractionRingX K (Fin 2) 0 =
      fractionRingX K (Fin 2) 1 := by
  rw [shiodaParamZ_def, shiodaParamX_def, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (shiodaDenom_ne_zero K p hν), shiodaDenom_def]; ring

/-- Second linear elimination relation `z_q + x_q * y_q^(p^ν) = -w^(p^ν)` in `K(s, w)` (`1 ≤ ν`). -/
theorem shiodaParamZ_add_mul_shiodaParamY_pow {ν : ℕ} (hν : 1 ≤ ν) :
    shiodaParamZ K (p ^ ν) + shiodaParamX K (p ^ ν) * (shiodaParamY K (p ^ ν)) ^ (p ^ ν) =
      -(fractionRingX K (Fin 2) 1) ^ (p ^ ν) := by
  rw [shiodaParamY_def, ← pow_mul, ← sq, shiodaParamZ_def, shiodaParamX_def, div_mul_eq_mul_div,
    ← add_div, div_eq_iff (shiodaDenom_ne_zero K p hν), shiodaDenom_def]; ring

/-- Adjoining `s = fractionRingX K (Fin 2) 0` to `shiodaSubfield K (p^ν)` (`1 ≤ ν`) yields `⊤`. -/
theorem shiodaSubfield_sup_adjoin_s_eq_top {ν : ℕ} (hν : 1 ≤ ν) :
    shiodaSubfield K (p ^ ν) ⊔ K⟮fractionRingX K (Fin 2) 0⟯ = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_fractionRingX_eq_top K (Fin 2), adjoin_le_iff]
  let E := shiodaSubfield K (p ^ ν) ⊔ K⟮fractionRingX K (Fin 2) 0⟯
  have hs : fractionRingX K (Fin 2) 0 ∈ E :=
    le_sup_right (α := IntermediateField K _) (mem_adjoin_simple_self K _)
  rintro _ ⟨i, rfl⟩; fin_cases i; · exact hs
  · change fractionRingX K (Fin 2) 1 ∈ E; rw [← shiodaParamZ_add_mul_s K p hν]
    exact E.add_mem
      (le_sup_left (α := IntermediateField K _) (subset_adjoin K _ (Or.inr (Or.inr rfl))))
      (E.mul_mem (le_sup_left (α := IntermediateField K _) (subset_adjoin K _ (Or.inl rfl))) hs)

/-- For `1 ≤ ν`, `bivarFrobeniusSubfield K (p^ν) ≤ shiodaSubfield K (p^ν)`. -/
theorem bivarFrobeniusSubfield_le_shiodaSubfield {ν : ℕ} (hν : 1 ≤ ν) :
    bivarFrobeniusSubfield K (p ^ ν) ≤ shiodaSubfield K (p ^ ν) := by
  rw [bivarFrobeniusSubfield_def, adjoin_le_iff]; rintro t (rfl | htw)
  · exact s_pow_mem_shiodaSubfield K (p ^ ν)
  · rw [Set.mem_singleton_iff.mp htw, show (fractionRingX K (Fin 2) 1) ^ (p ^ ν) =
        -(shiodaParamZ K (p ^ ν) + shiodaParamX K (p ^ ν) * (shiodaParamY K (p ^ ν)) ^ (p ^ ν)) by
      rw [shiodaParamZ_add_mul_shiodaParamY_pow K p hν, neg_neg], shiodaSubfield_def]
    let L := adjoin K {shiodaParamX K (p ^ ν), shiodaParamY K (p ^ ν), shiodaParamZ K (p ^ ν)}
    exact L.neg_mem (L.add_mem (subset_adjoin K _ (Or.inr (Or.inr rfl)))
      (L.mul_mem (subset_adjoin K _ (Or.inl rfl))
        (L.pow_mem (subset_adjoin K _ (Or.inr (Or.inl rfl))) (p ^ ν))))

/-- `shiodaSubfield K (p^ν)` is generated over `bivarFrobeniusSubfield K (p^ν)` by `x_{p^ν}`. -/
theorem bivarFrobeniusSubfield_sup_adjoin_shiodaParamX {ν : ℕ} (hν : 1 ≤ ν) :
    bivarFrobeniusSubfield K (p ^ ν) ⊔ K⟮shiodaParamX K (p ^ ν)⟯ = shiodaSubfield K (p ^ ν) := by
  refine le_antisymm (sup_le (bivarFrobeniusSubfield_le_shiodaSubfield K p hν)
    (adjoin_simple_le_iff.mpr (subset_adjoin K _ (Or.inl rfl)))) ?_
  rw [shiodaSubfield_def, adjoin_le_iff]
  let E := bivarFrobeniusSubfield K (p ^ ν) ⊔ K⟮shiodaParamX K (p ^ ν)⟯
  have hx : shiodaParamX K (p ^ ν) ∈ E :=
    le_sup_right (α := IntermediateField K _) (mem_adjoin_simple_self K _)
  rintro t (rfl | rfl | htz); · exact hx
  · rw [shiodaParamY_def]
    exact le_sup_left (α := IntermediateField K _) (subset_adjoin K _ (Or.inl rfl))
  · rw [Set.mem_singleton_iff.mp htz, show shiodaParamZ K (p ^ ν) =
        -(fractionRingX K (Fin 2) 1) ^ (p ^ ν) - shiodaParamX K (p ^ ν) *
          ((fractionRingX K (Fin 2) 0) ^ (p ^ ν)) ^ (p ^ ν) by
      have h := shiodaParamZ_add_mul_shiodaParamY_pow K p hν
      rw [shiodaParamY_def] at h; linear_combination h]
    exact E.sub_mem (E.neg_mem (le_sup_left (α := IntermediateField K _)
      (subset_adjoin K _ (Or.inr rfl)))) (E.mul_mem hx (E.pow_mem
        (le_sup_left (α := IntermediateField K _) (subset_adjoin K _ (Or.inl rfl))) (p ^ ν)))

/-- For `1 ≤ ν` and `ζ₂ ≠ 1`, `shiodaPair₁ ζ₂ (shiodaParamZ K (p ^ ν)) 1 ≠ 0` in `K(s, w)`. -/
theorem shiodaPair₁_shiodaParamZ_ne_zero {ν : ℕ} (hν : 1 ≤ ν) {ζ₂ : K} (hne : ζ₂ ≠ 1) :
    shiodaPair₁ ζ₂ (shiodaParamZ K (p ^ ν)) 1 ≠ 0 := by
  intro hz
  have hp : p.Prime := Fact.out
  have hq : 2 ≤ p ^ ν := (pow_one p ▸ hp.two_le).trans (Nat.pow_le_pow_right hp.pos hν)
  have hmul := congrArg (· * shiodaDenom K (p ^ ν)) hz
  rw [shiodaPair₁_def, shiodaParamZ_def, Algebra.smul_def, add_mul, one_mul, mul_assoc,
    div_mul_cancel₀ _ (shiodaDenom_ne_zero K p hν), zero_mul, shiodaDenom_def] at hmul
  let P : MvPolynomial (Fin 2) K := C (1 - ζ₂)⁻¹ * (X 1 * X 0 ^ ((p ^ ν) ^ 2) +
    X 0 * X 1 ^ (p ^ ν)) + (X 0 ^ ((p ^ ν) ^ 2) - X 0)
  have hP0 : P = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp (by
    rw [← aeval_fractionRingX]
    simpa only [P, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X] using hmul)
  have hcoeff := congrArg (fun f : Polynomial K ↦ f.coeff (p ^ ν))
    (congrArg (aeval ![(1 : Polynomial K), (Polynomial.X : Polynomial K)]) hP0)
  simp only [P, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_pow, mul_one, one_mul, sub_self, add_zero, map_zero,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X,
    Polynomial.coeff_X_pow_self, Polynomial.coeff_zero] at hcoeff
  rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 (by omega), zero_add, mul_one] at hcoeff
  exact inv_ne_zero (sub_ne_zero.mpr hne.symm) hcoeff

/-- `shiodaFermatParam K (p^ν) ζ₁ ζ₂` generates `shiodaSubfield K (p^ν)` over `K` (`1 ≤ ν`). -/
theorem adjoin_range_shiodaFermatParam {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁0 : ζ₁ ≠ 0) (hne : ζ₂ ≠ 1) :
    adjoin K (Set.range (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂)) = shiodaSubfield K (p ^ ν) := by
  have h1z : 1 - ζ₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd : shiodaPair₁ ζ₂ (shiodaParamZ K (p ^ ν)) 1 ≠ 0 :=
    shiodaPair₁_shiodaParamZ_ne_zero K p hν hne
  let x := shiodaParamX K (p ^ ν); let y := shiodaParamY K (p ^ ν)
  let z := shiodaParamZ K (p ^ ν); let Y := shiodaFermatParam K (p ^ ν) ζ₁ ζ₂
  rw [shiodaSubfield_def]; apply le_antisymm
  · rw [adjoin_le_iff]; let S := adjoin K {x, y, z}
    have hx : x ∈ S := subset_adjoin K _ (Or.inl rfl)
    have hy : y ∈ S := subset_adjoin K _ (Or.inr (Or.inl rfl))
    have hz : z ∈ S := subset_adjoin K _ (Or.inr (Or.inr rfl))
    have hu0 {a b} (ha : a ∈ S) (hb : b ∈ S) : shiodaPair₀ ζ₁ ζ₂ a b ∈ S := by
      rw [shiodaPair₀_def, Algebra.smul_def, Algebra.smul_def]
      exact S.mul_mem (S.algebraMap_mem _) (S.add_mem (S.mul_mem (S.algebraMap_mem _) ha) hb)
    have hu1 {a b} (ha : a ∈ S) (hb : b ∈ S) : shiodaPair₁ ζ₂ a b ∈ S := by
      rw [shiodaPair₁_def, Algebra.smul_def]; exact S.add_mem (S.mul_mem (S.algebraMap_mem _) ha) hb
    rintro _ ⟨j, rfl⟩; fin_cases j
    · exact S.div_mem (hu0 hx hy) (hu1 hz S.one_mem)
    · exact S.div_mem (hu1 hx hy) (hu1 hz S.one_mem)
    · exact S.div_mem (hu0 hz S.one_mem) (hu1 hz S.one_mem)
  · rw [adjoin_le_iff]; let L := adjoin K (Set.range Y)
    have hlin : Y 2 - algebraMap K _ (ζ₁ * ζ₂) =
        algebraMap K _ (ζ₁ * (1 - ζ₂)) / shiodaPair₁ ζ₂ z 1 := by
      change shiodaPair₀ ζ₁ ζ₂ z 1 / shiodaPair₁ ζ₂ z 1 - _ = _
      rw [← show shiodaPair₀ ζ₁ ζ₂ z 1 - (ζ₁ * ζ₂) • shiodaPair₁ ζ₂ z 1 =
          algebraMap K _ (ζ₁ * (1 - ζ₂)) by
        simp only [shiodaPair₀_def, shiodaPair₁_def, Algebra.smul_def, map_mul, map_sub, map_one]
        ring, sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hd]
    have hden : shiodaPair₁ ζ₂ z 1 ∈ L := by
      rw [show shiodaPair₁ ζ₂ z 1 = algebraMap K _ (ζ₁ * (1 - ζ₂)) / (Y 2 - algebraMap K _ _) by
        rw [hlin, div_div_cancel₀ ((map_ne_zero _).mpr (mul_ne_zero hζ₁0 h1z))]]
      exact L.div_mem (L.algebraMap_mem _) (L.sub_mem (subset_adjoin K _ ⟨2, rfl⟩)
        (L.algebraMap_mem _))
    have hu0 : shiodaPair₀ ζ₁ ζ₂ x y ∈ L := div_mul_cancel₀ (shiodaPair₀ ζ₁ ζ₂ x y) hd ▸
      L.mul_mem (subset_adjoin K _ ⟨0, rfl⟩) hden
    have hu1 : shiodaPair₁ ζ₂ x y ∈ L := div_mul_cancel₀ (shiodaPair₁ ζ₂ x y) hd ▸
      L.mul_mem (subset_adjoin K _ ⟨1, rfl⟩) hden
    rintro t (htx | hty | htz)
    · rw [htx]; change x ∈ L; rw [← shiodaPair_recover_fst hζ₁0 hne x y, Algebra.smul_def]
      exact L.sub_mem hu1 (L.mul_mem (L.algebraMap_mem _) hu0)
    · rw [hty]; change y ∈ L; rw [← shiodaPair_recover_snd hζ₁0 hne x y]
      simp only [Algebra.smul_def]; exact L.mul_mem (L.algebraMap_mem _)
        (L.sub_mem (L.mul_mem (L.algebraMap_mem _) hu0) (L.mul_mem (L.algebraMap_mem _) hu1))
    · rw [Set.mem_singleton_iff.mp htz]; change z ∈ L
      rw [show z = algebraMap K _ (1 - ζ₂) * (shiodaPair₁ ζ₂ z 1 - 1) by
        rw [shiodaPair₁_def, Algebra.smul_def, add_sub_cancel_right, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ h1z, map_one, one_mul]]
      exact L.mul_mem (L.algebraMap_mem _) (L.sub_mem hden L.one_mem)
end ShiodaPrimePowRelations

section BivarFrobeniusDegree
private lemma relfinrank_congr {F₁ F₂ M : Type*} [Field F₁] [Field F₂] [Field M]
    [Algebra F₁ M] [Algebra F₂ M] (A₁ B₁ : IntermediateField F₁ M) (A₂ B₂ : IntermediateField F₂ M)
    (hA : ∀ x : M, x ∈ A₁ ↔ x ∈ A₂) (hB : ∀ x : M, x ∈ B₁ ↔ x ∈ B₂) :
    A₁.relfinrank B₁ = A₂.relfinrank B₂ := by
  let σ : ↥(A₁ ⊓ B₁) ≃+* ↥(A₂ ⊓ B₂) := ⟨⟨fun a ↦ ⟨a.1, (hA a.1).mp a.2.1, (hB a.1).mp a.2.2⟩,
    fun b ↦ ⟨b.1, (hA b.1).mpr b.2.1, (hB b.1).mpr b.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let τ : ↥B₁ ≃+* ↥B₂ := ⟨⟨fun a ↦ ⟨a.1, (hB a.1).mp a.2⟩, fun b ↦ ⟨b.1, (hB b.1).mpr b.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ.toRingHom τ.toAddEquiv σ.bijective
    fun _ _ ↦ rfl)

private lemma finrank_tower_of_le {K M : Type*} [Field K] [Field M] [Algebra K M]
    {Fq Mid : IntermediateField K M} (hle : Fq ≤ Mid) :
    Module.finrank ↥Fq ↥(extendScalars hle) * Module.finrank ↥Mid M = Module.finrank ↥Fq M :=
  Module.finrank_mul_finrank ↥Fq ↥(extendScalars hle) M

/-- Over any field `K` and any `1 ≤ q`, `[K(s, w) : K(s^q, w^q)] = q^2`. -/
theorem finrank_bivarFrobeniusSubfield (K : Type u) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    Module.finrank ↥(bivarFrobeniusSubfield K q) (FractionRing (MvPolynomial (Fin 2) K)) = q ^ 2 :=
  by
  let M := FractionRing (MvPolynomial (Fin 2) K)
  let s : M := fractionRingX K (Fin 2) 0; let w : M := fractionRingX K (Fin 2) 1
  let Fq : IntermediateField K M := adjoin K ({s ^ q, w ^ q} : Set M)
  let Mid : IntermediateField K M := adjoin K ({s, w ^ q} : Set M)
  have hFq_Mid : Fq ≤ Mid := adjoin_le_iff.mpr fun x hx ↦
    hx.elim (fun h ↦ h ▸ pow_mem (subset_adjoin K _ (Or.inl rfl)) q)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ subset_adjoin K _ (Or.inr rfl))
  have hw_tr : Transcendental ↥K⟮s⟯ w :=
    (algebraicIndependent_fractionRingX_finTwo_one_over_zero K).transcendental ()
  have hs_tr : Transcendental ↥K⟮w ^ q⟯ s := fun ⟨f, hf0, hfe⟩ ↦ by
    have hs_w : Transcendental ↥K⟮w⟯ s := by
      have h := (algebraicIndependent_fractionRingX_compl K {(1 : Fin 2)}).transcendental
        (⟨0, by decide⟩ : ↥(({(1 : Fin 2)} : Set (Fin 2))ᶜ)); rwa [Set.image_singleton] at h
    have hle : K⟮w ^ q⟯ ≤ K⟮w⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self K w) q)
    refine hs_w ⟨f.map (inclusion hle).toRingHom, Polynomial.map_ne_zero hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hfe
  have h1 : Mid.relfinrank (⊤ : IntermediateField K M) = q := by
    refine (relfinrank_congr K⟮s⟯⟮w ^ q⟯ K⟮s⟯⟮w⟯ Mid ⊤ (fun x ↦ ?_) (fun x ↦ ?_)).symm.trans
      (hw_tr.relfinrank_adjoin_pow_adjoin q)
    · change x ∈ restrictScalars K K⟮s⟯⟮w ^ q⟯ ↔ _; rw [adjoin_simple_adjoin_simple]
    · change x ∈ restrictScalars K K⟮s⟯⟮w⟯ ↔ _
      rw [adjoin_simple_adjoin_simple,
        show ({s, w} : Set M) = Set.range (fractionRingX K (Fin 2)) by
          ext; simp [Fin.exists_fin_two, s, w, eq_comm], adjoin_range_fractionRingX_eq_top]
  have h2 : Fq.relfinrank Mid = q := by
    refine (relfinrank_congr K⟮w ^ q⟯⟮s ^ q⟯ K⟮w ^ q⟯⟮s⟯ Fq Mid
        (fun x ↦ ?_) (fun x ↦ ?_)).symm.trans (hs_tr.relfinrank_adjoin_pow_adjoin q)
    · change x ∈ restrictScalars K K⟮w ^ q⟯⟮s ^ q⟯ ↔ _
      rw [adjoin_simple_adjoin_simple, Set.pair_comm]
    · change x ∈ restrictScalars K K⟮w ^ q⟯⟮s⟯ ↔ _; rw [adjoin_simple_adjoin_simple, Set.pair_comm]
  rw [relfinrank_top_right] at h1; rw [relfinrank_eq_finrank_of_le hFq_Mid] at h2
  have : 0 < Module.finrank ↥Mid M := h1 ▸ (by omega : 0 < q)
  rw [bivarFrobeniusSubfield_def]; change Module.finrank ↥Fq M = q ^ 2
  rw [← finrank_tower_of_le hFq_Mid, h1, h2, sq]

/-- Over any field `K` and any `1 ≤ q`, `K(s, w)` is finite over `bivarFrobeniusSubfield K q`. -/
theorem finiteDimensional_bivarFrobeniusSubfield (K : Type u) [Field K] {q : ℕ} (hq : 1 ≤ q) :
    FiniteDimensional ↥(bivarFrobeniusSubfield K q) (FractionRing (MvPolynomial (Fin 2) K)) :=
  Module.finite_of_finrank_pos (finrank_bivarFrobeniusSubfield K hq ▸ pow_pos (by omega) 2)
end BivarFrobeniusDegree

section ExactSandwichAndParametrization
private lemma finrank_le_and_insep_of_adjoin_simple_top {F M : Type*} [Field F] [Field M]
    [Algebra F M] (p : ℕ) [ExpChar F p] {ν : ℕ} (hq0 : p ^ ν ≠ 0) {t : M}
    (htop : adjoin F ({t} : Set M) = ⊤) (hpow : ∃ c : F, algebraMap F M c = t ^ (p ^ ν)) :
    Module.finrank F M ≤ p ^ ν ∧ IsPurelyInseparable F M := by
  have : IsPurelyInseparable F ↥(adjoin F ({t} : Set M)) :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem F M p).mpr ⟨ν, hpow⟩
  exact ⟨TauCeti.IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem htop hq0 hpow,
    (equivOfEq htop |>.trans topEquiv).isPurelyInseparable⟩

private lemma sandwich_degrees_and_insep {K M : Type*} [Field K] [Field M] [Algebra K M]
    (p : ℕ) [CharP K p] [Fact p.Prime] {ν : ℕ} {Fq Lq : IntermediateField K M} (hle : Fq ≤ Lq)
    {x s : M} (hLq_gen : Fq ⊔ K⟮x⟯ = Lq) (hx_pow : x ^ (p ^ ν) ∈ Fq) (hM_gen : Lq ⊔ K⟮s⟯ = ⊤)
    (hs_pow : s ^ (p ^ ν) ∈ Lq) (hfin : Module.finrank ↥Fq M = (p ^ ν) ^ 2) :
    FiniteDimensional ↥Lq M ∧ FiniteDimensional ↥Fq ↥(extendScalars hle) ∧
      Module.finrank ↥Lq M = p ^ ν ∧ Module.finrank ↥Fq ↥(extendScalars hle) = p ^ ν ∧
      IsPurelyInseparable ↥Lq M ∧ IsPurelyInseparable ↥Fq ↥(extendScalars hle) := by
  have hp : p.Prime := Fact.out; have hq_pos : 0 < p ^ ν := pow_pos hp.pos ν
  have : FiniteDimensional ↥Fq M := Module.finite_of_finrank_pos (hfin ▸ pow_pos hq_pos 2)
  let Lq_Fq : IntermediateField ↥Fq M := extendScalars hle
  have hLq_s_top : adjoin ↥Lq {s} = ⊤ := by
    rw [eq_top_iff]; intro z _; change z ∈ (adjoin ↥Lq {s}).restrictScalars K
    rw [restrictScalars_adjoin, adjoin_union, adjoin_self, hM_gen]; trivial
  have : ExpChar ↥Lq p := expChar_of_injective_algebraMap (algebraMap K ↥Lq).injective p
  obtain ⟨hle_top, hPI_top⟩ := finrank_le_and_insep_of_adjoin_simple_top p hq_pos.ne' hLq_s_top
    ⟨⟨s ^ (p ^ ν), hs_pow⟩, rfl⟩
  have hx_mem : x ∈ Lq :=
    hLq_gen ▸ le_sup_right (α := IntermediateField K M) (mem_adjoin_simple_self K x)
  let x' : ↥Lq_Fq := ⟨x, hx_mem⟩
  have hFq_x_top : adjoin ↥Fq {x'} = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    have hsub : Fq ⊔ K⟮x⟯ ≤ ((adjoin ↥Fq {x'}).map Lq_Fq.val).restrictScalars K := sup_le
      (fun a ha ↦ ⟨⟨a, hle ha⟩, (adjoin ↥Fq {x'}).algebraMap_mem ⟨a, ha⟩, rfl⟩)
      (adjoin_simple_le_iff.mpr ⟨x', mem_adjoin_simple_self ↥Fq x', rfl⟩)
    obtain ⟨y, hy, hyz⟩ := hsub (show z ∈ Fq ⊔ K⟮x⟯ by rwa [hLq_gen])
    exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
  have : ExpChar ↥Fq p := expChar_of_injective_algebraMap (algebraMap K ↥Fq).injective p
  obtain ⟨hle_bot, hPI_bot⟩ := finrank_le_and_insep_of_adjoin_simple_top p hq_pos.ne' hFq_x_top
    ⟨⟨x ^ (p ^ ν), hx_pow⟩, Subtype.ext rfl⟩
  have hmul : Module.finrank ↥Fq ↥Lq_Fq * Module.finrank ↥Lq M = (p ^ ν) ^ 2 :=
    (Module.finrank_mul_finrank ↥Fq ↥Lq_Fq M).trans hfin
  exact ⟨FiniteDimensional.right ↥Fq ↥Lq_Fq M, FiniteDimensional.left ↥Fq ↥Lq_Fq M,
    by nlinarith, by nlinarith, hPI_top, hPI_bot⟩

private lemma trdeg_eq_of_finite {K E F : Type u} [Field K] [Field E] [Field F] [Algebra K E]
    [Algebra K F] [Algebra E F] [IsScalarTower K E F] [FiniteDimensional E F] :
    Algebra.trdeg K E = Algebra.trdeg K F := by
  have := Algebra.IsAlgebraic.of_finite E F
  have := (faithfulSMul_iff_algebraMap_injective K E).mpr (algebraMap K E).injective
  have := (faithfulSMul_iff_algebraMap_injective E F).mpr (algebraMap E F).injective
  have h := _root_.trdeg_add_eq (R := K) (S := E) (A := F)
  rwa [_root_.trdeg_eq_zero (R := E) (A := F), add_zero] at h
variable (K : Type u) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime]
/-- Shioda's rational triple `(x_q, y_q, z_q)` satisfies `H_q(x_q, y_q, z_q) = 0` (`q = p^ν`). -/
theorem aeval_shiodaParam_shiodaHermitianPoly {ν : ℕ} (hν : 1 ≤ ν) :
    aeval ![shiodaParamX K (p ^ ν), shiodaParamY K (p ^ ν), shiodaParamZ K (p ^ ν)]
      (shiodaHermitianPoly K (p ^ ν)) = 0 := by
  have : CharP (FractionRing (MvPolynomial (Fin 2) K)) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  rw [aeval_shiodaHermitianPoly]
  change shiodaParamX K (p ^ ν) * shiodaParamY K (p ^ ν) ^ (p ^ ν) +
      shiodaParamX K (p ^ ν) ^ (p ^ ν) * shiodaParamY K (p ^ ν) +
      shiodaParamZ K (p ^ ν) ^ (p ^ ν) + shiodaParamZ K (p ^ ν) = 0
  have h1 := congrArg (· ^ (p ^ ν)) (shiodaParamZ_add_mul_s K p hν)
  rw [add_pow_char_pow, mul_pow, ← shiodaParamY_def] at h1
  linear_combination shiodaParamZ_add_mul_shiodaParamY_pow K p hν + h1

/-- The `p^ν`-th power of `shiodaParamX K (p^ν)` lies in `bivarFrobeniusSubfield K (p^ν)`. -/
theorem shiodaParamX_pow_mem_bivarFrobeniusSubfield (ν : ℕ) :
    (shiodaParamX K (p ^ ν)) ^ (p ^ ν) ∈ bivarFrobeniusSubfield K (p ^ ν) := by
  have : CharP (FractionRing (MvPolynomial (Fin 2) K)) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hp : p.Prime := Fact.out
  let s := fractionRingX K (Fin 2) 0; let w := fractionRingX K (Fin 2) 1
  rw [shiodaParamX_def, shiodaDenom_def, div_pow,
    show (-(w ^ (p ^ ν) + w)) ^ (p ^ ν) = -((w ^ (p ^ ν)) ^ (p ^ ν) + w ^ (p ^ ν)) by
      rw [show -(w ^ (p ^ ν) + w) = 0 - (w ^ (p ^ ν) + w) from (zero_sub _).symm,
        sub_pow_char_pow, zero_pow (pow_ne_zero ν hp.ne_zero), zero_sub, add_pow_char_pow],
    show (s ^ ((p ^ ν) ^ 2) - s) ^ (p ^ ν) = (s ^ (p ^ ν)) ^ ((p ^ ν) ^ 2) - s ^ (p ^ ν) by
      rw [sub_pow_char_pow, ← pow_mul, mul_comm ((p ^ ν) ^ 2) (p ^ ν), pow_mul],
    bivarFrobeniusSubfield_def]
  let Fq := adjoin K {s ^ (p ^ ν), w ^ (p ^ ν)}
  exact Fq.div_mem (Fq.neg_mem (Fq.add_mem (Fq.pow_mem (subset_adjoin K _ (Or.inr rfl)) (p ^ ν))
    (subset_adjoin K _ (Or.inr rfl))))
    (Fq.sub_mem (Fq.pow_mem (subset_adjoin K _ (Or.inl rfl)) ((p ^ ν) ^ 2))
      (subset_adjoin K _ (Or.inl rfl)))

private theorem shiodaSandwich_core {ν : ℕ} (hν : 1 ≤ ν) :
    let hle := bivarFrobeniusSubfield_le_shiodaSubfield K p hν
    FiniteDimensional ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) ∧
      FiniteDimensional ↥(bivarFrobeniusSubfield K (p ^ ν)) ↥(extendScalars hle) ∧
      Module.finrank ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) = p ^ ν ∧
      Module.finrank ↥(bivarFrobeniusSubfield K (p ^ ν)) ↥(extendScalars hle) = p ^ ν ∧
      IsPurelyInseparable ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) ∧
      IsPurelyInseparable ↥(bivarFrobeniusSubfield K (p ^ ν)) ↥(extendScalars hle) :=
  have hp : p.Prime := Fact.out
  sandwich_degrees_and_insep p (bivarFrobeniusSubfield_le_shiodaSubfield K p hν)
    (bivarFrobeniusSubfield_sup_adjoin_shiodaParamX K p hν)
    (shiodaParamX_pow_mem_bivarFrobeniusSubfield K p ν)
    (shiodaSubfield_sup_adjoin_s_eq_top K p hν) (s_pow_mem_shiodaSubfield K (p ^ ν))
    (finrank_bivarFrobeniusSubfield K (Nat.one_le_pow ν p hp.pos))

/-- `FractionRing (MvPolynomial (Fin 2) K)` is finite-dimensional over `shiodaSubfield K (p^ν)`. -/
theorem finiteDimensional_shiodaSubfield_top {ν : ℕ} (hν : 1 ≤ ν) :
    FiniteDimensional ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) :=
  (shiodaSandwich_core K p hν).1

/-- **Shioda's exact upper degree.** For `1 ≤ ν`, `[K(s, w) : shiodaSubfield K (p^ν)] = p^ν`. -/
theorem finrank_shiodaSubfield_top {ν : ℕ} (hν : 1 ≤ ν) :
    Module.finrank ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) = p ^ ν :=
  (shiodaSandwich_core K p hν).2.2.1

/-- **Shioda's exact lower degree.** For `1 ≤ ν`, `[L_{p^ν} : F_{p^ν}] = p^ν`. -/
theorem finrank_bivarFrobeniusSubfield_shiodaSubfield {ν : ℕ} (hν : 1 ≤ ν) :
    Module.finrank ↥(bivarFrobeniusSubfield K (p ^ ν))
      ↥(extendScalars (bivarFrobeniusSubfield_le_shiodaSubfield K p hν)) = p ^ ν :=
  (shiodaSandwich_core K p hν).2.2.2.1

/-- Relative degree `(bivarFrobeniusSubfield K (p^ν)).relfinrank (shiodaSubfield K (p^ν)) = p^ν`. -/
theorem relfinrank_bivarFrobeniusSubfield_shiodaSubfield {ν : ℕ} (hν : 1 ≤ ν) :
    (bivarFrobeniusSubfield K (p ^ ν)).relfinrank (shiodaSubfield K (p ^ ν)) = p ^ ν :=
  (relfinrank_eq_finrank_of_le _).trans (finrank_bivarFrobeniusSubfield_shiodaSubfield K p hν)

/-- `FractionRing (MvPolynomial (Fin 2) K)` is purely inseparable over `shiodaSubfield K (p^ν)`. -/
theorem isPurelyInseparable_shiodaSubfield_top {ν : ℕ} (hν : 1 ≤ ν) :
    IsPurelyInseparable ↥(shiodaSubfield K (p ^ ν)) (FractionRing (MvPolynomial (Fin 2) K)) :=
  (shiodaSandwich_core K p hν).2.2.2.2.1

/-- `shiodaSubfield K (p^ν)` is purely inseparable over `bivarFrobeniusSubfield K (p^ν)`. -/
theorem isPurelyInseparable_bivarFrobeniusSubfield_shiodaSubfield {ν : ℕ} (hν : 1 ≤ ν) :
    IsPurelyInseparable ↥(bivarFrobeniusSubfield K (p ^ ν))
      ↥(extendScalars (bivarFrobeniusSubfield_le_shiodaSubfield K p hν)) :=
  (shiodaSandwich_core K p hν).2.2.2.2.2

/-- For `1 ≤ ν`, `shiodaSubfield K (p^ν)` has transcendence degree `2` over `K`. -/
theorem trdeg_shiodaSubfield {ν : ℕ} (hν : 1 ≤ ν) :
    Algebra.trdeg K ↥(shiodaSubfield K (p ^ ν)) = 2 := by
  have := finiteDimensional_shiodaSubfield_top K p hν
  simpa using (trdeg_eq_of_finite (K := K) (E := ↥(shiodaSubfield K (p ^ ν)))
    (F := FractionRing (MvPolynomial (Fin 2) K))).trans (trdeg_fractionRing K (Fin 2))

/-- `fermatSurfaceChartPoly K (p^ν + 1)` vanishes at `shiodaFermatParam K (p^ν) ζ₁ ζ₂`. -/
theorem aeval_shiodaFermatParam_fermatSurfaceChartPoly {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1) :
    aeval (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂) (fermatSurfaceChartPoly K (p ^ ν + 1)) = 0 := by
  have hd : (shiodaPair₁ ζ₂ (shiodaParamZ K (p ^ ν)) 1) ^ (p ^ ν + 1) ≠ 0 :=
    pow_ne_zero _ (shiodaPair₁_shiodaParamZ_ne_zero K p hν hne)
  rw [aeval_fermatSurfaceChartPoly, shiodaFermatParam_zero, shiodaFermatParam_one,
    shiodaFermatParam_two, div_pow, div_pow, div_pow, ← add_div, ← add_div]
  have h1 := shiodaPair_pow_add_eq ν hζ₁ hζ₂ hne (shiodaParamX K (p ^ ν)) (shiodaParamY K (p ^ ν))
  have h2 := eq_sub_iff_add_eq.mpr (shiodaPair_pow_add_eq ν hζ₁ hζ₂ hne (shiodaParamZ K (p ^ ν))
    (1 : FractionRing (MvPolynomial (Fin 2) K)))
  have hher := aeval_shiodaParam_shiodaHermitianPoly K p hν; rw [aeval_shiodaHermitianPoly] at hher
  change shiodaParamX K (p ^ ν) * shiodaParamY K (p ^ ν) ^ (p ^ ν) +
      shiodaParamX K (p ^ ν) ^ (p ^ ν) * shiodaParamY K (p ^ ν) +
      shiodaParamZ K (p ^ ν) ^ (p ^ ν) + shiodaParamZ K (p ^ ν) = 0 at hher
  rw [h1, add_comm (1 : FractionRing (MvPolynomial (Fin 2) K)), add_eq_zero_iff_eq_neg,
    div_eq_iff hd, h2]; linear_combination hher

/-- `K`-algebra map `fermatSurfaceChartRing K (p^ν + 1) →ₐ[K] K(s, w)` via `shiodaFermatParam`. -/
noncomputable def shiodaFermatChartToRatFunc {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1) :
    fermatSurfaceChartRing K (p ^ ν + 1) →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  Ideal.Quotient.liftₐ (Ideal.span {fermatSurfaceChartPoly K (p ^ ν + 1)})
    (aeval (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂)) fun g hg ↦ by
      rcases Ideal.mem_span_singleton.mp hg with ⟨c, rfl⟩
      rw [map_mul, aeval_shiodaFermatParam_fermatSurfaceChartPoly K p hν hζ₁ hζ₂ hne, zero_mul]

/-- Evaluation of `shiodaFermatChartToRatFunc` on a quotient class `P` modulo `f_{p^ν + 1}`. -/
@[simp, grind =] theorem shiodaFermatChartToRatFunc_mk {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1)
    (P : MvPolynomial (Fin 3) K) :
    shiodaFermatChartToRatFunc K p hν hζ₁ hζ₂ hne
        (Ideal.Quotient.mk (Ideal.span {fermatSurfaceChartPoly K (p ^ ν + 1)}) P) =
      aeval (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂) P := rfl
end ExactSandwichAndParametrization

section IrreducibilityAndQuarticEmbedding
/-- Whenever `1 ≤ m` and `(m : K) ≠ 0`, `fermatSurfaceChartPoly K m` is irreducible. -/
theorem irreducible_fermatSurfaceChartPoly (K : Type u) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hmK : (m : K) ≠ 0) : Irreducible (fermatSurfaceChartPoly K m) := by
  let Ω := AlgebraicClosure K; let G := fermatSurfaceHomogPoly K m
  have hsm (b : Fin 4 → Ω) (hb : b ≠ 0) (_ : aeval b G = 0) :
      ∃ l : Fin 4, aeval b (pderiv l G) ≠ 0 := by
    obtain ⟨l, hbl⟩ := Function.ne_iff.mp hb; refine ⟨l, ?_⟩
    rw [pderiv_fermatSurfaceHomogPoly K hm l, map_mul, map_pow, aeval_X, map_natCast]
    exact mul_ne_zero (by rw [← map_natCast (algebraMap K Ω) m]; exact (map_ne_zero _).mpr hmK)
      (pow_ne_zero (m - 1) hbl)
  have hdeh : TauCeti.dehomogenize 0 G = fermatSurfaceChartPoly K m := by
    simp only [G, fermatSurfaceHomogPoly_def, fermatSurfaceChartPoly_def, Fin.sum_univ_succ,
      map_add, map_sum, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow]; congr 1
  have hu : ¬ IsUnit (TauCeti.dehomogenize 0 G) := fun hu ↦ by
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have heq : fermatSurfaceChartPoly K m = C c := hdeh.symm.trans hc
    have h0 := congrArg (eval (0 : Fin 3 → K)) heq; rw [fermatSurfaceChartPoly_def] at h0
    simp only [map_add, map_one, eval_sum, eval_pow, eval_X, Pi.zero_apply,
      zero_pow (by omega : m ≠ 0), Finset.sum_const_zero, add_zero, eval_C] at h0
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m + Polynomial.C 1 : Polynomial Ω)
      (by rw [Polynomial.degree_X_pow_add_C (by omega : 0 < m)]; exact_mod_cast (by omega : m ≠ 0))
    have hα' : α ^ m = -1 := by simpa [add_eq_zero_iff_eq_neg] using hα
    let pt : Fin 3 → Ω := fun j ↦ if j.val = 0 then α else 0
    have hαeval := congrArg (aeval pt) heq; rw [fermatSurfaceChartPoly_eq, ← h0, C_1] at hαeval
    simp only [map_add, map_one, map_pow, aeval_X, show pt 0 = α from rfl, show pt 1 = 0 from rfl,
      show pt 2 = 0 from rfl, zero_pow (by omega : m ≠ 0), add_zero, hα', add_neg_cancel] at hαeval
    exact zero_ne_one hαeval
  have hirrΩ := TauCeti.irreducible_map_dehomogenize (K := Ω) (by decide : 2 ≤ 3)
    (isHomogeneous_fermatSurfaceHomogPoly K m) hsm 0 hu
  rw [hdeh] at hirrΩ; exact Irreducible.of_map hirrΩ

/-- Whenever `1 ≤ m` and `(m : K) ≠ 0`, `fermatSurfaceChartRing K m` is an integral domain. -/
theorem isDomain_fermatSurfaceChartRing (K : Type u) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hmK : (m : K) ≠ 0) : IsDomain (fermatSurfaceChartRing K m) :=
  let h := irreducible_fermatSurfaceChartPoly K hm hmK
  (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr h.prime)

private theorem injective_quotient_algHom_of_irreducible_of_trdeg_two {K L : Type u}
    [Field K] [Field L] [Algebra K L] {f : MvPolynomial (Fin 3) K} (hf : Irreducible f)
    (φ : (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}) →ₐ[K] L)
    (htr : Algebra.trdeg K ↥(adjoin K (φ.range : Set L)) = 2) : Function.Injective φ := by
  let I := Ideal.span {f}; have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  let π := φ.comp (Ideal.Quotient.mkₐ K I); let P := RingHom.ker π.toRingHom
  have := RingHom.ker_isPrime π.toRingHom; have := (Ideal.Quotient.isDomain_iff_prime P).mpr this
  have hIP : I ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; change φ (Ideal.Quotient.mk I f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  let ψ : MvPolynomial (Fin 3) K ⧸ P →ₐ[K] L := Ideal.Quotient.liftₐ P π fun _ h ↦ h
  have hψ_inj : Function.Injective ψ := RingHom.kerLift_injective π.toRingHom
  let lift : FractionRing (MvPolynomial (Fin 3) K ⧸ P) →ₐ[K] L := IsFractionRing.liftAlgHom hψ_inj
  have hfr : lift.fieldRange = adjoin K (φ.range : Set L) :=
    IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq (g := ψ)
      (RingHom.ext (IsFractionRing.lift_algebraMap hψ_inj))
      (le_antisymm (by rintro _ ⟨q, rfl⟩; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
                       exact Algebra.subset_adjoin ⟨Ideal.Quotient.mk I r, rfl⟩)
        (Algebra.adjoin_le (by rintro _ ⟨q, rfl⟩; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
                               exact ⟨Ideal.Quotient.mk P r, rfl⟩)))
  let eE := lift.equivFieldRange.trans (equivOfEq hfr)
  have hdimP : ringKrullDim (MvPolynomial (Fin 3) K ⧸ P) = 2 := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K (MvPolynomial (Fin 3) K ⧸ P)
      (FractionRing (MvPolynomial (Fin 3) K ⧸ P)), eE.trdeg_eq, htr]; norm_num
  have hht := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  rw [hdimP, ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hht
  have hP_le_one : P.height ≤ 1 := by
    by_contra! hgt; simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hht
    exact absurd ((add_le_add_left (WithBot.coe_le_coe.mpr (Order.add_one_le_of_lt hgt)) 2).trans_eq
      hht) (by decide)
  have hIP_eq : I = P := by
    by_contra hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime
      (bot_lt_iff_ne_bot.mpr (by simpa [I] using hf.ne_zero) : (⊥ : Ideal _) < I)
    rw [Ideal.height_bot, zero_add] at h1
    exact absurd (((add_le_add_left h1 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hIP hne))).trans hP_le_one)
      (by decide)
  rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hrP : r ∈ P := hq; rw [← hIP_eq] at hrP; exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP

section FieldCharP
variable (K : Type u) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime]
private lemma cast_pow_add_one_ne_zero {ν : ℕ} (hν : 1 ≤ ν) : ((p ^ ν + 1 : ℕ) : K) ≠ 0 := by
  have : p.Prime := Fact.out
  rw [Nat.cast_add, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega : ν ≠ 0), zero_add,
    Nat.cast_one]; exact one_ne_zero

/-- `shiodaFermatChartToRatFunc` is injective. -/
theorem shiodaFermatChartToRatFunc_injective {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1) :
    Function.Injective (shiodaFermatChartToRatFunc K p hν hζ₁ hζ₂ hne) := by
  have hζ₁0 : ζ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega), zero_eq_neg] at hζ₁; exact one_ne_zero hζ₁
  let φ := shiodaFermatChartToRatFunc K p hν hζ₁ hζ₂ hne
  let Rng : Set (FractionRing (MvPolynomial (Fin 2) K)) := (φ.range : Set _)
  have hadj : adjoin K Rng = shiodaSubfield K (p ^ ν) := by
    rw [← adjoin_range_shiodaFermatParam K p hν hζ₁0 hne]
    refine le_antisymm (adjoin_le_iff.mpr fun _ ⟨q, hq⟩ ↦ ?_) (adjoin_le_iff.mpr fun _ ⟨j, hj⟩ ↦ ?_)
    · obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact hq ▸ aeval_mem_adjoin_range (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂) P
    · exact hj ▸ subset_adjoin K Rng ⟨Ideal.Quotient.mk _ (X j),
        (shiodaFermatChartToRatFunc_mk K p hν hζ₁ hζ₂ hne (X j)).trans (aeval_X _ j)⟩
  refine injective_quotient_algHom_of_irreducible_of_trdeg_two
    (irreducible_fermatSurfaceChartPoly K (by omega) (cast_pow_add_one_ne_zero K p hν)) φ ?_
  change Algebra.trdeg K ↥(adjoin K Rng) = 2; rw [hadj, trdeg_shiodaSubfield K p hν]

/-- When `1 ≤ ν`, `fermatSurfaceChartRing K (p ^ ν + 1)` is an integral domain. -/
theorem isDomain_fermatSurfaceChartRing_pow_add_one {ν : ℕ} (hν : 1 ≤ ν) :
    IsDomain (fermatSurfaceChartRing K (p ^ ν + 1)) :=
  isDomain_fermatSurfaceChartRing K (by omega) (cast_pow_add_one_ne_zero K p hν)

/-- `FractionRing (fermatSurfaceChartRing K (p^ν + 1))` is `K`-isomorphic to `shiodaSubfield`. -/
noncomputable def shiodaFermatFractionAlgEquiv {ν : ℕ} (hν : 1 ≤ ν) {ζ₁ ζ₂ : K}
    (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1) :
    FractionRing (fermatSurfaceChartRing K (p ^ ν + 1)) ≃ₐ[K] ↥(shiodaSubfield K (p ^ ν)) := by
  have := isDomain_fermatSurfaceChartRing_pow_add_one K p hν
  have hζ₁0 : ζ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega), zero_eq_neg] at hζ₁; exact one_ne_zero hζ₁
  have hφ_inj := shiodaFermatChartToRatFunc_injective K p hν hζ₁ hζ₂ hne
  let lift : FractionRing (fermatSurfaceChartRing K (p ^ ν + 1)) →ₐ[K]
      FractionRing (MvPolynomial (Fin 2) K) := IsFractionRing.liftAlgHom hφ_inj
  have hrange : lift.fieldRange = shiodaSubfield K (p ^ ν) := by
    rw [← adjoin_range_shiodaFermatParam K p hν hζ₁0 hne]; apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      obtain ⟨a, b, -, rfl⟩ :=
        IsFractionRing.div_surjective (A := fermatSurfaceChartRing K (p ^ ν + 1)) f
      obtain ⟨Pa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨Pb, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hl (P) : lift (algebraMap (fermatSurfaceChartRing K (p ^ ν + 1)) _
          (Ideal.Quotient.mk _ P)) = aeval (shiodaFermatParam K (p ^ ν) ζ₁ ζ₂) P :=
        IsFractionRing.lift_algebraMap hφ_inj _
      change lift (algebraMap _ _ _ / algebraMap _ _ _) ∈ _; rw [map_div₀, hl Pa, hl Pb]
      exact div_mem (aeval_mem_adjoin_range _ Pa) (aeval_mem_adjoin_range _ Pb)
    · rw [adjoin_le_iff]; rintro _ ⟨j, rfl⟩
      refine ⟨algebraMap (fermatSurfaceChartRing K (p ^ ν + 1)) _ (Ideal.Quotient.mk _ (X j)), ?_⟩
      exact (IsFractionRing.lift_algebraMap hφ_inj (Ideal.Quotient.mk _ (X j))).trans (aeval_X _ j)
  exact lift.equivFieldRange.trans (equivOfEq hrange)

/-- On elements coming from `fermatSurfaceChartRing K (p ^ ν + 1)`, `shiodaFermatFractionAlgEquiv`
agrees with `shiodaFermatChartToRatFunc` in `FractionRing (MvPolynomial (Fin 2) K)`. -/
@[simp, grind =] theorem coe_shiodaFermatFractionAlgEquiv_algebraMap {ν : ℕ} (hν : 1 ≤ ν)
    {ζ₁ ζ₂ : K} (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1)
    (q : fermatSurfaceChartRing K (p ^ ν + 1)) :
    (shiodaFermatFractionAlgEquiv K p hν hζ₁ hζ₂ hne
      (algebraMap (fermatSurfaceChartRing K (p ^ ν + 1))
        (FractionRing (fermatSurfaceChartRing K (p ^ ν + 1))) q) :
      FractionRing (MvPolynomial (Fin 2) K)) = shiodaFermatChartToRatFunc K p hν hζ₁ hζ₂ hne q := by
  have := isDomain_fermatSurfaceChartRing_pow_add_one K p hν
  simp [shiodaFermatFractionAlgEquiv]

/-- The inverse of `shiodaFermatFractionAlgEquiv` sends the `j`-th generator
`shiodaFermatParam K (p ^ ν) ζ₁ ζ₂ j` back to the image of `X j`. -/
@[simp, grind =] theorem shiodaFermatFractionAlgEquiv_symm_shiodaFermatParam {ν : ℕ} (hν : 1 ≤ ν)
    {ζ₁ ζ₂ : K} (hζ₁ : ζ₁ ^ (p ^ ν + 1) = -1) (hζ₂ : ζ₂ ^ (p ^ ν + 1) = 1) (hne : ζ₂ ≠ 1)
    (j : Fin 3) (hj : shiodaFermatParam K (p ^ ν) ζ₁ ζ₂ j ∈ shiodaSubfield K (p ^ ν)) :
    (shiodaFermatFractionAlgEquiv K p hν hζ₁ hζ₂ hne).symm ⟨_, hj⟩ =
      algebraMap (fermatSurfaceChartRing K (p ^ ν + 1))
        (FractionRing (fermatSurfaceChartRing K (p ^ ν + 1))) (Ideal.Quotient.mk _ (X j)) :=
  (shiodaFermatFractionAlgEquiv K p hν hζ₁ hζ₂ hne).injective <| by
    rw [AlgEquiv.apply_symm_apply]; ext; simp

/-- When `p % 4 = 3`, `(4 : K) ≠ 0` and `fermatQuarticChartRing K` is an integral domain. -/
theorem isDomain_fermatQuarticChartRing_of_mod_four_eq_three (hp4 : p % 4 = 3) :
    ((4 : ℕ) : K) ≠ 0 ∧ IsDomain (fermatQuarticChartRing K) := by
  have h4 : ((4 : ℕ) : K) ≠ 0 := fun h40 ↦ by
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
      (show p ∣ 2 ^ 2 from (CharP.cast_eq_zero_iff K p 4).mp h40) with ⟨i, hi, rfl⟩
    interval_cases i <;> simp_all
  have := isDomain_fermatSurfaceChartRing K (by decide) h4
  exact ⟨h4, (Ideal.quotientEquivAlgOfEq K (by rw [fermatSurfaceChartPoly_four]) :
    fermatQuarticChartRing K ≃ₐ[K] fermatSurfaceChartRing K 4).toMulEquiv.isDomain⟩

/-- Root identities at `p % 4 = 3`: `4 * ((p + 1) / 4) = p ^ 1 + 1` and `(-1 : K) ≠ 1`. -/
theorem mod_four_eq_three_pow_and_neg_one (hp4 : p % 4 = 3) :
    4 * ((p + 1) / 4) = p ^ 1 + 1 ∧ (-1 : K) ^ (p ^ 1 + 1) = 1 ∧ (-1 : K) ≠ 1 :=
  have : p.Prime := Fact.out
  ⟨by rw [pow_one]; omega,
    (show Even (p ^ 1 + 1) by rw [pow_one, even_iff_two_dvd]; omega).neg_one_pow,
    fun h ↦ absurd (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff K p 2).mp (by linear_combination -h))) (by omega)⟩

/-- When `p % 4 = 3` and `ζ₁^(p + 1) = -1`, `fermatPowerCoverAlgHom K 4 ((p + 1) / 4)` injects. -/
theorem fermatPowerCoverAlgHom_four_injective (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) : Function.Injective (fermatPowerCoverAlgHom K 4 ((p + 1) / 4)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hmul, hζ₂', hne⟩ := mod_four_eq_three_pow_and_neg_one K p hp4
  have hζ₁' : ζ₁ ^ (p ^ 1 + 1) = -1 := by simpa using hζ₁
  have hζ₁0 : ζ₁ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by omega), zero_eq_neg] at hζ₁; exact one_ne_zero hζ₁
  let k := (p + 1) / 4
  let e_deg : fermatSurfaceChartRing K (4 * k) ≃ₐ[K] fermatSurfaceChartRing K (p ^ 1 + 1) :=
    Ideal.quotientEquivAlgOfEq K (by rw [hmul])
  let φ := shiodaFermatChartToRatFunc K p le_rfl hζ₁' hζ₂' hne
  let θ := φ.comp (e_deg.toAlgHom.comp (fermatPowerCoverAlgHom K 4 k))
  suffices hθ : Function.Injective θ from Function.Injective.of_comp (f := φ.comp e_deg.toAlgHom) hθ
  let Rngθ : Set (FractionRing (MvPolynomial (Fin 2) K)) := (θ.range : Set _)
  let E : IntermediateField K (FractionRing (MvPolynomial (Fin 2) K)) := adjoin K Rngθ
  let L := shiodaSubfield K (p ^ 1); let Y := shiodaFermatParam K (p ^ 1) ζ₁ (-1)
  have hL_eq : adjoin K (Set.range Y) = L := adjoin_range_shiodaFermatParam K p le_rfl hζ₁0 hne
  have hEL : E ≤ L := by
    change adjoin K Rngθ ≤ L; rw [adjoin_le_iff, ← hL_eq]; rintro _ ⟨q, rfl⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e_deg (fermatPowerCoverAlgHom K 4 k q))
    have hq_eq : θ q = aeval Y r := by
      change φ (e_deg (fermatPowerCoverAlgHom K 4 k q)) = _; rw [← hr]; rfl
    exact hq_eq ▸ aeval_mem_adjoin_range Y r
  have hpow (j : Fin 3) : Y j ^ k ∈ E := by
    refine subset_adjoin K Rngθ ⟨Ideal.Quotient.mk _ (X j), ?_⟩
    change φ (e_deg (fermatPowerCoverAlgHom K 4 k (Ideal.Quotient.mk _ (X j)))) = Y j ^ k
    rw [fermatPowerCoverAlgHom_mk_X]
    have he : e_deg (Ideal.Quotient.mk _ (X j ^ k)) = Ideal.Quotient.mk _ (X j ^ k) := rfl
    rw [he, shiodaFermatChartToRatFunc_mk, map_pow, aeval_X]
  let L_E : IntermediateField ↥E (FractionRing (MvPolynomial (Fin 2) K)) := extendScalars hEL
  have hY_L (j : Fin 3) : Y j ∈ L := hL_eq ▸ subset_adjoin K (Set.range Y) ⟨j, rfl⟩
  let Y' : Fin 3 → ↥L_E := fun j ↦ ⟨Y j, hY_L j⟩
  have hgen : adjoin ↥E (Set.range Y') = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    have hsub : adjoin K (Set.range Y) ≤
        ((adjoin ↥E (Set.range Y')).map L_E.val).restrictScalars K :=
      adjoin_le_iff.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨Y' j, subset_adjoin ↥E (Set.range Y') ⟨j, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hsub (show z ∈ adjoin K (Set.range Y) by rwa [hL_eq])
    exact (Subtype.ext hyz : y = ⟨z, hz⟩) ▸ hy
  have : FiniteDimensional ↥E ↥(adjoin ↥E (Set.range Y')) :=
    finiteDimensional_adjoin fun _ ⟨j, hj⟩ ↦ hj ▸
      ⟨Polynomial.X ^ k - Polynomial.C ⟨Y j ^ k, hpow j⟩, Polynomial.monic_X_pow_sub_C _ (by omega),
        Subtype.ext (by simp [Y', Polynomial.eval₂_sub, Polynomial.eval₂_X_pow])⟩
  have := Module.Finite.equiv (equivOfEq hgen |>.trans topEquiv).toLinearEquiv
  exact injective_quotient_algHom_of_irreducible_of_trdeg_two
    (irreducible_fermatSurfaceChartPoly K (by decide)
      (isDomain_fermatQuarticChartRing_of_mod_four_eq_three K p hp4).1) θ
    ((trdeg_eq_of_finite (K := K) (E := ↥E) (F := ↥L_E)).trans (trdeg_shiodaSubfield K p le_rfl))

/-- `K`-algebra map `fermatQuarticChartRing K →ₐ[K] K(s, w)` when `p % 4 = 3`. -/
noncomputable def fermatQuarticChartToRatFunc (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) :
    fermatQuarticChartRing K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let h := mod_four_eq_three_pow_and_neg_one K p hp4
  let hζ₁' : ζ₁ ^ (p ^ 1 + 1) = -1 := by simpa using hζ₁
  let e4 : fermatQuarticChartRing K ≃ₐ[K] fermatSurfaceChartRing K 4 :=
    Ideal.quotientEquivAlgOfEq K (by rw [fermatSurfaceChartPoly_four])
  let e_deg : fermatSurfaceChartRing K (4 * ((p + 1) / 4)) ≃ₐ[K]
      fermatSurfaceChartRing K (p ^ 1 + 1) := Ideal.quotientEquivAlgOfEq K (by rw [h.1])
  (shiodaFermatChartToRatFunc K p le_rfl hζ₁' h.2.1 h.2.2).comp
    (e_deg.toAlgHom.comp ((fermatPowerCoverAlgHom K 4 ((p + 1) / 4)).comp e4.toAlgHom))

/-- Evaluation of `fermatQuarticChartToRatFunc` on a quotient class `P` modulo `f_4` via
`shiodaFermatParam K p ζ₁ (-1) j ^ ((p + 1) / 4)`. -/
@[simp, grind =] theorem fermatQuarticChartToRatFunc_mk (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) (P : MvPolynomial (Fin 3) K) :
    fermatQuarticChartToRatFunc K p hp4 hζ₁
      (Ideal.Quotient.mk (Ideal.span {fermatQuarticChartPoly K}) P) =
      aeval (fun j : Fin 3 ↦ shiodaFermatParam K p ζ₁ (-1) j ^ ((p + 1) / 4)) P := by
  let h := mod_four_eq_three_pow_and_neg_one K p hp4
  let hζ₁' : ζ₁ ^ (p ^ 1 + 1) = -1 := by simpa using hζ₁
  let e4 : fermatQuarticChartRing K ≃ₐ[K] fermatSurfaceChartRing K 4 :=
    Ideal.quotientEquivAlgOfEq K (by rw [fermatSurfaceChartPoly_four])
  let e_deg : fermatSurfaceChartRing K (4 * ((p + 1) / 4)) ≃ₐ[K]
      fermatSurfaceChartRing K (p ^ 1 + 1) := Ideal.quotientEquivAlgOfEq K (by rw [h.1])
  have he4 : e4 (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ P := rfl
  change ((shiodaFermatChartToRatFunc K p le_rfl hζ₁' h.2.1 h.2.2).comp e_deg.toAlgHom)
    (fermatPowerCoverAlgHom K 4 ((p + 1) / 4) (e4 (Ideal.Quotient.mk _ P))) = _
  rw [he4, fermatPowerCoverAlgHom_mk, ← AlgHom.comp_apply, comp_aeval]; congr 2; ext j
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have he : e_deg (Ideal.Quotient.mk _ (X j ^ ((p + 1) / 4))) =
      Ideal.Quotient.mk _ (X j ^ ((p + 1) / 4)) := rfl
  rw [he, shiodaFermatChartToRatFunc_mk, map_pow, aeval_X, pow_one]

/-- `fermatQuarticChartToRatFunc` is injective. -/
theorem fermatQuarticChartToRatFunc_injective (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) : Function.Injective (fermatQuarticChartToRatFunc K p hp4 hζ₁) := by
  let h := mod_four_eq_three_pow_and_neg_one K p hp4
  let hζ₁' : ζ₁ ^ (p ^ 1 + 1) = -1 := by simpa using hζ₁
  let e4 : fermatQuarticChartRing K ≃ₐ[K] fermatSurfaceChartRing K 4 :=
    Ideal.quotientEquivAlgOfEq K (by rw [fermatSurfaceChartPoly_four])
  let e_deg : fermatSurfaceChartRing K (4 * ((p + 1) / 4)) ≃ₐ[K]
      fermatSurfaceChartRing K (p ^ 1 + 1) := Ideal.quotientEquivAlgOfEq K (by rw [h.1])
  exact (shiodaFermatChartToRatFunc_injective K p le_rfl hζ₁' h.2.1 h.2.2).comp
    (e_deg.injective.comp ((fermatPowerCoverAlgHom_four_injective K p hp4 hζ₁).comp e4.injective))

/-- `K`-embedding `FractionRing (fermatQuarticChartRing K) →ₐ[K] K(s, w)` when `p % 4 = 3`. -/
noncomputable def fermatQuarticFractionToRatFunc (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) :
    FractionRing (fermatQuarticChartRing K) →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) := by
  have := (isDomain_fermatQuarticChartRing_of_mod_four_eq_three K p hp4).2
  exact IsFractionRing.liftAlgHom (fermatQuarticChartToRatFunc_injective K p hp4 hζ₁)

/-- On elements coming from `fermatQuarticChartRing K`, `fermatQuarticFractionToRatFunc` agrees
with `fermatQuarticChartToRatFunc`. -/
@[simp, grind =] theorem fermatQuarticFractionToRatFunc_algebraMap (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) (q : fermatQuarticChartRing K) :
    fermatQuarticFractionToRatFunc K p hp4 hζ₁
      (algebraMap (fermatQuarticChartRing K) (FractionRing (fermatQuarticChartRing K)) q) =
      fermatQuarticChartToRatFunc K p hp4 hζ₁ q := by
  have := (isDomain_fermatQuarticChartRing_of_mod_four_eq_three K p hp4).2
  simp [fermatQuarticFractionToRatFunc]

/-- `fermatQuarticFractionToRatFunc` is injective. -/
theorem fermatQuarticFractionToRatFunc_injective (hp4 : p % 4 = 3) {ζ₁ : K}
    (hζ₁ : ζ₁ ^ (p + 1) = -1) : Function.Injective (fermatQuarticFractionToRatFunc K p hp4 hζ₁) :=
  let := (isDomain_fermatQuarticChartRing_of_mod_four_eq_three K p hp4).2
  (fermatQuarticFractionToRatFunc K p hp4 hζ₁).injective
end FieldCharP
end IrreducibilityAndQuarticEmbedding
end AlgebraicGeometry
