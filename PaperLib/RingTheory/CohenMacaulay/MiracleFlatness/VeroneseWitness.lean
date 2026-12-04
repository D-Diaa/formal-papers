module

public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.CohenMacaulay.MiracleFlatness.HochsterEagon
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.Ideal.Cotangent.Localization
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.RegularLocalRing.Descent

/-!
# Quadratic Veronese Quadric Cone Witness and Sharpness of Hironaka Base Regularity

This module constructs the quadratic Veronese quadric cone invariant subring
`ℚ[X₀, X₁]^{ℤˣ} = ℚ[X₀², X₀ X₁, X₁²] ⊆ ℚ[X₀, X₁]`, proving that it is a `2`-dimensional
integrally closed Cohen–Macaulay domain whose localization at the origin ideal `(X₀², X₀ X₁, X₁²)`
has Krull dimension `2` and Zariski cotangent dimension `3`, hence is neither regular nor flat (nor
projective) as a base for the module-finite regular algebra `ℚ[X₀, X₁]`. This witnesses both the
Hochster–Eagon invariant-ring theorem and the sharpness of base regularity in Hironaka's miracle
flatness criterion.

## Main declarations

- `MvPolynomial.instMulSemiringActionIntUnits`, `MvPolynomial.intUnits_smul_X`,
  `MvPolynomial.intUnits_smul_C`: sign-change `ℤˣ`-action on `MvPolynomial σ R`.
- `MvPolynomial.veroneseQuadricCone`, `MvPolynomial.mem_veroneseQuadricCone_iff`,
  `MvPolynomial.veroneseQuadric₀`, `MvPolynomial.veroneseQuadric₁`, `MvPolynomial.veroneseQuadric₂`,
  `MvPolynomial.adjoin_quadrics_eq_veroneseQuadricCone`,
  `MvPolynomial.instFiniteVeroneseQuadricCone`,
  `MvPolynomial.instIsCohenMacaulayVeroneseQuadricCone`,
  `MvPolynomial.ringKrullDim_veroneseQuadricCone`,
  `MvPolynomial.instIsIntegrallyClosedVeroneseQuadricCone`: the quadratic Veronese quadric cone
  subring and its algebraic and Cohen–Macaulay invariants.
- `MvPolynomial.veroneseOriginIdeal`, `MvPolynomial.veroneseOriginIdeal_eq_ker_constantCoeff`,
  `MvPolynomial.instIsMaximalVeroneseOriginIdeal`,
  `MvPolynomial.ringKrullDim_localization_veroneseOriginIdeal`,
  `MvPolynomial.finrank_cotangent_veroneseOriginIdeal`,
  `MvPolynomial.finrank_cotangentSpace_veroneseOriginIdeal`,
  `MvPolynomial.not_isRegularLocalRing_localization_veroneseOriginIdeal`,
  `MvPolynomial.not_isRegularRing_veroneseQuadricCone`,
  `MvPolynomial.not_flat_veroneseQuadricCone_mvPolynomial`,
  `MvPolynomial.not_projective_veroneseQuadricCone_mvPolynomial`,
  `MvPolynomial.veroneseQuadricCone_hochster_eagon_witness`: vertex singularity, failure of
  regularity and flatness, and bundled Hochster–Eagon / Hironaka sharpness witness.
-/

@[expose] public section

open IsLocalRing

/-! ### Quadratic Veronese quadric cone witness and sharpness of Hironaka base regularity -/

section LocalCotangentHelpers

private lemma card_le_finrank_cotangentSpace_localization_of_sum_mul_mem_sq
    {V : Type*} [CommRing V] [IsNoetherianRing V] (m₀ : Ideal V) [m₀.IsMaximal]
    {ι : Type*} [Fintype ι] (x : ι → m₀)
    (hrel : ∀ c : ι → V, ∑ i, c i * (x i : V) ∈ m₀ ^ 2 → ∀ i, c i ∈ m₀) :
    Fintype.card ι ≤
      Module.finrank (ResidueField (Localization.AtPrime m₀))
        (CotangentSpace (Localization.AtPrime m₀)) := by
  rw [← Ideal.finrank_cotangent_eq_finrank_cotangentSpace m₀ (Localization.AtPrime m₀)]
  have : Module.Finite V m₀.Cotangent :=
    .of_surjective m₀.toCotangent (Ideal.toCotangent_surjective m₀)
  have : Module.Finite (V ⧸ m₀) m₀.Cotangent := .of_restrictScalars_finite V _ _
  exact ((Ideal.linearIndependent_toCotangent_iff m₀ x).mpr hrel).fintype_card_le_finrank

private lemma faithfullyFlat_of_flat_of_isIntegral_of_faithfulSMul {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    [Module.Flat R S] : Module.FaithfullyFlat R S := by
  rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
  refine ⟨inferInstance, fun I hI htop ↦ hI ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at htop
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S ⟨m, hm.isPrime⟩
  have hIP : I.map (algebraMap R S) ≤ P.asIdeal :=
    Ideal.map_le_iff_le_comap.mpr (hIm.trans (congrArg PrimeSpectrum.asIdeal hP).symm.le)
  exact False.elim (P.isPrime.ne_top (top_le_iff.mp (htop ▸ hIP)))

end LocalCotangentHelpers

namespace MvPolynomial

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Coordinate-scaling `MulSemiringAction` of `ℤˣ = {1, -1}` on `MvPolynomial σ R`, where `-1` maps
`X i ↦ -X i` (`(-1) • f(X₀, X₁) = f(-X₀, -X₁)`) and fixes `R`. -/
noncomputable scoped instance instMulSemiringActionIntUnits {σ R : Type*} [CommRing R] :
    MulSemiringAction ℤˣ (MvPolynomial σ R) where
  smul u f := aeval (fun i ↦ C ((u : ℤ) : R) * X i) f
  one_smul f := by
    have hfun : (fun i : σ ↦ C (((1 : ℤˣ) : ℤ) : R) * X i) = X := by funext i; simp
    change aeval (fun i : σ ↦ C (((1 : ℤˣ) : ℤ) : R) * X i) f = f
    rw [hfun]; exact aeval_X_left_apply f
  mul_smul u v f := by
    change aeval _ f = aeval _ (aeval _ f)
    rw [← AlgHom.comp_apply]
    refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
    simp only [AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      Units.val_mul, Int.cast_mul]
    ring
  smul_zero _ := map_zero _
  smul_add _ f g := map_add _ f g
  smul_one _ := map_one _
  smul_mul _ f g := map_mul _ f g

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Action of `u : ℤˣ` on a polynomial indeterminate `X i` multiplies by `(u : R)`. -/
@[simp, grind =] theorem intUnits_smul_X {σ R : Type*} [CommRing R] (u : ℤˣ) (i : σ) :
    u • (X i : MvPolynomial σ R) = C ((u : ℤ) : R) * X i := aeval_X _ i

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The sign-change `ℤˣ`-action fixes constant polynomials `C c`. -/
@[simp, grind =] theorem intUnits_smul_C {σ R : Type*} [CommRing R] (u : ℤˣ) (c : R) :
    u • (C c : MvPolynomial σ R) = C c := by change aeval _ (C c) = C c; simp

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
private lemma intUnits_smul_monomial_fin2 {R : Type*} [CommRing R] (u : ℤˣ)
    (d : Fin 2 →₀ ℕ) (c : R) :
    u • (monomial d c : MvPolynomial (Fin 2) R) =
      monomial d (((u : ℤ) : R) ^ (d 0 + d 1) * c) := by
  have hmon : ∀ r : R, (monomial d r : MvPolynomial (Fin 2) R) =
      C r * (X 0 ^ d 0 * X 1 ^ d 1) := fun r ↦ by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hmon c, hmon, smul_mul', smul_mul', smul_pow', smul_pow', intUnits_smul_C,
    intUnits_smul_X, intUnits_smul_X, mul_pow, mul_pow, ← map_pow, ← map_pow, pow_add,
    map_mul, map_mul]; ring

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- **The quadratic Veronese quadric cone invariant subring**
`ℚ[X₀, X₁]^{ℤˣ} = ℚ[X₀², X₀ X₁, X₁²] ⊆ ℚ[X₀, X₁]`, coordinate ring of the affine quadric cone
`U W = V²` in `𝔸³_ℚ`. -/
noncomputable def veroneseQuadricCone : Subring (MvPolynomial (Fin 2) ℚ) :=
  FixedPoints.subring (MvPolynomial (Fin 2) ℚ) ℤˣ

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Definitional unfolding of `veroneseQuadricCone` as the `ℤˣ`-invariant subring of
`MvPolynomial (Fin 2) ℚ`. -/
theorem veroneseQuadricCone_def :
    veroneseQuadricCone = FixedPoints.subring (MvPolynomial (Fin 2) ℚ) ℤˣ := rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- A polynomial `f ∈ ℚ[X₀, X₁]` belongs to `veroneseQuadricCone` if and only if every monomial of
odd total degree `d 0 + d 1` has zero coefficient in `f`. -/
theorem mem_veroneseQuadricCone_iff (f : MvPolynomial (Fin 2) ℚ) :
    f ∈ veroneseQuadricCone ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → f.coeff d = 0 := by
  have hsign1 : (((-1 : ℤˣ) : ℤ) : ℚ) = -1 := by simp
  refine ⟨fun hf d hodd ↦ ?_, fun hcoeff u ↦ ?_⟩
  · have hneg : (-1 : ℤˣ) • f = f := hf (-1)
    have h1 : ((-1 : ℤˣ) • f).coeff d = (-1 : ℚ) ^ (d 0 + d 1) * f.coeff d := by
      classical
      conv_lhs => rw [f.as_sum, Finset.smul_sum]
      rw [coeff_sum]
      have hterm : ∀ b : Fin 2 →₀ ℕ,
          ((-1 : ℤˣ) • monomial b (f.coeff b)).coeff d =
            if b = d then (-1 : ℚ) ^ (d 0 + d 1) * f.coeff d else 0 := fun b ↦ by
        rw [intUnits_smul_monomial_fin2, hsign1, coeff_monomial]
        split_ifs with hbd <;> [subst hbd; skip] <;> rfl
      simp_rw [hterm]
      by_cases hd : d ∈ f.support
      · rw [Finset.sum_eq_single d (fun b _ hbd ↦ ite_eq_right_iff.mpr fun h ↦ (hbd h).elim)
          (fun h ↦ (h hd).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      · rw [Finset.sum_eq_zero
          (fun b hb ↦ ite_eq_right_iff.mpr fun (hbd : b = d) ↦ (hd (hbd ▸ hb)).elim),
          notMem_support_iff.mp hd, mul_zero]
    rw [hneg, hodd.neg_one_pow, neg_one_mul] at h1; linarith
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul _ f
    · classical
      conv_lhs => rw [f.as_sum, Finset.smul_sum]
      conv_rhs => rw [f.as_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [intUnits_smul_monomial_fin2, hsign1]
      rcases Nat.even_or_odd (d 0 + d 1) with heven | hodd
      · rw [heven.neg_one_pow, one_mul]
      · rw [hcoeff d hodd, mul_zero, monomial_zero]

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The degree-`2` invariant generator `X₀² ∈ veroneseQuadricCone`. -/
noncomputable def veroneseQuadric₀ : veroneseQuadricCone :=
  ⟨X 0 ^ 2, fun u ↦ by
    rw [smul_pow', intUnits_smul_X, mul_pow, ← map_pow]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Coercion of `veroneseQuadric₀` to `MvPolynomial (Fin 2) ℚ` is `X 0 ^ 2`. -/
@[simp, grind =] theorem coe_veroneseQuadric₀ :
    (veroneseQuadric₀ : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 := rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The degree-`2` invariant generator `X₀ X₁ ∈ veroneseQuadricCone`. -/
noncomputable def veroneseQuadric₁ : veroneseQuadricCone :=
  ⟨X 0 * X 1, fun u ↦ by
    rw [smul_mul', intUnits_smul_X, intUnits_smul_X]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Coercion of `veroneseQuadric₁` to `MvPolynomial (Fin 2) ℚ` is `X 0 * X 1`. -/
@[simp, grind =] theorem coe_veroneseQuadric₁ :
    (veroneseQuadric₁ : MvPolynomial (Fin 2) ℚ) = X 0 * X 1 := rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The degree-`2` invariant generator `X₁² ∈ veroneseQuadricCone`. -/
noncomputable def veroneseQuadric₂ : veroneseQuadricCone :=
  ⟨X 1 ^ 2, fun u ↦ by
    rw [smul_pow', intUnits_smul_X, mul_pow, ← map_pow]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Coercion of `veroneseQuadric₂` to `MvPolynomial (Fin 2) ℚ` is `X 1 ^ 2`. -/
@[simp, grind =] theorem coe_veroneseQuadric₂ :
    (veroneseQuadric₂ : MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 := rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
private lemma monomial_even_factor {d : Fin 2 →₀ ℕ} (heven : Even (d 0 + d 1)) :
    ∃ k₀ k₁ : ℕ,
      ((X 0 : MvPolynomial (Fin 2) ℚ) ^ d 0 * X 1 ^ d 1 =
          ((veroneseQuadric₀ ^ k₀ * veroneseQuadric₂ ^ k₁ : veroneseQuadricCone) :
            MvPolynomial (Fin 2) ℚ) ∧
        d 0 = 2 * k₀ ∧ d 1 = 2 * k₁) ∨
      ((X 0 : MvPolynomial (Fin 2) ℚ) ^ d 0 * X 1 ^ d 1 =
          ((veroneseQuadric₀ ^ k₀ * veroneseQuadric₁ * veroneseQuadric₂ ^ k₁ :
            veroneseQuadricCone) : MvPolynomial (Fin 2) ℚ) ∧
        d 0 = 2 * k₀ + 1 ∧ d 1 = 2 * k₁ + 1) := by
  obtain ⟨m, hm⟩ := heven
  rcases Nat.even_or_odd (d 0) with ⟨k₀, hk₀⟩ | ⟨k₀, hk₀⟩
  · refine ⟨k₀, m - k₀, Or.inl ⟨?_, by omega, by omega⟩⟩
    have hk₀' : d 0 = 2 * k₀ := by omega
    have hk₁ : d 1 = 2 * (m - k₀) := by omega
    simp only [Subring.coe_mul, Subring.coe_pow, coe_veroneseQuadric₀, coe_veroneseQuadric₂]
    rw [hk₀', hk₁, pow_mul, pow_mul]
  · refine ⟨k₀, m - k₀ - 1, Or.inr ⟨?_, hk₀, by omega⟩⟩
    have hk₁ : d 1 = 2 * (m - k₀ - 1) + 1 := by omega
    simp only [Subring.coe_mul, Subring.coe_pow, coe_veroneseQuadric₀, coe_veroneseQuadric₁,
      coe_veroneseQuadric₂]
    rw [hk₀, hk₁, pow_add, pow_one, pow_add, pow_one, pow_mul, pow_mul]; ring

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The invariant subring `veroneseQuadricCone` coincides with the `ℚ`-subalgebra
`ℚ[X₀², X₀ X₁, X₁²]` generated by the three quadratic monomials. -/
theorem adjoin_quadrics_eq_veroneseQuadricCone :
    Subalgebra.toSubring
      (Algebra.adjoin ℚ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) =
      veroneseQuadricCone := by
  let S := MvPolynomial (Fin 2) ℚ
  let A := Algebra.adjoin ℚ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set S)
  refine le_antisymm ?_ (fun f hf ↦ ?_)
  · change ∀ x, x ∈ A → x ∈ veroneseQuadricCone; intro x hx
    refine Algebra.adjoin_induction ?_ (fun q u ↦ by rw [algebraMap_eq]; exact intUnits_smul_C u q)
      (fun _ _ _ _ ↦ veroneseQuadricCone.add_mem) (fun _ _ _ _ ↦ veroneseQuadricCone.mul_mem) hx
    rintro y (rfl | rfl | rfl)
    · exact veroneseQuadric₀.2
    · exact veroneseQuadric₁.2
    · exact veroneseQuadric₂.2
  · classical
    rw [f.as_sum]; refine A.toSubring.sum_mem fun d hd ↦ ?_
    have heven : Even (d 0 + d 1) :=
      (Nat.even_or_odd (d 0 + d 1)).resolve_right fun ho ↦
        notMem_support_iff.mpr ((mem_veroneseQuadricCone_iff f).mp hf d ho) hd
    change monomial d (f.coeff d) ∈ A
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      ← algebraMap_eq]
    refine A.mul_mem (A.algebraMap_mem _) ?_
    have hg0 : (X 0 ^ 2 : S) ∈ A := Algebra.subset_adjoin (by simp)
    have hg01 : (X 0 * X 1 : S) ∈ A := Algebra.subset_adjoin (by simp)
    have hg1 : (X 1 ^ 2 : S) ∈ A := Algebra.subset_adjoin (by simp)
    obtain ⟨k₀, k₁, ⟨heq, _, _⟩ | ⟨heq, _, _⟩⟩ := monomial_even_factor heven
    · rw [heq]; simpa using A.mul_mem (A.pow_mem hg0 k₀) (A.pow_mem hg1 k₁)
    · rw [heq]; simpa using A.mul_mem (A.mul_mem (A.pow_mem hg0 k₀) hg01) (A.pow_mem hg1 k₁)

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `ℚ[X₀, X₁]` is finitely generated as a `veroneseQuadricCone`-module (spanned by
`{1, X₀, X₁}`). -/
scoped instance instFiniteVeroneseQuadricCone :
    Module.Finite veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) := by
  let S := MvPolynomial (Fin 2) ℚ
  let V := veroneseQuadricCone
  suffices hspan : ∀ f : S, f ∈ Submodule.span V ({1, X 0, X 1} : Set S) by
    refine ⟨⟨{1, X 0, X 1}, eq_top_iff.mpr fun f _ ↦ ?_⟩⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hspan f
  intro f
  induction f using MvPolynomial.induction_on with
  | C q =>
    simpa [Subring.smul_def] using Submodule.smul_mem _ (⟨C q, fun u ↦ intUnits_smul_C u q⟩ : V)
      (Submodule.subset_span (Set.mem_insert (1 : S) {X 0, X 1}))
  | add f₁ f₂ hf₁ hf₂ => exact add_mem hf₁ hf₂
  | mul_X p i hp =>
    rw [Submodule.mem_span_insert] at hp ⊢
    obtain ⟨v₀, z, hz, rfl⟩ := hp
    obtain ⟨v₁, v₂, rfl⟩ := Submodule.mem_span_pair.mp hz
    fin_cases i
    · refine ⟨v₁ * veroneseQuadric₀ + v₂ * veroneseQuadric₁, v₀ • X 0,
        Submodule.mem_span_pair.mpr ⟨v₀, 0, by simp⟩, ?_⟩
      simp only [Fin.zero_eta, Subring.smul_def, Subring.coe_add, Subring.coe_mul,
        coe_veroneseQuadric₀, coe_veroneseQuadric₁]; ring
    · refine ⟨v₁ * veroneseQuadric₁ + v₂ * veroneseQuadric₂, v₀ • X 1,
        Submodule.mem_span_pair.mpr ⟨0, v₀, by simp⟩, ?_⟩
      simp only [Fin.mk_one, Subring.smul_def, Subring.coe_add, Subring.coe_mul,
        coe_veroneseQuadric₁, coe_veroneseQuadric₂]; ring

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
private lemma isUnit_card_intUnits_mvPolynomial :
    IsUnit (Nat.card ℤˣ : MvPolynomial (Fin 2) ℚ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units_int,
    show ((2 : ℕ) : MvPolynomial (Fin 2) ℚ) = algebraMap ℚ (MvPolynomial (Fin 2) ℚ) 2 from
      (map_natCast (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) 2).symm]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map _

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- By the Hochster–Eagon theorem, `veroneseQuadricCone` is a Cohen–Macaulay ring. -/
scoped instance instIsCohenMacaulayVeroneseQuadricCone :
    TauCeti.Ring.IsCohenMacaulay veroneseQuadricCone :=
  MulSemiringAction.isCohenMacaulay_fixedPoints ℤˣ (MvPolynomial (Fin 2) ℚ)
    isUnit_card_intUnits_mvPolynomial

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `veroneseQuadricCone` has Krull dimension `2`. -/
theorem ringKrullDim_veroneseQuadricCone :
    ringKrullDim veroneseQuadricCone = 2 := by
  rw [veroneseQuadricCone_def, MulSemiringAction.ringKrullDim_fixedPoints_eq,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]; rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `veroneseQuadricCone` is an integrally closed domain. -/
scoped instance instIsIntegrallyClosedVeroneseQuadricCone :
    IsIntegrallyClosed veroneseQuadricCone :=
  MulSemiringAction.isIntegrallyClosed_fixedPoints ℤˣ (MvPolynomial (Fin 2) ℚ)

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- **The homogeneous origin ideal** `𝔪₀ := (X₀², X₀ X₁, X₁²) ⊆ veroneseQuadricCone` generated by
the three quadratic monomials. -/
noncomputable def veroneseOriginIdeal : Ideal veroneseQuadricCone :=
  Ideal.span {veroneseQuadric₀, veroneseQuadric₁, veroneseQuadric₂}

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Definitional unfolding of `veroneseOriginIdeal` as the ideal generated by
`veroneseQuadric₀`, `veroneseQuadric₁`, and `veroneseQuadric₂`. -/
theorem veroneseOriginIdeal_def :
    veroneseOriginIdeal = Ideal.span {veroneseQuadric₀, veroneseQuadric₁, veroneseQuadric₂} := rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `veroneseOriginIdeal` coincides with the kernel of evaluation at `(0, 0)` (`constantCoeff`)
restricted to `veroneseQuadricCone`. -/
theorem veroneseOriginIdeal_eq_ker_constantCoeff :
    veroneseOriginIdeal =
      RingHom.ker ((constantCoeff (σ := Fin 2) (R := ℚ)).comp veroneseQuadricCone.subtype) := by
  refine le_antisymm ?_ (fun v hv ↦ ?_)
  · rw [veroneseOriginIdeal_def, Ideal.span_le]
    rintro x (rfl | rfl | rfl) <;>
      simp [RingHom.mem_ker, coe_veroneseQuadric₀, coe_veroneseQuadric₁, coe_veroneseQuadric₂]
  · have hvA : (v : MvPolynomial (Fin 2) ℚ) ∈
        Algebra.adjoin ℚ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) := by
      change (v : MvPolynomial (Fin 2) ℚ) ∈
        (Algebra.adjoin ℚ ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set _)).toSubring
      rw [adjoin_quadrics_eq_veroneseQuadricCone]; exact v.2
    have hsub : ∀ p ∈ Algebra.adjoin ℚ
        ({X 0 ^ 2, X 0 * X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)),
        ∃ hp : p - C (constantCoeff p) ∈ veroneseQuadricCone,
          (⟨p - C (constantCoeff p), hp⟩ : veroneseQuadricCone) ∈ veroneseOriginIdeal := by
      intro p hp
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
      · rintro y (rfl | rfl | rfl)
        · have h0 : X (0 : Fin 2) ^ 2 - C (constantCoeff (X (0 : Fin 2) ^ 2)) =
              (veroneseQuadric₀ : MvPolynomial (Fin 2) ℚ) := by simp [coe_veroneseQuadric₀]
          refine ⟨h0.symm ▸ veroneseQuadric₀.2, ?_⟩
          exact (show (⟨_, _⟩ : veroneseQuadricCone) = veroneseQuadric₀ from Subtype.ext h0).symm ▸
            Ideal.subset_span (by simp)
        · have h1 : X (0 : Fin 2) * X 1 - C (constantCoeff (X (0 : Fin 2) * X 1)) =
              (veroneseQuadric₁ : MvPolynomial (Fin 2) ℚ) := by simp [coe_veroneseQuadric₁]
          refine ⟨h1.symm ▸ veroneseQuadric₁.2, ?_⟩
          exact (show (⟨_, _⟩ : veroneseQuadricCone) = veroneseQuadric₁ from Subtype.ext h1).symm ▸
            Ideal.subset_span (by simp)
        · have h2 : X (1 : Fin 2) ^ 2 - C (constantCoeff (X (1 : Fin 2) ^ 2)) =
              (veroneseQuadric₂ : MvPolynomial (Fin 2) ℚ) := by simp [coe_veroneseQuadric₂]
          refine ⟨h2.symm ▸ veroneseQuadric₂.2, ?_⟩
          exact (show (⟨_, _⟩ : veroneseQuadricCone) = veroneseQuadric₂ from Subtype.ext h2).symm ▸
            Ideal.subset_span (by simp)
      · intro q; refine ⟨by simp [algebraMap_eq], ?_⟩
        exact (show (⟨algebraMap ℚ _ q - C (constantCoeff (algebraMap ℚ _ q)), _⟩ :
          veroneseQuadricCone) = 0 by ext1; simp [algebraMap_eq]) ▸ veroneseOriginIdeal.zero_mem
      · rintro f g _ _ ⟨hfV, hfI⟩ ⟨hgV, hgI⟩
        refine ⟨by simpa only [map_add, add_sub_add_comm] using add_mem hfV hgV, ?_⟩
        exact (show (⟨f + g - C (constantCoeff (f + g)), _⟩ : veroneseQuadricCone) =
          ⟨f - C (constantCoeff f), hfV⟩ + ⟨g - C (constantCoeff g), hgV⟩ by
            ext1; simp only [Subring.coe_add, map_add]; ring) ▸
          veroneseOriginIdeal.add_mem hfI hgI
      · rintro f g hfA _ ⟨hfV, hfI⟩ ⟨hgV, hgI⟩
        have hf_mem : f ∈ veroneseQuadricCone :=
          adjoin_quadrics_eq_veroneseQuadricCone ▸ (hfA : f ∈ (Algebra.adjoin ℚ _).toSubring)
        have hcg_mem : C (constantCoeff g) ∈ veroneseQuadricCone := fun u ↦ intUnits_smul_C u _
        have hfg_eq : f * g - C (constantCoeff (f * g)) =
            f * (g - C (constantCoeff g)) + (f - C (constantCoeff f)) * C (constantCoeff g) := by
          rw [map_mul, map_mul]; ring
        refine ⟨hfg_eq ▸ add_mem (mul_mem hf_mem hgV) (mul_mem hfV hcg_mem), ?_⟩
        exact (show (⟨f * g - C (constantCoeff (f * g)), _⟩ : veroneseQuadricCone) =
          ⟨f, hf_mem⟩ * ⟨g - C (constantCoeff g), hgV⟩ +
            ⟨f - C (constantCoeff f), hfV⟩ * ⟨C (constantCoeff g), hcg_mem⟩ by
              ext1; exact hfg_eq) ▸ veroneseOriginIdeal.add_mem
          (Ideal.mul_mem_left _ _ hgI) (Ideal.mul_mem_right _ _ hfI)
    obtain ⟨hp, hpI⟩ := hsub v.1 hvA
    have hv0 : constantCoeff (v : MvPolynomial (Fin 2) ℚ) = 0 := RingHom.mem_ker.mp hv
    exact (show v = ⟨v.1 - C (constantCoeff v.1), hp⟩ by ext1; simp [hv0]) ▸ hpI

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `veroneseOriginIdeal` is a maximal ideal of `veroneseQuadricCone` (with quotient `≅ ℚ`). -/
scoped instance instIsMaximalVeroneseOriginIdeal : veroneseOriginIdeal.IsMaximal := by
  rw [veroneseOriginIdeal_eq_ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective _ fun q ↦
    ⟨⟨C q, fun u ↦ intUnits_smul_C u q⟩, by simp⟩

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Localization of `veroneseQuadricCone` at `veroneseOriginIdeal` has exact Krull dimension `2`. -/
theorem ringKrullDim_localization_veroneseOriginIdeal :
    ringKrullDim (Localization.AtPrime veroneseOriginIdeal) = 2 := by
  let M : Ideal (MvPolynomial (Fin 2) ℚ) := idealOfVars (Fin 2) ℚ
  have hunder : M.under veroneseQuadricCone = veroneseOriginIdeal := by
    rw [veroneseOriginIdeal_eq_ker_constantCoeff]
    ext v; simp [M, ← ker_constantCoeff, Ideal.under_def, RingHom.mem_ker]; rfl
  have hM_comap : M = (⊥ : Ideal ℚ).comap (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    rw [← RingHom.ker_eq_comap_bot, ker_constantCoeff]
  have hM_ht : M.height = 2 := by
    rw [hM_comap, Ideal.height_comap_mvPolynomial_constantCoeff (⊥ : Ideal ℚ),
      Ideal.height_bot, zero_add, Nat.card_fin]; rfl
  have hht_eq : M.height = (M.under veroneseQuadricCone).height :=
    MulSemiringAction.height_eq_height_under_fixedPoints ℤˣ (MvPolynomial (Fin 2) ℚ) M
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height veroneseOriginIdeal, ← hunder, ← hht_eq, hM_ht]
  rfl

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
private lemma coeff_mul_monomial_one_deg2 (f : MvPolynomial (Fin 2) ℚ) (e d : Fin 2 →₀ ℕ) :
    (f * monomial e 1).coeff d = if e ≤ d then f.coeff (d - e) else 0 := by
  classical rw [coeff_mul_monomial']; split_ifs <;> simp

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
private lemma quadric_eq_monomial :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 0 2) 1 ∧
      (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 ∧
      (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 1 2) 1 :=
  ⟨by rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add],
   by rw [X, X, monomial_mul_monomial, one_mul],
   by rw [sq, X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]⟩

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The Zariski cotangent space `𝔪₀ / 𝔪₀²` of `veroneseQuadricCone` at `veroneseOriginIdeal` has
exact dimension `3` over `veroneseQuadricCone ⧸ veroneseOriginIdeal`. -/
theorem finrank_cotangent_veroneseOriginIdeal :
    Module.finrank (veroneseQuadricCone ⧸ veroneseOriginIdeal)
      veroneseOriginIdeal.Cotangent = 3 := by
  have : IsNoetherianRing veroneseQuadricCone :=
    MulSemiringAction.isNoetherianRing_fixedPoints ℤˣ (MvPolynomial (Fin 2) ℚ)
      isUnit_card_intUnits_mvPolynomial
  let u : Fin 3 → veroneseOriginIdeal :=
    ![⟨veroneseQuadric₀, Ideal.subset_span (by simp)⟩,
      ⟨veroneseQuadric₁, Ideal.subset_span (by simp)⟩,
      ⟨veroneseQuadric₂, Ideal.subset_span (by simp)⟩]
  refine le_antisymm ?_ ?_
  · refine (finrank_le_of_span_eq_top (v := fun i ↦ veroneseOriginIdeal.toCotangent (u i)) ?_).trans
      (by simp)
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective veroneseOriginIdeal x
    have hy : (y : veroneseQuadricCone) ∈
        Ideal.span {veroneseQuadric₀, veroneseQuadric₁, veroneseQuadric₂} := y.2
    have hmem : ∀ z ∈ Ideal.span {veroneseQuadric₀, veroneseQuadric₁, veroneseQuadric₂},
        ∀ hz : z ∈ veroneseOriginIdeal,
          veroneseOriginIdeal.toCotangent ⟨z, hz⟩ ∈
            Submodule.span (veroneseQuadricCone ⧸ veroneseOriginIdeal)
              (Set.range fun i ↦ veroneseOriginIdeal.toCotangent (u i)) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro w (rfl | rfl | rfl) hw
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.subset_span ⟨1, rfl⟩
        · exact Submodule.subset_span ⟨2, rfl⟩
      · intro hw; convert Submodule.zero_mem _; exact map_zero _
      · intro a b _ _ ha hb hab
        rw [show (⟨a + b, hab⟩ : veroneseOriginIdeal) =
          ⟨a, veroneseOriginIdeal_def ▸ ‹_›⟩ + ⟨b, veroneseOriginIdeal_def ▸ ‹_›⟩ from rfl, map_add]
        exact add_mem (ha _) (hb _)
      · intro r a _ ha hra
        rw [show (⟨r • a, hra⟩ : veroneseOriginIdeal) =
          r • ⟨a, veroneseOriginIdeal_def ▸ ‹_›⟩ from rfl,
          map_smul, ← IsScalarTower.algebraMap_smul (veroneseQuadricCone ⧸ veroneseOriginIdeal)]
        exact Submodule.smul_mem _ _ (ha _)
    exact hmem y.1 hy y.2
  · rw [Ideal.finrank_cotangent_eq_finrank_cotangentSpace veroneseOriginIdeal
      (Localization.AtPrime veroneseOriginIdeal)]
    have hdeg_ge2 : ∀ v ∈ veroneseOriginIdeal, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < 2 →
        (v : MvPolynomial (Fin 2) ℚ).coeff d = 0 := by
      intro v hv d hd; interval_cases hsum : d 0 + d 1
      · have hd0 : d = 0 := by ext j; fin_cases j <;> simp <;> omega
        subst hd0
        rw [veroneseOriginIdeal_eq_ker_constantCoeff, RingHom.mem_ker] at hv
        simpa [constantCoeff_eq] using hv
      · exact (mem_veroneseQuadricCone_iff v.1).mp v.2 d ⟨0, by omega⟩
    have hsq_deg2 : ∀ w ∈ veroneseOriginIdeal ^ 2, ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = 2 →
        (w : MvPolynomial (Fin 2) ℚ).coeff d = 0 := by
      intro w hw d hd; rw [pow_two] at hw
      refine Submodule.mul_induction_on hw (fun p hp q hq ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
      classical
      change ((p : MvPolynomial (Fin 2) ℚ) * (q : MvPolynomial (Fin 2) ℚ)).coeff d = 0
      rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have h0 : x.1 0 + x.2 0 = d 0 := by simpa using DFunLike.congr_fun hx 0
      have h1 : x.1 1 + x.2 1 = d 1 := by simpa using DFunLike.congr_fun hx 1
      by_cases hlt : x.1 0 + x.1 1 < 2
      · rw [hdeg_ge2 p hp x.1 hlt, zero_mul]
      · rw [hdeg_ge2 q hq x.2 (by omega), mul_zero]
    simpa using card_le_finrank_cotangentSpace_localization_of_sum_mul_mem_sq
      veroneseOriginIdeal u fun c hc i ↦ by
        rw [Fin.sum_univ_three] at hc
        obtain ⟨hX0sq_m, hX01_m, hX1sq_m⟩ := quadric_eq_monomial
        have hsum_c : ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = 2 →
            ((c 0).1 * monomial (Finsupp.single 0 2) 1).coeff d +
              ((c 1).1 * monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1).coeff d +
              ((c 2).1 * monomial (Finsupp.single 1 2) 1).coeff d = 0 := fun d hd ↦ by
          have h := hsq_deg2 _ hc d hd
          change ((c 0).1 * X 0 ^ 2 + (c 1).1 * (X 0 * X 1) + (c 2).1 * X 1 ^ 2).coeff d = 0 at h
          rwa [hX0sq_m, hX01_m, hX1sq_m] at h
        rw [veroneseOriginIdeal_eq_ker_constantCoeff, RingHom.mem_ker]; fin_cases i
        · have h0 := hsum_c (Finsupp.single 0 2) (by simp)
          rw [coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2,
            ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 1,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 1,
            tsub_self, ← constantCoeff_eq, add_zero, add_zero] at h0; exact h0
        · have h1 := hsum_c (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp)
          rw [coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 0,
            ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 1,
            tsub_self, ← constantCoeff_eq, zero_add, add_zero] at h1; exact h1
        · have h2 := hsum_c (Finsupp.single 1 2) (by simp)
          rw [coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2, coeff_mul_monomial_one_deg2,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 0,
            ite_eq_right_iff.mpr fun h ↦ by simpa using h 0,
            ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
            tsub_self, ← constantCoeff_eq, zero_add, zero_add] at h2; exact h2

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The cotangent space of `Localization.AtPrime veroneseOriginIdeal` over its residue field has
exact dimension `3`. -/
theorem finrank_cotangentSpace_veroneseOriginIdeal :
    Module.finrank (ResidueField (Localization.AtPrime veroneseOriginIdeal))
      (CotangentSpace (Localization.AtPrime veroneseOriginIdeal)) = 3 := by
  rw [← Ideal.finrank_cotangent_eq_finrank_cotangentSpace veroneseOriginIdeal
    (Localization.AtPrime veroneseOriginIdeal), finrank_cotangent_veroneseOriginIdeal]

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- The local ring `Localization.AtPrime veroneseOriginIdeal` at the vertex of the quadric cone is
not a regular local ring (`dim_ℚ (𝔪₀ / 𝔪₀²) = 3 > 2 = dim (S^G)_{𝔪₀}`). -/
theorem not_isRegularLocalRing_localization_veroneseOriginIdeal :
    ¬ IsRegularLocalRing (Localization.AtPrime veroneseOriginIdeal) := by
  have : IsNoetherianRing veroneseQuadricCone :=
    MulSemiringAction.isNoetherianRing_fixedPoints ℤˣ (MvPolynomial (Fin 2) ℚ)
      isUnit_card_intUnits_mvPolynomial
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, finrank_cotangentSpace_veroneseOriginIdeal,
    ringKrullDim_localization_veroneseOriginIdeal]; norm_cast

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- **The quadratic Veronese quadric cone is NOT a regular ring.** Its localization at
`veroneseOriginIdeal` has cotangent dimension `3` and Krull dimension `2`. -/
theorem not_isRegularRing_veroneseQuadricCone :
    ¬ IsRegularRing veroneseQuadricCone :=
  fun hreg ↦ not_isRegularLocalRing_localization_veroneseOriginIdeal
    (hreg.isRegularLocalRing_localization veroneseOriginIdeal)

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- **Sharpness of base regularity in Hironaka's miracle flatness criterion.** Although
`veroneseQuadricCone` is a nontrivial `2`-dimensional integrally closed Cohen–Macaulay domain and
`ℚ[X₀, X₁]` is a module-finite torsion-free `2`-dimensional regular (hence Cohen–Macaulay)
`veroneseQuadricCone`-algebra with prime-height equality
`Q.height = (Q.under veroneseQuadricCone).height` at every prime ideal `Q`, `ℚ[X₀, X₁]` is *not*
flat over `veroneseQuadricCone` (otherwise faithful flatness would descend regularity from
`ℚ[X₀, X₁]` to `veroneseQuadricCone`). -/
theorem not_flat_veroneseQuadricCone_mvPolynomial :
    ¬ Module.Flat veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) := by
  intro hflat
  have : FaithfulSMul veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have : Module.FaithfullyFlat veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) :=
    faithfullyFlat_of_flat_of_isIntegral_of_faithfulSMul
  exact not_isRegularRing_veroneseQuadricCone
    (TauCeti.IsRegularRing.of_faithfullyFlat (S := MvPolynomial (Fin 2) ℚ))

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- `ℚ[X₀, X₁]` is not projective as a module over `veroneseQuadricCone`. -/
theorem not_projective_veroneseQuadricCone_mvPolynomial :
    ¬ Module.Projective veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) :=
  fun hproj ↦ not_flat_veroneseQuadricCone_mvPolynomial (@Module.Flat.of_projective _ _ _ _ _ hproj)

attribute [-instance] Units.instSMul Units.instMulAction Units.instSMulZeroClass
  Units.instDistribSMulUnits Units.instDistribMulAction in
/-- Bundled witness theorem packaging all properties of the quadratic Veronese quadric cone and
the sharpness of base regularity in Hironaka's miracle flatness criterion. -/
theorem veroneseQuadricCone_hochster_eagon_witness :
    Nontrivial veroneseQuadricCone ∧ IsDomain veroneseQuadricCone ∧
      IsIntegrallyClosed veroneseQuadricCone ∧ TauCeti.Ring.IsCohenMacaulay veroneseQuadricCone ∧
      ringKrullDim veroneseQuadricCone = 2 ∧
      ringKrullDim (Localization.AtPrime veroneseOriginIdeal) = 2 ∧
      Module.finrank (ResidueField (Localization.AtPrime veroneseOriginIdeal))
        (CotangentSpace (Localization.AtPrime veroneseOriginIdeal)) = 3 ∧
      ¬ IsRegularLocalRing (Localization.AtPrime veroneseOriginIdeal) ∧
      ¬ IsRegularRing veroneseQuadricCone ∧
      Module.Finite veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) ∧
      ¬ Module.Flat veroneseQuadricCone (MvPolynomial (Fin 2) ℚ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, ringKrullDim_veroneseQuadricCone,
    ringKrullDim_localization_veroneseOriginIdeal, finrank_cotangentSpace_veroneseOriginIdeal,
    not_isRegularLocalRing_localization_veroneseOriginIdeal, not_isRegularRing_veroneseQuadricCone,
    inferInstance, not_flat_veroneseQuadricCone_mvPolynomial⟩

end MvPolynomial

end
