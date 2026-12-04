module

public import TauCeti.NumberTheory.Multiquadratic.Three.Basic
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.UnitSignature
public import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.Ring.Shrink
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FirstInequality
import TauCeti.NumberTheory.LocalField.QuadraticForm.HilbertSymbolForm
import TauCeti.NumberTheory.LocalField.QuadraticForm.UnramifiedClass
import TauCeti.NumberTheory.LocalField.UnitSquareClasses
import TauCeti.NumberTheory.Multiquadratic.Three.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Range
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt3.Signature
import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Transport
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Totally Positive Units, Narrow Class Groups, and Armitage--Fröhlich Signature Bounds

Let $K$ be an algebraic number field with ring of integers $\mathcal{O}_K$, ordinary class group
$\mathrm{Cl}(K)$ of order $h(K)$, and narrow class group $\mathrm{Cl}^+(K)$. Write
$U_K = \mathcal{O}_K^\times$ for the unit group and $U_K^+ \le U_K$ for the subgroup of totally
positive units (`NumberField.totallyPositiveIntegerUnits`). Because every square of a unit is
totally positive, $U_K^2 \le U_K^+$, and the quotient $U_K^+ / U_K^2$ embeds as a finite-dimensional
$\mathbb{F}_2$-subspace (`NumberField.totallyPositiveIntegerUnitsQuotSquare`) of the elementary
$2$-quotient $U_K / U_K^2$.

This module develops four interconnected results on $U_K^+$ and $\mathrm{Cl}^+(K)$:

1. **Exact unit-signature counting and five-way equivalence for totally real fields**: for every
   number field $K$, $|U_K^+ / U_K^2| \cdot |\mathrm{im}(\mathrm{sgn})| = 2^{r_1 + r_2}$, where
   $r_1 + r_2 - 1$ is the Dirichlet unit rank. When $K$ is totally real ($r_2 = 0$), the following
   five conditions are equivalent (`NumberField.totallyPositiveIntegerUnits_eq_square_tfae`):
   (i) $U_K^+ = U_K^2$;
   (ii) the unit signature map $\mathrm{sgn} : \mathcal{O}_K^\times \to \{\pm 1\}^{r_1}$ is
   surjective;
   (iii) the forgetful map $\mathrm{Cl}^+(K) \to \mathrm{Cl}(K)$ is bijective;
   (iv) $|\mathrm{Cl}^+(K)| = h(K)$;
   (v) every nonzero principal ideal of $\mathcal{O}_K$ admits a totally positive generator.
   In this case, $I^{h(K)}$ admits a totally positive generator for every nonzero ideal $I$, unique
   up to multiplication by the square of a unit.
2. **Global square theorem and odd-class-number local-orthogonality criterion**: a nonzero element
   of $K$ that is a local square at every finite place and positive at every real place is a global
   square (`NumberField.isSquare_iff_forall_isSquare_local`). When $h(K)$ is odd, a totally
   positive unit $u \in U_K^+$ that is Hilbert-orthogonal to all local units at every dyadic place
   $v \mid 2$ has trivial idele Hilbert character $\varphi_u$, hence is a square in
   $\mathcal{O}_K^\times$
   (`NumberField.isSquare_of_isTotallyPositive_of_forall_hilbertSymbol_eq_one`).
3. **Armitage--Fröhlich unit-signature bound**: for each dyadic place $v \mid 2$, the local
   unit square-class group $U_v / U_v^2$ modulo the one-dimensional unramified radical carries a
   nondegenerate symmetric $\mathbb{F}_2$-bilinear form of dimension $[K_v : \mathbb{Q}_2]$. By
   Hilbert's product formula and the odd-class-number criterion, $U_K^+ / U_K^2$ embeds as a
   totally isotropic subspace of the orthogonal direct sum of total dimension
   $\sum_{v \mid 2} [K_v : \mathbb{Q}_2] = [K : \mathbb{Q}]$, yielding the Armitage--Fröhlich bound
   $2 \dim_{\mathbb{F}_2}(U_K^+ / U_K^2) \le [K : \mathbb{Q}]$
   (`NumberField.two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank`).
4. **Cyclic cubic specialization and sharp witnesses**: every Galois cubic number field
   $K / \mathbb{Q}$ is totally real, and if $h(K)$ is odd then Galois invariance forces
   $U_K^+ = U_K^2$
   (`NumberField.totallyPositiveIntegerUnits_eq_square_of_cubic_galois_odd_classNumber`),
   so all five TFAE conditions hold. Over $\mathbb{Q}$,
   $\dim_{\mathbb{F}_2}(U_{\mathbb{Q}}^+ / U_{\mathbb{Q}}^2) = 0$; over $\mathbb{Q}(\sqrt{3})$,
   $h(\mathbb{Q}(\sqrt{3})) = 1$ is odd yet $\dim_{\mathbb{F}_2}(U_K^+ / U_K^2) = 1$, proving both
   sharpness of $2 \cdot 1 \le 2$ and necessity of the degree-$3$ hypothesis.

## Main declarations

- `NumberField.totallyPositiveIntegerUnitsQuotSquare`: the $\mathbb{F}_2$-subspace $U_K^+ / U_K^2$
  of `TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ`, with membership, vanishing, and counting API.
- `NumberField.totallyPositiveIntegerUnits_eq_square_tfae`: five-way `List.TFAE` equivalence for
  totally real number fields, together with pairwise `iff` lemmas,
  `NumberField.exists_isTotallyPositive_pow_classNumber_eq_span`, and
  `NumberField.exists_isSquare_unit_mul_of_span_eq_of_isTotallyPositive`.
- `NumberField.isSquare_iff_forall_isSquare_local`,
  `NumberField.isSquare_integerUnit_of_isSquare_algebraMap`,
  `NumberField.isSquare_of_isTotallyPositive_of_forall_hilbertSymbol_eq_one`: the global square
  theorem and odd-class-number dyadic orthogonality criterion.
- `NumberField.two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank`: the general
  Armitage--Fröhlich bound $2 \dim_{\mathbb{F}_2}(U_K^+ / U_K^2) \le [K : \mathbb{Q}]$ for odd
  class number.
- `NumberField.isTotallyReal_of_isGalois_of_odd_finrank`,
  `NumberField.totallyPositiveIntegerUnits_eq_square_of_cubic_galois_odd_classNumber`,
  `NumberField.unitSignature_surjective_of_cubic_galois_odd_classNumber`,
  `NumberField.toClassGroup_bijective_of_cubic_galois_odd_classNumber`,
  `NumberField.natCard_narrowClassGroup_eq_classNumber_of_cubic_galois_odd_classNumber`,
  `NumberField.exists_isTotallyPositive_pow_classNumber_eq_span_of_cubic_galois_odd_classNumber`:
  the Armitage--Fröhlich theorem for cyclic cubic fields of odd class number and its narrow-class
  consequences.
- `NumberField.totallyPositiveIntegerUnits_rat_eq_square`,
  `NumberField.finrank_totallyPositiveIntegerUnitsQuotSquare_rat`,
  `NumberField.totallyPositiveIntegerUnits_adjoinRoot_sqrt_three_ne_square`,
  `NumberField.finrank_totallyPositiveIntegerUnitsQuotSquare_adjoinRoot_sqrt_three`: concrete
  witnesses on $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{3})$.
-/

open scoped NumberField nonZeroDivisors AdicCompletionExtension Valued

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  NumberField.NarrowClassGroup Module

namespace NumberField

/-! ### Private local and linear-algebra helpers -/

section PrivateHelpers

/-- Every integer unit has `v`-adic valuation `1` at every finite place `v`. -/
private theorem valuation_integerUnit_eq_one {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u : K) = 1 := by
  have hle1 : v.valuation K ((u : 𝓞 K) : K) ≤ 1 := by
    simpa [v.valuation_of_algebraMap] using v.valuation_le_one (K := K) (u : 𝓞 K)
  have hle2 : v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ≤ 1 := by
    simpa [v.valuation_of_algebraMap] using v.valuation_le_one (K := K) ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hmul : v.valuation K ((u : 𝓞 K) : K) * v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm hle1 ?_
  calc (1 : WithZero (Multiplicative ℤ))
      = v.valuation K ((u : 𝓞 K) : K) * v.valuation K (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := hmul.symm
    _ ≤ v.valuation K ((u : 𝓞 K) : K) * 1 := mul_le_mul' le_rfl hle2
    _ = v.valuation K ((u : 𝓞 K) : K) := mul_one _

/-- Over a field of characteristic not `2`, every element is a value of `x² - d y²` once `d ≠ 0`
is a square. -/
private theorem exists_sq_sub_mul_sq_of_isSquare {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {d : F} (hd0 : d ≠ 0) (hd : IsSquare d) (a : F) :
    ∃ x y : F, a = x ^ 2 - d * y ^ 2 := by
  obtain ⟨r, rfl⟩ := hd
  have hr : r ≠ 0 := fun h ↦ hd0 (by simp [h])
  refine ⟨(a + 1) / 2, (a - 1) / (2 * r), ?_⟩
  field_simp [h2, hr]
  ring

/-- Global square theorem in `Type`: a global unit that is a square at every finite place and
positive at every real place is a global square. -/
private theorem isSquare_of_forall_isSquare_local_zero {K₀ : Type} [Field K₀] [NumberField K₀]
    {b : K₀ˣ}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K₀), IsSquare (v.unitAtFinitePlace b))
    (hreal : ∀ w : {w : InfinitePlace K₀ // w.IsReal}, 0 < embedding_of_isReal w.2 (b : K₀)) :
    IsSquare b := by
  by_contra hnsq
  have hnsqK : ¬ IsSquare (b : K₀) := fun h ↦ hnsq (Units.isSquare_coe_iff.mp h)
  have : Fact (¬ IsSquare (b : K₀)) := ⟨hnsqK⟩
  let L := QuadraticAlgebra K₀ (b : K₀) 0
  have : NumberField L := NumberField.of_module_finite K₀ L
  have hfin2 : Module.finrank K₀ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : Algebra.IsQuadraticExtension K₀ L := ⟨hfin2⟩
  have hθ : (QuadraticAlgebra.omega : QuadraticAlgebra K₀ (b : K₀) 0) ∉
      Set.range (algebraMap K₀ (QuadraticAlgebra K₀ (b : K₀) 0)) := by
    rintro ⟨x, hx⟩
    have := congrArg QuadraticAlgebra.im hx
    simp at this
  have hθ2 : (QuadraticAlgebra.omega : QuadraticAlgebra K₀ (b : K₀) 0) ^ 2 =
      algebraMap K₀ (QuadraticAlgebra K₀ (b : K₀) 0) (b : K₀) := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hsurj_idele :
      Function.Surjective (TauCeti.GlobalNumberFields.ideleNormMap K₀ L).toMonoidHom := by
    intro x
    rw [← MonoidHom.mem_range, TauCeti.GlobalNumberFields.mem_range_ideleNormMap_iff]
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · rw [TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq _ hθ hθ2]
      have hsqv : IsSquare (algebraMap K₀ (v.adicCompletion K₀) (b : K₀)) := by
        obtain ⟨r, hr⟩ := hfin v
        refine ⟨(r : v.adicCompletion K₀), ?_⟩
        simpa [HeightOneSpectrum.unitAtFinitePlace_apply] using congrArg Units.val hr
      exact exists_sq_sub_mul_sq_of_isSquare two_ne_zero ((map_ne_zero _).mpr b.ne_zero) hsqv _
    · rw [TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq _ hθ hθ2]
      have hsqw : IsSquare (algebraMap K₀ w.Completion (b : K₀)) := by
        rcases w.isReal_or_isComplex with hw | hw
        · let e := Completion.ringEquivRealOfIsReal hw
          have hpos : 0 < e (algebraMap K₀ w.Completion (b : K₀)) := by
            have he := congrArg Units.val
              (TauCeti.units_map_ringEquivRealOfIsReal_algebraMap ⟨w, hw⟩ b)
            have he' : e (algebraMap K₀ w.Completion (b : K₀)) =
                embedding_of_isReal hw (b : K₀) := by
              simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
                TauCeti.unitAtRealPlace_apply] at he
              exact he
            rw [he']
            exact hreal ⟨w, hw⟩
          obtain ⟨r, hr⟩ := Real.isSquare_iff.mpr hpos.le
          exact ⟨e.symm r, e.injective (by rw [map_mul, e.apply_symm_apply, ← hr])⟩
        · let e := Completion.ringEquivComplexOfIsComplex hw
          obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (e (algebraMap K₀ w.Completion (b : K₀)))
          exact ⟨e.symm r, e.injective (by rw [map_mul, e.apply_symm_apply, ← hr])⟩
      have h2w : (2 : w.Completion) ≠ 0 := by
        rw [← map_ofNat (algebraMap K₀ w.Completion) 2]
        exact (map_ne_zero _).mpr two_ne_zero
      exact exists_sq_sub_mul_sq_of_isSquare h2w ((map_ne_zero _).mpr b.ne_zero) hsqw _
  have hsurj_cls : Function.Surjective (TauCeti.GlobalNumberFields.ideleClassNormMap K₀ L) := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ c
    obtain ⟨y, hy⟩ := hsurj_idele x
    exact ⟨QuotientGroup.mk' _ y, by
      change TauCeti.GlobalNumberFields.ideleClassNormMap K₀ L (y : IdeleClassGroup (𝓞 L) L) = _
      rw [TauCeti.GlobalNumberFields.ideleClassNormMap_mk]
      exact congrArg (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K₀) K₀)) hy⟩
  have h1 := TauCeti.ClassFieldTheory.finrank_eq_one_of_surjective_ideleClassNormMap K₀ L hsurj_cls
  omega

/-- Orthogonal direct sum of bilinear forms on a finite product of vector spaces. -/
private noncomputable def piBilinForm {ι F : Type*} [Fintype ι] [Field F] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (B : ∀ i, LinearMap.BilinForm F (M i)) : LinearMap.BilinForm F (∀ i, M i) :=
  LinearMap.mk₂ F (fun x y ↦ ∑ i, B i (x i) (y i))
    (fun x₁ x₂ y ↦ by simp [Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum])

private theorem piBilinForm_apply {ι F : Type*} [Fintype ι] [Field F] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (B : ∀ i, LinearMap.BilinForm F (M i)) (x y : ∀ i, M i) :
    piBilinForm B x y = ∑ i, B i (x i) (y i) := rfl

private theorem nondegenerate_piBilinForm {ι F : Type*} [Fintype ι] [Field F]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (B : ∀ i, LinearMap.BilinForm F (M i))
    (hB : ∀ i, (B i).Nondegenerate) : (piBilinForm B).Nondegenerate := by
  classical
  refine ⟨fun x hx ↦ funext fun i₀ ↦ (hB i₀).1 (x i₀) fun y₀ ↦ ?_,
    fun y hy ↦ funext fun i₀ ↦ (hB i₀).2 (y i₀) fun x₀ ↦ ?_⟩
  · have h0 := hx (Pi.single i₀ y₀)
    rw [piBilinForm_apply, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)] at h0
    simpa using h0
  · have h0 := hy (Pi.single i₀ x₀)
    rw [piBilinForm_apply, Finset.sum_eq_single i₀
      (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)] at h0
    simpa using h0

/-- Any totally isotropic subspace of a finite-dimensional nondegenerate bilinear space has
dimension at most half the ambient dimension. -/
private theorem two_mul_finrank_le_of_isTotallyIsotropic {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] (B : LinearMap.BilinForm F W)
    (hB : B.Nondegenerate) (L : Submodule F W)
    (hL : ∀ x ∈ L, ∀ y ∈ L, B x y = 0) :
    2 * Module.finrank F L ≤ Module.finrank F W := by
  let ψ : W →ₗ[F] Module.Dual F W := B
  have hψ_inj : Function.Injective ψ := by
    intro w₁ w₂ h
    refine sub_eq_zero.mp (hB.1 (w₁ - w₂) fun y ↦ ?_)
    simpa [ψ, map_sub] using sub_eq_zero.mpr (LinearMap.congr_fun h y)
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := F) (V := W)).symm).mp hψ_inj
  have hres_surj : Function.Surjective (L.subtype.dualMap (R := F)) := fun f ↦ f.exists_extend
  let Φ : W →ₗ[F] Module.Dual F L := L.subtype.dualMap.comp ψ
  have hΦ_surj : Function.Surjective Φ := hres_surj.comp hψ_surj
  have hL_le : L ≤ LinearMap.ker Φ := fun x hx ↦
    LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨y, hy⟩ ↦ hL x hx y hy)
  have hle_ker : Module.finrank F L ≤ Module.finrank F (LinearMap.ker Φ) :=
    Submodule.finrank_mono hL_le
  have hrange : Module.finrank F (LinearMap.range Φ) = Module.finrank F L := by
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  omega

/-- The unique finite place of `ℚ` lying over `2`. -/
private noncomputable def ratTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

private theorem natGenerator_ratTwoPlace :
    Rat.HeightOneSpectrum.natGenerator ratTwoPlace = 2 :=
  congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨2, Nat.prime_two⟩)

private theorem natCard_residueField_ratTwoPlace :
    Nat.card (IsLocalRing.ResidueField
      (ValuativeRel.valuation (ratTwoPlace.adicCompletion ℚ)).integer) = 2 := by
  rw [ratTwoPlace.natCard_residueField_adicCompletion_eq_absNorm,
    Rat.HeightOneSpectrum.absNorm_asIdeal, natGenerator_ratTwoPlace]

/-- A finite place `v` of `K` lies over `ratTwoPlace` iff `v.valuation K 2 < 1`. -/
private theorem liesOver_ratTwoPlace_iff {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver ratTwoPlace.asIdeal ↔ v.valuation K 2 < 1 := by
  have hspan2 : ratTwoPlace.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
    simpa [natGenerator_ratTwoPlace] using
      Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator ratTwoPlace
  have h2_mem : (2 : 𝓞 ℚ) ∈ ratTwoPlace.asIdeal := by
    rw [hspan2]
    exact Ideal.subset_span rfl
  have h2cast : (2 : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) :=
    (map_ofNat (algebraMap (𝓞 K) K) 2).symm
  constructor
  · intro hlo
    have hcomap : (2 : 𝓞 ℚ) ∈ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) v.asIdeal := by
      rw [← Ideal.under_def, ← hlo.over]
      exact h2_mem
    have h2v : (2 : 𝓞 K) ∈ v.asIdeal := by
      rw [Ideal.mem_comap, map_ofNat] at hcomap
      exact hcomap
    rw [h2cast]
    exact (v.valuation_lt_one_iff_mem (2 : 𝓞 K)).mpr h2v
  · intro hlt
    rw [h2cast] at hlt
    have h2v : (2 : 𝓞 K) ∈ v.asIdeal := (v.valuation_lt_one_iff_mem (2 : 𝓞 K)).mp hlt
    have hcomap : (2 : 𝓞 ℚ) ∈ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) v.asIdeal := by
      rw [Ideal.mem_comap, map_ofNat]
      exact h2v
    let u := v.under (𝓞 ℚ)
    have hle : ratTwoPlace.asIdeal ≤ u.asIdeal := by
      rw [hspan2, Ideal.span_singleton_le_iff_mem]
      exact hcomap
    exact ⟨ratTwoPlace.isMaximal.eq_of_le u.isMaximal.ne_top hle⟩

section LocalDyadicSpace

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- The normalized valuation modulo `2` as a `ZMod 2`-linear map on `SquareClassGroup L`. -/
private noncomputable def localSquareClassValLin :
    TauCeti.SquareClassGroup L →ₗ[ZMod 2] ZMod 2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun x ↦ Multiplicative.toAdd <|
        TauCeti.squareClassValuation L
          ((TauCeti.multiplicativeSquareClassEquiv (K := L)).symm (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [ofAdd_add, map_mul, toAdd_mul] }

private theorem localSquareClassValLin_squareClass (a : Lˣ) :
    localSquareClassValLin (TauCeti.squareClass a) =
      ((TauCeti.normalizedValuation L a).toAdd : ZMod 2) := by
  have hsymm : (TauCeti.multiplicativeSquareClassEquiv (K := L)).symm
      (Multiplicative.ofAdd (TauCeti.squareClass a)) =
      (a : Lˣ ⧸ Subgroup.square Lˣ) := by
    rw [← TauCeti.multiplicativeSquareClassEquiv_mk]
    exact (TauCeti.multiplicativeSquareClassEquiv (K := L)).symm_apply_apply _
  change Multiplicative.toAdd
      (TauCeti.squareClassValuation L
        ((TauCeti.multiplicativeSquareClassEquiv (K := L)).symm
          (Multiplicative.ofAdd (TauCeti.squareClass a)))) = _
  rw [hsymm, TauCeti.squareClassValuation_mk, toAdd_ofAdd]

/-- The `ZMod 2`-submodule of unit square classes inside `SquareClassGroup L`. -/
private noncomputable def localUnitSubmodule :
    Submodule (ZMod 2) (TauCeti.SquareClassGroup L) :=
  LinearMap.ker (localSquareClassValLin (L := L))

private theorem squareClass_mem_localUnitSubmodule_iff (a : Lˣ) :
    TauCeti.squareClass a ∈ localUnitSubmodule (L := L) ↔
      Even (TauCeti.normalizedValuation L a).toAdd := by
  rw [localUnitSubmodule, LinearMap.mem_ker, localSquareClassValLin_squareClass,
    ZMod.intCast_eq_zero_iff_even]

private theorem natCard_localUnitSubmodule :
    Nat.card (localUnitSubmodule (L := L)) = Nat.card (TauCeti.unitSquareClasses L) := by
  let e := TauCeti.multiplicativeSquareClassEquiv (K := L)
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e.symm (Multiplicative.ofAdd x.1), ?_⟩
      invFun := fun y ↦ ⟨Multiplicative.toAdd (e y.1), ?_⟩
      left_inv := fun x ↦ Subtype.ext (by simp [e])
      right_inv := fun y ↦ Subtype.ext (by simp [e]) }
  · have hx := x.2
    rw [← TauCeti.squareClass_toMul_out x.1, squareClass_mem_localUnitSubmodule_iff] at hx
    rw [← TauCeti.squareClass_toMul_out x.1, ← TauCeti.multiplicativeSquareClassEquiv_mk,
      e.symm_apply_apply]
    exact (TauCeti.mk_mem_unitSquareClasses_iff L _).mpr hx
  · obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (Subgroup.square Lˣ) y.1
    have hy := y.2
    rw [← ha, QuotientGroup.mk'_apply, TauCeti.mk_mem_unitSquareClasses_iff] at hy
    rw [← ha, QuotientGroup.mk'_apply, TauCeti.multiplicativeSquareClassEquiv_mk, toAdd_ofAdd]
    exact (squareClass_mem_localUnitSubmodule_iff a).mpr hy

variable [Invertible (2 : L)]

/-- The radical of `hilbertSymbolForm L` restricted to `localUnitSubmodule L`. -/
private noncomputable def localUnitRadical :
    Submodule (ZMod 2) (localUnitSubmodule (L := L)) where
  carrier := {x | ∀ y : localUnitSubmodule (L := L), TauCeti.hilbertSymbolForm L x.1 y.1 = 0}
  add_mem' := fun hx hy z ↦ by simp [hx z, hy z]
  zero_mem' := fun z ↦ by simp
  smul_mem' := fun c x hx z ↦ by simp [hx z]

/-- The local unit radical is 1-dimensional, spanned by the unramified class. -/
private theorem finrank_localUnitRadical :
    Module.finrank (ZMod 2) (localUnitRadical (L := L)) = 1 := by
  have h2 : (2 : L) ≠ 0 := Invertible.ne_zero 2
  obtain ⟨Δ, hΔnsq, hΔval, -, hΔnorm⟩ := TauCeti.exists_unramified_class (K := L) h2
  have hΔmem : TauCeti.squareClass Δ ∈ localUnitSubmodule (L := L) := by
    rw [squareClass_mem_localUnitSubmodule_iff, hΔval]
    exact Even.zero
  let δ : localUnitSubmodule (L := L) := ⟨TauCeti.squareClass Δ, hΔmem⟩
  have hδne : δ ≠ 0 := fun h ↦
    hΔnsq ((TauCeti.squareClass_eq_zero_iff Δ).mp (congrArg Subtype.val h))
  have hpair (z : TauCeti.SquareClassGroup L) :
      TauCeti.hilbertSymbolForm L (TauCeti.squareClass Δ) z = localSquareClassValLin z := by
    rw [← TauCeti.squareClass_toMul_out z, localSquareClassValLin_squareClass]
    set b := Additive.toMul z.out
    by_cases hev : Even (TauCeti.normalizedValuation L b).toAdd
    · rw [ZMod.intCast_eq_zero_iff_even.mpr hev, TauCeti.hilbertSymbolForm_eq_zero_iff,
        TauCeti.hilbertSymbolOnSquareClasses_squareClass, TauCeti.hilbertSymbol_unramified hΔnorm]
      simp [hev]
    · have h1 : ((TauCeti.normalizedValuation L b).toAdd : ZMod 2) = 1 := by
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
            ((TauCeti.normalizedValuation L b).toAdd : ZMod 2) with h0 | h1
        · exact absurd (ZMod.intCast_eq_zero_iff_even.mp h0) hev
        · exact h1
      rw [h1, TauCeti.hilbertSymbolForm_eq_one_iff,
        TauCeti.hilbertSymbolOnSquareClasses_squareClass, TauCeti.hilbertSymbol_unramified hΔnorm]
      simp [hev]
  have hrad_eq : localUnitRadical (L := L) = Submodule.span (ZMod 2) {δ} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr fun y ↦ by
      change TauCeti.hilbertSymbolForm L (TauCeti.squareClass Δ) y.1 = 0
      rw [hpair y.1]; exact y.2))
    intro x hx
    obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer L
    let c : ZMod 2 := TauCeti.hilbertSymbolForm L x.1 (TauCeti.squareClass ϖ)
    have hϖ_val : localSquareClassValLin (TauCeti.squareClass ϖ) = 1 := by
      rw [localSquareClassValLin_squareClass, (TauCeti.isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]
      simp
    have hzero : x.1 - c • TauCeti.squareClass Δ = 0 :=
      (TauCeti.nondegenerate_hilbertSymbolForm (K := L)).1 _ fun z ↦ by
        let t : ZMod 2 := localSquareClassValLin z
        have hz_sub : z - t • TauCeti.squareClass ϖ ∈ localUnitSubmodule (L := L) := by
          rw [localUnitSubmodule, LinearMap.mem_ker, map_sub, map_smul, hϖ_val, smul_eq_mul,
            mul_one, sub_self]
        have hx_z : TauCeti.hilbertSymbolForm L x.1 z = t * c := by
          have := hx ⟨_, hz_sub⟩
          rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hx_z, hpair z]
        ring
    have hx_eq : x = c • δ := Subtype.ext (sub_eq_zero.mp hzero)
    rw [hx_eq]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  rw [hrad_eq, finrank_span_singleton hδne]

variable (L) in
/-- The nondegenerate quotient space `W_L = U_L / U_L^⊥`. -/
private abbrev LocalUnitQuot : Type _ :=
  localUnitSubmodule (L := L) ⧸ localUnitRadical (L := L)

/-- The induced bilinear form on `LocalUnitQuot L`. -/
private noncomputable def localUnitQuotForm :
    LinearMap.BilinForm (ZMod 2) (LocalUnitQuot L) :=
  let B₀ : LinearMap.BilinForm (ZMod 2) (localUnitSubmodule (L := L)) :=
    (TauCeti.hilbertSymbolForm L).comp (localUnitSubmodule (L := L)).subtype
      (localUnitSubmodule (L := L)).subtype
  let B₁ : localUnitSubmodule (L := L) →ₗ[ZMod 2] (LocalUnitQuot L →ₗ[ZMod 2] ZMod 2) :=
    (Submodule.liftQ (localUnitRadical (L := L)) B₀.flip fun y hy ↦ LinearMap.ext fun x ↦ by
      change TauCeti.hilbertSymbolForm L x.1 y.1 = 0
      rw [(TauCeti.isSymm_hilbertSymbolForm (K := L)).eq]
      exact hy x).flip
  Submodule.liftQ (localUnitRadical (L := L)) B₁ fun x hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact hx y

private theorem localUnitQuotForm_mk (x y : localUnitSubmodule (L := L)) :
    localUnitQuotForm (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      TauCeti.hilbertSymbolForm L x.1 y.1 := rfl

private theorem nondegenerate_localUnitQuotForm :
    (localUnitQuotForm (L := L)).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (localUnitQuotForm (L := L)) := by
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    exact fun y ↦ (localUnitQuotForm_mk x y) ▸ hx (Submodule.Quotient.mk y)
  refine ⟨hleft, fun y hy ↦ hleft y fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [localUnitQuotForm_mk, (TauCeti.isSymm_hilbertSymbolForm (K := L)).eq,
    ← localUnitQuotForm_mk]
  exact hy (Submodule.Quotient.mk x)

end LocalDyadicSpace

/-- For a dyadic place `v` of `K`, the `ZMod 2`-dimension of `LocalUnitQuot (v.adicCompletion K)`
equals the local degree `[K_v : ℚ_2]`. -/
private theorem finrank_localUnitQuot_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver ratTwoPlace.asIdeal]
    [Finite (𝓞 K ⧸ v.asIdeal)] :
    Module.finrank (ZMod 2) (LocalUnitQuot (v.adicCompletion K)) =
      Module.finrank (ratTwoPlace.adicCompletion ℚ) (v.adicCompletion K) := by
  let _ : Finite (𝓞 ℚ ⧸ ratTwoPlace.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient ratTwoPlace.ne_bot
  have hcard_u : Nat.card (localUnitSubmodule (L := v.adicCompletion K)) =
      2 * (Nat.card (IsLocalRing.ResidueField
        (ValuativeRel.valuation (v.adicCompletion K)).integer)) ^
        TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero := by
    rw [natCard_localUnitSubmodule]
    exact TauCeti.card_unitSquareClasses (v.adicCompletion K) two_ne_zero
  have hres : Nat.card (IsLocalRing.ResidueField
        (ValuativeRel.valuation (v.adicCompletion K)).integer) =
      2 ^ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    rw [Module.natCard_eq_pow_finrank
      (K := IsLocalRing.ResidueField
        (ValuativeRel.valuation (ratTwoPlace.adicCompletion ℚ)).integer)
      (V := IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion K)).integer),
      natCard_residueField_ratTwoPlace,
      ratTwoPlace.finrank_residueField_adicCompletion (K := ℚ) (L := K) v]
  have hram : TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero =
      v.asIdeal.ramificationIdx (𝓞 ℚ) := by
    have h2unif : TauCeti.IsUniformizer (ratTwoPlace.adicCompletion ℚ)
        (Units.mk0 (2 : ratTwoPlace.adicCompletion ℚ) two_ne_zero) := by
      let _ : Algebra ℚ (ratTwoPlace.adicCompletion ℚ) :=
        instAlgebraAdicCompletion (𝓞 ℚ) ℚ ratTwoPlace
      rw [ratTwoPlace.isUniformizer_iff_valued_eq_exp_neg_one]
      have hval2 : ratTwoPlace.valuation ℚ 2 = WithZero.exp (-1) := by
        simpa [natGenerator_ratTwoPlace] using
          Rat.HeightOneSpectrum.valuation_natGenerator ratTwoPlace
      have hcoe : (2 : ratTwoPlace.adicCompletion ℚ) =
          algebraMap ℚ (ratTwoPlace.adicCompletion ℚ) 2 := (map_ofNat _ 2).symm
      rw [Units.val_mk0, hcoe, algebraMap_adicCompletion, Function.comp_apply,
        ratTwoPlace.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply, hval2]
    have hram_eq := TauCeti.normalizedValuation_algebraMap (K := ratTwoPlace.adicCompletion ℚ)
      (L := v.adicCompletion K) (Units.mk0 (2 : ratTwoPlace.adicCompletion ℚ) two_ne_zero)
    have h2map : Units.map (algebraMap (ratTwoPlace.adicCompletion ℚ) (v.adicCompletion K) :
        ratTwoPlace.adicCompletion ℚ →* v.adicCompletion K)
        (Units.mk0 (2 : ratTwoPlace.adicCompletion ℚ) two_ne_zero) =
        Units.mk0 ((2 : ℕ) : v.adicCompletion K) (by norm_num) :=
      Units.ext (by
        simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, Nat.cast_ofNat]
        exact map_ofNat _ 2)
    rw [h2map, TauCeti.normalizedValuation_natCast,
      (TauCeti.isUniformizer_def _).mp h2unif,
      ratTwoPlace.ramificationIndex_adicCompletion (K := ℚ) (L := K) v] at hram_eq
    have := congrArg Multiplicative.toAdd hram_eq
    simpa using this
  have hcard_pow : Nat.card (localUnitSubmodule (L := v.adicCompletion K)) =
      2 ^ (1 + v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ)) := by
    rw [hcard_u, hres, hram, ← pow_mul, ← pow_succ', mul_comm, add_comm]
  have hfin_inst : Finite (localUnitSubmodule (L := v.adicCompletion K)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_pow]; positivity)
  have : Module.Finite (ZMod 2) (localUnitSubmodule (L := v.adicCompletion K)) :=
    Module.Finite.of_finite
  have hfin_u : Module.finrank (ZMod 2) (localUnitSubmodule (L := v.adicCompletion K)) =
      1 + v.asIdeal.ramificationIdx (𝓞 ℚ) * v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := localUnitSubmodule (L := v.adicCompletion K))
    rw [Nat.card_zmod, hcard_pow] at hpow
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
  have hadd := Submodule.finrank_quotient_add_finrank (localUnitRadical (L := v.adicCompletion K))
  rw [finrank_localUnitRadical, hfin_u] at hadd
  rw [ratTwoPlace.finrank_adicCompletion (K := ℚ) (L := K) v]
  dsimp only [LocalUnitQuot]
  omega

private theorem unitAtFinitePlace_squareClass_mem_localUnitSubmodule {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)] (u : (𝓞 K)ˣ) :
    TauCeti.squareClass (v.unitAtFinitePlace
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) ∈
      localUnitSubmodule (L := v.adicCompletion K) := by
  rw [squareClass_mem_localUnitSubmodule_iff]
  have huval : Valued.v ((v.unitAtFinitePlace
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) : (v.adicCompletion K)ˣ) :
        v.adicCompletion K) = 1 := by
    rw [v.valued_unitAtFinitePlace]
    exact valuation_integerUnit_eq_one v u
  have hnorm1 : TauCeti.normalizedValuation (v.adicCompletion K)
      (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff _).mpr
      ((TauCeti.mem_unitFiltration_zero _).mp
        ((v.mem_unitFiltration_zero_adicCompletion_iff).mpr huval))
  rw [hnorm1, toAdd_one]
  exact Even.zero

private noncomputable def dyadicUnitLocalMap {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)] :
    TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ →ₗ[ZMod 2] LocalUnitQuot (v.adicCompletion K) :=
  (Submodule.mkQ (localUnitRadical (L := v.adicCompletion K))).comp <|
    LinearMap.codRestrict (localUnitSubmodule (L := v.adicCompletion K))
      ((TauCeti.elementaryTwoQuotientEquivSquareClassGroup
        (K := v.adicCompletion K)).toLinearMap.comp
        (TauCeti.elementaryTwoQuotientMap
          (v.unitAtFinitePlace.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom))))
      fun x ↦ by
        obtain ⟨u, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective x
        simpa [TauCeti.elementaryTwoQuotientMap_mk,
          TauCeti.elementaryTwoQuotientEquivSquareClassGroup_mk] using
          unitAtFinitePlace_squareClass_mem_localUnitSubmodule v u

private theorem dyadicUnitLocalMap_mk {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)] (u : (𝓞 K)ˣ) :
    dyadicUnitLocalMap v (TauCeti.elementaryTwoQuotientMk u) =
      Submodule.Quotient.mk ⟨TauCeti.squareClass (v.unitAtFinitePlace
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)),
        unitAtFinitePlace_squareClass_mem_localUnitSubmodule v u⟩ := by
  simp only [dyadicUnitLocalMap, LinearMap.comp_apply, Submodule.mkQ_apply]
  congr 1
  apply Subtype.ext
  simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TauCeti.elementaryTwoQuotientMap_mk, TauCeti.elementaryTwoQuotientEquivSquareClassGroup_mk,
    MonoidHom.comp_apply]

private theorem hilbertSign_localUnitQuotForm_dyadicUnitLocalMap {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)]
    (u₁ u₂ : (𝓞 K)ˣ) :
    TauCeti.hilbertSign (localUnitQuotForm (L := v.adicCompletion K)
      (dyadicUnitLocalMap v (TauCeti.elementaryTwoQuotientMk u₁))
      (dyadicUnitLocalMap v (TauCeti.elementaryTwoQuotientMk u₂))) =
    TauCeti.hilbertSymbol
      (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₁))
      (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₂)) := by
  rw [dyadicUnitLocalMap_mk, dyadicUnitLocalMap_mk, localUnitQuotForm_mk,
    TauCeti.hilbertSign_hilbertSymbolForm, TauCeti.hilbertSymbolOnSquareClasses_squareClass]

private theorem hilbertSymbol_eq_one_of_dyadicUnitLocalMap_eq_zero {K : Type*} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)]
    (u : (𝓞 K)ˣ) (h0 : dyadicUnitLocalMap v (TauCeti.elementaryTwoQuotientMk u) = 0)
    (y : (v.adicCompletion K)ˣ) (hy : Valued.v (y : v.adicCompletion K) = 1) :
    TauCeti.hilbertSymbol y
      (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) = 1 := by
  rw [dyadicUnitLocalMap_mk, Submodule.Quotient.mk_eq_zero] at h0
  have hy_mem : TauCeti.squareClass y ∈ localUnitSubmodule (L := v.adicCompletion K) := by
    rw [squareClass_mem_localUnitSubmodule_iff,
      (TauCeti.normalizedValuation_eq_one_iff _).mpr ((TauCeti.mem_unitFiltration_zero _).mp
        ((v.mem_unitFiltration_zero_adicCompletion_iff).mpr hy)), toAdd_one]
    exact Even.zero
  have hzero := h0 ⟨TauCeti.squareClass y, hy_mem⟩
  rw [TauCeti.hilbertSymbolForm_eq_zero_iff, TauCeti.hilbertSymbolOnSquareClasses_squareClass,
    TauCeti.hilbertSymbol_comm] at hzero
  exact hzero

end PrivateHelpers

public section

/-! ### Part 1: Totally positive units, unit signatures, and narrow vs. ordinary class groups -/

section TotallyPositiveQuotient

variable {K : Type*} [Field K]

/-- Every square of an integer unit is totally positive: `(𝓞 K)ˣ² ≤ totallyPositiveIntegerUnits`. -/
theorem square_le_totallyPositiveIntegerUnits :
    Subgroup.square (𝓞 K)ˣ ≤ totallyPositiveIntegerUnits (K := K) := by
  rintro u ⟨v, rfl⟩
  rw [← sq]
  exact sq_mem_totallyPositiveIntegerUnits v

/-- Totally positive integer units equal unit squares iff every totally positive integer unit is a
square. -/
theorem totallyPositiveIntegerUnits_eq_square_iff_forall :
    totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ ↔
      ∀ u : (𝓞 K)ˣ, IsTotallyPositive (u : K) → IsSquare u := by
  constructor
  · intro h u hu
    exact Subgroup.mem_square.mp (h ▸ mem_totallyPositiveIntegerUnits.mpr hu)
  · intro h
    refine le_antisymm ?_ square_le_totallyPositiveIntegerUnits
    exact fun u hu ↦ Subgroup.mem_square.mpr (h u (mem_totallyPositiveIntegerUnits.mp hu))

variable (K) in
/-- The $\mathbb{F}_2$-subspace $U_K^+ / U_K^2$ of totally positive integer units modulo squares,
realized as a `ZMod 2`-submodule of `TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ`. -/
noncomputable def totallyPositiveIntegerUnitsQuotSquare :
    Submodule (ZMod 2) (TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ) where
  carrier := {x | ∃ u ∈ totallyPositiveIntegerUnits (K := K), TauCeti.elementaryTwoQuotientMk u = x}
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, Subgroup.mul_mem _ hu hv, TauCeti.elementaryTwoQuotientMk_mul u v⟩
  zero_mem' := ⟨1, Subgroup.one_mem _, TauCeti.elementaryTwoQuotientMk_one⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · exact ⟨1, Subgroup.one_mem _, by rw [zero_smul, TauCeti.elementaryTwoQuotientMk_one]⟩
    · exact ⟨u, hu, by simp⟩

/-- Membership in `totallyPositiveIntegerUnitsQuotSquare K` is representability by a totally
positive integer unit. -/
theorem mem_totallyPositiveIntegerUnitsQuotSquare {x : TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ} :
    x ∈ totallyPositiveIntegerUnitsQuotSquare K ↔
      ∃ u : (𝓞 K)ˣ, IsTotallyPositive (u : K) ∧ TauCeti.elementaryTwoQuotientMk u = x := by
  simp only [totallyPositiveIntegerUnitsQuotSquare, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, mem_totallyPositiveIntegerUnits]

/-- An integer unit represents an element of `totallyPositiveIntegerUnitsQuotSquare K` iff its image
in `K` is totally positive. -/
@[simp]
theorem elementaryTwoQuotientMk_mem_totallyPositiveIntegerUnitsQuotSquare_iff (u : (𝓞 K)ˣ) :
    TauCeti.elementaryTwoQuotientMk u ∈ totallyPositiveIntegerUnitsQuotSquare K ↔
      IsTotallyPositive (u : K) := by
  rw [mem_totallyPositiveIntegerUnitsQuotSquare]
  constructor
  · rintro ⟨v, hv, hvu⟩
    have hsq : IsSquare (u * v⁻¹) := by
      rw [← TauCeti.elementaryTwoQuotientMk_eq_zero_iff, TauCeti.elementaryTwoQuotientMk_mul,
        TauCeti.elementaryTwoQuotientMk_inv, hvu, add_neg_cancel]
    have huv : u * v⁻¹ ∈ totallyPositiveIntegerUnits (K := K) :=
      square_le_totallyPositiveIntegerUnits (Subgroup.mem_square.mpr hsq)
    have hu : u ∈ totallyPositiveIntegerUnits (K := K) := by
      simpa using Subgroup.mul_mem _ huv (mem_totallyPositiveIntegerUnits.mpr hv)
    exact mem_totallyPositiveIntegerUnits.mp hu
  · exact fun hu ↦ ⟨u, hu, rfl⟩

/-- The quotient `U_K^+ / U_K^2` is trivial iff every totally positive integer unit is a square. -/
theorem totallyPositiveIntegerUnitsQuotSquare_eq_bot_iff :
    totallyPositiveIntegerUnitsQuotSquare K = ⊥ ↔
      totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ := by
  rw [totallyPositiveIntegerUnits_eq_square_iff_forall, Submodule.eq_bot_iff]
  constructor
  · intro h u hu
    exact (TauCeti.elementaryTwoQuotientMk_eq_zero_iff u).mp
      (h _ ((elementaryTwoQuotientMk_mem_totallyPositiveIntegerUnitsQuotSquare_iff u).mpr hu))
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := mem_totallyPositiveIntegerUnitsQuotSquare.mp hx
    exact (TauCeti.elementaryTwoQuotientMk_eq_zero_iff u).mpr (h u hu)

variable [NumberField K]

/-- The $\mathbb{F}_2$-dimension of `U_K^+ / U_K^2` vanishes iff `U_K^+ = U_K^2`. -/
theorem finrank_totallyPositiveIntegerUnitsQuotSquare_eq_zero_iff :
    Module.finrank (ZMod 2) (totallyPositiveIntegerUnitsQuotSquare K) = 0 ↔
      totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ := by
  rw [← totallyPositiveIntegerUnitsQuotSquare_eq_bot_iff]
  exact Submodule.finrank_eq_zero

omit [NumberField K] in
/-- The cardinality of `totallyPositiveIntegerUnitsQuotSquare K` equals `[U_K^+ : U_K^2]`. -/
private theorem natCard_totallyPositiveIntegerUnitsQuotSquare_eq_relIndex :
    Nat.card (totallyPositiveIntegerUnitsQuotSquare K) =
      (Subgroup.square (𝓞 K)ˣ).relIndex (totallyPositiveIntegerUnits (K := K)) := by
  let S : Subgroup (𝓞 K)ˣ := Subgroup.square (𝓞 K)ˣ
  let e : TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ ≃ (𝓞 K)ˣ ⧸ S :=
    (TauCeti.elementaryTwoQuotientEquivSquareQuotient (𝓞 K)ˣ).toEquiv.trans
      { toFun := fun x ↦ Additive.toMul <|
          QuotientAddGroup.lift S.toAddSubgroup
            (QuotientGroup.mk' S).toAdditive
            (fun a ha ↦ by
              change Additive.ofMul (QuotientGroup.mk' S (Additive.toMul a)) = 0
              rw [ofMul_eq_zero]
              exact (QuotientGroup.eq_one_iff (Additive.toMul a)).mpr ha) x
        invFun := fun y ↦ Multiplicative.toAdd <|
          QuotientGroup.lift S
            (QuotientAddGroup.mk' S.toAddSubgroup).toMultiplicative
            (fun a ha ↦ by
              change Multiplicative.ofAdd (QuotientAddGroup.mk' S.toAddSubgroup
                (Additive.ofMul a)) = 1
              rw [ofAdd_eq_one]
              exact (QuotientAddGroup.eq_zero_iff (Additive.ofMul a)).mpr ha) y
        left_inv := fun x ↦ QuotientAddGroup.induction_on x fun _ ↦ rfl
        right_inv := fun y ↦ QuotientGroup.induction_on y fun _ ↦ rfl }
  have he_mk (u : (𝓞 K)ˣ) :
      e (TauCeti.elementaryTwoQuotientMk u) = QuotientGroup.mk' S u := by
    dsimp only [e, Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [TauCeti.elementaryTwoQuotientEquivSquareQuotient_mk]
    rfl
  have hmem (x : TauCeti.ElementaryTwoQuotient (𝓞 K)ˣ) :
      x ∈ totallyPositiveIntegerUnitsQuotSquare K ↔
        e x ∈ Subgroup.map (QuotientGroup.mk' S) (totallyPositiveIntegerUnits (K := K)) := by
    obtain ⟨u, rfl⟩ := TauCeti.elementaryTwoQuotientMk_surjective x
    rw [he_mk, elementaryTwoQuotientMk_mem_totallyPositiveIntegerUnitsQuotSquare_iff,
      Subgroup.mem_map]
    constructor
    · exact fun hu ↦ ⟨u, mem_totallyPositiveIntegerUnits.mpr hu, rfl⟩
    · rintro ⟨v, hv, hvu⟩
      have hsq : u * v⁻¹ ∈ S := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' S (u * v⁻¹) = 1
        rw [map_mul, map_inv, hvu, mul_inv_cancel]
      have hu : u ∈ totallyPositiveIntegerUnits (K := K) := by
        simpa using Subgroup.mul_mem _ (square_le_totallyPositiveIntegerUnits hsq) hv
      exact mem_totallyPositiveIntegerUnits.mp hu
  rw [Nat.card_congr (e.subtypeEquiv hmem), ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

/-- Exact counting identity for every number field: the product of the order of $U_K^+ / U_K^2$ and
the size of the image of the unit signature map equals $2^{\mathrm{rank}(K) + 1}$. -/
theorem natCard_totallyPositiveIntegerUnitsQuotSquare_mul_card_range_unitSignature :
    Nat.card (totallyPositiveIntegerUnitsQuotSquare K) *
        Nat.card (unitSignature (K := K)).range =
      2 ^ (NumberField.Units.rank K + 1) := by
  rw [natCard_totallyPositiveIntegerUnitsQuotSquare_eq_relIndex,
    ← Subgroup.index_ker (unitSignature (K := K)), unitSignature_ker,
    Subgroup.relIndex_mul_index square_le_totallyPositiveIntegerUnits,
    units_sq_index_eq]

/-- The forgetful homomorphism `Cl⁺(K) → Cl(K)` is bijective iff the unit signature map is
surjective. -/
theorem toClassGroup_bijective_iff_unitSignature_surjective :
    Function.Bijective (toClassGroup (K := K)) ↔ Function.Surjective (unitSignature (K := K)) := by
  rw [Function.Bijective, and_iff_left toClassGroup_surjective,
    TauCeti.NumberField.NarrowClassGroup.toClassGroup_injective_iff_unitSignature_surjective]

/-- The narrow class number equals the ordinary class number iff `Cl⁺(K) → Cl(K)` is bijective. -/
theorem natCard_narrowClassGroup_eq_classNumber_iff_toClassGroup_bijective :
    Nat.card (NarrowClassGroup K) = NumberField.classNumber K ↔
      Function.Bijective (toClassGroup (K := K)) := by
  have hcl : NumberField.classNumber K = Nat.card (ClassGroup (𝓞 K)) := by
    rw [NumberField.classNumber, Nat.card_eq_fintype_card]
  rw [hcl, card_eq_card_classGroup_mul_card_ker]
  have hpos : 0 < Nat.card (ClassGroup (𝓞 K)) := hcl ▸ NumberField.classNumber_pos K
  constructor
  · intro h
    have hker1 : Nat.card (MonoidHom.ker (toClassGroup (K := K))) = 1 :=
      mul_left_cancel₀ hpos.ne' (by simpa using h)
    have : Subsingleton (MonoidHom.ker (toClassGroup (K := K))) :=
      (Nat.card_eq_one_iff_unique.mp hker1).1
    refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ((Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (toClassGroup (K := K)).ker) 1)),
      toClassGroup_surjective⟩
  · intro hbij
    rw [(MonoidHom.ker_eq_bot_iff _).mpr hbij.1, Subgroup.card_bot, mul_one]

/-- The forgetful map `Cl⁺(K) → Cl(K)` is bijective iff every nonzero principal ideal of `𝓞 K`
admits a totally positive generator. -/
theorem toClassGroup_bijective_iff_forall_isPrincipal_exists_isTotallyPositive :
    Function.Bijective (toClassGroup (K := K)) ↔
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I.IsPrincipal →
        ∃ α : 𝓞 K, IsTotallyPositive (α : K) ∧ I = Ideal.span {α} := by
  constructor
  · intro hbij I hI hprin
    have hI0 : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI
    have htriv : toClassGroup (mk0 (K := K) ⟨I, hI0⟩) = 1 := by
      rw [toClassGroup_mk0]
      exact (ClassGroup.mk0_eq_one_iff hI0).mpr hprin
    obtain ⟨α, -, hpos, hspan⟩ := mk0_eq_one_iff.mp (hbij.1 (htriv.trans (map_one _).symm))
    exact ⟨α, hpos, hspan⟩
  · intro h
    refine ⟨?_, toClassGroup_surjective⟩
    rw [← MonoidHom.ker_eq_bot_iff, toClassGroup_ker, Subgroup.eq_bot_iff_forall]
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (K := K) (x : K)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha0 : a ≠ 0 := fun ha0 ↦ x.ne_zero (by rw [← hab, ha0, map_zero, zero_div])
    obtain ⟨α, hαpos, hαspan⟩ := h (Ideal.span {a}) (by simp [ha0]) ⟨⟨a, rfl⟩⟩
    obtain ⟨β, hβpos, hβspan⟩ := h (Ideal.span {b}) (by simp [hb0]) ⟨⟨b, rfl⟩⟩
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hαspan.symm
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hβspan.symm
    refine mkPrincipal_eq_one_iff.mpr ⟨u⁻¹ * v, ?_⟩
    have huK : algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K (u : 𝓞 K) = algebraMap (𝓞 K) K a := by
      rw [← map_mul, hu]
    have hvK : algebraMap (𝓞 K) K β * algebraMap (𝓞 K) K (v : 𝓞 K) = algebraMap (𝓞 K) K b := by
      rw [← map_mul, hv]
    have hu0 : algebraMap (𝓞 K) K (u : 𝓞 K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero
    have hv0 : algebraMap (𝓞 K) K (v : 𝓞 K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero
    have hβ0 : algebraMap (𝓞 K) K β ≠ 0 := fun h0 ↦
      hb0 (RingOfIntegers.coe_eq_zero_iff.mp (by rw [← hvK, h0, zero_mul]))
    have hinv : algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
        (algebraMap (𝓞 K) K (u : 𝓞 K))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    have hval : ((u⁻¹ * v : (𝓞 K)ˣ) • (x : K)) = (α : K) / (β : K) := by
      simp only [Units.smul_def, Algebra.smul_def, Units.val_mul, map_mul, ← hab]
      rw [hinv, ← huK, ← hvK]
      field_simp [hu0, hv0, hβ0]
    rw [hval, div_eq_mul_inv]
    exact hαpos.mul hβpos.inv

/-- For a totally real number field, `Units.rank K + 1 = nrRealPlaces K`. -/
theorem rank_add_one_eq_nrRealPlaces [IsTotallyReal K] :
    NumberField.Units.rank K + 1 = nrRealPlaces K := by
  have h := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  have hfin := card_add_two_mul_card_eq_rank K
  rw [IsTotallyReal.nrComplexPlaces_eq_zero] at h hfin
  omega

/-- For a totally real number field, every totally positive integer unit is a square iff the unit
signature map is surjective. -/
theorem totallyPositiveIntegerUnits_eq_square_iff_unitSignature_surjective [IsTotallyReal K] :
    totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ ↔
      Function.Surjective (unitSignature (K := K)) := by
  have hmul := natCard_totallyPositiveIntegerUnitsQuotSquare_mul_card_range_unitSignature (K := K)
  rw [rank_add_one_eq_nrRealPlaces] at hmul
  have hcod : Nat.card ({w : InfinitePlace K // w.IsReal} → ℝˣ ⧸ Units.posSubgroup ℝ) =
      2 ^ nrRealPlaces K := card_realSignPatterns
  have : Finite ({w : InfinitePlace K // w.IsReal} → ℝˣ ⧸ Units.posSubgroup ℝ) :=
    Nat.finite_of_card_ne_zero (by rw [hcod]; positivity)
  constructor
  · intro h
    have hq1 : Nat.card (totallyPositiveIntegerUnitsQuotSquare K) = 1 := by
      rw [totallyPositiveIntegerUnitsQuotSquare_eq_bot_iff.mpr h]
      exact Nat.card_unique
    rw [hq1, one_mul, ← hcod] at hmul
    rw [← MonoidHom.range_eq_top]
    exact Subgroup.eq_top_of_card_eq _ hmul
  · intro hsurj
    have hr : Nat.card (unitSignature (K := K)).range = 2 ^ nrRealPlaces K := by
      rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, hcod]
    rw [hr] at hmul
    have hq1 : Nat.card (totallyPositiveIntegerUnitsQuotSquare K) = 1 :=
      mul_right_cancel₀ (b := 2 ^ nrRealPlaces K) (Nat.pow_pos (by norm_num)).ne'
        (by simpa using hmul)
    have : Subsingleton (totallyPositiveIntegerUnitsQuotSquare K) :=
      (Nat.card_eq_one_iff_unique.mp hq1).1
    rw [← totallyPositiveIntegerUnitsQuotSquare_eq_bot_iff, Submodule.eq_bot_iff]
    exact fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : totallyPositiveIntegerUnitsQuotSquare K) 0)

/-- **Five-way equivalence for totally positive units and narrow class groups of totally real
number fields.** For a totally real number field $K$, the following are equivalent:
1. every totally positive integer unit is a square ($U_K^+ = U_K^2$);
2. the unit signature map $\mathcal{O}_K^\times \to \{\pm 1\}^{r_1}$ is surjective;
3. the forgetful map $\mathrm{Cl}^+(K) \to \mathrm{Cl}(K)$ is bijective;
4. $|\mathrm{Cl}^+(K)| = h(K)$;
5. every nonzero principal ideal of $\mathcal{O}_K$ admits a totally positive generator. -/
theorem totallyPositiveIntegerUnits_eq_square_tfae [IsTotallyReal K] :
    List.TFAE
      [ totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ,
        Function.Surjective (unitSignature (K := K)),
        Function.Bijective (toClassGroup (K := K)),
        Nat.card (NarrowClassGroup K) = NumberField.classNumber K,
        ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I.IsPrincipal →
          ∃ α : 𝓞 K, IsTotallyPositive (α : K) ∧ I = Ideal.span {α} ] := by
  tfae_have 1 ↔ 2 := totallyPositiveIntegerUnits_eq_square_iff_unitSignature_surjective
  tfae_have 3 ↔ 2 := toClassGroup_bijective_iff_unitSignature_surjective
  tfae_have 4 ↔ 3 := natCard_narrowClassGroup_eq_classNumber_iff_toClassGroup_bijective
  tfae_have 3 ↔ 5 := toClassGroup_bijective_iff_forall_isPrincipal_exists_isTotallyPositive
  tfae_finish

/-- For any number field with surjective unit signature, the $h(K)$-th power of every nonzero
ideal admits a totally positive generator. -/
theorem exists_isTotallyPositive_pow_classNumber_eq_span_of_unitSignature_surjective
    (hsurj : Function.Surjective (unitSignature (K := K))) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ α : 𝓞 K, IsTotallyPositive (α : K) ∧ I ^ NumberField.classNumber K = Ideal.span {α} := by
  have hprin := toClassGroup_bijective_iff_forall_isPrincipal_exists_isTotallyPositive.mp
    (toClassGroup_bijective_iff_unitSignature_surjective.mpr hsurj)
  have hI0 : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI
  have hpow_prin : (I ^ NumberField.classNumber K).IsPrincipal := by
    have hcl : ClassGroup.mk0 (⟨I, hI0⟩ ^ NumberField.classNumber K) = 1 := by
      rw [map_pow, NumberField.classNumber]
      exact pow_card_eq_one
    exact (ClassGroup.mk0_eq_one_iff (pow_mem hI0 (NumberField.classNumber K))).mp hcl
  exact hprin (I ^ NumberField.classNumber K) (pow_ne_zero _ hI) hpow_prin

/-- For a totally real number field with $U_K^+ = U_K^2$, the $h(K)$-th power of every nonzero
ideal admits a totally positive generator. -/
theorem exists_isTotallyPositive_pow_classNumber_eq_span [IsTotallyReal K]
    (hsq : totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ α : 𝓞 K, IsTotallyPositive (α : K) ∧ I ^ NumberField.classNumber K = Ideal.span {α} :=
  exists_isTotallyPositive_pow_classNumber_eq_span_of_unitSignature_surjective
    (totallyPositiveIntegerUnits_eq_square_iff_unitSignature_surjective.mp hsq) hI

omit [NumberField K] in
/-- Uniqueness of totally positive generators up to squares of units: if $U_K^+ = U_K^2$ and two
nonzero totally positive algebraic integers generate the same principal ideal, they differ by the
square of a unit of $\mathcal{O}_K$. -/
theorem exists_isSquare_unit_mul_of_span_eq_of_isTotallyPositive
    (hsq : totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ)
    {α β : 𝓞 K} (hα0 : α ≠ 0) (hα : IsTotallyPositive (α : K)) (hβ : IsTotallyPositive (β : K))
    (hspan : Ideal.span {α} = Ideal.span {β}) :
    ∃ u : (𝓞 K)ˣ, β = ((u ^ 2 : (𝓞 K)ˣ) : 𝓞 K) * α := by
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hαK : (α : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα0
  have hvK : ((v : 𝓞 K) : K) = (β : K) * (α : K)⁻¹ := by
    have hv' : (α : K) * ((v : 𝓞 K) : K) = (β : K) := by exact_mod_cast hv
    rw [← hv', mul_comm (α : K), mul_assoc, mul_inv_cancel₀ hαK, mul_one]
  have hvpos : IsTotallyPositive ((v : 𝓞 K) : K) := by
    rw [hvK]
    exact hβ.mul hα.inv
  obtain ⟨u, hu⟩ := (totallyPositiveIntegerUnits_eq_square_iff_forall.mp hsq) v hvpos
  exact ⟨u, by rw [← hv, hu, sq, mul_comm]⟩

end TotallyPositiveQuotient

/-! ### Part 2, Step A: Global square theorem and odd-class-number dyadic criterion -/

section GlobalSquareAndOddClassNumber

variable {K : Type*} [Field K] [NumberField K]

/-- **Global square theorem for number fields.** A nonzero element of a number field $K$ that is a
square in the completion $K_v$ at every finite place $v$ and positive at every real place is a
square in $K^\times$. -/
theorem isSquare_of_forall_isSquare_local {b : Kˣ}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.unitAtFinitePlace b))
    (hreal : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (b : K)) :
    IsSquare b := by
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K (Shrink.{0} K) e.symm
  let ev := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)
  let ew := InfinitePlace.realEquivOfRingEquiv e
  let b₀ : (Shrink.{0} K)ˣ := Units.map (e.symm : K →* Shrink.{0} K) b
  have hb₀ : Units.map (e : Shrink.{0} K →* K) b₀ = b := Units.ext (e.apply_symm_apply b)
  have hsq₀ : IsSquare b₀ := isSquare_of_forall_isSquare_local_zero
    (fun v₀ ↦ by
      rw [← TauCeti.isSquare_unitAtFinitePlace_equivOfRingEquiv e v₀ b₀, hb₀]
      exact hfin (ev v₀))
    (fun w₀ ↦ by simpa [ew, b₀] using hreal (ew w₀))
  rw [← hb₀]
  exact hsq₀.map (Units.map (e : Shrink.{0} K →* K))

/-- A unit of a number field is a global square iff it is a local square at every finite place and
positive at every real place. -/
theorem isSquare_iff_forall_isSquare_local (b : Kˣ) :
    IsSquare b ↔
      (∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.unitAtFinitePlace b)) ∧
        ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (b : K) := by
  constructor
  · intro hb
    refine ⟨fun v ↦ hb.map v.unitAtFinitePlace, fun w ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hb
    rw [Units.val_mul, map_mul]
    exact mul_self_pos.mpr ((map_ne_zero _).mpr r.ne_zero)
  · rintro ⟨hfin, hreal⟩
    exact isSquare_of_forall_isSquare_local hfin hreal

/-- An integer unit whose image in $K^\times$ is a square is already a square in
$(\mathcal{O}_K)^\times$. -/
theorem isSquare_integerUnit_of_isSquare_algebraMap {u : (𝓞 K)ˣ}
    (h : IsSquare (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) : IsSquare u := by
  obtain ⟨r, hr⟩ := h
  have hval := congrArg Units.val hr
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul]
    at hval
  have hr_int : IsIntegral (𝓞 K) (r : K) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (u : 𝓞 K), Polynomial.monic_X_pow_sub_C _ (by norm_num),
      by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sq, ← hval]⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have ha2 : a * a = u :=
    RingOfIntegers.coe_injective (K := K) (by simpa [ha] using hval.symm)
  have hau : IsUnit a := isUnit_iff_exists_inv.mpr ⟨a * (u⁻¹ : (𝓞 K)ˣ), by
    rw [← mul_assoc, ha2]; exact Units.mul_inv u⟩
  exact ⟨hau.unit, Units.ext (by simpa using ha2.symm)⟩

/-- **Odd-class-number dyadic orthogonality criterion.** Let $K$ be a number field of odd class
number. If a totally positive unit $u \in \mathcal{O}_K^\times$ satisfies $(x, u)_v = 1$ for every
dyadic place $v$ ($v(2) < 1$) and every local unit $x \in K_v^\times$ with $|x|_v = 1$, then $u$ is
a square in $\mathcal{O}_K^\times$. -/
theorem isSquare_of_isTotallyPositive_of_forall_hilbertSymbol_eq_one
    (hodd : Odd (NumberField.classNumber K)) {u : (𝓞 K)ˣ}
    (hu : IsTotallyPositive (u : K))
    (hdyad : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K 2 < 1 →
      ∀ x : (v.adicCompletion K)ˣ, Valued.v (x : v.adicCompletion K) = 1 →
        TauCeti.hilbertSymbol x
          (v.unitAtFinitePlace (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)) = 1) :
    IsSquare u := by
  let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  let φ : IdeleGroup (𝓞 K) K →* ℤˣ :=
    TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter uK
  have hprin : IdeleGroup.principalSubgroup (𝓞 K) K ≤ φ.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    change TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter uK
      (IdeleGroup.unitEmbedding (𝓞 K) K a) = 1
    rw [TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_unitEmbedding,
      TauCeti.hilbertSymbol_productFormula]
  let φbar : IdeleClassGroup (𝓞 K) K →* ℤˣ := QuotientGroup.lift _ φ hprin
  have hcong : TauCeti.GlobalNumberFields.ideleCongruenceSubgroup
      (TauCeti.GlobalNumberFields.Modulus.one K) ≤ φ.ker := by
    intro x hx
    rw [TauCeti.GlobalNumberFields.mem_ideleCongruenceSubgroup_one_iff] at hx
    rw [MonoidHom.mem_ker]
    change TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter uK x = 1
    rw [TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_apply]
    have hinf : (∏ w : InfinitePlace K,
        TauCeti.hilbertSymbol (w.ideleInfiniteCoord x)
          (Units.map (algebraMap K w.Completion).toMonoidHom uK)) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        rcases w.isReal_or_isComplex with hw | hw
        · rw [← TauCeti.hilbertSymbol_units_map_ringEquiv (Completion.ringEquivRealOfIsReal hw),
            TauCeti.units_map_ringEquivRealOfIsReal_algebraMap ⟨w, hw⟩]
          exact TauCeti.hilbertSymbol_eq_one_of_isSquare_right _
            ((TauCeti.isSquare_unitAtRealPlace_iff ⟨w, hw⟩ uK).mpr
              (isTotallyPositive_iff.mp hu w hw))
        · exact TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hw _ _
    have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        TauCeti.hilbertSymbol (v.ideleFiniteCoord x) (v.unitAtFinitePlace uK)) = 1 :=
      finprod_eq_one_of_forall_eq_one fun v ↦ by
        have h2le : v.valuation K 2 ≤ 1 := by
          rw [← map_ofNat (algebraMap (𝓞 K) K) 2]
          exact v.valuation_le_one (K := K) (2 : 𝓞 K)
        rcases lt_or_eq_of_le h2le with hlt | heq
        · exact hdyad v hlt (v.ideleFiniteCoord x) (hx v)
        · exact TauCeti.hilbertSymbol_eq_one_of_valued_eq_one heq (hx v)
            (by rw [v.valued_unitAtFinitePlace, valuation_integerUnit_eq_one v u])
    rw [hinf, hfin, one_mul]
  have hray : (TauCeti.GlobalNumberFields.rayClassQuotient
      (TauCeti.GlobalNumberFields.Modulus.one K)).ker ≤ φbar.ker := by
    rw [TauCeti.GlobalNumberFields.ker_rayClassQuotient]
    intro c hc
    obtain ⟨x, hx, rfl⟩ := TauCeti.GlobalNumberFields.mem_raySubgroup_iff.mp hc
    exact hcong hx
  have hφ : φ = 1 := by
    ext x
    let _ : Fintype (TauCeti.GlobalNumberFields.RayClassGroup
        (TauCeti.GlobalNumberFields.Modulus.one K)) := Fintype.ofFinite _
    have hcard : Fintype.card (TauCeti.GlobalNumberFields.RayClassGroup
        (TauCeti.GlobalNumberFields.Modulus.one K)) = NumberField.classNumber K := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (TauCeti.GlobalNumberFields.oneEquivClassGroup (K := K)).toEquiv,
        NumberField.classNumber, Nat.card_eq_fintype_card]
    have hmem : (x : IdeleClassGroup (𝓞 K) K) ^ NumberField.classNumber K ∈
        (TauCeti.GlobalNumberFields.rayClassQuotient
          (TauCeti.GlobalNumberFields.Modulus.one K)).ker := by
      rw [MonoidHom.mem_ker, map_pow, ← hcard, pow_card_eq_one]
    have hpow : (φ x) ^ NumberField.classNumber K = 1 := by
      have := hray hmem
      rw [MonoidHom.mem_ker, map_pow] at this
      exact this
    obtain ⟨k, hk⟩ := hodd
    have h1 : (φ x) ^ (2 * k + 1) = φ x := by
      rw [pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one]
    rw [← h1, ← hk, hpow, MonoidHom.one_apply]
  have ⟨hfin_sq, hreal_pos⟩ :=
    (TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter_eq_one_iff uK).mp hφ
  exact isSquare_integerUnit_of_isSquare_algebraMap
    (isSquare_of_forall_isSquare_local hfin_sq hreal_pos)

end GlobalSquareAndOddClassNumber

/-! ### Part 2, Step B: Armitage--Fröhlich unit-signature bound -/

section ArmitageFrohlichBound

private abbrev DyadicPlace (K : Type*) [Field K] [NumberField K] :=
  {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver ratTwoPlace.asIdeal}

private theorem moduleFinite_localUnitQuot {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [Finite (𝓞 K ⧸ v.asIdeal)] :
    Module.Finite (ZMod 2) (LocalUnitQuot (v.adicCompletion K)) := by
  have hfin_u : Finite (localUnitSubmodule (L := v.adicCompletion K)) := by
    have hcard := natCard_localUnitSubmodule (L := v.adicCompletion K)
    have h2 := TauCeti.card_unitSquareClasses (v.adicCompletion K) two_ne_zero
    have hres_pos : 0 < Nat.card (IsLocalRing.ResidueField
        (ValuativeRel.valuation (v.adicCompletion K)).integer) :=
      Nat.card_pos_iff.mpr ⟨⟨0⟩, inferInstance⟩
    exact Nat.finite_of_card_ne_zero (by rw [hcard, h2]; positivity)
  have hfin_q : Finite (LocalUnitQuot (v.adicCompletion K)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  exact Module.Finite.of_finite

private theorem finrank_dyadicUnitSpace {K : Type*} [Field K] [NumberField K]
    [∀ v : DyadicPlace K, Finite (𝓞 K ⧸ v.1.asIdeal)] :
    Module.finrank (ZMod 2) (∀ v : DyadicPlace K, LocalUnitQuot (v.1.adicCompletion K)) =
      Module.finrank ℚ K := by
  let _ : Fintype (DyadicPlace K) := Fintype.ofFinite (DyadicPlace K)
  have (v : DyadicPlace K) : Module.Finite (ZMod 2) (LocalUnitQuot (v.1.adicCompletion K)) :=
    moduleFinite_localUnitQuot v.1
  rw [Module.finrank_pi_fintype]
  have hsum : (∑ v : DyadicPlace K,
      Module.finrank (ZMod 2) (LocalUnitQuot (v.1.adicCompletion K))) =
      ∑ v : DyadicPlace K,
        Module.finrank (ratTwoPlace.adicCompletion ℚ) (v.1.adicCompletion K) :=
    Finset.sum_congr rfl fun v _ ↦ by have := v.2; exact finrank_localUnitQuot_adicCompletion v.1
  rw [hsum]
  exact ratTwoPlace.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K) (L := K)

private theorem injective_dyadicUnitEmbed {K : Type*} [Field K] [NumberField K]
    [∀ v : DyadicPlace K, Finite (𝓞 K ⧸ v.1.asIdeal)]
    (hodd : Odd (NumberField.classNumber K)) :
    Function.Injective
      ((LinearMap.pi fun v : DyadicPlace K ↦ dyadicUnitLocalMap v.1).comp
        (totallyPositiveIntegerUnitsQuotSquare K).subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ h0
  obtain ⟨u, hu, rfl⟩ := mem_totallyPositiveIntegerUnitsQuotSquare.mp hx
  apply Subtype.ext
  rw [Submodule.coe_zero, TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
  refine isSquare_of_isTotallyPositive_of_forall_hilbertSymbol_eq_one hodd hu fun v hv y hy ↦ ?_
  let vd : DyadicPlace K := ⟨v, (liesOver_ratTwoPlace_iff v).mpr hv⟩
  have hvd0 : dyadicUnitLocalMap vd.1 (TauCeti.elementaryTwoQuotientMk u) = 0 := congrFun h0 vd
  exact hilbertSymbol_eq_one_of_dyadicUnitLocalMap_eq_zero vd.1 u hvd0 y hy

private theorem isTotallyIsotropic_dyadicUnitEmbed {K : Type*} [Field K] [NumberField K]
    [Fintype (DyadicPlace K)] [∀ v : DyadicPlace K, Finite (𝓞 K ⧸ v.1.asIdeal)]
    {a b : ∀ v : DyadicPlace K, LocalUnitQuot (v.1.adicCompletion K)}
    (ha : a ∈ LinearMap.range
      ((LinearMap.pi fun v : DyadicPlace K ↦ dyadicUnitLocalMap v.1).comp
        (totallyPositiveIntegerUnitsQuotSquare K).subtype))
    (hb : b ∈ LinearMap.range
      ((LinearMap.pi fun v : DyadicPlace K ↦ dyadicUnitLocalMap v.1).comp
        (totallyPositiveIntegerUnitsQuotSquare K).subtype)) :
    piBilinForm (fun v : DyadicPlace K ↦ localUnitQuotForm (L := v.1.adicCompletion K)) a b =
      0 := by
  rcases ha with ⟨⟨x₁, hx₁⟩, rfl⟩
  rcases hb with ⟨⟨x₂, hx₂⟩, rfl⟩
  obtain ⟨u₁, hu₁, rfl⟩ := mem_totallyPositiveIntegerUnitsQuotSquare.mp hx₁
  obtain ⟨u₂, hu₂, rfl⟩ := mem_totallyPositiveIntegerUnitsQuotSquare.mp hx₂
  let u₁K : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u₁
  let u₂K : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u₂
  rw [← TauCeti.hilbertSign_eq_one_iff, piBilinForm_apply, TauCeti.hilbertSign_sum]
  refine (Finset.prod_congr rfl fun v _ ↦
    hilbertSign_localUnitQuotForm_dyadicUnitLocalMap v.1 u₁ u₂).trans ?_
  classical
  have hprod := TauCeti.hilbertSymbol_productFormula u₁K u₂K
  have hreal : (∏ w : {w : InfinitePlace K // w.IsReal},
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w u₁K)
        (TauCeti.unitAtRealPlace w u₂K)) = 1 :=
    Finset.prod_eq_one fun w _ ↦ TauCeti.hilbertSymbol_eq_one_of_isSquare_right _
      ((TauCeti.isSquare_unitAtRealPlace_iff w u₂K).mpr (isTotallyPositive_iff.mp hu₂ w.1 w.2))
  rw [hreal, mul_one] at hprod
  have hfin_eq : (∏ v : DyadicPlace K,
      TauCeti.hilbertSymbol (v.1.unitAtFinitePlace u₁K) (v.1.unitAtFinitePlace u₂K)) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        TauCeti.hilbertSymbol (v.unitAtFinitePlace u₁K) (v.unitAtFinitePlace u₂K) := by
    symm
    rw [finprod_eq_prod_of_mulSupport_subset _
      (s := (Finset.univ : Finset (DyadicPlace K)).image Subtype.val)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
    · intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, Finset.mem_image]
      have h2lt : v.valuation K 2 < 1 := by
        have hle : v.valuation K 2 ≤ 1 := by
          rw [← map_ofNat (algebraMap (𝓞 K) K) 2]
          exact v.valuation_le_one (K := K) (2 : 𝓞 K)
        refine lt_of_le_of_ne hle fun h2eq ↦ hv (TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one
          h2eq (valuation_integerUnit_eq_one v u₁) (valuation_integerUnit_eq_one v u₂))
      exact ⟨⟨v, (liesOver_ratTwoPlace_iff v).mpr h2lt⟩, Finset.mem_univ _, rfl⟩
  rw [hfin_eq, hprod]

/-- **Armitage--Fröhlich unit-signature bound.** For every number field $K$ of odd class number,
$2 \dim_{\mathbb{F}_2}(U_K^+ / U_K^2) \le [K : \mathbb{Q}]$. -/
theorem two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank {K : Type*} [Field K]
    [NumberField K] (hodd : Odd (NumberField.classNumber K)) :
    2 * Module.finrank (ZMod 2) (totallyPositiveIntegerUnitsQuotSquare K) ≤
      Module.finrank ℚ K := by
  let _ : Fintype (DyadicPlace K) := Fintype.ofFinite (DyadicPlace K)
  have (v : DyadicPlace K) : Finite (𝓞 K ⧸ v.1.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
  have (v : DyadicPlace K) : Module.Finite (ZMod 2) (LocalUnitQuot (v.1.adicCompletion K)) :=
    moduleFinite_localUnitQuot v.1
  let B₂ := piBilinForm fun v : DyadicPlace K ↦ localUnitQuotForm (L := v.1.adicCompletion K)
  let ι := (LinearMap.pi fun v : DyadicPlace K ↦ dyadicUnitLocalMap v.1).comp
    (totallyPositiveIntegerUnitsQuotSquare K).subtype
  have hnondeg : B₂.Nondegenerate :=
    nondegenerate_piBilinForm _ fun v ↦ nondegenerate_localUnitQuotForm (L := v.1.adicCompletion K)
  have hle := two_mul_finrank_le_of_isTotallyIsotropic B₂ hnondeg (LinearMap.range ι)
    (fun _ ha _ hb ↦ isTotallyIsotropic_dyadicUnitEmbed ha hb)
  rwa [LinearMap.finrank_range_of_inj (injective_dyadicUnitEmbed hodd),
    finrank_dyadicUnitSpace] at hle

end ArmitageFrohlichBound

/-! ### Part 2, Step C: Cyclic cubic specialization -/

section CubicGalois

variable {K : Type*} [Field K] [NumberField K]

/-- Every Galois number field of odd degree over $\mathbb{Q}$ is totally real. -/
theorem isTotallyReal_of_isGalois_of_odd_finrank [IsGalois ℚ K]
    (hodd : Odd (Module.finrank ℚ K)) : IsTotallyReal K := by
  classical
  have hsum := card_add_two_mul_card_eq_rank K
  have hr1_ne : nrRealPlaces K ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hsum
    exact Nat.not_even_iff_odd.mpr hodd ⟨nrComplexPlaces K, by omega⟩
  have hcard : 0 < Fintype.card {w : InfinitePlace K // w.IsReal} := by
    simpa [nrRealPlaces] using Nat.pos_of_ne_zero hr1_ne
  obtain ⟨⟨w₀, hw₀⟩⟩ := Fintype.card_pos_iff.mp hcard
  refine IsTotallyReal.mk fun w ↦ ?_
  let e₀ := w₀.embedding.toRatAlgHom.equivFieldRange
  have : Normal ℚ w₀.embedding.toRatAlgHom.fieldRange := Normal.of_algEquiv e₀
  have hrange : (w.embedding.toRatAlgHom.comp e₀.symm.toAlgHom).fieldRange =
      w₀.embedding.toRatAlgHom.fieldRange :=
    AlgHom.fieldRange_of_normal _
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  ext x
  have hmem : w.embedding x ∈ w₀.embedding.toRatAlgHom.fieldRange := by
    rw [← hrange]
    refine ⟨e₀ x, ?_⟩
    change w.embedding (e₀.symm (e₀ x)) = w.embedding x
    rw [e₀.symm_apply_apply]
  obtain ⟨y, hy⟩ := hmem
  have hreal0 := RingHom.congr_fun
    (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw₀)) y
  simpa [ComplexEmbedding.conjugate_coe_eq, ← hy] using hreal0

/-- **Armitage--Fröhlich theorem for cyclic cubic fields.** If $K / \mathbb{Q}$ is a Galois cubic
number field with odd class number, then every totally positive integer unit is a square:
$U_K^+ = U_K^2$. -/
theorem totallyPositiveIntegerUnits_eq_square_of_cubic_galois_odd_classNumber [IsGalois ℚ K]
    (hdeg : Module.finrank ℚ K = 3) (hodd : Odd (NumberField.classNumber K)) :
    totallyPositiveIntegerUnits (K := K) = Subgroup.square (𝓞 K)ˣ := by
  classical
  have hbound := two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank (K := K) hodd
  rw [hdeg] at hbound
  rw [← finrank_totallyPositiveIntegerUnitsQuotSquare_eq_zero_iff]
  by_contra hne0
  have hdim1 : Module.finrank (ZMod 2) (totallyPositiveIntegerUnitsQuotSquare K) = 1 := by omega
  have hcard2 : Nat.card (totallyPositiveIntegerUnitsQuotSquare K) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hdim1, pow_one]
  have : Nontrivial (totallyPositiveIntegerUnitsQuotSquare K) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard2]; norm_num
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : totallyPositiveIntegerUnitsQuotSquare K)
  obtain ⟨u, hu, hux₀⟩ := mem_totallyPositiveIntegerUnitsQuotSquare.mp x₀.2
  let actUnit (σ : K ≃ₐ[ℚ] K) : (𝓞 K)ˣ ≃* (𝓞 K)ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toMulEquiv
  have hact_coe (σ : K ≃ₐ[ℚ] K) (v : (𝓞 K)ˣ) :
      ((actUnit σ v : (𝓞 K)ˣ) : K) = σ (v : K) := rfl
  have hfix (σ : K ≃ₐ[ℚ] K) :
      TauCeti.elementaryTwoQuotientMk (actUnit σ u) = TauCeti.elementaryTwoQuotientMk u := by
    let y : totallyPositiveIntegerUnitsQuotSquare K :=
      ⟨TauCeti.elementaryTwoQuotientMk (actUnit σ u),
        (elementaryTwoQuotientMk_mem_totallyPositiveIntegerUnitsQuotSquare_iff _).mpr
          (by rw [hact_coe]; exact hu.map σ.toRingHom)⟩
    have hy0 : y ≠ 0 := fun h ↦ hx₀ (Subtype.ext (hux₀.symm.trans
      ((TauCeti.elementaryTwoQuotientMk_eq_zero_iff u).mpr (by
        have hsq : IsSquare (actUnit σ u) :=
          (TauCeti.elementaryTwoQuotientMk_eq_zero_iff _).mp (congrArg Subtype.val h)
        simpa using hsq.map (actUnit σ).symm.toMonoidHom))))
    let _ : Fintype (totallyPositiveIntegerUnitsQuotSquare K) := Fintype.ofFinite _
    have hfc2 : Fintype.card (totallyPositiveIntegerUnitsQuotSquare K) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    have hyx : y = x₀ := by
      by_contra hne
      have hsub : ({0, x₀, y} : Finset (totallyPositiveIntegerUnitsQuotSquare K)).card ≤
          Fintype.card (totallyPositiveIntegerUnitsQuotSquare K) := Finset.card_le_univ _
      have hc3 : ({0, x₀, y} : Finset (totallyPositiveIntegerUnitsQuotSquare K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)]
        simp [Ne.symm hx₀, Ne.symm hy0]
      omega
    exact (congrArg Subtype.val hyx).trans hux₀.symm
  have hprod_cls :
      TauCeti.elementaryTwoQuotientMk (∏ σ : K ≃ₐ[ℚ] K, actUnit σ u) =
        TauCeti.elementaryTwoQuotientMk u := by
    have hsum : TauCeti.elementaryTwoQuotientMk (∏ σ : K ≃ₐ[ℚ] K, actUnit σ u) =
        ∑ σ : K ≃ₐ[ℚ] K, TauCeti.elementaryTwoQuotientMk (actUnit σ u) := by
      induction (Finset.univ : Finset (K ≃ₐ[ℚ] K)) using Finset.cons_induction with
      | empty => exact TauCeti.elementaryTwoQuotientMk_one
      | cons σ s hσ ih =>
        rw [Finset.prod_cons, Finset.sum_cons, TauCeti.elementaryTwoQuotientMk_mul, ih]
    rw [hsum]
    simp_rw [hfix]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, hdeg, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      show ((3 : ℕ) : ZMod 2) = 1 from rfl, one_smul]
  have hprod_one : (∏ σ : K ≃ₐ[ℚ] K, actUnit σ u) = 1 := by
    apply Units.ext
    apply RingOfIntegers.coe_injective (K := K)
    have hcoe_prod : ((∏ σ : K ≃ₐ[ℚ] K, actUnit σ u : (𝓞 K)ˣ) : K) =
        ∏ σ : K ≃ₐ[ℚ] K, σ (u : K) := by
      change (algebraMap (𝓞 K) K) ((Units.coeHom (𝓞 K)) (∏ σ : K ≃ₐ[ℚ] K, actUnit σ u)) = _
      rw [map_prod, map_prod]
      exact Finset.prod_congr rfl fun σ _ ↦ hact_coe σ u
    rw [hcoe_prod, ← Algebra.norm_eq_prod_automorphisms]
    have hnorm_pos : 0 < Algebra.norm ℚ (u : K) :=
      norm_pos_of_isTotallyPositive (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero) hu
    have hnorm_int : Algebra.norm ℚ (u : K) = ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) :=
      (Algebra.coe_norm_int (u : 𝓞 K)).symm
    have hnorm_eq1 : Algebra.norm ℤ (u : 𝓞 K) = 1 := by
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ (S := 𝓞 K))) with h1 | hneg1
      · exact h1
      · rw [hnorm_int, hneg1] at hnorm_pos
        norm_num at hnorm_pos
    rw [hnorm_int, hnorm_eq1]
    simp
  rw [hprod_one, TauCeti.elementaryTwoQuotientMk_one] at hprod_cls
  exact hx₀ (Subtype.ext (hux₀.symm.trans hprod_cls.symm))

/-- For a Galois cubic field of odd class number, the unit signature map is surjective. -/
theorem unitSignature_surjective_of_cubic_galois_odd_classNumber [IsGalois ℚ K]
    (hdeg : Module.finrank ℚ K = 3) (hodd : Odd (NumberField.classNumber K)) :
    Function.Surjective (unitSignature (K := K)) := by
  have : IsTotallyReal K := isTotallyReal_of_isGalois_of_odd_finrank (by rw [hdeg]; exact ⟨1, rfl⟩)
  exact totallyPositiveIntegerUnits_eq_square_iff_unitSignature_surjective.mp
    (totallyPositiveIntegerUnits_eq_square_of_cubic_galois_odd_classNumber hdeg hodd)

/-- For a Galois cubic field of odd class number, the narrow and ordinary class groups coincide. -/
theorem toClassGroup_bijective_of_cubic_galois_odd_classNumber [IsGalois ℚ K]
    (hdeg : Module.finrank ℚ K = 3) (hodd : Odd (NumberField.classNumber K)) :
    Function.Bijective (toClassGroup (K := K)) :=
  toClassGroup_bijective_iff_unitSignature_surjective.mpr
    (unitSignature_surjective_of_cubic_galois_odd_classNumber hdeg hodd)

/-- For a Galois cubic field of odd class number, the narrow class number equals the ordinary class
number. -/
theorem natCard_narrowClassGroup_eq_classNumber_of_cubic_galois_odd_classNumber [IsGalois ℚ K]
    (hdeg : Module.finrank ℚ K = 3) (hodd : Odd (NumberField.classNumber K)) :
    Nat.card (NarrowClassGroup K) = NumberField.classNumber K :=
  natCard_narrowClassGroup_eq_classNumber_iff_toClassGroup_bijective.mpr
    (toClassGroup_bijective_of_cubic_galois_odd_classNumber hdeg hodd)

/-- For a Galois cubic field of odd class number, the $h(K)$-th power of every nonzero ideal admits
a totally positive generator. -/
theorem exists_isTotallyPositive_pow_classNumber_eq_span_of_cubic_galois_odd_classNumber
    [IsGalois ℚ K] (hdeg : Module.finrank ℚ K = 3) (hodd : Odd (NumberField.classNumber K))
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ α : 𝓞 K, IsTotallyPositive (α : K) ∧ I ^ NumberField.classNumber K = Ideal.span {α} :=
  exists_isTotallyPositive_pow_classNumber_eq_span_of_unitSignature_surjective
    (unitSignature_surjective_of_cubic_galois_odd_classNumber hdeg hodd) hI

end CubicGalois

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Over $\mathbb{Q}$, every totally positive integer unit is a square:
$U_{\mathbb{Q}}^+ = U_{\mathbb{Q}}^2$. -/
theorem totallyPositiveIntegerUnits_rat_eq_square :
    totallyPositiveIntegerUnits (K := ℚ) = Subgroup.square (𝓞 ℚ)ˣ := by
  have hodd : Odd (NumberField.classNumber ℚ) := by rw [Rat.classNumber_eq]; exact ⟨0, rfl⟩
  have hbound := two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank (K := ℚ) hodd
  rw [Module.finrank_self] at hbound
  exact finrank_totallyPositiveIntegerUnitsQuotSquare_eq_zero_iff.mp (by omega)

/-- Over $\mathbb{Q}$, $\dim_{\mathbb{F}_2}(U_{\mathbb{Q}}^+ / U_{\mathbb{Q}}^2) = 0$. -/
theorem finrank_totallyPositiveIntegerUnitsQuotSquare_rat :
    Module.finrank (ZMod 2) (totallyPositiveIntegerUnitsQuotSquare ℚ) = 0 :=
  finrank_totallyPositiveIntegerUnitsQuotSquare_eq_zero_iff.mpr
    totallyPositiveIntegerUnits_rat_eq_square

/-- Over $\mathbb{Q}(\sqrt{3})$, modeled by `AdjoinRoot (X ^ 2 - C (3 : ℚ))`, totally positive
integer units strictly contain unit squares, showing that the cubic-degree hypothesis in
`totallyPositiveIntegerUnits_eq_square_of_cubic_galois_odd_classNumber` cannot be weakened to
degree $2$. -/
theorem totallyPositiveIntegerUnits_adjoinRoot_sqrt_three_ne_square :
    totallyPositiveIntegerUnits (K := AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))) ≠
      Subgroup.square (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))))ˣ := by
  obtain ⟨θ, hmin, hgen⟩ := TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_three_and_adjoin_eq_top
  have : IsTotallyReal (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))) :=
    isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen (by norm_num)
  rw [ne_eq, totallyPositiveIntegerUnits_eq_square_iff_unitSignature_surjective]
  exact TauCeti.NumberField.Sqrt3.not_surjective_unitSignature_adjoinRoot

/-- Over $\mathbb{Q}(\sqrt{3})$, $h = 1$ is odd and $\dim_{\mathbb{F}_2}(U_K^+ / U_K^2) = 1$,
witnessing equality $2 \cdot 1 = 2$ in the Armitage--Fröhlich bound
`two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank`. -/
theorem finrank_totallyPositiveIntegerUnitsQuotSquare_adjoinRoot_sqrt_three :
    Module.finrank (ZMod 2) (totallyPositiveIntegerUnitsQuotSquare
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)))) = 1 := by
  have hodd : Odd (NumberField.classNumber
      (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)))) := by
    rw [TauCeti.NumberField.classNumber_adjoinRoot_sqrt_three_eq_one]; exact ⟨0, rfl⟩
  have hbound := two_mul_finrank_totallyPositiveUnits_quot_square_le_finrank hodd
  have hmon : (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ)).Monic := by monicity!
  have hdeg : Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (3 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank, AdjoinRoot.powerBasis'_dim]; compute_degree!
  have hne0 := mt finrank_totallyPositiveIntegerUnitsQuotSquare_eq_zero_iff.mp
    totallyPositiveIntegerUnits_adjoinRoot_sqrt_three_ne_square
  omega
end Witnesses
end
end NumberField
