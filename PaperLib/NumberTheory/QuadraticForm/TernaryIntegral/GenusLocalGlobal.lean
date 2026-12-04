module

public import PaperLib.NumberTheory.QuadraticForm.TernaryIntegral.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Module.Primitive
public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import TauCeti.NumberTheory.IntegralLattice.Genus
public import TauCeti.NumberTheory.IntegralLattice.Localization.Basic

import PaperLib.NumberTheory.QuadraticForm.Meyer
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Representation
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension
import TauCeti.NumberTheory.IntegralLattice.Localization.Ideals
import TauCeti.NumberTheory.Padics.LocalGlobalLattice
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RatCast
import TauCeti.NumberTheory.QuadraticForm.Global.Predicates

/-!
# Primitive Genus Local–Global Principle for Integral Lattices and Ternary Forms

This module establishes the local–global principle for primitive representations by the genus of a
nondegenerate integral lattice over `ℚ` and its specialization to integral ternary quadratic forms:

1. **Integral lattices (`TauCeti.IntegralLattice`)**:
   `TauCeti.IntegralLattice.exists_sameGenus_isPrimitive_integralNorm_eq` proves that if a
   nondegenerate integral lattice `L` represents a nonzero integer `k` over `ℝ` and primitively
   in `ℤ_[p] ⊗[ℤ] L` for every prime `p`, then some integral lattice `M` in the genus of `L`
   represents `k` at a primitive vector `w ∈ M`.
2. **Integral ternary quadratic forms (`TernaryIntegral.TernaryForm`)**:
   `TernaryIntegral.TernaryForm.Equiv.exists_primitive_eval_eq` establishes invariance of
   primitive integer representability under `GL_3(ℤ)`-equivalence, and
   `TernaryIntegral.TernaryForm.exists_sameGenus_primitive_eval_eq` specializes the lattice
   local–global theorem to any integral ternary quadratic form of nonzero discriminant.

## Main declarations

* `TauCeti.IntegralLattice.exists_sameGenus_isPrimitive_integralNorm_eq`: primitive genus
  local–global principle for nondegenerate integral lattices.
* `TernaryIntegral.TernaryForm.Equiv.exists_primitive_eval_eq`: `GL_3(ℤ)`-invariance of
  primitive integer representations.
* `TernaryIntegral.TernaryForm.exists_sameGenus_primitive_eval_eq`: primitive genus
  local–global principle for integral ternary quadratic forms.
-/

@[expose] public section

open Filter Matrix Module TensorProduct
open scoped Matrix NumberField

/-! ### 1. Primitive genus local–global principle for integral lattices -/

namespace TauCeti.IntegralLattice

private lemma baseChange_toQuadraticMap_apply {R A M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (x : A ⊗[R] M) :
    (_root_.QuadraticForm.baseChange A (B.toQuadraticMap : _root_.QuadraticForm R M)) x =
      (B.baseChange A) x x := by
  have h : _root_.QuadraticForm.baseChange A (B.toQuadraticMap : _root_.QuadraticForm R M) =
      (B.baseChange A).toQuadraticMap := by
    apply _root_.baseChange_ext; intro m; simp
  exact DFunLike.congr_fun h x

private lemma locallyRepresentsScalar_of_real_and_local {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) {k : ℤ}
    (hreal : ∃ v : ℝ ⊗[ℚ] V, (L.form.baseChange ℝ) v v = (k : ℝ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ v : L.LocalCarrier p,
      L.localIntegralForm p v v = (k : ℤ_[p])) :
    _root_.QuadraticForm.LocallyRepresentsScalar (L.form.toQuadraticMap : _root_.QuadraticForm ℚ V)
      (k : ℚ) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let bL := Module.Free.chooseBasis ℤ L
  let eL := bL.extendOfIsFullLattice ℚ
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let _ : Fintype ι := Fintype.ofFinite ι
  refine (_root_.QuadraticForm.locallyRepresentsScalar_iff _ _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Rat.HeightOneSpectrum.primesEquiv.symm.surjective v
    have : Fact p.1.Prime := ⟨p.2⟩
    obtain ⟨u, hu⟩ := hloc p.1
    let c : ι → ℤ_[p.1] := fun i ↦ (bL.baseChange ℤ_[p.1]).repr u i
    let _ : Algebra ℚ
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ) :=
      IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
    let e_p : ℚ_[p.1] ≃ₐ[ℚ]
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ :=
      (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv
    let x : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ ⊗[ℚ] V :=
      ∑ i : ι, (e_p (c i : ℚ_[p.1])) ⊗ₜ[ℚ] (eL i)
    refine (QuadraticMap.represents_iff _ _).mpr ⟨x, ?_⟩
    rw [_root_.QuadraticForm.atFinitePlace_def, baseChange_toQuadraticMap_apply]
    simp only [x, map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul,
      Algebra.smul_def]
    have he_rat (q : ℚ) : e_p (q : ℚ_[p.1]) =
        algebraMap ℚ (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).adicCompletion ℚ)
          q := by
      have hq : (q : ℚ_[p.1]) = algebraMap ℚ ℚ_[p.1] q := rfl
      rw [hq, AlgEquiv.commutes]
    have hsum_u : u = ∑ i : ι, c i • (bL.baseChange ℤ_[p.1]) i :=
      ((bL.baseChange ℤ_[p.1]).sum_repr u).symm
    have hu_sum : (k : ℤ_[p.1]) = ∑ i : ι, ∑ j : ι,
        c i * c j * (L.integralForm (bL i) (bL j) : ℤ_[p.1]) := by
      rw [← hu]; conv_lhs => rw [hsum_u]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.baseChange_apply, localIntegralForm_tmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L.isSymm_integralForm.eq (bL j) (bL i)]; ring
    have hu_padic := congrArg (algebraMap ℤ_[p.1] ℚ_[p.1]) hu_sum
    simp only [map_sum, map_mul, map_intCast, PadicInt.algebraMap_apply] at hu_padic
    have hu_comp := congrArg e_p hu_padic
    simp only [map_sum, map_mul] at hu_comp
    have hu_rat (i j : ι) :
        e_p ((L.integralForm (bL i) (bL j) : ℤ) : ℚ_[p.1]) =
          algebraMap ℚ _ (L.form (eL i) (eL j)) := by
      rw [← Rat.cast_intCast (α := ℚ_[p.1]), L.integralForm_cast,
        ← bL.extendOfIsFullLattice_apply ℚ i, ← bL.extendOfIsFullLattice_apply ℚ j]
      exact he_rat _
    have hu_comm : ∑ i : ι, ∑ j : ι, algebraMap ℚ _ (L.form (eL i) (eL j)) *
        (e_p (c i : ℚ_[p.1]) * e_p (c j : ℚ_[p.1])) = e_p (k : ℚ_[p.1]) := by
      rw [hu_comp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hu_rat i j]; ring
    calc ∑ j : ι, ∑ i : ι,
            algebraMap ℚ _ (L.form (eL i) (eL j)) * (e_p (c i : ℚ_[p.1]) * e_p (c j : ℚ_[p.1]))
        = ∑ i : ι, ∑ j : ι,
            algebraMap ℚ _ (L.form (eL i) (eL j)) * (e_p (c i : ℚ_[p.1]) * e_p (c j : ℚ_[p.1])) :=
          Finset.sum_comm
      _ = e_p (k : ℚ_[p.1]) := hu_comm
      _ = algebraMap ℚ _ (k : ℚ) := he_rat (k : ℚ)
  · obtain ⟨v, hv⟩ := hreal
    let c : ι → ℝ := fun i ↦ (eL.baseChange ℝ).repr v i
    have hv_sum : v = ∑ i : ι, c i • (eL.baseChange ℝ) i := ((eL.baseChange ℝ).sum_repr v).symm
    have hsum : ∑ i : ι, ∑ j : ι, c i * c j * (L.form (eL i) (eL j) : ℝ) = (k : ℝ) := by
      rw [← hv]
      conv_rhs => rw [hv_sum]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
        mul_one, Finset.mul_sum, eq_ratCast]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [L.isSymm.eq (eL i) (eL j)]
      ring
    let _ : Algebra ℚ ℝ := (NumberField.InfinitePlace.embedding_of_isReal w.2).toAlgebra
    let _ : Module ℚ ℝ := Algebra.toModule
    refine (QuadraticMap.represents_iff _ _).mpr ⟨∑ i : ι, c i ⊗ₜ[ℚ] (eL i), ?_⟩
    rw [_root_.QuadraticForm.atRealPlace_def, baseChange_toQuadraticMap_apply]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra, eq_ratCast]
    rw [Finset.sum_comm]
    calc ∑ i : ι, ∑ j : ι, (L.form (eL i) (eL j) : ℝ) * (c i * c j)
        = ∑ i : ι, ∑ j : ι, c i * c j * (L.form (eL i) (eL j) : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((k : ℤ) : ℝ) := hsum

private lemma exists_rat_form_apply_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) [L.IsNondegenerate] {k : ℤ}
    (hreal : ∃ v : ℝ ⊗[ℚ] V, (L.form.baseChange ℝ) v v = (k : ℝ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ v : L.LocalCarrier p,
      L.localIntegralForm p v v = (k : ℤ_[p])) :
    ∃ r : V, L.form r r = (k : ℚ) := by
  have _ : FiniteDimensional ℚ V := L.finiteDimensional
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hQ0 : L.form.toQuadraticMap.Nondegenerate :=
    L.form_nondegenerate.toQuadraticMap L.form_flip
  have hloc_rep :
      _root_.QuadraticForm.LocallyRepresentsScalar
        (L.form.toQuadraticMap : _root_.QuadraticForm ℚ V) (k : ℚ) :=
    locallyRepresentsScalar_of_real_and_local L hreal hloc
  have hiso := _root_.QuadraticForm.not_anisotropic_of_isLocallyIsotropic_rat
    (((-(k : ℚ)) • (QuadraticMap.sq : _root_.QuadraticForm ℚ ℚ)).prod L.form.toQuadraticMap)
    hloc_rep.isLocallyIsotropic_smul_sq_prod
  obtain ⟨⟨t, y⟩, hne, hzero⟩ := (QuadraticMap.not_anisotropic_iff_exists _).mp hiso
  simp only [QuadraticMap.prod_apply, smul_apply, QuadraticMap.sq_apply,
    smul_eq_mul, LinearMap.BilinMap.toQuadraticMap_apply] at hzero
  by_cases ht : t = 0
  · subst ht
    have hy0 : y ≠ 0 := fun hy ↦ hne (Prod.ext rfl hy)
    have hyQ : L.form.toQuadraticMap y = 0 := by simpa using hzero
    exact (QuadraticMap.represents_iff _ _).mp
      (QuadraticMap.represents_of_nondegenerate_of_not_anisotropic L.form.toQuadraticMap hQ0
        ((QuadraticMap.not_anisotropic_iff_exists _).mpr ⟨y, hy0, hyQ⟩) (k : ℚ))
  · refine ⟨t⁻¹ • y, ?_⟩
    simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]
    have hyk : L.form y y = (k : ℚ) * (t * t) := by linear_combination hzero
    rw [hyk]; field_simp [ht]

private lemma exists_padic_isometry_image_mem_and_not_p_inv {V : Type*} [AddCommGroup V]
    [Module ℚ V] (L : IntegralLattice V) {k : ℤ} (hk : k ≠ 0) (r : V) (hr : L.form r r = k)
    (p : ℕ) [Fact p.Prime] (u : L.LocalCarrier p) (hu : L.localIntegralForm p u u = (k : ℤ_[p]))
    (hprim : ¬ ∃ w : L.LocalCarrier p, (p : ℤ_[p]) • w = u) :
    ∃ σ : (L.completedRationalForm p).IsometryEquiv (L.completedRationalForm p),
      (1 : ℚ_[p]) ⊗ₜ[ℚ] r ∈
        (L.carrier.padicLocalization p).map (σ.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p]) ∧
      ((p : ℚ_[p])⁻¹ • ((1 : ℚ_[p]) ⊗ₜ[ℚ] r)) ∉
        (L.carrier.padicLocalization p).map
          (σ.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p]) := by
  have : CharZero ℚ_[p] := charZero_of_injective_algebraMap (Rat.cast_injective (α := ℚ_[p]))
  let _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  have : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℚ] V) :=
    Module.Finite.of_basis (L.rationalBasis.baseChange ℚ_[p])
  let Qp : _root_.QuadraticForm ℚ_[p] (ℚ_[p] ⊗[ℚ] V) :=
    (L.completedRationalForm p).toQuadraticMap
  let x_p : ℚ_[p] ⊗[ℚ] V := L.localizationToCompletion p u
  let r_p : ℚ_[p] ⊗[ℚ] V := (1 : ℚ_[p]) ⊗ₜ[ℚ] r
  have hx_val : Qp x_p = (k : ℚ_[p]) := by
    change L.completedRationalForm p (L.localizationToCompletion p u)
      (L.localizationToCompletion p u) = (k : ℚ_[p])
    rw [L.completedRationalForm_localizationToCompletion, hu]
    simp
  have hr_val : Qp r_p = (k : ℚ_[p]) := by
    change L.completedRationalForm p ((1 : ℚ_[p]) ⊗ₜ[ℚ] r) ((1 : ℚ_[p]) ⊗ₜ[ℚ] r) = (k : ℚ_[p])
    rw [L.completedRationalForm_tmul, hr]; simp
  have hk0 : (k : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hx0 : x_p ≠ 0 := fun h ↦ hk0 (by rw [← hx_val, h, map_zero])
  have hr0 : r_p ≠ 0 := fun h ↦ hk0 (by rw [← hr_val, h, map_zero])
  let W : Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ] V) := Submodule.span ℚ_[p] {x_p}
  let W' : Submodule ℚ_[p] (ℚ_[p] ⊗[ℚ] V) := Submodule.span ℚ_[p] {r_p}
  let e₁ : ℚ_[p] ≃ₗ[ℚ_[p]] W := LinearEquiv.toSpanNonzeroSingleton ℚ_[p] _ x_p hx0
  let e₂ : ℚ_[p] ≃ₗ[ℚ_[p]] W' := LinearEquiv.toSpanNonzeroSingleton ℚ_[p] _ r_p hr0
  let φ : (Qp.restrict W).IsometryEquiv (Qp.restrict W') :=
    { toLinearEquiv := e₁.symm.trans e₂
      map_app' := fun z ↦ by
        obtain ⟨c, rfl⟩ := e₁.surjective z
        change Qp (e₂ (e₁.symm (e₁ c)) : ℚ_[p] ⊗[ℚ] V) = Qp (e₁ c : ℚ_[p] ⊗[ℚ] V)
        rw [e₁.symm_apply_apply]
        change Qp (c • r_p) = Qp (c • x_p)
        rw [Qp.map_smul, Qp.map_smul, hx_val, hr_val] }
  have hW_nondeg : (Qp.restrict W).Nondegenerate := by
    refine TauCeti.nondegenerate_of_span_singleton_eq_top
      (v := (⟨x_p, Submodule.subset_span (Set.mem_singleton x_p)⟩ : W)) ?_ ?_
    · rw [eq_top_iff]; intro z _
      obtain ⟨c, rfl⟩ := e₁.surjective z
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · change Qp x_p ≠ 0; rw [hx_val]; exact hk0
  obtain ⟨σQ, hσQ⟩ := φ.exists_extension hW_nondeg
  have hσ_bil : ∀ a b : ℚ_[p] ⊗[ℚ] V,
      L.completedRationalForm p (σQ a) (σQ b) = L.completedRationalForm p a b := by
    intro a b
    have h2 : (2 : ℚ_[p]) * L.completedRationalForm p (σQ a) (σQ b) =
        (2 : ℚ_[p]) * L.completedRationalForm p a b := by
      have hsym := L.isSymm_completedRationalForm p
      have hadd := σQ.map_app (a + b)
      have ha := σQ.map_app a
      have hb := σQ.map_app b
      simp only [Qp, map_add, LinearMap.BilinMap.toQuadraticMap_apply, map_add,
        LinearMap.add_apply, hsym.eq b a, hsym.eq (σQ b) (σQ a)] at hadd ha hb
      linear_combination hadd - ha - hb
    exact mul_left_cancel₀ two_ne_zero h2
  let σ : (L.completedRationalForm p).IsometryEquiv (L.completedRationalForm p) :=
    { toLinearEquiv := σQ.toLinearEquiv
      map_app' := fun a b ↦ hσ_bil a b }
  have hσ_xp : σ x_p = r_p := by
    have h := hσQ ⟨x_p, Submodule.subset_span (Set.mem_singleton x_p)⟩
    have hφ1 : (φ ⟨x_p, Submodule.subset_span (Set.mem_singleton x_p)⟩ : ℚ_[p] ⊗[ℚ] V) =
        r_p := by
      have h1 : (⟨x_p, Submodule.subset_span (Set.mem_singleton x_p)⟩ : W) = e₁ 1 :=
        Subtype.ext (congrArg Subtype.val
          (LinearEquiv.toSpanNonzeroSingleton_one ℚ_[p] _ x_p hx0).symm)
      change (e₂ (e₁.symm _) : ℚ_[p] ⊗[ℚ] V) = r_p
      rw [h1, e₁.symm_apply_apply]
      change (1 : ℚ_[p]) • r_p = r_p
      exact one_smul _ _
    exact h.trans hφ1
  refine ⟨σ, ?_, ?_⟩
  · refine ⟨x_p, ?_, hσ_xp⟩
    rw [← L.range_localizationToCompletion p]
    exact ⟨u, rfl⟩
  · rintro ⟨y, hy, hy_eq⟩
    have hy' : σ ((p : ℚ_[p]) • y) = r_p := by
      change σ.toLinearEquiv ((p : ℚ_[p]) • y) = r_p
      rw [σ.toLinearEquiv.map_smul, show σ.toLinearEquiv y = (p : ℚ_[p])⁻¹ • r_p from hy_eq,
        smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), one_smul]
    have hpy_eq : (p : ℚ_[p]) • y = x_p := σ.injective (hy'.trans hσ_xp.symm)
    have hy_loc : y ∈ LinearMap.range (L.localizationToCompletion p) := by
      rwa [L.range_localizationToCompletion p]
    obtain ⟨w, hw⟩ := hy_loc
    apply hprim ⟨w, ?_⟩
    apply L.localizationToCompletion_injective p
    change L.localizationToCompletion p ((p : ℤ_[p]) • w) = x_p
    rw [map_smul, show (p : ℤ_[p]) • L.localizationToCompletion p w =
      (p : ℚ_[p]) • L.localizationToCompletion p w from rfl, hw, hpy_eq]

private lemma p_inv_smul_one_tmul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : ℕ) [Fact p.Prime] (r : V) :
    ((p : ℚ_[p])⁻¹ • ((1 : ℚ_[p]) ⊗ₜ[ℚ] r)) = (1 : ℚ_[p]) ⊗ₜ[ℚ] ((p : ℚ)⁻¹ • r) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one, map_inv₀, map_natCast]

/-- **Primitive genus local–global principle for integral lattices**: if a nondegenerate integral
lattice `L` over `ℚ` represents a nonzero integer `k` over `ℝ` and primitively in `ℤ_[p] ⊗[ℤ] L`
for every prime `p`, then there is an integral lattice `M` in the genus of `L` and a primitive
vector `w ∈ M` with `M.integralNorm w = k`. -/
theorem exists_sameGenus_isPrimitive_integralNorm_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) [L.IsNondegenerate] {k : ℤ} (hk : k ≠ 0)
    (hreal : ∃ v : ℝ ⊗[ℚ] V, (L.form.baseChange ℝ) v v = (k : ℝ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ v : L.LocalCarrier p,
      L.localIntegralForm p v v = (k : ℤ_[p]) ∧ ¬ ∃ u : L.LocalCarrier p, (p : ℤ_[p]) • u = v) :
    ∃ M : IntegralLattice V, L.SameGenus M ∧
      ∃ w : M, M.integralNorm w = k ∧ TauCeti.IsPrimitive w := by
  classical
  obtain ⟨r, hr⟩ := exists_rat_form_apply_eq L hreal (fun p _ ↦ let ⟨v, hv, _⟩ := hloc p; ⟨v, hv⟩)
  have hr0 : r ≠ 0 := fun h ↦ hk (by exact_mod_cast by simpa [h] using hr.symm)
  let bL := Module.Free.chooseBasis ℤ L
  let eL := bL.extendOfIsFullLattice ℚ
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcoord0 : ∃ i₀ : ι, eL.repr r i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hr0 (eL.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  obtain ⟨i₀, hi₀⟩ := hcoord0
  let goodPrime (p : Nat.Primes) : Prop :=
    (∀ i : ι, ‖(eL.repr r i : ℚ_[p.1])‖ ≤ 1) ∧ ∃ i : ι, ‖(eL.repr r i : ℚ_[p.1])‖ = 1
  have hgood_ev : ∀ᶠ p : Nat.Primes in cofinite, goodPrime p := by
    have h1 : ∀ᶠ p : Nat.Primes in cofinite, ∀ i : ι, ‖(eL.repr r i : ℚ_[p.1])‖ ≤ 1 :=
      Filter.eventually_all.mpr fun i ↦ Padic.eventually_norm_rat_le_one (eL.repr r i)
    have h2 : ∀ᶠ p : Nat.Primes in cofinite, ‖(eL.repr r i₀ : ℚ_[p.1])‖ = 1 :=
      Padic.eventually_norm_rat_eq_one hi₀
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, i₀, hp2⟩
  have hbad_wit : ∀ p : Nat.Primes,
      ∃ σ : (L.completedRationalForm p.1).IsometryEquiv (L.completedRationalForm p.1),
        (goodPrime p → σ = LinearMap.BilinForm.IsometryEquiv.refl _) ∧
        (1 : ℚ_[p.1]) ⊗ₜ[ℚ] r ∈
          (L.carrier.padicLocalization p.1).map
            (σ.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p.1]) ∧
        ((p.1 : ℚ_[p.1])⁻¹ • ((1 : ℚ_[p.1]) ⊗ₜ[ℚ] r)) ∉
          (L.carrier.padicLocalization p.1).map
            (σ.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p.1]) := by
    intro p
    have : Fact p.1.Prime := ⟨p.2⟩
    by_cases hp : goodPrime p
    · refine ⟨LinearMap.BilinForm.IsometryEquiv.refl _, fun _ ↦ rfl, ?_, ?_⟩
      · simp only [LinearMap.BilinForm.IsometryEquiv.refl, LinearEquiv.refl_toLinearMap,
          LinearMap.restrictScalars_id, Submodule.map_id]
        rw [← L.range_localizationToCompletion p.1,
          L.mem_range_localizationToCompletion_iff p.1 bL]
        intro i
        have hrepr : ((eL.baseChange ℚ_[p.1]).repr ((1 : ℚ_[p.1]) ⊗ₜ[ℚ] r)) i =
            (eL.repr r i : ℚ_[p.1]) := by
          rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, eq_ratCast]
        rw [hrepr]
        exact hp.1 i
      · simp only [LinearMap.BilinForm.IsometryEquiv.refl, LinearEquiv.refl_toLinearMap,
          LinearMap.restrictScalars_id, Submodule.map_id]
        rw [← L.range_localizationToCompletion p.1,
          L.mem_range_localizationToCompletion_iff p.1 bL]
        obtain ⟨i₁, hi₁⟩ := hp.2
        intro hmem
        have hi := hmem i₁
        have hrepr : ((eL.baseChange ℚ_[p.1]).repr ((p.1 : ℚ_[p.1])⁻¹ •
            ((1 : ℚ_[p.1]) ⊗ₜ[ℚ] r))) i₁ =
            (p.1 : ℚ_[p.1])⁻¹ * (eL.repr r i₁ : ℚ_[p.1]) := by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.baseChange_repr_tmul,
            Algebra.smul_def, mul_one, eq_ratCast]
        rw [hrepr, norm_mul, norm_inv, hi₁, mul_one] at hi
        have hlt : ‖(p.1 : ℚ_[p.1])‖ < 1 := by
          simpa using (PadicInt.norm_p_lt_one (p := p.1))
        have hpos : 0 < ‖(p.1 : ℚ_[p.1])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
        exact absurd (one_lt_inv₀ hpos |>.mpr hlt) hi.not_gt
    · obtain ⟨u, hu, hprim⟩ := hloc p.1
      obtain ⟨σ, hmem, hnmem⟩ :=
        exists_padic_isometry_image_mem_and_not_p_inv L hk r hr p.1 u hu hprim
      exact ⟨σ, fun h ↦ absurd h hp, hmem, hnmem⟩
  choose σ hσ_good hσ_mem hσ_nmem using hbad_wit
  let X (p : Nat.Primes) : Submodule ℤ_[p.1] (ℚ_[p.1] ⊗[ℚ] V) :=
    (L.carrier.padicLocalization p.1).map
      ((σ p).toLinearEquiv.toLinearMap.restrictScalars ℤ_[p.1])
  have (p : Nat.Primes) : (X p).IsFullLattice ℚ_[p.1] :=
    Submodule.isFullLattice_map (L.carrier.padicLocalization p.1)
      (σ p).toLinearEquiv.toLinearMap (σ p).toLinearEquiv.surjective
  have hX_ev : ∀ᶠ p : Nat.Primes in cofinite, X p = L.carrier.padicLocalization p.1 := by
    filter_upwards [hgood_ev] with p hp
    rw [show X p = (L.carrier.padicLocalization p.1).map
      ((σ p).toLinearEquiv.toLinearMap.restrictScalars ℤ_[p.1]) from rfl, hσ_good p hp]
    ext z; simp [LinearMap.BilinForm.IsometryEquiv.refl]
  obtain ⟨Mcarr, ⟨_, hMcarr_loc⟩, -⟩ :=
    Submodule.existsUnique_isFullLattice_padicLocalization_eq X hX_ev
  have hdual : Mcarr ≤ L.form.dualSubmodule Mcarr := by
    intro x hx
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Submodule.mem_one]
    have hden : (L.form x y).den = 1 := by
      refine Padic.forall_norm_rat_le_one_iff_den_eq_one.mp fun p ↦ ?_
      have hx_p : (1 : ℚ_[p.1]) ⊗ₜ[ℚ] x ∈ X p := by
        rw [← hMcarr_loc p]
        exact (Submodule.mem_iff_forall_one_tmul_mem_padicLocalization x).mp hx p
      have hy_p : (1 : ℚ_[p.1]) ⊗ₜ[ℚ] y ∈ X p := by
        rw [← hMcarr_loc p]
        exact (Submodule.mem_iff_forall_one_tmul_mem_padicLocalization y).mp hy p
      obtain ⟨x₀, hx₀, hx_eq⟩ := hx_p
      obtain ⟨y₀, hy₀, hy_eq⟩ := hy_p
      rw [← L.range_localizationToCompletion p.1] at hx₀ hy₀
      obtain ⟨a, ha⟩ := hx₀
      obtain ⟨b, hb⟩ := hy₀
      have hcast : ((L.form x y : ℚ) : ℚ_[p.1]) =
          algebraMap ℤ_[p.1] ℚ_[p.1] (L.localIntegralForm p.1 a b) := by
        have h1 : ((L.form x y : ℚ) : ℚ_[p.1]) =
            L.completedRationalForm p.1 ((1 : ℚ_[p.1]) ⊗ₜ[ℚ] x) ((1 : ℚ_[p.1]) ⊗ₜ[ℚ] y) := by
          rw [L.completedRationalForm_tmul, one_mul, one_mul]
        rw [h1, ← hx_eq, ← hy_eq]
        change L.completedRationalForm p.1 (σ p x₀) (σ p y₀) = _
        rw [(σ p).map_app, ← ha, ← hb, L.completedRationalForm_localizationToCompletion]
      rw [hcast, PadicInt.algebraMap_apply]
      exact PadicInt.norm_le_one _
    refine ⟨(L.form x y).num, ?_⟩
    conv_rhs => rw [← Rat.num_div_den (L.form x y), hden]
    simp [algebraMap_int_eq]
  let M : IntegralLattice V := ofSubmodule Mcarr L.form L.isSymm hdual
  have hsame : L.SameGenus M := by
    let eform : L.form.IsometryEquiv M.form :=
      { toLinearEquiv := LinearEquiv.refl ℚ V
        map_app' := fun x y ↦ by rw [ofSubmodule_form]; rfl }
    refine (sameGenus_iff_localIntegralForm_equivalent ⟨eform⟩).mpr fun p _ ↦ ?_
    let p' : Nat.Primes := ⟨p, Fact.out⟩
    have hMloc_range : LinearMap.range (M.localizationToCompletion p) =
        Mcarr.padicLocalization p := by
      rw [M.range_localizationToCompletion p, ofSubmodule_carrier]
    have hX_p : Mcarr.padicLocalization p =
        (L.carrier.padicLocalization p).map
          ((σ p').toLinearEquiv.toLinearMap.restrictScalars ℤ_[p]) :=
      hMcarr_loc p'
    have hbij : Function.Bijective fun a : L.LocalCarrier p ↦
        (⟨(σ p') (L.localizationToCompletion p a), by
          rw [hMloc_range, hX_p]
          exact ⟨L.localizationToCompletion p a,
            by rw [← L.range_localizationToCompletion p]; exact ⟨a, rfl⟩, rfl⟩⟩ :
          LinearMap.range (M.localizationToCompletion p)) := by
      constructor
      · intro a₁ a₂ h
        apply L.localizationToCompletion_injective p
        exact (σ p').injective (Subtype.ext_iff.mp h)
      · rintro ⟨z, hz⟩
        rw [hMloc_range, hX_p] at hz
        obtain ⟨z₀, hz₀, rfl⟩ := hz
        rw [← L.range_localizationToCompletion p] at hz₀
        obtain ⟨a, rfl⟩ := hz₀
        exact ⟨a, rfl⟩
    let φ₁ : L.LocalCarrier p ≃ₗ[ℤ_[p]] LinearMap.range (M.localizationToCompletion p) :=
      LinearEquiv.ofBijective
        ({ toFun := fun a ↦ ⟨(σ p') (L.localizationToCompletion p a), by
            rw [hMloc_range, hX_p]
            exact ⟨L.localizationToCompletion p a,
              by rw [← L.range_localizationToCompletion p]; exact ⟨a, rfl⟩, rfl⟩⟩
           map_add' := fun a₁ a₂ ↦ by ext; simp
           map_smul' := fun c a ↦ Subtype.ext <| by
            dsimp only
            rw [Submodule.coe_smul_of_tower, RingHom.id_apply, map_smul]
            exact ((σ p').toLinearEquiv.toLinearMap.restrictScalars ℤ_[p]).map_smul c _ } :
          L.LocalCarrier p →ₗ[ℤ_[p]] LinearMap.range (M.localizationToCompletion p)) hbij
    let φ₂ : M.LocalCarrier p ≃ₗ[ℤ_[p]] LinearMap.range (M.localizationToCompletion p) :=
      LinearEquiv.ofInjective (M.localizationToCompletion p)
        (M.localizationToCompletion_injective p)
    refine ⟨{ toLinearEquiv := φ₁.trans φ₂.symm, map_app' := fun a b ↦ ?_ }⟩
    apply PadicInt.ext
    change algebraMap ℤ_[p] ℚ_[p] (M.localIntegralForm p (φ₂.symm (φ₁ a)) (φ₂.symm (φ₁ b))) =
      algebraMap ℤ_[p] ℚ_[p] (L.localIntegralForm p a b)
    rw [← M.completedRationalForm_localizationToCompletion,
      ← L.completedRationalForm_localizationToCompletion]
    have hMloc (x : LinearMap.range (M.localizationToCompletion p)) :
        M.localizationToCompletion p (φ₂.symm x) = x.1 :=
      congrArg Subtype.val (φ₂.apply_symm_apply x)
    have hM_comp : M.completedRationalForm p = L.completedRationalForm p := by
      rw [M.completedRationalForm_def, L.completedRationalForm_def, ofSubmodule_form]
    rw [hMloc, hMloc, hM_comp]
    change L.completedRationalForm p ((σ p') (L.localizationToCompletion p a))
      ((σ p') (L.localizationToCompletion p b)) = _
    exact (σ p').map_app _ _
  have hr_mem : r ∈ Mcarr := by
    rw [Submodule.mem_iff_forall_one_tmul_mem_padicLocalization]
    intro p; rw [hMcarr_loc p]; exact hσ_mem p
  let w : M := ⟨r, by rw [ofSubmodule_carrier]; exact hr_mem⟩
  refine ⟨M, hsame, w, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [M.integralNorm_cast, M.norm_apply]
    change M.form r r = (k : ℚ)
    rw [ofSubmodule_form]; exact hr
  · have hw0 : w ≠ 0 := fun h ↦ hr0 (congrArg Subtype.val h)
    obtain ⟨d, y, hd, hy_prim, hwy⟩ := TauCeti.exists_eq_zsmul_isPrimitive hw0
    have hd1 : d = 1 := by
      by_contra hdne
      have hd2 : 2 ≤ d.natAbs := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d.natAbs ≠ 1)
      let p' : Nat.Primes := ⟨p, hp⟩
      have : Fact p'.1.Prime := ⟨hp⟩
      have hpdz : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
      obtain ⟨q, rfl⟩ := hpdz
      have hpinv : ((p'.1 : ℚ_[p'.1])⁻¹ • ((1 : ℚ_[p'.1]) ⊗ₜ[ℚ] r)) ∈ X p' := by
        rw [p_inv_smul_one_tmul p'.1 r, ← hMcarr_loc p']
        refine (Submodule.mem_iff_forall_one_tmul_mem_padicLocalization ((p'.1 : ℚ)⁻¹ • r)).mp
          ?_ p'
        have heq : (p'.1 : ℚ)⁻¹ • r = ((q • y : M) : V) := by
          dsimp only [p']
          have h1 : r = (p : ℤ) • ((q • y : M) : V) := by
            have hwy' := congrArg Subtype.val hwy
            simpa [w, mul_smul] using hwy'
          rw [h1, ← Int.cast_smul_eq_zsmul ℚ (p : ℤ), Int.cast_natCast, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_smul]
        rw [heq, ← ofSubmodule_carrier Mcarr L.form L.isSymm hdual]
        exact (q • y).2
      exact hσ_nmem p' hpinv
    rw [hd1, one_smul] at hwy
    rwa [hwy]

end TauCeti.IntegralLattice

/-! ### 2. Primitive genus local–global principle for ternary forms -/

namespace TernaryIntegral

namespace TernaryForm

/-- `GL_3(ℤ)`-equivalence preserves existence of a primitive integer representation of `m`. -/
theorem Equiv.exists_primitive_eval_eq {f g : TernaryForm} (hfg : f.Equiv g) {m : ℤ}
    (hw : ∃ w : Fin 3 → ℤ, f.eval w = m ∧ Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1) :
    ∃ v : Fin 3 → ℤ, g.eval v = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  obtain ⟨U, ⟨u, hu⟩, hM⟩ := hfg
  obtain ⟨w, hfw, hgcd⟩ := hw
  let Uinv : Matrix (Fin 3) (Fin 3) ℤ := (u⁻¹ : ℤˣ).val • U.adjugate
  have hUUinv : U * Uinv = 1 := by
    dsimp only [Uinv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  let v : Fin 3 → ℤ := Uinv.mulVec w
  have hUv : U.mulVec v = w := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hUUinv, Matrix.one_mulVec]
  refine ⟨v, ?_, ?_⟩
  · have h2 : 2 * g.eval v = 2 * f.eval w := by
      rw [f.two_mul_eval, g.two_mul_eval, ← hM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hUv]
    omega
  · by_contra hne
    have hdiv : ∀ d : ℕ, d ∣ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) → d ∣ 1 := by
      intro d hd
      rw [← hgcd]
      have hd' : (d : ℤ) ∣ (Int.gcd (v 0) (Int.gcd (v 1) (v 2)) : ℤ) := Int.ofNat_dvd.mpr hd
      have hd0 : (d : ℤ) ∣ v 0 := dvd_trans hd' (Int.gcd_dvd_left _ _)
      have hd12 : (d : ℤ) ∣ (Int.gcd (v 1) (v 2) : ℤ) := dvd_trans hd' (Int.gcd_dvd_right _ _)
      have hd1 : (d : ℤ) ∣ v 1 := dvd_trans hd12 (Int.gcd_dvd_left _ _)
      have hd2 : (d : ℤ) ∣ v 2 := dvd_trans hd12 (Int.gcd_dvd_right _ _)
      have hw_dvd (i : Fin 3) : (d : ℤ) ∣ w i := by
        rw [← hUv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_right hd2 _)
      exact Int.dvd_gcd (hw_dvd 0) (Int.ofNat_dvd.mpr (Int.dvd_gcd (hw_dvd 1) (hw_dvd 2)))
    exact hne (Nat.dvd_one.mp (hdiv _ dvd_rfl))

/-- **Primitive genus local–global principle for ternary quadratic forms**: if `f` has nonzero
discriminant and `m ≠ 0` is represented over `ℝ` and primitively over `ℤ_[p]` for every prime `p`,
then some form `g` in the genus of `f` primitively represents `m` over `ℤ`. -/
theorem exists_sameGenus_primitive_eval_eq (f : TernaryForm) (hf : f.discriminant ≠ 0)
    {m : ℤ} (hm : m ≠ 0)
    (hreal : ∃ v : Fin 3 → ℝ, f.evalReal v = (m : ℝ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ v : Fin 3 → ℤ_[p],
      f.evalOver v = (m : ℤ_[p]) ∧ (IsUnit (v 0) ∨ IsUnit (v 1) ∨ IsUnit (v 2))) :
    ∃ g : TernaryForm, f.SameGenus g ∧
      ∃ w : Fin 3 → ℤ, g.eval w = m ∧ Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1 := by
  have : f.toIntegralLattice.IsNondegenerate := f.isNondegenerate_toIntegralLattice hf
  have hreal' : ∃ v : ℝ ⊗[ℚ] (Fin 3 → ℚ),
      (f.toIntegralLattice.form.baseChange ℝ) v v = ((2 * m : ℤ) : ℝ) := by
    obtain ⟨v, hv⟩ := hreal
    refine ⟨∑ i : Fin 3, v i ⊗ₜ[ℚ] (Pi.basisFun ℚ (Fin 3) i), ?_⟩
    simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul,
      Algebra.smul_def, eq_ratCast]
    have hM (i j : Fin 3) :
        ((f.toIntegralLattice.form (Pi.basisFun ℚ (Fin 3) i)
          (Pi.basisFun ℚ (Fin 3) j) : ℚ) : ℝ) = (f.gramMatrix i j : ℝ) := by
      have hb (k : Fin 3) : (f.toIntegralLatticeBasis k : Fin 3 → ℚ) = Pi.basisFun ℚ (Fin 3) k :=
        TauCeti.IntegralLattice.ofGramMatrix.coe_basis _ _ _ k
      have h1 : f.toIntegralLattice.form (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) =
          (f.gramMatrix i j : ℚ) := by
        rw [← hb i, ← hb j, ← TauCeti.IntegralLattice.integralForm_cast,
          ← TauCeti.IntegralLattice.gramMatrix_apply, f.gramMatrix_toIntegralLatticeBasis]
      rw [h1]; norm_cast
    simp_rw [hM, Fin.sum_univ_three, gramMatrix_apply]
    rw [TernaryForm.evalReal_apply] at hv
    push_cast at hv ⊢
    linear_combination 2 * hv
  have hloc' : ∀ (p : ℕ) [Fact p.Prime], ∃ v : f.toIntegralLattice.LocalCarrier p,
      f.toIntegralLattice.localIntegralForm p v v = ((2 * m : ℤ) : ℤ_[p]) ∧
      ¬ ∃ u : f.toIntegralLattice.LocalCarrier p, (p : ℤ_[p]) • u = v := by
    intro p _
    obtain ⟨v, hv, hunit⟩ := hloc p
    let bL := f.toIntegralLatticeBasis
    refine ⟨∑ i : Fin 3, v i • (bL.baseChange ℤ_[p]) i, ?_, ?_⟩
    · have hgram : f.toIntegralLattice.gramMatrix bL = f.gramMatrix :=
        f.gramMatrix_toIntegralLatticeBasis
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.baseChange_apply, TauCeti.IntegralLattice.localIntegralForm_tmul,
        ← TauCeti.IntegralLattice.gramMatrix_apply]
      simp_rw [hgram, Fin.sum_univ_three, gramMatrix_apply]
      have h2 := congrArg (2 * ·) hv
      rw [f.two_mul_evalOver] at h2
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.map_apply,
        gramMatrix_apply] at h2
      push_cast at h2 ⊢
      linear_combination h2
    · rintro ⟨u, hu⟩
      have hcoord (i : Fin 3) : (p : ℤ_[p]) * (bL.baseChange ℤ_[p]).repr u i = v i := by
        have h1 := congrArg (fun z ↦ (bL.baseChange ℤ_[p]).repr z i) hu
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum] at h1
        fin_cases i <;> simpa [Fin.sum_univ_three] using h1
      have hnot_u : ∀ i : Fin 3, ¬ IsUnit (v i) := fun i hi ↦ by
        rw [← hcoord i] at hi
        exact (PadicInt.not_isUnit_iff_dvd.mpr dvd_rfl) (isUnit_of_mul_isUnit_left hi)
      rcases hunit with h0 | h1 | h2
      · exact hnot_u 0 h0
      · exact hnot_u 1 h1
      · exact hnot_u 2 h2
  obtain ⟨M, hsame, wM, hwM, hprim⟩ :=
    TauCeti.IntegralLattice.exists_sameGenus_isPrimitive_integralNorm_eq
      f.toIntegralLattice (by omega : (2 * m : ℤ) ≠ 0) hreal' hloc'
  have hMeven : M.IsEven := hsame.isEven_iff.mp f.isEven_toIntegralLattice
  have hfin : Module.finrank ℤ M = 3 := by
    rw [M.finrank_carrier, Module.finrank_fin_fun]
  let b : Module.Basis (Fin 3) ℤ M := Module.finBasisOfFinrankEq ℤ M hfin
  let G : Matrix (Fin 3) (Fin 3) ℤ := M.gramMatrix b
  have hGs : G.IsSymm := M.isSymm_gramMatrix b
  have hGeven (i : Fin 3) : Even (G i i) := by
    dsimp only [G]
    rw [TauCeti.IntegralLattice.gramMatrix_apply, ← TauCeti.IntegralLattice.integralNorm_apply]
    exact (M.isEven_iff_basis b).mp hMeven i
  let g : TernaryForm := ⟨G 0 0 / 2, G 1 1 / 2, G 2 2 / 2, G 1 2, G 0 2, G 0 1⟩
  have hg_gram : g.gramMatrix = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [g, gramMatrix_apply]
    · change 2 * (G 0 0 / 2) = G 0 0; obtain ⟨k, hk⟩ := hGeven 0; omega
    · rfl
    · rfl
    · change G 0 1 = G 1 0; exact (hGs.apply 0 1).symm
    · change 2 * (G 1 1 / 2) = G 1 1; obtain ⟨k, hk⟩ := hGeven 1; omega
    · rfl
    · change G 0 2 = G 2 0; exact (hGs.apply 0 2).symm
    · change G 1 2 = G 2 1; exact (hGs.apply 1 2).symm
    · change 2 * (G 2 2 / 2) = G 2 2; obtain ⟨k, hk⟩ := hGeven 2; omega
  let e : TauCeti.IntegralLattice.Isometry g.toIntegralLattice M :=
    TauCeti.IntegralLattice.Isometry.ofGramMatrixEq g.toIntegralLatticeBasis b (by
      rw [g.gramMatrix_toIntegralLatticeBasis, hg_gram])
  have hsame_g : f.SameGenus g :=
    (f.sameGenus_iff_toIntegralLattice g).mpr (hsame.trans e.symm.sameGenus)
  let w : Fin 3 → ℤ := fun i ↦ b.repr wM i
  have hweq : e.carrierEquiv (g.carrierEquiv w) = wM := by
    have hbas : g.carrierEquiv w = ∑ i : Fin 3, w i • g.toIntegralLatticeBasis i := by
      have hgbas (k : Fin 3) : (g.toIntegralLatticeBasis k : Fin 3 → ℚ) = Pi.basisFun ℚ (Fin 3) k :=
        TauCeti.IntegralLattice.ofGramMatrix.coe_basis _ _ _ k
      apply Subtype.ext
      ext j
      rw [TernaryForm.coe_carrierEquiv_apply, Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, zsmul_eq_mul, hgbas,
        Pi.basisFun_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [w]
    have he_bas (i : Fin 3) : e.carrierEquiv (g.toIntegralLatticeBasis i) = b i := by
      apply Subtype.ext
      rw [TauCeti.IntegralLattice.Isometry.coe_carrierEquiv_apply,
        TauCeti.IntegralLattice.Isometry.ofGramMatrixEq_apply_basis]
    rw [hbas, map_sum]
    simp only [map_zsmul, he_bas]
    exact b.sum_repr wM
  have hn : 2 * g.eval w = 2 * m := by
    rw [← g.toIntegralLattice_integralNorm w, TauCeti.IntegralLattice.integralNorm_apply,
      ← e.carrierEquiv_map_integralForm, hweq, ← M.integralNorm_apply, hwM]
  refine ⟨g, hsame_g, w, by omega, ?_⟩
  by_contra hne
  have hw_ne0 : w ≠ 0 := by
    intro h0
    have h0' : g.eval w = 0 := by simp [TernaryForm.eval_apply, h0]
    omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpd' : (p : ℤ) ∣ (Int.gcd (w 0) (Int.gcd (w 1) (w 2)) : ℤ) := Int.ofNat_dvd.mpr hpd
  have hpd0 : (p : ℤ) ∣ w 0 := dvd_trans hpd' (Int.gcd_dvd_left _ _)
  have hpd12 : (p : ℤ) ∣ (Int.gcd (w 1) (w 2) : ℤ) := dvd_trans hpd' (Int.gcd_dvd_right _ _)
  have hpd1 : (p : ℤ) ∣ w 1 := dvd_trans hpd12 (Int.gcd_dvd_left _ _)
  have hpd2 : (p : ℤ) ∣ w 2 := dvd_trans hpd12 (Int.gcd_dvd_right _ _)
  have hpd_all (i : Fin 3) : (p : ℤ) ∣ w i := by fin_cases i <;> assumption
  rw [TauCeti.isPrimitive_def] at hprim
  obtain ⟨ψ, hψ⟩ := hprim
  have hsum : wM = (p : ℤ) • ∑ i : Fin 3, (w i / (p : ℤ)) • b i := by
    rw [Finset.smul_sum]
    conv_lhs => rw [← b.sum_repr wM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, Int.mul_ediv_cancel' (hpd_all i)]
  have hp_dvd : (p : ℤ) ∣ 1 := by
    rw [← hψ, hsum, map_zsmul, zsmul_eq_mul]
    exact dvd_mul_right _ _
  have hp_le := Int.le_of_dvd one_pos hp_dvd
  have hp2 := hp.two_le
  omega

end TernaryForm

end TernaryIntegral
