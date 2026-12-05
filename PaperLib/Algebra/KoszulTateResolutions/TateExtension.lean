module

public import PaperLib.Algebra.KoszulTateResolutions.DividedPowerDerivation
public import PaperLib.Algebra.KoszulTateResolutions.StrictCommutativity

import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Odd-Degree Exterior and Even-Degree Divided-Power Tate Extensions

For a differential graded `R`-algebra `(A, dA)` over a commutative ring `R`, Tate adjunction kills
homogeneous degree-`(q + 1)` cocycles along `z` without choosing bases:
- **Odd-degree exterior** (`q` odd): matrix-ring lift `TauCeti.exteriorTateDerivation` and
  differential `TauCeti.exteriorTateDifferential` on `𝒜 ᵍ⊗[R] exteriorScaledGrading R M q`.
- **Even-degree divided-power** (`q` even): Kähler lift `TauCeti.dpTateDerivation` and
  differential `TauCeti.dpTateDifferential` on `𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q`.

## Main declarations
- `TauCeti.exteriorTateDerivation`, `TauCeti.exteriorTateDifferential`,
  `TauCeti.isDGAlgebra_exteriorTate`, `TauCeti.isDGAlgebra_exteriorTate_of_gradedCommutative`,
  `TauCeti.exteriorTateIncludeLeft`, `TauCeti.injective_exteriorTateIncludeLeft`,
  `TauCeti.isStrictlyGradedCommutative_exteriorTate`, `TauCeti.isNonpositivelyGraded_exteriorTate`.
- `TauCeti.dpTateDerivation`, `TauCeti.dpTateDifferential`, `TauCeti.isDGAlgebra_dpTate`,
  `TauCeti.isDGAlgebra_dpTate_of_strict`, `TauCeti.dpTateIncludeLeft`,
  `TauCeti.injective_dpTateIncludeLeft`, `TauCeti.isStrictlyGradedCommutative_dpTate`,
  `TauCeti.isNonpositivelyGraded_dpTate`, `TauCeti.exists_nontrivial_exteriorTate_int`,
  `TauCeti.exists_nontrivial_dpTate_int`.
-/
public section
open scoped DirectSum TensorProduct
namespace TauCeti
section TwistedTateHelper
variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
private lemma gradedTensor_smul_mul (r : R) (x y : 𝒜 ᵍ⊗[R] ℬ) : (r • x) * y = r • (x * y) := by
  rw [Algebra.smul_def r x, mul_assoc, ← Algebra.smul_def r (x * y)]

private lemma zunits_smul_mul {S : Type*} [Ring S] (u : ℤˣ) (x y : S) : (u • x) * y = u • (x * y) :=
  by rw [Units.smul_def, smul_mul_assoc, ← Units.smul_def]

private lemma zunits_mul_smul {S : Type*} [Ring S] (u : ℤˣ) (x y : S) : x * (u • y) = u • (x * y) :=
  by rw [Units.smul_def, mul_smul_comm, ← Units.smul_def]

variable (𝒜 ℬ) in
private noncomputable def tateDerivSpan {X : Type*} [AddCommGroup X] [Module R X]
    (z : X →ₗ[R] A) (q s : ℤ) : Submodule R (𝒜 ᵍ⊗[R] ℬ) :=
  Submodule.span R {w | ∃ (x : X) (y : B), y ∈ ℬ (s - q) ∧ w = z x ᵍ⊗ₜ[R] y}

private lemma tmul_mem_tateDerivSpan {X : Type*} [AddCommGroup X] [Module R X] {z : X →ₗ[R] A}
    {q s : ℤ} (x : X) {y : B} (hy : y ∈ ℬ (s - q)) : (z x ᵍ⊗ₜ[R] y) ∈ tateDerivSpan 𝒜 ℬ z q s :=
  Submodule.subset_span (s := {w | ∃ (x' : X) (y' : B), y' ∈ ℬ (s - q) ∧ w = z x' ᵍ⊗ₜ[R] y'})
    ⟨x, y, hy, rfl⟩

private lemma tateDerivSpan_le_gradedTensorGrading {X : Type*} [AddCommGroup X] [Module R X]
    {z : X →ₗ[R] A} {q : ℤ} (hz_mem : ∀ x, z x ∈ 𝒜 (q + 1)) (s : ℤ) :
    tateDerivSpan 𝒜 ℬ z q s ≤ gradedTensorGrading 𝒜 ℬ (s + 1) := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨x, y, hy, rfl⟩
  exact (show (q + 1) + (s - q) = s + 1 by ring) ▸ tmul_mem_gradedTensorGrading 𝒜 ℬ (hz_mem x) hy

private lemma mul_tmul_one_of_mem_tateDerivSpan {X : Type*} [AddCommGroup X] [Module R X]
    {z : X →ₗ[R] A} {q s p' : ℤ} (hz_mem : ∀ x, z x ∈ 𝒜 (q + 1)) {a' : A} (ha' : a' ∈ 𝒜 p')
    (hz_comm : ∀ x, z x * a' = ((q + 1) * p').negOnePow • (a' * z x))
    {w : 𝒜 ᵍ⊗[R] ℬ} (hw : w ∈ tateDerivSpan 𝒜 ℬ z q s) :
    w * (a' ᵍ⊗ₜ[R] (1 : B)) = ((s + 1) * p').negOnePow • ((a' ᵍ⊗ₜ[R] (1 : B)) * w) := by
  let f : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) := (GradedTensorProduct.mulHom 𝒜 ℬ).flip (a' ᵍ⊗ₜ[R] 1) -
    (((s + 1) * p').negOnePow : ℤ) • GradedTensorProduct.mulHom 𝒜 ℬ (a' ᵍ⊗ₜ[R] 1)
  have hker : w ∈ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_ hw; rintro _ ⟨x, y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]; simp only [f, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.smul_apply, ← GradedTensorProduct.mul_def, ← Units.smul_def,
      sub_eq_zero, GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (z x) ⟨y, hy⟩ ⟨a', ha'⟩ (1 : B),
      GradedTensorProduct.tmul_one_mul_coe_tmul 𝒜 ℬ a' ⟨z x, hz_mem x⟩ y]
    change (-1 : ℤˣ) ^ ((s - q) * p') • ((z x * a') ᵍ⊗ₜ[R] (y * 1)) =
      ((s + 1) * p').negOnePow • ((a' * z x) ᵍ⊗ₜ[R] y)
    rw [mul_one, ← Int.negOnePow_def, hz_comm x, Units.smul_def ((q + 1) * p').negOnePow,
      ← Int.cast_smul_eq_zsmul R, gradedTensor_smul_tmul, Int.cast_smul_eq_zsmul R,
      ← Units.smul_def, smul_smul, ← Int.negOnePow_add,
      show (s - q) * p' + (q + 1) * p' = (s + 1) * p' by ring]
  simpa only [f, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.smul_apply,
    ← GradedTensorProduct.mul_def, ← Units.smul_def, sub_eq_zero] using hker

private lemma coarsen_mem_tateDerivSpan {ℳ : ℕ → Submodule R B} {X : Type*} [AddCommGroup X]
    [Module R X] {z : X →ₗ[R] A} {δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)} {q s : ℤ}
    (hhom : ∀ ⦃n : ℕ⦄ ⦃u : B⦄, u ∈ ℳ n → δ u ∈ tateDerivSpan 𝒜 ℬ z q ((n : ℤ) * q))
    {u : B} (hu : u ∈ coarsenGrading ℳ (natScaleAddMonoidHom q) s) :
    δ u ∈ tateDerivSpan 𝒜 ℬ z q s :=
  coarsenGrading_induction (motive := fun u' ↦ δ u' ∈ tateDerivSpan 𝒜 ℬ z q s) hu
    (fun n hn _ hu' ↦ (natScaleAddMonoidHom_apply q n).symm.trans hn ▸ hhom hu')
    (by rw [map_zero]; exact zero_mem _) (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)

variable (𝒜 ℬ) in
private noncomputable def twistedTateDifferential (dA : A →ₗ[R] A)
    (δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)) : (𝒜 ᵍ⊗[R] ℬ) →ₗ[R] (𝒜 ᵍ⊗[R] ℬ) :=
  ((GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₗ TensorProduct.map dA LinearMap.id +
      TensorProduct.lift (((GradedTensorProduct.mulHom 𝒜 ℬ).comp
        ((gradedTensorIncludeLeft 𝒜 ℬ).toAlgHom.toLinearMap ∘ₗ
          (InternalGrading.ofDecomposition 𝒜).koszulTwist 1)).compl₂ δ)) ∘ₗ
    (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap

private lemma twistedTateDifferential_tmul (dA : A →ₗ[R] A) (δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ))
    (a : A) (u : B) : twistedTateDifferential 𝒜 ℬ dA δ (a ᵍ⊗ₜ[R] u) =
      dA a ᵍ⊗ₜ[R] u + ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a ᵍ⊗ₜ[R] 1) * δ u := by
  simp only [twistedTateDifferential, LinearMap.comp_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lift.tmul, LinearMap.compl₂_apply, AlgHom.toLinearMap_apply,
    GradedAlgHom.coe_toAlgHom, gradedTensorIncludeLeft_apply, ← GradedTensorProduct.mul_def]

private lemma twistedTateDifferential_tmul_of_mem (dA : A →ₗ[R] A) (δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ))
    {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (u : B) : twistedTateDifferential 𝒜 ℬ dA δ (a ᵍ⊗ₜ[R] u) =
      dA a ᵍ⊗ₜ[R] u + p.negOnePow • ((a ᵍ⊗ₜ[R] (1 : B)) * δ u) := by
  rw [twistedTateDifferential_tmul, InternalGrading.koszulTwist_ofDecomposition_apply_of_mem 𝒜 ha 1,
    one_mul, gradedTensor_smul_tmul, gradedTensor_smul_mul, Int.cast_smul_eq_zsmul R,
    ← Units.smul_def]

private lemma twistedTateDifferential_tmul_one (dA : A →ₗ[R] A) {δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)}
    (hδ_one : δ 1 = 0) (a : A) :
    twistedTateDifferential 𝒜 ℬ dA δ (a ᵍ⊗ₜ[R] (1 : B)) = dA a ᵍ⊗ₜ[R] (1 : B) := by
  rw [twistedTateDifferential_tmul, hδ_one, mul_zero, add_zero]

private lemma twistedTateDifferential_one_tmul {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    (δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)) (u : B) :
    twistedTateDifferential 𝒜 ℬ dA δ ((1 : A) ᵍ⊗ₜ[R] u) = δ u := by
  rw [twistedTateDifferential_tmul_of_mem dA δ (SetLike.one_mem_graded 𝒜) u, hA.map_one_eq_zero,
    gradedTensor_zero_tmul, zero_add, Int.negOnePow_zero, one_smul]; exact one_mul (δ u)

private lemma twistedTateDifferential_leibniz {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    {δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)}
    (hδ_mul : ∀ ⦃s : ℤ⦄ ⦃u : B⦄, u ∈ ℬ s → ∀ v : B,
      δ (u * v) = δ u * ((1 : A) ᵍ⊗ₜ[R] v) + s.negOnePow • (((1 : A) ᵍ⊗ₜ[R] u) * δ v))
    (hδ_comm : ∀ ⦃s p' : ℤ⦄ ⦃u : B⦄ ⦃a' : A⦄, u ∈ ℬ s → a' ∈ 𝒜 p' →
      δ u * (a' ᵍ⊗ₜ[R] (1 : B)) = ((s + 1) * p').negOnePow • ((a' ᵍ⊗ₜ[R] (1 : B)) * δ u))
    {r : ℤ} {x : 𝒜 ᵍ⊗[R] ℬ} (hx : x ∈ gradedTensorGrading 𝒜 ℬ r) (y : 𝒜 ᵍ⊗[R] ℬ) :
    twistedTateDifferential 𝒜 ℬ dA δ (x * y) = twistedTateDifferential 𝒜 ℬ dA δ x * y +
        r.negOnePow • (x * twistedTateDifferential 𝒜 ℬ dA δ y) := by
  let dB := twistedTateDifferential 𝒜 ℬ dA δ
  have htmul : ∀ {p s p' : ℤ} {a a' : A} {u : B}, a ∈ 𝒜 p → u ∈ ℬ s → a' ∈ 𝒜 p' → ∀ u' : B,
      dB ((a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] ℬ) * (a' ᵍ⊗ₜ[R] u')) = dB (a ᵍ⊗ₜ[R] u) * (a' ᵍ⊗ₜ[R] u') +
        (p + s).negOnePow • ((a ᵍ⊗ₜ[R] u) * dB (a' ᵍ⊗ₜ[R] u')) :=
    fun {p s p' a a' u} ha hu ha' u' ↦ by
      have hLHS : dB ((a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] ℬ) * (a' ᵍ⊗ₜ[R] u')) =
          (s * p').negOnePow • ((dA a * a') ᵍ⊗ₜ[R] (u * u')) +
            (s * p' + p).negOnePow • ((a * dA a') ᵍ⊗ₜ[R] (u * u')) +
            ((s * p' + (p + p')).negOnePow • (((a * a') ᵍ⊗ₜ[R] 1) * (δ u * (1 ᵍ⊗ₜ[R] u'))) +
            (s * p' + (p + p') + s).negOnePow • (((a * a') ᵍ⊗ₜ[R] 1) * ((1 ᵍ⊗ₜ[R] u) * δ u'))) := by
        rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨u, hu⟩ ⟨a', ha'⟩ u',
          ← Int.negOnePow_def, Units.smul_def, map_zsmul, ← Units.smul_def,
          twistedTateDifferential_tmul_of_mem dA δ (SetLike.mul_mem_graded ha ha') (u * u'),
          hA.leibniz ha a', hδ_mul hu u', gradedTensor_add_tmul, Units.smul_def p.negOnePow,
          ← Int.cast_smul_eq_zsmul R, gradedTensor_smul_tmul, Int.cast_smul_eq_zsmul R,
          ← Units.smul_def]
        simp only [mul_add, zunits_mul_smul, smul_add, smul_smul, ← Int.negOnePow_add, add_assoc]
      have hR₃ : p.negOnePow • (((a ᵍ⊗ₜ[R] (1 : B)) * δ u) * (a' ᵍ⊗ₜ[R] u')) =
          (s * p' + (p + p')).negOnePow • (((a * a') ᵍ⊗ₜ[R] 1) * (δ u * (1 ᵍ⊗ₜ[R] u'))) := by
        have haa' : (a ᵍ⊗ₜ[R] (1 : B) : 𝒜 ᵍ⊗[R] ℬ) * (a' ᵍ⊗ₜ[R] (1 : B)) = (a * a') ᵍ⊗ₜ[R] 1 :=
          ((GradedTensorProduct.includeLeftRingHom 𝒜 ℬ).map_mul a a').symm
        rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a' u',
          mul_assoc (a ᵍ⊗ₜ[R] (1 : B)) (δ u), ← mul_assoc (δ u), hδ_comm hu ha', zunits_smul_mul,
          zunits_mul_smul, smul_smul, mul_assoc (a' ᵍ⊗ₜ[R] (1 : B)) (δ u) ((1 : A) ᵍ⊗ₜ[R] u'),
          ← mul_assoc (a ᵍ⊗ₜ[R] (1 : B)) (a' ᵍ⊗ₜ[R] (1 : B)), haa', ← Int.negOnePow_add,
          show p + (s + 1) * p' = s * p' + (p + p') by ring]
      have hR₂ : (p + s).negOnePow • ((a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] ℬ) * (dA a' ᵍ⊗ₜ[R] u')) =
          (s * p' + p).negOnePow • ((a * dA a') ᵍ⊗ₜ[R] (u * u')) := by
        rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨u, hu⟩ ⟨dA a', hA.map_mem ha'⟩ u']
        change (p + s).negOnePow • ((-1 : ℤˣ) ^ (s * (p' + 1)) • ((a * dA a') ᵍ⊗ₜ[R] (u * u'))) = _
        rw [← Int.negOnePow_def, smul_smul, ← Int.negOnePow_add,
          (Int.negOnePow_eq_iff (p + s + s * (p' + 1)) (s * p' + p)).mpr ⟨s, by ring⟩]
      have hR₄ : (p + s).negOnePow •
            ((a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] ℬ) * (p'.negOnePow • ((a' ᵍ⊗ₜ[R] (1 : B)) * δ u'))) =
          (s * p' + (p + p') + s).negOnePow • (((a * a') ᵍ⊗ₜ[R] 1) * ((1 ᵍ⊗ₜ[R] u) * δ u')) := by
        rw [zunits_mul_smul, ← mul_assoc (a ᵍ⊗ₜ[R] u),
          GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ a ⟨u, hu⟩ ⟨a', ha'⟩ (1 : B)]
        change (p + s).negOnePow • (p'.negOnePow •
          (((-1 : ℤˣ) ^ (s * p') • ((a * a') ᵍ⊗ₜ[R] (u * 1))) * δ u')) = _
        rw [mul_one, ← Int.negOnePow_def, zunits_smul_mul, smul_smul, smul_smul,
          ← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ (a * a') u,
          mul_assoc ((a * a') ᵍ⊗ₜ[R] (1 : B)), ← Int.negOnePow_add, ← Int.negOnePow_add,
          show p + s + p' + s * p' = s * p' + (p + p') + s by ring]
      rw [hLHS, show dB (a ᵍ⊗ₜ[R] u) = dA a ᵍ⊗ₜ[R] u + p.negOnePow • ((a ᵍ⊗ₜ[R] (1 : B)) * δ u)
          from twistedTateDifferential_tmul_of_mem dA δ ha u,
        show dB (a' ᵍ⊗ₜ[R] u') = dA a' ᵍ⊗ₜ[R] u' + p'.negOnePow • ((a' ᵍ⊗ₜ[R] (1 : B)) * δ u')
          from twistedTateDifferential_tmul_of_mem dA δ ha' u',
        add_mul, zunits_smul_mul, mul_add, smul_add,
        GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (dA a) ⟨u, hu⟩ ⟨a', ha'⟩ u',
        ← Int.negOnePow_def, hR₃, hR₂, hR₄]; abel
  have hmem : x ∈ LinearMap.ker (dB ∘ₗ (GradedTensorProduct.mulHom 𝒜 ℬ).flip y -
      ((GradedTensorProduct.mulHom 𝒜 ℬ).flip y ∘ₗ dB +
        (r.negOnePow : ℤ) • (GradedTensorProduct.mulHom 𝒜 ℬ).flip (dB y))) := by
    refine gradedTensorGrading_le 𝒜 ℬ (fun p a ha u hu ↦ ?_) hx
    have hy_eq := LinearMap.congr_fun (gradedTensor_linearMap_ext 𝒜 ℬ
      (f := dB ∘ₗ GradedTensorProduct.mulHom 𝒜 ℬ (a ᵍ⊗ₜ[R] u))
      (g := GradedTensorProduct.mulHom 𝒜 ℬ (dB (a ᵍ⊗ₜ[R] u)) +
        ((p + (r - p)).negOnePow : ℤ) • (GradedTensorProduct.mulHom 𝒜 ℬ (a ᵍ⊗ₜ[R] u) ∘ₗ dB))
      fun _ _ a' ha' u' _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
          ← GradedTensorProduct.mul_def, ← Units.smul_def]; exact htmul ha hu ha' u') y
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, sub_eq_zero]
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      add_sub_cancel] using hy_eq
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.flip_apply, ← GradedTensorProduct.mul_def, ← Units.smul_def,
    sub_eq_zero] using hmem

private lemma isDGAlgebra_twistedTateDifferential {X : Type*} [AddCommGroup X] [Module R X]
    {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) {z : X →ₗ[R] A} {q : ℤ}
    (hz_mem : ∀ x, z x ∈ 𝒜 (q + 1)) {δ : B →ₗ[R] (𝒜 ᵍ⊗[R] ℬ)} (hδ_one : δ 1 = 0)
    (hspan : ∀ ⦃s : ℤ⦄ ⦃u : B⦄, u ∈ ℬ s → δ u ∈ tateDerivSpan 𝒜 ℬ z q s)
    (hδ_mul : ∀ ⦃s : ℤ⦄ ⦃u : B⦄, u ∈ ℬ s → ∀ v : B,
      δ (u * v) = δ u * ((1 : A) ᵍ⊗ₜ[R] v) + s.negOnePow • (((1 : A) ᵍ⊗ₜ[R] u) * δ v))
    (hz_comm : ∀ x ⦃p' : ℤ⦄ ⦃a' : A⦄, a' ∈ 𝒜 p' → z x * a' = ((q + 1) * p').negOnePow • (a' * z x))
    (S : Set B) (hadj : Algebra.adjoin R S = ⊤)
    (hsq_gen : ∀ u ∈ S, twistedTateDifferential 𝒜 ℬ dA δ (δ u) = 0) :
    IsDGAlgebra (gradedTensorGrading 𝒜 ℬ) (twistedTateDifferential 𝒜 ℬ dA δ) := by
  have hdeg : ∀ ⦃n : ℤ⦄ ⦃x : 𝒜 ᵍ⊗[R] ℬ⦄, x ∈ gradedTensorGrading 𝒜 ℬ n →
      twistedTateDifferential 𝒜 ℬ dA δ x ∈ gradedTensorGrading 𝒜 ℬ (n + 1) := fun n x hx ↦ by
    refine gradedTensorGrading_le 𝒜 ℬ
      (C := (gradedTensorGrading 𝒜 ℬ (n + 1)).comap (twistedTateDifferential 𝒜 ℬ dA δ))
      (fun p a ha u hu ↦ ?_) hx
    rw [Submodule.mem_comap, twistedTateDifferential_tmul_of_mem dA δ ha u, Units.smul_def]
    refine add_mem ((show p + 1 + (n - p) = n + 1 by ring) ▸
      tmul_mem_gradedTensorGrading 𝒜 ℬ (hA.map_mem ha) hu) (zsmul_mem ?_ _)
    have ha1 : (a ᵍ⊗ₜ[R] (1 : B)) ∈ gradedTensorGrading 𝒜 ℬ p := by
      simpa only [add_zero] using tmul_mem_gradedTensorGrading 𝒜 ℬ ha (SetLike.one_mem_graded ℬ)
    exact (show p + (n - p + 1) = n + 1 by ring) ▸ SetLike.mul_mem_graded ha1
      (tateDerivSpan_le_gradedTensorGrading hz_mem _ (hspan hu))
  have hleib : ∀ ⦃r : ℤ⦄ ⦃x : 𝒜 ᵍ⊗[R] ℬ⦄, x ∈ gradedTensorGrading 𝒜 ℬ r → ∀ y,
      twistedTateDifferential 𝒜 ℬ dA δ (x * y) = twistedTateDifferential 𝒜 ℬ dA δ x * y +
        r.negOnePow • (x * twistedTateDifferential 𝒜 ℬ dA δ y) := fun _ _ hx y ↦
    twistedTateDifferential_leibniz hA hδ_mul
      (fun _ _ _ _ hu ha' ↦ mul_tmul_one_of_mem_tateDerivSpan hz_mem ha' (fun x ↦ hz_comm x ha')
        (hspan hu)) hx y
  refine ⟨fun hx ↦ hdeg hx, fun x ↦ ?_, fun hx y ↦ hleib hx y⟩
  let K := kerSqSubalgebra (twistedTateDifferential 𝒜 ℬ dA δ) hdeg hleib
  have hK_right : ∀ u : B, (1 : A) ᵍ⊗ₜ[R] u ∈ K := fun u ↦ by
    have hle : (⊤ : Subalgebra R B) ≤ K.comap (gradedTensorIncludeRight 𝒜 ℬ).toAlgHom :=
      hadj ▸ Algebra.adjoin_le fun b hb ↦ by
        rw [SetLike.mem_coe, Subalgebra.mem_comap, GradedAlgHom.coe_toAlgHom,
          gradedTensorIncludeRight_apply, mem_kerSqSubalgebra,
          twistedTateDifferential_one_tmul hA, hsq_gen b hb]
    simpa only [Subalgebra.mem_comap, GradedAlgHom.coe_toAlgHom, gradedTensorIncludeRight_apply]
      using hle (Algebra.mem_top (x := u))
  rw [← mem_kerSqSubalgebra hdeg hleib]; change x ∈ K.toSubmodule
  rw [← GradedTensorProduct.symm_of_of 𝒜 ℬ x]
  induction (GradedTensorProduct.of R 𝒜 ℬ).symm x using TensorProduct.inductionOn with
  | add _ _ hy₁ hy₂ => rw [map_add]; exact K.add_mem hy₁ hy₂
  | tmul a u =>
    change (a ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] ℬ) ∈ K; rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a u]
    refine K.mul_mem (by rw [mem_kerSqSubalgebra, twistedTateDifferential_tmul_one dA hδ_one,
      twistedTateDifferential_tmul_one dA hδ_one, hA.sq_zero, gradedTensor_zero_tmul]) (hK_right u)
end TwistedTateHelper
section ExteriorTate
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
section ExteriorDerivation
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] {q : ℤ}
variable (𝒜 q) in
private noncomputable def exteriorTateMatrixGen (z : M →ₗ[R] A) :
    M →ₗ[R] Matrix (Fin 2) (Fin 2) (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) where
  toFun m := Matrix.of fun (i j : Fin 2) ↦ match i, j with
    | 0, 0 => (1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m | 0, 1 => 0
    | 1, 0 => z m ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M)
    | 1, 1 => -((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m)
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply,
    Matrix.add_apply, map_add, gradedTensor_tmul_add, gradedTensor_add_tmul] <;> abel
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [map_smul, gradedTensor_tmul_smul, gradedTensor_smul_tmul]

private lemma exteriorTateMatrixGen_sq_zero (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (m : M) :
    exteriorTateMatrixGen 𝒜 q z m * exteriorTateMatrixGen 𝒜 q z m = 0 := by
  let x : 𝒜 ᵍ⊗[R] exteriorScaledGrading R M q := (1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m
  let y : 𝒜 ᵍ⊗[R] exteriorScaledGrading R M q := z m ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M)
  have hx_sq : x * x = 0 := by
    rw [show x = gradedTensorIncludeRight 𝒜 (exteriorScaledGrading R M q)
        (_root_.ExteriorAlgebra.ι R m) from (gradedTensorIncludeRight_apply _ _ _).symm,
      ← map_mul, _root_.ExteriorAlgebra.ι_sq_zero, map_zero]
  have hxy : x * y = y * x := by
    change ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m : 𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) *
        (z m ᵍ⊗ₜ[R] 1) = (z m ᵍ⊗ₜ[R] 1) * ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m)
    rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (exteriorScaledGrading R M q) (1 : A)
        ⟨_root_.ExteriorAlgebra.ι R m, ι_mem_exteriorScaledGrading q m⟩ ⟨z m, hz_mem m⟩ 1,
      GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (exteriorScaledGrading R M q),
      ← Int.negOnePow_def, Int.negOnePow_even _ ((hq.add_odd odd_one).mul_left q), one_smul,
      one_mul, mul_one]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]; fin_cases i <;> fin_cases j
  · change x * x + 0 * y = 0; rw [hx_sq, zero_mul, add_zero]
  · change x * 0 + 0 * (-x) = 0; rw [mul_zero, zero_mul, add_zero]
  · change y * x + (-x) * y = 0; rw [neg_mul x y, hxy, add_neg_cancel]
  · change y * 0 + (-x) * (-x) = 0; rw [mul_zero, neg_mul_neg x x, hx_sq, add_zero]

variable (𝒜) in
private noncomputable def exteriorTateMatrixLift (hq : Odd q) (z : M →ₗ[R] A)
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) :
    _root_.ExteriorAlgebra R M →ₐ[R] Matrix (Fin 2) (Fin 2) (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) :=
  _root_.ExteriorAlgebra.lift R
    ⟨exteriorTateMatrixGen 𝒜 q z, exteriorTateMatrixGen_sq_zero hq hz_mem⟩

private lemma exteriorTateMatrixLift_zero_one (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (u : _root_.ExteriorAlgebra R M) :
    exteriorTateMatrixLift 𝒜 hq z hz_mem u 0 1 = 0 := by
  induction u using _root_.ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply]; exact smul_zero r
  | ι m => rw [exteriorTateMatrixLift, _root_.ExteriorAlgebra.lift_ι_apply]; rfl
  | mul _ _ hx hy =>
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, mul_zero, zero_mul, add_zero]
  | add _ _ hx hy => rw [map_add, Matrix.add_apply, hx, hy, add_zero]

private def matrixDiagAlgHom {S : Type*} [Ring S] [Algebra R S]
    (Φ : _root_.ExteriorAlgebra R M →ₐ[R] Matrix (Fin 2) (Fin 2) S) (h01 : ∀ u, Φ u 0 1 = 0)
    (i : Fin 2) : _root_.ExteriorAlgebra R M →ₐ[R] S where
  toFun x := Φ x i i
  map_one' := by rw [map_one, Matrix.one_apply_eq]
  map_mul' x y := by rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> simp [h01]
  map_zero' := by rw [map_zero, Matrix.zero_apply]
  map_add' x y := by rw [map_add, Matrix.add_apply]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Matrix.smul_apply,
    Matrix.one_apply_eq, Algebra.algebraMap_eq_smul_one]

private lemma exteriorTateMatrixLift_zero_zero (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (u : _root_.ExteriorAlgebra R M) :
    exteriorTateMatrixLift 𝒜 hq z hz_mem u 0 0 = (1 : A) ᵍ⊗ₜ[R] u := by
  have hφ : matrixDiagAlgHom (exteriorTateMatrixLift 𝒜 hq z hz_mem)
      (exteriorTateMatrixLift_zero_one hq hz_mem) 0 =
      (gradedTensorIncludeRight 𝒜 (exteriorScaledGrading R M q)).toAlgHom := by
    ext m; change exteriorTateMatrixLift 𝒜 hq z hz_mem (_root_.ExteriorAlgebra.ι R m) 0 0 =
      gradedTensorIncludeRight 𝒜 (exteriorScaledGrading R M q) (_root_.ExteriorAlgebra.ι R m)
    rw [exteriorTateMatrixLift, _root_.ExteriorAlgebra.lift_ι_apply,
      gradedTensorIncludeRight_apply]; rfl
  exact (AlgHom.congr_fun hφ u).trans
    (gradedTensorIncludeRight_apply 𝒜 (exteriorScaledGrading R M q) u)

private lemma exteriorTateMatrixLift_one_one (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (u : _root_.ExteriorAlgebra R M) :
    exteriorTateMatrixLift 𝒜 hq z hz_mem u 1 1 = (InternalGrading.ofDecomposition
      (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q))).koszulTwist 1 ((1 : A) ᵍ⊗ₜ[R] u) := by
  let ℬ := gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)
  let ψ : _root_.ExteriorAlgebra R M →ₐ[R] (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) :=
    { toFun x := (InternalGrading.ofDecomposition ℬ).koszulTwist 1
        (gradedTensorIncludeRight 𝒜 (exteriorScaledGrading R M q) x)
      map_one' := by rw [map_one, InternalGrading.koszulTwist_ofDecomposition_one]
      map_mul' x y := by rw [map_mul, InternalGrading.koszulTwist_ofDecomposition_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' x y := by rw [map_add, map_add]
      commutes' r := by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, map_smul,
        InternalGrading.koszulTwist_ofDecomposition_one, Algebra.algebraMap_eq_smul_one] }
  have hφψ : matrixDiagAlgHom (exteriorTateMatrixLift 𝒜 hq z hz_mem)
      (exteriorTateMatrixLift_zero_one hq hz_mem) 1 = ψ := by
    ext m; change exteriorTateMatrixLift 𝒜 hq z hz_mem (_root_.ExteriorAlgebra.ι R m) 1 1 =
      (InternalGrading.ofDecomposition ℬ).koszulTwist 1
        (gradedTensorIncludeRight 𝒜 (exteriorScaledGrading R M q) (_root_.ExteriorAlgebra.ι R m))
    have hmem : ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m) ∈ ℬ q := by
      simpa only [zero_add] using tmul_mem_gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)
        (SetLike.one_mem_graded 𝒜) (ι_mem_exteriorScaledGrading q m)
    rw [exteriorTateMatrixLift, _root_.ExteriorAlgebra.lift_ι_apply, gradedTensorIncludeRight_apply,
      InternalGrading.koszulTwist_ofDecomposition_apply_of_mem ℬ hmem 1, one_mul,
      Int.negOnePow_odd _ hq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul]; rfl
  exact (AlgHom.congr_fun hφψ u).trans
    (congrArg _ (gradedTensorIncludeRight_apply 𝒜 (exteriorScaledGrading R M q) u))

variable (𝒜) in
/-- The `R`-linear graded derivation `⋀_R M → 𝒜 ᵍ⊗[R] exteriorScaledGrading R M q` attached to
an odd integer `q` and a degree-`(q + 1)` linear map `z : M →ₗ[R] A`, obtained as the
`(1, 0)`-entry of the universal `2 × 2` lower-triangular matrix lift on `ExteriorAlgebra R M`. -/
noncomputable def exteriorTateDerivation (hq : Odd q) (z : M →ₗ[R] A)
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) :
    _root_.ExteriorAlgebra R M →ₗ[R] (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) where
  toFun u := exteriorTateMatrixLift 𝒜 hq z hz_mem u 1 0
  map_add' u v := by rw [map_add, Matrix.add_apply]
  map_smul' r u := by rw [map_smul, Matrix.smul_apply, RingHom.id_apply]

/-- `exteriorTateDerivation` vanishes on `1`. -/
@[simp, grind =] theorem exteriorTateDerivation_one (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) : exteriorTateDerivation 𝒜 hq z hz_mem 1 = 0 := by
  change exteriorTateMatrixLift 𝒜 hq z hz_mem 1 1 0 = 0; rw [map_one]; rfl

/-- `exteriorTateDerivation` vanishes on scalars `algebraMap R _ r`. -/
@[simp, grind =] theorem exteriorTateDerivation_algebraMap (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (r : R) :
    exteriorTateDerivation 𝒜 hq z hz_mem (algebraMap R (_root_.ExteriorAlgebra R M) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorTateDerivation_one, smul_zero]

/-- `exteriorTateDerivation` sends an exterior generator `ι R m` to `z m ᵍ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem exteriorTateDerivation_ι (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (m : M) :
    exteriorTateDerivation 𝒜 hq z hz_mem (_root_.ExteriorAlgebra.ι R m) =
      z m ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M) := by
  change exteriorTateMatrixLift 𝒜 hq z hz_mem (_root_.ExteriorAlgebra.ι R m) 1 0 = _
  rw [exteriorTateMatrixLift, _root_.ExteriorAlgebra.lift_ι_apply]; rfl

/-- Twisted derivation law for `exteriorTateDerivation` on `ExteriorAlgebra R M`. -/
theorem exteriorTateDerivation_mul (hq : Odd q) {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1))
    (u v : _root_.ExteriorAlgebra R M) : exteriorTateDerivation 𝒜 hq z hz_mem (u * v) =
      exteriorTateDerivation 𝒜 hq z hz_mem u * ((1 : A) ᵍ⊗ₜ[R] v) + (InternalGrading.ofDecomposition
          (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q))).koszulTwist 1
            ((1 : A) ᵍ⊗ₜ[R] u) * exteriorTateDerivation 𝒜 hq z hz_mem v := by
  change exteriorTateMatrixLift 𝒜 hq z hz_mem (u * v) 1 0 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, exteriorTateMatrixLift_zero_zero,
    exteriorTateMatrixLift_one_one]; rfl

/-- Homogeneous graded derivation law for `exteriorTateDerivation` when `u ∈ ⋀[R]^n M`. -/
theorem exteriorTateDerivation_mul_of_mem (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) {n : ℕ} {u : _root_.ExteriorAlgebra R M} (hu : u ∈ ⋀[R]^n M)
    (v : _root_.ExteriorAlgebra R M) : exteriorTateDerivation 𝒜 hq z hz_mem (u * v) =
      exteriorTateDerivation 𝒜 hq z hz_mem u * ((1 : A) ᵍ⊗ₜ[R] v) + ((n : ℤ) * q).negOnePow •
          (((1 : A) ᵍ⊗ₜ[R] u) * exteriorTateDerivation 𝒜 hq z hz_mem v) := by
  have hu_mem : ((1 : A) ᵍ⊗ₜ[R] u) ∈
      gradedTensorGrading 𝒜 (exteriorScaledGrading R M q) ((n : ℤ) * q) := by
    simpa only [zero_add] using tmul_mem_gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)
      (SetLike.one_mem_graded 𝒜) (exteriorPower_le_exteriorScaledGrading q n hu)
  rw [exteriorTateDerivation_mul,
    InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hu_mem 1, one_mul,
    gradedTensor_smul_mul, Int.cast_smul_eq_zsmul R, ← Units.smul_def]

private lemma exteriorTateDerivation_mem_span (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) {n : ℕ} {u : _root_.ExteriorAlgebra R M} (hu : u ∈ ⋀[R]^n M) :
    exteriorTateDerivation 𝒜 hq z hz_mem u ∈
      tateDerivSpan 𝒜 (exteriorScaledGrading R M q) z q ((n : ℤ) * q) := by
  induction hu using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [exteriorTateDerivation_algebraMap]; exact zero_mem _
  | add _ _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm k x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [exteriorTateDerivation_mul_of_mem hq hz_mem (ExteriorAlgebra.ι_mem_exteriorPower_one v) x,
      exteriorTateDerivation_ι, Units.smul_def,
      GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (exteriorScaledGrading R M q)]
    refine add_mem (tmul_mem_tateDerivSpan v ((show (k : ℤ) * q = ((k + 1 : ℕ) : ℤ) * q - q by
      push_cast; ring) ▸ exteriorPower_le_exteriorScaledGrading q k hx)) (zsmul_mem ?_ _)
    refine (Submodule.span_le (p := (tateDerivSpan 𝒜 (exteriorScaledGrading R M q) z q
      (((k + 1 : ℕ) : ℤ) * q)).comap (GradedTensorProduct.mulHom 𝒜 (exteriorScaledGrading R M q)
        ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R v))).mpr ?_) ih
    rintro _ ⟨m', y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← GradedTensorProduct.mul_def,
      GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (exteriorScaledGrading R M q) (1 : A)
        ⟨_root_.ExteriorAlgebra.ι R v, ι_mem_exteriorScaledGrading q v⟩ ⟨z m', hz_mem m'⟩ y,
      ← Int.negOnePow_def, Int.negOnePow_even _ ((hq.add_odd odd_one).mul_left q), one_smul,
      one_mul]
    exact tmul_mem_tateDerivSpan m' ((show q + ((k : ℤ) * q - q) = ((k + 1 : ℕ) : ℤ) * q - q by
      push_cast; ring) ▸ SetLike.mul_mem_graded (ι_mem_exteriorScaledGrading q v) hy)

/-- `exteriorTateDerivation` maps `⋀[R]^n M` into total degree `n * q + 1`. -/
theorem exteriorTateDerivation_mem (hq : Odd q) {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1))
    {n : ℕ} {u : _root_.ExteriorAlgebra R M} (hu : u ∈ ⋀[R]^n M) :
    exteriorTateDerivation 𝒜 hq z hz_mem u ∈
      gradedTensorGrading 𝒜 (exteriorScaledGrading R M q) ((n : ℤ) * q + 1) :=
  tateDerivSpan_le_gradedTensorGrading hz_mem _ (exteriorTateDerivation_mem_span hq hz_mem hu)
end ExteriorDerivation
/-- The differential of the odd-degree exterior Tate extension on
`𝒜 ᵍ⊗[R] exteriorScaledGrading R M q`, sending `a ᵍ⊗ₜ[R] u` to
`dA a ᵍ⊗ₜ[R] u + ((koszulTwist 1 a) ᵍ⊗ₜ[R] 1) * exteriorTateDerivation 𝒜 hq z hz_mem u`. -/
noncomputable def exteriorTateDifferential (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[R] A) {M : Type*} [AddCommGroup M] [Module R M] {q : ℤ} (hq : Odd q)
    (z : M →ₗ[R] A) (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) :
    (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) →ₗ[R] (𝒜 ᵍ⊗[R] exteriorScaledGrading R M q) :=
  twistedTateDifferential 𝒜 (exteriorScaledGrading R M q) dA (exteriorTateDerivation 𝒜 hq z hz_mem)
section ExteriorDifferentialLemmas
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {M : Type*} [AddCommGroup M] [Module R M] {q : ℤ}
/-- Formula for `exteriorTateDifferential` on a pure tensor `a ᵍ⊗ₜ[R] u`. -/
@[simp low, grind =] theorem exteriorTateDifferential_tmul (dA : A →ₗ[R] A) (hq : Odd q)
    {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (a : A) (u : _root_.ExteriorAlgebra R M) :
    exteriorTateDifferential 𝒜 dA hq z hz_mem (a ᵍ⊗ₜ[R] u) =
      dA a ᵍ⊗ₜ[R] u + ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a ᵍ⊗ₜ[R] 1) *
        exteriorTateDerivation 𝒜 hq z hz_mem u :=
  twistedTateDifferential_tmul dA (exteriorTateDerivation 𝒜 hq z hz_mem) a u

/-- Action of `exteriorTateDifferential` on a pure tensor with left factor in `𝒜 p`. -/
theorem exteriorTateDifferential_tmul_of_mem (dA : A →ₗ[R] A) (hq : Odd q) {z : M →ₗ[R] A}
    (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) {p : ℤ} {a : A} (ha : a ∈ 𝒜 p)
    (u : _root_.ExteriorAlgebra R M) :
    exteriorTateDifferential 𝒜 dA hq z hz_mem (a ᵍ⊗ₜ[R] u) = dA a ᵍ⊗ₜ[R] u +
      p.negOnePow • ((a ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M)) *
        exteriorTateDerivation 𝒜 hq z hz_mem u) :=
  twistedTateDifferential_tmul_of_mem dA (exteriorTateDerivation 𝒜 hq z hz_mem) ha u

/-- Action of `exteriorTateDifferential` on `a ᵍ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem exteriorTateDifferential_tmul_one (dA : A →ₗ[R] A) (hq : Odd q)
    {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (a : A) :
    exteriorTateDifferential 𝒜 dA hq z hz_mem (a ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M)) =
      dA a ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M) :=
  twistedTateDifferential_tmul_one dA (exteriorTateDerivation_one hq hz_mem) a

/-- On a degree-`q` exterior generator, `exteriorTateDifferential` evaluates to `z m ᵍ⊗ₜ 1`. -/
@[simp, grind =] theorem exteriorTateDifferential_one_tmul_ι {dA : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 dA) (hq : Odd q) {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (m : M) :
    exteriorTateDifferential 𝒜 dA hq z hz_mem ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m) =
      z m ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M) := by
  change twistedTateDifferential 𝒜 (exteriorScaledGrading R M q) dA
    (exteriorTateDerivation 𝒜 hq z hz_mem) ((1 : A) ᵍ⊗ₜ[R] _root_.ExteriorAlgebra.ι R m) = _
  rw [twistedTateDifferential_one_tmul hA, exteriorTateDerivation_ι]

/-- Differential graded `R`-algebra structure on `𝒜 ᵍ⊗[R] exteriorScaledGrading R M q` when `z`
lands in central degree-`(q + 1)` cocycles of `A`. -/
theorem isDGAlgebra_exteriorTate {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) (hq : Odd q)
    {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (hz_ker : ∀ m, dA (z m) = 0)
    (hz_central : ∀ m a, z m * a = a * z m) :
    IsDGAlgebra (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q))
      (exteriorTateDifferential 𝒜 dA hq z hz_mem) := by
  refine isDGAlgebra_twistedTateDifferential hA hz_mem (exteriorTateDerivation_one hq hz_mem)
    (fun _ _ hu ↦ coarsen_mem_tateDerivSpan (fun _ _ ↦ exteriorTateDerivation_mem_span hq hz_mem)
      (by rwa [← exteriorScaledGrading_def]))
    (fun s u hu v ↦ by
      have hu1 : ((1 : A) ᵍ⊗ₜ[R] u) ∈ gradedTensorGrading 𝒜 (exteriorScaledGrading R M q) s := by
        simpa only [zero_add] using tmul_mem_gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)
          (SetLike.one_mem_graded 𝒜) hu
      rw [exteriorTateDerivation_mul,
        InternalGrading.koszulTwist_ofDecomposition_apply_of_mem _ hu1 1, one_mul,
        gradedTensor_smul_mul, Int.cast_smul_eq_zsmul R, ← Units.smul_def])
    (fun m p' a' _ ↦ by
      rw [Int.negOnePow_even _ ((hq.add_odd odd_one).mul_right p'), one_smul, hz_central m a'])
    (Set.range (_root_.ExteriorAlgebra.ι R))
    (Algebra.eq_top_iff.mpr fun u ↦ _root_.ExteriorAlgebra.induction
      (fun r ↦ Subalgebra.algebraMap_mem _ r) (fun m ↦ Algebra.subset_adjoin ⟨m, rfl⟩)
      (fun _ _ ↦ Subalgebra.mul_mem _) (fun _ _ ↦ Subalgebra.add_mem _) u) ?_
  rintro _ ⟨m, rfl⟩; rw [exteriorTateDerivation_ι,
    twistedTateDifferential_tmul_one dA (exteriorTateDerivation_one hq hz_mem), hz_ker m,
    gradedTensor_zero_tmul]
section ExteriorInclude
variable {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) (hq : Odd q) {z : M →ₗ[R] A}
  (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1)) (hz_ker : ∀ m, dA (z m) = 0)
  (hz_central : ∀ m a, z m * a = a * z m)
/-- The canonical left-factor inclusion `a ↦ a ᵍ⊗ₜ[R] 1` into the odd-degree exterior Tate
extension as a morphism of differential graded `R`-algebras. -/
noncomputable def exteriorTateIncludeLeft :
    DGAlgHom hA (isDGAlgebra_exteriorTate hA hq hz_mem hz_ker hz_central) where
  toGradedAlgHom := gradedTensorIncludeLeft 𝒜 (exteriorScaledGrading R M q)
  map_d' a := by rw [gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply,
    exteriorTateDifferential_tmul_one]

/-- Evaluation of `exteriorTateIncludeLeft` on `a : A`. -/
@[simp, grind =] theorem exteriorTateIncludeLeft_apply (a : A) :
    exteriorTateIncludeLeft hA hq hz_mem hz_ker hz_central a =
      a ᵍ⊗ₜ[R] (1 : _root_.ExteriorAlgebra R M) :=
  gradedTensorIncludeLeft_apply 𝒜 (exteriorScaledGrading R M q) a

/-- The canonical left-factor inclusion `exteriorTateIncludeLeft` is injective. -/
theorem injective_exteriorTateIncludeLeft :
    Function.Injective (exteriorTateIncludeLeft hA hq hz_mem hz_ker hz_central) := fun _ _ h ↦ by
  rw [exteriorTateIncludeLeft_apply, exteriorTateIncludeLeft_apply] at h
  exact injective_gradedTensorIncludeLeft_of_retraction
    (_root_.ExteriorAlgebra.algebraMapInv (R := R) (M := M)) h
end ExteriorInclude
/-- Over a graded-commutative differential graded `R`-algebra, every degree-`(q + 1)` cocycle
map `z` (`q` odd) is central, so the exterior Tate extension is a differential graded
`R`-algebra. -/
theorem isDGAlgebra_exteriorTate_of_gradedCommutative {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    (hgc : IsGradedCommutative 𝒜) (hq : Odd q) {z : M →ₗ[R] A} (hz_mem : ∀ m, z m ∈ 𝒜 (q + 1))
    (hz_ker : ∀ m, dA (z m) = 0) : IsDGAlgebra (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q))
      (exteriorTateDifferential 𝒜 dA hq z hz_mem) := by
  refine isDGAlgebra_exteriorTate hA hq hz_mem hz_ker fun m a ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [mul_zero, zero_mul]
  | add _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | @homogeneous p x =>
    obtain ⟨a', ha'⟩ := x; change z m * a' = a' * z m
    rw [hgc.mul_comm_koszul (hz_mem m) ha',
      Int.negOnePow_even _ ((hq.add_odd odd_one).mul_right p), one_smul]

/-- Strict graded-commutativity of the exterior Tate extension when `𝒜` is strictly
graded-commutative and `q` is odd. -/
theorem isStrictlyGradedCommutative_exteriorTate (hstrict : IsStrictlyGradedCommutative 𝒜)
    (hq : Odd q) :
    IsStrictlyGradedCommutative (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)) :=
  hstrict.gradedTensor (isStrictlyGradedCommutative_exteriorScaledGrading R M hq)

/-- Nonpositive grading of the exterior Tate extension when `𝒜` is nonpositively graded and
`q ≤ 0`. -/
theorem isNonpositivelyGraded_exteriorTate (hnp : IsNonpositivelyGraded 𝒜) (hq : q ≤ 0) :
    IsNonpositivelyGraded (gradedTensorGrading 𝒜 (exteriorScaledGrading R M q)) :=
  hnp.gradedTensor (isNonpositivelyGraded_exteriorScaledGrading R M hq)
end ExteriorDifferentialLemmas
end ExteriorTate
section DividedPowerTate
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
section DPDerivation
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {V : Type*} [AddCommGroup V] [Module R V]
variable (𝒜) in
/-- The `R`-linear divided-power derivation
`DividedPowerAlgebra R V → 𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q` obtained by composing
`DividedPowerAlgebra.kaehlerDP R V` with the bilinear lift `w ⊗ₜ[R] v ↦ z v ᵍ⊗ₜ[R] w`. -/
noncomputable def dpTateDerivation (q : ℤ) (z : V →ₗ[R] A) :
    DividedPowerAlgebra R V →ₗ[R] (𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) :=
  TensorProduct.lift ((((TensorProduct.mk R A (DividedPowerAlgebra R V)).compr₂
    (GradedTensorProduct.of R 𝒜 (dividedPowerScaledGrading R V q)).toLinearMap).comp z).flip) ∘ₗ
    (DividedPowerAlgebra.kaehlerDP R V).toLinearMap

variable (𝒜) in
/-- Definitional unfolding of `dpTateDerivation`. -/
theorem dpTateDerivation_def (q : ℤ) (z : V →ₗ[R] A) : dpTateDerivation 𝒜 q z =
    TensorProduct.lift ((((TensorProduct.mk R A (DividedPowerAlgebra R V)).compr₂
      (GradedTensorProduct.of R 𝒜 (dividedPowerScaledGrading R V q)).toLinearMap).comp z).flip) ∘ₗ
      (DividedPowerAlgebra.kaehlerDP R V).toLinearMap := by rfl

/-- `dpTateDerivation` vanishes on `1`. -/
@[simp, grind =] theorem dpTateDerivation_one (q : ℤ) (z : V →ₗ[R] A) :
    dpTateDerivation 𝒜 q z 1 = 0 := by
  rw [dpTateDerivation_def, LinearMap.comp_apply, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, map_zero]

/-- `dpTateDerivation` vanishes on scalars `algebraMap R _ r`. -/
@[simp, grind =] theorem dpTateDerivation_algebraMap (q : ℤ) (z : V →ₗ[R] A) (r : R) :
    dpTateDerivation 𝒜 q z (algebraMap R (DividedPowerAlgebra R V) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, dpTateDerivation_one, smul_zero]

/-- `dpTateDerivation` vanishes on `DividedPowerAlgebra.dp R 0 v = 1`. -/
@[simp, grind =] theorem dpTateDerivation_dp_zero (q : ℤ) (z : V →ₗ[R] A) (v : V) :
    dpTateDerivation 𝒜 q z (DividedPowerAlgebra.dp R 0 v) = 0 := by
  rw [dpTateDerivation_def, LinearMap.comp_apply, Derivation.coeFn_coe,
    DividedPowerAlgebra.kaehlerDP_dp_zero, map_zero]

/-- `dpTateDerivation` sends `dp R (k + 1) v` to `z v ᵍ⊗ₜ[R] dp R k v`. -/
@[simp, grind =] theorem dpTateDerivation_dp_succ {q : ℤ} {z : V →ₗ[R] A} (k : ℕ) (v : V) :
    dpTateDerivation 𝒜 q z (DividedPowerAlgebra.dp R (k + 1) v) =
      z v ᵍ⊗ₜ[R] DividedPowerAlgebra.dp R k v := by
  rw [dpTateDerivation_def, LinearMap.comp_apply, Derivation.coeFn_coe,
    DividedPowerAlgebra.kaehlerDP_dp_succ, TensorProduct.lift.tmul]; rfl

/-- `dpTateDerivation` sends `dp R 1 v` to `z v ᵍ⊗ₜ[R] 1`. -/
@[simp high, grind =] theorem dpTateDerivation_dp_one {q : ℤ} {z : V →ₗ[R] A} (v : V) :
    dpTateDerivation 𝒜 q z (DividedPowerAlgebra.dp R 1 v) =
      z v ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V) := by
  simpa only [Nat.zero_add, DividedPowerAlgebra.dp_zero] using dpTateDerivation_dp_succ (𝒜 := 𝒜) 0 v

private lemma dividedPowerScaledGrading_eq_bot_of_odd {q s : ℤ} (hq : Even q) (hs : Odd s) :
    dividedPowerScaledGrading R V q s = ⊥ :=
  dividedPowerScaledGrading_eq_bot_of_not_dvd fun ⟨k, hk⟩ ↦ by
    obtain ⟨r, rfl⟩ := hq; obtain ⟨m, hm⟩ := hs
    have : 2 * m + 1 = 2 * (r * k) := hm.symm.trans (hk.trans (by ring)); omega

private lemma one_tmul_mul_tmul_dpScaled {q : ℤ} (hq : Even q) (u : DividedPowerAlgebra R V)
    (a : A) (w : DividedPowerAlgebra R V) :
    ((1 : A) ᵍ⊗ₜ[R] u : 𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) * (a ᵍ⊗ₜ[R] w) =
      a ᵍ⊗ₜ[R] (u * w) := by
  induction u using DirectSum.Decomposition.inductionOn (dividedPowerScaledGrading R V q) with
  | zero => rw [gradedTensor_tmul_zero, zero_mul, zero_mul, gradedTensor_tmul_zero]
  | add _ _ ih₁ ih₂ => rw [gradedTensor_tmul_add, add_mul, ih₁, ih₂, add_mul, gradedTensor_tmul_add]
  | @homogeneous s u_sub =>
    obtain ⟨u', hu'⟩ := u_sub
    change ((1 : A) ᵍ⊗ₜ[R] u' : 𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) * (a ᵍ⊗ₜ[R] w) =
      a ᵍ⊗ₜ[R] (u' * w)
    rcases Int.even_or_odd s with hs | hs
    · induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rw [gradedTensor_zero_tmul, mul_zero, gradedTensor_zero_tmul]
      | add _ _ iha₁ iha₂ => rw [gradedTensor_add_tmul, mul_add, iha₁, iha₂, gradedTensor_add_tmul]
      | @homogeneous i a_sub =>
        obtain ⟨a', ha'⟩ := a_sub
        change ((1 : A) ᵍ⊗ₜ[R] u' : 𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) * (a' ᵍ⊗ₜ[R] w) =
          a' ᵍ⊗ₜ[R] (u' * w)
        rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 (dividedPowerScaledGrading R V q) (1 : A)
            ⟨u', hu'⟩ ⟨a', ha'⟩ w, ← Int.negOnePow_def, Int.negOnePow_even _ (hs.mul_right i),
          one_smul, one_mul]
    · rw [dividedPowerScaledGrading_eq_bot_of_odd hq hs, Submodule.mem_bot] at hu'
      rw [hu', gradedTensor_tmul_zero, zero_mul, zero_mul, gradedTensor_tmul_zero]

/-- Unsigned graded Leibniz rule for `dpTateDerivation` when `q` is even. -/
theorem dpTateDerivation_mul {q : ℤ} {z : V →ₗ[R] A} (hq : Even q)
    (u v : DividedPowerAlgebra R V) :
    dpTateDerivation 𝒜 q z (u * v) = dpTateDerivation 𝒜 q z u * ((1 : A) ᵍ⊗ₜ[R] v) +
        ((1 : A) ᵍ⊗ₜ[R] u) * dpTateDerivation 𝒜 q z v := by
  let μ : DividedPowerAlgebra R V ⊗[R] V →ₗ[R] (𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) :=
    TensorProduct.lift ((((TensorProduct.mk R A (DividedPowerAlgebra R V)).compr₂
      (GradedTensorProduct.of R 𝒜 (dividedPowerScaledGrading R V q)).toLinearMap).comp z).flip)
  have hsmul_right : ∀ (g : DividedPowerAlgebra R V) (t : DividedPowerAlgebra R V ⊗[R] V),
      μ (g • t) = μ t * ((1 : A) ᵍ⊗ₜ[R] g) := fun g t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, add_mul, ih₁, ih₂]
    | tmul w x =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm g w]
      change z x ᵍ⊗ₜ[R] (w * g) = (z x ᵍ⊗ₜ[R] w) * ((1 : A) ᵍ⊗ₜ[R] g)
      rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (dividedPowerScaledGrading R V q) (z x) w,
        mul_assoc, ← gradedTensorIncludeRight_apply, ← gradedTensorIncludeRight_apply, ← map_mul,
        gradedTensorIncludeRight_apply,
        GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 (dividedPowerScaledGrading R V q)]
  have hsmul_left : ∀ (g : DividedPowerAlgebra R V) (t : DividedPowerAlgebra R V ⊗[R] V),
      μ (g • t) = ((1 : A) ᵍ⊗ₜ[R] g) * μ t := fun g t ↦ by
    induction t using TensorProduct.inductionOn with
    | add _ _ ih₁ ih₂ => rw [smul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | tmul w x =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]; exact (one_tmul_mul_tmul_dpScaled hq g _ w).symm
  change μ (DividedPowerAlgebra.kaehlerDP R V (u * v)) =
    μ (DividedPowerAlgebra.kaehlerDP R V u) * ((1 : A) ᵍ⊗ₜ[R] v) +
      ((1 : A) ᵍ⊗ₜ[R] u) * μ (DividedPowerAlgebra.kaehlerDP R V v)
  rw [Derivation.leibniz, map_add, hsmul_left u, hsmul_right v, add_comm]

private lemma dpTateDerivation_mem_span {q : ℤ} {z : V →ₗ[R] A} {n : ℕ}
    {w : DividedPowerAlgebra R V}
    (hw : w ∈ DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) n) :
    dpTateDerivation 𝒜 q z w ∈
      tateDerivSpan 𝒜 (dividedPowerScaledGrading R V q) z q ((n : ℤ) * q) := by
  cases n with
  | zero =>
    rw [dpTateDerivation_def, LinearMap.comp_apply, Derivation.coeFn_coe,
      DividedPowerAlgebra.kaehlerDP_eq_zero_of_mem_zero hw, map_zero]; exact zero_mem _
  | succ k =>
    obtain ⟨t, ht⟩ := DividedPowerAlgebra.kaehlerDP_mem_of_mem_succ hw
    rw [dpTateDerivation_def, LinearMap.comp_apply, Derivation.coeFn_coe, ← ht]; clear ht
    induction t using TensorProduct.inductionOn with
    | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact add_mem ih₁ ih₂
    | tmul y v =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
        TensorProduct.lift.tmul]
      exact tmul_mem_tateDerivSpan v ((show (k : ℤ) * q = ((k + 1 : ℕ) : ℤ) * q - q by
        push_cast; ring) ▸ homogeneousSubmodule_le_dividedPowerScaledGrading q k y.2)

/-- `dpTateDerivation` maps `DividedPowerAlgebra.homogeneousSubmodule n` into total degree
`n * q + 1` whenever `z` takes values in `𝒜 (q + 1)`. -/
theorem dpTateDerivation_mem {q : ℤ} {z : V →ₗ[R] A} (hz_mem : ∀ v, z v ∈ 𝒜 (q + 1)) {n : ℕ}
    {w : DividedPowerAlgebra R V}
    (hw : w ∈ DividedPowerAlgebra.homogeneousSubmodule (R := R) (M := V) n) :
    dpTateDerivation 𝒜 q z w ∈
      gradedTensorGrading 𝒜 (dividedPowerScaledGrading R V q) ((n : ℤ) * q + 1) :=
  tateDerivSpan_le_gradedTensorGrading hz_mem _ (dpTateDerivation_mem_span hw)
end DPDerivation
/-- The differential of the even-degree divided-power Tate extension on
`𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q`, sending `a ᵍ⊗ₜ[R] w` to
`dA a ᵍ⊗ₜ[R] w + ((koszulTwist 1 a) ᵍ⊗ₜ[R] 1) * dpTateDerivation 𝒜 q z w`. -/
noncomputable def dpTateDifferential (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[R] A) {V : Type*} [AddCommGroup V] [Module R V] (q : ℤ) (z : V →ₗ[R] A) :
    (𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) →ₗ[R] (𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q) :=
  twistedTateDifferential 𝒜 (dividedPowerScaledGrading R V q) dA (dpTateDerivation 𝒜 q z)
section DPDifferentialLemmas
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {V : Type*} [AddCommGroup V] [Module R V]
/-- Formula for `dpTateDifferential` on a pure tensor `a ᵍ⊗ₜ[R] w`. -/
@[simp low, grind =] theorem dpTateDifferential_tmul (dA : A →ₗ[R] A) (q : ℤ) (z : V →ₗ[R] A)
    (a : A) (w : DividedPowerAlgebra R V) : dpTateDifferential 𝒜 dA q z (a ᵍ⊗ₜ[R] w) =
      dA a ᵍ⊗ₜ[R] w + ((InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a ᵍ⊗ₜ[R] 1) *
        dpTateDerivation 𝒜 q z w :=
  twistedTateDifferential_tmul dA (dpTateDerivation 𝒜 q z) a w

/-- Action of `dpTateDifferential` on a pure tensor with left factor in `𝒜 p`. -/
theorem dpTateDifferential_tmul_of_mem (dA : A →ₗ[R] A) (q : ℤ) (z : V →ₗ[R] A)
    {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) (w : DividedPowerAlgebra R V) :
    dpTateDifferential 𝒜 dA q z (a ᵍ⊗ₜ[R] w) = dA a ᵍ⊗ₜ[R] w +
      p.negOnePow • ((a ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V)) * dpTateDerivation 𝒜 q z w) :=
  twistedTateDifferential_tmul_of_mem dA (dpTateDerivation 𝒜 q z) ha w

/-- Action of `dpTateDifferential` on `a ᵍ⊗ₜ[R] 1`. -/
@[simp, grind =] theorem dpTateDifferential_tmul_one (dA : A →ₗ[R] A) (q : ℤ) (z : V →ₗ[R] A)
    (a : A) : dpTateDifferential 𝒜 dA q z (a ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V)) =
      dA a ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V) :=
  twistedTateDifferential_tmul_one dA (dpTateDerivation_one q z) a

/-- On `dp R (k + 1) v`, `dpTateDifferential` evaluates to `z v ᵍ⊗ₜ dp R k v`. -/
@[simp, grind =] theorem dpTateDifferential_one_tmul_dp_succ {dA : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 dA) (q : ℤ) (z : V →ₗ[R] A) (k : ℕ) (v : V) :
    dpTateDifferential 𝒜 dA q z ((1 : A) ᵍ⊗ₜ[R] DividedPowerAlgebra.dp R (k + 1) v) =
      z v ᵍ⊗ₜ[R] DividedPowerAlgebra.dp R k v := by
  change twistedTateDifferential 𝒜 (dividedPowerScaledGrading R V q) dA (dpTateDerivation 𝒜 q z)
    ((1 : A) ᵍ⊗ₜ[R] DividedPowerAlgebra.dp R (k + 1) v) = _
  rw [twistedTateDifferential_one_tmul hA, dpTateDerivation_dp_succ]

/-- On `dp R 1 v`, `dpTateDifferential` evaluates to `z v ᵍ⊗ₜ 1`. -/
@[simp high, grind =] theorem dpTateDifferential_one_tmul_dp_one {dA : A →ₗ[R] A}
    (hA : IsDGAlgebra 𝒜 dA) (q : ℤ) (z : V →ₗ[R] A) (v : V) :
    dpTateDifferential 𝒜 dA q z ((1 : A) ᵍ⊗ₜ[R] DividedPowerAlgebra.dp R 1 v) =
      z v ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V) := by
  simpa only [Nat.zero_add, DividedPowerAlgebra.dp_zero] using
    dpTateDifferential_one_tmul_dp_succ hA q z 0 v

/-- Differential graded `R`-algebra structure on `𝒜 ᵍ⊗[R] dividedPowerScaledGrading R V q` when `z`
lands in square-zero graded-central degree-`(q + 1)` cocycles of `A`. -/
theorem isDGAlgebra_dpTate {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) {q : ℤ} (hq : Even q)
    {z : V →ₗ[R] A} (hz_mem : ∀ v, z v ∈ 𝒜 (q + 1)) (hz_ker : ∀ v, dA (z v) = 0)
    (hz_sq : ∀ v, z v * z v = 0)
    (hz_central : ∀ v ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → z v * a = p.negOnePow • (a * z v)) :
    IsDGAlgebra (gradedTensorGrading 𝒜 (dividedPowerScaledGrading R V q))
      (dpTateDifferential 𝒜 dA q z) := by
  refine isDGAlgebra_twistedTateDifferential hA hz_mem (dpTateDerivation_one q z)
    (fun _ _ hw ↦ coarsen_mem_tateDerivSpan (fun _ _ ↦ dpTateDerivation_mem_span)
      (by rwa [← dividedPowerScaledGrading_def]))
    (fun s u hu v ↦ by
      rcases Int.even_or_odd s with hs | hs
      · rw [Int.negOnePow_even _ hs, one_smul, dpTateDerivation_mul hq u v]
      · rw [dividedPowerScaledGrading_eq_bot_of_odd hq hs, Submodule.mem_bot] at hu
        rw [hu, zero_mul, map_zero, zero_mul, gradedTensor_tmul_zero, zero_mul, smul_zero,
          add_zero])
    (fun v p' a' ha' ↦ by
      obtain ⟨r, rfl⟩ := hq
      rw [(Int.negOnePow_eq_iff _ p').mpr ⟨r * p', by ring⟩]; exact hz_central v ha')
    {x | ∃ (n : ℕ) (v : V), x = DividedPowerAlgebra.dp R n v}
    (Algebra.eq_top_iff.mpr fun w ↦ DividedPowerAlgebra.induction_on w
      (fun r ↦ Subalgebra.algebraMap_mem _ r) (fun _ _ ↦ Subalgebra.add_mem _)
      fun _ n v hx ↦ Subalgebra.mul_mem _ hx (Algebra.subset_adjoin ⟨n, v, rfl⟩)) ?_
  rintro _ ⟨_ | _ | j, v, rfl⟩
  · rw [dpTateDerivation_dp_zero, map_zero]
  · rw [dpTateDerivation_dp_one, twistedTateDifferential_tmul_one dA (dpTateDerivation_one q z),
      hz_ker v, gradedTensor_zero_tmul]
  · rw [dpTateDerivation_dp_succ,
      twistedTateDifferential_tmul_of_mem dA (dpTateDerivation 𝒜 q z) (hz_mem v), hz_ker v,
      gradedTensor_zero_tmul, zero_add, dpTateDerivation_dp_succ,
      GradedTensorProduct.tmul_one_mul_coe_tmul 𝒜 (dividedPowerScaledGrading R V q)
        (z v) ⟨z v, hz_mem v⟩ (DividedPowerAlgebra.dp R j v), hz_sq v, gradedTensor_zero_tmul,
      smul_zero]
section DPInclude
variable {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA) {q : ℤ} (hq : Even q) {z : V →ₗ[R] A}
  (hz_mem : ∀ v, z v ∈ 𝒜 (q + 1)) (hz_ker : ∀ v, dA (z v) = 0) (hz_sq : ∀ v, z v * z v = 0)
  (hz_central : ∀ v ⦃p : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 p → z v * a = p.negOnePow • (a * z v))
/-- The canonical left-factor inclusion `a ↦ a ᵍ⊗ₜ[R] 1` into the even-degree divided-power Tate
extension as a morphism of differential graded `R`-algebras. -/
noncomputable def dpTateIncludeLeft :
    DGAlgHom hA (isDGAlgebra_dpTate hA hq hz_mem hz_ker hz_sq hz_central) where
  toGradedAlgHom := gradedTensorIncludeLeft 𝒜 (dividedPowerScaledGrading R V q)
  map_d' a := by rw [gradedTensorIncludeLeft_apply, gradedTensorIncludeLeft_apply,
    dpTateDifferential_tmul_one]

/-- Evaluation of `dpTateIncludeLeft` on `a : A`. -/
@[simp, grind =] theorem dpTateIncludeLeft_apply (a : A) :
    dpTateIncludeLeft hA hq hz_mem hz_ker hz_sq hz_central a =
      a ᵍ⊗ₜ[R] (1 : DividedPowerAlgebra R V) :=
  gradedTensorIncludeLeft_apply 𝒜 (dividedPowerScaledGrading R V q) a

/-- The canonical left-factor inclusion `dpTateIncludeLeft` is injective. -/
theorem injective_dpTateIncludeLeft :
    Function.Injective (dpTateIncludeLeft hA hq hz_mem hz_ker hz_sq hz_central) := fun _ _ h ↦ by
  rw [dpTateIncludeLeft_apply, dpTateIncludeLeft_apply] at h
  exact injective_gradedTensorIncludeLeft_of_retraction (DividedPowerAlgebra.augmentation R V) h
end DPInclude
/-- Over a strictly graded-commutative differential graded `R`-algebra, every degree-`(q + 1)`
cocycle map `z` (`q` even) automatically satisfies square-zero and graded centrality. -/
theorem isDGAlgebra_dpTate_of_strict {dA : A →ₗ[R] A} (hA : IsDGAlgebra 𝒜 dA)
    (hstrict : IsStrictlyGradedCommutative 𝒜) {q : ℤ} (hq : Even q) {z : V →ₗ[R] A}
    (hz_mem : ∀ v, z v ∈ 𝒜 (q + 1)) (hz_ker : ∀ v, dA (z v) = 0) :
    IsDGAlgebra (gradedTensorGrading 𝒜 (dividedPowerScaledGrading R V q))
      (dpTateDifferential 𝒜 dA q z) := by
  refine isDGAlgebra_dpTate hA hq hz_mem hz_ker
    (fun v ↦ hstrict.mul_self_eq_zero_of_odd hq.add_one (hz_mem v)) fun v p a ha ↦ ?_
  obtain ⟨k, rfl⟩ := hq
  rw [hstrict.mul_comm_of_mem (hz_mem v) ha, (Int.negOnePow_eq_iff _ p).mpr ⟨k * p, by ring⟩]

/-- Strict graded-commutativity of the divided-power Tate extension when `𝒜` is strictly
graded-commutative and `q` is even. -/
theorem isStrictlyGradedCommutative_dpTate (hstrict : IsStrictlyGradedCommutative 𝒜)
    {q : ℤ} (hq : Even q) :
    IsStrictlyGradedCommutative (gradedTensorGrading 𝒜 (dividedPowerScaledGrading R V q)) :=
  hstrict.gradedTensor (isStrictlyGradedCommutative_dividedPowerScaledGrading R V hq)

/-- Nonpositive grading of the divided-power Tate extension when `𝒜` is nonpositively graded and
`q ≤ 0`. -/
theorem isNonpositivelyGraded_dpTate (hnp : IsNonpositivelyGraded 𝒜) {q : ℤ} (hq : q ≤ 0) :
    IsNonpositivelyGraded (gradedTensorGrading 𝒜 (dividedPowerScaledGrading R V q)) :=
  hnp.gradedTensor (isNonpositivelyGraded_dividedPowerScaledGrading R V hq)
end DPDifferentialLemmas
end DividedPowerTate
section NonVacuity
/-- Nontrivial `ℤ`-witness for the odd-degree exterior Tate extension at `q = -1` killing `2`. -/
theorem exists_nontrivial_exteriorTate_int :
    ∃ (hq : Odd (-1 : ℤ)) (z : ℤ →ₗ[ℤ] ℤ) (hz_mem : ∀ m, z m ∈ trivialGrading ℤ ℤ (-1 + 1)),
      Nontrivial (trivialGrading ℤ ℤ ᵍ⊗[ℤ] exteriorScaledGrading ℤ ℤ (-1)) ∧
        IsDGAlgebra (gradedTensorGrading (trivialGrading ℤ ℤ) (exteriorScaledGrading ℤ ℤ (-1)))
          (exteriorTateDifferential (trivialGrading ℤ ℤ) (0 : ℤ →ₗ[ℤ] ℤ) hq z hz_mem) ∧
        IsStrictlyGradedCommutative
          (gradedTensorGrading (trivialGrading ℤ ℤ) (exteriorScaledGrading ℤ ℤ (-1))) ∧
        IsNonpositivelyGraded
          (gradedTensorGrading (trivialGrading ℤ ℤ) (exteriorScaledGrading ℤ ℤ (-1))) ∧
        exteriorTateDifferential (trivialGrading ℤ ℤ) (0 : ℤ →ₗ[ℤ] ℤ) hq z hz_mem
          ((1 : ℤ) ᵍ⊗ₜ[ℤ] _root_.ExteriorAlgebra.ι ℤ (1 : ℤ)) ≠ 0 := by
  have hq : Odd (-1 : ℤ) := ⟨-1, by ring⟩
  let z : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  have hz_mem : ∀ m, z m ∈ trivialGrading ℤ ℤ (-1 + 1) := fun _ ↦ by
    rw [neg_add_cancel]; exact (mem_trivialGrading_iff ℤ ℤ).mpr (Or.inl rfl)
  have hinj := injective_exteriorTateIncludeLeft (M := ℤ) (isDGAlgebra_trivialGrading ℤ) hq hz_mem
    (fun _ ↦ rfl) fun m a ↦ mul_comm (z m) a
  have hne : ((2 : ℤ) ᵍ⊗ₜ[ℤ] (1 : _root_.ExteriorAlgebra ℤ ℤ) :
      trivialGrading ℤ ℤ ᵍ⊗[ℤ] exteriorScaledGrading ℤ ℤ (-1)) ≠ 0 := fun h0 ↦
    absurd (@hinj 2 0 (by rw [exteriorTateIncludeLeft_apply, map_zero, h0])) (by decide)
  refine ⟨hq, z, hz_mem, ⟨⟨_, 0, hne⟩⟩, isDGAlgebra_exteriorTate (isDGAlgebra_trivialGrading ℤ) hq
      hz_mem (fun _ ↦ rfl) (fun m a ↦ mul_comm (z m) a),
    isStrictlyGradedCommutative_exteriorTate (isStrictlyGradedCommutative_trivialGrading ℤ ℤ) hq,
    isNonpositivelyGraded_exteriorTate (isNonpositivelyGraded_trivialGrading ℤ ℤ) (by decide), ?_⟩
  rw [exteriorTateDifferential_one_tmul_ι (isDGAlgebra_trivialGrading ℤ)]; simpa [z] using hne

/-- Nontrivial `ℤ`-witness for the divided-power Tate extension at `q = -2` killing `ι ℤ 1`. -/
theorem exists_nontrivial_dpTate_int : ∃ (z : ℤ →ₗ[ℤ] _root_.ExteriorAlgebra ℤ ℤ),
    (∀ v, z v ∈ exteriorScaledGrading ℤ ℤ (-1) (-2 + 1)) ∧
      Nontrivial (exteriorScaledGrading ℤ ℤ (-1) ᵍ⊗[ℤ] dividedPowerScaledGrading ℤ ℤ (-2)) ∧
      IsDGAlgebra (gradedTensorGrading (exteriorScaledGrading ℤ ℤ (-1))
          (dividedPowerScaledGrading ℤ ℤ (-2)))
        (dpTateDifferential (exteriorScaledGrading ℤ ℤ (-1)) 0 (-2) z) ∧
      IsStrictlyGradedCommutative (gradedTensorGrading (exteriorScaledGrading ℤ ℤ (-1))
          (dividedPowerScaledGrading ℤ ℤ (-2))) ∧
      IsNonpositivelyGraded (gradedTensorGrading (exteriorScaledGrading ℤ ℤ (-1))
          (dividedPowerScaledGrading ℤ ℤ (-2))) ∧
      dpTateDifferential (exteriorScaledGrading ℤ ℤ (-1)) 0 (-2) z
        ((1 : _root_.ExteriorAlgebra ℤ ℤ) ᵍ⊗ₜ[ℤ] DividedPowerAlgebra.dp ℤ 1 (1 : ℤ)) ≠ 0 := by
  let 𝒜 := exteriorScaledGrading ℤ ℤ (-1)
  have hq : Even (-2 : ℤ) := ⟨-1, by ring⟩
  have hstrict := isStrictlyGradedCommutative_exteriorScaledGrading ℤ ℤ (q := -1) ⟨-1, by ring⟩
  have hz_mem : ∀ v, _root_.ExteriorAlgebra.ι ℤ v ∈ 𝒜 (-2 + 1) := fun v ↦ by
    simpa [𝒜] using ι_mem_exteriorScaledGrading (R := ℤ) (M := ℤ) (-1) v
  have hinj := injective_dpTateIncludeLeft (V := ℤ) (isDGAlgebra_zero 𝒜) hq hz_mem (fun _ ↦ rfl)
    (fun v ↦ _root_.ExteriorAlgebra.ι_sq_zero v) fun v p a ha ↦ by
      rw [hstrict.mul_comm_of_mem (hz_mem v) ha, (Int.negOnePow_eq_iff _ p).mpr ⟨-p, by ring⟩]
  have hne : (_root_.ExteriorAlgebra.ι ℤ (1 : ℤ) ᵍ⊗ₜ[ℤ] (1 : DividedPowerAlgebra ℤ ℤ) :
      𝒜 ᵍ⊗[ℤ] dividedPowerScaledGrading ℤ ℤ (-2)) ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hinv := congrArg (_root_.ExteriorAlgebra.ιInv (R := ℤ) (M := ℤ))
      (@hinj (_root_.ExteriorAlgebra.ι ℤ 1) 0 (by rw [dpTateIncludeLeft_apply, map_zero, h0]))
    rwa [_root_.ExteriorAlgebra.ι_leftInverse, map_zero] at hinv
  refine ⟨_root_.ExteriorAlgebra.ι ℤ, hz_mem, ⟨⟨_, 0, hne⟩⟩,
    isDGAlgebra_dpTate_of_strict (isDGAlgebra_zero 𝒜) hstrict hq hz_mem (fun _ ↦ rfl),
    isStrictlyGradedCommutative_dpTate hstrict hq,
    isNonpositivelyGraded_dpTate (isNonpositivelyGraded_exteriorScaledGrading ℤ ℤ (by decide))
      (by decide), ?_⟩
  rw [dpTateDifferential_one_tmul_dp_one (isDGAlgebra_zero 𝒜)]; exact hne
end NonVacuity
end TauCeti
