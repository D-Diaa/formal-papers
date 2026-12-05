module

public import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
public import PaperLib.RingTheory.Derivation.HasseSchmidtGroup
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic.Ring

/-!
# Hasse–Schmidt Automorphism Groups over Artinian Local Coefficient Algebras

Let $k$ be a field, $A$ an Artinian local augmented $k$-algebra in `ArtinLocalAlg k k` with
maximal ideal $\mathfrak{m}_A = \ker(\pi_A : A \to k)$, and $R$ a commutative $k$-algebra. This
module develops the group $\mathrm{HS}_k^A(R)$ of $A$-algebra automorphisms of $A \otimes_k R$
inducing the identity modulo $\mathfrak{m}_A$:

1. **Base-changed augmentation and nilpotent inversion (`Algebra.augBaseChange`,
   `Algebra.ArtinHasseSchmidt`)**: defines $\pi_{A,R} : A \otimes_k R \to R$ sending
   $a \otimes r \mapsto \pi_A(a) r$, proves that every $A$-algebra endomorphism of $A \otimes_k R$
   preserving $\pi_{A,R}$ is automatically an $A$-algebra automorphism via nilpotency of
   $\mathfrak{m}_A$, defines the composition group `ArtinHasseSchmidt A R`, and establishes the
   bijection `sectionEquiv` with augmented $k$-algebra sections $R \to A \otimes_k R$.
2. **Covariant functoriality, truncated polynomial bridge, localization, and smooth lifting**:
   constructs `mapArtinHom (f : A' ⟶ A)`, defines `truncPolyArtin k m` ($k[\varepsilon]/
   (\varepsilon^{m+1})$), proves `ArtinHasseSchmidt (truncPolyArtin k m) R ≃* HasseSchmidtGroup k
   m R` and `Additive (ArtinHasseSchmidt (dualNumbers k k) R) ≃+ Derivation k R R`, constructs
   `localizationHom A S`, and proves formally smooth lifting across surjective Artin morphisms and
   algebra quotients.
3. **Nilpotency index, bracket homomorphisms, and central kernels of small extensions**: defines
   `nilpotencyOrder A x hx` ($r(A, x)$), `evalTruncArtin`, and `bracketHom` ($D \mapsto
   D\langle x \rangle$), and proves that for every small extension $0 \to k \cdot t \to A'
   \xrightarrow{f} A \to 0$ the derivation bracket `derivBracketHom` maps $\mathrm{Der}_k(R, R)$
   injectively onto $\ker(\mathrm{HS}_k^{A'}(R) \to \mathrm{HS}_k^A(R))$ inside the center of
   $\mathrm{HS}_k^{A'}(R)$.

## Main declarations

- `Algebra.augBaseChange`, `Algebra.ArtinHasseSchmidt`, `Algebra.ArtinHasseSchmidt.sectionEquiv`.
- `Algebra.ArtinHasseSchmidt.mapArtinHom`, `Algebra.truncPolyArtin`,
  `Algebra.ArtinHasseSchmidt.equivHasseSchmidtGroup`,
  `Algebra.ArtinHasseSchmidt.dualNumbersEquivDerivation`.
- `Algebra.ArtinHasseSchmidt.localizationHom`,
  `Algebra.ArtinHasseSchmidt.exists_lift_of_surjective_of_formallySmooth`,
  `Algebra.ArtinHasseSchmidt.exists_quotient_lift_of_formallySmooth`.
- `Algebra.nilpotencyOrder`, `Algebra.ArtinHasseSchmidt.bracketHom`,
  `Algebra.ArtinHasseSchmidt.derivBracketHom`,
  `Algebra.ArtinHasseSchmidt.derivBracketHom_mem_center`,
  `Algebra.ArtinHasseSchmidt.ker_mapArtinHom_eq_range_derivBracketHom`.
-/

public section

open Polynomial TensorProduct IsLocalRing CategoryTheory
open TauCeti.Deformation

universe u v w

namespace Algebra

section AugmentationAndCarrier

variable {k : Type u} [Field k] (A : ArtinLocalAlg k k) (R : Type v) [CommRing R] [Algebra k R]

/-- Canonical `k`-algebra augmentation `A ⊗[k] R →ₐ[k] R` sending `a ⊗ r ↦ A.augmentation a • r`. -/
noncomputable def augBaseChange : A.obj.left ⊗[k] R →ₐ[k] R :=
  (Algebra.TensorProduct.lid k R).toAlgHom.comp
    (Algebra.TensorProduct.map A.augmentation (AlgHom.id k R))

variable {A R}

/-- Evaluation of `augBaseChange A R` on a pure tensor `a ⊗ₜ r`. -/
@[simp, grind =]
theorem augBaseChange_tmul (a : A.obj.left) (r : R) :
    augBaseChange A R (a ⊗ₜ[k] r) = A.augmentation a • r := by rfl

/-- Evaluation of `augBaseChange A R` on `1 ⊗ₜ r` recovers `r`. -/
@[grind =]
theorem augBaseChange_one_tmul (r : R) :
    augBaseChange A R ((1 : A.obj.left) ⊗ₜ[k] r) = r := by
  simp [augBaseChange_tmul]

/-- `augBaseChange A R` is a left inverse to `Algebra.TensorProduct.includeRight`. -/
@[simp]
theorem augBaseChange_comp_includeRight :
    (augBaseChange A R).comp Algebra.TensorProduct.includeRight = AlgHom.id k R := by
  ext r; simp

/-- Naturality of `augBaseChange` along a morphism `f : A' ⟶ A` in `ArtinLocalAlg k k`. -/
@[simp, grind =]
theorem augBaseChange_map {A' : ArtinLocalAlg k k} (f : A' ⟶ A) (z : A'.obj.left ⊗[k] R) :
    augBaseChange A R (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) z) =
      augBaseChange A' R z :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp) (fun _ _ hx hy ↦ by simp [hx, hy])

/-- Naturality of `augBaseChange` along a `k`-algebra homomorphism `g : R →ₐ[k] S`. -/
@[simp, grind =]
theorem augBaseChange_map_right {S : Type w} [CommRing S] [Algebra k S] (g : R →ₐ[k] S)
    (z : A.obj.left ⊗[k] R) :
    augBaseChange A S (Algebra.TensorProduct.map (AlgHom.id k A.obj.left) g z) =
      g (augBaseChange A R z) :=
  TensorProduct.inductionOn z (fun _ _ ↦ by simp [map_smul]) (fun _ _ hx hy ↦ by simp [hx, hy])

private theorem sub_aug_mem_maximalIdeal (a : A.obj.left) :
    a - algebraMap k A.obj.left (A.augmentation a) ∈ maximalIdeal A.obj.left := by
  rw [← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, AlgHom.commutes]; simp

private theorem sub_includeRight_augBaseChange_mem_smul_top (z : A.obj.left ⊗[k] R) :
    z - (1 : A.obj.left) ⊗ₜ[k] augBaseChange A R z ∈
      maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)) := by
  let M : Submodule A.obj.left (A.obj.left ⊗[k] R) :=
    maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R))
  let L : A.obj.left ⊗[k] R →ₗ[k] A.obj.left ⊗[k] R :=
    LinearMap.id - Algebra.TensorProduct.includeRight.toLinearMap.comp
      (augBaseChange A R).toLinearMap
  change L z ∈ M
  refine TensorProduct.inductionOn z (fun a r ↦ ?_) (fun x y hx hy ↦ ?_)
  · have hcalc : L (a ⊗ₜ[k] r) =
        (a - algebraMap k A.obj.left (A.augmentation a)) • ((1 : A.obj.left) ⊗ₜ[k] r) := by
      change a ⊗ₜ[k] r - (1 : A.obj.left) ⊗ₜ[k] (A.augmentation a • r) = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← TensorProduct.sub_tmul]
      simp [Algebra.smul_def]
    rw [hcalc]
    exact Submodule.smul_mem_smul (sub_aug_mem_maximalIdeal a) Submodule.mem_top
  · rw [map_add]; exact M.add_mem hx hy

private theorem mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero {z : A.obj.left ⊗[k] R}
    (hz : augBaseChange A R z = 0) :
    z ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)) := by
  simpa [hz] using sub_includeRight_augBaseChange_mem_smul_top (A := A) (R := R) z

private theorem isNilpotent_of_mem_maximalIdeal_smul_top {z : A.obj.left ⊗[k] R}
    (hz : z ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R))) :
    IsNilpotent z := by
  set J : Ideal (A.obj.left ⊗[k] R) :=
    (maximalIdeal A.obj.left).map (algebraMap A.obj.left (A.obj.left ⊗[k] R))
  have hmemJ : z ∈ J :=
    Submodule.smul_induction_on hz
      (fun m hm w _ ↦ by rw [Algebra.smul_def]; exact J.mul_mem_right w (Ideal.mem_map_of_mem _ hm))
      (fun _ _ hx hy ↦ J.add_mem hx hy)
  obtain ⟨N, hN⟩ := A.isNilpotent_maximalIdeal
  refine ⟨N, ?_⟩
  have hpow : z ^ N ∈ J ^ N := Ideal.pow_mem_pow hmemJ N
  have hJN : J ^ N = ⊥ := by
    dsimp only [J]; rw [← Ideal.map_pow, hN, Ideal.zero_eq_bot, Ideal.map_bot]
  rwa [hJN, Ideal.mem_bot] at hpow

private theorem end_pow_mem_ideal_pow_smul_top {I : Ideal A.obj.left}
    {u : Module.End A.obj.left (A.obj.left ⊗[k] R)}
    (hu : ∀ z, u z ∈ I • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R))) :
    ∀ (d : ℕ) (z : A.obj.left ⊗[k] R),
      (u ^ d) z ∈ (I ^ d) • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R))
  | 0, _ => by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
  | d + 1, z => by
    have hd := end_pow_mem_ideal_pow_smul_top hu d z
    rw [DFunLike.congr_fun (pow_succ' u d) z, mul_apply_eq_comp]
    refine Submodule.smul_induction_on hd (fun a ha w _ ↦ ?_)
      (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    rw [map_smul]
    refine Submodule.smul_induction_on (hu w) (fun b hb _ _ ↦ ?_)
      (fun _ _ hx hy ↦ by rw [smul_add]; exact Submodule.add_mem _ hx hy)
    rw [smul_smul, pow_succ]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_mul ha hb) Submodule.mem_top

private theorem bijective_of_augBaseChange_comp
    (φ : A.obj.left ⊗[k] R →ₐ[A.obj.left] A.obj.left ⊗[k] R)
    (hφ : ∀ z, augBaseChange A R (φ z) = augBaseChange A R z) :
    Function.Bijective φ := by
  let f : Module.End A.obj.left (A.obj.left ⊗[k] R) := φ.toLinearMap
  let u : Module.End A.obj.left (A.obj.left ⊗[k] R) := LinearMap.id - f
  have hu : ∀ z,
      u z ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)) := fun z ↦
    mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero <| by
      change augBaseChange A R (z - φ z) = 0; rw [map_sub, hφ z, sub_self]
  obtain ⟨N, hN⟩ := A.isNilpotent_maximalIdeal
  have huN : u ^ N = 0 := LinearMap.ext fun z ↦ by
    have hmem := end_pow_mem_ideal_pow_smul_top hu N z
    rwa [hN, Ideal.zero_eq_bot, Submodule.bot_smul, Submodule.mem_bot] at hmem
  let g : Module.End A.obj.left (A.obj.left ⊗[k] R) := ∑ d ∈ Finset.range N, u ^ d
  have hf : f = 1 - u := (sub_sub_self (1 : Module.End A.obj.left (A.obj.left ⊗[k] R)) f).symm
  have htel : g - ∑ x ∈ Finset.range N, u ^ (x + 1) = 1 := by
    simpa [g, pow_zero, huN] using Finset.sum_range_sub' (fun i ↦ u ^ i) N
  have hmul_left : g * f = 1 := by
    rw [hf, mul_sub, mul_one, Finset.sum_mul]
    have hpow : ∑ x ∈ Finset.range N, u ^ x * u = ∑ x ∈ Finset.range N, u ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ (pow_succ u x).symm
    rwa [hpow]
  have hmul_right : f * g = 1 := by
    rw [hf, sub_mul, one_mul, Finset.mul_sum]
    have hpow : ∑ x ∈ Finset.range N, u * u ^ x = ∑ x ∈ Finset.range N, u ^ (x + 1) :=
      Finset.sum_congr rfl fun x _ ↦ (pow_succ' u x).symm
    rwa [hpow]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, DFunLike.congr_fun hmul_left, DFunLike.congr_fun hmul_right⟩

variable (A R) in
/-- An Artin Hasse–Schmidt derivation on `R` over `k` associated to `A : ArtinLocalAlg k k` is an
`A`-algebra automorphism of `A ⊗[k] R` inducing the identity modulo the maximal ideal of `A`. -/
@[ext]
structure ArtinHasseSchmidt where
  /-- Underlying `A`-algebra automorphism of `A ⊗[k] R`. -/
  toAlgEquiv : A.obj.left ⊗[k] R ≃ₐ[A.obj.left] A.obj.left ⊗[k] R
  /-- Augmentation normalization: `toAlgEquiv` preserves `augBaseChange A R`. -/
  augBaseChange_apply' : ∀ z : A.obj.left ⊗[k] R,
    augBaseChange A R (toAlgEquiv z) = augBaseChange A R z

end AugmentationAndCarrier

namespace ArtinHasseSchmidt

section GroupAndSections

variable {k : Type u} [Field k] {A : ArtinLocalAlg k k} {R : Type v} [CommRing R] [Algebra k R]

/-- Coercion of `ArtinHasseSchmidt A R` to functions `A ⊗[k] R → A ⊗[k] R`. -/
instance instCoeFunArtinHasseSchmidt :
    CoeFun (ArtinHasseSchmidt A R) (fun _ ↦ A.obj.left ⊗[k] R → A.obj.left ⊗[k] R) :=
  ⟨fun D ↦ D.toAlgEquiv⟩

/-- Pointwise extensionality for `ArtinHasseSchmidt A R`. -/
@[ext]
theorem ext_apply {D₁ D₂ : ArtinHasseSchmidt A R}
    (h : ∀ z : A.obj.left ⊗[k] R, D₁ z = D₂ z) : D₁ = D₂ :=
  ArtinHasseSchmidt.ext (AlgEquiv.ext h)

/-- `D` preserves `augBaseChange A R`. -/
@[simp, grind =]
theorem augBaseChange_apply (D : ArtinHasseSchmidt A R) (z : A.obj.left ⊗[k] R) :
    augBaseChange A R (D z) = augBaseChange A R z :=
  D.augBaseChange_apply' z

/-- `D` respects addition. -/
@[simp, grind =]
theorem map_add (D : ArtinHasseSchmidt A R) (x y : A.obj.left ⊗[k] R) :
    D (x + y) = D x + D y :=
  D.toAlgEquiv.map_add x y

/-- `D` respects multiplication. -/
@[simp, grind =]
theorem map_mul (D : ArtinHasseSchmidt A R) (x y : A.obj.left ⊗[k] R) :
    D (x * y) = D x * D y :=
  D.toAlgEquiv.map_mul x y

/-- `D` maps `1` to `1`. -/
@[simp, grind =]
theorem map_one (D : ArtinHasseSchmidt A R) : D 1 = 1 :=
  D.toAlgEquiv.map_one

/-- `D` maps `0` to `0`. -/
@[simp, grind =]
theorem map_zero (D : ArtinHasseSchmidt A R) : D 0 = 0 :=
  D.toAlgEquiv.map_zero

/-- `D` is `A.obj.left`-linear. -/
@[grind =]
theorem map_smul (D : ArtinHasseSchmidt A R) (a : A.obj.left) (z : A.obj.left ⊗[k] R) :
    D (a • z) = a • D z :=
  D.toAlgEquiv.toLinearMap.map_smul a z

/-- `D` acts on `a ⊗ₜ r` via `a • D (1 ⊗ₜ r)`. -/
theorem apply_tmul (D : ArtinHasseSchmidt A R) (a : A.obj.left) (r : R) :
    D (a ⊗ₜ[k] r) = a • D ((1 : A.obj.left) ⊗ₜ[k] r) := by
  have h : a ⊗ₜ[k] r = a • ((1 : A.obj.left) ⊗ₜ[k] r) := by simp [Algebra.smul_def]
  rw [h, D.map_smul]

/-- Composition group structure on `ArtinHasseSchmidt A R`. -/
instance instGroupArtinHasseSchmidt : Group (ArtinHasseSchmidt A R) where
  one := ⟨AlgEquiv.refl, fun _ ↦ rfl⟩
  mul D E :=
    { toAlgEquiv := E.toAlgEquiv.trans D.toAlgEquiv
      augBaseChange_apply' := fun z ↦
        (D.augBaseChange_apply (E z)).trans (E.augBaseChange_apply z) }
  inv D :=
    { toAlgEquiv := D.toAlgEquiv.symm
      augBaseChange_apply' := fun z ↦ by
        have h := D.augBaseChange_apply (D.toAlgEquiv.symm z)
        change augBaseChange A R (D.toAlgEquiv (D.toAlgEquiv.symm z)) = _ at h
        rw [AlgEquiv.apply_symm_apply] at h; exact h.symm }
  mul_assoc _ _ _ := by ext z; rfl
  one_mul _ := by ext z; rfl
  mul_one _ := by ext z; rfl
  inv_mul_cancel D := by ext z; exact D.toAlgEquiv.symm_apply_apply z

/-- Evaluation of `1 : ArtinHasseSchmidt A R` is the identity. -/
@[simp, grind =]
theorem one_apply (z : A.obj.left ⊗[k] R) : (1 : ArtinHasseSchmidt A R) z = z := by rfl

/-- Group multiplication in `ArtinHasseSchmidt A R` is composition `(D * E) z = D (E z)`. -/
@[simp, grind =]
theorem mul_apply (D E : ArtinHasseSchmidt A R) (z : A.obj.left ⊗[k] R) :
    (D * E) z = D (E z) := by rfl

/-- Evaluation of `D⁻¹` is `D.toAlgEquiv.symm`. -/
@[simp, grind =]
theorem inv_apply (D : ArtinHasseSchmidt A R) (z : A.obj.left ⊗[k] R) :
    D⁻¹ z = D.toAlgEquiv.symm z := by rfl

/-- Associated `k`-algebra section `R →ₐ[k] A ⊗[k] R` sending `r ↦ D (1 ⊗ₜ r)`. -/
def toSection (D : ArtinHasseSchmidt A R) : R →ₐ[k] A.obj.left ⊗[k] R :=
  (D.toAlgEquiv.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight

/-- Evaluation of `D.toSection r`. -/
@[simp, grind =]
theorem toSection_apply (D : ArtinHasseSchmidt A R) (r : R) :
    D.toSection r = D ((1 : A.obj.left) ⊗ₜ[k] r) := by rfl

/-- `D.toSection` lifts `AlgHom.id k R` along `augBaseChange A R`. -/
@[grind =]
theorem augBaseChange_toSection (D : ArtinHasseSchmidt A R) (r : R) :
    augBaseChange A R (D.toSection r) = r := by
  rw [toSection_apply, D.augBaseChange_apply, augBaseChange_one_tmul]

/-- Composition `(augBaseChange A R).comp D.toSection = AlgHom.id k R`. -/
theorem augBaseChange_comp_toSection (D : ArtinHasseSchmidt A R) :
    (augBaseChange A R).comp D.toSection = AlgHom.id k R :=
  AlgHom.ext D.augBaseChange_toSection

/-- Two elements of `ArtinHasseSchmidt A R` are equal iff their `toSection` maps agree. -/
theorem ext_toSection {D₁ D₂ : ArtinHasseSchmidt A R} (h : D₁.toSection = D₂.toSection) :
    D₁ = D₂ := by
  ext z
  refine TensorProduct.inductionOn z (fun a r ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
  rw [D₁.apply_tmul, D₂.apply_tmul, ← toSection_apply, ← toSection_apply, h]

/-- Over `ArtinLocalAlg.residue k k`, `ArtinHasseSchmidt` is the trivial group. -/
instance instUniqueArtinHasseSchmidtResidue :
    Unique (ArtinHasseSchmidt (ArtinLocalAlg.residue k k) R) where
  default := 1
  uniq D := ext_toSection <| by
    ext r
    have hmax : maximalIdeal (ArtinLocalAlg.residue k k).obj.left = ⊥ := by
      ext a
      rw [← ArtinLocalAlg.augmentation_eq_zero_iff, Ideal.mem_bot]
      have haug : (ArtinLocalAlg.residue k k).augmentation a = a :=
        DFunLike.congr_fun (ArtinLocalAlg.augmentation_residue (Λ := k) (k := k)) a
      exact ⟨fun h0 ↦ haug.symm.trans h0, fun h0 ↦ by rw [h0, _root_.map_zero]⟩
    have hmem := sub_includeRight_augBaseChange_mem_smul_top (D.toSection r)
    rw [D.augBaseChange_toSection, hmax, Submodule.bot_smul, Submodule.mem_bot,
      sub_eq_zero] at hmem
    exact hmem

/-- Construct an element of `ArtinHasseSchmidt A R` from any `k`-algebra homomorphism
`ψ : R →ₐ[k] A ⊗[k] R` lifting `AlgHom.id k R` along `augBaseChange A R`. -/
noncomputable def ofSection (ψ : R →ₐ[k] A.obj.left ⊗[k] R)
    (hψ : (augBaseChange A R).comp ψ = AlgHom.id k R) : ArtinHasseSchmidt A R := by
  let φ : A.obj.left ⊗[k] R →ₐ[A.obj.left] A.obj.left ⊗[k] R :=
    AlgHom.liftEquiv k A.obj.left R (A.obj.left ⊗[k] R) ψ
  have hφ : ∀ z, augBaseChange A R (φ z) = augBaseChange A R z := fun z ↦
    TensorProduct.inductionOn z
      (fun a r ↦ by
        have hr : augBaseChange A R (ψ r) = r := DFunLike.congr_fun hψ r
        have hsmul : augBaseChange A R (a • ψ r) = A.augmentation a • augBaseChange A R (ψ r) :=
          TensorProduct.inductionOn (ψ r)
            (fun b s ↦ by change augBaseChange A R ((a * b) ⊗ₜ[k] s) = _; simp [mul_smul])
            (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
        change augBaseChange A R (a • ψ r) = A.augmentation a • r
        rw [hsmul, hr])
      (fun _ _ hx hy ↦ by simp [hx, hy])
  exact
    { toAlgEquiv := AlgEquiv.ofBijective φ (bijective_of_augBaseChange_comp φ hφ)
      augBaseChange_apply' := hφ }

/-- Evaluation of `ofSection ψ hψ` on a pure tensor `a ⊗ₜ r`. -/
@[simp, grind =]
theorem ofSection_tmul (ψ : R →ₐ[k] A.obj.left ⊗[k] R)
    (hψ : (augBaseChange A R).comp ψ = AlgHom.id k R) (a : A.obj.left) (r : R) :
    ofSection ψ hψ (a ⊗ₜ[k] r) = a • ψ r := by rfl

/-- `toSection` of `ofSection ψ hψ` recovers `ψ`. -/
@[simp, grind =]
theorem toSection_ofSection (ψ : R →ₐ[k] A.obj.left ⊗[k] R)
    (hψ : (augBaseChange A R).comp ψ = AlgHom.id k R) :
    (ofSection ψ hψ).toSection = ψ := by
  ext r; simp [toSection_apply]

/-- `ofSection` of `D.toSection` recovers `D`. -/
@[simp]
theorem ofSection_toSection (D : ArtinHasseSchmidt A R) :
    ofSection D.toSection D.augBaseChange_comp_toSection = D :=
  ext_toSection (toSection_ofSection _ _)

/-- Canonical bijection between `ArtinHasseSchmidt A R` and `k`-algebra homomorphisms
`R →ₐ[k] A ⊗[k] R` lifting `AlgHom.id k R`. -/
noncomputable def sectionEquiv :
    ArtinHasseSchmidt A R ≃
      { ψ : R →ₐ[k] A.obj.left ⊗[k] R // (augBaseChange A R).comp ψ = AlgHom.id k R } where
  toFun D := ⟨D.toSection, D.augBaseChange_comp_toSection⟩
  invFun p := ofSection p.1 p.2
  left_inv D := ofSection_toSection D
  right_inv p := Subtype.ext (toSection_ofSection p.1 p.2)

/-- Coercion of `sectionEquiv D` is `D.toSection`. -/
@[simp, grind =]
theorem sectionEquiv_coe (D : ArtinHasseSchmidt A R) :
    (sectionEquiv D : R →ₐ[k] A.obj.left ⊗[k] R) = D.toSection := by rfl

/-- Inverse `sectionEquiv.symm` constructs `ofSection`. -/
@[simp, grind =]
theorem sectionEquiv_symm_apply
    (p : { ψ : R →ₐ[k] A.obj.left ⊗[k] R // (augBaseChange A R).comp ψ = AlgHom.id k R }) :
    sectionEquiv.symm p = ofSection p.1 p.2 := by rfl

end GroupAndSections

section Functoriality

variable {k : Type u} [Field k] {A'' A' A : ArtinLocalAlg k k}
  {R : Type v} [CommRing R] [Algebra k R]

private noncomputable def mapArtinAux (f : A' ⟶ A) (D : ArtinHasseSchmidt A' R) :
    ArtinHasseSchmidt A R :=
  ofSection ((Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).comp D.toSection)
    (AlgHom.ext fun r ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, augBaseChange_map, augBaseChange_toSection])

private theorem toSection_mapArtinAux (f : A' ⟶ A) (D : ArtinHasseSchmidt A' R) :
    (mapArtinAux f D).toSection =
      (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).comp D.toSection := by
  unfold mapArtinAux; exact toSection_ofSection _ _

private theorem mapArtinAux_intertwine (f : A' ⟶ A) (D : ArtinHasseSchmidt A' R)
    (z : A'.obj.left ⊗[k] R) :
    mapArtinAux f D (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) z) =
      Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) (D z) :=
  TensorProduct.inductionOn z
    (fun a' r ↦ by
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, mapArtinAux, ofSection_tmul,
        AlgHom.comp_apply, toSection_apply]
      rw [D.apply_tmul a' r]
      refine TensorProduct.inductionOn (D ((1 : A'.obj.left) ⊗ₜ[k] r))
        (fun b s ↦ ?_) (fun x y hx hy ↦ ?_)
      · change f.hom.left.hom a' • (f.hom.left.hom b ⊗ₜ[k] s) =
          Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) ((a' * b) ⊗ₜ[k] s)
        simp [Algebra.smul_def, _root_.map_mul]
      · rw [_root_.map_add, smul_add, smul_add, _root_.map_add, hx, hy])
    (fun _ _ hx hy ↦ by simp [hx, hy])

/-- Covariant group homomorphism `ArtinHasseSchmidt A' R →* ArtinHasseSchmidt A R` induced by a
morphism `f : A' ⟶ A` in `ArtinLocalAlg k k`. -/
noncomputable def mapArtinHom (f : A' ⟶ A) :
    ArtinHasseSchmidt A' R →* ArtinHasseSchmidt A R where
  toFun := mapArtinAux f
  map_one' := ext_toSection <| by ext r; simp [mapArtinAux]
  map_mul' D E := ext_toSection <| by
    ext r
    change (mapArtinAux f (D * E)).toSection r = (mapArtinAux f D * mapArtinAux f E).toSection r
    have h1 : (mapArtinAux f (D * E)).toSection r =
        Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)
          (D (E ((1 : A'.obj.left) ⊗ₜ[k] r))) := by
      rw [toSection_mapArtinAux, AlgHom.comp_apply, toSection_apply, mul_apply]
    have h2 : (mapArtinAux f D * mapArtinAux f E).toSection r =
        mapArtinAux f D
          (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)
            (E ((1 : A'.obj.left) ⊗ₜ[k] r))) := by
      rw [toSection_apply, mul_apply, ← toSection_apply, toSection_mapArtinAux,
        AlgHom.comp_apply, toSection_apply]
    rw [h1, h2, mapArtinAux_intertwine]

/-- `mapArtinHom f D` intertwines `f ⊗ id_R` with `D`. -/
@[simp, grind =]
theorem mapArtinHom_map (f : A' ⟶ A) (D : ArtinHasseSchmidt A' R) (z : A'.obj.left ⊗[k] R) :
    mapArtinHom f D (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) z) =
      Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) (D z) :=
  mapArtinAux_intertwine f D z

/-- Action of `mapArtinHom f D` on sections:
`(mapArtinHom f D).toSection = (f ⊗ id_R) ∘ D.toSection`. -/
@[simp, grind =]
theorem toSection_mapArtinHom (f : A' ⟶ A) (D : ArtinHasseSchmidt A' R) :
    (mapArtinHom f D).toSection =
      (Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).comp D.toSection :=
  toSection_mapArtinAux f D

/-- `mapArtinHom` sends `𝟙 A` to `MonoidHom.id`. -/
@[simp]
theorem mapArtinHom_id :
    mapArtinHom (𝟙 A) = MonoidHom.id (ArtinHasseSchmidt A R) := by
  ext D z
  have hz : Algebra.TensorProduct.map (𝟙 A : A ⟶ A).hom.left.hom (AlgHom.id k R) z = z := by
    have hid : (𝟙 A : A ⟶ A).hom.left.hom = AlgHom.id k A.obj.left := rfl
    rw [hid, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  simpa [hz] using mapArtinHom_map (𝟙 A) D z

/-- `mapArtinHom` respects categorical composition `g ≫ f` in `ArtinLocalAlg k k`. -/
@[simp]
theorem mapArtinHom_comp (g : A'' ⟶ A') (f : A' ⟶ A) :
    mapArtinHom (R := R) (g ≫ f) = (mapArtinHom f).comp (mapArtinHom g) := by
  ext1 D
  apply ext_toSection
  ext r
  have hcomp : (g ≫ f).hom.left.hom = f.hom.left.hom.comp g.hom.left.hom := rfl
  simp only [MonoidHom.comp_apply, toSection_mapArtinHom, AlgHom.comp_apply]
  refine TensorProduct.inductionOn (D.toSection r) (fun a s ↦ ?_)
    (fun x y hx hy ↦ by rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy])
  rw [hcomp]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply]

end Functoriality

end ArtinHasseSchmidt

section TruncatedPolyBridge

variable (k : Type u) [Field k] (m : ℕ) (R : Type v) [CommRing R] [Algebra k R]

/-- The truncated polynomial algebra `k[X]/(X^(m+1))`, augmented by `X ↦ 0`, as an object of
`ArtinLocalAlg k k`. -/
@[expose] noncomputable def truncPolyArtin : ArtinLocalAlg k k :=
  ArtinLocalAlg.mk' (AdjoinRoot ((X : k[X]) ^ (m + 1)))
    (AdjoinRoot.truncEvalZero (m + 1))
    (AdjoinRoot.truncEvalZero_surjective (m + 1))

/-- Augmentation of `truncPolyArtin k m` is `AdjoinRoot.truncEvalZero (m + 1)`. -/
theorem augmentation_truncPolyArtin :
    (truncPolyArtin k m).augmentation = AdjoinRoot.truncEvalZero (m + 1) :=
  ArtinLocalAlg.augmentation_mk' _ _ _

private noncomputable def truncCarrierEquiv :
    (truncPolyArtin k m).obj.left ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ (m + 1)) :=
  AlgEquiv.refl

private theorem augmentation_truncPolyArtin_apply (u : (truncPolyArtin k m).obj.left) :
    (truncPolyArtin k m).augmentation u =
      AdjoinRoot.truncEvalZero (m + 1) (truncCarrierEquiv k m u) :=
  DFunLike.congr_fun (augmentation_truncPolyArtin k m) u

private def polyEvalAlgHom {B : Type*} [CommRing B] [Algebra k B] (ψ : R →ₐ[k] B) (x : B) :
    R[X] →ₐ[k] B where
  __ := Polynomial.eval₂RingHom ψ.toRingHom x
  commutes' c := by
    change Polynomial.eval₂ ψ.toRingHom x (algebraMap k R[X] c) = algebraMap k B c
    rw [IsScalarTower.algebraMap_apply k R R[X], Polynomial.algebraMap_eq, Polynomial.eval₂_C]
    exact ψ.commutes c

private theorem adjoinRoot_algHom_ext {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}
    {f g : AdjoinRoot ((X : R[X]) ^ n) →ₐ[k] B}
    (hof : ∀ r : R,
      f (AdjoinRoot.of ((X : R[X]) ^ n) r) = g (AdjoinRoot.of ((X : R[X]) ^ n) r))
    (hroot : f (AdjoinRoot.root ((X : R[X]) ^ n)) = g (AdjoinRoot.root ((X : R[X]) ^ n))) :
    f = g := by
  apply AlgHom.ext
  intro u
  induction u using AdjoinRoot.induction_on with | ih p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial d r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        AdjoinRoot.mk_X, map_mul, map_pow, map_mul, map_pow, hof r, hroot]

private noncomputable def adjoinTensorToAdjoin :
    AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
  Algebra.TensorProduct.lift
    (AdjoinRoot.truncMapAlgHom (m + 1) (Algebra.ofId k R))
    (IsScalarTower.toAlgHom k R (AdjoinRoot ((X : R[X]) ^ (m + 1))))
    (fun _ _ ↦ Commute.all _ _)

private noncomputable def adjoinToAdjoinTensor :
    AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[k] AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R :=
  Ideal.Quotient.liftₐ (Ideal.span {(X : R[X]) ^ (m + 1)})
    (polyEvalAlgHom k R
      (Algebra.TensorProduct.includeRight :
        R →ₐ[k] AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R)
      (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ⊗ₜ[k] (1 : R)))
    fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change Polynomial.eval₂
        (Algebra.TensorProduct.includeRight :
          R →ₐ[k] AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R).toRingHom
        (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ⊗ₜ[k] (1 : R))
        ((X : R[X]) ^ (m + 1) * q) = 0
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Algebra.TensorProduct.tmul_pow,
        AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)), one_pow,
        TensorProduct.zero_tmul, zero_mul]

private theorem adjoinToAdjoinTensor_of (r : R) :
    adjoinToAdjoinTensor k m R (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) r) =
      (1 : AdjoinRoot ((X : k[X]) ^ (m + 1))) ⊗ₜ[k] r := by
  rw [← AdjoinRoot.mk_C]; exact Polynomial.eval₂_C _ _

private theorem adjoinToAdjoinTensor_root :
    adjoinToAdjoinTensor k m R (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
      AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ⊗ₜ[k] (1 : R) := by
  rw [← AdjoinRoot.mk_X]; exact Polynomial.eval₂_X _ _

private noncomputable def adjoinTensorEquiv :
    AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R ≃ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
  AlgEquiv.ofAlgHom (adjoinTensorToAdjoin k m R) (adjoinToAdjoinTensor k m R)
    (adjoinRoot_algHom_ext k R
      (fun r ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, adjoinToAdjoinTensor_of, adjoinTensorToAdjoin,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul, IsScalarTower.toAlgHom_apply,
          AdjoinRoot.algebraMap_eq])
      (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, adjoinToAdjoinTensor_root, adjoinTensorToAdjoin,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one, AdjoinRoot.truncMapAlgHom_root]))
    (Algebra.TensorProduct.ext
      (AdjoinRoot.algHom_ext (R := k) (by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
          Algebra.TensorProduct.includeLeft_apply, adjoinTensorToAdjoin,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one, AdjoinRoot.truncMapAlgHom_root,
          adjoinToAdjoinTensor_root]))
      (AlgHom.ext fun r ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          AlgHom.restrictScalars_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply,
          AlgHom.comp_apply, adjoinTensorToAdjoin, Algebra.TensorProduct.lift_tmul, map_one,
          one_mul, IsScalarTower.toAlgHom_apply, AdjoinRoot.algebraMap_eq,
          adjoinToAdjoinTensor_of]))

private theorem adjoinTensorEquiv_apply (z : AdjoinRoot ((X : k[X]) ^ (m + 1)) ⊗[k] R) :
    adjoinTensorEquiv k m R z = adjoinTensorToAdjoin k m R z := rfl

private theorem adjoinTensorEquiv_symm_apply (w : AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    (adjoinTensorEquiv k m R).symm w = adjoinToAdjoinTensor k m R w := rfl

private theorem algTensorCongr_tmul {A₁ A₂ B₁ B₂ : Type*} [CommSemiring A₁] [CommSemiring A₂]
    [CommSemiring B₁] [CommSemiring B₂] [Algebra k A₁] [Algebra k A₂] [Algebra k B₁] [Algebra k B₂]
    (e₁ : A₁ ≃ₐ[k] A₂) (e₂ : B₁ ≃ₐ[k] B₂) (a : A₁) (b : B₁) :
    Algebra.TensorProduct.congr e₁ e₂ (a ⊗ₜ[k] b) = e₁ a ⊗ₜ[k] e₂ b := rfl

/-- Canonical `k`-algebra isomorphism `(k[X]/(X^(m+1))) ⊗[k] R ≃ₐ[k] R[X]/(X^(m+1))`. -/
noncomputable def truncTensorEquiv :
    (truncPolyArtin k m).obj.left ⊗[k] R ≃ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
  (Algebra.TensorProduct.congr (truncCarrierEquiv k m) AlgEquiv.refl).trans
    (adjoinTensorEquiv k m R)

variable {k m R}

private theorem truncCongr_tmul (u : (truncPolyArtin k m).obj.left) (r : R) :
    Algebra.TensorProduct.congr (truncCarrierEquiv k m) (AlgEquiv.refl (A₁ := R)) (u ⊗ₜ[k] r) =
      truncCarrierEquiv k m u ⊗ₜ[k] r := rfl

private theorem truncCongr_symm_tmul (v : AdjoinRoot ((X : k[X]) ^ (m + 1))) (r : R) :
    (Algebra.TensorProduct.congr (truncCarrierEquiv k m) (AlgEquiv.refl (A₁ := R))).symm
      (v ⊗ₜ[k] r) = (truncCarrierEquiv k m).symm v ⊗ₜ[k] r := rfl

private theorem root_pow_tmul_carrier (i : ℕ) (r : R) :
    ((AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ i) ⊗ₜ[k] r :
      (truncPolyArtin k m).obj.left ⊗[k] R) =
    (truncCarrierEquiv k m).symm (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ i) ⊗ₜ[k] r :=
  rfl

/-- `truncTensorEquiv` maps `(root ^ i) ⊗ₜ r` to `algebraMap R _ r * root ^ i`. -/
@[simp, grind =]
theorem truncTensorEquiv_root_pow_tmul (i : ℕ) (r : R) :
    truncTensorEquiv k m R ((AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ i) ⊗ₜ[k] r) =
      algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) r *
        AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ i := by
  rw [root_pow_tmul_carrier, truncTensorEquiv, AlgEquiv.trans_apply, truncCongr_tmul,
    AlgEquiv.apply_symm_apply, adjoinTensorEquiv_apply, adjoinTensorToAdjoin,
    Algebra.TensorProduct.lift_tmul, map_pow, AdjoinRoot.truncMapAlgHom_root,
    IsScalarTower.toAlgHom_apply, mul_comm]

/-- `truncTensorEquiv` maps `1 ⊗ₜ r` to `algebraMap R _ r`. -/
@[simp, grind =]
theorem truncTensorEquiv_one_tmul (r : R) :
    truncTensorEquiv k m R ((1 : (truncPolyArtin k m).obj.left) ⊗ₜ[k] r) =
      algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) r := by
  rw [truncTensorEquiv, AlgEquiv.trans_apply, truncCongr_tmul, map_one,
    adjoinTensorEquiv_apply, adjoinTensorToAdjoin, Algebra.TensorProduct.lift_tmul, map_one,
    one_mul, IsScalarTower.toAlgHom_apply]

/-- `truncTensorEquiv.symm` maps `AdjoinRoot.of _ r` to `1 ⊗ₜ r`. -/
@[simp, grind =]
theorem truncTensorEquiv_symm_of (r : R) :
    (truncTensorEquiv k m R).symm (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) r) =
      (1 : (truncPolyArtin k m).obj.left) ⊗ₜ[k] r := by
  rw [truncTensorEquiv, AlgEquiv.symm_trans_apply, adjoinTensorEquiv_symm_apply,
    adjoinToAdjoinTensor_of, truncCongr_symm_tmul, map_one]

/-- `truncTensorEquiv.symm` maps `AdjoinRoot.root _` to `root ⊗ₜ 1`. -/
@[simp, grind =]
theorem truncTensorEquiv_symm_root :
    (truncTensorEquiv k m R).symm (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
      AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ⊗ₜ[k] (1 : R) := by
  have h : (truncTensorEquiv k m R).symm (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
      (truncCarrierEquiv k m).symm (AdjoinRoot.root ((X : k[X]) ^ (m + 1))) ⊗ₜ[k] (1 : R) := by
    rw [truncTensorEquiv, AlgEquiv.symm_trans_apply, adjoinTensorEquiv_symm_apply,
      adjoinToAdjoinTensor_root, truncCongr_symm_tmul]
  exact h

/-- `truncTensorEquiv` intertwines `augBaseChange (truncPolyArtin k m) R` and
`AdjoinRoot.truncEvalZero (m + 1)`. -/
@[grind =]
theorem truncEvalZero_truncTensorEquiv (z : (truncPolyArtin k m).obj.left ⊗[k] R) :
    AdjoinRoot.truncEvalZero (m + 1) (truncTensorEquiv k m R z) =
      augBaseChange (truncPolyArtin k m) R z :=
  TensorProduct.inductionOn z
    (fun u r ↦ by
      rw [truncTensorEquiv, AlgEquiv.trans_apply, truncCongr_tmul,
        adjoinTensorEquiv_apply, adjoinTensorToAdjoin, Algebra.TensorProduct.lift_tmul,
        _root_.map_mul, IsScalarTower.toAlgHom_apply, (AdjoinRoot.truncEvalZero (m + 1)).commutes r,
        Algebra.algebraMap_self_apply, AdjoinRoot.truncEvalZero_apply,
        AdjoinRoot.truncCoeff_truncMapAlgHom, Algebra.ofId_apply, augBaseChange_tmul,
        augmentation_truncPolyArtin_apply, AdjoinRoot.truncEvalZero_apply, Algebra.smul_def])
    (fun _ _ hx hy ↦ by rw [_root_.map_add, _root_.map_add, _root_.map_add, hx, hy])

namespace ArtinHasseSchmidt

private theorem truncCoeff_zero_equivAux (D : ArtinHasseSchmidt (truncPolyArtin k m) R) (r : R) :
    AdjoinRoot.truncCoeff (m + 1) 0 (truncTensorEquiv k m R (D.toSection r)) = r := by
  rw [← AdjoinRoot.truncEvalZero_apply, truncEvalZero_truncTensorEquiv, D.augBaseChange_toSection]

private noncomputable def toHasseSchmidtGroupAux (D : ArtinHasseSchmidt (truncPolyArtin k m) R) :
    HasseSchmidtGroup k m R :=
  HasseSchmidtGroup.ofTruncAlgHom ((truncTensorEquiv k m R).toAlgHom.comp D.toSection)
    (truncCoeff_zero_equivAux D)

private theorem toTruncAlgHom_toHasseSchmidtGroupAux
    (D : ArtinHasseSchmidt (truncPolyArtin k m) R) (r : R) :
    (toHasseSchmidtGroupAux D).toTruncAlgHom r = truncTensorEquiv k m R (D.toSection r) :=
  DFunLike.congr_fun (HasseSchmidtGroup.toTruncAlgHom_ofTruncAlgHom _ _) r

private theorem truncTensorEquiv_intertwine (D : ArtinHasseSchmidt (truncPolyArtin k m) R) :
    (toHasseSchmidtGroupAux D).toTruncEnd.comp (truncTensorEquiv k m R).toAlgHom =
      (truncTensorEquiv k m R).toAlgHom.comp (D.toAlgEquiv.toAlgHom.restrictScalars k) := by
  have hmap : (toHasseSchmidtGroupAux D).toTruncEnd.comp
      (AdjoinRoot.truncMapAlgHom (m + 1) (Algebra.ofId k R)) =
      AdjoinRoot.truncMapAlgHom (m + 1) (Algebra.ofId k R) :=
    AdjoinRoot.algHom_ext (R := k) (by
      rw [AlgHom.comp_apply, AdjoinRoot.truncMapAlgHom_root, HasseSchmidtGroup.toTruncEnd_root])
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext; intro u
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, AlgHom.restrictScalars_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom]
    change (toHasseSchmidtGroupAux D).toTruncEnd (truncTensorEquiv k m R (u ⊗ₜ[k] (1 : R))) =
      truncTensorEquiv k m R (D (u ⊗ₜ[k] (1 : R)))
    have h1 : (1 : (truncPolyArtin k m).obj.left) ⊗ₜ[k] (1 : R) = 1 := rfl
    have hfix : D (u ⊗ₜ[k] (1 : R)) = u ⊗ₜ[k] (1 : R) := by
      rw [D.apply_tmul, h1, D.map_one, ← h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hu : truncTensorEquiv k m R (u ⊗ₜ[k] (1 : R)) =
        AdjoinRoot.truncMapAlgHom (m + 1) (Algebra.ofId k R) (truncCarrierEquiv k m u) := by
      rw [truncTensorEquiv, AlgEquiv.trans_apply, truncCongr_tmul,
        adjoinTensorEquiv_apply, adjoinTensorToAdjoin, Algebra.TensorProduct.lift_tmul,
        _root_.map_one, mul_one]
    rw [hfix, hu]
    exact DFunLike.congr_fun hmap (truncCarrierEquiv k m u)
  · ext r
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_toAlgHom, truncTensorEquiv_one_tmul, HasseSchmidtGroup.toTruncEnd_algebraMap,
      toTruncAlgHom_toHasseSchmidtGroupAux, toSection_apply]

private theorem inv_equivAux (F : HasseSchmidtGroup k m R) :
    (augBaseChange (truncPolyArtin k m) R).comp
      ((truncTensorEquiv k m R).symm.toAlgHom.comp F.toTruncAlgHom) = AlgHom.id k R :=
  AlgHom.ext fun r ↦ by
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
    rw [← truncEvalZero_truncTensorEquiv, AlgEquiv.apply_symm_apply,
      F.truncEvalZero_toTruncAlgHom]

/-- Canonical group isomorphism
`ArtinHasseSchmidt (truncPolyArtin k m) R ≃* HasseSchmidtGroup k m R`. -/
noncomputable def equivHasseSchmidtGroup :
    ArtinHasseSchmidt (truncPolyArtin k m) R ≃* HasseSchmidtGroup k m R where
  toFun := toHasseSchmidtGroupAux
  invFun F := ofSection ((truncTensorEquiv k m R).symm.toAlgHom.comp F.toTruncAlgHom)
    (inv_equivAux F)
  left_inv D := ext_toSection <| by
    ext r
    rw [toSection_ofSection, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      toTruncAlgHom_toHasseSchmidtGroupAux, AlgEquiv.symm_apply_apply]
  right_inv F := HasseSchmidtGroup.toTruncAlgHom_injective <| by
    ext r
    rw [toTruncAlgHom_toHasseSchmidtGroupAux, toSection_ofSection, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  map_mul' D E := HasseSchmidtGroup.toTruncAlgHom_injective <| by
    ext r
    rw [toTruncAlgHom_toHasseSchmidtGroupAux, HasseSchmidtGroup.toTruncAlgHom_mul,
      AlgHom.comp_apply, toTruncAlgHom_toHasseSchmidtGroupAux, toSection_apply, mul_apply,
      toSection_apply]
    have hint := DFunLike.congr_fun (truncTensorEquiv_intertwine D)
      (E ((1 : (truncPolyArtin k m).obj.left) ⊗ₜ[k] r))
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgHom.restrictScalars_apply] at hint
    exact hint.symm

private theorem sum_root_pow_tmul_carrier (F : HasseSchmidtGroup k m R) (r : R) :
    (∑ i : Fin (m + 1),
      (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ (i : ℕ)) ⊗ₜ[k] (F i r) :
        (truncPolyArtin k m).obj.left ⊗[k] R) =
    ∑ i : Fin (m + 1),
      (truncCarrierEquiv k m).symm
        (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ (i : ℕ)) ⊗ₜ[k] (F i r) :=
  rfl

/-- `equivHasseSchmidtGroup.symm F` has section sending `r` to `∑ i, (root ^ i) ⊗ₜ F i r`. -/
theorem toSection_equivHasseSchmidtGroup_symm (F : HasseSchmidtGroup k m R) (r : R) :
    (equivHasseSchmidtGroup.symm F : ArtinHasseSchmidt (truncPolyArtin k m) R).toSection r =
      ∑ i : Fin (m + 1),
        (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ (i : ℕ)) ⊗ₜ[k] (F i r) := by
  have hsec : (equivHasseSchmidtGroup.symm F :
      ArtinHasseSchmidt (truncPolyArtin k m) R).toSection =
      (truncTensorEquiv k m R).symm.toAlgHom.comp F.toTruncAlgHom :=
    toSection_ofSection ((truncTensorEquiv k m R).symm.toAlgHom.comp F.toTruncAlgHom)
      (inv_equivAux F)
  have heq : (equivHasseSchmidtGroup.symm F :
      ArtinHasseSchmidt (truncPolyArtin k m) R).toSection r =
      (truncTensorEquiv k m R).symm (F.toTruncAlgHom r) :=
    DFunLike.congr_fun hsec r
  refine (heq.trans ?_).trans (sum_root_pow_tmul_carrier F r).symm
  apply (truncTensorEquiv k m R).injective
  rw [AlgEquiv.apply_symm_apply, _root_.map_sum, F.toTruncAlgHom_def,
    HasseSchmidtDeriv.toTruncAlgHom_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← root_pow_tmul_carrier, truncTensorEquiv_root_pow_tmul, AdjoinRoot.algebraMap_eq]

variable (k) in
open DualNumber TrivSqZeroExt in
private noncomputable def dualNumbersAdjoinEquiv :
    k[ε] ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ 2) :=
  AlgEquiv.ofAlgHom
    (DualNumber.lift ⟨(Algebra.ofId k (AdjoinRoot ((X : k[X]) ^ 2)),
        AdjoinRoot.root ((X : k[X]) ^ 2)),
      by simpa [pow_two] using AdjoinRoot.root_pow_eq_zero_of_le (R := k) (le_refl 2),
      fun _ ↦ Commute.all _ _⟩)
    (AdjoinRoot.liftAlgHom ((X : k[X]) ^ 2) (Algebra.ofId k k[ε]) (ε : k[ε])
      (by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, DualNumber.eps_pow_two]))
    (AdjoinRoot.algHom_ext (R := k) (by simp))
    (DualNumber.algHom_ext (by simp))

variable (k) in
open DualNumber TrivSqZeroExt in
private def dualCarrierEquiv :
    (ArtinLocalAlg.dualNumbers k k).obj.left ≃ₐ[k] k[ε] :=
  AlgEquiv.refl

variable (k) in
open DualNumber TrivSqZeroExt in
private theorem augmentation_dualNumbers_apply
    (u : (ArtinLocalAlg.dualNumbers k k).obj.left) :
    (ArtinLocalAlg.dualNumbers k k).augmentation u = fstHom k k k (dualCarrierEquiv k u) :=
  DFunLike.congr_fun (ArtinLocalAlg.augmentation_dualNumbers (Λ := k) (k := k)) u

open DualNumber TrivSqZeroExt in
/-- Canonical additive isomorphism between `ArtinHasseSchmidt (dualNumbers k k) R` and
`Derivation k R R`. -/
noncomputable def dualNumbersEquivDerivation :
    Additive (ArtinHasseSchmidt (ArtinLocalAlg.dualNumbers k k) R) ≃+ Derivation k R R := by
  let φ₁ : (ArtinLocalAlg.dualNumbers k k).obj.left →ₐ[k] (truncPolyArtin k 1).obj.left :=
    (truncCarrierEquiv k 1).symm.toAlgHom.comp
      ((dualNumbersAdjoinEquiv k).toAlgHom.comp (dualCarrierEquiv k).toAlgHom)
  let φ₂ : (truncPolyArtin k 1).obj.left →ₐ[k] (ArtinLocalAlg.dualNumbers k k).obj.left :=
    (dualCarrierEquiv k).symm.toAlgHom.comp
      ((dualNumbersAdjoinEquiv k).symm.toAlgHom.comp (truncCarrierEquiv k 1).toAlgHom)
  have haug₁ : (AdjoinRoot.truncEvalZero 2).comp (dualNumbersAdjoinEquiv k).toAlgHom =
      fstHom k k k := DualNumber.algHom_ext (by simp [dualNumbersAdjoinEquiv])
  have haug₂ : (fstHom k k k).comp (dualNumbersAdjoinEquiv k).symm.toAlgHom =
      AdjoinRoot.truncEvalZero 2 :=
    AdjoinRoot.algHom_ext (R := k) (by simp [dualNumbersAdjoinEquiv])
  let e : ArtinLocalAlg.dualNumbers k k ≅ truncPolyArtin k 1 :=
    { hom := ArtinLocalAlg.homMk' φ₁ (AlgHom.ext fun u ↦ by
        rw [AlgHom.comp_apply, augmentation_truncPolyArtin_apply, augmentation_dualNumbers_apply]
        dsimp only [φ₁]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
          AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        exact DFunLike.congr_fun haug₁ (dualCarrierEquiv k u))
      inv := ArtinLocalAlg.homMk' φ₂ (AlgHom.ext fun u ↦ by
        rw [AlgHom.comp_apply, augmentation_dualNumbers_apply, augmentation_truncPolyArtin_apply]
        dsimp only [φ₂]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
          AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
        exact DFunLike.congr_fun haug₂ (truncCarrierEquiv k 1 u))
      hom_inv_id := ArtinLocalAlg.hom_ext <| AlgHom.ext fun u ↦ by
        let idDual : ArtinLocalAlg.dualNumbers k k ⟶ ArtinLocalAlg.dualNumbers k k :=
          𝟙 (ArtinLocalAlg.dualNumbers k k)
        have hid : idDual.hom.left.hom u = u := rfl
        rw [ArtinLocalAlg.comp_hom_left_hom_apply, ArtinLocalAlg.homMk'_hom_left_hom,
          ArtinLocalAlg.homMk'_hom_left_hom, hid]
        dsimp only [φ₁, φ₂]
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
          AlgEquiv.symm_apply_apply]
      inv_hom_id := ArtinLocalAlg.hom_ext <| AlgHom.ext fun u ↦ by
        let idTrunc : truncPolyArtin k 1 ⟶ truncPolyArtin k 1 := 𝟙 (truncPolyArtin k 1)
        have hid : idTrunc.hom.left.hom u = u := rfl
        rw [ArtinLocalAlg.comp_hom_left_hom_apply, ArtinLocalAlg.homMk'_hom_left_hom,
          ArtinLocalAlg.homMk'_hom_left_hom, hid]
        dsimp only [φ₁, φ₂]
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
          AlgEquiv.symm_apply_apply] }
  let mulIso : ArtinHasseSchmidt (ArtinLocalAlg.dualNumbers k k) R ≃*
      ArtinHasseSchmidt (truncPolyArtin k 1) R :=
    { toFun := mapArtinHom e.hom
      invFun := mapArtinHom e.inv
      left_inv := fun D ↦ by
        rw [← MonoidHom.comp_apply, ← mapArtinHom_comp, e.hom_inv_id, mapArtinHom_id,
          MonoidHom.id_apply]
      right_inv := fun D ↦ by
        rw [← MonoidHom.comp_apply, ← mapArtinHom_comp, e.inv_hom_id, mapArtinHom_id,
          MonoidHom.id_apply]
      map_mul' := (mapArtinHom e.hom).map_mul }
  exact (MulEquiv.toAdditive (mulIso.trans equivHasseSchmidtGroup)).trans
    HasseSchmidtGroup.equivDerivation

end ArtinHasseSchmidt

end TruncatedPolyBridge

namespace ArtinHasseSchmidt

section LocalizationAndSmoothLifting

variable {k : Type u} [Field k] (A : ArtinLocalAlg k k)
  {R : Type v} [CommRing R] [Algebra k R]
  {R_S : Type w} [CommRing R_S] [Algebra k R_S] [Algebra R R_S] [IsScalarTower k R R_S]

omit [Algebra k R] [IsScalarTower k R R_S] in
private theorem localization_algHom_ext {B : Type*} [CommRing B] [Algebra k B]
    (S : Submonoid R) [IsLocalization S R_S] {f g : R_S →ₐ[k] B}
    (h : ∀ r : R, f (algebraMap R R_S r) = g (algebraMap R R_S r)) : f = g := by
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext S ?_
  ext r; exact h r

private noncomputable def localizeSectionAlgHom (S : Submonoid R) [IsLocalization S R_S]
    (D : ArtinHasseSchmidt A R) : R_S →ₐ[k] A.obj.left ⊗[k] R_S := by
  let ι : R →ₐ[k] R_S := IsScalarTower.toAlgHom k R R_S
  let φ : R →ₐ[k] A.obj.left ⊗[k] R_S :=
    (Algebra.TensorProduct.map (AlgHom.id k A.obj.left) ι).comp D.toSection
  have hunit : ∀ s : S, IsUnit (φ.toRingHom s) := fun s ↦ by
    have haug : augBaseChange A R_S (φ s) = algebraMap R R_S s := by simp [φ, ι]
    let u₀ : A.obj.left ⊗[k] R_S := (1 : A.obj.left) ⊗ₜ[k] algebraMap R R_S s
    have hu₀ : IsUnit u₀ :=
      (IsLocalization.map_units R_S s).map
        (Algebra.TensorProduct.includeRight : R_S →ₐ[k] A.obj.left ⊗[k] R_S).toRingHom
    have hnil : IsNilpotent (φ s - u₀) :=
      isNilpotent_of_mem_maximalIdeal_smul_top
        (mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero (by simp [u₀, haug]))
    have hsum := hnil.isUnit_add_left_of_commute hu₀ (Commute.all _ _)
    rwa [add_sub_cancel] at hsum
  exact
    { __ := IsLocalization.lift (M := S) (S := R_S) (g := φ.toRingHom) hunit
      commutes' := fun c ↦ by
        change IsLocalization.lift hunit (algebraMap k R_S c) =
          algebraMap k (A.obj.left ⊗[k] R_S) c
        rw [IsScalarTower.algebraMap_apply k R R_S c, IsLocalization.lift_eq]
        exact φ.commutes c }

private theorem localizeSectionAlgHom_algebraMap (S : Submonoid R) [IsLocalization S R_S]
    (D : ArtinHasseSchmidt A R) (r : R) :
    localizeSectionAlgHom (R_S := R_S) A S D (algebraMap R R_S r) =
      Algebra.TensorProduct.map (AlgHom.id k A.obj.left)
        (IsScalarTower.toAlgHom k R R_S) (D.toSection r) :=
  IsLocalization.lift_eq _ r

private theorem augBaseChange_comp_localizeSectionAlgHom (S : Submonoid R) [IsLocalization S R_S]
    (D : ArtinHasseSchmidt A R) :
    (augBaseChange A R_S).comp (localizeSectionAlgHom (R_S := R_S) A S D) = AlgHom.id k R_S :=
  localization_algHom_ext S fun r ↦ by simp [localizeSectionAlgHom_algebraMap]

/-- Canonical localization group homomorphism
`ArtinHasseSchmidt A R →* ArtinHasseSchmidt A R_S` for `[IsLocalization S R_S]`. -/
noncomputable def localizationHom (S : Submonoid R) [IsLocalization S R_S] :
    ArtinHasseSchmidt A R →* ArtinHasseSchmidt A R_S where
  toFun D := ofSection (localizeSectionAlgHom (R_S := R_S) A S D)
    (augBaseChange_comp_localizeSectionAlgHom A S D)
  map_one' := ext_toSection <| localization_algHom_ext S fun r ↦ by
    simp [localizeSectionAlgHom_algebraMap]
  map_mul' D E := ext_toSection <| by
    set locD := ofSection (localizeSectionAlgHom (R_S := R_S) A S D)
      (augBaseChange_comp_localizeSectionAlgHom A S D)
    set locE := ofSection (localizeSectionAlgHom (R_S := R_S) A S E)
      (augBaseChange_comp_localizeSectionAlgHom A S E)
    set ι : R →ₐ[k] R_S := IsScalarTower.toAlgHom k R R_S
    have hintertwine : ∀ z : A.obj.left ⊗[k] R,
        locD (Algebra.TensorProduct.map (AlgHom.id k A.obj.left) ι z) =
          Algebra.TensorProduct.map (AlgHom.id k A.obj.left) ι (D z) := fun z ↦
      TensorProduct.inductionOn z
        (fun a r ↦ by
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, locD, ofSection_tmul, ι,
            IsScalarTower.toAlgHom_apply, localizeSectionAlgHom_algebraMap, toSection_apply]
          rw [D.apply_tmul a r]
          refine TensorProduct.inductionOn (D ((1 : A.obj.left) ⊗ₜ[k] r))
            (fun b s ↦ ?_) (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
          change a • (b ⊗ₜ[k] ι s) =
            Algebra.TensorProduct.map (AlgHom.id k A.obj.left) ι ((a * b) ⊗ₜ[k] s)
          simp [Algebra.smul_def])
        (fun _ _ hx hy ↦ by simp [hx, hy])
    refine localization_algHom_ext S fun r ↦ ?_
    change (ofSection _ _).toSection (algebraMap R R_S r) = (locD * locE).toSection _
    simp only [toSection_ofSection, localizeSectionAlgHom_algebraMap, toSection_apply, mul_apply]
    have hE : locE ((1 : A.obj.left) ⊗ₜ[k] algebraMap R R_S r) =
        Algebra.TensorProduct.map (AlgHom.id k A.obj.left) ι (E.toSection r) := by
      simpa [locE, ι] using localizeSectionAlgHom_algebraMap (R_S := R_S) A S E r
    rw [← hintertwine (E ((1 : A.obj.left) ⊗ₜ[k] r)), ← E.toSection_apply, ← hE]

/-- Compatibility of `localizationHom A S D` with `algebraMap R R_S`. -/
@[grind =]
theorem toSection_localizationHom_algebraMap (S : Submonoid R) [IsLocalization S R_S]
    (D : ArtinHasseSchmidt A R) (r : R) :
    (localizationHom (R_S := R_S) A S D).toSection (algebraMap R R_S r) =
      Algebra.TensorProduct.map (AlgHom.id k A.obj.left)
        (IsScalarTower.toAlgHom k R R_S) (D.toSection r) := by
  simpa [localizationHom] using localizeSectionAlgHom_algebraMap (R_S := R_S) A S D r

variable {A}

/-- On a formally smooth `k`-algebra `T`, every `D : ArtinHasseSchmidt A T` lifts along any
surjective morphism `f : A' ⟶ A` in `ArtinLocalAlg k k`. -/
theorem exists_lift_of_surjective_of_formallySmooth {A' : ArtinLocalAlg k k}
    {T : Type v} [CommRing T] [Algebra k T] [FormallySmooth k T]
    (f : A' ⟶ A) (hf : Function.Surjective f.hom.left.hom) (D : ArtinHasseSchmidt A T) :
    ∃ E : ArtinHasseSchmidt A' T, mapArtinHom f E = D := by
  let q : A'.obj.left ⊗[k] T →ₐ[k] A.obj.left ⊗[k] T :=
    Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k T)
  have hq_surj : Function.Surjective q :=
    Algebra.TensorProduct.map_surjective f.hom.left.hom (AlgHom.id k T) hf Function.surjective_id
  have hq_nil : IsNilpotent (RingHom.ker (q : (A'.obj.left ⊗[k] T) →+* (A.obj.left ⊗[k] T))) := by
    obtain ⟨N, hN⟩ := ArtinLocalAlg.isNilpotent_ker_hom f
    refine ⟨N, ?_⟩
    have hker : RingHom.ker (q : (A'.obj.left ⊗[k] T) →+* (A.obj.left ⊗[k] T)) =
        (RingHom.ker f.hom.left.hom).map
          (Algebra.TensorProduct.includeLeft : A'.obj.left →ₐ[k] A'.obj.left ⊗[k] T) :=
      Algebra.TensorProduct.rTensor_ker (C := T) f.hom.left.hom hf
    rw [Ideal.zero_eq_bot, hker, ← Ideal.map_pow, hN, Ideal.zero_eq_bot, Ideal.map_bot]
  let ψ : T →ₐ[k] A'.obj.left ⊗[k] T :=
    FormallySmooth.liftOfSurjective D.toSection q hq_surj hq_nil
  have hcomp : q.comp ψ = D.toSection :=
    FormallySmooth.comp_liftOfSurjective D.toSection q hq_surj hq_nil
  have hψ : (augBaseChange A' T).comp ψ = AlgHom.id k T := by
    ext t
    have ht : q (ψ t) = D.toSection t := DFunLike.congr_fun hcomp t
    rw [AlgHom.comp_apply, AlgHom.id_apply, ← augBaseChange_map f (ψ t), ht,
      D.augBaseChange_toSection]
  refine ⟨ofSection ψ hψ, ext_toSection ?_⟩
  rw [toSection_mapArtinHom, toSection_ofSection, hcomp]

/-- Let `T` be a formally smooth `k`-algebra and `I : Ideal T`. Every
`D : ArtinHasseSchmidt A (T ⧸ I)` lifts to `E : ArtinHasseSchmidt A T` intertwining
`id_A ⊗ Ideal.Quotient.mkₐ k I`. -/
theorem exists_quotient_lift_of_formallySmooth {T : Type v} [CommRing T] [Algebra k T]
    [FormallySmooth k T] (I : Ideal T) (D : ArtinHasseSchmidt A (T ⧸ I)) :
    ∃ E : ArtinHasseSchmidt A T,
      ∀ z : A.obj.left ⊗[k] T,
        Algebra.TensorProduct.map (AlgHom.id k A.obj.left) (Ideal.Quotient.mkₐ k I) (E z) =
          D (Algebra.TensorProduct.map (AlgHom.id k A.obj.left) (Ideal.Quotient.mkₐ k I) z) := by
  let π : T →ₐ[k] T ⧸ I := Ideal.Quotient.mkₐ k I
  let S := A.obj.left ⊗[k] T
  let B₀ := A.obj.left ⊗[k] (T ⧸ I)
  let πA : S →ₐ[k] B₀ := Algebra.TensorProduct.map (AlgHom.id k A.obj.left) π
  let P : Subalgebra k (T × B₀) :=
    { carrier := { p | π p.1 = augBaseChange A (T ⧸ I) p.2 }
      mul_mem' {a b} ha hb := by
        change π (a.1 * b.1) = augBaseChange A (T ⧸ I) (a.2 * b.2)
        rw [_root_.map_mul, _root_.map_mul, ha, hb]
      one_mem' := by change π 1 = augBaseChange A (T ⧸ I) 1; rw [_root_.map_one, _root_.map_one]
      add_mem' {a b} ha hb := by
        change π (a.1 + b.1) = augBaseChange A (T ⧸ I) (a.2 + b.2)
        rw [_root_.map_add, _root_.map_add, ha, hb]
      zero_mem' := by change π 0 = augBaseChange A (T ⧸ I) 0; rw [_root_.map_zero, _root_.map_zero]
      algebraMap_mem' c := by
        change π (algebraMap k T c) = augBaseChange A (T ⧸ I) (algebraMap k B₀ c)
        rw [π.commutes c, (augBaseChange A (T ⧸ I)).commutes c] }
  let q : S →ₐ[k] P :=
    AlgHom.codRestrict ((augBaseChange A T).prod πA) P fun u ↦ by
      change π (augBaseChange A T u) = augBaseChange A (T ⧸ I) (πA u)
      exact (augBaseChange_map_right π u).symm
  have hq_surj : Function.Surjective q := by
    rintro ⟨⟨t, w⟩, htw⟩
    have htw' : π t = augBaseChange A (T ⧸ I) w := htw
    have hw_sub : w - (1 : A.obj.left) ⊗ₜ[k] π t ∈
        maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left B₀) :=
      mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero <| by
        rw [_root_.map_sub, augBaseChange_one_tmul, htw', sub_self]
    have hπA_surj : Function.Surjective πA :=
      Algebra.TensorProduct.map_surjective (AlgHom.id k A.obj.left) π
        Function.surjective_id Ideal.Quotient.mk_surjective
    have hlift_smul : ∀ v ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left B₀),
        ∃ u₁ : S, augBaseChange A T u₁ = 0 ∧ πA u₁ = v := fun v hv ↦
      Submodule.smul_induction_on hv
        (fun m hm z _ ↦ by
          obtain ⟨z₀, rfl⟩ := hπA_surj z
          refine ⟨m • z₀, ?_, ?_⟩
          · refine TensorProduct.inductionOn z₀ (fun a s ↦ ?_)
              (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
            change augBaseChange A T ((m * a) ⊗ₜ[k] s) = 0
            have hm0 : A.augmentation m = 0 := ArtinLocalAlg.augmentation_eq_zero_iff.mpr hm
            simp [hm0]
          · refine TensorProduct.inductionOn z₀ (fun a s ↦ ?_)
              (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
            dsimp only [S, B₀, πA]
            change Algebra.TensorProduct.map (AlgHom.id k A.obj.left) π ((m * a) ⊗ₜ[k] s) =
              m • (a ⊗ₜ[k] π s)
            simp [Algebra.smul_def])
        (fun _ _ ⟨ux, hux0, hux⟩ ⟨uy, huy0, huy⟩ ↦
          ⟨ux + uy, by simp [hux0, huy0], by simp [hux, huy]⟩)
    obtain ⟨u₁, hu₁_aug, hu₁_π⟩ := hlift_smul _ hw_sub
    refine ⟨(1 : A.obj.left) ⊗ₜ[k] t + u₁, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change augBaseChange A T ((1 : A.obj.left) ⊗ₜ[k] t + u₁) = t; simp [hu₁_aug]
    · change πA ((1 : A.obj.left) ⊗ₜ[k] t + u₁) = w
      rw [_root_.map_add, hu₁_π]
      exact add_sub_cancel ((1 : A.obj.left) ⊗ₜ[k] π t) w
  have hq_nil : IsNilpotent (RingHom.ker (q : S →+* P)) := by
    let J : Ideal S := (maximalIdeal A.obj.left).map (algebraMap A.obj.left S)
    obtain ⟨N, hN⟩ := A.isNilpotent_maximalIdeal
    refine ⟨N, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    have hle : RingHom.ker (q : S →+* P) ≤ J := fun u hu ↦
      Submodule.smul_induction_on
        (mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero
          (congrArg (Prod.fst ∘ Subtype.val) hu))
        (fun m hm w _ ↦ by
          rw [Algebra.smul_def]; exact J.mul_mem_right w (Ideal.mem_map_of_mem _ hm))
        (fun _ _ hx hy ↦ J.add_mem hx hy)
    refine (Ideal.pow_right_mono hle N).trans ?_
    rw [← Ideal.map_pow, hN, Ideal.zero_eq_bot, Ideal.map_bot]
  let f : T →ₐ[k] P :=
    AlgHom.codRestrict ((AlgHom.id k T).prod (D.toSection.comp π)) P fun t ↦ by
      change π t = augBaseChange A (T ⧸ I) (D.toSection (π t))
      exact (D.augBaseChange_toSection (π t)).symm
  let ψ : T →ₐ[k] S := FormallySmooth.liftOfSurjective f q hq_surj hq_nil
  have hcomp : q.comp ψ = f := FormallySmooth.comp_liftOfSurjective f q hq_surj hq_nil
  have hψ : (augBaseChange A T).comp ψ = AlgHom.id k T :=
    AlgHom.ext fun t ↦ congrArg (Prod.fst ∘ Subtype.val) (DFunLike.congr_fun hcomp t)
  refine ⟨ofSection ψ hψ, fun z ↦ ?_⟩
  refine TensorProduct.inductionOn z (fun a t ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
  have ht : πA (ψ t) = D.toSection (π t) :=
    congrArg (Prod.snd ∘ Subtype.val) (DFunLike.congr_fun hcomp t)
  simp only [ofSection_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [D.apply_tmul a (π t), ← D.toSection_apply, ← ht]
  refine TensorProduct.inductionOn (ψ t) (fun b s ↦ ?_) (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
  dsimp only [S, B₀, πA]
  change Algebra.TensorProduct.map (AlgHom.id k A.obj.left) π ((a * b) ⊗ₜ[k] s) =
    a • Algebra.TensorProduct.map (AlgHom.id k A.obj.left) π (b ⊗ₜ[k] s)
  simp [Algebra.smul_def]
end LocalizationAndSmoothLifting
end ArtinHasseSchmidt

section NilpotencyOrderAndBrackets
variable {k : Type u} [Field k] (A : ArtinLocalAlg k k) {R : Type v} [CommRing R] [Algebra k R]

private theorem exists_pow_succ_eq_zero {x : A.obj.left} (hx : x ∈ maximalIdeal A.obj.left) :
    ∃ r : ℕ, x ^ (r + 1) = 0 := by
  obtain ⟨n, hn⟩ := A.isNilpotent_of_mem_maximalIdeal hx
  exact ⟨n, by rw [pow_succ, hn, zero_mul]⟩

@[instance_reducible]
private noncomputable def decPowSuccEqZero (x : A.obj.left) :
    DecidablePred (fun r : ℕ ↦ x ^ (r + 1) = 0) := Classical.decPred _

/-- Nilpotency index `r(A, x)` of an element `x ∈ maximalIdeal A.obj.left`, defined as the least
`r : ℕ` such that `x ^ (r + 1) = 0` (`r = 0` when `x = 0`, and `x ^ r ≠ 0 ∧ x ^ (r + 1) = 0` when
`x ≠ 0`). -/
noncomputable def nilpotencyOrder (x : A.obj.left) (hx : x ∈ maximalIdeal A.obj.left) : ℕ :=
  @Nat.find _ (decPowSuccEqZero A x) (exists_pow_succ_eq_zero A hx)

/-- `x ^ (nilpotencyOrder A x hx + 1) = 0`. -/
@[simp, grind =] theorem pow_succ_nilpotencyOrder_eq_zero {x : A.obj.left}
    (hx : x ∈ maximalIdeal A.obj.left) : x ^ (nilpotencyOrder A x hx + 1) = 0 :=
  @Nat.find_spec _ (decPowSuccEqZero A x) (exists_pow_succ_eq_zero A hx)

/-- `nilpotencyOrder A x hx = 0` if and only if `x = 0`. -/
@[simp, grind =] theorem nilpotencyOrder_eq_zero_iff {x : A.obj.left}
    (hx : x ∈ maximalIdeal A.obj.left) : nilpotencyOrder A x hx = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx0 ↦ ?_⟩
  · have hpow := pow_succ_nilpotencyOrder_eq_zero A hx; rwa [h0, zero_add, pow_one] at hpow
  · subst hx0; exact Nat.le_zero.mp
      (@Nat.find_min' _ (decPowSuccEqZero A 0) (exists_pow_succ_eq_zero A hx) 0
        (pow_one (0 : A.obj.left)))

/-- For nonzero `x ∈ maximalIdeal A.obj.left`, `0 < nilpotencyOrder A x hx`. -/
theorem nilpotencyOrder_pos {x : A.obj.left} (hx : x ∈ maximalIdeal A.obj.left) (hx0 : x ≠ 0) :
    0 < nilpotencyOrder A x hx :=
  Nat.pos_of_ne_zero fun h0 ↦ hx0 ((nilpotencyOrder_eq_zero_iff A hx).mp h0)

/-- For nonzero `x ∈ maximalIdeal A.obj.left`, `x ^ nilpotencyOrder A x hx ≠ 0`. -/
theorem pow_nilpotencyOrder_ne_zero {x : A.obj.left} (hx : x ∈ maximalIdeal A.obj.left)
    (hx0 : x ≠ 0) : x ^ nilpotencyOrder A x hx ≠ 0 := by
  have hpos := nilpotencyOrder_pos A hx hx0
  have hlt : nilpotencyOrder A x hx - 1 < nilpotencyOrder A x hx := Nat.sub_lt hpos Nat.one_pos
  have hmin := @Nat.find_min _ (decPowSuccEqZero A x) (exists_pow_succ_eq_zero A hx) _ hlt
  rwa [Nat.sub_add_cancel hpos] at hmin

/-- Unique characterization of `nilpotencyOrder A x hx` for nonzero `x`. -/
theorem nilpotencyOrder_unique {x : A.obj.left} (hx : x ∈ maximalIdeal A.obj.left) (hx0 : x ≠ 0)
    (r : ℕ) : r = nilpotencyOrder A x hx ↔ x ^ r ≠ 0 ∧ x ^ (r + 1) = 0 := by
  refine ⟨fun hr ↦ hr ▸ ⟨pow_nilpotencyOrder_ne_zero A hx hx0,
    pow_succ_nilpotencyOrder_eq_zero A hx⟩, fun ⟨hr_ne, hr_eq⟩ ↦ le_antisymm ?_
      (@Nat.find_min' _ (decPowSuccEqZero A x) (exists_pow_succ_eq_zero A hx) r hr_eq)⟩
  by_contra hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show nilpotencyOrder A x hx + 1 ≤ r by omega)
  rw [pow_add, pow_succ_nilpotencyOrder_eq_zero A hx, zero_mul] at hr_ne; exact hr_ne rfl

private noncomputable def evalTruncAlgHom (m : ℕ) (x : A.obj.left) (hpow : x ^ (m + 1) = 0) :
    AdjoinRoot ((X : k[X]) ^ (m + 1)) →ₐ[k] A.obj.left :=
  AdjoinRoot.liftAlgHom ((X : k[X]) ^ (m + 1)) (Algebra.ofId k A.obj.left) x
    (by rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, hpow])

/-- Evaluation morphism `truncPolyArtin k m ⟶ A` in `ArtinLocalAlg k k` sending `X̄` to `x`. -/
noncomputable def evalTruncArtin (m : ℕ) (x : A.obj.left) (hx : x ∈ maximalIdeal A.obj.left)
    (hpow : x ^ (m + 1) = 0) : truncPolyArtin k m ⟶ A := by
  have hψ₀ : A.augmentation.comp (evalTruncAlgHom A m x hpow) = AdjoinRoot.truncEvalZero (m + 1) :=
    AdjoinRoot.algHom_ext (R := k) (by
      have hx0 : A.augmentation x = 0 := ArtinLocalAlg.augmentation_eq_zero_iff.mpr hx
      simp [evalTruncAlgHom, hx0])
  exact ArtinLocalAlg.homMk' ((evalTruncAlgHom A m x hpow).comp (truncCarrierEquiv k m).toAlgHom)
    (AlgHom.ext fun u ↦ (DFunLike.congr_fun hψ₀ (truncCarrierEquiv k m u)).trans
      (augmentation_truncPolyArtin_apply k m u).symm)

/-- `evalTruncArtin` maps `AdjoinRoot.root _` to `x`. -/
@[simp, grind =] theorem evalTruncArtin_root (m : ℕ) (x : A.obj.left)
    (hx : x ∈ maximalIdeal A.obj.left) (hpow : x ^ (m + 1) = 0) :
    (evalTruncArtin A m x hx hpow).hom.left.hom (AdjoinRoot.root ((X : k[X]) ^ (m + 1))) = x := by
  have h : (evalTruncArtin A m x hx hpow).hom.left.hom
      ((truncCarrierEquiv k m).symm (AdjoinRoot.root ((X : k[X]) ^ (m + 1)))) = x := by
    unfold evalTruncArtin
    rw [ArtinLocalAlg.homMk'_hom_left_hom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, evalTruncAlgHom, AdjoinRoot.liftAlgHom_root]
  exact h

namespace ArtinHasseSchmidt
/-- Bracket group homomorphism `HasseSchmidtGroup k m R →* ArtinHasseSchmidt A R`. -/
noncomputable def bracketHomOfPow (m : ℕ) (x : A.obj.left) (hx : x ∈ maximalIdeal A.obj.left)
    (hpow : x ^ (m + 1) = 0) : HasseSchmidtGroup k m R →* ArtinHasseSchmidt A R :=
  (mapArtinHom (evalTruncArtin A m x hx hpow)).comp equivHasseSchmidtGroup.symm.toMonoidHom

/-- Explicit section formula for `bracketHomOfPow A m x hx hpow D`. -/
@[grind =] theorem toSection_bracketHomOfPow (m : ℕ) (x : A.obj.left)
    (hx : x ∈ maximalIdeal A.obj.left) (hpow : x ^ (m + 1) = 0) (D : HasseSchmidtGroup k m R)
    (r : R) : (bracketHomOfPow A m x hx hpow D).toSection r =
      ∑ i : Fin (m + 1), (x ^ (i : ℕ)) ⊗ₜ[k] (D i r) := by
  have hsum : (equivHasseSchmidtGroup.symm D :
      ArtinHasseSchmidt (truncPolyArtin k m) R).toSection r =
      ∑ i : Fin (m + 1), (truncCarrierEquiv k m).symm
        (AdjoinRoot.root ((X : k[X]) ^ (m + 1)) ^ (i : ℕ)) ⊗ₜ[k] (D i r) :=
    (toSection_equivHasseSchmidtGroup_symm D r).trans (sum_root_pow_tmul_carrier D r)
  rw [bracketHomOfPow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    DFunLike.congr_fun (toSection_mapArtinHom _ _) r, AlgHom.comp_apply, hsum, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, _root_.map_pow, _root_.map_pow]
  have hrt : (evalTruncArtin A m x hx hpow).hom.left.hom
      ((truncCarrierEquiv k m).symm (AdjoinRoot.root ((X : k[X]) ^ (m + 1)))) = x :=
    evalTruncArtin_root A m x hx hpow
  rw [hrt]

/-- Canonical bracket group homomorphism
`D ↦ D⟨x⟩ : HasseSchmidtGroup k (nilpotencyOrder A x hx) R →* ArtinHasseSchmidt A R`. -/
noncomputable def bracketHom (x : A.obj.left) (hx : x ∈ maximalIdeal A.obj.left) :
    HasseSchmidtGroup k (nilpotencyOrder A x hx) R →* ArtinHasseSchmidt A R :=
  bracketHomOfPow A (nilpotencyOrder A x hx) x hx (pow_succ_nilpotencyOrder_eq_zero A hx)

/-- Explicit section formula `a ↦ ∑_{i=0}^{r(A,x)} x^i ⊗ D_i(a)` for `bracketHom A x hx D`. -/
@[grind =] theorem toSection_bracketHom (x : A.obj.left) (hx : x ∈ maximalIdeal A.obj.left)
    (D : HasseSchmidtGroup k (nilpotencyOrder A x hx) R) (r : R) :
    (bracketHom A x hx D).toSection r =
      ∑ i : Fin (nilpotencyOrder A x hx + 1), (x ^ (i : ℕ)) ⊗ₜ[k] (D i r) :=
  toSection_bracketHomOfPow A _ x hx _ D r

/-- Derivation bracket group homomorphism `Multiplicative (Derivation k R R) →* ArtinHasseSchmidt A
R` for `t ∈ maximalIdeal A.obj.left` annihilated by `maximalIdeal A.obj.left`. -/
noncomputable def derivBracketHom (t : A.obj.left) (ht : t ∈ maximalIdeal A.obj.left)
    (ht_ann : ∀ m ∈ maximalIdeal A.obj.left, m * t = 0) :
    Multiplicative (Derivation k R R) →* ArtinHasseSchmidt A R where
  toFun d := bracketHomOfPow A 1 t ht (by rw [pow_two]; exact ht_ann t ht)
    (Additive.toMul (HasseSchmidtGroup.equivDerivation.symm (Multiplicative.toAdd d)))
  map_one' := by
    change bracketHomOfPow _ _ _ _ _
      (Additive.toMul (HasseSchmidtGroup.equivDerivation.symm 0)) = 1
    rw [_root_.map_zero]; exact _root_.map_one _
  map_mul' d₁ d₂ := by
    change bracketHomOfPow _ _ _ _ _
      (Additive.toMul (HasseSchmidtGroup.equivDerivation.symm
        (Multiplicative.toAdd d₁ + Multiplicative.toAdd d₂))) = _
    rw [_root_.map_add]; exact _root_.map_mul _ _ _

/-- Explicit section formula `r ↦ 1 ⊗ r + t ⊗ d(r)` for `derivBracketHom`. -/
@[grind =] theorem toSection_derivBracketHom (t : A.obj.left)
    (ht : t ∈ maximalIdeal A.obj.left) (ht_ann : ∀ m ∈ maximalIdeal A.obj.left, m * t = 0)
    (d : Derivation k R R) (r : R) :
    (derivBracketHom A t ht ht_ann (Multiplicative.ofAdd d)).toSection r =
      (1 : A.obj.left) ⊗ₜ[k] r + t ⊗ₜ[k] d r := by
  have heq : Additive.toMul (HasseSchmidtGroup.equivDerivation.symm
      (Multiplicative.toAdd (Multiplicative.ofAdd d))) = HasseSchmidtGroup.ofDerivation d := by
    rw [HasseSchmidtGroup.equivDerivation_symm_apply]; rfl
  dsimp only [derivBracketHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [heq, toSection_bracketHomOfPow, Fin.sum_univ_two]; simp [HasseSchmidtGroup.ofDerivation_one]

private theorem exists_tmul_retract {V : Type u} [AddCommGroup V] [Module k V]
    {t : V} (ht0 : t ≠ 0) : ∃ L : V ⊗[k] R →ₗ[k] R, ∀ r : R, L (t ⊗ₜ[k] r) = r := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  have hb_ne : b.repr t ≠ 0 := fun h0 ↦
    ht0 (b.repr.injective (h0.trans (_root_.map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hb_ne
  let μ : V →ₗ[k] k := (b.repr t i)⁻¹ • ((Finsupp.lapply i).comp b.repr.toLinearMap)
  have hμt : μ t = 1 := inv_mul_cancel₀ hi
  refine ⟨(Algebra.TensorProduct.lid k R).toLinearMap.comp
    (_root_.TensorProduct.map μ LinearMap.id), fun r ↦ ?_⟩
  change μ t • r = r; rw [hμt, one_smul]

/-- Injectivity of `derivBracketHom A t ht ht_ann` whenever `t ≠ 0`. -/
theorem derivBracketHom_injective {t : A.obj.left} (ht : t ∈ maximalIdeal A.obj.left)
    (ht_ann : ∀ m ∈ maximalIdeal A.obj.left, m * t = 0) (ht0 : t ≠ 0) :
    Function.Injective (derivBracketHom (R := R) A t ht ht_ann) := by
  obtain ⟨L, hLt⟩ := exists_tmul_retract (k := k) (R := R) ht0
  rw [injective_iff_map_eq_one]
  intro d hd
  apply Multiplicative.toAdd.injective
  ext r
  have hsec : (derivBracketHom A t ht ht_ann d).toSection r = (1 : A.obj.left) ⊗ₜ[k] r := by
    rw [hd]; rfl
  have hform := toSection_derivBracketHom A t ht ht_ann (Multiplicative.toAdd d) r
  have h0 : t ⊗ₜ[k] (Multiplicative.toAdd d) r = 0 := by
    have heq : (1 : A.obj.left) ⊗ₜ[k] r + t ⊗ₜ[k] (Multiplicative.toAdd d) r =
        (1 : A.obj.left) ⊗ₜ[k] r := hform.symm.trans hsec
    simpa using add_left_cancel (a := (1 : A.obj.left) ⊗ₜ[k] r)
      (heq.trans (add_zero ((1 : A.obj.left) ⊗ₜ[k] r)).symm)
  simpa [hLt] using congrArg L h0

/-- Every derivation bracket `derivBracketHom A t ht ht_ann d` lies in the center of
`ArtinHasseSchmidt A R`. -/
theorem derivBracketHom_mem_center (t : A.obj.left) (ht : t ∈ maximalIdeal A.obj.left)
    (ht_ann : ∀ m ∈ maximalIdeal A.obj.left, m * t = 0)
    (d : Multiplicative (Derivation k R R)) :
    derivBracketHom (R := R) A t ht ht_ann d ∈ Subgroup.center (ArtinHasseSchmidt A R) := by
  rw [Subgroup.mem_center_iff]
  intro E
  set D := derivBracketHom (R := R) A t ht ht_ann d
  have hD_sec : ∀ r : R, D ((1 : A.obj.left) ⊗ₜ[k] r) =
      (1 : A.obj.left) ⊗ₜ[k] r + t ⊗ₜ[k] (Multiplicative.toAdd d) r :=
    toSection_derivBracketHom A t ht ht_ann (Multiplicative.toAdd d)
  have ht_smul_zero :
      ∀ z ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)),
        t • z = 0 := fun z hz ↦
    Submodule.smul_induction_on hz
      (fun m hm w _ ↦ by rw [smul_smul, mul_comm t m, ht_ann m hm, zero_smul])
      (fun _ _ hx hy ↦ by rw [smul_add, hx, hy, add_zero])
  have hD_fix :
      ∀ z ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)),
        D z = z := fun z hz ↦
    Submodule.smul_induction_on hz
      (fun m hm w _ ↦ by
        rw [D.map_smul]
        refine TensorProduct.inductionOn w (fun a b ↦ ?_)
          (fun _ _ hx hy ↦ by simp [smul_add, hx, hy])
        rw [D.apply_tmul a b, smul_smul, hD_sec b, smul_add]
        have hmt : (m * a) • (t ⊗ₜ[k] (Multiplicative.toAdd d) b) = 0 := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, mul_comm a t, ← mul_assoc,
            ht_ann m hm, zero_mul, TensorProduct.zero_tmul]
        rw [hmt, add_zero, ← smul_smul]
        congr 1; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
      (fun _ _ hx hy ↦ by rw [D.map_add, hx, hy])
  apply ext_toSection; ext r
  simp only [toSection_apply, mul_apply]
  set uE : A.obj.left ⊗[k] R := E ((1 : A.obj.left) ⊗ₜ[k] r) - (1 : A.obj.left) ⊗ₜ[k] r
  have huE_mem :
      uE ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)) :=
    mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero (by simp [uE])
  set ud : A.obj.left ⊗[k] R :=
    E ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r) -
      (1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r
  have hud_mem :
      ud ∈ maximalIdeal A.obj.left • (⊤ : Submodule A.obj.left (A.obj.left ⊗[k] R)) :=
    mem_maximalIdeal_smul_top_of_augBaseChange_eq_zero (by simp [ud])
  have hE_r : E ((1 : A.obj.left) ⊗ₜ[k] r) = (1 : A.obj.left) ⊗ₜ[k] r + uE := by simp [uE]
  have hE_dr : E ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r) =
      (1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r + ud := by simp [ud]
  have ht_tmul : t ⊗ₜ[k] (Multiplicative.toAdd d) r =
      t • ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r) := by
    simp [Algebra.smul_def]
  calc
    E (D ((1 : A.obj.left) ⊗ₜ[k] r))
      = E ((1 : A.obj.left) ⊗ₜ[k] r + t • ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r)) := by
          rw [hD_sec r, ht_tmul]
    _ = E ((1 : A.obj.left) ⊗ₜ[k] r) +
          t • E ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r) := by
          rw [E.map_add, E.map_smul]
    _ = ((1 : A.obj.left) ⊗ₜ[k] r + uE) +
          t • ((1 : A.obj.left) ⊗ₜ[k] (Multiplicative.toAdd d) r + ud) := by
          rw [hE_r, hE_dr]
    _ = (1 : A.obj.left) ⊗ₜ[k] r + t ⊗ₜ[k] (Multiplicative.toAdd d) r + uE := by
          rw [smul_add, ht_smul_zero ud hud_mem, add_zero, ← ht_tmul]; abel
    _ = D ((1 : A.obj.left) ⊗ₜ[k] r + uE) := by
          rw [D.map_add, hD_sec r, hD_fix uE huE_mem]
    _ = D (E ((1 : A.obj.left) ⊗ₜ[k] r)) := by rw [← hE_r]

/-- For any small extension `f : A' ⟶ A` in `ArtinLocalAlg k k` with kernel spanned by a nonzero
element `t ∈ maximalIdeal A'.obj.left` annihilated by `maximalIdeal A'.obj.left`, the kernel of
`mapArtinHom f : ArtinHasseSchmidt A' R →* ArtinHasseSchmidt A R` equals the range of
`derivBracketHom A' t ht ht_ann`. -/
theorem ker_mapArtinHom_eq_range_derivBracketHom {A' : ArtinLocalAlg k k} (f : A' ⟶ A)
    (hf : Function.Surjective f.hom.left.hom) (t : A'.obj.left) (ht0 : t ≠ 0)
    (hker : RingHom.ker f.hom.left.hom = Ideal.span {t})
    (ht_ann : ∀ m ∈ maximalIdeal A'.obj.left, m * t = 0) :
    (mapArtinHom (R := R) f).ker =
      (derivBracketHom (R := R) A' t
        (ArtinLocalAlg.ker_hom_le_maximalIdeal f (hker ▸ Ideal.mem_span_singleton_self t))
        ht_ann).range := by
  have ht_ker : t ∈ RingHom.ker f.hom.left.hom := hker ▸ Ideal.mem_span_singleton_self t
  have ht : t ∈ maximalIdeal A'.obj.left := ArtinLocalAlg.ker_hom_le_maximalIdeal f ht_ker
  have hft : f.hom.left.hom t = 0 := ht_ker
  refine le_antisymm ?_ ?_
  · intro D hD
    rw [MonoidHom.mem_ker] at hD
    obtain ⟨L, hLt⟩ := exists_tmul_retract (k := k) (R := R) ht0
    have hmul_t : ∀ w : A'.obj.left ⊗[k] R,
        (t ⊗ₜ[k] (1 : R)) * w = t ⊗ₜ[k] augBaseChange A' R w := fun w ↦
      TensorProduct.inductionOn w
        (fun a' r ↦ by
          have ha'_t : t * a' = A'.augmentation a' • t := by
            have h0 := ht_ann _ (sub_aug_mem_maximalIdeal a')
            rw [sub_mul, sub_eq_zero] at h0
            rw [mul_comm t a', h0, Algebra.smul_def]
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ha'_t, TensorProduct.smul_tmul,
            augBaseChange_tmul])
        (fun _ _ hx hy ↦ by rw [mul_add, hx, hy, _root_.map_add, TensorProduct.tmul_add])
    have hker_form : ∀ z : A'.obj.left ⊗[k] R,
        Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R) z = 0 → z = t ⊗ₜ[k] L z := by
      intro z hz
      have hmem : z ∈ RingHom.ker
          ((Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).toRingHom) := hz
      have hker_map : RingHom.ker
          ((Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).toRingHom) =
          Ideal.span {t ⊗ₜ[k] (1 : R)} := by
        have hr := Algebra.TensorProduct.rTensor_ker (R := k) (C := R) f.hom.left.hom hf
        change RingHom.ker
            ((Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)).toRingHom) = _ at hr ⊢
        rw [hr, hker, Ideal.map_span, Set.image_singleton, Algebra.TensorProduct.includeLeft_apply]
      rw [hker_map, Ideal.mem_span_singleton] at hmem
      obtain ⟨w, rfl⟩ := hmem
      rw [hmul_t w, hLt]
    let d_lin : R →ₗ[k] R :=
      L.comp (D.toSection.toLinearMap - Algebra.TensorProduct.includeRight.toLinearMap)
    have hD_form : ∀ r : R, D.toSection r = (1 : A'.obj.left) ⊗ₜ[k] r + t ⊗ₜ[k] d_lin r := by
      intro r
      have hmap0 : Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id k R)
          (D.toSection r - (1 : A'.obj.left) ⊗ₜ[k] r) = 0 := by
        have hsec : (mapArtinHom f D).toSection r = (1 : A.obj.left) ⊗ₜ[k] r := by rw [hD]; rfl
        rw [toSection_mapArtinHom, AlgHom.comp_apply] at hsec
        rw [_root_.map_sub, hsec, Algebra.TensorProduct.map_tmul, _root_.map_one,
          AlgHom.id_apply, sub_self]
      have hsub := hker_form _ hmap0
      change D.toSection r - (1 : A'.obj.left) ⊗ₜ[k] r = t ⊗ₜ[k] d_lin r at hsub
      exact eq_add_of_sub_eq' hsub
    let d : Derivation k R R :=
      { toLinearMap := d_lin
        map_one_eq_zero' := by
          change L (D.toSection 1 - (1 : A'.obj.left) ⊗ₜ[k] (1 : R)) = 0
          rw [_root_.map_one D.toSection]
          change L ((1 : A'.obj.left) ⊗ₜ[k] (1 : R) - (1 : A'.obj.left) ⊗ₜ[k] (1 : R)) = 0
          rw [sub_self, _root_.map_zero]
        leibniz' := fun a b ↦ by
          have hmul : D.toSection (a * b) = D.toSection a * D.toSection b :=
            _root_.map_mul D.toSection a b
          rw [hD_form (a * b), hD_form a, hD_form b] at hmul
          have htt : t * t = 0 := ht_ann t ht
          have hprod : ((1 : A'.obj.left) ⊗ₜ[k] a + t ⊗ₜ[k] d_lin a) *
              ((1 : A'.obj.left) ⊗ₜ[k] b + t ⊗ₜ[k] d_lin b) =
              (1 : A'.obj.left) ⊗ₜ[k] (a * b) +
                t ⊗ₜ[k] (a • d_lin b + b • d_lin a) := by
            rw [mul_add, add_mul, add_mul]
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, htt,
              TensorProduct.zero_tmul, add_zero, smul_eq_mul, mul_comm b (d_lin a),
              TensorProduct.tmul_add]
            abel
          rw [hprod] at hmul
          simpa [hLt] using congrArg L (add_left_cancel hmul) }
    refine ⟨Multiplicative.ofAdd d, ext_toSection ?_⟩
    ext r
    rw [toSection_derivBracketHom, hD_form r]; rfl
  · rintro _ ⟨d, rfl⟩
    rw [MonoidHom.mem_ker]
    apply ext_toSection; ext r
    have hd : d = Multiplicative.ofAdd (Multiplicative.toAdd d) := rfl
    rw [toSection_mapArtinHom, AlgHom.comp_apply, hd,
      toSection_derivBracketHom A' t _ ht_ann (Multiplicative.toAdd d) r]
    simp [hft]

end ArtinHasseSchmidt

end NilpotencyOrderAndBrackets

end Algebra
