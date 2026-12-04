/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.CohenMacaulay.EagonNorthcott.Theorem
import PaperLib.RingTheory.Regular.QuasiRegular.Matsumura
import PaperLib.RingTheory.RegularLocalRing.MinimalPresentation
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Residue-Field `Tor₁` Bounds and Maximal-Ideal Powers over Regular Local Rings

This module develops three reusable homological and regular-local-ring results for the canonical
derived tensor functor `CategoryTheory.Tor (ModuleCat.{u} R) 1`:

1. **Local residue-field `Tor` and finite-length `Tor₁` bounds**:
   - `IsLocalRing.tor_zero_residueField_length_eq_spanFinrank`:
     `length_R(Tor_0^R(M, R ⧸ 𝔪)) = μ(M)`.
   - `IsLocalRing.torOneResidueFieldEquivTensorKerOfFlat`: `Tor_1^R(M, R ⧸ 𝔪) ≃ₗ[R] K ⊗ k`
     for a flat presentation `0 → K → F → M → 0` with `K ⊗ k → F ⊗ k` zero, together with
     `IsLocalRing.rTensor_quot_maximalIdeal_eq_zero_of_range_le`.
   - `IsLocalRing.tor_one_residueField_self_length_eq_spanFinrank_maximalIdeal`:
     `length_R(Tor_1^R(R ⧸ 𝔪, R ⧸ 𝔪)) = μ(𝔪)`.
   - `IsLocalRing.length_tor_one_residueField_add_le_of_exact`: six-term `Tor₁` length inequality
     along any short exact sequence `0 → A → B → C → 0` of finitely generated `R`-modules.
   - `IsLocalRing.length_tor_one_residueField_add_length_le` and
     `IsLocalRing.length_tor_one_residueField_le`: finite-length `Tor₁` bounds
     (Maitra 2022, Lemma 2.4).

2. **Powers of the maximal ideal of a regular local ring and its quotients**
   (`IsRegularLocalRing.spanFinrank_maximalIdeal_pow`,
   `IsRegularLocalRing.spanFinrank_map_quotient_eq_of_le_maximalIdeal_mul`,
   `IsRegularLocalRing.spanFinrank_maximalIdeal_pow_quotient`, Maitra 2022, Remark 2.2):
   `μ(𝔫^i) = Nat.choose (n + i - 1) i`, preserved in `S ⧸ I` for `I ≤ 𝔫^(s + 1)` and `i ≤ s`.

3. **Maitra's `Tor₁(𝔪^s, k)` formula via the Eagon–Northcott complex**
   (`IsRegularLocalRing.length_tor_one_maximalIdeal_pow_quotient`, Maitra 2022, Lemma 2.3):
   `length_R(Tor_1^R(𝔪^s, R ⧸ 𝔪)) = s * Nat.choose (n + s - 1) (s + 1) + μ(I)`.

4. **Concrete examples** on `ZMod 4`, `PowerSeries ℚ`, and `MvPowerSeries (Fin 2) ℚ`.

## Main declarations

- `IsLocalRing.tor_zero_residueField_length_eq_spanFinrank`,
  `IsLocalRing.torOneResidueFieldEquivTensorKerOfFlat`,
  `IsLocalRing.rTensor_quot_maximalIdeal_eq_zero_of_range_le`,
  `IsLocalRing.tor_one_residueField_self_length_eq_spanFinrank_maximalIdeal`,
  `IsLocalRing.length_tor_one_residueField_add_le_of_exact`,
  `IsLocalRing.length_tor_one_residueField_add_length_le`,
  `IsLocalRing.length_tor_one_residueField_le`.
- `IsRegularLocalRing.spanFinrank_maximalIdeal_pow`,
  `IsRegularLocalRing.spanFinrank_map_quotient_eq_of_le_maximalIdeal_mul`,
  `IsRegularLocalRing.spanFinrank_maximalIdeal_pow_quotient`,
  `IsRegularLocalRing.length_tor_one_maximalIdeal_pow_quotient`.
- `IsLocalRing.witness_length_tor_one_residueField_le_zmod_four`,
  `IsLocalRing.witness_spanFinrank_maximalIdeal_pow_powerSeries`.

## References

* S. Maitra, *Partial trace ideals and Berger's conjecture*, J. Algebra 597 (2022), 27–62.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press (1998).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory IsLocalRing
open scoped Pointwise TensorProduct

/-! ### 1. Local residue-field `Tor` and finite-length `Tor₁` bounds -/

namespace IsLocalRing

section ResidueFieldTor

variable {R : Type u} [CommRing R]

private abbrev resTensorComplex {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (X : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex

private abbrev resTensorShortComplex {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (S : ShortComplex (ModuleCat.{u} R)) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex)
    (by ext n : 2; simp [← comp_whiskerRight])

private lemma shortExact_resTensorShortComplex {N : ModuleCat.{u} R}
    (P : ProjectiveResolution N) {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (resTensorShortComplex P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

private lemma isZero_tor_one_of_subsingleton {M : Type u} [AddCommGroup M] [Module R M]
    [Subsingleton M] (N : ModuleCat.{u} R) :
    IsZero (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj N) := by
  let iso : ModuleCat.of R M ≅ ModuleCat.of R (PUnit.{u + 1}) :=
    ({ toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 0
       left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      M ≃ₗ[R] PUnit.{u + 1}).toModuleIso
  have _ : Module.Flat R PUnit.{u + 1} := Module.Flat.of_projective
  exact (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R PUnit.{u + 1}) N 0).of_iso
    (((Tor (ModuleCat.{u} R) 1).mapIso iso).app N)

private lemma length_eq_add_range_of_exact {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Module.length R B =
      Module.length R (LinearMap.range f) + Module.length R (LinearMap.range g) := by
  have hker := Module.length_eq_add_of_exact (LinearMap.ker g).subtype (LinearMap.rangeRestrict g)
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict g)
    (by rw [LinearMap.exact_iff, Submodule.range_subtype]; ext x; simp [LinearMap.mem_ker])
  rw [hker, (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h)).length_eq]

private lemma length_add_le_of_six_term_exact {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type u}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup X₃] [Module R X₃] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup Y₃] [Module R Y₃]
    (α : X₁ →ₗ[R] X₂) (β : X₂ →ₗ[R] X₃) (γ : X₃ →ₗ[R] Y₁)
    (u : Y₁ →ₗ[R] Y₂) (v : Y₂ →ₗ[R] Y₃)
    (h1 : Function.Exact α β) (h2 : Function.Exact β γ)
    (h3 : Function.Exact γ u) (h4 : Function.Exact u v) (hv : Function.Surjective v) :
    Module.length R X₂ + Module.length R Y₁ + Module.length R Y₃ ≤
      Module.length R X₁ + Module.length R X₃ + Module.length R Y₂ := by
  have hX₂ := length_eq_add_range_of_exact α β h1
  have hX₃ := length_eq_add_range_of_exact β γ h2
  have hY₁ := length_eq_add_range_of_exact γ u h3
  have hY₂ : Module.length R Y₂ = Module.length R (LinearMap.range u) + Module.length R Y₃ := by
    have hker := Module.length_eq_add_of_exact (LinearMap.ker v).subtype v
      (Submodule.subtype_injective _) hv (by rw [LinearMap.exact_iff, Submodule.range_subtype])
    rw [hker, (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h4)).length_eq]
  have hα : Module.length R (LinearMap.range α) ≤ Module.length R X₁ :=
    Module.length_le_of_surjective _ (LinearMap.surjective_rangeRestrict α)
  calc Module.length R X₂ + Module.length R Y₁ + Module.length R Y₃
      = (Module.length R (LinearMap.range α) + Module.length R (LinearMap.range β)) +
        (Module.length R (LinearMap.range γ) + Module.length R (LinearMap.range u)) +
        Module.length R Y₃ := by rw [hX₂, hY₁]
    _ = Module.length R (LinearMap.range α) +
        (Module.length R (LinearMap.range β) + Module.length R (LinearMap.range γ)) +
        (Module.length R (LinearMap.range u) + Module.length R Y₃) := by ac_rfl
    _ = Module.length R (LinearMap.range α) + Module.length R X₃ + Module.length R Y₂ := by
        rw [← hX₃, ← hY₂]
    _ ≤ Module.length R X₁ + Module.length R X₃ + Module.length R Y₂ := by gcongr

private noncomputable def resTensorH0Iso {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    (X : ModuleCat.{u} R) : (resTensorComplex P X).homology 0 ≅ X ⊗ N := by
  let e := (resTensorComplex P X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft _).obj X)
  have _ : IsIso e := by
    change IsIso ((ChainComplex.isoHomologyι₀ (resTensorComplex P X)).hom ≫
      P.fromLeftDerivedZero' ((tensoringLeft _).obj X)); infer_instance
  exact asIso e

private lemma resTensorH0Iso_naturality {N : ModuleCat.{u} R} (P : ProjectiveResolution N)
    {X Y : ModuleCat.{u} R} (h : X ⟶ Y) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map h) _).app P.complex) 0 ≫
      (resTensorH0Iso P Y).hom = (resTensorH0Iso P X).hom ≫ h ▷ N := by
  simp only [resTensorH0Iso, asIso_hom, HomologicalComplex.homologyι_naturality_assoc,
    Category.assoc]; congr 1
  rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
  simp only [HomologicalComplex.p_opcyclesMap_assoc,
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
    ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
  exact (whisker_exchange h (P.π.f 0)).symm

variable [IsLocalRing R]

private lemma length_tensor_quot_maximalIdeal_eq_spanFinrank
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (M ⊗[R] (R ⧸ maximalIdeal R)) = ((⊤ : Submodule R M).spanFinrank : ℕ∞) := by
  let e₁ := TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal R)
  let p : Submodule R (⊤ : Submodule R M) := maximalIdeal R • (⊤ : Submodule R (⊤ : Submodule R M))
  let e₂ : ((⊤ : Submodule R M) ⧸ p) ≃ₗ[R] (M ⧸ (maximalIdeal R • (⊤ : Submodule R M))) :=
    Submodule.Quotient.equiv p _ Submodule.topEquiv
      (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])
  rw [e₁.length_eq, ← e₂.length_eq,
    Module.length_eq_of_surjective (S := R) (R := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective]
  have _ : Module.Finite (R ⧸ maximalIdeal R) ((⊤ : Submodule R M) ⧸ p) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ maximalIdeal R) _
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  rw [Module.length_eq_finrank (R ⧸ maximalIdeal R) ((⊤ : Submodule R M) ⧸ p),
    ← spanFinrank_eq_finrank_quotient _ Module.Finite.fg_top]

/-- For a finitely generated module `M` over a local ring `(R, 𝔪)`, the `R`-length of
`Tor_0^R(M, R ⧸ 𝔪)` equals the minimal number of generators `(⊤ : Submodule R M).spanFinrank`. -/
theorem tor_zero_residueField_length_eq_spanFinrank
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R
      (((Tor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) = ((⊤ : Submodule R M).spanFinrank : ℕ∞) := by
  let F := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)
  let iso : ((Tor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R (R ⧸ maximalIdeal R)) ≅
      ModuleCat.of R (M ⊗[R] (R ⧸ maximalIdeal R)) :=
    F.leftDerivedZeroIsoSelf.app (ModuleCat.of R (R ⧸ maximalIdeal R))
  rw [iso.toLinearEquiv.length_eq]
  exact length_tensor_quot_maximalIdeal_eq_spanFinrank

/-- For a short exact sequence `0 → K → F → M → 0` with `F` flat and `f ⊗ (R ⧸ 𝔪) = 0`, the
connecting homomorphism yields a canonical `R`-linear isomorphism
`Tor_1^R(M, R ⧸ 𝔪) ≃ₗ[R] K ⊗[R] (R ⧸ 𝔪)`. -/
noncomputable def torOneResidueFieldEquivTensorKerOfFlat
    {K F M : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] [Module.Flat R F]
    (f : K →ₗ[R] F) (g : F →ₗ[R] M)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hzero : f.rTensor (R ⧸ maximalIdeal R) = 0) :
    (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R (R ⧸ maximalIdeal R))) ≃ₗ[R] (K ⊗[R] (R ⧸ maximalIdeal R)) := by
  let N : ModuleCat.{u} R := ModuleCat.of R (R ⧸ maximalIdeal R)
  let P := CategoryTheory.projectiveResolution N
  have hcomp : g.comp f = 0 := LinearMap.range_le_ker_iff.mp (LinearMap.exact_iff.mp hfg).ge
  let S : ShortComplex (ModuleCat.{u} R) := ModuleCat.shortComplexOfCompEqZero f g hcomp
  have hT := shortExact_resTensorShortComplex P (ModuleCat.shortComplex_shortExact S hfg hf hg)
  let isoTor := P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1
  have hzero_F : IsZero ((resTensorShortComplex P S).X₂.homology 1) :=
    (ModuleCat.isZero_Tor_succ_of_flat (ModuleCat.of R F) N 0).of_iso
      (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) 1).symm
  let δ := hT.δ 1 0 (rfl : (ComplexShape.down ℕ).Rel 1 0)
  have _ : Mono δ := hT.mono_δ 1 0 rfl hzero_F
  have hf_zero : S.f ▷ N = 0 := by
    apply ModuleCat.hom_ext; rw [ModuleCat.hom_whiskerRight, ModuleCat.hom_zero]; exact hzero
  have hH0f_zero : HomologicalComplex.homologyMap (resTensorShortComplex P S).f 0 = 0 := by
    rw [← cancel_mono (resTensorH0Iso P S.X₂).hom, resTensorH0Iso_naturality P S.f, hf_zero,
      comp_zero, zero_comp]
  have _ : Epi δ := (hT.homology_exact₁ 1 0 rfl).epi_f_iff.mpr hH0f_zero
  have hIsoδ : IsIso δ := isIso_of_mono_of_epi δ
  exact (isoTor ≪≫ @asIso _ _ _ _ δ hIsoδ ≪≫ resTensorH0Iso P S.X₁).toLinearEquiv

/-- If `LinearMap.range f ≤ maximalIdeal R • ⊤`, then `f.rTensor (R ⧸ maximalIdeal R) = 0`. -/
lemma rTensor_quot_maximalIdeal_eq_zero_of_range_le
    {K F : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    {f : K →ₗ[R] F} (hmin : LinearMap.range f ≤ maximalIdeal R • (⊤ : Submodule R F)) :
    f.rTensor (R ⧸ maximalIdeal R) = 0 := by
  apply TensorProduct.ext'; intro k q; simp only [LinearMap.rTensor_tmul, LinearMap.zero_apply]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Submodule.smul_induction_on (hmin ⟨k, rfl⟩)
    (fun m hm y _ ↦ by
      rw [TensorProduct.smul_tmul]
      have hm0 : m • (Ideal.Quotient.mk (maximalIdeal R) r) = 0 := by
        change Ideal.Quotient.mk (maximalIdeal R) m * Ideal.Quotient.mk (maximalIdeal R) r = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, zero_mul]
      rw [hm0, TensorProduct.tmul_zero])
    (fun _ _ hx hy ↦ by rw [TensorProduct.add_tmul, hx, hy, add_zero])

/-- For a Noetherian local ring `(R, 𝔪)`, the `R`-length of `Tor_1^R(R ⧸ 𝔪, R ⧸ 𝔪)` equals the
embedding dimension `(maximalIdeal R).spanFinrank`. -/
theorem tor_one_residueField_self_length_eq_spanFinrank_maximalIdeal [IsNoetherianRing R] :
    Module.length R
      (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ maximalIdeal R))).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) = ((maximalIdeal R).spanFinrank : ℕ∞) := by
  let e := torOneResidueFieldEquivTensorKerOfFlat
    (maximalIdeal R).subtype (maximalIdeal R).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    (rTensor_quot_maximalIdeal_eq_zero_of_range_le
      (by rw [Submodule.range_subtype, Ideal.smul_eq_mul, Ideal.mul_top]))
  rw [e.length_eq, length_tensor_quot_maximalIdeal_eq_spanFinrank, Submodule.spanFinrank_top]

/-- **Six-term `Tor₁` length inequality** along a short exact sequence `0 → A → B → C → 0` of
finitely generated modules over a local ring `(R, 𝔪)`:
`length(Tor_1(B, k)) + μ(A) + μ(C) ≤ length(Tor_1(A, k)) + length(Tor_1(C, k)) + μ(B)`. -/
theorem length_tor_one_residueField_add_le_of_exact
    {A B C : Type u} [AddCommGroup A] [Module R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R B)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) +
      ((⊤ : Submodule R A).spanFinrank : ℕ∞) + ((⊤ : Submodule R C).spanFinrank : ℕ∞) ≤
    Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R A)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) +
      Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R C)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) +
      ((⊤ : Submodule R B).spanFinrank : ℕ∞) := by
  let N : ModuleCat.{u} R := ModuleCat.of R (R ⧸ maximalIdeal R)
  let P := CategoryTheory.projectiveResolution N
  have hcomp : g.comp f = 0 := LinearMap.range_le_ker_iff.mp (LinearMap.exact_iff.mp hfg).ge
  let S : ShortComplex (ModuleCat.{u} R) := ModuleCat.shortComplexOfCompEqZero f g hcomp
  have hT := shortExact_resTensorShortComplex P (ModuleCat.shortComplex_shortExact S hfg hf hg)
  have hEpi_gN : Epi (S.g ▷ N) := by
    rw [ModuleCat.epi_iff_surjective]; change Function.Surjective (S.g ▷ N).hom
    rw [ModuleCat.hom_whiskerRight]; exact LinearMap.rTensor_surjective (R ⧸ maximalIdeal R) hg
  have hEpi_H0g : Epi (HomologicalComplex.homologyMap (resTensorShortComplex P S).g 0) := by
    have _ : Epi (HomologicalComplex.homologyMap (resTensorShortComplex P S).g 0 ≫
        (resTensorH0Iso P S.X₃).hom) := by
      rw [resTensorH0Iso_naturality P S.g]; infer_instance
    have h1 := epi_comp (HomologicalComplex.homologyMap (resTensorShortComplex P S).g 0 ≫
      (resTensorH0Iso P S.X₃).hom) (resTensorH0Iso P S.X₃).inv
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h1
  have hsix := length_add_le_of_six_term_exact
    (HomologicalComplex.homologyMap (resTensorShortComplex P S).f 1).hom
    (HomologicalComplex.homologyMap (resTensorShortComplex P S).g 1).hom
    (hT.δ 1 0 rfl).hom
    (HomologicalComplex.homologyMap (resTensorShortComplex P S).f 0).hom
    (HomologicalComplex.homologyMap (resTensorShortComplex P S).g 0).hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₂ 1))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₃ 1 0 rfl))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₁ 1 0 rfl))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₂ 0))
    ((ModuleCat.epi_iff_surjective _).mp hEpi_H0g)
  have hTor_eq (X : ModuleCat.{u} R) (k : ℕ) :
      Module.length R ((resTensorComplex P X).homology k) =
        Module.length R (((Tor (ModuleCat.{u} R) k).obj X).obj N) :=
    (P.isoLeftDerivedObj ((tensoringLeft _).obj X) k).symm.toLinearEquiv.length_eq
  rw [hTor_eq S.X₁ 1, hTor_eq S.X₂ 1, hTor_eq S.X₃ 1,
    hTor_eq S.X₁ 0, hTor_eq S.X₂ 0, hTor_eq S.X₃ 0,
    tor_zero_residueField_length_eq_spanFinrank A, tor_zero_residueField_length_eq_spanFinrank B,
    tor_zero_residueField_length_eq_spanFinrank C] at hsix
  exact hsix

/-- For any finite-length module `M` over a local ring `(R, 𝔪)`,
`length(Tor_1(M, k)) + length(M) ≤ length(M) * length(Tor_1(k, k)) + μ(M)`. -/
theorem length_tor_one_residueField_add_length_le
    (M : Type u) [AddCommGroup M] [Module R M] (hfin : Module.length R M ≠ ⊤) :
    Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) + Module.length R M ≤
      Module.length R M *
        Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ maximalIdeal R))).obj
          (ModuleCat.of R (R ⧸ maximalIdeal R))) + ((⊤ : Submodule R M).spanFinrank : ℕ∞) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  induction n generalizing M with
  | zero =>
    have hM0 : Module.length R M = 0 := by simpa using hn.symm
    have _ : Subsingleton M := Module.length_eq_zero_iff.mp hM0
    have _ : Subsingleton (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) :=
      ModuleCat.subsingleton_of_isZero (isZero_tor_one_of_subsingleton _)
    rw [Module.length_eq_zero, hM0]; simp
  | succ n ih =>
    have hfl : IsFiniteLength R M := Module.length_ne_top_iff.mp hfin
    have _ : IsNoetherian R M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
    have _ : Module.Finite R M := ⟨IsNoetherian.noetherian ⊤⟩
    obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
    have hslen : s.length = n + 1 := by
      have h1 := Module.length_compositionSeries s hs_bot hs_top; rw [← hn] at h1; exact_mod_cast h1
    let N : Submodule R M := s ⟨n, by omega⟩
    have hcov : N ⋖ (⊤ : Submodule R M) := by
      have hstep : s ⟨n, by omega⟩ ⋖ s ⟨n + 1, by omega⟩ := s.step ⟨n, by omega⟩
      have hlast : s ⟨n + 1, by omega⟩ = ⊤ := by
        rw [show (⟨n + 1, by omega⟩ : Fin (s.length + 1)) = Fin.last s.length from
          Fin.ext hslen.symm, ← RelSeries.last, hs_top]
      exact hlast ▸ hstep
    obtain ⟨q, hq_max, ⟨eQ⟩⟩ := isSimpleModule_iff_quot_maximal.mp
      (isSimpleModule_iff_isCoatom.mpr (covBy_top_iff.mp hcov))
    rw [eq_maximalIdeal hq_max] at eQ
    let g : M →ₗ[R] (R ⧸ maximalIdeal R) := eQ.toLinearMap.comp N.mkQ
    have hg_surj : Function.Surjective g := eQ.surjective.comp N.mkQ_surjective
    have hfg : Function.Exact N.subtype g := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, eQ.ker_comp N.mkQ, N.ker_mkQ]
    have _ : IsSimpleModule R (R ⧸ maximalIdeal R) := isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal R, maximalIdeal.isMaximal R, ⟨LinearEquiv.refl R _⟩⟩
    have hlenN : Module.length R N = n := by
      have hadd := Module.length_eq_add_of_exact N.subtype g (Submodule.subtype_injective _)
        hg_surj hfg
      rw [Module.length_eq_one R (R ⧸ maximalIdeal R), ← hn] at hadd
      cases hN : Module.length R N with
      | top => simp [hN] at hadd
      | coe m => rw [hN] at hadd; norm_cast at hadd ⊢; omega
    have _ : Module.Finite R N := ⟨IsNoetherian.noetherian ⊤⟩
    have hih := ih N (by rw [hlenN]; exact ENat.natCast_ne_top n) hlenN.symm
    have hses := length_tor_one_residueField_add_le_of_exact N.subtype g
      (Submodule.subtype_injective _) hg_surj hfg
    have hμk : (⊤ : Submodule R (R ⧸ maximalIdeal R)).spanFinrank = 1 := by
      have hsmul : maximalIdeal R • (⊤ : Submodule R (R ⧸ maximalIdeal R)) = ⊥ :=
        eq_bot_iff.mpr fun x hx ↦ Submodule.smul_induction_on hx
          (fun m hm y _ ↦ by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            change Ideal.Quotient.mk (maximalIdeal R) m * Ideal.Quotient.mk (maximalIdeal R) r = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, zero_mul])
          (fun _ _ hx hy ↦ add_mem hx hy)
      have hlen1 : Module.length R ((R ⧸ maximalIdeal R) ⊗[R] (R ⧸ maximalIdeal R)) = 1 := by
        let e12 := TensorProduct.tensorQuotEquivQuotSMul (R ⧸ maximalIdeal R) (maximalIdeal R) ≪≫ₗ
          Submodule.quotEquivOfEqBot _ hsmul
        rw [e12.length_eq, Module.length_eq_one R _]
      rw [length_tensor_quot_maximalIdeal_eq_spanFinrank] at hlen1; exact_mod_cast hlen1
    rw [hμk, Nat.cast_one] at hses; rw [← hn]; rw [hlenN] at hih
    set T_M := Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R (R ⧸ maximalIdeal R)))
    set T_N := Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R N)).obj
      (ModuleCat.of R (R ⧸ maximalIdeal R)))
    set T_k := Module.length R (((Tor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R (R ⧸ maximalIdeal R))).obj (ModuleCat.of R (R ⧸ maximalIdeal R)))
    set μ_N : ℕ∞ := ((⊤ : Submodule R N).spanFinrank : ℕ∞)
    set μ_M : ℕ∞ := ((⊤ : Submodule R M).spanFinrank : ℕ∞)
    have hstep : T_M + ((n + 1 : ℕ) : ℕ∞) + μ_N ≤ ((n + 1 : ℕ) : ℕ∞) * T_k + μ_M + μ_N := by
      calc
        T_M + ((n + 1 : ℕ) : ℕ∞) + μ_N = (T_M + μ_N + 1) + (n : ℕ∞) := by push_cast; ac_rfl
        _ ≤ (T_N + T_k + μ_M) + (n : ℕ∞) := by gcongr
        _ = (T_N + (n : ℕ∞)) + T_k + μ_M := by ac_rfl
        _ ≤ ((n : ℕ∞) * T_k + μ_N) + T_k + μ_M := by gcongr
        _ = ((n + 1 : ℕ) : ℕ∞) * T_k + μ_M + μ_N := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp hstep

/-- **Finite-length `Tor₁` bound**: for any finite-length module `M` over a local ring `(R, 𝔪)`,
`length_R(Tor_1^R(M, R ⧸ 𝔪)) ≤ length_R(M) * length_R(Tor_1^R(R ⧸ 𝔪, R ⧸ 𝔪))`. -/
theorem length_tor_one_residueField_le
    (M : Type u) [AddCommGroup M] [Module R M] (hfin : Module.length R M ≠ ⊤) :
    Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R M)).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) ≤
      Module.length R M *
        Module.length R (((Tor (ModuleCat.{u} R) 1).obj (ModuleCat.of R (R ⧸ maximalIdeal R))).obj
          (ModuleCat.of R (R ⧸ maximalIdeal R))) := by
  have _ : IsNoetherian R M :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).1
  have _ : Module.Finite R M := ⟨IsNoetherian.noetherian ⊤⟩
  have hμ_le : ((⊤ : Submodule R M).spanFinrank : ℕ∞) ≤ Module.length R M := by
    rw [← length_tensor_quot_maximalIdeal_eq_spanFinrank,
      (TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal R)).length_eq]
    exact Module.length_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  exact (ENat.add_le_add_iff_right hfin).mp
    ((length_tor_one_residueField_add_length_le M hfin).trans (by gcongr))

end ResidueFieldTor

end IsLocalRing

/-! ### 2. Powers of the maximal ideal of a regular local ring and its quotients -/

namespace IsRegularLocalRing

section MaximalIdealPowers

private lemma card_finsupp_degree_eq (n i : ℕ) :
    Fintype.card {α : Fin n →₀ ℕ // α.degree = i} = Nat.choose (n + i - 1) i := by
  classical
  let e : {α : Fin n →₀ ℕ // α.degree = i} ≃
      Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) i :=
    ⟨fun α ↦ ⟨α.1, Finset.mem_finsuppAntidiag.mpr
        ⟨by simpa [Finsupp.degree_eq_sum] using α.2, Finset.subset_univ _⟩⟩,
      fun α ↦ ⟨α.1, by simpa [Finsupp.degree_eq_sum] using (Finset.mem_finsuppAntidiag.mp α.2).1⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]

/-- For a regular local ring `(S, 𝔫)` of embedding dimension `n = (maximalIdeal S).spanFinrank`,
the minimal number of generators of `𝔫 ^ i` equals `Nat.choose (n + i - 1) i` for every `i : ℕ`. -/
theorem spanFinrank_maximalIdeal_pow (S : Type*) [CommRing S] [IsRegularLocalRing S] (i : ℕ) :
    (maximalIdeal S ^ i).spanFinrank = Nat.choose ((maximalIdeal S).spanFinrank + i - 1) i := by
  obtain ⟨x, _, hreg, hspan, _⟩ := exists_isRegular_ofFn_maximalIdeal S
  let rs := List.ofFn x
  have hofList : Ideal.ofList rs = maximalIdeal S := by
    rw [Ideal.ofList_eq_span_range_getElem]; convert hspan using 2; ext a
    simp only [Set.mem_range, rs]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, j.2.trans_eq List.length_ofFn⟩,
        by simpa [List.getElem_ofFn] using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by rw [List.length_ofFn]; exact j.2⟩,
        by simpa [List.getElem_ofFn] using hj⟩⟩
  let b := hreg.toIsWeaklyRegular.isWeaklyQuasiRegular.gradedPieceBasis i
  have hfin_gp : Module.finrank (S ⧸ Ideal.ofList rs) ((Ideal.ofList rs).GradedPiece i) =
      Nat.choose ((maximalIdeal S).spanFinrank + i - 1) i := by
    have _ : Nontrivial (S ⧸ Ideal.ofList rs) := by
      rw [hofList]; exact Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal S).ne_top
    rw [Module.finrank_eq_card_basis b, card_finsupp_degree_eq, List.length_ofFn]
  have hcomap : Submodule.comap ((maximalIdeal S ^ i : Ideal S)).subtype
      ((maximalIdeal S ^ (i + 1) : Ideal S)) =
      maximalIdeal S • (⊤ : Submodule S ((maximalIdeal S ^ i : Ideal S))) := by
    apply le_antisymm
    · intro a ha; rw [Submodule.mem_comap, Submodule.subtype_apply, pow_succ'] at ha
      have hmap : a.1 ∈ (maximalIdeal S • (⊤ : Submodule S ((maximalIdeal S ^ i : Ideal S)))).map
          ((maximalIdeal S ^ i : Ideal S)).subtype := by
        rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
      obtain ⟨u, hu, hua⟩ := hmap; exact (Subtype.ext hua) ▸ hu
    · intro a ha; rw [Submodule.mem_comap, Submodule.subtype_apply, pow_succ', ← Ideal.smul_eq_mul]
      have hmem := Submodule.mem_map_of_mem (f := ((maximalIdeal S ^ i : Ideal S)).subtype) ha
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hmem
  have hlen_l : Module.length S ((Ideal.ofList rs).GradedPiece i) =
      (Nat.choose ((maximalIdeal S).spanFinrank + i - 1) i : ℕ∞) := by
    have _ : IsField (S ⧸ Ideal.ofList rs) := by
      rw [hofList]; exact (Ideal.Quotient.field (maximalIdeal S)).toIsField
    let _ : Field (S ⧸ Ideal.ofList rs) := IsField.toField ‹_›
    rw [Module.length_eq_of_surjective (S := S) (R := S ⧸ Ideal.ofList rs)
      Ideal.Quotient.mk_surjective]
    have _ : Module.Finite (S ⧸ Ideal.ofList rs) ((Ideal.ofList rs).GradedPiece i) :=
      Module.Finite.of_basis b
    rw [Module.length_eq_finrank (S ⧸ Ideal.ofList rs), hfin_gp]
  have hlen_r : Module.length S (((maximalIdeal S ^ i : Ideal S)) ⧸
      (maximalIdeal S • (⊤ : Submodule S ((maximalIdeal S ^ i : Ideal S))))) =
      ((maximalIdeal S ^ i).spanFinrank : ℕ∞) := by
    let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
    rw [Module.length_eq_of_surjective (S := S) (R := S ⧸ maximalIdeal S)
      Ideal.Quotient.mk_surjective]
    have _ : Module.Finite (S ⧸ maximalIdeal S) (((maximalIdeal S ^ i : Ideal S)) ⧸
        (maximalIdeal S • (⊤ : Submodule S ((maximalIdeal S ^ i : Ideal S))))) :=
      Module.Finite.of_restrictScalars_finite S (S ⧸ maximalIdeal S) _
    rw [Module.length_eq_finrank (S ⧸ maximalIdeal S) (((maximalIdeal S ^ i : Ideal S)) ⧸ _),
      ← spanFinrank_eq_finrank_quotient _ (IsNoetherian.noetherian _)]
  rw [hofList] at hlen_l
  have htot := hlen_r.symm.trans ((Submodule.quotEquivOfEq _ _ hcomap).length_eq.symm.trans hlen_l)
  exact_mod_cast htot

/-- Over any local ring `(S, 𝔫)`, quotienting by an ideal `I ≤ 𝔫 * J` preserves the minimal number
of generators of a finitely generated ideal `J`. -/
lemma spanFinrank_map_quotient_eq_of_le_maximalIdeal_mul
    {S : Type*} [CommRing S] [IsLocalRing S] {I J : Ideal S} (hfg : J.FG)
    (hI : I ≤ maximalIdeal S * J) :
    (J.map (Ideal.Quotient.mk I)).spanFinrank = J.spanFinrank := by
  classical
  let π : S →+* S ⧸ I := Ideal.Quotient.mk I
  refine le_antisymm (Ideal.spanFinrank_map_le_of_fg π hfg) ?_
  obtain ⟨t, ht_card, ht_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (hfg.map π)
  have ht_mem : ∀ x ∈ t, ∃ a ∈ J, π a = x := fun x hx ↦
    (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
      (ht_span ▸ Ideal.subset_span hx)
  choose lift hlift_mem hlift_eq using ht_mem
  let s : Finset S := t.attach.image fun x ↦ lift x.1 x.2
  have hs_le : Ideal.span (s : Set S) ≤ J := Ideal.span_le.mpr fun a ha ↦ by
    simp only [s, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at ha
    obtain ⟨x, hx, rfl⟩ := ha; exact hlift_mem x hx
  have hs_map : (Ideal.span (s : Set S)).map π = J.map π := by
    rw [Ideal.map_span, ← ht_span]; congr 1; ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, s]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, hlift_eq z hz]; exact hz,
      fun hy ↦ ⟨lift y hy, ⟨y, hy, rfl⟩, hlift_eq y hy⟩⟩
  have hJ_le : J ≤ Ideal.span (s : Set S) ⊔ maximalIdeal S • J := fun a ha ↦ by
    obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp
      (hs_map ▸ Ideal.mem_map_of_mem π ha)
    rw [show a = b + (a - b) by ring]
    exact Submodule.add_mem_sup hb
      (by simpa [Ideal.smul_eq_mul] using hI (Ideal.Quotient.eq.mp hba.symm))
  have hJ_eq : J = Ideal.span (s : Set S) := le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
    hfg (ringJacobson_eq_maximalIdeal (R := S)).ge hJ_le) hs_le
  calc
    J.spanFinrank = (Ideal.span (s : Set S)).spanFinrank := by rw [hJ_eq]
    _ ≤ (s : Set S).ncard := Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ t.attach.card := Finset.card_image_le
    _ = (J.map π).spanFinrank := by rw [Finset.card_attach, ht_card]

/-- **Powers of the maximal ideal in a quotient of a regular local ring** (Maitra 2022, Remark 2.2):
if `(S, 𝔫)` is a regular local ring of embedding dimension `n`, `I ≤ 𝔫 ^ (s + 1)`, and `i ≤ s`, then
the maximal ideal `𝔪` of `S ⧸ I` satisfies `μ(𝔪^i) = Nat.choose (n + i - 1) i`. -/
theorem spanFinrank_maximalIdeal_pow_quotient
    {S : Type*} [CommRing S] [IsRegularLocalRing S] {I : Ideal S} [IsLocalRing (S ⧸ I)]
    {s i : ℕ} (hI : I ≤ maximalIdeal S ^ (s + 1)) (his : i ≤ s) :
    (maximalIdeal (S ⧸ I) ^ i).spanFinrank =
      Nat.choose ((maximalIdeal S).spanFinrank + i - 1) i := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, spanFinrank_map_quotient_eq_of_le_maximalIdeal_mul (IsNoetherian.noetherian _)
      (by rw [← pow_succ']; exact hI.trans (Ideal.pow_le_pow_right (Nat.succ_le_succ his))),
    spanFinrank_maximalIdeal_pow]

end MaximalIdealPowers

/-! ### 3. Maitra's `Tor₁(𝔪^s, k)` formula via the Eagon–Northcott complex -/

section PowerTor

private def hankelMatrix {A : Type*} [CommRing A] {n s : ℕ} (z : Fin n → A) :
    Matrix (Fin s) (Fin (n + s - 1)) A :=
  fun i j ↦ if h : i.1 ≤ j.1 ∧ j.1 - i.1 < n then z ⟨j.1 - i.1, h.2⟩ else 0

private lemma hankelMatrix_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {n s : ℕ} (z : Fin n → A) :
    (hankelMatrix (s := s) z).map φ = hankelMatrix (s := s) (φ ∘ z) := by
  ext i j; simp only [Matrix.map_apply, hankelMatrix, Function.comp_apply]; split_ifs <;> simp

private lemma strictMono_perm_eq_one {s : ℕ} {σ : Equiv.Perm (Fin s)} (h : StrictMono σ) :
    σ = 1 := by
  suffices ∀ k : ℕ, ∀ i : Fin s, i.1 = k → σ i = i by ext i; exact congrArg Fin.val (this i.1 i rfl)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi; subst hi
    have hge : i.1 ≤ (σ i).1 := by
      by_contra hlt; push Not at hlt
      have h1 : σ (σ i) < σ i := h hlt; rw [ih (σ i).1 hlt (σ i) rfl] at h1; exact lt_irrefl _ h1
    have hle : (σ i).1 ≤ i.1 := by
      by_contra hgt; push Not at hgt; let j : Fin s := σ.symm i
      have hji : j < i := by
        by_contra hge'; push Not at hge'
        rcases eq_or_lt_of_le hge' with heq | hlt'
        · have h1 : σ j = i := σ.apply_symm_apply i; rw [← heq] at h1; rw [h1] at hgt
          exact lt_irrefl _ hgt
        · have h1 : σ i < σ j := h hlt'; rw [σ.apply_symm_apply i] at h1; omega
      have hσj := ih j.1 hji j rfl; rw [σ.apply_symm_apply i] at hσj; exact ne_of_lt hji hσj.symm
    exact Fin.ext (le_antisymm hle hge)

private lemma strictMono_of_max_sum_mul {s : ℕ} {f : Fin s → ℕ} (hf : StrictMono f)
    {τ : Equiv.Perm (Fin s)}
    (hmax : ∀ ρ : Equiv.Perm (Fin s), ∑ a : Fin s, (ρ a).1 * f a ≤ ∑ a : Fin s, (τ a).1 * f a) :
    StrictMono τ := by
  intro a b hab; by_contra hle
  have hgt : τ b < τ a :=
    lt_of_le_of_ne (not_lt.mp hle) (fun heq ↦ ne_of_lt hab (τ.injective heq.symm))
  let τ₁ : Equiv.Perm (Fin s) := (Equiv.swap a b).trans τ
  have hsplit : ∀ ρ : Equiv.Perm (Fin s), ∑ x : Fin s, (ρ x).1 * f x = (ρ a).1 * f a +
      (ρ b).1 * f b + ∑ x ∈ (Finset.univ.erase a).erase b, (ρ x).1 * f x := fun ρ ↦ by
    have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hba, add_assoc]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, (τ x).1 * f x =
      ∑ x ∈ (Finset.univ.erase a).erase b, (τ₁ x).1 * f x :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp [τ₁, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1]
  have hlt : ∑ x : Fin s, (τ x).1 * f x < ∑ x : Fin s, (τ₁ x).1 * f x := by
    rw [hsplit τ, hsplit τ₁, hrest, show τ₁ a = τ b by simp [τ₁], show τ₁ b = τ a by simp [τ₁]]
    have hfab := hf hab; have hτba : (τ b).1 < (τ a).1 := hgt
    have hmul : (τ a).1 * f a + (τ b).1 * f b < (τ b).1 * f a + (τ a).1 * f b := by nlinarith
    omega
  exact not_lt_of_ge (hmax τ₁) hlt

private lemma sum_mul_lt_of_perm_ne_one {s : ℕ} {f : Fin s → ℕ} (hf : StrictMono f)
    {σ : Equiv.Perm (Fin s)} (hσ : σ ≠ 1) :
    ∑ a : Fin s, (σ a).1 * f a < ∑ a : Fin s, a.1 * f a := by
  classical
  obtain ⟨τ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin s)))
    (fun ρ ↦ ∑ a : Fin s, (ρ a).1 * f a) ⟨1, Finset.mem_univ 1⟩
  have hτ₀ : τ₀ = 1 :=
    strictMono_perm_eq_one (strictMono_of_max_sum_mul hf fun ρ ↦ hmax ρ (Finset.mem_univ ρ))
  by_contra hge
  exact hσ (strictMono_perm_eq_one (strictMono_of_max_sum_mul hf fun ρ ↦
    (hmax ρ (Finset.mem_univ ρ)).trans (by rw [hτ₀]; exact not_lt.mp hge)))

private lemma range_enDiffZero_hankelMatrix {A : Type*} [CommRing A] {n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s) (z : Fin n → A) :
    LinearMap.range (Matrix.enDiffZero (hankelMatrix (s := s) z)) =
      Ideal.span (Set.range z) ^ s := by
  classical
  let L := hankelMatrix (s := s) z
  let J := Ideal.span (Set.range z)
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; rw [Matrix.enDiffZero_def]
    refine Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (v p) ?_
    rw [Matrix.det_apply]; refine Ideal.sum_mem _ fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; refine Ideal.mul_mem_left _ _ ?_
    have hprod : ∀ t : Finset (Fin s),
        ∏ a ∈ t, (L.submatrix id (p.1.1.orderEmbOfFin (by simpa using p.2.1))) (σ a) a ∈
          J ^ t.card := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        refine Ideal.mul_mem_mul ?_ ih
        simp only [Matrix.submatrix_apply, id_eq, L, hankelMatrix]
        split_ifs
        · exact Ideal.subset_span ⟨_, rfl⟩
        · exact zero_mem J
    simpa [Fintype.card_fin] using hprod Finset.univ
  · have hpow_span :
        J ^ s = Ideal.span { a : A | ∃ k : Fin s → Fin n, ∏ t : Fin s, z (k t) = a } := by
      clear hn hs L; induction s with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]; refine le_antisymm (fun x _ ↦ ?_) le_top
        have h1 : (1 : A) ∈
            Ideal.span { a : A | ∃ k : Fin 0 → Fin n, ∏ t : Fin 0, z (k t) = a } :=
          Ideal.subset_span ⟨Fin.elim0, by simp⟩
        have hx := Ideal.mul_mem_left _ x h1; rwa [mul_one] at hx
      | succ m ih =>
        rw [pow_succ', ih, Ideal.span_mul_span]
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
          exact Ideal.subset_span ⟨Fin.cons i k, by rw [Fin.prod_univ_succ]; simp⟩
        · rintro _ ⟨k, rfl⟩; rw [Fin.prod_univ_succ]
          exact Ideal.subset_span ⟨z (k 0), ⟨k 0, rfl⟩, ∏ t : Fin m, z (k t.succ),
            ⟨fun t ↦ k t.succ, rfl⟩, rfl⟩
    rw [hpow_span, Ideal.span_le]; rintro _ ⟨k, rfl⟩
    suffices hmono : ∀ (M : ℕ) (k : Fin s → Fin n), Monotone k →
        s * n ^ 2 - ∑ t : Fin s, (k t).1 ^ 2 ≤ M →
        ∏ t : Fin s, z (k t) ∈ LinearMap.range (Matrix.enDiffZero L) by
      rw [← Equiv.prod_comp (Tuple.sort k) (fun t ↦ z (k t))]
      exact hmono _ (k ∘ Tuple.sort k) (Tuple.monotone_sort k) le_rfl
    intro M; induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro k hk hM
      let emb : Fin s ↪o Fin (n + s - 1) :=
        ⟨⟨fun t ↦ ⟨(k t).1 + t.1, by have := (k t).2; have := t.2; omega⟩,
          fun a b hab ↦ Fin.ext (by
            have hval : (k a).1 + a.1 = (k b).1 + b.1 := Fin.mk.inj hab; by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hk hlt.le; omega
            · have := hk hgt.le; omega)⟩,
          fun {a b} ↦ ⟨fun hle ↦ by
            by_contra hgt; have := hk (le_of_not_ge hgt)
            change (k a).1 + a.1 ≤ (k b).1 + b.1 at hle; omega,
            fun hle ↦ Nat.add_le_add (hk hle) hle⟩⟩
      let Sset : Finset (Fin (n + s - 1)) := Finset.univ.image emb
      have hcard : Sset.card = s := by
        rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
      have hemb_eq : Sset.orderEmbOfFin hcard = emb :=
        (Finset.orderEmbOfFin_unique' hcard fun t ↦
          Finset.mem_image_of_mem emb (Finset.mem_univ t)).symm
      have hdet_mem : (L.submatrix id emb).det ∈ LinearMap.range (Matrix.enDiffZero L) := by
        refine ⟨Pi.single (⟨(Sset, 0), ⟨by simp [hcard], by simp⟩⟩ :
          Matrix.ENIndex s (n + s - 1) 1) 1, ?_⟩
        rw [Matrix.enDiffZero_single, one_mul]
        exact congrArg Matrix.det (congrArg (L.submatrix id) (congrArg DFunLike.coe hemb_eq))
      have hdet_split : (L.submatrix id emb).det = (∏ t : Fin s, z (k t)) +
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin s)),
            (Equiv.Perm.sign σ) • ∏ a : Fin s, L (σ a) (emb a) := by
        rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin s)))]
        congr 1; simp only [Equiv.Perm.sign_one, one_smul, Matrix.submatrix_apply, id_eq,
          Equiv.Perm.one_apply]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have ha1 : a.1 ≤ (emb a).1 := by change a.1 ≤ (k a).1 + a.1; omega
        have ha2 : (emb a).1 - a.1 < n := by
          change (k a).1 + a.1 - a.1 < n; have := (k a).2; omega
        simp only [L, hankelMatrix, ha1, ha2, and_self, ↓reduceDIte]
        exact congrArg z (Fin.ext (by change (k a).1 + a.1 - a.1 = (k a).1; omega))
      have hsq_exp : ∀ (g : Fin s → ℕ) (u : Fin s → ℕ), (∀ a, u a ≤ (emb a).1) →
          (∀ a, g a = (emb a).1 - u a) → ((∑ a : Fin s, g a ^ 2 : ℕ) : ℤ) =
            ∑ a : Fin s, ((emb a).1 : ℤ) ^ 2 + ∑ a : Fin s, (u a : ℤ) ^ 2 -
              2 * ∑ a : Fin s, (u a : ℤ) * ((emb a).1 : ℤ) := fun g u hle hdef ↦ by
        have ht : ∀ a : Fin s, (g a : ℤ) ^ 2 = ((emb a).1 : ℤ) ^ 2 + (u a : ℤ) ^ 2 -
            2 * (u a : ℤ) * ((emb a).1 : ℤ) := fun a ↦ by
          rw [hdef a, Nat.cast_sub (hle a)]; ring
        simp_rw [Nat.cast_sum, Nat.cast_pow, ht, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
      have hrest_mem : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin s)),
          (Equiv.Perm.sign σ) • ∏ a : Fin s, L (σ a) (emb a) ∈
          LinearMap.range (Matrix.enDiffZero L) := by
        refine Submodule.sum_mem _ fun σ hσ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]
        by_cases hall : ∀ a : Fin s, (σ a).1 ≤ (emb a).1 ∧ (emb a).1 - (σ a).1 < n
        · let kσ : Fin s → Fin n := fun a ↦ ⟨(emb a).1 - (σ a).1, (hall a).2⟩
          have hprod_eq : ∏ a : Fin s, L (σ a) (emb a) = ∏ a : Fin s, z (kσ a) :=
            Finset.prod_congr rfl fun a _ ↦ by simp [L, hankelMatrix, hall a, kσ]
          rw [hprod_eq, ← Equiv.prod_comp (Tuple.sort kσ) (fun a ↦ z (kσ a))]
          have hW_lt : ∑ a : Fin s, (k a).1 ^ 2 < ∑ a : Fin s, (kσ a).1 ^ 2 := by
            have hrearrZ : (∑ a : Fin s, ((σ a).1 : ℤ) * ((emb a).1 : ℤ)) <
                ∑ a : Fin s, (a.1 : ℤ) * ((emb a).1 : ℤ) := by
              exact_mod_cast sum_mul_lt_of_perm_ne_one (f := fun a : Fin s ↦ (emb a).1)
                (fun a b hab ↦ emb.strictMono hab) (Finset.mem_erase.mp hσ).1
            have hsq_perm : ∑ a : Fin s, ((σ a).1 : ℤ) ^ 2 = ∑ a : Fin s, (a.1 : ℤ) ^ 2 :=
              Equiv.sum_comp σ (fun a : Fin s ↦ (a.1 : ℤ) ^ 2)
            have hLHS := hsq_exp (fun a ↦ (k a).1) (fun a ↦ a.1)
              (fun a ↦ by change a.1 ≤ (k a).1 + a.1; omega)
              (fun a ↦ by change (k a).1 = (k a).1 + a.1 - a.1; omega)
            have hRHS := hsq_exp (fun a ↦ (kσ a).1) (fun a ↦ (σ a).1)
              (fun a ↦ (hall a).1) (fun _ ↦ rfl)
            have hltZ : ((∑ a : Fin s, (k a).1 ^ 2 : ℕ) : ℤ) <
                ((∑ a : Fin s, (kσ a).1 ^ 2 : ℕ) : ℤ) := by rw [hLHS, hRHS, hsq_perm]; linarith
            exact_mod_cast hltZ
          have hW_sort : ∑ a : Fin s, ((kσ ∘ Tuple.sort kσ) a).1 ^ 2 = ∑ a : Fin s, (kσ a).1 ^ 2 :=
            Equiv.sum_comp (Tuple.sort kσ) (fun a : Fin s ↦ (kσ a).1 ^ 2)
          have hW_bound : ∑ a : Fin s, (kσ a).1 ^ 2 ≤ s * n ^ 2 :=
            (Finset.sum_le_sum fun a _ ↦
              Nat.pow_le_pow_left (le_of_lt (kσ a).2) 2).trans_eq (by simp)
          exact Submodule.smul_mem _ _ (ih _ (by rw [hW_sort]; omega)
            (kσ ∘ Tuple.sort kσ) (Tuple.monotone_sort kσ) le_rfl)
        · push Not at hall; obtain ⟨a, ha⟩ := hall
          have h0 : L (σ a) (emb a) = 0 := by
            simp only [L, hankelMatrix]; split_ifs with h
            · exact (not_lt.mpr (ha h.1) h.2).elim
            · rfl
          rw [Finset.prod_eq_zero (Finset.mem_univ a) h0, mul_zero]; exact zero_mem _
      have hsub := sub_mem hdet_mem hrest_mem; rwa [hdet_split, add_sub_cancel_right] at hsub

private lemma card_enIndex_one {n s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (Matrix.ENIndex s (n + s - 1) 1) = Nat.choose (n + s - 1) s := by
  let e : Matrix.ENIndex s (n + s - 1) 1 ≃ { J : Finset (Fin (n + s - 1)) // J.card = s } :=
    ⟨fun p ↦ ⟨p.1.1, by have := p.2.1; omega⟩,
      fun J ↦ ⟨(J.1, 0), ⟨by dsimp; rw [J.2], by simp⟩⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦
        (Finset.sum_eq_zero_iff.mp (by simpa using p.2.2) i (Finset.mem_univ i)).symm)),
      fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hpow : Finset.univ.filter (fun J : Finset (Fin (n + s - 1)) ↦ J.card = s) =
      Finset.powersetCard s (Finset.univ : Finset (Fin (n + s - 1))) := by ext J; simp
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_enIndex_two {n s : ℕ} (hs : 1 ≤ s) :
    Fintype.card (Matrix.ENIndex s (n + s - 1) 2) = s * Nat.choose (n + s - 1) (s + 1) := by
  classical
  have hex_of : ∀ p : Matrix.ENIndex s (n + s - 1) 2, ∃ t : Fin s, p.1.2 t ≠ 0 := fun p ↦ by
    by_contra hall; push Not at hall
    have h0 : ∑ t : Fin s, p.1.2 t = 0 := Finset.sum_eq_zero fun t _ ↦ hall t
    have h1 : ∑ t : Fin s, p.1.2 t = 1 := p.2.2; omega
  let e : Matrix.ENIndex s (n + s - 1) 2 ≃
      Fin s × { J : Finset (Fin (n + s - 1)) // J.card = s + 1 } :=
    { toFun := fun p ↦ (Classical.choose (hex_of p), ⟨p.1.1, by have := p.2.1; omega⟩)
      invFun := fun x ↦ ⟨(x.2.1, Pi.single x.1 1), ⟨by dsimp; rw [x.2.2], by simp⟩⟩
      left_inv := fun p ↦ by
        let t₀ := Classical.choose (hex_of p)
        have ht₀ : p.1.2 t₀ ≠ 0 := Classical.choose_spec (hex_of p)
        apply Subtype.ext; dsimp only; refine Prod.ext rfl (funext fun t ↦ ?_)
        have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := p.1.2) (Finset.mem_univ t₀)
        rw [show ∑ i : Fin s, p.1.2 i = 1 from p.2.2] at hsplit
        have hval : p.1.2 t₀ = 1 := by omega
        have hrest : ∑ i ∈ Finset.univ.erase t₀, p.1.2 i = 0 := by omega
        by_cases htt₀ : t = t₀
        · subst htt₀; simp [t₀, hval]
        · have hpt : p.1.2 t = 0 :=
            Finset.sum_eq_zero_iff.mp hrest t (Finset.mem_erase.mpr ⟨htt₀, Finset.mem_univ t⟩)
          rw [hpt]; exact Pi.single_eq_of_ne htt₀ 1
      right_inv := fun ⟨t, J⟩ ↦ by
        dsimp only; refine Prod.ext ?_ (Subtype.ext rfl)
        have hne := Classical.choose_spec (hex_of ⟨(J.1, Pi.single t 1),
          ⟨by dsimp; rw [J.2], by simp⟩⟩)
        by_contra hne'; exact hne (Pi.single_eq_of_ne hne' 1) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  have hpow : Finset.univ.filter (fun J : Finset (Fin (n + s - 1)) ↦ J.card = s + 1) =
      Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin (n + s - 1))) := by ext J; simp
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def hankelDiffIntCoeff {n s : ℕ}
    (p : Matrix.ENIndex s (n + s - 1) 2) (q : Matrix.ENIndex s (n + s - 1) 1) (j : Fin n) : ℤ :=
  ∑ t : Fin s, if 0 < p.1.2 t then
    ∑ a ∈ p.1.1,
      if p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 t (p.1.2 t - 1) = q.1.2 ∧
          t.1 ≤ a.1 ∧ a.1 - t.1 = j.1 then Matrix.enSign p.1.1 a else 0
  else 0

private lemma enDiffCoeff_hankelMatrix_zero {A : Type*} [CommRing A] {n s : ℕ} (z : Fin n → A)
    (p : Matrix.ENIndex s (n + s - 1) 2) (q : Matrix.ENIndex s (n + s - 1) 1) :
    Matrix.enDiffCoeff (hankelMatrix (s := s) z) 0 p q =
      ∑ j : Fin n, (hankelDiffIntCoeff p q j : A) * z j := by
  classical
  simp only [Matrix.enDiffCoeff_def, hankelDiffIntCoeff, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : 0 < p.1.2 t
  · simp only [ht, ↓reduceIte, Int.cast_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hcond : p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 t (p.1.2 t - 1) = q.1.2
    · simp only [hcond, true_and, ↓reduceIte, hankelMatrix]
      by_cases hta : t.1 ≤ a.1 ∧ a.1 - t.1 < n
      · simp only [hta]; rw [Finset.sum_eq_single ⟨a.1 - t.1, hta.2⟩]
        · simp
        · intro j _ hj; simp [show a.1 - t.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · simp only [hta, ↓reduceDIte, mul_zero]; symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hfail : ¬ (t.1 ≤ a.1 ∧ a.1 - t.1 = j.1) := fun ⟨h1, h2⟩ ↦ hta ⟨h1, h2 ▸ j.2⟩
        simp [hfail]
    · simp only [hcond, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hfail : ¬ (p.1.1.erase a = q.1.1 ∧ Function.update p.1.2 t (p.1.2 t - 1) = q.1.2 ∧
          t.1 ≤ a.1 ∧ a.1 - t.1 = j.1) := fun h ↦ hcond ⟨h.1, h.2.1⟩
      simp [hfail]
  · simp [ht]

private lemma height_eq_of_radical_eq {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.radical = J) : I.height = J.height := by
  have hmin : I.minimalPrimes = J.minimalPrimes := by
    rw [← h]; ext P
    exact ⟨fun ⟨⟨hP, hIP⟩, hm⟩ ↦ ⟨⟨hP, hP.radical_le_iff.mpr hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hm ⟨hQ, hQ.radical_le_iff.mp hIQ⟩ hQP⟩,
      fun ⟨⟨hP, hIP⟩, hm⟩ ↦ ⟨⟨hP, hP.radical_le_iff.mp hIP⟩,
        fun Q ⟨hQ, hIQ⟩ hQP ↦ hm ⟨hQ, hQ.radical_le_iff.mpr hIQ⟩ hQP⟩⟩
  rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes, hmin]

private lemma le_height_and_isPrime_span_range_X {k : Type u} [Field k] (n : ℕ) :
    (n : ℕ∞) ≤
        (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))).height ∧
      (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))).IsPrime := by
  classical
  let P := MvPolynomial (Fin n) k
  let φ : Fin (n + 1) → (P →+* P) := fun j ↦
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin n ↦ if i.1 < j.1 then 0 else MvPolynomial.X i)
  let p : Fin (n + 1) → Ideal P := fun j ↦ RingHom.ker (φ j)
  have hp_prime : ∀ j : Fin (n + 1), (p j).IsPrime := fun j ↦ RingHom.ker_isPrime (φ j)
  have hφ_X : ∀ (j : Fin (n + 1)) (i : Fin n),
      φ j (MvPolynomial.X i) = if i.1 < j.1 then 0 else MvPolynomial.X i := fun j i ↦
    MvPolynomial.eval₂Hom_X' MvPolynomial.C _ i
  have hφ_C : ∀ (j : Fin (n + 1)) (c : k), φ j (MvPolynomial.C c) = MvPolynomial.C c := fun j c ↦
    MvPolynomial.eval₂Hom_C MvPolynomial.C _ c
  have hp_mem_X : ∀ (j : Fin (n + 1)) (i : Fin n), MvPolynomial.X i ∈ p j ↔ i.1 < j.1 := by
    intro j i; change φ j (MvPolynomial.X i) = 0 ↔ i.1 < j.1; rw [hφ_X]
    by_cases h : i.1 < j.1
    · simp [h]
    · simp only [h, ↓reduceIte, iff_false]; exact MvPolynomial.X_ne_zero i
  have hp_eq_span : ∀ j : Fin (n + 1),
      p j = Ideal.span { MvPolynomial.X i | (i : Fin n) (_ : i.1 < j.1) } := fun j ↦ by
    apply le_antisymm
    · intro f hf; rw [RingHom.mem_ker] at hf
      rw [show f = f - φ j f by rw [hf, sub_zero], MvPolynomial.as_sum f, map_sum,
        ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun d _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, hφ_C]; simp_rw [map_pow, hφ_X]
      by_cases hex : ∃ i : Fin n, i.1 < j.1 ∧ 0 < d i
      · obtain ⟨i, hij, hdi⟩ := hex
        have hprod0 : (∏ x ∈ d.support,
            (if x.1 < j.1 then (0 : P) else MvPolynomial.X x) ^ d x) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (ne_of_gt hdi)) (by
            have h0 : (if i.1 < j.1 then (0 : P) else MvPolynomial.X i) = 0 := by simp [hij]
            rw [h0, zero_pow (ne_of_gt hdi)])
        rw [hprod0, mul_zero, sub_zero]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hdi)
        have hmem_pow : (MvPolynomial.X i : P) ^ d i ∈
            Ideal.span { MvPolynomial.X t | (t : Fin n) (_ : t.1 < j.1) } := by
          rw [hm, pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hij, rfl⟩)
        rw [← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr (ne_of_gt hdi))]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hmem_pow)
      · push Not at hex
        have hprod_eq : (∏ x ∈ d.support,
            (if x.1 < j.1 then (0 : P) else MvPolynomial.X x) ^ d x) =
            ∏ x ∈ d.support, MvPolynomial.X x ^ d x :=
          Finset.prod_congr rfl fun x hx ↦ by
            have hdx_pos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
            have hnot : ¬ x.1 < j.1 := fun hlt ↦ by have := hex x hlt; omega
            simp [hnot]
        rw [hprod_eq, sub_self]; exact zero_mem _
    · rw [Ideal.span_le]; rintro _ ⟨i, hij, rfl⟩; exact (hp_mem_X j i).mpr hij
  have hp_last : p (Fin.last n) = Ideal.span (Set.range (MvPolynomial.X : Fin n → P)) := by
    rw [hp_eq_span]; congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.val_last]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, i.2, hi⟩⟩
  have hstrict : StrictMono (fun j : Fin (n + 1) ↦ (⟨p j, hp_prime j⟩ : PrimeSpectrum P)) := by
    intro a b hab; refine lt_of_le_of_ne ?_ ?_
    · change p a ≤ p b; rw [hp_eq_span a, hp_eq_span b]
      refine Ideal.span_mono ?_; rintro _ ⟨i, hia, rfl⟩; exact ⟨i, lt_trans hia hab, rfl⟩
    · intro heq
      have hmem : MvPolynomial.X ⟨a.1, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.2)⟩ ∈ p b :=
        (hp_mem_X b _).mpr hab
      have heq' : p a = p b := congrArg PrimeSpectrum.asIdeal heq
      rw [← heq', hp_mem_X] at hmem; exact lt_irrefl _ hmem
  let series : LTSeries (PrimeSpectrum P) :=
    ⟨n, fun j ↦ ⟨p j, hp_prime j⟩, fun j ↦ hstrict (Fin.castSucc_lt_succ (i := j))⟩
  have hle : (series.length : ℕ∞) ≤ Order.height series.last := Order.length_le_height_last
  rw [← PrimeSpectrum.height_eq_orderHeight] at hle
  exact ⟨by simpa [series, RelSeries.last, hp_last] using hle, hp_last ▸ hp_prime (Fin.last n)⟩

private lemma enDiffSucc_hankelMatrix_X_exact {k : Type u} [Field k] {n s : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s) (c : Matrix.ENIndex s (n + s - 1) 2 → k)
    (hker : Matrix.enDiffSucc
      (hankelMatrix (s := s) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))
      0 (fun p ↦ MvPolynomial.C (c p)) = 0) :
    ∀ p : Matrix.ENIndex s (n + s - 1) 2, c p = 0 := by
  classical
  let P := MvPolynomial (Fin n) k
  let L' : Matrix (Fin s) (Fin (n + s - 1)) P := hankelMatrix (s := s) (MvPolynomial.X : Fin n → P)
  obtain ⟨hhtX, hprimeX⟩ := le_height_and_isPrime_span_range_X (k := k) n
  have hI_ht : (((n + s - 1) - s + 1 : ℕ) : ℕ∞) ≤
      ((LinearMap.range L'.transpose.mulVecLin).minorsIdeal s).height := by
    rw [← Matrix.range_enDiffZero, range_enDiffZero_hankelMatrix (by omega) hs,
      height_eq_of_radical_eq (by rw [Ideal.radical_pow _ (by omega), hprimeX.radical]),
      show (n + s - 1) - s + 1 = n by omega]
    exact hhtX
  have hex := Matrix.eagonNorthcott_exact (R := P) (r := s) (n := n + s - 1) (by omega) L' hI_ht
  intro p
  by_cases hn2 : n = 2
  · have hinj : Function.Injective (Matrix.enDiffSucc L' 0) := by
      have h1 := hex.1; rw [show (n + s - 1) - s = 1 by omega] at h1; exact h1
    exact MvPolynomial.C_injective _ _
      ((congrFun (hinj (hker.trans (map_zero _).symm)) p).trans (map_zero _).symm)
  · have hex1 : Function.Exact (Matrix.enDiffSucc L' 1) (Matrix.enDiffSucc L' 0) :=
      hex.2 ⟨1, by omega⟩
    obtain ⟨u, hu⟩ := (hex1 (fun p ↦ MvPolynomial.C (c p))).mp hker
    have hcc := congrArg (MvPolynomial.constantCoeff (σ := Fin n) (R := k)) (congrFun hu p)
    have hcc_coeff : ∀ w : Matrix.ENIndex s (n + s - 1) 3,
        MvPolynomial.constantCoeff (Matrix.enDiffCoeff L' 1 w p) = 0 := fun w ↦ by
      rw [Matrix.enDiffCoeff_def, map_sum]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with ht
      · rw [map_sum]; refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hc
        · rw [map_mul]
          have hL0 : MvPolynomial.constantCoeff (L' t a) = 0 := by
            simp only [L', hankelMatrix]; split_ifs
            · exact MvPolynomial.constantCoeff_X (R := k) _
            · exact map_zero _
          rw [hL0, mul_zero]
        · exact map_zero _
      · exact map_zero _
    rw [Matrix.enDiffSucc_def, map_sum] at hcc
    have hsum0 : ∑ w : Matrix.ENIndex s (n + s - 1) 3,
        MvPolynomial.constantCoeff (u w * Matrix.enDiffCoeff L' 1 w p) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by rw [map_mul, hcc_coeff w, mul_zero]
    rw [hsum0] at hcc; simpa [MvPolynomial.constantCoeff_C] using hcc.symm

private lemma coeff_mem_maximalIdeal_of_enDiffSucc_mem_sq
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s)
    {y : Fin n → S} (hy_max : ∀ j, y j ∈ maximalIdeal S)
    (hy_li : LinearIndependent (ResidueField S)
      (fun j ↦ (maximalIdeal S).toCotangent ⟨y j, hy_max j⟩))
    (α : Matrix.ENIndex s (n + s - 1) 2 → S)
    (hmem : ∀ q : Matrix.ENIndex s (n + s - 1) 1,
      ∑ p : Matrix.ENIndex s (n + s - 1) 2,
        α p * Matrix.enDiffCoeff (hankelMatrix (s := s) y) 0 p q ∈ maximalIdeal S ^ 2) :
    ∀ p : Matrix.ENIndex s (n + s - 1) 2, α p ∈ maximalIdeal S := by
  classical
  have hcoeff_mem : ∀ (q : Matrix.ENIndex s (n + s - 1) 1) (j : Fin n),
      ∑ p : Matrix.ENIndex s (n + s - 1) 2, α p * (hankelDiffIntCoeff p q j : S) ∈
        maximalIdeal S := fun q j ↦ by
    have hq := hmem q
    simp_rw [enDiffCoeff_hankelMatrix_zero, Finset.mul_sum] at hq; rw [Finset.sum_comm] at hq
    have hq' : ∑ t : Fin n, (∑ p : Matrix.ENIndex s (n + s - 1) 2,
        α p * (hankelDiffIntCoeff p q t : S)) * y t ∈ maximalIdeal S ^ 2 := by
      convert hq using 2 with t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hcot0 : ∑ t : Fin n, residue S (∑ p : Matrix.ENIndex s (n + s - 1) 2,
        α p * (hankelDiffIntCoeff p q t : S)) •
        (maximalIdeal S).toCotangent ⟨y t, hy_max t⟩ = 0 := by
      have hterm : ∀ t : Fin n, residue S (∑ p : Matrix.ENIndex s (n + s - 1) 2,
          α p * (hankelDiffIntCoeff p q t : S)) • (maximalIdeal S).toCotangent ⟨y t, hy_max t⟩ =
          (maximalIdeal S).toCotangent ⟨(∑ p, α p * (hankelDiffIntCoeff p q t : S)) * y t,
            Ideal.mul_mem_left _ _ (hy_max t)⟩ := fun t ↦ by
        change algebraMap S (ResidueField S) _ • _ = _; rw [algebraMap_smul, ← map_smul]; rfl
      simp_rw [hterm, ← map_sum, Ideal.toCotangent_eq_zero]; simpa [Submodule.coe_sum] using hq'
    exact (IsLocalRing.residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hy_li _ hcot0 j)
  let _ : Field (S ⧸ maximalIdeal S) := Ideal.Quotient.field (maximalIdeal S)
  let c : Matrix.ENIndex s (n + s - 1) 2 → (S ⧸ maximalIdeal S) :=
    fun p ↦ Ideal.Quotient.mk (maximalIdeal S) (α p)
  have hv_ker : Matrix.enDiffSucc
      (hankelMatrix (s := s) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (S ⧸ maximalIdeal S)))
      0 (fun p ↦ MvPolynomial.C (c p)) = 0 := by
    funext q; rw [Matrix.enDiffSucc_def, Pi.zero_apply]
    simp_rw [enDiffCoeff_hankelMatrix_zero, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum_eq : ∑ p : Matrix.ENIndex s (n + s - 1) 2,
        MvPolynomial.C (c p) * ((hankelDiffIntCoeff p q j :
          MvPolynomial (Fin n) (S ⧸ maximalIdeal S)) * MvPolynomial.X j) =
        MvPolynomial.C (Ideal.Quotient.mk (maximalIdeal S)
          (∑ p : Matrix.ENIndex s (n + s - 1) 2, α p * (hankelDiffIntCoeff p q j : S))) *
          MvPolynomial.X j := by
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by
        rw [map_mul, map_intCast, map_mul, map_intCast]; simp [c, mul_assoc]
    rw [hsum_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (hcoeff_mem q j), map_zero, zero_mul]
  intro p
  exact Ideal.Quotient.eq_zero_iff_mem.mp (enDiffSucc_hankelMatrix_X_exact hn hs c hv_ker p)

private lemma spanFinrank_eq_card_of_minimal_gen {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Fintype ι] (Z : Submodule R M) (hfg : Z.FG)
    (gen : ι → Z) (hspan : Submodule.span R (Set.range gen) = ⊤)
    (hmin : ∀ r : ι → R, ∑ t, r t • gen t = 0 → ∀ t, r t ∈ maximalIdeal R) :
    Z.spanFinrank = Fintype.card ι := by
  classical
  let kR := R ⧸ maximalIdeal R
  let qZ : Z →ₗ[R] (Z ⧸ (maximalIdeal R • (⊤ : Submodule R Z))) := Submodule.mkQ _
  let gen_bar : ι → (Z ⧸ (maximalIdeal R • (⊤ : Submodule R Z))) := fun t ↦ qZ (gen t)
  have hgen_bar_span : ⊤ ≤ Submodule.span kR (Set.range gen_bar) := fun x _ ↦ by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨r, hr⟩ :=
      (Submodule.mem_span_range_iff_exists_fun R).mp (hspan ▸ Submodule.mem_top : z ∈ _)
    change qZ z ∈ _; rw [← hr, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ (Ideal.Quotient.mk (maximalIdeal R) (r t))
        (Submodule.subset_span (Set.mem_range_self t))
  have hgen_bar_li : LinearIndependent kR gen_bar := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    choose r hr using fun t ↦ Ideal.Quotient.mk_surjective (f t)
    have hmem_mZ : ∑ t, r t • gen t ∈ maximalIdeal R • Submodule.span R (Set.range gen) := by
      rw [hspan]
      have h1 : qZ (∑ t, r t • gen t) = 0 := by
        rw [map_sum, ← hf]; exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, ← hr t]; rfl
      exact (Submodule.Quotient.mk_eq_zero _).mp h1
    obtain ⟨μ, hμ_max, hμ_eq⟩ : ∃ μ : ι → R, (∀ t, μ t ∈ maximalIdeal R) ∧
        ∑ t, μ t • gen t = ∑ t, r t • gen t :=
      Submodule.smul_induction_on hmem_mZ
        (fun a ha x hx ↦ by
          obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
          refine ⟨fun t ↦ a * u t, fun t ↦ Ideal.mul_mem_right _ _ ha, ?_⟩
          rw [← hu, Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ ↦ mul_smul a (u t) (gen t))
        (fun _ _ ⟨μ₁, hμ₁, hx'⟩ ⟨μ₂, hμ₂, hy'⟩ ↦ ⟨fun t ↦ μ₁ t + μ₂ t,
          fun t ↦ add_mem (hμ₁ t) (hμ₂ t),
          by simp only [add_smul, Finset.sum_add_distrib, hx', hy']⟩)
    have hdiff_max := hmin (fun t ↦ r t - μ t)
      (by simp only [sub_smul, Finset.sum_sub_distrib, hμ_eq, sub_self])
    intro t; rw [← hr t, Ideal.Quotient.eq_zero_iff_mem]
    have := add_mem (hdiff_max t) (hμ_max t); rwa [sub_add_cancel] at this
  rw [spanFinrank_eq_finrank_quotient Z hfg,
    Module.finrank_eq_card_basis (Module.Basis.mk hgen_bar_li hgen_bar_span)]

/-- **Maitra's `Tor₁(𝔪^s, k)` formula** (Maitra 2022, Lemma 2.3 / Proposition 4.5):
if `(S, 𝔫)` is a regular local ring of embedding dimension `n = (maximalIdeal S).spanFinrank`,
`1 ≤ s`, and `I ≤ 𝔫 ^ (s + 1)`, then in the quotient ring `R = S ⧸ I` with maximal ideal `𝔪`,
`length_R(Tor_1^R(𝔪^s, R ⧸ 𝔪)) = s * Nat.choose (n + s - 1) (s + 1) + I.spanFinrank`. -/
theorem length_tor_one_maximalIdeal_pow_quotient
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {I : Ideal S} [IsLocalRing (S ⧸ I)]
    {s : ℕ} (hs : 1 ≤ s) (hI : I ≤ maximalIdeal S ^ (s + 1)) :
    Module.length (S ⧸ I)
      (((Tor (ModuleCat.{u} (S ⧸ I)) 1).obj
        (ModuleCat.of (S ⧸ I) (maximalIdeal (S ⧸ I) ^ s : Ideal (S ⧸ I)))).obj
        (ModuleCat.of (S ⧸ I) ((S ⧸ I) ⧸ maximalIdeal (S ⧸ I)))) =
      ((s * Nat.choose ((maximalIdeal S).spanFinrank + s - 1) (s + 1) +
        I.spanFinrank : ℕ) : ℕ∞) := by
  classical
  let R := S ⧸ I
  let π : S →+* R := Ideal.Quotient.mk I
  have _ : IsNoetherianRing R := Ideal.Quotient.isNoetherianRing I
  set n := (maximalIdeal S).spanFinrank
  by_cases hn0 : n = 0
  · have hmax_bot : maximalIdeal S = ⊥ := by
      obtain ⟨t, ht_card, ht_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
        (IsNoetherian.noetherian (maximalIdeal S))
      rw [show (maximalIdeal S).spanFinrank = 0 from hn0, Finset.card_eq_zero] at ht_card
      rw [← ht_span, ht_card, Finset.coe_empty, Submodule.span_empty]
    have hI_bot : I = ⊥ := le_bot_iff.mp (hI.trans
      (by rw [hmax_bot, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero s)]))
    have hm_bot : maximalIdeal R ^ s = ⊥ := by
      rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, hmax_bot, Ideal.map_bot,
        ← Ideal.zero_eq_bot, zero_pow (by omega)]
    have _ : Subsingleton (maximalIdeal R ^ s : Ideal R) :=
      Submodule.subsingleton_iff_eq_bot.mpr hm_bot
    have _ : Subsingleton (((Tor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R (maximalIdeal R ^ s : Ideal R))).obj
        (ModuleCat.of R (R ⧸ maximalIdeal R))) :=
      ModuleCat.subsingleton_of_isZero (IsLocalRing.isZero_tor_one_of_subsingleton _)
    rw [Module.length_eq_zero, hI_bot, Submodule.spanFinrank_bot,
      Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  obtain ⟨y, hy_max, _, hy_span, hy_li⟩ := exists_isRegular_ofFn_maximalIdeal S
  let L : Matrix (Fin s) (Fin (n + s - 1)) S := hankelMatrix (s := s) y
  let L_R : Matrix (Fin s) (Fin (n + s - 1)) R := L.map π
  have hrange_L : LinearMap.range (Matrix.enDiffZero L) = maximalIdeal S ^ s := by
    rw [range_enDiffZero_hankelMatrix hn hs, hy_span]
  have hrange_LR : LinearMap.range (Matrix.enDiffZero L_R) = maximalIdeal R ^ s := by
    change LinearMap.range (Matrix.enDiffZero (L.map π)) = _
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, ← Ideal.map_pow,
      ← hy_span, hankelMatrix_map, range_enDiffZero_hankelMatrix hn hs, Ideal.map_pow,
      Ideal.map_span, Set.range_comp]
  have _ : TauCeti.Ring.IsCohenMacaulay S :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hL_ht : (((n + s - 1) - s + 1 : ℕ) : ℕ∞) ≤
      ((LinearMap.range L.transpose.mulVecLin).minorsIdeal s).height := by
    rw [← Matrix.range_enDiffZero, hrange_L,
      height_eq_of_radical_eq (by
        rw [Ideal.radical_pow _ (by omega), (maximalIdeal.isMaximal S).isPrime.radical])]
    have hht : ((maximalIdeal S).height : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        ← IsRegularLocalRing.spanFinrank_maximalIdeal]
    rw [WithBot.coe_injective hht]; exact_mod_cast (by omega : (n + s - 1) - s + 1 ≤ n)
  have hex_L := Matrix.eagonNorthcott_exact (R := S) (r := s) (n := n + s - 1) (by omega) L hL_ht
  have hker_L : LinearMap.ker (Matrix.enDiffZero L) = LinearMap.range (Matrix.enDiffSucc L 0) := by
    by_cases hn1 : n = 1
    · have hinj : Function.Injective (Matrix.enDiffZero L) := by
        have h1 := hex_L.1; rw [show (n + s - 1) - s = 0 by omega] at h1; exact h1
      have _ : IsEmpty (Matrix.ENIndex s (n + s - 1) 2) := ⟨fun p ↦ by
        have hle := Finset.card_le_univ p.1.1; rw [Fintype.card_fin] at hle; have := p.2.1; omega⟩
      rw [LinearMap.ker_eq_bot.mpr hinj, eq_comm, LinearMap.range_eq_bot]
      ext v q; simp [Matrix.enDiffSucc_def]
    · exact LinearMap.exact_iff.mp (hex_L.2 ⟨0, by omega⟩)
  let E1_R := Matrix.ENIndex s (n + s - 1) 1 → R
  let g : E1_R →ₗ[R] (maximalIdeal R ^ s : Ideal R) :=
    LinearMap.codRestrict (maximalIdeal R ^ s) (Matrix.enDiffZero L_R)
      (fun v ↦ hrange_LR ▸ LinearMap.mem_range_self _ v)
  have hg_surj : Function.Surjective g := fun ⟨a, ha⟩ ↦ by
    obtain ⟨v, hv⟩ := hrange_LR ▸ ha; exact ⟨v, Subtype.ext hv⟩
  let Z1 : Submodule R E1_R := LinearMap.ker g
  have hZ1_eq : Z1 = LinearMap.ker (Matrix.enDiffZero L_R) := by
    ext v; simp [Z1, g, LinearMap.mem_ker]
  have hfg : Function.Exact Z1.subtype g := by rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hZ1_rTensor_zero : Z1.subtype.rTensor (R ⧸ maximalIdeal R) = 0 := by
    have hlen_E1 : Module.length R (E1_R ⊗[R] (R ⧸ maximalIdeal R)) =
        (Nat.choose (n + s - 1) s : ℕ∞) := by
      rw [IsLocalRing.length_tensor_quot_maximalIdeal_eq_spanFinrank,
        ← Module.finrank_eq_spanFinrank_of_free, Module.finrank_pi, card_enIndex_one hs]
    have hlen_ms : Module.length R ((maximalIdeal R ^ s : Ideal R) ⊗[R] (R ⧸ maximalIdeal R)) =
        (Nat.choose (n + s - 1) s : ℕ∞) := by
      rw [IsLocalRing.length_tensor_quot_maximalIdeal_eq_spanFinrank, Submodule.spanFinrank_top,
        spanFinrank_maximalIdeal_pow_quotient hI le_rfl]
    have hker_zero : Module.length R (LinearMap.ker (g.rTensor (R ⧸ maximalIdeal R))) = 0 := by
      have hadd := Module.length_eq_add_of_exact
        (LinearMap.ker (g.rTensor (R ⧸ maximalIdeal R))).subtype (g.rTensor (R ⧸ maximalIdeal R))
        (Submodule.subtype_injective _) (LinearMap.rTensor_surjective _ hg_surj)
        (by rw [LinearMap.exact_iff, Submodule.range_subtype])
      rw [hlen_E1, hlen_ms] at hadd
      cases hK : Module.length R (LinearMap.ker (g.rTensor (R ⧸ maximalIdeal R))) with
      | top => simp [hK] at hadd
      | coe k0 => rw [hK] at hadd; norm_cast at hadd ⊢; omega
    have hinj_k : Function.Injective (g.rTensor (R ⧸ maximalIdeal R)) :=
      LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp
        (Module.length_eq_zero_iff.mp hker_zero))
    apply LinearMap.ext; intro z; apply hinj_k
    have hgf : g.comp Z1.subtype = 0 :=
      LinearMap.range_le_ker_iff.mp (LinearMap.exact_iff.mp hfg).ge
    rw [LinearMap.zero_apply, map_zero, ← LinearMap.rTensor_comp_apply, hgf,
      LinearMap.rTensor_zero, LinearMap.zero_apply]
  let eTor := torOneResidueFieldEquivTensorKerOfFlat Z1.subtype g
    (Submodule.subtype_injective _) hg_surj hfg hZ1_rTensor_zero
  have _ : Module.Finite R Z1 := ⟨IsNoetherian.noetherian ⊤⟩
  rw [eTor.length_eq, IsLocalRing.length_tensor_quot_maximalIdeal_eq_spanFinrank,
    Submodule.spanFinrank_top]; congr 1
  set m := I.spanFinrank
  obtain ⟨c, hc_span⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (IsNoetherian.noetherian I) m).mp le_rfl
  have hc_mem : ∀ j : Fin m, c j ∈ I := fun j ↦ hc_span ▸ Ideal.subset_span ⟨j, rfl⟩
  choose v hv_diff hv_max using fun j : Fin m ↦
    show ∃ v : Matrix.ENIndex s (n + s - 1) 1 → S,
        Matrix.enDiffZero L v = c j ∧ ∀ q, v q ∈ maximalIdeal S from
      Submodule.mul_induction_on
        (show c j ∈ maximalIdeal S * LinearMap.range (Matrix.enDiffZero L) by
          rw [hrange_L, ← pow_succ']; exact hI (hc_mem j))
        (fun r hr a ⟨u, hu⟩ ↦ ⟨r • u, hu ▸ map_smul _ r u, fun q ↦ Ideal.mul_mem_right (u q) _ hr⟩)
        (fun _ _ ⟨vx, hvx, hvx_m⟩ ⟨vy, hvy, hvy_m⟩ ↦
          ⟨vx + vy, by rw [map_add, hvx, hvy], fun q ↦ add_mem (hvx_m q) (hvy_m q)⟩)
  have hpi_diffZero : ∀ u : Matrix.ENIndex s (n + s - 1) 1 → S,
      Matrix.enDiffZero L_R (fun q ↦ π (u q)) = π (Matrix.enDiffZero L u) := fun u ↦ by
    rw [Matrix.enDiffZero_def, Matrix.enDiffZero_def, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul]; congr 1; exact (RingHom.map_det π _).symm
  let genVal : Matrix.ENIndex s (n + s - 1) 2 ⊕ Fin m → E1_R :=
    Sum.elim (fun p q ↦ π (Matrix.enDiffSucc L 0 (Pi.single p 1) q)) (fun j q ↦ π (v j q))
  have hgen_mem : ∀ t, genVal t ∈ Z1 := fun t ↦ by
    rw [hZ1_eq, LinearMap.mem_ker]
    cases t with
    | inl p =>
      dsimp only [genVal, Sum.elim_inl]
      have h0 : Matrix.enDiffZero L (Matrix.enDiffSucc L 0 (Pi.single p 1)) = 0 :=
        LinearMap.congr_fun (Matrix.enDiff_comp_enDiff L 0) (Pi.single p 1)
      rw [hpi_diffZero, h0, map_zero]
    | inr j =>
      dsimp only [genVal, Sum.elim_inr]
      rw [hpi_diffZero, hv_diff j, Ideal.Quotient.eq_zero_iff_mem]; exact hc_mem j
  let gen : Matrix.ENIndex s (n + s - 1) 2 ⊕ Fin m → Z1 := fun t ↦ ⟨genVal t, hgen_mem t⟩
  have hgen_span : Submodule.span R (Set.range gen) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨bBar, hbBar⟩ _
    choose b hb using fun q ↦ Ideal.Quotient.mk_surjective (bBar q)
    have hbBar_eq : bBar = fun q ↦ π (b q) := funext fun q ↦ (hb q).symm
    have hdiff_mem : Matrix.enDiffZero L b ∈ Ideal.span (Set.range c) := by
      have hmemI : Matrix.enDiffZero L b ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hpi_diffZero, ← hbBar_eq]
        exact LinearMap.mem_ker.mp (hZ1_eq ▸ hbBar)
      change Matrix.enDiffZero L b ∈ Submodule.span S (Set.range c); rwa [hc_span]
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hdiff_mem
    obtain ⟨w, hw⟩ : b - ∑ j : Fin m, r j • v j ∈ LinearMap.range (Matrix.enDiffSucc L 0) := by
      rw [← hker_L, LinearMap.mem_ker, map_sub, map_sum]; simp_rw [map_smul, hv_diff]
      rw [hr, sub_self]
    have hw_sum : w = ∑ p : Matrix.ENIndex s (n + s - 1) 2, w p • Pi.single p 1 := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    have hb_eq : (⟨bBar, hbBar⟩ : Z1) =
        ∑ p : Matrix.ENIndex s (n + s - 1) 2, π (w p) • gen (Sum.inl p) +
        ∑ j : Fin m, π (r j) • gen (Sum.inr j) := by
      apply Subtype.ext; ext q; change bBar q = _
      rw [hbBar_eq, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum, Pi.add_apply,
        Finset.sum_apply, Finset.sum_apply]; dsimp only
      have hbw : b q = Matrix.enDiffSucc L 0 w q + (∑ j : Fin m, r j • v j) q :=
        eq_add_of_sub_eq (by simpa [Pi.sub_apply] using (congrFun hw q).symm)
      rw [hbw, map_add]; congr 1
      · conv_lhs => rw [hw_sum, map_sum]
        rw [Finset.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl
      · rw [Finset.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, map_mul]; rfl
    rw [hb_eq]
    exact add_mem (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl p, rfl⟩))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  have hgen_min : ∀ r : Matrix.ENIndex s (n + s - 1) 2 ⊕ Fin m → R,
      ∑ t, r t • gen t = 0 → ∀ t, r t ∈ maximalIdeal R := by
    intro r hsum0
    choose a ha using fun t ↦ Ideal.Quotient.mk_surjective (r t)
    let α : Matrix.ENIndex s (n + s - 1) 2 → S := fun p ↦ a (Sum.inl p)
    let β : Fin m → S := fun j ↦ a (Sum.inr j)
    let w : Matrix.ENIndex s (n + s - 1) 1 → S :=
      ∑ p : Matrix.ENIndex s (n + s - 1) 2, α p • Matrix.enDiffSucc L 0 (Pi.single p 1) +
        ∑ j : Fin m, β j • v j
    have hw_I : ∀ q, w q ∈ I := fun q ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hq := congrFun (congrArg Subtype.val hsum0) q; rw [Fintype.sum_sum_type] at hq
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.coe_add, Submodule.coe_sum,
        Pi.add_apply, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
        gen, genVal, Sum.elim_inl, Sum.elim_inr, ← ha] at hq
      simpa [w, α, β, map_add, map_sum, map_mul] using hq
    have hdiff_w : Matrix.enDiffZero L w = ∑ j : Fin m, β j * c j := by
      simp only [w, map_add, map_sum, map_smul, hv_diff, smul_eq_mul]
      have h0 : ∑ p : Matrix.ENIndex s (n + s - 1) 2,
          α p * Matrix.enDiffZero L (Matrix.enDiffSucc L 0 (Pi.single p 1)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have hcomp : Matrix.enDiffZero L (Matrix.enDiffSucc L 0 (Pi.single p 1)) = 0 :=
            LinearMap.congr_fun (Matrix.enDiff_comp_enDiff L 0) (Pi.single p 1)
          rw [hcomp, mul_zero]
      rw [h0, zero_add]
    have hdiff_mem_nI : ∑ j : Fin m, β j * c j ∈ maximalIdeal S * I := by
      rw [← hdiff_w, Matrix.enDiffZero_def]; refine Ideal.sum_mem _ fun q _ ↦ ?_
      have hdet_ms : (L.submatrix id (q.1.1.orderEmbOfFin (by simpa using q.2.1))).det ∈
          maximalIdeal S ^ s := by
        rw [← hrange_L]; exact ⟨Pi.single q 1, by simp [Matrix.enDiffZero_single]⟩
      rw [mul_comm (w q)]
      exact Ideal.mul_mem_mul (Ideal.pow_le_self (by omega) hdet_ms) (hw_I q)
    have hβ_mem : ∀ j : Fin m, β j ∈ maximalIdeal S := by
      let kS := S ⧸ maximalIdeal S
      let qI : I →ₗ[S] (I ⧸ (maximalIdeal S • (⊤ : Submodule S I))) := Submodule.mkQ _
      let c_bar : Fin m → (I ⧸ (maximalIdeal S • (⊤ : Submodule S I))) := fun j ↦ qI ⟨c j, hc_mem j⟩
      have hc_bar_span : ⊤ ≤ Submodule.span kS (Set.range c_bar) := fun x _ ↦ by
        obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨u', hu'⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp (hc_span.symm ▸ hu)
        have hu_eq : (⟨u, hu⟩ : I) = ∑ j : Fin m, u' j • ⟨c j, hc_mem j⟩ :=
          Subtype.ext (by simp [← hu', smul_eq_mul])
        change qI ⟨u, hu⟩ ∈ _; rw [hu_eq, map_sum]
        exact Submodule.sum_mem _ fun j _ ↦ by
          rw [map_smul]; exact Submodule.smul_mem _ (Ideal.Quotient.mk (maximalIdeal S) (u' j))
            (Submodule.subset_span (Set.mem_range_self j))
      have hc_li : LinearIndependent kS c_bar := linearIndependent_of_top_le_span_of_card_eq_finrank
        hc_bar_span
        (by rw [Fintype.card_fin, ← spanFinrank_eq_finrank_quotient I (IsNoetherian.noetherian I)])
      have hsum_bar : ∑ j : Fin m, Ideal.Quotient.mk (maximalIdeal S) (β j) • c_bar j = 0 := by
        have h1 : ∀ j : Fin m, Ideal.Quotient.mk (maximalIdeal S) (β j) • c_bar j =
            qI ⟨β j * c j, Ideal.mul_mem_left _ _ (hc_mem j)⟩ := fun j ↦ by
          change β j • qI ⟨c j, hc_mem j⟩ = _; rw [← map_smul]; rfl
        simp_rw [h1, ← map_sum]
        change (Submodule.Quotient.mk _ : I ⧸ (maximalIdeal S • (⊤ : Submodule S I))) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨u, hu, hu_eq⟩ : (∑ j : Fin m, β j * c j) ∈
            (maximalIdeal S • (⊤ : Submodule S I)).map I.subtype := by
          rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
        exact (Subtype.ext (by simpa [Submodule.coe_sum] using hu_eq.symm) :
          (∑ j : Fin m, (⟨β j * c j, Ideal.mul_mem_left _ _ (hc_mem j)⟩ : I)) = u) ▸ hu
      intro j
      exact Ideal.Quotient.eq_zero_iff_mem.mp (Fintype.linearIndependent_iff.mp hc_li _ hsum_bar j)
    have hα_mem : ∀ p : Matrix.ENIndex s (n + s - 1) 2, α p ∈ maximalIdeal S := by
      by_cases hn1 : n = 1
      · intro p; have hle := Finset.card_le_univ p.1.1; rw [Fintype.card_fin] at hle
        have := p.2.1; omega
      · refine coeff_mem_maximalIdeal_of_enDiffSucc_mem_sq (by omega) hs hy_max hy_li α fun q ↦ ?_
        have hwq : w q ∈ maximalIdeal S ^ 2 := Ideal.pow_le_pow_right (by omega) (hI (hw_I q))
        have hvq : (∑ j : Fin m, β j • v j) q ∈ maximalIdeal S ^ 2 := by
          rw [Finset.sum_apply, pow_two]
          exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (hβ_mem j) (hv_max j q)
        have hmem_q : (∑ p : Matrix.ENIndex s (n + s - 1) 2,
            α p • Matrix.enDiffSucc L 0 (Pi.single p 1)) q ∈ maximalIdeal S ^ 2 :=
          (show (∑ p : Matrix.ENIndex s (n + s - 1) 2,
              α p • Matrix.enDiffSucc L 0 (Pi.single p 1)) q = w q - (∑ j : Fin m, β j • v j) q by
            simp [w]) ▸ sub_mem hwq hvq
        simpa [Finset.sum_apply, Matrix.enDiffSucc_single] using hmem_q
    intro t; rw [← ha t, ← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem π (by
      cases t with | inl p => exact hα_mem p | inr j => exact hβ_mem j)
  rw [spanFinrank_eq_card_of_minimal_gen Z1 (IsNoetherian.noetherian Z1) gen hgen_span hgen_min,
    Fintype.card_sum, card_enIndex_two hs, Fintype.card_fin]

end PowerTor

end IsRegularLocalRing

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

namespace IsLocalRing

section Witnesses

/-- Concrete `[Nontrivial]` witness for `IsLocalRing.length_tor_one_residueField_le` on `ZMod 4`. -/
theorem witness_length_tor_one_residueField_le_zmod_four :
    ∃ (_ : IsLocalRing (ZMod 4)),
      Nontrivial (ZMod 4) ∧ Module.length (ZMod 4) (ZMod 4) ≠ ⊤ ∧
      Module.length (ZMod 4) (((Tor (ModuleCat.{0} (ZMod 4)) 1).obj
          (ModuleCat.of (ZMod 4) (ZMod 4))).obj
          (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ maximalIdeal (ZMod 4)))) ≤
        Module.length (ZMod 4) (ZMod 4) *
          Module.length (ZMod 4) (((Tor (ModuleCat.{0} (ZMod 4)) 1).obj
            (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ maximalIdeal (ZMod 4)))).obj
            (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ maximalIdeal (ZMod 4)))) := by
  have hnt : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  let hloc : IsLocalRing (ZMod 4) :=
    @IsLocalRing.of_nonunits_add (ZMod 4) _ hnt fun {a b} ha hb ↦ by
      have hnon : ∀ x : ZMod 4, x ∈ nonunits (ZMod 4) ↔ x = 0 ∨ x = 2 := fun x ↦ by
        fin_cases x
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ hu ↦ by
            obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu; fin_cases y <;> contradiction⟩
        · exact ⟨fun h ↦ (h isUnit_one).elim, fun h ↦ by
            change (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2 at h
            rcases h with h | h <;> exact absurd h (by decide)⟩
        · exact ⟨fun _ ↦ Or.inr rfl, fun _ hu ↦ by
            obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu; fin_cases y <;> contradiction⟩
        · exact ⟨fun h ↦ (h (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)).elim, fun h ↦ by
            change (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2 at h
            rcases h with h | h <;> exact absurd h (by decide)⟩
      rw [hnon] at ha hb ⊢; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  have hfin : Module.length (ZMod 4) (ZMod 4) ≠ ⊤ := Module.length_ne_top_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  exact ⟨hloc, hnt, hfin, length_tor_one_residueField_le (ZMod 4) hfin⟩

/-- Concrete `[Nontrivial]` witness for `IsRegularLocalRing.spanFinrank_maximalIdeal_pow` on
`PowerSeries ℚ` (`n = 1`) and `MvPowerSeries (Fin 2) ℚ` (`n = 2`): in `ℚ⟦X⟧`,
`μ(𝔪^3) = 1 = Nat.choose 3 3`; in `ℚ⟦X₀, X₁⟧`, `μ(𝔪^3) = 4 = Nat.choose 4 3`. -/
theorem witness_spanFinrank_maximalIdeal_pow_powerSeries :
    Nontrivial (PowerSeries ℚ) ∧ Nontrivial (MvPowerSeries (Fin 2) ℚ) ∧
    (maximalIdeal (PowerSeries ℚ) ^ 3).spanFinrank = 1 ∧
    (maximalIdeal (MvPowerSeries (Fin 2) ℚ) ^ 3).spanFinrank = 4 := by
  have _ : IsRegularLocalRing (MvPowerSeries (Fin 2) ℚ) := MvPowerSeries.isRegularLocalRing_fin 2 ℚ
  have h1 : (maximalIdeal (PowerSeries ℚ)).spanFinrank = 1 := by
    have hdim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := PowerSeries ℚ)
    rw [IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ)] at hdim; exact_mod_cast hdim
  have h2 : (maximalIdeal (MvPowerSeries (Fin 2) ℚ)).spanFinrank = 2 := by
    have hdim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := MvPowerSeries (Fin 2) ℚ)
    rw [MvPowerSeries.ringKrullDim_fin_of_field ℚ 2] at hdim; exact_mod_cast hdim
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · rw [IsRegularLocalRing.spanFinrank_maximalIdeal_pow, h1]; decide
  · rw [IsRegularLocalRing.spanFinrank_maximalIdeal_pow, h2]; decide

end Witnesses

end IsLocalRing
