/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicLatticeGluing

import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Local-to-Global Fullness, Automorphism Finiteness, and Self-Duality Across a CM Genus

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) of number fields, and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`).
Building on `AdicLatticeGluing` and following H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868)
and G. Shimura (CBMS **93**, 1997, §17), this module proves under standard Lean axioms (`0`
megatheorems):

1. **Trace bilinear form properties**: symmetry and nondegeneracy of `H.symmFForm` and the rational
   trace bilinear form `ratTraceForm` (`ratTraceForm_pos_of_isTotallyPosDef`).
2. **Local-to-global fullness and automorphism finiteness**: proves
   `isFullOELattice_of_inSameCMHermitianGenus` and `finite_cmLatticeAut_of_inSameCMHermitianGenus`.
3. **Local-to-global self-duality across the CM genus**: proves
   `isSelfDualOELattice_of_inSameCMHermitianGenus` via biduality of the relative codifferent
   $\mathfrak{D}_{E/F}^{-1}$ and strong approximation for spanning Dedekind submodules.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Complex Finset IsDedekindDomain NumberField UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing
open scoped NumberField Pointwise TensorProduct WithZero nonZeroDivisors AdicLatticeGluing

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusInvariance
section GenusInvariance

private theorem charZero_of_algebra_sdi (F E : Type*) [Field F] [CharZero F] [Field E]
    [Algebra F E] : CharZero E :=
  ⟨fun _ _ h ↦ (Nat.cast_inj (R := F)).mp ((algebraMap F E).injective (by simpa using h))⟩

private theorem exists_nonzero_int_mul_mem_ringOfIntegers_sdi {K : Type*} [Field K] [NumberField K]
    (x : K) : ∃ d : ℤ, d ≠ 0 ∧ (d : K) * x ∈ Set.range (algebraMap (𝓞 K) K) := by
  obtain ⟨⟨y, s, d, hd, hsd⟩, hy_eq⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) x
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, y, ?_⟩
  have h1 : algebraMap (𝓞 K) K y = x * algebraMap (𝓞 K) K s := hy_eq.symm
  rw [h1, ← hsd, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, eq_intCast, mul_comm]

/-- Symmetry of the base-field trace bilinear form `H.symmFForm`. -/
theorem symmFForm_isSymm {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) : H.symmFForm.IsSymm :=
  ⟨fun x y ↦ by
    rw [CMHermitianSpace.symmFForm_apply, CMHermitianSpace.symmFForm_apply, H.symm y x]
    apply (algebraMap F E).injective
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ,
      Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ,
      cmInvolutive_of_ne_one hσ, add_comm]⟩

/-- Nondegeneracy of `H.symmFForm` in characteristic zero. -/
theorem symmFForm_nondegenerate {F E V : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {x : V} (hx : ∀ y : V, H.symmFForm x y = 0) : x = 0 := by
  have : CharZero E := charZero_of_algebra_sdi F E
  refine H.nondegenerate x fun y ↦ ?_
  by_contra hne
  have h1 := hx ((σ (H.form x y)⁻¹) • y)
  rw [CMHermitianSpace.symmFForm_apply, H.form_smul_right, cmInvolutive_of_ne_one hσ,
    inv_mul_cancel₀ hne] at h1
  have h2 := congrArg (algebraMap F E) h1
  rw [map_zero, Algebra.IsQuadraticExtension.algebraMap_trace_eq_add F E hσ 1, map_one,
    one_add_one_eq_two] at h2
  exact two_ne_zero h2

/-- Induced rational trace bilinear form `B_ℚ(x, y) = Tr_{E/ℚ}(H.form x y)` on `V`. -/
@[expose]
def ratTraceForm {F E V : Type*} [Field F] [Algebra ℚ F] [Field E] [Algebra ℚ E]
    [Algebra F E] [IsScalarTower ℚ F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) : LinearMap.BilinForm ℚ V :=
  LinearMap.mk₂ ℚ (fun x y ↦ Algebra.trace ℚ E (H.form x y))
    (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply, map_add])
    (fun c x y ↦ by
      rw [← algebraMap_smul E c x, H.form_smul_left, ← Algebra.smul_def, LinearMap.map_smul,
        smul_eq_mul])
    (fun x y₁ y₂ ↦ by rw [map_add, map_add])
    (fun c x y ↦ by
      have hcomm : σ (algebraMap ℚ E c) = algebraMap ℚ E c := by
        rw [IsScalarTower.algebraMap_apply ℚ F E, σ.commutes]
      rw [← algebraMap_smul E c y, H.form_smul_right, hcomm, ← Algebra.smul_def,
        LinearMap.map_smul, smul_eq_mul])

/-- Pointwise evaluation of `ratTraceForm`. -/
@[scoped simp]
theorem ratTraceForm_apply {F E V : Type*} [Field F] [Algebra ℚ F] [Field E] [Algebra ℚ E]
    [Algebra F E] [IsScalarTower ℚ F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) (x y : V) :
    ratTraceForm H x y = Algebra.trace ℚ E (H.form x y) := by rfl

/-- Tower factorization `ratTraceForm H x y = Algebra.trace ℚ F (H.symmFForm x y)`. -/
theorem ratTraceForm_eq_trace_symmFForm {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) (x y : V) :
    ratTraceForm H x y = Algebra.trace ℚ F (H.symmFForm x y) := by
  rw [ratTraceForm_apply, CMHermitianSpace.symmFForm_apply,
    Algebra.trace_trace (R := ℚ) (S := F) (T := E)]

/-- Symmetry of `ratTraceForm`. -/
theorem ratTraceForm_isSymm {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) : (ratTraceForm H).IsSymm :=
  ⟨fun x y ↦ by
    rw [ratTraceForm_eq_trace_symmFForm, ratTraceForm_eq_trace_symmFForm,
      (symmFForm_isSymm hσ H).eq x y]⟩

/-- Nondegeneracy of `ratTraceForm`. -/
theorem ratTraceForm_nondegenerate {F E V : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) {x : V} (hx : ∀ y : V, ratTraceForm H x y = 0) : x = 0 := by
  refine H.nondegenerate x fun y ↦ ?_
  by_contra hne
  have h1 := hx ((σ (H.form x y)⁻¹) • y)
  have htr1 : Algebra.trace ℚ E 1 = (Module.finrank ℚ E : ℚ) := by
    rw [← map_one (algebraMap ℚ E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rw [ratTraceForm_apply, H.form_smul_right, cmInvolutive_of_ne_one hσ,
    inv_mul_cancel₀ hne, htr1] at h1
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := E)).ne') h1

/-- Strict positivity of `ratTraceForm` under `H.IsTotallyPosDef`. -/
theorem ratTraceForm_pos_of_isTotallyPosDef {F E V : Type*} [Field F] [NumberField F]
    [IsTotallyReal F] [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [Module ℚ V] [IsScalarTower ℚ E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef) {x : V} (hx : x ≠ 0) :
    0 < ratTraceForm H x x := by
  have hall := (H.isTotallyPosDef_iff_forall_complexEmbedding).mp hpos
  have hcast : ((ratTraceForm H x x : ℚ) : ℂ) = ∑ ψ : E →ₐ[ℚ] ℂ, ψ (H.form x x) := by
    rw [ratTraceForm_apply]
    exact trace_eq_sum_embeddings (K := ℚ) (L := E) (E := ℂ)
  have hre := congrArg Complex.re hcast
  rw [Complex.ratCast_re, Complex.re_sum] at hre
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨(Classical.arbitrary (E →+* ℂ)).toRatAlgHom⟩
  have hpos_real : (0 : ℝ) < (ratTraceForm H x x : ℝ) := by
    rw [hre]
    exact Finset.sum_pos (fun ψ _ ↦ hall ψ.toRingHom x hx) Finset.univ_nonempty
  exact Rat.cast_pos.mp hpos_real

/-- Polarization of `H.quadFForm.baseChange A` equals `H.symmFForm.baseChange A`. -/
theorem polar_quadFForm_baseChange {F E V : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) {A : Type*} [CommRing A] [Algebra F A]
    (z₁ z₂ : A ⊗[F] V) :
    QuadraticMap.polar (H.quadFForm.baseChange A) z₁ z₂ = H.symmFForm.baseChange A z₁ z₂ := by
  let _ : Invertible (2 : A) :=
    ⟨algebraMap F A (2⁻¹),
      by rw [← map_ofNat (algebraMap F A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one],
      by rw [← map_ofNat (algebraMap F A) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]⟩
  rw [← QuadraticMap.polarBilin_apply_apply, QuadraticForm.polarBilin_baseChange]
  have hpolF : QuadraticMap.polarBilin H.quadFForm = H.symmFForm := by
    ext u v
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      CMHermitianSpace.quadFForm_apply, CMHermitianSpace.quadFForm_apply,
      CMHermitianSpace.quadFForm_apply, map_add (H.form (u + v)), map_add H.form,
      LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, map_add,
      ← CMHermitianSpace.symmFForm_apply, ← CMHermitianSpace.symmFForm_apply,
      ← CMHermitianSpace.symmFForm_apply, ← CMHermitianSpace.symmFForm_apply,
      (symmFForm_isSymm hσ H).eq v u]
    ring
  rw [hpolF]

/-- **Local-to-Global Fullness of CM Genus Representatives**: every `𝓞 E`-submodule `L' ⊆ V`
in `InSameCMHermitianGenus H L L'` with a full `𝓞 E`-lattice `L` is itself a full `𝓞 E`-lattice. -/
theorem isFullOELattice_of_inSameCMHermitianGenus
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L) (hgen : InSameCMHermitianGenus H L L') :
    IsFullOELattice (E := E) L' := by
  have : FiniteDimensional F V := Module.Finite.trans E V
  obtain ⟨𝔪, h𝔪_bot, h𝔪_max⟩ :=
    Ring.exists_maximal_of_not_isField (NumberField.RingOfIntegers.not_isField F)
  let 𝔭₀ : HeightOneSpectrum (𝓞 F) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
  have hspan_F_L : Submodule.span F (L : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
  have hspan_adic_L :
      Submodule.span (𝔭₀.adicCompletion F) (SetLike.coe (adicBaseLattice F 𝔭₀ L)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      have hv_span : v ∈ Submodule.span F (L : Set V) := hspan_F_L ▸ Submodule.mem_top
      have h1v : (1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] v ∈
          Submodule.span (𝔭₀.adicCompletion F) (SetLike.coe (adicBaseLattice F 𝔭₀ L)) := by
        induction hv_span using Submodule.span_induction with
        | mem u hu =>
          exact Submodule.subset_span (Submodule.subset_span ⟨u, hu, rfl⟩)
        | zero =>
          rw [TensorProduct.tmul_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul c u _ hu_ih =>
          have hcu : (1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] (c • u) =
              algebraMap F (𝔭₀.adicCompletion F) c •
                ((1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] u) := by
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
              smul_eq_mul]
          rw [hcu]
          exact Submodule.smul_mem _ (algebraMap F (𝔭₀.adicCompletion F) c) hu_ih
      have ha : a ⊗ₜ[F] v = a • ((1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha]
      exact Submodule.smul_mem _ a h1v
    | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  have hspan_F_L' : Submodule.span F (L' : Set V) = ⊤ := by
    by_contra hne_top
    obtain ⟨f₀, _, _, hlat₀⟩ := hgen 𝔭₀
    let W : Submodule F V := Submodule.span F (L' : Set V)
    obtain ⟨v₀, _, hv₀_not⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
    have hv₀_q : W.mkQ v₀ ≠ 0 := mt (Submodule.Quotient.mk_eq_zero W).mp hv₀_not
    let bQ := Module.Basis.ofVectorSpace F (V ⧸ W)
    obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀, bQ.coord i₀ (W.mkQ v₀) ≠ 0 := by
      by_contra! hall0
      exact hv₀_q (bQ.repr.injective ((Finsupp.ext hall0).trans (map_zero _).symm))
    let ℓ : V →ₗ[F] F := (bQ.coord i₀).comp W.mkQ
    have hℓ_W : ∀ u ∈ L', ℓ u = 0 := fun u hu ↦ by
      change bQ.coord i₀ (W.mkQ u) = 0
      rw [W.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span hu), map_zero]
    let ℓK := ℓ.baseChange (𝔭₀.adicCompletion F)
    have hℓK_adic : ∀ z ∈ adicBaseLattice F 𝔭₀ L', ℓK z = 0 := fun z hz ↦ by
      rw [adicBaseLattice_def] at hz
      induction hz using Submodule.span_induction with
      | mem _ hu =>
        obtain ⟨u, huL', rfl⟩ := hu
        change ℓ.baseChange (𝔭₀.adicCompletion F) ((1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] u) = 0
        rw [LinearMap.baseChange_tmul, hℓ_W u huL', TensorProduct.tmul_zero]
      | zero => exact map_zero ℓK
      | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul o w _ hw =>
        change ℓK ((o : 𝔭₀.adicCompletion F) • w) = 0
        rw [ℓK.map_smul, hw, smul_zero]
    have hℓK_all : ∀ z : 𝔭₀.adicCompletion F ⊗[F] V, ℓK z = 0 := by
      have hker_top :
          Submodule.span (𝔭₀.adicCompletion F) (SetLike.coe (adicBaseLattice F 𝔭₀ L')) ≤
            LinearMap.ker ℓK := Submodule.span_le.mpr hℓK_adic
      have hspan_L' :
          Submodule.span (𝔭₀.adicCompletion F) (SetLike.coe (adicBaseLattice F 𝔭₀ L')) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro z
        have hf_inv : f₀.symm z ∈ Submodule.span (𝔭₀.adicCompletion F)
            (SetLike.coe (adicBaseLattice F 𝔭₀ L)) := hspan_adic_L ▸ Submodule.mem_top
        have hmap_mem : ∀ w ∈ Submodule.span (𝔭₀.adicCompletion F)
            (SetLike.coe (adicBaseLattice F 𝔭₀ L)),
            f₀ w ∈ Submodule.span (𝔭₀.adicCompletion F)
              (SetLike.coe (adicBaseLattice F 𝔭₀ L')) :=
          fun w hw ↦ by
            induction hw using Submodule.span_induction with
            | mem y hy => exact Submodule.subset_span ((hlat₀ y).mpr hy)
            | zero =>
              rw [map_zero]
              exact Submodule.zero_mem _
            | add _ _ _ _ h₁ h₂ =>
              rw [map_add]
              exact Submodule.add_mem _ h₁ h₂
            | smul a y _ hy_ih =>
              rw [f₀.map_smul]
              exact Submodule.smul_mem _ a hy_ih
        simpa only [f₀.apply_symm_apply] using hmap_mem (f₀.symm z) hf_inv
      exact fun z ↦ hker_top (hspan_L' ▸ Submodule.mem_top)
    have h0 := hℓK_all ((1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] v₀)
    change ℓ.baseChange (𝔭₀.adicCompletion F) ((1 : 𝔭₀.adicCompletion F) ⊗ₜ[F] v₀) = 0 at h0
    rw [LinearMap.baseChange_tmul] at h0
    have h0' := congrArg (TensorProduct.rid F (𝔭₀.adicCompletion F)) h0
    rw [TensorProduct.rid_tmul, map_zero, Algebra.smul_def, mul_one] at h0'
    exact hi₀_ne ((algebraMap F (𝔭₀.adicCompletion F)).injective (h0'.trans (map_zero _).symm))
  have hspan_E_L' : Submodule.span E (L' : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hvF : v ∈ Submodule.span F (L' : Set V) := hspan_F_L' ▸ Submodule.mem_top
    induction hvF using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span hu
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul c u _ hu_ih =>
      rw [← algebraMap_smul E c u]
      exact Submodule.smul_mem _ _ hu_ih
  refine ⟨hspan_E_L', ?_⟩
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  have : Module.Finite (𝓞 E) L := hfull.2
  have : IsScalarTower ℤ (𝓞 E) L := ⟨fun c r x ↦ Subtype.ext <| by
    change (c • r) • (x : V) = c • (r • (x : V))
    rw [← Int.cast_smul_eq_zsmul (𝓞 E) c r, smul_eq_mul, mul_smul,
      Int.cast_smul_eq_zsmul (𝓞 E) c]⟩
  have : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨m, w, hw_span⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
  choose dPair hdPair_ne hdPair_mem using fun p : Fin m × Fin m ↦
    exists_nonzero_int_mul_mem_ringOfIntegers_sdi (H.symmFForm (w p.1).1 (w p.2).1)
  let D : ℤ := ∏ p : Fin m × Fin m, dPair p
  have hDF_ne : (D : F) ≠ 0 :=
    Int.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ hdPair_ne p)
  have hD_L : ∀ x ∈ L, ∀ y ∈ L,
      (D : F) * H.symmFForm x y ∈ Set.range (algebraMap (𝓞 F) F) := by
    have hpair : ∀ i j : Fin m,
        (D : F) * H.symmFForm (w i).1 (w j).1 ∈ Set.range (algebraMap (𝓞 F) F) := fun i j ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem dPair (Finset.mem_univ (i, j))
      obtain ⟨r, hr⟩ := hdPair_mem (i, j)
      refine ⟨(q : 𝓞 F) * r, ?_⟩
      have hD_eq : (D : F) = (dPair (i, j) : F) * (q : F) := by exact_mod_cast hq
      rw [map_mul, map_intCast, hr, hD_eq]
      ring
    intro x hx y hy
    obtain ⟨cx, hcx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨x, hx⟩ : L) ∈ _)
    obtain ⟨cy, hcy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (hw_span ▸ Submodule.mem_top : (⟨y, hy⟩ : L) ∈ _)
    have hx_val : ∑ i ∈ cx.support, cx i • (w i).1 = x := by
      simpa [Finsupp.sum] using congrArg Subtype.val hcx
    have hy_val : ∑ j ∈ cy.support, cy j • (w j).1 = y := by
      simpa [Finsupp.sum] using congrArg Subtype.val hcy
    rw [← hx_val, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    refine Subsemiring.sum_mem (algebraMap (𝓞 F) F).rangeS fun i _ ↦ ?_
    rw [← hy_val, map_sum, Finset.mul_sum]
    refine Subsemiring.sum_mem (algebraMap (𝓞 F) F).rangeS fun j _ ↦ ?_
    obtain ⟨r, hr⟩ := hpair i j
    refine ⟨(cx i : 𝓞 F) * (cy j : 𝓞 F) * r, ?_⟩
    rw [← Int.cast_smul_eq_zsmul F (cx i), ← Int.cast_smul_eq_zsmul F (cy j),
      LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, map_intCast, map_intCast, hr]
    ring
  have hD_L' : ∀ x ∈ L', ∀ y ∈ L',
      (D : F) * H.symmFForm x y ∈ Set.range (algebraMap (𝓞 F) F) := fun x hx y hy ↦ by
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro 𝔭
    obtain ⟨f𝔭, _, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
    have hpol_preserve : ∀ z₁ z₂ : 𝔭.adicCompletion F ⊗[F] V,
        H.symmFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z₁) (f𝔭 z₂) =
          H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ := fun z₁ z₂ ↦ by
      rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
      dsimp only [QuadraticMap.polar]
      rw [← map_add f𝔭, hquad𝔭, hquad𝔭, hquad𝔭]
    have hD_adic_L : ∀ z₁ ∈ adicBaseLattice F 𝔭 L, ∀ z₂ ∈ adicBaseLattice F 𝔭 L,
        (D : 𝔭.adicCompletion F) *
          H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ ∈
          𝔭.adicCompletionIntegers F := by
      intro z₁ hz₁
      rw [adicBaseLattice_def] at hz₁
      induction hz₁ using Submodule.span_induction with
      | mem _ hu₁ =>
        obtain ⟨u₁, hu₁L, rfl⟩ := hu₁
        intro z₂ hz₂
        rw [adicBaseLattice_def] at hz₂
        induction hz₂ using Submodule.span_induction with
        | mem _ hu₂ =>
          obtain ⟨u₂, hu₂L, rfl⟩ := hu₂
          rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
          obtain ⟨r, hr⟩ := hD_L u₁ hu₁L u₂ hu₂L
          have hcast : (D : 𝔭.adicCompletion F) *
              algebraMap F (𝔭.adicCompletion F) (H.symmFForm u₁ u₂) =
              algebraMap F (𝔭.adicCompletion F) (algebraMap (𝓞 F) F r) := by
            rw [hr, map_mul, map_intCast]
          rw [hcast,
            HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
          exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
        | zero =>
          rw [map_zero, mul_zero]
          exact zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add, mul_add]
          exact add_mem h₁ h₂
        | smul o w₂ _ hw₂ =>
          change (D : 𝔭.adicCompletion F) *
              H.symmFForm.baseChange (𝔭.adicCompletion F) _
                ((o : 𝔭.adicCompletion F) • w₂) ∈ _
          rw [LinearMap.map_smul, smul_eq_mul, mul_left_comm]
          exact mul_mem o.2 hw₂
      | zero =>
        intro _ _
        rw [map_zero, LinearMap.zero_apply, mul_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        intro z₂ hz₂
        rw [map_add, LinearMap.add_apply, mul_add]
        exact add_mem (h₁ z₂ hz₂) (h₂ z₂ hz₂)
      | smul o w₁ _ hw₁ =>
        intro z₂ hz₂
        change (D : 𝔭.adicCompletion F) *
            H.symmFForm.baseChange (𝔭.adicCompletion F) ((o : 𝔭.adicCompletion F) • w₁) z₂ ∈ _
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
        exact mul_mem o.2 (hw₁ z₂ hz₂)
    have hzx : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hzy : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hm := hD_adic_L _ hzx _ hzy
    rw [← hpol_preserve, f𝔭.apply_symm_apply, f𝔭.apply_symm_apply,
      LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one] at hm
    rwa [map_mul, map_intCast]
  obtain ⟨sF, hsF_sub, _, hsF_ind⟩ := exists_linearIndependent F (L' : Set V)
  have hsF_top : Submodule.span F (Set.range (Subtype.val : sF → V)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ← hspan_F_L']
  let bL' : Module.Basis sF F V := Module.Basis.mk hsF_ind hsF_top.ge
  let _ : Fintype sF := FiniteDimensional.fintypeBasisIndex bL'
  let pairFn : L' → sF → 𝓞 F := fun x i ↦
    (hD_L' x.1 x.2 i.1 (hsF_sub i.2)).choose
  have hpairFn_spec : ∀ (x : L') (i : sF),
      algebraMap (𝓞 F) F (pairFn x i) = (D : F) * H.symmFForm x.1 i.1 := fun x i ↦
    (hD_L' x.1 x.2 i.1 (hsF_sub i.2)).choose_spec
  let pairLin : L' →ₗ[𝓞 F] (sF → 𝓞 F) :=
    { toFun := pairFn
      map_add' := fun x y ↦ funext fun i ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        rw [Pi.add_apply, map_add, hpairFn_spec, hpairFn_spec, hpairFn_spec]
        change (D : F) * H.symmFForm (x.1 + y.1) i.1 = _
        rw [map_add, LinearMap.add_apply, mul_add]
      map_smul' := fun r x ↦ funext fun i ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [map_mul, hpairFn_spec, hpairFn_spec]
        change (D : F) * H.symmFForm (algebraMap (𝓞 F) F r • x.1) i.1 = _
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  have hpair_inj : Function.Injective pairLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    ext1
    refine symmFForm_nondegenerate hσ H fun y ↦ ?_
    rw [← bL'.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
    have hi0 : pairFn x i = 0 := congrFun (LinearMap.mem_ker.mp hx) i
    have hspec := hpairFn_spec x i
    rw [hi0, map_zero] at hspec
    have hb_eq : bL' i = i.1 := Module.Basis.mk_apply hsF_ind hsF_top.ge i
    rw [hb_eq, (mul_eq_zero.mp hspec.symm).resolve_left hDF_ne, mul_zero]
  have : Module.Finite (𝓞 F) L' := Module.Finite.of_injective pairLin hpair_inj
  exact Module.Finite.of_restrictScalars_finite (𝓞 F) (𝓞 E) L'

/-- **Unconditional Genus Automorphism Finiteness**: over any CM quadratic extension `E / F` of a
totally real number field `F` (`σ ≠ 1`), every `𝓞 E`-submodule `L'` in the genus of a full
`𝓞 E`-lattice `L` has `Finite (CMLatticeAut H L')`. -/
theorem finite_cmLatticeAut_of_inSameCMHermitianGenus
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef) {L L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L) (hgen : InSameCMHermitianGenus H L L') :
    Finite (CMLatticeAut H L') :=
  finite_cmLatticeAut_of_isTotallyPosDef hσ H hpos L'
    (isFullOELattice_of_inSameCMHermitianGenus hσ H hfull hgen)

/-- An element `z : E` lies in `𝓞 E` if and only if `trace F E (a * z) ∈ 𝓞 F` for every `a`
in the relative codifferent `Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E)`. -/
theorem mem_ringOfIntegers_iff_forall_traceDual {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (z : E) :
    z ∈ Set.range (algebraMap (𝓞 E) E) ↔
      ∀ a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E),
        Algebra.trace F E (a * z) ∈ Set.range (algebraMap (𝓞 F) F) := by
  have h1 : z ∈ Set.range (algebraMap (𝓞 E) E) ↔ z ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_one_iff]
    exact Iff.rfl
  rw [h1, ← FractionalIdeal.dual_dual (𝓞 F) F (1 : FractionalIdeal (𝓞 E)⁰ E)]
  rw [FractionalIdeal.mem_dual (FractionalIdeal.dual_ne_zero (𝓞 F) F one_ne_zero)]
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · have ha' : a ∈ FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_dual_one]
      exact ha
    have htr := h a ha'
    rwa [Algebra.traceForm_apply, mul_comm] at htr
  · have ha' : a ∈ Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E) := by
      rw [← FractionalIdeal.coeToSubmodule_dual_one, FractionalIdeal.mem_coeToSubmodule]
      exact ha
    rw [Algebra.traceForm_apply, mul_comm]
    exact h a ha'

private theorem exists_prime_only_generator_sdi (F : Type*) [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ π₀ : 𝓞 F, π₀ ≠ 0 ∧ π₀ ∈ 𝔭.asIdeal ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭 →
        IsUnit (algebraMap (𝓞 F) (w.adicCompletionIntegers F) π₀) := by
  let h : ℕ := NumberField.classNumber F
  have hh_pos : 0 < h := NumberField.classNumber_pos F
  let I : Ideal (𝓞 F) := 𝔭.asIdeal ^ h
  have hI_ne : I ≠ ⊥ := pow_ne_zero h 𝔭.ne_bot
  have hI_nzd : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero hI_ne
  have hpow_one : ClassGroup.mk0 ⟨I, hI_nzd⟩ = 1 := by
    have hmk : (⟨I, hI_nzd⟩ : (Ideal (𝓞 F))⁰) =
        ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ ^ h := Subtype.ext rfl
    rw [hmk, map_pow]
    change _ ^ Fintype.card (ClassGroup (𝓞 F)) = 1
    exact pow_card_eq_one
  have hprinc : I.IsPrincipal := (ClassGroup.mk0_eq_one_iff hI_nzd).mp hpow_one
  obtain ⟨π₀, hπ₀_span⟩ := hprinc.principal
  have hπ₀_ne : π₀ ≠ 0 :=
    fun h0 ↦ hI_ne (by rw [hπ₀_span, Submodule.span_singleton_eq_bot.mpr h0])
  have hπ₀_mem_I : π₀ ∈ I := by
    rw [hπ₀_span]
    exact Ideal.subset_span (Set.mem_singleton π₀)
  have hπ₀_mem : π₀ ∈ 𝔭.asIdeal := Ideal.pow_le_self hh_pos.ne' hπ₀_mem_I
  refine ⟨π₀, hπ₀_ne, hπ₀_mem, fun w hw_ne ↦ ?_⟩
  rw [HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff]
  intro hw_mem
  have hle : I ≤ w.asIdeal := by
    rw [hπ₀_span, Ideal.span_singleton_le_iff_mem]
    exact hw_mem
  exact hw_ne (HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le w.isPrime.ne_top
    (w.isPrime.le_of_pow_le hle)).symm)

private theorem inv_pow_mem_adicCompletionIntegers_of_isUnit {F : Type*} [Field F] [NumberField F]
    {w : HeightOneSpectrum (𝓞 F)} {π₀ : 𝓞 F}
    (hunit : IsUnit (algebraMap (𝓞 F) (w.adicCompletionIntegers F) π₀)) (k : ℕ) :
    (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F π₀) ^ k)⁻¹ ∈
      w.adicCompletionIntegers F := by
  obtain ⟨u, hu⟩ := hunit.pow k
  have hcoe : algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F π₀) ^ k =
      ((u : w.adicCompletionIntegers F) : w.adicCompletion F) := by
    have h1 : algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F π₀) =
        ((algebraMap (𝓞 F) (w.adicCompletionIntegers F) π₀ :
          w.adicCompletionIntegers F) : w.adicCompletion F) :=
      HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
        (R := 𝓞 F) (K := F) (v := w) π₀
    rw [h1, ← Subring.coe_pow, ← hu]
  have hu_ne : ((u : w.adicCompletionIntegers F) : w.adicCompletion F) ≠ 0 := by
    intro h0
    have hmul : (u : w.adicCompletionIntegers F) * (↑u⁻¹ : w.adicCompletionIntegers F) = 0 :=
      Subtype.ext <| by
        change ((u : w.adicCompletionIntegers F) : w.adicCompletion F) *
          (((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) :
            w.adicCompletion F) = 0
        rw [h0, zero_mul]
    rw [Units.mul_inv] at hmul
    exact one_ne_zero hmul
  have hinv_eq : (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F π₀) ^ k)⁻¹ =
      (((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) :
        w.adicCompletion F) := by
    rw [hcoe]
    apply mul_left_cancel₀ hu_ne
    rw [mul_inv_cancel₀ hu_ne]
    exact (congrArg (fun z : w.adicCompletionIntegers F ↦ (z : w.adicCompletion F))
      (Units.mul_inv u)).symm
  rw [hinv_eq]
  exact ((u⁻¹ : (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F).2

private theorem exists_pow_mul_mem_adicCompletionIntegers_sdi {F : Type*} [Field F] [NumberField F]
    (𝔭 : HeightOneSpectrum (𝓞 F)) {πK : 𝔭.adicCompletion F}
    (hπK_lt : Valued.v πK < (1 : ℤᵐ⁰)) (x : 𝔭.adicCompletion F) :
    ∃ k : ℕ, πK ^ k * x ∈ 𝔭.adicCompletionIntegers F := by
  by_cases hx0 : x = 0
  · refine ⟨0, ?_⟩
    rw [hx0, mul_zero]
    exact zero_mem _
  · by_cases hπ0 : Valued.v πK = 0
    · refine ⟨1, ?_⟩
      change Valued.v (πK ^ 1 * x) ≤ 1
      rw [pow_one, Valuation.map_mul, hπ0, zero_mul]
      exact zero_le_one
    · have ha_lt : WithZero.log (Valued.v πK) < 0 := by
        have hlt := hπK_lt
        rw [← WithZero.exp_log hπ0, WithZero.exp_lt_one_iff] at hlt
        exact hlt
      have hvx0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff Valued.v).mpr hx0
      let m : ℕ := (WithZero.log (Valued.v x)).toNat + 1
      refine ⟨m, ?_⟩
      change Valued.v (πK ^ m * x) ≤ 1
      rw [Valuation.map_mul, Valuation.map_pow, ← WithZero.exp_log hπ0,
        ← WithZero.exp_log hvx0, ← WithZero.exp_nsmul, ← WithZero.exp_add,
        WithZero.exp_le_one_iff, nsmul_eq_mul]
      have hlt_m : WithZero.log (Valued.v x) < m := by omega
      nlinarith

/-- **Local-to-Global Self-Duality Invariance Across the CM Genus**: if `L ⊆ V` is a full self-dual
`𝓞 E`-lattice, then every `L' ⊆ V` in `InSameCMHermitianGenus H L L'` is also self-dual. -/
theorem isSelfDualOELattice_of_inSameCMHermitianGenus
    {F E V : Type*} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V]
    [Module F V] [IsScalarTower F E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {L L' : Submodule (𝓞 E) V}
    (hfull : IsFullOELattice (E := E) L) (hsd : IsSelfDualOELattice H L)
    (hgen : InSameCMHermitianGenus H L L') :
    IsSelfDualOELattice H L' := by
  let _ : Module (𝓞 F) V := Module.compHom V (algebraMap (𝓞 F) F)
  have : IsScalarTower (𝓞 F) F V := ⟨fun r a v ↦ mul_smul (algebraMap (𝓞 F) F r) a v⟩
  have : IsScalarTower (𝓞 F) (𝓞 E) V := ⟨fun r s v ↦ by
    change (r • s) • v = algebraMap (𝓞 F) F r • (s • v)
    rw [Algebra.smul_def, ← algebraMap_smul E, map_mul, mul_smul, algebraMap_smul E s v,
      ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, IsScalarTower.algebraMap_apply (𝓞 F) F E]
    exact algebraMap_smul E (algebraMap (𝓞 F) F r) (s • v)⟩
  let codiff := Submodule.traceDual (𝓞 F) F (1 : Submodule (𝓞 E) E)
  let actE : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)), E →
      (𝔭.adicCompletion F ⊗[F] V) →ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V) :=
    fun 𝔭 a ↦ ((LinearMap.lsmul E V a).restrictScalars F).baseChange (𝔭.adicCompletion F)
  have hpol_preserve : ∀ (𝔭 : HeightOneSpectrum (𝓞 F))
      (f𝔭 : (𝔭.adicCompletion F ⊗[F] V) ≃ₗ[𝔭.adicCompletion F] (𝔭.adicCompletion F ⊗[F] V)),
      (∀ z, H.quadFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z) =
        H.quadFForm.baseChange (𝔭.adicCompletion F) z) →
      ∀ z₁ z₂, H.symmFForm.baseChange (𝔭.adicCompletion F) (f𝔭 z₁) (f𝔭 z₂) =
        H.symmFForm.baseChange (𝔭.adicCompletion F) z₁ z₂ := fun 𝔭 f𝔭 hq z₁ z₂ ↦ by
    rw [← polar_quadFForm_baseChange hσ H, ← polar_quadFForm_baseChange hσ H]
    dsimp only [QuadraticMap.polar]
    rw [← map_add f𝔭, hq, hq, hq]
  have hL_pair : ∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (a : E), a ∈ codiff →
      ∀ z₁ ∈ adicBaseLattice F 𝔭 L, ∀ z₂ ∈ adicBaseLattice F 𝔭 L,
        H.symmFForm.baseChange (𝔭.adicCompletion F) (actE 𝔭 a z₁) z₂ ∈
          𝔭.adicCompletionIntegers F := by
    intro 𝔭 a ha z₁ hz₁
    rw [adicBaseLattice_def] at hz₁
    induction hz₁ using Submodule.span_induction with
    | mem _ hu₁ =>
      obtain ⟨u₁, hu₁L, rfl⟩ := hu₁
      intro z₂ hz₂
      rw [adicBaseLattice_def] at hz₂
      induction hz₂ using Submodule.span_induction with
      | mem _ hu₂ =>
        obtain ⟨u₂, hu₂L, rfl⟩ := hu₂
        obtain ⟨r, hr⟩ :=
          (mem_ringOfIntegers_iff_forall_traceDual (F := F) (H.form u₁ u₂)).mp
            ((hsd.symm.le hu₁L) u₂ hu₂L) a ha
        change H.symmFForm.baseChange (𝔭.adicCompletion F)
            ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • u₁)) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u₂) ∈ _
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one,
          CMHermitianSpace.symmFForm_apply, H.form_smul_left, ← hr,
          HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul o w₂ _ hw₂ =>
        change H.symmFForm.baseChange (𝔭.adicCompletion F) _
            ((o : 𝔭.adicCompletion F) • w₂) ∈ _
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_mem o.2 hw₂
    | zero =>
      intro _ _
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | add _ _ _ _ h₁ h₂ =>
      intro z₂ hz₂
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem (h₁ z₂ hz₂) (h₂ z₂ hz₂)
    | smul o w₁ _ hw₁ =>
      intro z₂ hz₂
      change H.symmFForm.baseChange (𝔭.adicCompletion F)
          (actE 𝔭 a ((o : 𝔭.adicCompletion F) • w₁)) z₂ ∈ _
      rw [(actE 𝔭 a).map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem o.2 (hw₁ z₂ hz₂)
  have hle_dual : L' ≤ cmHermitianDual H L' := fun x hx y hy ↦ by
    rw [mem_ringOfIntegers_iff_forall_traceDual (F := F)]
    intro a ha
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro 𝔭
    obtain ⟨f𝔭, hcomm𝔭, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
    have hzx : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hzy : f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) ∈ adicBaseLattice F 𝔭 L := by
      rw [← hlat𝔭, f𝔭.apply_symm_apply]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    have hm := hL_pair 𝔭 a ha _ hzx _ hzy
    have hact_symm : f𝔭 (actE 𝔭 a (f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x))) =
        actE 𝔭 a ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) := by
      have hc := LinearMap.congr_fun (hcomm𝔭 a) (f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x))
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, f𝔭.apply_symm_apply] using hc
    rw [← hpol_preserve 𝔭 f𝔭 hquad𝔭, hact_symm, f𝔭.apply_symm_apply] at hm
    simpa only [actE, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      LinearMap.lsmul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one,
      Algebra.smul_def, CMHermitianSpace.symmFForm_apply, H.form_smul_left] using hm
  refine le_antisymm ?_ hle_dual
  intro x hx
  rw [mem_iff_forall_one_tmul_mem_adicBaseLattice (F := F) (E := E)]
  intro 𝔭
  obtain ⟨f𝔭, hcomm𝔭, hquad𝔭, hlat𝔭⟩ := hgen 𝔭
  rw [← f𝔭.apply_symm_apply ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x), hlat𝔭]
  set z𝔭 : 𝔭.adicCompletion F ⊗[F] V := f𝔭.symm ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x)
  have hz𝔭_dual : ∀ a ∈ codiff, ∀ u ∈ L,
      H.symmFForm.baseChange (𝔭.adicCompletion F) (actE 𝔭 a z𝔭)
        ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) ∈ 𝔭.adicCompletionIntegers F := by
    intro a ha u hu
    have hact_z : f𝔭 (actE 𝔭 a z𝔭) = actE 𝔭 a ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x) := by
      have hc := LinearMap.congr_fun (hcomm𝔭 a) z𝔭
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, z𝔭, f𝔭.apply_symm_apply] using hc
    rw [← hpol_preserve 𝔭 f𝔭 hquad𝔭, hact_z]
    have hfu : f𝔭 ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) ∈ adicBaseLattice F 𝔭 L' :=
      (hlat𝔭 _).mpr (Submodule.subset_span ⟨u, hu, rfl⟩)
    have hL'_pair : ∀ w ∈ adicBaseLattice F 𝔭 L',
        H.symmFForm.baseChange (𝔭.adicCompletion F)
          (actE 𝔭 a ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] x)) w ∈
          𝔭.adicCompletionIntegers F := by
      intro w hw
      rw [adicBaseLattice_def] at hw
      induction hw using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨y, hyL', rfl⟩ := hy
        obtain ⟨r, hr⟩ :=
          (mem_ringOfIntegers_iff_forall_traceDual (F := F) (H.form x y)).mp (hx y hyL') a ha
        change H.symmFForm.baseChange (𝔭.adicCompletion F)
            ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (a • x)) ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) ∈ _
        rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one,
          CMHermitianSpace.symmFForm_apply, H.form_smul_left, ← hr,
          HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers]
        exact (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) r).2
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul o w₀ _ hw₀ =>
        change H.symmFForm.baseChange (𝔭.adicCompletion F) _
            ((o : 𝔭.adicCompletion F) • w₀) ∈ _
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_mem o.2 hw₀
    exact hL'_pair _ hfu
  obtain ⟨π₀, hπ₀_ne, hπ₀_mem, hπ₀_unit⟩ := exists_prime_only_generator_sdi F 𝔭
  let πF : F := algebraMap (𝓞 F) F π₀
  have hπF_ne : πF ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hπ₀_ne
  let πK : 𝔭.adicCompletion F := algebraMap F (𝔭.adicCompletion F) πF
  have hπK_lt : Valued.v πK < (1 : ℤᵐ⁰) := by
    have hval : Valued.v πK = 𝔭.valuation F πF := 𝔭.valuedAdicCompletion_eq_valuation' πF
    rw [hval, 𝔭.valuation_of_algebraMap]
    exact (𝔭.intValuation_lt_one_iff_mem π₀).mpr hπ₀_mem
  have hpow_smul_mem : ∀ (j : ℕ) {w : 𝔭.adicCompletion F ⊗[F] V},
      w ∈ adicBaseLattice F 𝔭 L → (πK ^ j) • w ∈ adicBaseLattice F 𝔭 L := fun j {w} hw ↦ by
    have ho : πK ^ j = ((algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ j) :
        𝔭.adicCompletionIntegers F) : 𝔭.adicCompletion F) := by
      rw [map_pow, Subring.coe_pow]
      exact congrArg (· ^ j)
        (HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers
          (R := 𝓞 F) (K := F) (v := 𝔭) π₀)
    rw [ho]
    exact Submodule.smul_mem _ (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) (π₀ ^ j)) hw
  have hex_k : ∀ w : 𝔭.adicCompletion F ⊗[F] V,
      ∃ k : ℕ, (πK ^ k) • w ∈ adicBaseLattice F 𝔭 L := by
    have hspan_F : Submodule.span F (L : Set V) = ⊤ := span_F_eq_top_of_span_E_eq_top hfull.1
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul s v =>
      have hv_span : v ∈ Submodule.span F (L : Set V) := hspan_F ▸ Submodule.mem_top
      have hex_v : ∃ k₁ : ℕ, (πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) ∈
          adicBaseLattice F 𝔭 L := by
        induction hv_span using Submodule.span_induction with
        | mem u hu =>
          refine ⟨0, ?_⟩
          rw [pow_zero, one_smul]
          exact Submodule.subset_span ⟨u, hu, rfl⟩
        | zero =>
          refine ⟨0, ?_⟩
          rw [TensorProduct.tmul_zero, smul_zero]
          exact Submodule.zero_mem _
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          obtain ⟨k₁, hk₁⟩ := ih₁
          obtain ⟨k₂, hk₂⟩ := ih₂
          refine ⟨k₁ + k₂, ?_⟩
          rw [TensorProduct.tmul_add, smul_add]
          exact add_mem (by rw [add_comm, pow_add, mul_smul]
                            exact hpow_smul_mem k₂ hk₁)
            (by rw [pow_add, mul_smul]
                exact hpow_smul_mem k₁ hk₂)
        | smul c u _ ih =>
          obtain ⟨k₁, hk₁⟩ := ih
          obtain ⟨k₂, hk₂⟩ := exists_pow_mul_mem_adicCompletionIntegers_sdi 𝔭 hπK_lt
            (algebraMap F (𝔭.adicCompletion F) c)
          refine ⟨k₁ + k₂, ?_⟩
          have hcu : (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (c • u) =
              algebraMap F (𝔭.adicCompletion F) c • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u) := by
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
          have hcoe : (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
              ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) =
              (πK ^ k₂ * algebraMap F (𝔭.adicCompletion F) c) •
                ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) := rfl
          have hsc : (πK ^ (k₁ + k₂)) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] (c • u)) =
              (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
                ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] u)) := by
            rw [hcu, hcoe, smul_smul, smul_smul, pow_add]
            congr 1
            ring
          rw [hsc]
          exact Submodule.smul_mem _ (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) hk₁
      obtain ⟨k₁, hk₁⟩ := hex_v
      obtain ⟨k₂, hk₂⟩ := exists_pow_mul_mem_adicCompletionIntegers_sdi 𝔭 hπK_lt s
      refine ⟨k₁ + k₂, ?_⟩
      have hs1 : s ⊗ₜ[F] v = s • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hcoe : (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
          ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) =
          (πK ^ k₂ * s) • ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) := rfl
      have hst : (πK ^ (k₁ + k₂)) • (s ⊗ₜ[F] v) =
          (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) •
            ((πK ^ k₁) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v)) := by
        rw [hs1, hcoe, smul_smul, smul_smul, pow_add]
        congr 1
        ring
      rw [hst]
      exact Submodule.smul_mem _ (⟨_, hk₂⟩ : 𝔭.adicCompletionIntegers F) hk₁
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      refine ⟨k₁ + k₂, ?_⟩
      rw [smul_add]
      exact add_mem (by rw [add_comm, pow_add, mul_smul]
                        exact hpow_smul_mem k₂ hk₁)
        (by rw [pow_add, mul_smul]
            exact hpow_smul_mem k₁ hk₂)
  obtain ⟨k, _⟩ := hex_k z𝔭
  let Nk : Submodule (𝓞 F) V := (π₀ ^ k) • L.restrictScalars (𝓞 F)
  have hNk_span : Submodule.span F (Nk : Set V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv_span : ((πF ^ k)⁻¹ • v) ∈ Submodule.span F (L : Set V) :=
      span_F_eq_top_of_span_E_eq_top (F := F) hfull.1 ▸ Submodule.mem_top
    have hmul : ∀ w ∈ Submodule.span F (L : Set V),
        (πF ^ k) • w ∈ Submodule.span F (Nk : Set V) := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem u hu =>
        have hu_Nk : (π₀ ^ k) • u ∈ Nk :=
          Submodule.smul_mem_pointwise_smul u (π₀ ^ k) (L.restrictScalars (𝓞 F)) hu
        have heq : (πF ^ k) • u = (π₀ ^ k) • u := by
          change (algebraMap (𝓞 F) F π₀ ^ k) • u = algebraMap (𝓞 F) F (π₀ ^ k) • u
          rw [map_pow]
        rw [heq]
        exact Submodule.subset_span hu_Nk
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact Submodule.add_mem _ h₁ h₂
      | smul c u _ hu_ih =>
        rw [smul_comm]
        exact Submodule.smul_mem _ c hu_ih
    simpa only [smul_inv_smul₀ (pow_ne_zero k hπF_ne)] using hmul _ hv_span
  let u𝔭 : 𝔭.adicCompletionIntegers F ⊗[𝓞 F] V :=
    (adicTensorEquiv F V 𝔭).symm ((πK ^ k) • z𝔭)
  obtain ⟨x', hx'_𝔭, hx'_ne⟩ :=
    TauCeti.exists_sub_tmul_mem_baseChange_and_forall_ne (K := F) hNk_span 𝔭 u𝔭
  let y : V := (πF ^ k)⁻¹ • x'
  have hy_𝔭 : z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F 𝔭 L := by
    have hmap := Submodule.mem_map_of_mem
      (f := (adicTensorEquiv F V 𝔭).toLinearMap) hx'_𝔭
    rw [map_sub, LinearEquiv.coe_coe, (adicTensorEquiv F V 𝔭).apply_symm_apply,
      adicTensorEquiv_tmul, OneMemClass.coe_one] at hmap
    have hNk_map : Submodule.map (adicTensorEquiv F V 𝔭).toLinearMap
        (Nk.baseChange (𝔭.adicCompletionIntegers F)) ≤
        Submodule.span (𝔭.adicCompletionIntegers F)
          (((fun z ↦ (πK ^ k) • z)) '' SetLike.coe (adicBaseLattice F 𝔭 L)) := by
      rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, hvNk, rfl⟩, rfl⟩
      obtain ⟨v₀, hv₀L, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hvNk
      refine Submodule.subset_span ⟨(1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀,
        Submodule.subset_span ⟨v₀, hv₀L, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, TensorProduct.mk_apply, adicTensorEquiv_tmul,
        OneMemClass.coe_one]
      change (πK ^ k) • ((1 : 𝔭.adicCompletion F) ⊗ₜ[F] v₀) =
        (1 : 𝔭.adicCompletion F) ⊗ₜ[F] (algebraMap (𝓞 F) F (π₀ ^ k) • v₀)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_pow, map_pow,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hmem_scaled := hNk_map hmap
    have hπK_ne : πK ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F (𝔭.adicCompletion F)).injective).mpr hπF_ne
    have hdiv : ∀ w ∈ Submodule.span (𝔭.adicCompletionIntegers F)
        (((fun z ↦ (πK ^ k) • z)) '' SetLike.coe (adicBaseLattice F 𝔭 L)),
        (πK ^ k)⁻¹ • w ∈ adicBaseLattice F 𝔭 L := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨z₀, hz₀, rfl⟩ := hz
        rwa [inv_smul_smul₀ (pow_ne_zero k hπK_ne)]
      | zero =>
        rw [smul_zero]
        exact Submodule.zero_mem _
      | add _ _ _ _ h₁ h₂ =>
        rw [smul_add]
        exact add_mem h₁ h₂
      | smul o w₀ _ hw₀ =>
        change (πK ^ k)⁻¹ • ((o : 𝔭.adicCompletion F) • w₀) ∈ _
        rw [smul_comm]
        exact Submodule.smul_mem _ o hw₀
    have hres := hdiv _ hmem_scaled
    have heq_sub : (πK ^ k)⁻¹ • ((πK ^ k) • z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] x') =
        z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y := by
      rw [smul_sub, inv_smul_smul₀ (pow_ne_zero k hπK_ne)]
      congr 1
      dsimp only [y]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_inv₀, map_pow,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rwa [← heq_sub]
  have hy_ne : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ 𝔭 →
      (1 : w.adicCompletion F) ⊗ₜ[F] y ∈ adicBaseLattice F w L := fun w hw_ne ↦ by
    have hmap := Submodule.mem_map_of_mem
      (f := (adicTensorEquiv F V w).toLinearMap) (hx'_ne w hw_ne)
    rw [LinearEquiv.coe_coe, adicTensorEquiv_tmul, OneMemClass.coe_one] at hmap
    have hNk_le : Submodule.map (adicTensorEquiv F V w).toLinearMap
        (Nk.baseChange (w.adicCompletionIntegers F)) ≤ adicBaseLattice F w L := by
      have hm := map_baseChange_adicCompletionTensorEquiv_of_tower w (L.restrictScalars (𝓞 F))
      rw [Submodule.coe_restrictScalars] at hm
      rw [adicBaseLattice_def, ← hm]
      exact Submodule.map_mono (Submodule.baseChange_mono _
        (Submodule.smul_le_self_of_tower (π₀ ^ k) (L.restrictScalars (𝓞 F))))
    have hx'_mem : (1 : w.adicCompletion F) ⊗ₜ[F] x' ∈ adicBaseLattice F w L := hNk_le hmap
    have hinv_mem : (algebraMap F (w.adicCompletion F) πF ^ k)⁻¹ ∈ w.adicCompletionIntegers F :=
      inv_pow_mem_adicCompletionIntegers_of_isUnit (hπ₀_unit w hw_ne) k
    have hy_eq : (1 : w.adicCompletion F) ⊗ₜ[F] y =
        (⟨_, hinv_mem⟩ : w.adicCompletionIntegers F) • ((1 : w.adicCompletion F) ⊗ₜ[F] x') := by
      dsimp only [y]
      have hcoe : (⟨_, hinv_mem⟩ : w.adicCompletionIntegers F) •
          ((1 : w.adicCompletion F) ⊗ₜ[F] x') =
          (algebraMap F (w.adicCompletion F) πF ^ k)⁻¹ •
            ((1 : w.adicCompletion F) ⊗ₜ[F] x') := rfl
      rw [hcoe, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, map_inv₀, map_pow]
    rw [hy_eq]
    exact Submodule.smul_mem _ _ hx'_mem
  have hy_dual : y ∈ cmHermitianDual H L := fun u hu ↦ by
    rw [mem_ringOfIntegers_iff_forall_traceDual (F := F)]
    intro a ha
    rw [mem_ringOfIntegers_iff_forall_adicCompletionIntegers]
    intro w
    have hw_eval : algebraMap F (w.adicCompletion F) (Algebra.trace F E (a * H.form y u)) =
        H.symmFForm.baseChange (w.adicCompletion F)
          (actE w a ((1 : w.adicCompletion F) ⊗ₜ[F] y))
          ((1 : w.adicCompletion F) ⊗ₜ[F] u) := by
      simp only [actE, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
        LinearMap.lsmul_apply, LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def,
        CMHermitianSpace.symmFForm_apply, H.form_smul_left]
    rw [hw_eval]
    by_cases hw : w = 𝔭
    · subst hw
      have hdecomp : (1 : w.adicCompletion F) ⊗ₜ[F] y =
          z𝔭 - (z𝔭 - (1 : w.adicCompletion F) ⊗ₜ[F] y) := by abel
      rw [hdecomp, map_sub, map_sub, LinearMap.sub_apply]
      exact sub_mem (hz𝔭_dual a ha u hu)
        (hL_pair w a ha _ hy_𝔭 _ (Submodule.subset_span ⟨u, hu, rfl⟩))
    · exact hL_pair w a ha _ (hy_ne w hw) _ (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hy_L : y ∈ L := hsd.le hy_dual
  have hz_sum : z𝔭 = (z𝔭 - (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y) +
      (1 : 𝔭.adicCompletion F) ⊗ₜ[F] y := by abel
  rw [hz_sum]
  exact add_mem hy_𝔭 (Submodule.subset_span ⟨y, hy_L, rfl⟩)

end GenusInvariance

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.GenusInvariance
