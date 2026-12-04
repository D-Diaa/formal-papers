/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_3.SLocalTheta
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# `S`-Local Adelic Theta Functions and `ω`-Homogeneous Averages

For a number field `F`, a finite set `S` of finite places of `F`, a continuous character
`ω : J_{F,S}^1 →ₜ* ℂˣ` of the compact norm-one `S`-idele class group
`J_{F,S}^1 = GL_1(A_{F,S})^1 / 𝒪_{F,S}ˣ`, and a Haar measure `μ` on `J_{F,S}^1` (in particular,
the normalized Haar probability measure `TauCeti.haarProb (SLocalIdeleClassNormOne F S)`), this
module defines the **`ω`-homogeneous `S`-local adelic theta operator**
$$\Phi_{F,S,\omega} : \mathcal{S}(A_{F,S}) \to C(J_{F,S}, \mathbb{C}), \qquad
\Phi_{F,S,\omega}(f)(g) := \int_{J_{F,S}^1} \Phi_{F,S}(f)(g h)\,\omega(h)\,d\mu(h)$$
and establishes its convergence, continuity, `ω̃`-homogeneity, linearity, uniform rapid-decay
estimates on bounded subsets of `𝓢(A_{F,S})`, and non-vanishing on the standard Gaussian.

## Main declarations

- `NumberField.sLocalIdeleClassNormOneToClass`: the canonical continuous group homomorphism
  `J_{F,S}^1 →ₜ* J_{F,S}`.
- `NumberField.pullbackNormOneChar`: the pullback character `ω̃ : GL_1(A_{F,S})^1 →ₜ* ℂˣ` of a
  continuous character `ω : J_{F,S}^1 →ₜ* ℂˣ`.
- `NumberField.norm_character_eq_one`: automatic unitarity `‖(ω h : ℂ)‖ = 1` of every continuous
  character on the compact group `J_{F,S}^1`.
- `NumberField.sLocalThetaHomogeneousWithMeasure`, `NumberField.sLocalThetaHomogeneous`: the
  `ω`-homogeneous `S`-local adelic theta function on `GL_1(A_{F,S})` with respect to an arbitrary
  Haar measure `μ` and the normalized Haar probability measure `TauCeti.haarProb`, respectively.
- `NumberField.sLocalThetaClassHomogeneousWithMeasure`, `NumberField.sLocalThetaClassHomogeneous`:
  the induced function on the `S`-idele class group `J_{F,S} = GL_1(A_{F,S}) / 𝒪_{F,S}ˣ`.
- `NumberField.sLocalThetaHomogeneousOpWithMeasure`, `NumberField.sLocalThetaHomogeneousOp`: the
  `ℂ`-linear operator `Φ_{F,S,ω} : 𝓢(A_{F,S}) →ₗ[ℂ] C(J_{F,S}, ℂ)`.
- `NumberField.integrable_sLocalThetaHomogeneous_integrand`: absolute convergence of the integral
  defining `Φ_{F,S,ω}(f)(g)`.
- `NumberField.exists_uniform_bound_sLocalThetaHomogeneous_on_isCompact` and
  `NumberField.tendstoUniformlyOn_sLocalThetaHomogeneous_of_isCompact`: uniform convergence on
  compact subsets of `GL_1(A_{F,S})`.
- `NumberField.continuous_sLocalThetaHomogeneousWithMeasure`,
  `NumberField.continuous_sLocalThetaClassHomogeneousWithMeasure`: continuity on `GL_1(A_{F,S})`
  and `J_{F,S}`.
- `NumberField.sLocalThetaHomogeneousWithMeasure_mul_normOne_left`,
  `NumberField.sLocalThetaClassHomogeneousWithMeasure_mul_normOne_left`: `ω̃`-homogeneity under
  left-translation by `GL_1(A_{F,S})^1` and `ω`-homogeneity under left-translation by `J_{F,S}^1`.
- `NumberField.sLocalThetaHomogeneousWithMeasure_decay_single`,
  `NumberField.sLocalThetaHomogeneousWithMeasure_decay_atTop`: rapid decay
  `‖Φ_{F,S,ω}(f)(g)‖ ≤ C_N |g|_{F,S}^{-N}` as `|g|_{F,S} → +∞` (and for `|g|_{F,S} ≥ 1`).
- `NumberField.sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded`: uniform rapid decay on
  von Neumann bounded subsets `B ⊆ 𝓢(A_{F,S})` for `|g|_{F,S} > T`.
- `NumberField.sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_ge_one`: uniform rapid decay
  on bounded subsets `B ⊆ 𝓢(A_{F,S})` for all `N : ℕ` (`N ≥ 0`) with threshold `T = 1`.
- `NumberField.sLocalThetaHomogeneous_standardGaussian_ne_zero`: concrete non-vanishing witness
  on `SLocalSchwartz.standardGaussian` for the trivial character `ω = 1`.

## References

- J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, 1950.
- A. Weil, *Basic Number Theory*, Chapter VII.
-/

public section
noncomputable section

open Bornology Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory
  NumberField NumberField.mixedEmbedding TauCeti Topology
open scoped NNReal NumberField Pointwise SchwartzMap

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### Canonical Maps and Characters on `J_{F,S}^1` -/

/-- The canonical continuous group homomorphism `J_{F,S}^1 →ₜ* J_{F,S}` induced by the inclusion
`GL_1(A_{F,S})^1 ↪ GL_1(A_{F,S})`. -/
def sLocalIdeleClassNormOneToClass :
    SLocalIdeleClassNormOne F S →ₜ* SLocalIdeleClassGroup F S where
  toMonoidHom :=
    QuotientGroup.lift (sUnitSubgroupNormOne F S)
      ((QuotientGroup.mk' (sUnitSubgroup F S)).comp (sLocalIdeleNormOne F S).subtype)
      (fun h hh ↦ by
        obtain ⟨u, hu⟩ := (mem_sUnitSubgroupNormOne_iff_exists F S).mp hh
        change QuotientGroup.mk (h : SLocalIdeleGroup F S) = 1
        rw [QuotientGroup.eq_one_iff, mem_sUnitSubgroup_iff_exists]
        exact ⟨u, by rw [← coe_sUnitEmbeddingNormOne, hu]⟩)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      (continuous_quot_mk.comp continuous_subtype_val)

@[simp]
theorem sLocalIdeleClassNormOneToClass_mk (h : sLocalIdeleNormOne F S) :
    sLocalIdeleClassNormOneToClass F S (h : SLocalIdeleClassNormOne F S) =
      ((h : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) :=
  (rfl)

/-- Multiplication in `J_{F,S}` by an element of `J_{F,S}^1` preserves the `S`-local idele norm. -/
@[simp]
theorem sLocalIdeleClassNorm_mul_normOne (x : SLocalIdeleClassGroup F S)
    (h : SLocalIdeleClassNormOne F S) :
    sLocalIdeleClassNorm F S (x * sLocalIdeleClassNormOneToClass F S h) =
      sLocalIdeleClassNorm F S x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective h
  rw [sLocalIdeleClassNormOneToClass_mk, ← QuotientGroup.mk_mul, sLocalIdeleClassNorm_mk,
    sLocalIdeleClassNorm_mk, map_mul, (mem_sLocalIdeleNormOne_iff F S).mp k.2, mul_one]

/-- The pullback character `ω̃ : GL_1(A_{F,S})^1 →ₜ* ℂˣ` obtained by composing a continuous
character `ω : J_{F,S}^1 →ₜ* ℂˣ` with the quotient homomorphism `GL_1(A_{F,S})^1 → J_{F,S}^1`. -/
def pullbackNormOneChar (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) :
    sLocalIdeleNormOne F S →ₜ* ℂˣ :=
  ω.comp (sLocalIdeleNormOneQuot F S)

@[simp]
theorem pullbackNormOneChar_apply (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (h : sLocalIdeleNormOne F S) :
    pullbackNormOneChar F S ω h = ω (h : SLocalIdeleClassNormOne F S) := by
  change ω (sLocalIdeleNormOneQuot F S h) = ω (h : SLocalIdeleClassNormOne F S)
  rw [sLocalIdeleNormOneQuot_apply]

/-- Every continuous homomorphism from a compact topological group into `ℂˣ` takes values in the
unit circle. -/
theorem norm_character_eq_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ω : G →ₜ* ℂˣ) (h : G) :
    ‖(ω h : ℂ)‖ = 1 := by
  have hle_one : ∀ x : G, ‖(ω x : ℂ)‖ ≤ 1 := by
    have hcont : Continuous fun x : G ↦ ‖(ω x : ℂ)‖ :=
      continuous_norm.comp (Units.continuous_val.comp ω.continuous)
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    have hM_le : ‖(ω x₀ : ℂ)‖ ≤ 1 := by
      have hsq : ‖(ω (x₀ * x₀) : ℂ)‖ ≤ ‖(ω x₀ : ℂ)‖ := hx₀ (Set.mem_univ _)
      rw [map_mul, Units.val_mul, norm_mul] at hsq
      have hpos : 0 < ‖(ω x₀ : ℂ)‖ := norm_pos_iff.mpr (ω x₀).ne_zero
      nlinarith
    exact fun x ↦ (hx₀ (Set.mem_univ x)).trans hM_le
  have hinv : ‖(ω h : ℂ)‖⁻¹ ≤ 1 := by
    have h1 := hle_one h⁻¹
    rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h1
  have hpos : 0 < ‖(ω h : ℂ)‖ := norm_pos_iff.mpr (ω h).ne_zero
  have hge_one : 1 ≤ ‖(ω h : ℂ)‖ := by
    rwa [inv_le_one₀ hpos] at hinv
  exact le_antisymm (hle_one h) hge_one

/-- Joint continuity of the integrand `(x, h) ↦ Φ_{F,S}(f)(x h) · ω(h)` on `J_{F,S} × J_{F,S}^1`. -/
theorem continuous_sLocalThetaClassHomogeneous_integrand
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) :
    Continuous fun p : SLocalIdeleClassGroup F S × SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f (p.1 * sLocalIdeleClassNormOneToClass F S p.2) * (ω p.2 : ℂ) := by
  have h1 : Continuous fun p : SLocalIdeleClassGroup F S × SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f (p.1 * sLocalIdeleClassNormOneToClass F S p.2) :=
    (continuous_sLocalThetaClass F S f).comp
      (continuous_fst.mul ((sLocalIdeleClassNormOneToClass F S).continuous.comp continuous_snd))
  have h2 : Continuous fun p : SLocalIdeleClassGroup F S × SLocalIdeleClassNormOne F S ↦
      (ω p.2 : ℂ) :=
    Units.continuous_val.comp (ω.continuous.comp continuous_snd)
  exact h1.mul h2

/-- Joint continuity of the integrand `(g, h) ↦ Φ_{F,S}(f)(g h) · ω(h)` on
`GL_1(A_{F,S}) × J_{F,S}^1`. -/
theorem continuous_sLocalThetaHomogeneous_integrand
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) :
    Continuous fun p : SLocalIdeleGroup F S × SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f
        ((p.1 : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S p.2) *
        (ω p.2 : ℂ) :=
  (continuous_sLocalThetaClassHomogeneous_integrand F S ω f).comp
    ((continuous_quot_mk.comp continuous_fst).prodMk continuous_snd)

/-- **Uniform integrable majorant on compact subsets of `GL_1(A_{F,S})`**: for every compact
`K ⊆ GL_1(A_{F,S})`, the integrand `‖Φ_{F,S}(f)(g h) · ω(h)‖` is bounded uniformly on
`K × J_{F,S}^1` by a finite constant `M ≥ 0`. -/
theorem exists_uniform_bound_sLocalThetaHomogeneous_on_isCompact
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    {K : Set (SLocalIdeleGroup F S)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ K, ∀ h : SLocalIdeleClassNormOne F S,
      ‖sLocalThetaClass F S f
        ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
        (ω h : ℂ)‖ ≤ M := by
  have hcomp : IsCompact (K ×ˢ (Set.univ : Set (SLocalIdeleClassNormOne F S))) :=
    hK.prod isCompact_univ
  have hcont : Continuous fun p : SLocalIdeleGroup F S × SLocalIdeleClassNormOne F S ↦
      ‖sLocalThetaClass F S f
        ((p.1 : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S p.2) *
        (ω p.2 : ℂ)‖ :=
    (continuous_sLocalThetaHomogeneous_integrand F S ω f).norm
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun g hg h ↦ ?_⟩
  exact (hM ⟨(g, h), ⟨hg, Set.mem_univ h⟩, rfl⟩).trans (le_max_left _ _)

/-! ### Definition of the `ω`-Homogeneous `S`-Local Adelic Theta Operator `Φ_{F,S,ω}` -/

section GeneralMeasure

variable [MeasurableSpace (SLocalIdeleClassNormOne F S)]

/-- **The `ω`-homogeneous `S`-local adelic theta function on `GL_1(A_{F,S})`** with respect to a
measure `μ` on `J_{F,S}^1`:
$$\Phi_{F,S,\omega}(f)(g) := \int_{J_{F,S}^1} \Phi_{F,S}(f)(g h)\,\omega(h)\,d\mu(h).$$ -/
def sLocalThetaHomogeneousWithMeasure (μ : Measure (SLocalIdeleClassNormOne F S))
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (g : SLocalIdeleGroup F S) : ℂ :=
  ∫ h : SLocalIdeleClassNormOne F S,
    sLocalThetaClass F S f
      ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
      (ω h : ℂ) ∂μ

/-- **The `ω`-homogeneous `S`-local adelic theta function on `J_{F,S}`** with respect to a
measure `μ` on `J_{F,S}^1`:
$$\Phi_{F,S,\omega}(f)(x) := \int_{J_{F,S}^1} \Phi_{F,S}(f)(x h)\,\omega(h)\,d\mu(h).$$ -/
def sLocalThetaClassHomogeneousWithMeasure (μ : Measure (SLocalIdeleClassNormOne F S))
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (x : SLocalIdeleClassGroup F S) : ℂ :=
  ∫ h : SLocalIdeleClassNormOne F S,
    sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) ∂μ

@[simp]
theorem sLocalThetaClassHomogeneousWithMeasure_mk (μ : Measure (SLocalIdeleClassNormOne F S))
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (g : SLocalIdeleGroup F S) :
    sLocalThetaClassHomogeneousWithMeasure F S μ ω f (g : SLocalIdeleClassGroup F S) =
      sLocalThetaHomogeneousWithMeasure F S μ ω f g :=
  (rfl)

/-- **`𝒪_{F,S}ˣ`-invariance** of `Φ_{F,S,ω}(f)` on `GL_1(A_{F,S})`. -/
theorem sLocalThetaHomogeneousWithMeasure_mul_sUnitEmbedding
    (μ : Measure (SLocalIdeleClassNormOne F S))
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (g : SLocalIdeleGroup F S) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sLocalThetaHomogeneousWithMeasure F S μ ω f (g * sUnitEmbedding F S u) =
      sLocalThetaHomogeneousWithMeasure F S μ ω f g := by
  have hmk : ((g * sUnitEmbedding F S u : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) =
      (g : SLocalIdeleClassGroup F S) := by
    rw [QuotientGroup.eq]
    have hmul : (g * sUnitEmbedding F S u)⁻¹ * g = (sUnitEmbedding F S u)⁻¹ := by group
    rw [hmul]
    exact inv_mem ((mem_sUnitSubgroup_iff_exists F S).mpr ⟨u, rfl⟩)
  simp only [sLocalThetaHomogeneousWithMeasure, hmk]

theorem sLocalThetaClassHomogeneousWithMeasure_smul
    (μ : Measure (SLocalIdeleClassNormOne F S))
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (c : ℂ) (f : SLocalSchwartz F S)
    (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClassHomogeneousWithMeasure F S μ ω (c • f) x =
      c * sLocalThetaClassHomogeneousWithMeasure F S μ ω f x := by
  unfold sLocalThetaClassHomogeneousWithMeasure
  have heq : (fun h : SLocalIdeleClassNormOne F S ↦
        sLocalThetaClass F S (c • f) (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ)) =
      fun h ↦ c * (sLocalThetaClass F S f
        (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ)) :=
    funext fun h ↦ by rw [sLocalThetaClass_smul, mul_assoc]
  rw [heq, integral_const_mul]

/-- **Proposition 2.3.1.4 (4)** (all `g` with `|g|_{F,S} ≥ 1`, all `N ≥ 0`):
For every von Neumann bounded subset `B ⊆ 𝓢(A_{F,S})` and every integer `N : ℕ` (`N ≥ 0`), there
exists a uniform constant `C > 0` such that
`‖Φ_{F,S,ω}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}`
for all `f ∈ B` and all `g ∈ GL_1(A_{F,S})` with `1 ≤ |g|_{F,S}`.

Explicitly, if `C₀ > 0` is the constant for `Φ_{F,S}` from `sLocalTheta_decay_isVonNBounded_ge_one`,
then `C = μ.real Set.univ * C₀` works whenever `μ` is a Haar measure (so `μ.real Set.univ > 0`). -/
theorem sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_ge_one
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    {B : Set (SLocalSchwartz F S)} (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneousWithMeasure F S μ ω f g‖ ≤
        C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := sLocalTheta_decay_isVonNBounded_ge_one F S hB N
  have hμ_pos : 0 < μ.real Set.univ := measureReal_univ_pos
  refine ⟨μ.real Set.univ * C₀, mul_pos hμ_pos hC₀, fun f hfB g hg ↦ ?_⟩
  unfold sLocalThetaHomogeneousWithMeasure
  have hpoint : ∀ h : SLocalIdeleClassNormOne F S,
      ‖sLocalThetaClass F S f
          ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
          (ω h : ℂ)‖ ≤
        C₀ * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
    intro h
    rw [norm_mul, norm_character_eq_one ω h, mul_one]
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective h
    rw [sLocalIdeleClassNormOneToClass_mk, ← QuotientGroup.mk_mul, sLocalThetaClass_mk]
    have hnorm_gk : sLocalIdeleNormReal F S (g * (k : SLocalIdeleGroup F S)) =
        sLocalIdeleNormReal F S g := by
      rw [sLocalIdeleNormReal_mul, (mem_sLocalIdeleNormOne_iff_real F S).mp k.2, mul_one]
    rw [← hnorm_gk]
    exact hbound f hfB (g * (k : SLocalIdeleGroup F S)) (hnorm_gk ▸ hg)
  have hint := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpoint)
  calc ‖∫ h : SLocalIdeleClassNormOne F S,
          sLocalThetaClass F S f
            ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
            (ω h : ℂ) ∂μ‖
      ≤ C₀ * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) * μ.real Set.univ := hint
    _ = μ.real Set.univ * C₀ * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by ring

/-- **Proposition 2.3.1.4 (4)** (strict `1 < |g|_{F,S}` form, for all `N : ℕ`). -/
theorem sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_gt_one
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    {B : Set (SLocalSchwartz F S)} (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      1 < sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneousWithMeasure F S μ ω f g‖ ≤
        C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_ge_one F S μ ω hB N
  exact ⟨C, hC, fun f hfB g hg ↦ hbound f hfB g hg.le⟩

/-- **Proposition 2.3.1.4 (3)**: For every von Neumann bounded subset `B ⊆ 𝓢(A_{F,S})` and every
integer `N ≥ 1`, there exist `C > 0` and `T > 0` such that
`‖Φ_{F,S,ω}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}`
for all `f ∈ B` and all `g ∈ GL_1(A_{F,S})` with `|g|_{F,S} > T`. -/
theorem sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    {B : Set (SLocalSchwartz F S)} (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 0 < T ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      T < sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneousWithMeasure F S μ ω f g‖ ≤
        C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ :=
    sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_gt_one F S μ ω hB N
  exact ⟨C, hC, 1, one_pos, hbound⟩

/-- **Proposition 2.3.1.4 (2)** (`|g|_{F,S} ≥ 1` form): For every `f ∈ 𝓢(A_{F,S})` and every
`N : ℕ`, there exists `C > 0` such that `‖Φ_{F,S,ω}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}` for all
`g ∈ GL_1(A_{F,S})` with `|g|_{F,S} ≥ 1`. -/
theorem sLocalThetaHomogeneousWithMeasure_decay_single
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneousWithMeasure F S μ ω f g‖ ≤
        C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  have hB : Bornology.IsVonNBounded ℂ ({f} : Set (SLocalSchwartz F S)) :=
    isVonNBounded_singleton f
  obtain ⟨C, hC, hbound⟩ :=
    sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_ge_one F S μ ω hB N
  exact ⟨C, hC, fun g hg ↦ hbound f rfl g hg⟩

/-- **Proposition 2.3.1.4 (2)** (`|g|_{F,S} → +∞` filter form): For every `f ∈ 𝓢(A_{F,S})` and
every `N : ℕ`, there exists `C > 0` such that eventually as `|g|_{F,S} → +∞`,
`‖Φ_{F,S,ω}(f)(g)‖ ≤ C * |g|_{F,S}^{-N}`. -/
theorem sLocalThetaHomogeneousWithMeasure_decay_atTop
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ g : SLocalIdeleGroup F S in Filter.comap (sLocalIdeleNormReal F S) atTop,
        ‖sLocalThetaHomogeneousWithMeasure F S μ ω f g‖ ≤
          C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := sLocalThetaHomogeneousWithMeasure_decay_single F S μ ω f N
  refine ⟨C, hC, Filter.eventually_comap.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr g hg
  exact hbound g (hg.symm ▸ hr)

end GeneralMeasure

section GeneralBorelHaarMeasure

variable [MeasurableSpace (SLocalIdeleClassNormOne F S)]
  [BorelSpace (SLocalIdeleClassNormOne F S)]

/-! ### Proposition 2.3.1.4 (1): Absolute/Uniform Convergence, Continuity, Homogeneity, Linearity -/

/-- **Absolute convergence** of the defining integral of `Φ_{F,S,ω}(f)(x)` for every finite Borel
measure `μ` (in particular, every Haar measure on `J_{F,S}^1`). -/
theorem integrable_sLocalThetaClassHomogeneous_integrand
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (x : SLocalIdeleClassGroup F S) :
    Integrable (fun h : SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ)) μ := by
  have hcont : Continuous fun h : SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) :=
    (continuous_sLocalThetaClassHomogeneous_integrand F S ω f).comp
      (continuous_const.prodMk continuous_id)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Absolute convergence** of the defining integral of `Φ_{F,S,ω}(f)(g)` on `GL_1(A_{F,S})`. -/
theorem integrable_sLocalThetaHomogeneous_integrand
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (g : SLocalIdeleGroup F S) :
    Integrable (fun h : SLocalIdeleClassNormOne F S ↦
      sLocalThetaClass F S f
        ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
        (ω h : ℂ)) μ :=
  integrable_sLocalThetaClassHomogeneous_integrand F S μ ω f (g : SLocalIdeleClassGroup F S)

/-- **Uniform convergence on compact subsets of `GL_1(A_{F,S})`** of the `J_{F,S}^1`-averages of
partial theta sums: for any Borel-measurable section `s : J_{F,S}^1 → GL_1(A_{F,S})^1` taking
values in a compact fundamental domain `W` (which exists by
`exists_isCompact_sLocalIdeleNormOne_fundamental`), the averaged partial sums
`g ↦ ∫ h, (∑ ξ ∈ t, f ((g * s h) * ξ)) * ω(h) ∂μ`
converge uniformly on every compact subset `K ⊆ GL_1(A_{F,S})` to `Φ_{F,S,ω}(f)`. -/
theorem tendstoUniformlyOn_sLocalThetaHomogeneous_of_isCompact
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    [MeasurableSpace (sLocalIdeleNormOne F S)] [BorelSpace (sLocalIdeleNormOne F S)]
    {W : Set (SLocalIdeleGroup F S)} (hW : IsCompact W)
    {s : SLocalIdeleClassNormOne F S → sLocalIdeleNormOne F S}
    (hs_meas : Measurable s)
    (hs_mem : ∀ h, (s h : SLocalIdeleGroup F S) ∈ W)
    (hs_sec : ∀ h, (s h : SLocalIdeleClassNormOne F S) = h)
    {K : Set (SLocalIdeleGroup F S)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (t : Finset (sIntegerNonzero F S)) (g : SLocalIdeleGroup F S) ↦
        ∫ h : SLocalIdeleClassNormOne F S,
          (∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
            SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) * (ω h : ℂ) ∂μ)
      (sLocalThetaHomogeneousWithMeasure F S μ ω f) atTop K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim h
  have hKW : IsCompact (K * W) := hK.mul hW
  obtain ⟨u, hu_sum, hu_le⟩ := exists_summable_majorant_on_isCompact F S f hKW
  have hu_nonneg (ξ : sIntegerNonzero F S) : 0 ≤ u ξ :=
    (norm_nonneg _).trans (hu_le ξ (g₀ * (s 1 : SLocalIdeleGroup F S))
      (Set.mul_mem_mul hg₀ (hs_mem 1)))
  set Mμ : ℝ := μ.real Set.univ + 1
  have hMμ_pos : 0 < Mμ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  have hhas : Tendsto (fun t : Finset (sIntegerNonzero F S) ↦ ∑ ξ ∈ t, u ξ)
      atTop (𝓝 (∑' ξ, u ξ)) := hu_sum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨t₀, ht₀⟩ := hhas (ε / Mμ) (div_pos hε hMμ_pos)
  refine Filter.eventually_atTop.mpr ⟨t₀, fun t ht g hg ↦ ?_⟩
  have hmul_sec : ∀ h : SLocalIdeleClassNormOne F S,
      (g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h =
        ((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
          SLocalIdeleClassGroup F S) := fun h ↦ by
    calc (g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h
        = (g : SLocalIdeleClassGroup F S) *
            sLocalIdeleClassNormOneToClass F S (s h : SLocalIdeleClassNormOne F S) := by
          rw [hs_sec h]
      _ = (g : SLocalIdeleClassGroup F S) *
            ((s h : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) := by
          rw [sLocalIdeleClassNormOneToClass_mk]
      _ = ((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
            SLocalIdeleClassGroup F S) := by
          rw [QuotientGroup.mk_mul]
  have htarget : sLocalThetaHomogeneousWithMeasure F S μ ω f g =
      ∫ h : SLocalIdeleClassNormOne F S,
        sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) * (ω h : ℂ) ∂μ := by
    unfold sLocalThetaHomogeneousWithMeasure
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    dsimp only
    rw [hmul_sec h, sLocalThetaClass_mk]
  have hint_full : Integrable (fun h : SLocalIdeleClassNormOne F S ↦
      sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) * (ω h : ℂ)) μ := by
    have heq : (fun h : SLocalIdeleClassNormOne F S ↦
          sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) * (ω h : ℂ)) =
        (fun h : SLocalIdeleClassNormOne F S ↦
          sLocalThetaClass F S f
            ((g : SLocalIdeleClassGroup F S) * sLocalIdeleClassNormOneToClass F S h) *
            (ω h : ℂ)) := funext fun h ↦ by
      rw [hmul_sec h, sLocalThetaClass_mk]
    rw [heq]
    exact integrable_sLocalThetaHomogeneous_integrand F S μ ω f g
  have hint_part : Integrable (fun h : SLocalIdeleClassNormOne F S ↦
      (∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
        SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) * (ω h : ℂ)) μ := by
    have hmeas : Measurable fun h : SLocalIdeleClassNormOne F S ↦
        (∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
          SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) * (ω h : ℂ) := by
      have hω : Measurable fun h : SLocalIdeleClassNormOne F S ↦ (ω h : ℂ) :=
        (Units.continuous_val.comp ω.continuous).measurable
      have hsum : Measurable fun h : SLocalIdeleClassNormOne F S ↦
          ∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
            SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1) := by
        refine Finset.measurable_sum t fun ξ _ ↦ ?_
        have hcont_ξ : Continuous fun k : sLocalIdeleNormOne F S ↦
            f (((g * (k : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1) :=
          f.continuous.comp
            ((Units.continuous_val.comp (continuous_const.mul continuous_subtype_val)).mul
              continuous_const)
        exact hcont_ξ.measurable.comp hs_meas
      exact hsum.mul hω
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ ξ ∈ t, u ξ)
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [norm_mul, norm_character_eq_one ω h, mul_one]
    exact (norm_sum_le t _).trans (Finset.sum_le_sum fun ξ _ ↦
      hu_le ξ (g * (s h : SLocalIdeleGroup F S)) (Set.mul_mem_mul hg (hs_mem h)))
  rw [dist_eq_norm, htarget, ← integral_sub hint_full hint_part]
  have hpoint : ∀ h : SLocalIdeleClassNormOne F S,
      ‖sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) * (ω h : ℂ) -
        (∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
          SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) * (ω h : ℂ)‖ ≤
        (∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ := by
    intro h
    rw [← sub_mul, norm_mul, norm_character_eq_one ω h, mul_one]
    have hsum_f := summable_sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S))
    have hsum_n := summable_sLocalTheta_norm F S f (g * (s h : SLocalIdeleGroup F S))
    have hdiff_f : sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) -
        ∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
          SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1) =
        ∑' ξ : {x : sIntegerNonzero F S // x ∉ t},
          f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
            SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1.1) := by
      rw [sLocalTheta_eq_tsum]
      have hsplit := hsum_f.sum_add_tsum_compl (s := t)
      exact sub_eq_of_eq_add' hsplit.symm
    have hdiff_u : (∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ =
        ∑' ξ : {x : sIntegerNonzero F S // x ∉ t}, u ξ.1 := by
      have hsplit := hu_sum.sum_add_tsum_compl (s := t)
      exact sub_eq_of_eq_add' hsplit.symm
    rw [hdiff_f, hdiff_u]
    have hsum_sub_n : Summable fun ξ : {x : sIntegerNonzero F S // x ∉ t} ↦
        ‖f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
          SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1.1)‖ :=
      hsum_n.comp_injective Subtype.val_injective
    have hsum_sub_u : Summable fun ξ : {x : sIntegerNonzero F S // x ∉ t} ↦ u ξ.1 :=
      hu_sum.comp_injective Subtype.val_injective
    calc ‖∑' ξ : {x : sIntegerNonzero F S // x ∉ t},
            f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1.1)‖
        ≤ ∑' ξ : {x : sIntegerNonzero F S // x ∉ t},
            ‖f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1.1)‖ :=
          norm_tsum_le_tsum_norm hsum_sub_n
      _ ≤ ∑' ξ : {x : sIntegerNonzero F S // x ∉ t}, u ξ.1 :=
          hsum_sub_n.tsum_le_tsum
            (fun ξ ↦ hu_le ξ.1 (g * (s h : SLocalIdeleGroup F S))
              (Set.mul_mem_mul hg (hs_mem h)))
            hsum_sub_u
  have htail_lt : (∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ < ε / Mμ := by
    have hdist := ht₀ t ht
    rw [Real.dist_eq, abs_sub_comm] at hdist
    have hle : ∑ ξ ∈ t, u ξ ≤ ∑' ξ, u ξ := hu_sum.sum_le_tsum t (fun ξ _ ↦ hu_nonneg ξ)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  have htail_nonneg : 0 ≤ (∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ :=
    sub_nonneg.mpr (hu_sum.sum_le_tsum t (fun ξ _ ↦ hu_nonneg ξ))
  have hint_bound := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall hpoint)
  calc ‖∫ h : SLocalIdeleClassNormOne F S,
          (sLocalTheta F S f (g * (s h : SLocalIdeleGroup F S)) * (ω h : ℂ) -
            (∑ ξ ∈ t, f (((g * (s h : SLocalIdeleGroup F S) : SLocalIdeleGroup F S) :
              SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)) * (ω h : ℂ)) ∂μ‖
      ≤ ((∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ) * μ.real Set.univ := hint_bound
    _ ≤ ((∑' ξ, u ξ) - ∑ ξ ∈ t, u ξ) * Mμ :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) htail_nonneg
    _ < (ε / Mμ) * Mμ := mul_lt_mul_of_pos_right htail_lt hMμ_pos
    _ = ε := div_mul_cancel₀ ε hMμ_pos.ne'

/-- **Continuity of `Φ_{F,S,ω}(f)` on `J_{F,S}`** for any finite Borel measure `μ` on `J_{F,S}^1`
(in particular, any Haar measure). -/
theorem continuous_sLocalThetaClassHomogeneousWithMeasure
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) :
    Continuous (sLocalThetaClassHomogeneousWithMeasure F S μ ω f) := by
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (x : SLocalIdeleClassGroup F S) (h : SLocalIdeleClassNormOne F S) ↦
      sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ))
    (continuous_sLocalThetaClassHomogeneous_integrand F S ω f) isCompact_univ
  have h' : Continuous fun x : SLocalIdeleClassGroup F S ↦
      ∫ h : SLocalIdeleClassNormOne F S,
        sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) ∂μ := by
    simpa only [Measure.restrict_univ] using h
  exact h'

/-- **Continuity of `Φ_{F,S,ω}(f)` on `GL_1(A_{F,S})`** for any finite Borel measure `μ` on
`J_{F,S}^1`. -/
theorem continuous_sLocalThetaHomogeneousWithMeasure
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) :
    Continuous (sLocalThetaHomogeneousWithMeasure F S μ ω f) :=
  (continuous_sLocalThetaClassHomogeneousWithMeasure F S μ ω f).comp continuous_quot_mk

/-- **`ω`-homogeneity on `J_{F,S}`** under the left-translation action of `J_{F,S}^1` for any
left-invariant Haar measure `μ`:
$$\Phi_{F,S,\omega}(f)(h_0 x) = \omega(h_0)^{-1}\,\Phi_{F,S,\omega}(f)(x).$$ -/
theorem sLocalThetaClassHomogeneousWithMeasure_mul_normOne_left
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsMulLeftInvariant]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (h₀ : SLocalIdeleClassNormOne F S) (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClassHomogeneousWithMeasure F S μ ω f
        (sLocalIdeleClassNormOneToClass F S h₀ * x) =
      ((ω h₀)⁻¹ : ℂ) * sLocalThetaClassHomogeneousWithMeasure F S μ ω f x := by
  unfold sLocalThetaClassHomogeneousWithMeasure
  rw [← integral_const_mul]
  have hstep : (∫ h : SLocalIdeleClassNormOne F S,
        sLocalThetaClass F S f
          (sLocalIdeleClassNormOneToClass F S h₀ * x *
            sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) ∂μ) =
      ∫ h : SLocalIdeleClassNormOne F S,
        sLocalThetaClass F S f
          (x * sLocalIdeleClassNormOneToClass F S (h₀ * h)) *
          (((ω h₀)⁻¹ : ℂ) * (ω (h₀ * h) : ℂ)) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
    have hx : sLocalIdeleClassNormOneToClass F S h₀ * x * sLocalIdeleClassNormOneToClass F S h =
        x * sLocalIdeleClassNormOneToClass F S (h₀ * h) := by
      rw [map_mul, mul_comm (sLocalIdeleClassNormOneToClass F S h₀) x, mul_assoc]
    have hω : (ω h : ℂ) = ((ω h₀)⁻¹ : ℂ) * (ω (h₀ * h) : ℂ) := by
      rw [map_mul, Units.val_mul, ← mul_assoc, inv_mul_cancel₀ (ω h₀).ne_zero, one_mul]
    dsimp only
    rw [hx, hω]
  rw [hstep]
  have hcomm : (fun h : SLocalIdeleClassNormOne F S ↦
        sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S (h₀ * h)) *
          (((ω h₀)⁻¹ : ℂ) * (ω (h₀ * h) : ℂ))) =
      fun h ↦ ((ω h₀)⁻¹ : ℂ) *
        (sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S (h₀ * h)) *
          (ω (h₀ * h) : ℂ)) := funext fun h ↦ by ring
  rw [hcomm]
  exact integral_mul_left_eq_self
    (fun h : SLocalIdeleClassNormOne F S ↦
      ((ω h₀)⁻¹ : ℂ) *
        (sLocalThetaClass F S f (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ))) h₀

/-- **`ω̃`-homogeneity on `GL_1(A_{F,S})`** under the left-translation action of `GL_1(A_{F,S})^1`
for any left-invariant Haar measure `μ`:
$$\Phi_{F,S,\omega}(f)(h_0 g) = \widetilde{\omega}(h_0)^{-1}\,\Phi_{F,S,\omega}(f)(g).$$ -/
theorem sLocalThetaHomogeneousWithMeasure_mul_normOne_left
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsMulLeftInvariant]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S)
    (h₀ : sLocalIdeleNormOne F S) (g : SLocalIdeleGroup F S) :
    sLocalThetaHomogeneousWithMeasure F S μ ω f ((h₀ : SLocalIdeleGroup F S) * g) =
      ((pullbackNormOneChar F S ω h₀)⁻¹ : ℂ) *
        sLocalThetaHomogeneousWithMeasure F S μ ω f g := by
  have hmk : (((h₀ : SLocalIdeleGroup F S) * g : SLocalIdeleGroup F S) :
        SLocalIdeleClassGroup F S) =
      sLocalIdeleClassNormOneToClass F S (h₀ : SLocalIdeleClassNormOne F S) *
        (g : SLocalIdeleClassGroup F S) := by
    rw [sLocalIdeleClassNormOneToClass_mk, QuotientGroup.mk_mul]
  rw [← sLocalThetaClassHomogeneousWithMeasure_mk, hmk,
    sLocalThetaClassHomogeneousWithMeasure_mul_normOne_left,
    sLocalThetaClassHomogeneousWithMeasure_mk, pullbackNormOneChar_apply]

/-- **`ℂ`-linearity** of `Φ_{F,S,ω}` in `f ∈ 𝓢(A_{F,S})`. -/
theorem sLocalThetaClassHomogeneousWithMeasure_add
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f₁ f₂ : SLocalSchwartz F S)
    (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClassHomogeneousWithMeasure F S μ ω (f₁ + f₂) x =
      sLocalThetaClassHomogeneousWithMeasure F S μ ω f₁ x +
      sLocalThetaClassHomogeneousWithMeasure F S μ ω f₂ x := by
  unfold sLocalThetaClassHomogeneousWithMeasure
  have heq : (fun h : SLocalIdeleClassNormOne F S ↦
        sLocalThetaClass F S (f₁ + f₂) (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ)) =
      fun h ↦
        sLocalThetaClass F S f₁ (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) +
        sLocalThetaClass F S f₂ (x * sLocalIdeleClassNormOneToClass F S h) * (ω h : ℂ) :=
    funext fun h ↦ by rw [sLocalThetaClass_add, add_mul]
  rw [heq]
  exact integral_add (integrable_sLocalThetaClassHomogeneous_integrand F S μ ω f₁ x)
    (integrable_sLocalThetaClassHomogeneous_integrand F S μ ω f₂ x)

/-- **Equation (2.3.1.12)**: the `ℂ`-linear operator
`Φ_{F,S,ω} : 𝓢(A_{F,S}) →ₗ[ℂ] C(J_{F,S}, ℂ)` associated with a finite Borel measure `μ` on
`J_{F,S}^1` (in particular, any Haar measure). -/
def sLocalThetaHomogeneousOpWithMeasure
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) :
    SLocalSchwartz F S →ₗ[ℂ] C(SLocalIdeleClassGroup F S, ℂ) where
  toFun f := ⟨sLocalThetaClassHomogeneousWithMeasure F S μ ω f,
    continuous_sLocalThetaClassHomogeneousWithMeasure F S μ ω f⟩
  map_add' f₁ f₂ := by ext x; exact sLocalThetaClassHomogeneousWithMeasure_add F S μ ω f₁ f₂ x
  map_smul' c f := by ext x; exact sLocalThetaClassHomogeneousWithMeasure_smul F S μ ω c f x

/-- The `ℂ`-linear operator `Φ_{F,S,ω} : 𝓢(A_{F,S}) →ₗ[ℂ] C(GL_1(A_{F,S}), ℂ)` on the `S`-local
idele group. -/
def sLocalThetaHomogeneousIdeleOpWithMeasure
    (μ : Measure (SLocalIdeleClassNormOne F S)) [IsFiniteMeasure μ]
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) :
    SLocalSchwartz F S →ₗ[ℂ] C(SLocalIdeleGroup F S, ℂ) where
  toFun f := ⟨sLocalThetaHomogeneousWithMeasure F S μ ω f,
    continuous_sLocalThetaHomogeneousWithMeasure F S μ ω f⟩
  map_add' f₁ f₂ := by
    ext g
    exact sLocalThetaClassHomogeneousWithMeasure_add F S μ ω f₁ f₂ (g : SLocalIdeleClassGroup F S)
  map_smul' c f := by
    ext g
    exact sLocalThetaClassHomogeneousWithMeasure_smul F S μ ω c f (g : SLocalIdeleClassGroup F S)

end GeneralBorelHaarMeasure

/-! ### Canonical Specialization to Normalized Haar Probability Measure `TauCeti.haarProb` -/

section CanonicalHaarProb

/-- The canonical `ω`-homogeneous `S`-local adelic theta function on `GL_1(A_{F,S})` with respect
to the normalized Haar probability measure `TauCeti.haarProb` on `J_{F,S}^1`. -/
def sLocalThetaHomogeneous (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) : ℂ :=
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  sLocalThetaHomogeneousWithMeasure F S (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f g

/-- The canonical `ω`-homogeneous `S`-local adelic theta function on `J_{F,S}` with respect to the
normalized Haar probability measure `TauCeti.haarProb` on `J_{F,S}^1`. -/
def sLocalThetaClassHomogeneous (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) (x : SLocalIdeleClassGroup F S) : ℂ :=
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  sLocalThetaClassHomogeneousWithMeasure F S (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f x

@[simp]
theorem sLocalThetaClassHomogeneous_mk (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) (g : SLocalIdeleGroup F S) :
    sLocalThetaClassHomogeneous F S ω f (g : SLocalIdeleClassGroup F S) =
      sLocalThetaHomogeneous F S ω f g :=
  (rfl)

/-- The canonical `ℂ`-linear operator `Φ_{F,S,ω} : 𝓢(A_{F,S}) →ₗ[ℂ] C(J_{F,S}, ℂ)`. -/
def sLocalThetaHomogeneousOp (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) :
    SLocalSchwartz F S →ₗ[ℂ] C(SLocalIdeleClassGroup F S, ℂ) :=
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  sLocalThetaHomogeneousOpWithMeasure F S (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω

theorem continuous_sLocalThetaHomogeneous (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) :
    Continuous (sLocalThetaHomogeneous F S ω f) := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact continuous_sLocalThetaHomogeneousWithMeasure F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f

theorem continuous_sLocalThetaClassHomogeneous (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) :
    Continuous (sLocalThetaClassHomogeneous F S ω f) := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact continuous_sLocalThetaClassHomogeneousWithMeasure F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f

theorem sLocalThetaHomogeneous_mul_normOne_left (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) (h₀ : sLocalIdeleNormOne F S) (g : SLocalIdeleGroup F S) :
    sLocalThetaHomogeneous F S ω f ((h₀ : SLocalIdeleGroup F S) * g) =
      ((pullbackNormOneChar F S ω h₀)⁻¹ : ℂ) * sLocalThetaHomogeneous F S ω f g := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact sLocalThetaHomogeneousWithMeasure_mul_normOne_left F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f h₀ g

theorem sLocalThetaClassHomogeneous_mul_normOne_left (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    (f : SLocalSchwartz F S) (h₀ : SLocalIdeleClassNormOne F S) (x : SLocalIdeleClassGroup F S) :
    sLocalThetaClassHomogeneous F S ω f (sLocalIdeleClassNormOneToClass F S h₀ * x) =
      ((ω h₀)⁻¹ : ℂ) * sLocalThetaClassHomogeneous F S ω f x := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact sLocalThetaClassHomogeneousWithMeasure_mul_normOne_left F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f h₀ x

theorem sLocalThetaHomogeneous_decay_isVonNBounded_ge_one
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    {B : Set (SLocalSchwartz F S)} (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneous F S ω f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded_ge_one F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω hB N

theorem sLocalThetaHomogeneous_decay_isVonNBounded
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ)
    {B : Set (SLocalSchwartz F S)} (hB : Bornology.IsVonNBounded ℂ B) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 0 < T ∧ ∀ f ∈ B, ∀ g : SLocalIdeleGroup F S,
      T < sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneous F S ω f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact sLocalThetaHomogeneousWithMeasure_decay_isVonNBounded F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω hB N

theorem sLocalThetaHomogeneous_decay_single
    (ω : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) (f : SLocalSchwartz F S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : SLocalIdeleGroup F S,
      1 ≤ sLocalIdeleNormReal F S g →
      ‖sLocalThetaHomogeneous F S ω f g‖ ≤ C * (sLocalIdeleNormReal F S g) ^ (-(N : ℤ)) := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  exact sLocalThetaHomogeneousWithMeasure_decay_single F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S)) ω f N

/-! ### Non-Vacuity: Strict Positivity and Non-Vanishing on the Standard Gaussian -/

/-- Every summand of `Φ_{F,S}(standardGaussian)(g)` has nonnegative real part. -/
theorem sLocalTheta_standardGaussian_term_re_nonneg (g : SLocalIdeleGroup F S)
    (ξ : sIntegerNonzero F S) :
    0 ≤ (SLocalSchwartz.standardGaussian (F := F) (S := S)
      ((g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)).re := by
  classical
  set a : SLocalAdeleRing F S := (g : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1
  have ha : SLocalSchwartz.standardGaussian (F := F) (S := S) a =
      SLocalSchwartz.standardGaussian (F := F) (S := S) (a.1, a.2) := rfl
  rw [ha, SLocalSchwartz.standardGaussian_apply]
  split_ifs
  · exact (TauCeti.LFunctions.archGaussian_re_pos 1 (archToMixed F a.1)).le
  · simp

/-- For every `g ∈ GL_1(A_{F,S})`, the real part of `Φ_{F,S}(standardGaussian)(g)` is
nonnegative. -/
theorem sLocalTheta_standardGaussian_re_nonneg (g : SLocalIdeleGroup F S) :
    0 ≤ (sLocalTheta F S (SLocalSchwartz.standardGaussian (F := F) (S := S)) g).re := by
  rw [sLocalTheta_eq_tsum, Complex.re_tsum (summable_sLocalTheta F S _ g)]
  exact tsum_nonneg fun ξ ↦ sLocalTheta_standardGaussian_term_re_nonneg F S g ξ

/-- At `g = 1`, `Φ_{F,S}(standardGaussian)(1)` has strictly positive real part (the `ξ = 1` term
already contributes `exp(-π [F : ℚ]) > 0`). -/
theorem sLocalTheta_standardGaussian_one_re_pos :
    0 < (sLocalTheta F S (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1).re := by
  classical
  rw [sLocalTheta_eq_tsum, Complex.re_tsum (summable_sLocalTheta F S _ 1)]
  have hsum_re : Summable fun ξ : sIntegerNonzero F S ↦
      (SLocalSchwartz.standardGaussian (F := F) (S := S)
        (((1 : SLocalIdeleGroup F S) : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ.1)).re :=
    Complex.reCLM.summable (summable_sLocalTheta F S _ 1)
  let ξ₁ : sIntegerNonzero F S := ⟨1, one_ne_zero⟩
  have hterm_pos : 0 < (SLocalSchwartz.standardGaussian (F := F) (S := S)
      (((1 : SLocalIdeleGroup F S) : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ₁.1)).re := by
    have ha : (((1 : SLocalIdeleGroup F S) : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ₁.1) =
        (1, 1) := by
      rw [Units.val_one, one_mul, map_one]
      rfl
    rw [ha, SLocalSchwartz.standardGaussian_apply]
    have h1mem : (1 : SLocalFiniteAdeleRing F S) ∈ sLocalFiniteBall F S 0 := by
      rw [mem_sLocalFiniteBall_iff]
      intro v
      simp
    rw [ite_eq_left h1mem]
    exact TauCeti.LFunctions.archGaussian_re_pos 1 _
  have hle : (SLocalSchwartz.standardGaussian (F := F) (S := S)
        (((1 : SLocalIdeleGroup F S) : SLocalAdeleRing F S) * sIntegerEmbedding F S ξ₁.1)).re ≤
      ∑' ξ : sIntegerNonzero F S,
        (SLocalSchwartz.standardGaussian (F := F) (S := S)
          (((1 : SLocalIdeleGroup F S) : SLocalAdeleRing F S) *
            sIntegerEmbedding F S ξ.1)).re :=
    hsum_re.le_tsum ξ₁ (fun ξ _ ↦ sLocalTheta_standardGaussian_term_re_nonneg F S 1 ξ)
  exact hterm_pos.trans_le hle

/-- **Concrete non-vacuity of `Φ_{F,S,ω}`**: for every number field `F`, every finite set `S` of
finite places, the trivial character `ω = 1 : J_{F,S}^1 →ₜ* ℂˣ`, and every Haar measure `μ` on
`J_{F,S}^1`, the value `Φ_{F,S,1}(standardGaussian)(1)` has strictly positive real part and is
therefore nonzero. -/
theorem sLocalThetaHomogeneousWithMeasure_standardGaussian_one_re_pos
    [MeasurableSpace (SLocalIdeleClassNormOne F S)]
    [BorelSpace (SLocalIdeleClassNormOne F S)]
    (μ : Measure (SLocalIdeleClassNormOne F S)) [μ.IsHaarMeasure] :
    0 < (sLocalThetaHomogeneousWithMeasure F S μ 1
      (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1).re := by
  unfold sLocalThetaHomogeneousWithMeasure
  have hint := integrable_sLocalThetaHomogeneous_integrand F S μ 1
    (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1
  have hre : (∫ h : SLocalIdeleClassNormOne F S,
        sLocalThetaClass F S (SLocalSchwartz.standardGaussian (F := F) (S := S))
          (((1 : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) *
            sLocalIdeleClassNormOneToClass F S h) *
          ((1 : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) h : ℂ) ∂μ).re =
      ∫ h : SLocalIdeleClassNormOne F S,
        (sLocalThetaClass F S (SLocalSchwartz.standardGaussian (F := F) (S := S))
          (((1 : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) *
            sLocalIdeleClassNormOneToClass F S h) *
          ((1 : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) h : ℂ)).re ∂μ := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hint).symm
  rw [hre]
  set φ : SLocalIdeleClassNormOne F S → ℝ := fun h ↦
    (sLocalThetaClass F S (SLocalSchwartz.standardGaussian (F := F) (S := S))
      (((1 : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) *
        sLocalIdeleClassNormOneToClass F S h) *
      ((1 : SLocalIdeleClassNormOne F S →ₜ* ℂˣ) h : ℂ)).re
  have hφ_cont : Continuous φ := by
    have h1 : Continuous fun h : SLocalIdeleClassNormOne F S ↦
        ((1 : SLocalIdeleGroup F S), h) :=
      continuous_const.prodMk continuous_id
    have h2 := (continuous_sLocalThetaHomogeneous_integrand F S 1
      (SLocalSchwartz.standardGaussian (F := F) (S := S))).comp h1
    exact Complex.continuous_re.comp h2
  have hφ_int : Integrable φ μ := hint.re
  have hφ_nonneg : 0 ≤ φ := fun h ↦ by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective h
    change 0 ≤ (sLocalThetaClass F S (SLocalSchwartz.standardGaussian (F := F) (S := S))
      (((1 : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) *
        sLocalIdeleClassNormOneToClass F S (k : SLocalIdeleClassNormOne F S)) * (1 : ℂ)).re
    rw [mul_one, sLocalIdeleClassNormOneToClass_mk, ← QuotientGroup.mk_mul, one_mul,
      sLocalThetaClass_mk]
    exact sLocalTheta_standardGaussian_re_nonneg F S k.1
  have hφ_one_ne : φ 1 ≠ 0 := by
    have hpos : 0 < φ 1 := by
      change 0 < (sLocalThetaClass F S (SLocalSchwartz.standardGaussian (F := F) (S := S))
        (((1 : SLocalIdeleGroup F S) : SLocalIdeleClassGroup F S) *
          sLocalIdeleClassNormOneToClass F S 1) * (1 : ℂ)).re
      simp only [mul_one, map_one, sLocalThetaClass_mk]
      exact sLocalTheta_standardGaussian_one_re_pos F S
    exact hpos.ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hφ_cont hφ_int hφ_nonneg hφ_one_ne

/-- For every number field `F` and every finite set `S` of finite places, the canonical
`ω`-homogeneous theta operator with trivial character `ω = 1` is non-zero on
`SLocalSchwartz.standardGaussian`. -/
theorem sLocalThetaHomogeneous_standardGaussian_ne_zero :
    sLocalThetaHomogeneous F S 1 (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1 ≠ 0 := by
  let _ : MeasurableSpace (SLocalIdeleClassNormOne F S) := borel _
  have _ : BorelSpace (SLocalIdeleClassNormOne F S) := ⟨rfl⟩
  have hpos := sLocalThetaHomogeneousWithMeasure_standardGaussian_one_re_pos F S
    (TauCeti.haarProb (SLocalIdeleClassNormOne F S))
  intro h0
  rw [show sLocalThetaHomogeneousWithMeasure F S (TauCeti.haarProb (SLocalIdeleClassNormOne F S))
    1 (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1 =
      sLocalThetaHomogeneous F S 1 (SLocalSchwartz.standardGaussian (F := F) (S := S)) 1 from rfl,
    h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Non-vacuity witness on `F = ℚ, S = ∅`: `{standardGaussian}` is a nonempty bounded subset of
`𝓢(A_{ℚ,∅})` on which `Φ_{ℚ,∅,1}` is non-vanishing. -/
theorem exists_nonempty_isVonNBounded_nonvanishing :
    ∃ B : Set (SLocalSchwartz ℚ ∅),
      B.Nonempty ∧ Bornology.IsVonNBounded ℂ B ∧
      ∃ f ∈ B, sLocalThetaHomogeneous ℚ ∅ 1 f 1 ≠ 0 :=
  ⟨{SLocalSchwartz.standardGaussian}, Set.singleton_nonempty _,
    isVonNBounded_singleton _, SLocalSchwartz.standardGaussian, rfl,
    sLocalThetaHomogeneous_standardGaussian_ne_zero ℚ ∅⟩

end CanonicalHaarProb

end NumberField
