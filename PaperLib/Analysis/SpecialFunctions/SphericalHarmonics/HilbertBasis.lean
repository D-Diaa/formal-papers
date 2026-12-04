/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SolidHarmonics
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Complex Spherical Harmonics as a Hilbert Basis of `L²(S²)`

Constructs the complete orthonormal `HilbertBasis` of `Lp ℂ 2 (volume : Measure E3).toSphere`
formed by the complex three-dimensional spherical harmonics `SphericalHarmonic.sphereHarmonic3D ℓ m`
(`ℓ : ℕ`, `m ∈ Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`).

Orthonormality follows from `SphericalHarmonic.integral_unitSphere3D` and
`SphericalHarmonic.sphericalInner_sphericalHarmonic`. Completeness combines the dimension count
`SphericalHarmonic.finrank_complexSphericalHarmonicSubmodule3D` (`= 2 * ℓ + 1`) with real/imaginary
splitting and the real spherical-harmonic completeness theorem
`MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot`.

## Main declarations

* `SphericalHarmonic.sphereHarmonic3DLp`: `L²(S²; ℂ)` vector of `sphereHarmonic3D ℓ m`.
* `SphericalHarmonic.sphereHarmonic3DLp_def`, `SphericalHarmonic.coeFn_sphereHarmonic3DLp`.
* `SphericalHarmonic.inner_sphereHarmonic3DLp`: Kronecker-delta `L²(S²)` inner product.
* `SphericalHarmonic.orthonormal_sphereHarmonic3DLp`: orthonormality on
  `Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`.
* `SphericalHarmonic.orthogonal_span_sphereHarmonic3DLp_eq_bot`: trivial orthogonal complement.
* `SphericalHarmonic.sphereHarmonic3DHilbertBasis`: complete orthonormal `HilbertBasis` of
  `Lp ℂ 2 (volume : Measure E3).toSphere`.
* `SphericalHarmonic.sphereHarmonic3DHilbertBasis_apply`,
  `SphericalHarmonic.coeFn_sphereHarmonic3DHilbertBasis`,
  `SphericalHarmonic.sphereHarmonic3DHilbertBasis_repr_apply`,
  `SphericalHarmonic.hasSum_sphereHarmonic3DLp_expansion`,
  `SphericalHarmonic.tsum_inner_mul_inner_sphereHarmonic3DLp`,
  `SphericalHarmonic.tsum_norm_sq_inner_sphereHarmonic3DLp`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Real

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The `(ℓ, m)` complex spherical harmonic embedded into
`Lp ℂ 2 (volume : Measure E3).toSphere`. -/
def sphereHarmonic3DLp (ℓ : ℕ) (m : ℤ) :
    Lp ℂ 2 (volume : Measure E3).toSphere :=
  ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ (sphereHarmonic3D ℓ m)

/-- Definitional unfolding of `SphericalHarmonic.sphereHarmonic3DLp`. -/
theorem sphereHarmonic3DLp_def (ℓ : ℕ) (m : ℤ) :
    sphereHarmonic3DLp ℓ m =
      ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ (sphereHarmonic3D ℓ m) := by
  unfold sphereHarmonic3DLp
  rfl

/-- Almost-everywhere representative of `sphereHarmonic3DLp ℓ m` on `S²`. -/
theorem coeFn_sphereHarmonic3DLp (ℓ : ℕ) (m : ℤ) :
    ⇑(sphereHarmonic3DLp ℓ m) =ᵐ[(volume : Measure E3).toSphere]
      ⇑(sphereHarmonic3D ℓ m) := by
  rw [sphereHarmonic3DLp_def]
  exact (sphereHarmonic3D ℓ m).coeFn_toAEEqFun (volume : Measure E3).toSphere

/-- Exact `L²(S²)` inner product of complex spherical harmonics:
`⟪Y_{ℓ₁}^{m₁}, Y_{ℓ₂}^{m₂}⟫ = δ_{(ℓ₁, m₁), (ℓ₂, m₂)}` for `|m₁| ≤ ℓ₁` and `|m₂| ≤ ℓ₂`. -/
theorem inner_sphereHarmonic3DLp {ℓ₁ ℓ₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (ℓ₁ : ℤ)) (hm₂ : |m₂| ≤ (ℓ₂ : ℤ)) :
    inner ℂ (sphereHarmonic3DLp ℓ₁ m₁) (sphereHarmonic3DLp ℓ₂ m₂) =
      if (ℓ₁, m₁) = (ℓ₂, m₂) then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun ω : S2 ↦ inner ℂ (sphereHarmonic3DLp ℓ₁ m₁ ω) (sphereHarmonic3DLp ℓ₂ m₂ ω))
      =ᵐ[(volume : Measure E3).toSphere]
      fun ω : S2 ↦ star (sphereHarmonic3D ℓ₁ m₁ ω) * sphereHarmonic3D ℓ₂ m₂ ω := by
    filter_upwards [coeFn_sphereHarmonic3DLp ℓ₁ m₁, coeFn_sphereHarmonic3DLp ℓ₂ m₂] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply']
    rfl
  rw [integral_congr_ae hae]
  have hint : Integrable
      (fun ω : S2 ↦ star (sphereHarmonic3D ℓ₁ m₁ ω) * sphereHarmonic3D ℓ₂ m₂ ω)
      (volume : Measure E3).toSphere :=
    ((sphereHarmonic3D ℓ₁ m₁).continuous.star.mul
      (sphereHarmonic3D ℓ₂ m₂).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_unitSphere3D hint]
  have houter : ∫ θ in (0 : ℝ)..π,
      (∫ φ in (0 : ℝ)..(2 * π),
        star (sphereHarmonic3D ℓ₁ m₁ (colatSpherePoint θ φ)) *
          sphereHarmonic3D ℓ₂ m₂ (colatSpherePoint θ φ)) * (Real.sin θ : ℂ) =
      sphericalInner (sphericalHarmonic ℓ₂ m₂) (sphericalHarmonic ℓ₁ m₁) := by
    rw [sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [sphereHarmonic3D_colatSpherePoint ℓ₁ m₁ hθ φ,
      sphereHarmonic3D_colatSpherePoint ℓ₂ m₂ hθ φ, mul_comm]
  rw [houter, sphericalInner_sphericalHarmonic hm₂ hm₁]
  by_cases heq : (ℓ₁, m₁) = (ℓ₂, m₂)
  · simp [heq]
  · have hneq : (ℓ₂, m₂) ≠ (ℓ₁, m₁) := fun h ↦ heq h.symm
    simp [heq, hneq]

/-- Orthonormality of `(ℓ, m) ↦ sphereHarmonic3DLp ℓ m` indexed over
`Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`. -/
theorem orthonormal_sphereHarmonic3DLp :
    Orthonormal ℂ (fun idx : (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ↦
      sphereHarmonic3DLp idx.1 idx.2.1) := by
  rw [orthonormal_iff_ite]
  rintro ⟨ℓ₁, m₁⟩ ⟨ℓ₂, m₂⟩
  rw [inner_sphereHarmonic3DLp (abs_le.mpr m₁.2) (abs_le.mpr m₂.2)]
  by_cases h1 : ℓ₁ = ℓ₂
  · subst h1
    by_cases h2 : m₁ = m₂
    · simp [h2]
    · have hm : m₁.1 ≠ m₂.1 := fun h ↦ h2 (Subtype.ext h)
      simp [h2, hm]
  · simp [h1]

private def complexHarmonicLpSubmodule3D (ℓ : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure E3).toSphere) :=
  (complexSphericalHarmonicSubmodule3D ℓ).map
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure E3).toSphere ℂ).toLinearMap

private lemma finrank_complexHarmonicLpSubmodule3D (ℓ : ℕ) :
    Module.finrank ℂ (complexHarmonicLpSubmodule3D ℓ) = 2 * ℓ + 1 := by
  have hinj : Function.Injective
      (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure E3).toSphere ℂ).toLinearMap :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (volume : Measure E3).toSphere
  have heq : complexSphericalHarmonicSubmodule3D ℓ ≃ₗ[ℂ] complexHarmonicLpSubmodule3D ℓ :=
    Submodule.equivMapOfInjective _ hinj (complexSphericalHarmonicSubmodule3D ℓ)
  rw [← heq.finrank_eq, finrank_complexSphericalHarmonicSubmodule3D ℓ]

private lemma mem_span_degree_of_mem_complexHarmonicLpSubmodule3D (ℓ : ℕ)
    {v : Lp ℂ 2 (volume : Measure E3).toSphere} (hv : v ∈ complexHarmonicLpSubmodule3D ℓ) :
    v ∈ Submodule.span ℂ
      (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ sphereHarmonic3DLp ℓ m.1) := by
  let b : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) → complexHarmonicLpSubmodule3D ℓ := fun m ↦
    ⟨sphereHarmonic3DLp ℓ m.1, Submodule.mem_map_of_mem
      (sphereHarmonic3D_mem_complexSphericalHarmonicSubmodule3D ℓ m.1)⟩
  have hb_orth : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    change inner ℂ (sphereHarmonic3DLp ℓ m₁.1) (sphereHarmonic3DLp ℓ m₂.1) =
      if m₁ = m₂ then 1 else 0
    rw [inner_sphereHarmonic3DLp (abs_le.mpr m₁.2) (abs_le.mpr m₂.2)]
    by_cases h : m₁ = m₂
    · simp [h]
    · have hm : m₁.1 ≠ m₂.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, hm]
  have hb_li : LinearIndependent ℂ b := hb_orth.linearIndependent
  have hne : Nonempty (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :=
    ⟨⟨0, by simp⟩⟩
  have hcard : Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) =
      Module.finrank ℂ (complexHarmonicLpSubmodule3D ℓ) := by
    rw [finrank_complexHarmonicLpSubmodule3D ℓ,
      show Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) = (Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card by
        rw [← Set.toFinset_card, Set.toFinset_Icc],
      Int.card_Icc]
    omega
  have htop : Submodule.span ℂ (Set.range b) = ⊤ :=
    hb_li.span_eq_top_of_card_eq_finrank hcard
  have hmem : (⟨v, hv⟩ : complexHarmonicLpSubmodule3D ℓ) ∈ Submodule.span ℂ (Set.range b) := by
    rw [htop]
    trivial
  have hmap : Submodule.map (complexHarmonicLpSubmodule3D ℓ).subtype
      (Submodule.span ℂ (Set.range b)) =
      Submodule.span ℂ (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
        sphereHarmonic3DLp ℓ m.1) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap]
  exact Submodule.mem_map_of_mem hmem

private lemma inner_realHarmonic_eq_zero_of_orthogonal (ℓ : ℕ)
    {f : Lp ℂ 2 (volume : Measure E3).toSphere}
    (hf : f ∈ (Submodule.span ℂ (Set.range fun idx : (Σ d : ℕ, Set.Icc (-(d : ℤ)) (d : ℤ)) ↦
      sphereHarmonic3DLp idx.1 idx.2.1))ᗮ)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ) :
    ∫ ω : S2, ((MvPolynomial.sphereEval p ω : ℝ) : ℂ) * f ω
      ∂(volume : Measure E3).toSphere = 0 := by
  let pC : MvPolynomial (Fin 3) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) p
  have hp_mem := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  have hpC_hom : pC.IsHomogeneous ℓ := hp_mem.1.map (algebraMap ℝ ℂ)
  have hpC_lap : ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i pC) = 0 := by
    have hpd (i : Fin 3) : MvPolynomial.pderiv i (MvPolynomial.pderiv i pC) =
        MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
      dsimp only [pC]
      rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
    simp_rw [hpd]
    rw [← map_sum, ← MvPolynomial.laplacian_apply, hp_mem.2, map_zero]
  have hpC_mem : pC ∈ complexHarmonicHomog3D ℓ :=
    mem_complexHarmonicHomog3D_iff.mpr ⟨hpC_hom, hpC_lap⟩
  let g : C(S2, ℂ) := sphereEval3DC pC
  have hg_mem : ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ g ∈
      complexHarmonicLpSubmodule3D ℓ :=
    Submodule.mem_map_of_mem ⟨pC, hpC_mem, rfl⟩
  have hg_span := mem_span_degree_of_mem_complexHarmonicLpSubmodule3D ℓ hg_mem
  have hle : Submodule.span ℂ
        (Set.range fun m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦ sphereHarmonic3DLp ℓ m.1) ≤
      Submodule.span ℂ (Set.range fun idx : (Σ d : ℕ, Set.Icc (-(d : ℤ)) (d : ℤ)) ↦
        sphereHarmonic3DLp idx.1 idx.2.1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    exact Submodule.subset_span ⟨⟨ℓ, m⟩, rfl⟩
  have hinner : inner ℂ (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ g) f = 0 :=
    Submodule.inner_right_of_mem_orthogonal (hle hg_span) hf
  rw [L2.inner_def] at hinner
  have hae : (fun ω : S2 ↦ inner ℂ
        ((ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ g) ω) (f ω))
      =ᵐ[(volume : Measure E3).toSphere]
      fun ω : S2 ↦ ((MvPolynomial.sphereEval p ω : ℝ) : ℂ) * f ω := by
    filter_upwards [g.coeFn_toAEEqFun (volume : Measure E3).toSphere] with ω hω
    have hgω : g ω = (MvPolynomial.sphereEval p ω : ℂ) := by
      simp only [g, sphereEval3DC_apply, MvPolynomial.sphereEval_apply, pC, MvPolynomial.eval_map]
      rw [← Complex.coe_algebraMap, ← MvPolynomial.eval₂_id (p := p)]
      simpa using (MvPolynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) (fun i ↦ ω.1 i)).symm
    have hcoe : ((ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ g) ω) = g ω := by
      simpa using hω
    rw [hcoe, RCLike.inner_apply', hgω, Complex.conj_ofReal]
  rwa [integral_congr_ae hae] at hinner

/-- Completeness of the complex spherical harmonics in `Lp ℂ 2 (volume.toSphere)`: the orthogonal
complement of their linear span is `⊥`. -/
theorem orthogonal_span_sphereHarmonic3DLp_eq_bot :
    (Submodule.span ℂ
      (Set.range fun idx : (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ↦
        sphereHarmonic3DLp idx.1 idx.2.1))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  let fRe : Lp ℝ 2 (volume : Measure E3).toSphere := Complex.reCLM.compLp f
  let fIm : Lp ℝ 2 (volume : Measure E3).toSphere := Complex.imCLM.compLp f
  have hcomp (L : ℂ →L[ℝ] ℝ) :
      (L.compLp f : Lp ℝ 2 (volume : Measure E3).toSphere) ∈
        (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hL : ∀ (u : Lp ℝ 2 (volume : Measure E3).toSphere) (ℓ : ℕ),
        u ∈ MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ →
        inner ℝ u (L.compLp f) = 0 := by
      intro u ℓ hvl
      rcases (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff).mp hvl with
        ⟨Y, hY, rfl⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
      have h0 := inner_realHarmonic_eq_zero_of_orthogonal ℓ hf hp
      have hint_f : Integrable
          (fun ω : S2 ↦ ((MvPolynomial.sphereEval p ω : ℝ) : ℂ) * f ω)
          (volume : Measure E3).toSphere := by
        let pMap : C(S2, ℂ) :=
          ⟨fun ω ↦ ((MvPolynomial.sphereEval p ω : ℝ) : ℂ),
            Complex.continuous_ofReal.comp (MvPolynomial.sphereEval p).continuous⟩
        have hpLp : MemLp (fun ω : S2 ↦ ((MvPolynomial.sphereEval p ω : ℝ) : ℂ)) 2
            (volume : Measure E3).toSphere :=
          (Lp.memLp (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℂ pMap)).ae_eq
            ((pMap.coeFn_toAEEqFun _).mono fun _ h ↦ by simpa [pMap] using h)
        exact hpLp.integrable_mul (Lp.memLp f)
      have hL0 := congrArg L h0
      rw [map_zero, ← L.integral_comp_comm hint_f] at hL0
      rw [L2.inner_def]
      have hae : (fun ω : S2 ↦
            inner ℝ ((ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
              (MvPolynomial.sphereEval p)) ω) ((L.compLp f) ω))
          =ᵐ[(volume : Measure E3).toSphere]
          fun ω : S2 ↦ L (((MvPolynomial.sphereEval p ω : ℝ) : ℂ) * f ω) := by
        filter_upwards [(MvPolynomial.sphereEval p).coeFn_toAEEqFun (volume : Measure E3).toSphere,
          ContinuousLinearMap.coeFn_compLp L f] with ω h1 h2
        have h1' : (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ
            (MvPolynomial.sphereEval p)) ω = MvPolynomial.sphereEval p ω := by
          simpa using h1
        have h2' : (L.compLp f) ω = L (f ω) := h2
        rw [h1', h2', Real.inner_apply, ← smul_eq_mul, ← L.map_smul, Complex.real_smul]
      rwa [integral_congr_ae hae]
    have hker : (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ) ≤
        LinearMap.ker (innerSL ℝ (L.compLp f)).toLinearMap := by
      refine iSup_le fun ℓ u hu ↦ ?_
      change inner ℝ (L.compLp f) u = 0
      rw [real_inner_comm]
      exact hL u ℓ hu
    simpa [real_inner_comm] using hker hv
  have hfRe : fRe = 0 := by
    have hbot := MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot
      (σ := Fin 3)
    have hmem : fRe ∈ (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ)ᗮ :=
      hcomp Complex.reCLM
    rwa [hbot, Submodule.mem_bot] at hmem
  have hfIm : fIm = 0 := by
    have hbot := MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot
      (σ := Fin 3)
    have hmem : fIm ∈ (⨆ ℓ : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ)ᗮ :=
      hcomp Complex.imCLM
    rwa [hbot, Submodule.mem_bot] at hmem
  refine Lp.ext ?_
  have hRe_ae : (fRe : S2 → ℝ) =ᵐ[(volume : Measure E3).toSphere] 0 := by
    rw [hfRe]; exact Lp.coeFn_zero ℝ 2 _
  have hIm_ae : (fIm : S2 → ℝ) =ᵐ[(volume : Measure E3).toSphere] 0 := by
    rw [hfIm]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.reCLM f,
    ContinuousLinearMap.coeFn_compLp Complex.imCLM f,
    hRe_ae, hIm_ae, Lp.coeFn_zero ℂ 2 (volume : Measure E3).toSphere] with ω hre1 him1 hre2 him2 hz
  have hre0 : (f ω).re = 0 := by
    simpa [fRe] using hre1.symm.trans hre2
  have him0 : (f ω).im = 0 := by
    simpa [fIm] using him1.symm.trans him2
  rw [hz, Pi.zero_apply]
  exact Complex.ext hre0 him0

/-- **Complete orthonormal Hilbert basis of complex spherical harmonics** on
`Lp ℂ 2 (volume : Measure E3).toSphere`, indexed by `ℓ : ℕ` and
`m ∈ Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)`. -/
def sphereHarmonic3DHilbertBasis :
    HilbertBasis (Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ℂ
      (Lp ℂ 2 (volume : Measure E3).toSphere) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_sphereHarmonic3DLp
    orthogonal_span_sphereHarmonic3DLp_eq_bot

/-- Evaluation of `sphereHarmonic3DHilbertBasis` at `(ℓ, m)`. -/
@[simp]
theorem sphereHarmonic3DHilbertBasis_apply (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    sphereHarmonic3DHilbertBasis idx = sphereHarmonic3DLp idx.1 idx.2.1 := by
  rw [sphereHarmonic3DHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere representative of `sphereHarmonic3DHilbertBasis` on `S²`. -/
theorem coeFn_sphereHarmonic3DHilbertBasis (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ⇑(sphereHarmonic3DHilbertBasis idx) =ᵐ[(volume : Measure E3).toSphere]
      ⇑(sphereHarmonic3D idx.1 idx.2.1) := by
  rw [sphereHarmonic3DHilbertBasis_apply]
  exact coeFn_sphereHarmonic3DLp idx.1 idx.2.1

/-- Coordinates of `f ∈ L²(S²; ℂ)` in `sphereHarmonic3DHilbertBasis`. -/
@[simp]
theorem sphereHarmonic3DHilbertBasis_repr_apply (f : Lp ℂ 2 (volume : Measure E3).toSphere)
    (idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    sphereHarmonic3DHilbertBasis.repr f idx = inner ℂ (sphereHarmonic3DLp idx.1 idx.2.1) f := by
  simpa using sphereHarmonic3DHilbertBasis.repr_apply_apply f idx

/-- **Spherical harmonic `L²(S²)` expansion**: every `f ∈ Lp ℂ 2 (volume.toSphere)` equals its
unconditionally convergent expansion in `sphereHarmonic3DLp`. -/
theorem hasSum_sphereHarmonic3DLp_expansion (f : Lp ℂ 2 (volume : Measure E3).toSphere) :
    HasSum (fun idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) ↦
      inner ℂ (sphereHarmonic3DLp idx.1 idx.2.1) f • sphereHarmonic3DLp idx.1 idx.2.1) f := by
  simpa using sphereHarmonic3DHilbertBasis.hasSum_repr f

/-- **Polarized Parseval identity** for complex spherical harmonics on `S²`. -/
theorem tsum_inner_mul_inner_sphereHarmonic3DLp
    (f g : Lp ℂ 2 (volume : Measure E3).toSphere) :
    ∑' idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      inner ℂ f (sphereHarmonic3DLp idx.1 idx.2.1) *
        inner ℂ (sphereHarmonic3DLp idx.1 idx.2.1) g = inner ℂ f g := by
  simpa using sphereHarmonic3DHilbertBasis.tsum_inner_mul_inner f g

/-- **Norm-squared Parseval identity** for complex spherical harmonics on `S²`. -/
theorem tsum_norm_sq_inner_sphereHarmonic3DLp (f : Lp ℂ 2 (volume : Measure E3).toSphere) :
    ∑' idx : Σ ℓ : ℕ, Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      ‖inner ℂ (sphereHarmonic3DLp idx.1 idx.2.1) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using sphereHarmonic3DHilbertBasis.tsum_norm_sq_inner f

end SphericalHarmonic
