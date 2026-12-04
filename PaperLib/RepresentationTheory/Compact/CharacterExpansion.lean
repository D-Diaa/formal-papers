/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin

import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Uniform Character Expansion and Finite-Product Sum-Integral Exchange on Compact Groups

Absolute-summability criteria for Fourier character expansions of continuous class functions on
compact Hausdorff groups, uniform and pointwise Peter--Weyl character reconstruction, and
finite-product character expansions with sum-integral exchange on product spaces `E → G`.

Every result in this module is proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `CompactGroupFourier.HasAbsSummableCharacterExpansion`: predicate on `f : C(G, ℂ)` asserting
  that `f` is a class function whose dimension-weighted character Fourier coefficients
  `d_i * ‖c_i(f)‖` are summable.

## Main results

* `CompactGroupFourier.character_one_eq_dim`,
  `CompactGroupFourier.norm_character_le_dim`,
  `CompactGroupFourier.norm_character_continuousMap_le_dim`,
  `CompactGroupFourier.integral_character_mul_conj`,
  `CompactGroupFourier.characterFourierCoeff_character`: dimension bounds and Schur
  orthonormality for irreducible characters.
* `CompactGroupFourier.hasAbsSummableCharacterExpansion_of_isPositiveType`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_character`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_const`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_zero`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_add`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_neg`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_sub`,
  `CompactGroupFourier.hasAbsSummableCharacterExpansion_smul`,
  `CompactGroupFourier.HasAbsSummableCharacterExpansion.summable_coeff`: closure properties and
  unweighted coefficient summability.
* `CompactGroupFourier.HasAbsSummableCharacterExpansion.hasSum_continuousMap`,
  `CompactGroupFourier.HasAbsSummableCharacterExpansion.hasSum_apply`,
  `CompactGroupFourier.HasAbsSummableCharacterExpansion.tsum_apply`: uniform and pointwise
  Peter--Weyl character expansion.
* `CompactGroupFourier.summable_prod_characterFourierCoeff`,
  `CompactGroupFourier.tsum_prod_characterFourierCoeff`,
  `CompactGroupFourier.summable_prod_dim_mul_norm_characterFourierCoeff`,
  `CompactGroupFourier.hasSum_prod_apply`,
  `CompactGroupFourier.summable_prod_characterFourierCoeff_mul_integral`,
  `CompactGroupFourier.integral_mul_prod_eq_tsum_characterFourierCoeff`: finite-product
  character expansion and sum-integral interchange on `E → G`.
* `CompactGroupFourier.hasAbsSummableCharacterExpansion_fourier_one_addCircle`,
  `CompactGroupFourier.not_hasAbsSummableCharacterExpansion_permDirac_swap01`: non-vacuity and
  sharpness witnesses on `ℝ / ℤ` and `Equiv.Perm (Fin 3)`.

## References

* F. Peter and H. Weyl, *Die Vollständigkeit der primitiven Darstellungen einer geschlossenen
  kontinuierlichen Gruppe*, Math. Ann. 97 (1927), 737–755, `doi:10.1007/bf01447892`.
* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Vol. I–II, Springer-Verlag, 1979,
  `doi:10.1007/978-1-4419-8638-2`.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer-Verlag, 1985,
  `doi:10.1007/978-3-662-12918-0`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  `doi:10.1201/b19172`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace CompactGroupFourier

/-! ### Character bounds and Schur orthogonality -/

section CharacterBounds

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The irreducible character of a model `m : TauCeti.IrrepModel ℂ G` evaluates to `m.dim` at
the identity element `1 : G`. -/
theorem character_one_eq_dim (m : TauCeti.IrrepModel ℂ G) :
    ContRepresentation.character m.rep m.continuous_rep 1 = m.dim := by
  rw [ContRepresentation.character_one, finrank_euclideanSpace_fin]

/-- Pointwise dimension bound `‖χ_m(g)‖ ≤ m.dim` for the character of a unitary irreducible
model `m : TauCeti.IrrepModel ℂ G`. -/
theorem norm_character_le_dim (m : TauCeti.IrrepModel ℂ G) (g : G) :
    ‖ContRepresentation.character m.rep m.continuous_rep g‖ ≤ (m.dim : ℝ) := by
  simpa only [finrank_euclideanSpace_fin] using
    ContRepresentation.norm_character_apply_le m.rep m.continuous_rep m.isUnitary g

/-- Uniform norm bound `‖χ_m‖ ≤ m.dim` in `C(G, ℂ)` for a unitary irreducible model `m` on a
compact group `G`. -/
theorem norm_character_continuousMap_le_dim [CompactSpace G] (m : TauCeti.IrrepModel ℂ G) :
    ‖ContRepresentation.character m.rep m.continuous_rep‖ ≤ (m.dim : ℝ) :=
  (ContinuousMap.norm_le _ (Nat.cast_nonneg m.dim)).mpr (norm_character_le_dim m)

end CharacterBounds

section CharacterOrthogonality

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma inner_characterLp_eq_characterFourierCoeff (m : TauCeti.IrrepModel ℂ G)
    (f : C(G, ℂ)) :
    ⟪ContRepresentation.characterLp m.rep m.continuous_rep,
        ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f⟫_ℂ =
      TauCeti.characterFourierCoeff m f := by
  rw [ContRepresentation.characterLp_def, L2.inner_def, TauCeti.characterFourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb G) (𝕜 := ℂ)
      (ContRepresentation.character m.rep m.continuous_rep),
    ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb G) (𝕜 := ℂ) f] with g hχ hf
  rw [hχ, hf, RCLike.inner_apply]

/-- Integral Schur orthonormality of irreducible characters over an irreducible skeleton:
`∫ g, χ_i(g) * conj(χ_j(g)) ∂haarProb G = if i = j then 1 else 0`. -/
theorem integral_character_mul_conj [DecidableEq ι] {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (i j : ι) :
    ∫ g : G,
        ContRepresentation.character (models i).rep (models i).continuous_rep g *
          starRingEnd ℂ
            (ContRepresentation.character (models j).rep (models j).continuous_rep g)
      ∂TauCeti.haarProb G = if i = j then 1 else 0 := by
  have horth : Orthonormal ℂ (TauCeti.characterFamily models) :=
    TauCeti.orthonormal_characterFamily h.pairwise_isEmpty_equiv
  have hinner := orthonormal_iff_ite.mp horth j i
  rw [Submodule.coe_inner, TauCeti.coe_characterFamily, TauCeti.coe_characterFamily,
    ContRepresentation.characterLp_def (models i).rep (models i).continuous_rep,
    inner_characterLp_eq_characterFourierCoeff, TauCeti.characterFourierCoeff_def] at hinner
  rw [hinner]
  split_ifs with hji hij hij
  · rfl
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · rfl

/-- Character Fourier coefficients of an irreducible character form the Kronecker delta on an
irreducible skeleton. -/
theorem characterFourierCoeff_character [DecidableEq ι] {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (i j : ι) :
    TauCeti.characterFourierCoeff (models j)
        (ContRepresentation.character (models i).rep (models i).continuous_rep) =
      if i = j then 1 else 0 := by
  rw [TauCeti.characterFourierCoeff_def]
  exact integral_character_mul_conj h i j

private lemma integrable_continuousMap_mul_conj_character (m : TauCeti.IrrepModel ℂ G)
    (f : C(G, ℂ)) :
    Integrable
      (fun x : G ↦
        f x * starRingEnd ℂ (ContRepresentation.character m.rep m.continuous_rep x))
      (TauCeti.haarProb G) := by
  have hcont : Continuous fun x : G ↦
      f x * starRingEnd ℂ (ContRepresentation.character m.rep m.continuous_rep x) :=
    f.continuous.mul
      (Complex.continuous_conj.comp
        (ContRepresentation.character m.rep m.continuous_rep).continuous)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma characterFourierCoeff_add (m : TauCeti.IrrepModel ℂ G) (f g : C(G, ℂ)) :
    TauCeti.characterFourierCoeff m ((f + g : C(G, ℂ)) : G → ℂ) =
      TauCeti.characterFourierCoeff m f + TauCeti.characterFourierCoeff m g := by
  rw [TauCeti.characterFourierCoeff_def, TauCeti.characterFourierCoeff_def,
    TauCeti.characterFourierCoeff_def, ← integral_add
      (integrable_continuousMap_mul_conj_character m f)
      (integrable_continuousMap_mul_conj_character m g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [add_mul]

private lemma characterFourierCoeff_sub (m : TauCeti.IrrepModel ℂ G) (f g : C(G, ℂ)) :
    TauCeti.characterFourierCoeff m ((f - g : C(G, ℂ)) : G → ℂ) =
      TauCeti.characterFourierCoeff m f - TauCeti.characterFourierCoeff m g := by
  rw [TauCeti.characterFourierCoeff_def, TauCeti.characterFourierCoeff_def,
    TauCeti.characterFourierCoeff_def, ← integral_sub
      (integrable_continuousMap_mul_conj_character m f)
      (integrable_continuousMap_mul_conj_character m g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [sub_mul]

end CharacterOrthogonality

/-! ### Central Fourier algebra of absolutely summable character expansions -/

section CentralFourierAlgebra

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A continuous function `f : C(G, ℂ)` has an *absolutely summable character expansion* with
respect to `models : ι → TauCeti.IrrepModel ℂ G` if `f` is a class function and the
dimension-weighted character Fourier coefficients `d_i * ‖c_i(f)‖` are summable. -/
def HasAbsSummableCharacterExpansion (models : ι → TauCeti.IrrepModel ℂ G)
    (f : C(G, ℂ)) : Prop :=
  TauCeti.IsClassFunction f ∧
    Summable fun i : ι ↦
      ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖

/-- Definitional unfolding of `CompactGroupFourier.HasAbsSummableCharacterExpansion`. -/
theorem hasAbsSummableCharacterExpansion_def (models : ι → TauCeti.IrrepModel ℂ G)
    (f : C(G, ℂ)) :
    HasAbsSummableCharacterExpansion models f =
      (TauCeti.IsClassFunction f ∧
        Summable fun i : ι ↦
          ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖) := by
  rw [HasAbsSummableCharacterExpansion]

/-- Characterization of `CompactGroupFourier.HasAbsSummableCharacterExpansion`. -/
@[simp]
theorem hasAbsSummableCharacterExpansion_iff (models : ι → TauCeti.IrrepModel ℂ G)
    (f : C(G, ℂ)) :
    HasAbsSummableCharacterExpansion models f ↔
      TauCeti.IsClassFunction f ∧
        Summable fun i : ι ↦
          ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖ := by
  rw [HasAbsSummableCharacterExpansion]

/-- Every continuous class function of positive type has an absolutely summable character
expansion over any irreducible skeleton. -/
theorem hasAbsSummableCharacterExpansion_of_isPositiveType
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {f : C(G, ℂ)} (hcl : TauCeti.IsClassFunction f) (hf : Group.IsPositiveType f) :
    HasAbsSummableCharacterExpansion models f := by
  rw [hasAbsSummableCharacterExpansion_iff]
  refine ⟨hcl, ?_⟩
  have hpos := (TauCeti.isPositiveType_iff_characterFourierCoeff_of_isClassFunction h hcl).mp hf
  have hsum := TauCeti.summable_dim_mul_re_characterFourierCoeff h hcl hf
  refine hsum.congr fun i ↦ ?_
  obtain ⟨him, hre⟩ := hpos i
  have hnorm : ‖TauCeti.characterFourierCoeff (models i) f‖ =
      (TauCeti.characterFourierCoeff (models i) f).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hre]
  rw [hnorm]

/-- Every irreducible character in a skeleton has an absolutely summable character expansion. -/
theorem hasAbsSummableCharacterExpansion_character {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (i : ι) :
    HasAbsSummableCharacterExpansion models
      (ContRepresentation.character (models i).rep (models i).continuous_rep) := by
  classical
  rw [hasAbsSummableCharacterExpansion_iff]
  refine ⟨ContRepresentation.isClassFunction_character _ _, ?_⟩
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  have hne : i ≠ j := by
    intro heq
    exact hj (Finset.mem_singleton.mpr heq.symm)
  rw [characterFourierCoeff_character h i j, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne),
    norm_zero, mul_zero]

/-- The zero continuous function has an absolutely summable character expansion. -/
theorem hasAbsSummableCharacterExpansion_zero (models : ι → TauCeti.IrrepModel ℂ G) :
    HasAbsSummableCharacterExpansion models 0 := by
  rw [hasAbsSummableCharacterExpansion_iff]
  refine ⟨TauCeti.isClassFunction_const (0 : ℂ), ?_⟩
  simp

/-- Scalar multiplication preserves `HasAbsSummableCharacterExpansion`. -/
theorem hasAbsSummableCharacterExpansion_smul {models : ι → TauCeti.IrrepModel ℂ G}
    (c : ℂ) {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) :
    HasAbsSummableCharacterExpansion models (c • f) := by
  rw [hasAbsSummableCharacterExpansion_iff] at hf ⊢
  refine ⟨TauCeti.isClassFunction_iff.mpr fun g h ↦ by
      simp [TauCeti.isClassFunction_iff.mp hf.1 g h], ?_⟩
  have hmul := hf.2.mul_left ‖c‖
  refine hmul.congr fun i ↦ ?_
  have hcoeff : TauCeti.characterFourierCoeff (models i) ((c • f : C(G, ℂ)) : G → ℂ) =
      c * TauCeti.characterFourierCoeff (models i) f := by
    rw [ContinuousMap.coe_smul, TauCeti.characterFourierCoeff_smul]
  rw [hcoeff, norm_mul]
  ring

/-- Addition preserves `HasAbsSummableCharacterExpansion`. -/
theorem hasAbsSummableCharacterExpansion_add {models : ι → TauCeti.IrrepModel ℂ G}
    {f g : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f)
    (hg : HasAbsSummableCharacterExpansion models g) :
    HasAbsSummableCharacterExpansion models (f + g) := by
  rw [hasAbsSummableCharacterExpansion_iff] at hf hg ⊢
  refine ⟨TauCeti.isClassFunction_iff.mpr fun x y ↦ by
      simp [TauCeti.isClassFunction_iff.mp hf.1 x y, TauCeti.isClassFunction_iff.mp hg.1 x y], ?_⟩
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (fun i ↦ ?_) (hf.2.add hg.2)
  rw [characterFourierCoeff_add]
  calc
    ((models i).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (models i) f +
          TauCeti.characterFourierCoeff (models i) g‖
      ≤ ((models i).dim : ℝ) *
          (‖TauCeti.characterFourierCoeff (models i) f‖ +
            ‖TauCeti.characterFourierCoeff (models i) g‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)
    _ = ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖ +
          ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) g‖ := by ring

/-- Negation preserves `HasAbsSummableCharacterExpansion`. -/
theorem hasAbsSummableCharacterExpansion_neg {models : ι → TauCeti.IrrepModel ℂ G}
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) :
    HasAbsSummableCharacterExpansion models (-f) := by
  simpa only [neg_one_smul] using hasAbsSummableCharacterExpansion_smul (-1 : ℂ) hf

/-- Subtraction preserves `HasAbsSummableCharacterExpansion`. -/
theorem hasAbsSummableCharacterExpansion_sub {models : ι → TauCeti.IrrepModel ℂ G}
    {f g : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f)
    (hg : HasAbsSummableCharacterExpansion models g) :
    HasAbsSummableCharacterExpansion models (f - g) := by
  simpa only [sub_eq_add_neg] using
    hasAbsSummableCharacterExpansion_add hf (hasAbsSummableCharacterExpansion_neg hg)

/-- Constant continuous functions have an absolutely summable character expansion over any
irreducible skeleton. -/
theorem hasAbsSummableCharacterExpansion_const {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (c : ℂ) :
    HasAbsSummableCharacterExpansion models (ContinuousMap.const G c) := by
  have hconst_eq : ContinuousMap.const G c = c • ContinuousMap.const G (1 : ℂ) := by
    ext x
    simp
  rw [hconst_eq]
  refine hasAbsSummableCharacterExpansion_smul c ?_
  have hpos : Group.IsPositiveType (ContinuousMap.const G (1 : ℂ) : G → ℂ) := by
    have hu : (ContRepresentation.trivial ℂ G ℂ).IsUnitary := ContRepresentation.isUnitary_trivial
    have hinner := hu.isPositiveType_inner (1 : ℂ)
    convert hinner using 1
    ext x
    simp [ContRepresentation.trivial_apply]
  exact hasAbsSummableCharacterExpansion_of_isPositiveType h (TauCeti.isClassFunction_const 1) hpos

/-- Absolute summability of the dimension-weighted character coefficients implies summability of
the unweighted character Fourier coefficients (since `1 ≤ (models i).dim`). -/
theorem HasAbsSummableCharacterExpansion.summable_coeff {models : ι → TauCeti.IrrepModel ℂ G}
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) :
    Summable fun i : ι ↦ TauCeti.characterFourierCoeff (models i) f := by
  rw [hasAbsSummableCharacterExpansion_iff] at hf
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hf.2
  have h1 : (1 : ℝ) ≤ ((models i).dim : ℝ) := by
    exact_mod_cast (models i).dim_pos
  calc
    ‖TauCeti.characterFourierCoeff (models i) f‖
      = 1 * ‖TauCeti.characterFourierCoeff (models i) f‖ := (one_mul _).symm
    _ ≤ ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end CentralFourierAlgebra

/-! ### Uniform and pointwise Peter–Weyl character expansion -/

section UniformExpansion

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def characterCoeffCLM (m : TauCeti.IrrepModel ℂ G) :
    C(G, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ TauCeti.characterFourierCoeff m f
      map_add' := fun f g ↦ characterFourierCoeff_add m f g
      map_smul' := fun c f ↦ by
        rw [ContinuousMap.coe_smul, TauCeti.characterFourierCoeff_smul]
        rfl }
    (m.dim : ℝ)
    fun f ↦ by
      change ‖TauCeti.characterFourierCoeff m f‖ ≤ (m.dim : ℝ) * ‖f‖
      rw [TauCeti.characterFourierCoeff_def]
      calc
        ‖∫ x, f x * starRingEnd ℂ (ContRepresentation.character m.rep m.continuous_rep x)
            ∂TauCeti.haarProb G‖
          ≤ ∫ x, ‖f x * starRingEnd ℂ (ContRepresentation.character m.rep m.continuous_rep x)‖
              ∂TauCeti.haarProb G := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, (m.dim : ℝ) * ‖f‖ ∂TauCeti.haarProb G := by
            refine integral_mono
              (integrable_continuousMap_mul_conj_character m f).norm
              (integrable_const _) fun x ↦ ?_
            rw [norm_mul, Complex.norm_conj]
            calc
              ‖f x‖ * ‖ContRepresentation.character m.rep m.continuous_rep x‖
                ≤ ‖f‖ * (m.dim : ℝ) :=
                  mul_le_mul (ContinuousMap.norm_coe_le_norm f x) (norm_character_le_dim m x)
                    (norm_nonneg _) (norm_nonneg _)
              _ = (m.dim : ℝ) * ‖f‖ := mul_comm _ _
        _ = (m.dim : ℝ) * ‖f‖ := by simp

private lemma summable_characterFourierCoeff_smul_character
    {models : ι → TauCeti.IrrepModel ℂ G} {f : C(G, ℂ)}
    (hf : HasAbsSummableCharacterExpansion models f) :
    Summable fun i : ι ↦
      TauCeti.characterFourierCoeff (models i) f •
        ContRepresentation.character (models i).rep (models i).continuous_rep := by
  rw [hasAbsSummableCharacterExpansion_iff] at hf
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hf.2
  rw [norm_smul]
  calc
    ‖TauCeti.characterFourierCoeff (models i) f‖ *
        ‖ContRepresentation.character (models i).rep (models i).continuous_rep‖
      ≤ ‖TauCeti.characterFourierCoeff (models i) f‖ * ((models i).dim : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_character_continuousMap_le_dim (models i)) (norm_nonneg _)
    _ = ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖ := mul_comm _ _

/-- **Uniform Peter--Weyl character expansion in `C(G, ℂ)`:** if `f : C(G, ℂ)` is a continuous
class function whose dimension-weighted character Fourier coefficients are summable over an
irreducible skeleton `h : TauCeti.IsIrrepSkeleton models`, then its character series converges
uniformly to `f` in `C(G, ℂ)`. -/
theorem HasAbsSummableCharacterExpansion.hasSum_continuousMap
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) :
    HasSum
      (fun i : ι ↦
        TauCeti.characterFourierCoeff (models i) f •
          ContRepresentation.character (models i).rep (models i).continuous_rep)
      f := by
  classical
  have hsum : Summable fun i : ι ↦
      TauCeti.characterFourierCoeff (models i) f •
        ContRepresentation.character (models i).rep (models i).continuous_rep :=
    summable_characterFourierCoeff_smul_character hf
  set g : C(G, ℂ) := ∑' i : ι,
    TauCeti.characterFourierCoeff (models i) f •
      ContRepresentation.character (models i).rep (models i).continuous_rep
  have hg : HasSum
      (fun i : ι ↦
        TauCeti.characterFourierCoeff (models i) f •
          ContRepresentation.character (models i).rep (models i).continuous_rep)
      g := hsum.hasSum
  have hfg : f = g := by
    have hg_cl : TauCeti.IsClassFunction g := by
      rw [TauCeti.isClassFunction_iff]
      intro x y
      have h1 : HasSum
          (fun i : ι ↦
            TauCeti.characterFourierCoeff (models i) f *
              ContRepresentation.character (models i).rep (models i).continuous_rep
                (y * x * y⁻¹))
          (g (y * x * y⁻¹)) := by
        simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
          (ContinuousMap.evalCLM ℂ (y * x * y⁻¹)).hasSum hg
      have h2 : HasSum
          (fun i : ι ↦
            TauCeti.characterFourierCoeff (models i) f *
              ContRepresentation.character (models i).rep (models i).continuous_rep x)
          (g x) := by
        simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
          (ContinuousMap.evalCLM ℂ x).hasSum hg
      have heq_terms :
          (fun i : ι ↦
            TauCeti.characterFourierCoeff (models i) f *
              ContRepresentation.character (models i).rep (models i).continuous_rep
                (y * x * y⁻¹)) =
          (fun i : ι ↦
            TauCeti.characterFourierCoeff (models i) f *
              ContRepresentation.character (models i).rep (models i).continuous_rep x) := by
        funext i
        rw [ContRepresentation.character_conj]
      rw [heq_terms] at h1
      exact h1.unique h2
    have hcoeff_eq : ∀ j : ι,
        TauCeti.characterFourierCoeff (models j) g =
          TauCeti.characterFourierCoeff (models j) f := by
      intro j
      have hL := (characterCoeffCLM (models j)).hasSum hg
      have hterm :
          (fun i : ι ↦
            characterCoeffCLM (models j)
              (TauCeti.characterFourierCoeff (models i) f •
                ContRepresentation.character (models i).rep (models i).continuous_rep)) =
          fun i : ι ↦ if i = j then TauCeti.characterFourierCoeff (models j) f else 0 := by
        funext i
        change TauCeti.characterFourierCoeff (models j)
            ((TauCeti.characterFourierCoeff (models i) f •
              ContRepresentation.character (models i).rep (models i).continuous_rep : C(G, ℂ)) :
              G → ℂ) = _
        rw [ContinuousMap.coe_smul, TauCeti.characterFourierCoeff_smul,
          characterFourierCoeff_character h i j]
        split_ifs with hij
        · subst hij; simp
        · simp
      rw [hterm] at hL
      have hsingle : HasSum
          (fun i : ι ↦ if i = j then TauCeti.characterFourierCoeff (models j) f else 0)
          (TauCeti.characterFourierCoeff (models j) f) :=
        hasSum_ite_eq j (TauCeti.characterFourierCoeff (models j) f)
      exact hL.unique hsingle
    have hmem : ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (f - g) ∈
        TauCeti.classFunctionLp ℂ ℂ 2 (TauCeti.haarProb G) :=
      TauCeti.toLp_mem_classFunctionLp 2 (f - g) fun x y ↦ by
        have hf_cl := ((hasAbsSummableCharacterExpansion_iff models f).mp hf).1
        simp [TauCeti.isClassFunction_iff.mp hf_cl x y, TauCeti.isClassFunction_iff.mp hg_cl x y]
    have horth : ∀ j : ι,
        ⟪ContRepresentation.characterLp (models j).rep (models j).continuous_rep,
          ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (f - g)⟫_ℂ = 0 := by
      intro j
      rw [inner_characterLp_eq_characterFourierCoeff, characterFourierCoeff_sub, hcoeff_eq j,
        sub_self]
    have htoLp_zero : ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (f - g) = 0 :=
      TauCeti.eq_zero_of_forall_inner_characterLp_eq_zero h hmem horth
    have hae : (f - g : C(G, ℂ)) =ᵐ[TauCeti.haarProb G] (0 : G → ℂ) := by
      have hcoe := ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb G) (𝕜 := ℂ) (f - g)
      rw [htoLp_zero] at hcoe
      filter_upwards [hcoe, Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)] with x hx h0
      rw [← hx, h0]
    have hsub_eq : ((f - g : C(G, ℂ)) : G → ℂ) = (0 : G → ℂ) :=
      ((f - g).continuous.ae_eq_iff_eq (TauCeti.haarProb G) continuous_const).mp hae
    ext x
    exact sub_eq_zero.mp (congrFun hsub_eq x)
  exact hfg.symm ▸ hg

/-- **Pointwise Peter--Weyl character expansion:** under `HasAbsSummableCharacterExpansion`, the
character series converges pointwise at every `x : G` to `f x`. -/
theorem HasAbsSummableCharacterExpansion.hasSum_apply
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) (x : G) :
    HasSum
      (fun i : ι ↦
        TauCeti.characterFourierCoeff (models i) f *
          ContRepresentation.character (models i).rep (models i).continuous_rep x)
      (f x) := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
    (ContinuousMap.evalCLM ℂ x).hasSum (hf.hasSum_continuousMap h)

/-- Pointwise `tsum` form of the Peter--Weyl character expansion. -/
theorem HasAbsSummableCharacterExpansion.tsum_apply
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) (x : G) :
    (∑' i : ι,
        TauCeti.characterFourierCoeff (models i) f *
          ContRepresentation.character (models i).rep (models i).continuous_rep x) =
      f x :=
  (hf.hasSum_apply h x).tsum_eq

end UniformExpansion

/-! ### Finite-product character expansion and sum-integral exchange on $G^E$ -/

section FiniteProductExpansion

private lemma continuous_finset_prod_complex {X κ : Type*} [TopologicalSpace X]
    (s : Finset κ) {f : κ → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_continuousMap_pi {G E : Type*} [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] (F : C(E → G, ℂ)) :
    Measurable (F : (E → G) → ℂ) := by
  let A : StarSubalgebra ℂ C(E → G, ℂ) :=
    { carrier := {H : C(E → G, ℂ) | Measurable (H : (E → G) → ℂ)}
      mul_mem' := fun h₁ h₂ ↦ h₁.mul h₂
      one_mem' := measurable_const
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂
      zero_mem' := measurable_const
      algebraMap_mem' := fun _ ↦ measurable_const
      star_mem' := fun h ↦ Complex.continuous_conj.measurable.comp h }
  have hsep : A.SeparatesPoints := by
    intro U V hUV
    have hex : ∃ e : E, U e ≠ V e := by
      by_contra h
      push Not at h
      exact hUV (funext h)
    obtain ⟨e, he⟩ := hex
    obtain ⟨g, hgU, hgV, _⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := U e)) (isClosed_singleton (x := V e))
      (Set.disjoint_singleton.mpr he)
    let H : C(E → G, ℂ) :=
      ⟨fun W ↦ (g (W e) : ℂ),
        Complex.continuous_ofReal.comp (g.continuous.comp (continuous_apply e))⟩
    refine ⟨H, ⟨H, ?_, rfl⟩, ?_⟩
    · exact Complex.continuous_ofReal.measurable.comp
        (g.continuous.measurable.comp (measurable_pi_apply e))
    · change (g (U e) : ℂ) ≠ (g (V e) : ℂ)
      rw [hgU rfl, hgV rfl]
      norm_num
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : F ∈ closure (A : Set C(E → G, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨u, huA, huTend⟩ := mem_closure_iff_seq_limit.mp hmem
  have hpt : Tendsto (fun n (W : E → G) ↦ u n W) atTop (𝓝 (F : (E → G) → ℂ)) :=
    tendsto_pi_nhds.mpr fun W ↦
      (ContinuousMap.evalCLM ℂ W).continuous.continuousAt.tendsto.comp huTend
  exact measurable_of_tendsto_metrizable huA hpt

private lemma integrable_continuousMap_pi {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Fintype E] (F : C(E → G, ℂ)) :
    Integrable (F : (E → G) → ℂ) (MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G) :=
  Integrable.of_bound (measurable_continuousMap_pi F).aestronglyMeasurable ‖F‖
    (Filter.Eventually.of_forall fun U ↦ ContinuousMap.norm_coe_le_norm F U)

private lemma summable_prod_of_nonneg {P ι : Type*} [Fintype P]
    {a : P → ι → ℝ} (ha_nonneg : ∀ p i, 0 ≤ a p i) (ha_sum : ∀ p, Summable (a p)) :
    Summable fun α : P → ι ↦ ∏ p : P, a p (α p) := by
  refine Fintype.induction_empty_option
    (P := fun Q _ ↦ ∀ (b : Q → ι → ℝ), (∀ p i, 0 ≤ b p i) → (∀ p, Summable (b p)) →
      Summable fun α : Q → ι ↦ ∏ p : Q, b p (α p))
    ?_ ?_ ?_ P a ha_nonneg ha_sum
  · intro α β _ e ih b hb_nonneg hb_sum
    let : Fintype α := Fintype.ofEquiv β e.symm
    have hsum' : Summable fun γ : α → ι ↦ ∏ p : α, b (e p) (γ p) :=
      ih (fun p ↦ b (e p)) (fun p i ↦ hb_nonneg (e p) i) (fun p ↦ hb_sum (e p))
    let eqv : (α → ι) ≃ (β → ι) := Equiv.arrowCongr e (Equiv.refl ι)
    rw [← eqv.summable_iff]
    refine hsum'.congr fun γ ↦ ?_
    change (∏ p : α, b (e p) (γ p)) = ∏ q : β, b q (γ (e.symm q))
    exact Fintype.prod_equiv e (fun p ↦ b (e p) (γ p)) (fun q ↦ b q (γ (e.symm q)))
      fun p ↦ by simp
  · intro _ _ _
    exact Summable.of_finite
  · intro α _ ih b hb_nonneg hb_sum
    have hnone : Summable (b none) := hb_sum none
    have hsome : Summable fun γ : α → ι ↦ ∏ p : α, b (some p) (γ p) :=
      ih (fun p ↦ b (some p)) (fun p i ↦ hb_nonneg (some p) i) (fun p ↦ hb_sum (some p))
    have hprod : Summable fun x : ι × (α → ι) ↦
        b none x.1 * ∏ p : α, b (some p) (x.2 p) :=
      hnone.mul_of_nonneg hsome (hb_nonneg none) fun γ ↦
        Finset.prod_nonneg fun p _ ↦ hb_nonneg (some p) (γ p)
    let eqv : (Option α → ι) ≃ ι × (α → ι) := Equiv.piOptionEquivProd
    rw [← eqv.symm.summable_iff]
    refine hprod.congr fun x ↦ ?_
    change b none x.1 * (∏ p : α, b (some p) (x.2 p)) =
      ∏ q : Option α, b q (eqv.symm x q)
    rw [Fintype.prod_option]
    rfl

private lemma hasSum_prod_complex.{u, v} {P : Type u} {ι : Type v} [Fintype P]
    {a : P → ι → ℂ} (ha_norm : ∀ p, Summable fun i ↦ ‖a p i‖) :
    HasSum (fun α : P → ι ↦ ∏ p : P, a p (α p)) (∏ p : P, ∑' i : ι, a p i) := by
  refine Fintype.induction_empty_option
    (P := fun Q _ ↦ ∀ (b : Q → ι → ℂ), (∀ p, Summable fun i ↦ ‖b p i‖) →
      HasSum (fun α : Q → ι ↦ ∏ p : Q, b p (α p)) (∏ p : Q, ∑' i : ι, b p i))
    ?_ ?_ ?_ P a ha_norm
  · intro α β _ e ih b hb_norm
    let : Fintype α := Fintype.ofEquiv β e.symm
    have hih : HasSum (fun γ : α → ι ↦ ∏ p : α, b (e p) (γ p))
        (∏ p : α, ∑' i : ι, b (e p) i) :=
      ih (fun p ↦ b (e p)) fun p ↦ hb_norm (e p)
    let eqv : (α → ι) ≃ (β → ι) := Equiv.arrowCongr e (Equiv.refl ι)
    rw [← eqv.hasSum_iff]
    have htarget : (∏ p : α, ∑' i : ι, b (e p) i) = ∏ q : β, ∑' i : ι, b q i :=
      Fintype.prod_equiv e (fun p ↦ ∑' i : ι, b (e p) i) (fun q ↦ ∑' i : ι, b q i)
        fun _ ↦ rfl
    rw [← htarget]
    refine hih.congr_fun fun γ ↦ ?_
    change (∏ q : β, b q (γ (e.symm q))) = ∏ p : α, b (e p) (γ p)
    exact (Fintype.prod_equiv e (fun p ↦ b (e p) (γ p)) (fun q ↦ b q (γ (e.symm q)))
      fun p ↦ by simp).symm
  · intro b _
    have h1 :
        (fun α : PEmpty.{u + 1} → ι ↦ ∏ p : PEmpty.{u + 1}, b p (α p)) = fun _ ↦ (1 : ℂ) := by
      funext α
      simp
    rw [h1, Fintype.prod_empty]
    simp
  · intro α _ ih b hb_norm
    have hnone_norm : Summable fun i : ι ↦ ‖b none i‖ := hb_norm none
    have hsome_norm : Summable fun γ : α → ι ↦ ‖∏ p : α, b (some p) (γ p)‖ := by
      have h := summable_prod_of_nonneg (a := fun p i ↦ ‖b (some p) i‖)
        (fun _ _ ↦ norm_nonneg _) (fun p ↦ hb_norm (some p))
      refine h.congr fun γ ↦ ?_
      rw [norm_prod]
    have hsome : HasSum (fun γ : α → ι ↦ ∏ p : α, b (some p) (γ p))
        (∏ p : α, ∑' i : ι, b (some p) i) :=
      ih (fun p ↦ b (some p)) fun p ↦ hb_norm (some p)
    have hprod_sum : Summable fun x : ι × (α → ι) ↦
        b none x.1 * ∏ p : α, b (some p) (x.2 p) := by
      refine Summable.of_norm ?_
      have hm := hnone_norm.mul_of_nonneg hsome_norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _)
      refine hm.congr fun x ↦ ?_
      rw [norm_mul]
    have htsum_eq :
        (∑' x : ι × (α → ι), b none x.1 * ∏ p : α, b (some p) (x.2 p)) =
          (∑' i : ι, b none i) * (∏ p : α, ∑' i : ι, b (some p) i) := by
      rw [← hsome.tsum_eq]
      exact (tsum_mul_tsum_of_summable_norm hnone_norm hsome_norm).symm
    have hprod : HasSum (fun x : ι × (α → ι) ↦ b none x.1 * ∏ p : α, b (some p) (x.2 p))
        ((∑' i : ι, b none i) * ∏ p : α, ∑' i : ι, b (some p) i) :=
      htsum_eq ▸ hprod_sum.hasSum
    let eqv : (Option α → ι) ≃ ι × (α → ι) := Equiv.piOptionEquivProd
    rw [← eqv.symm.hasSum_iff, Fintype.prod_option]
    refine hprod.congr_fun fun x ↦ ?_
    change (∏ q : Option α, b q (eqv.symm x q)) = b none x.1 * ∏ p : α, b (some p) (x.2 p)
    rw [Fintype.prod_option]
    rfl

variable {G ι P E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype P]

private lemma summable_norm_characterFourierCoeff {models : ι → TauCeti.IrrepModel ℂ G}
    {f : C(G, ℂ)} (hf : HasAbsSummableCharacterExpansion models f) :
    Summable fun i : ι ↦ ‖TauCeti.characterFourierCoeff (models i) f‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    ((hasAbsSummableCharacterExpansion_iff models f).mp hf).2
  have h1 : (1 : ℝ) ≤ ((models i).dim : ℝ) := by exact_mod_cast (models i).dim_pos
  calc
    ‖TauCeti.characterFourierCoeff (models i) f‖
      = 1 * ‖TauCeti.characterFourierCoeff (models i) f‖ := (one_mul _).symm
    _ ≤ ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) f‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Summability of finite products of dimension-weighted character coefficient norms over all
assignments `α : P → ι`. -/
theorem summable_prod_dim_mul_norm_characterFourierCoeff
    {models : ι → TauCeti.IrrepModel ℂ G} {Q : P → C(G, ℂ)}
    (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p)) :
    Summable fun α : P → ι ↦
      ∏ p : P, ((models (α p)).dim : ℝ) *
        ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖ :=
  summable_prod_of_nonneg
    (a := fun p i ↦ ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) (Q p)‖)
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (fun p ↦ ((hasAbsSummableCharacterExpansion_iff models (Q p)).mp (hQ p)).2)

/-- Summability of finite products of character Fourier coefficients over all assignments
`α : P → ι`. -/
theorem summable_prod_characterFourierCoeff
    {models : ι → TauCeti.IrrepModel ℂ G} {Q : P → C(G, ℂ)}
    (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p)) :
    Summable fun α : P → ι ↦
      ∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p) :=
  (hasSum_prod_complex (a := fun p i ↦ TauCeti.characterFourierCoeff (models i) (Q p))
    fun p ↦ summable_norm_characterFourierCoeff (hQ p)).summable

/-- Factorization of the `tsum` of finite products of character Fourier coefficients. -/
theorem tsum_prod_characterFourierCoeff
    {models : ι → TauCeti.IrrepModel ℂ G} {Q : P → C(G, ℂ)}
    (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p)) :
    (∑' α : P → ι, ∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) =
      ∏ p : P, ∑' i : ι, TauCeti.characterFourierCoeff (models i) (Q p) :=
  (hasSum_prod_complex (a := fun p i ↦ TauCeti.characterFourierCoeff (models i) (Q p))
    fun p ↦ summable_norm_characterFourierCoeff (hQ p)).tsum_eq

/-- Pointwise finite-product character expansion on $G^P$. -/
theorem hasSum_prod_apply {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) {Q : P → C(G, ℂ)}
    (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p)) (x : P → G) :
    HasSum
      (fun α : P → ι ↦
        (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
          (∏ p : P,
            ContRepresentation.character (models (α p)).rep (models (α p)).continuous_rep (x p)))
      (∏ p : P, Q p (x p)) := by
  have ha_norm : ∀ p : P, Summable fun i : ι ↦
      ‖TauCeti.characterFourierCoeff (models i) (Q p) *
        ContRepresentation.character (models i).rep (models i).continuous_rep (x p)‖ := by
    intro p
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((hasAbsSummableCharacterExpansion_iff models (Q p)).mp (hQ p)).2
    rw [norm_mul]
    calc
      ‖TauCeti.characterFourierCoeff (models i) (Q p)‖ *
          ‖ContRepresentation.character (models i).rep (models i).continuous_rep (x p)‖
        ≤ ‖TauCeti.characterFourierCoeff (models i) (Q p)‖ * ((models i).dim : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_character_le_dim (models i) (x p)) (norm_nonneg _)
      _ = ((models i).dim : ℝ) * ‖TauCeti.characterFourierCoeff (models i) (Q p)‖ := mul_comm _ _
  have hprod := hasSum_prod_complex ha_norm
  have htarget :
      (∏ p : P,
        ∑' i : ι,
          TauCeti.characterFourierCoeff (models i) (Q p) *
            ContRepresentation.character (models i).rep (models i).continuous_rep (x p)) =
      ∏ p : P, Q p (x p) :=
    Finset.prod_congr rfl fun p _ ↦ (hQ p).tsum_apply h (x p)
  rw [htarget] at hprod
  refine hprod.congr_fun fun α ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- Absolute summability of the integrated character-expansion series against a bounded
continuous weight `W` on $G^E$. -/
theorem summable_prod_characterFourierCoeff_mul_integral [T2Space G] [Fintype E]
    {models : ι → TauCeti.IrrepModel ℂ G} {Q : P → C(G, ℂ)}
    (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p))
    {W : (E → G) → ℂ} {C : ℝ} (hW_cont : Continuous W) (hW_bound : ∀ U, ‖W U‖ ≤ C)
    (b : P → (E → G) → G) (hb : ∀ p, Continuous (b p)) :
    Summable fun α : P → ι ↦
      (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
        ∫ U : E → G,
          W U *
            (∏ p : P,
              ContRepresentation.character (models (α p)).rep
                (models (α p)).continuous_rep (b p U))
        ∂(MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G) := by
  let μ : Measure (E → G) := MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hW_bound fun _ ↦ 1)
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
    ((summable_prod_dim_mul_norm_characterFourierCoeff hQ).mul_left C)
  let Gα : C(E → G, ℂ) :=
    ⟨fun U ↦
      W U *
        ∏ p : P,
          ContRepresentation.character (models (α p)).rep
            (models (α p)).continuous_rep (b p U),
      hW_cont.mul (continuous_finset_prod_complex Finset.univ fun p _ ↦
        (ContRepresentation.character (models (α p)).rep
          (models (α p)).continuous_rep).continuous.comp (hb p))⟩
  have hint : Integrable (Gα : (E → G) → ℂ) μ := integrable_continuousMap_pi Gα
  have hint_bound :
      ‖∫ U : E → G, Gα U ∂μ‖ ≤ C * ∏ p : P, ((models (α p)).dim : ℝ) := by
    calc
      ‖∫ U : E → G, Gα U ∂μ‖
        ≤ ∫ U : E → G, ‖Gα U‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : E → G, C * (∏ p : P, ((models (α p)).dim : ℝ)) ∂μ := by
          refine integral_mono hint.norm (integrable_const _) fun U ↦ ?_
          change ‖W U *
              ∏ p : P,
                ContRepresentation.character (models (α p)).rep
                  (models (α p)).continuous_rep (b p U)‖ ≤ _
          rw [norm_mul, norm_prod]
          exact mul_le_mul (hW_bound U)
            (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun p _ ↦ norm_character_le_dim (models (α p)) (b p U))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC
      _ = C * ∏ p : P, ((models (α p)).dim : ℝ) := by simp [μ]
  rw [norm_mul, norm_prod]
  calc
    (∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) *
        ‖∫ U : E → G, Gα U ∂μ‖
      ≤ (∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) *
          (C * ∏ p : P, ((models (α p)).dim : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_bound (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = C *
          ((∏ p : P, ((models (α p)).dim : ℝ)) *
            ∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) := by ring
    _ = C *
          ∏ p : P,
            ((models (α p)).dim : ℝ) *
              ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖ := by
        rw [Finset.prod_mul_distrib]

private noncomputable def piHaarIntegralCLM [T2Space G] [Fintype E] :
    C(E → G, ℂ) →L[ℂ] ℂ :=
  let μ : Measure (E → G) := MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G
  LinearMap.mkContinuous
    { toFun := fun F ↦ ∫ U : E → G, F U ∂μ
      map_add' := fun F₁ F₂ ↦
        integral_add (integrable_continuousMap_pi F₁) (integrable_continuousMap_pi F₂)
      map_smul' := fun c F ↦ by
        simpa [RingHom.id_apply, smul_eq_mul] using
          integral_const_mul c (fun U : E → G ↦ F U) (μ := μ) }
    1
    fun F ↦ by
      change ‖∫ U : E → G, F U ∂μ‖ ≤ 1 * ‖F‖
      rw [one_mul]
      calc
        ‖∫ U : E → G, F U ∂μ‖
          ≤ ∫ U : E → G, ‖F U‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : E → G, ‖F‖ ∂μ :=
            integral_mono (integrable_continuousMap_pi F).norm (integrable_const _)
              fun U ↦ ContinuousMap.norm_coe_le_norm F U
        _ = ‖F‖ := by simp [μ]

/-- **Finite-product sum-integral exchange on $G^E$:** for continuous `W : (E → G) → ℂ`,
continuous maps `b : P → (E → G) → G`, and central functions `Q : P → C(G, ℂ)` with absolutely
summable character expansions over an irreducible skeleton, integration over the product Haar
probability measure on $G^E$ commutes with the expanded character series. -/
theorem integral_mul_prod_eq_tsum_characterFourierCoeff [T2Space G] [Fintype E]
    {models : ι → TauCeti.IrrepModel ℂ G} (h : TauCeti.IsIrrepSkeleton models)
    {Q : P → C(G, ℂ)} (hQ : ∀ p, HasAbsSummableCharacterExpansion models (Q p))
    {W : (E → G) → ℂ} (hW_cont : Continuous W)
    (b : P → (E → G) → G) (hb : ∀ p, Continuous (b p)) :
    (∫ U : E → G, W U * (∏ p : P, Q p (b p U))
        ∂(MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G)) =
      ∑' α : P → ι,
        (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
          ∫ U : E → G,
            W U *
              (∏ p : P,
                ContRepresentation.character (models (α p)).rep
                  (models (α p)).continuous_rep (b p U))
          ∂(MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G) := by
  let μ : Measure (E → G) := MeasureTheory.Measure.pi fun _ : E ↦ TauCeti.haarProb G
  let Wmap : C(E → G, ℂ) := ⟨W, hW_cont⟩
  let F : C(E → G, ℂ) :=
    ⟨fun U ↦ W U * ∏ p : P, Q p (b p U),
      hW_cont.mul (continuous_finset_prod_complex Finset.univ fun p _ ↦
        (Q p).continuous.comp (hb p))⟩
  let term : (P → ι) → C(E → G, ℂ) := fun α ↦
    ⟨fun U ↦
      (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
        (W U *
          ∏ p : P,
            ContRepresentation.character (models (α p)).rep
              (models (α p)).continuous_rep (b p U)),
      continuous_const.mul
        (hW_cont.mul (continuous_finset_prod_complex Finset.univ fun p _ ↦
          (ContRepresentation.character (models (α p)).rep
            (models (α p)).continuous_rep).continuous.comp (hb p)))⟩
  have hsum_term : Summable term := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
      ((summable_prod_dim_mul_norm_characterFourierCoeff hQ).mul_left ‖Wmap‖)
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))).mpr fun U ↦ ?_
    change ‖(∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
      (W U * ∏ p : P, ContRepresentation.character (models (α p)).rep
        (models (α p)).continuous_rep (b p U))‖ ≤ _
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    calc
      (∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) *
          (‖W U‖ *
            ∏ p : P,
              ‖ContRepresentation.character (models (α p)).rep
                (models (α p)).continuous_rep (b p U)‖)
        ≤ (∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) *
            (‖Wmap‖ * ∏ p : P, ((models (α p)).dim : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (ContinuousMap.norm_coe_le_norm Wmap U)
              (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
                fun p _ ↦ norm_character_le_dim (models (α p)) (b p U))
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = ‖Wmap‖ *
            ((∏ p : P, ((models (α p)).dim : ℝ)) *
              ∏ p : P, ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖) := by ring
      _ = ‖Wmap‖ *
            ∏ p : P,
              ((models (α p)).dim : ℝ) *
                ‖TauCeti.characterFourierCoeff (models (α p)) (Q p)‖ := by
          rw [Finset.prod_mul_distrib]
  have hhasSum_F : HasSum term F := by
    have htsum_eq : (∑' α : P → ι, term α) = F := by
      ext U
      have heval : HasSum (fun α : P → ι ↦ term α U) ((∑' α : P → ι, term α) U) := by
        simpa only [ContinuousMap.evalCLM_apply] using
          (ContinuousMap.evalCLM ℂ U).hasSum hsum_term.hasSum
      have hpoint : HasSum (fun α : P → ι ↦ term α U) (F U) := by
        have hmul := (hasSum_prod_apply h hQ (fun p ↦ b p U)).mul_left (W U)
        refine hmul.congr_fun fun α ↦ ?_
        change (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
            (W U *
              ∏ p : P,
                ContRepresentation.character (models (α p)).rep
                  (models (α p)).continuous_rep (b p U)) =
          W U *
            ((∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
              ∏ p : P,
                ContRepresentation.character (models (α p)).rep
                  (models (α p)).continuous_rep (b p U))
        ring
      exact heval.unique hpoint
    exact htsum_eq ▸ hsum_term.hasSum
  have hint_hasSum := (piHaarIntegralCLM (G := G) (E := E)).hasSum hhasSum_F
  change (piHaarIntegralCLM (G := G) (E := E)) F = _
  rw [← hint_hasSum.tsum_eq]
  refine tsum_congr fun α ↦ ?_
  change (∫ U : E → G,
      (∏ p : P, TauCeti.characterFourierCoeff (models (α p)) (Q p)) *
        (W U *
          ∏ p : P,
            ContRepresentation.character (models (α p)).rep
              (models (α p)).continuous_rep (b p U))
    ∂μ) = _
  rw [integral_const_mul]

end FiniteProductExpansion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positivity witness `(0 : ℝ) < 1` for `AddCircle (1 : ℝ)` character-expansion examples. -/
local instance instFactZeroLtOneCharExp : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Discrete topology on `Equiv.Perm (Fin 3)` for finite non-abelian witnesses. -/
local instance instTopologicalSpacePermFinThreeCharExp :
    TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥

/-- `DiscreteTopology` instance for the discrete topology on `Equiv.Perm (Fin 3)`. -/
local instance instDiscreteTopologyPermFinThreeCharExp :
    DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- Borel measurable space on `Equiv.Perm (Fin 3)` for finite non-abelian witnesses. -/
local instance instMeasurableSpacePermFinThreeCharExp :
    MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))

/-- `BorelSpace` instance for the Borel measurable space on `Equiv.Perm (Fin 3)`. -/
local instance instBorelSpacePermFinThreeCharExp :
    BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩

/-- **Positive witness on `Multiplicative (AddCircle (1 : ℝ))`:** the fundamental Fourier
character `fourier 1` has an absolutely summable character expansion with respect to
`TauCeti.fourierIrrepModel (1 : ℝ)`. -/
theorem hasAbsSummableCharacterExpansion_fourier_one_addCircle :
    HasAbsSummableCharacterExpansion (TauCeti.fourierIrrepModel (1 : ℝ))
      (ContRepresentation.character (TauCeti.fourierRep (1 : ℝ) 1)
        (TauCeti.continuous_fourierRep (1 : ℝ) 1)) :=
  hasAbsSummableCharacterExpansion_of_isPositiveType
    (TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ))
    TauCeti.isPositiveType_fourier_one_addCircle.1
    TauCeti.isPositiveType_fourier_one_addCircle.2

/-- **Negative witness on `Equiv.Perm (Fin 3)`:** the Dirac point-mass indicator
`TauCeti.permDirac (Equiv.swap 0 1)` fails `HasAbsSummableCharacterExpansion` for every
family of irreducible models on `S_3` because it is not a class function. -/
theorem not_hasAbsSummableCharacterExpansion_permDirac_swap01
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ (Equiv.Perm (Fin 3))) :
    ¬ HasAbsSummableCharacterExpansion models (TauCeti.permDirac (Equiv.swap 0 1)) :=
  fun hf ↦ TauCeti.not_isClassFunction_permDirac_swap01 hf.1

end Witnesses

end CompactGroupFourier
