module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.SectorialCalculus.ReflexiveReduction

import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Spectrum
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Antidual, Conjugation, and Sesquilinear Duality for Fredholm Operators

This module develops similarity invariance (both complex-linear and continuous antilinear),
full Fredholm and essential-spectrum duality for the Banach transpose `ContinuousLinearMap.precomp`
and the continuous antidual adjoint `ContinuousLinearMap.antidualAdjoint`, and general
sesquilinear/antidual transfer theorems (with and without a commuting antilinear involution) for
bounded operators on complex Banach spaces.

## Main declarations

* `ContinuousLinearMap.strongDualAntidualEquiv`,
  `ContinuousLinearMap.strongDualAntidualEquiv_def`,
  `ContinuousLinearMap.strongDualAntidualEquiv_apply`,
  `ContinuousLinearMap.strongDualAntidualEquiv_symm_apply`,
  `ContinuousLinearMap.strongDualAntidualEquiv_precomp`,
  `ContinuousLinearMap.strongDualAntidualEquiv_symm_antidualAdjoint`:
  canonical antilinear isometry `StrongDual ℂ X ≃ₗᵢ⋆[ℂ] (X →L⋆[ℂ] ℂ)` intertwining `precomp ℂ T`
  with `T.antidualAdjoint`.
* Linear similarity invariance (`e : E ≃L[𝕜] F`, `(e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)`):
  `ContinuousLinearMap.finrank_ker_equiv_comp`,
  `ContinuousLinearMap.finrank_ker_comp_equiv`,
  `ContinuousLinearMap.finrank_quotient_range_equiv_comp`,
  `ContinuousLinearMap.finrank_quotient_range_comp_equiv`,
  `ContinuousLinearMap.finrank_ker_eq_of_comp_eq`,
  `ContinuousLinearMap.finrank_quotient_range_eq_of_comp_eq`,
  `ContinuousLinearMap.index_eq_of_comp_eq`,
  `ContinuousLinearMap.isWeyl_iff_of_comp_eq`,
  `ContinuousLinearMap.isBrowder_iff_of_comp_eq`,
  `ContinuousLinearMap.isUnit_iff_of_comp_eq`,
  `ContinuousLinearMap.spectrum_eq_of_comp_eq`,
  `ContinuousLinearMap.essentialSpectrum_eq_of_comp_eq`,
  `ContinuousLinearMap.weylSpectrum_eq_of_comp_eq`,
  `ContinuousLinearMap.browderSpectrum_eq_of_comp_eq`.
* Semilinear (antilinear) conjugation invariance (`e : E ≃SL[starRingEnd ℂ] F`):
  `ContinuousLinearMap.isFredholm_iff_of_semilinear_conj`,
  `ContinuousLinearMap.finrank_ker_eq_of_semilinear_conj`,
  `ContinuousLinearMap.finrank_quotient_range_eq_of_semilinear_conj`,
  `ContinuousLinearMap.index_eq_of_semilinear_conj`,
  `ContinuousLinearMap.isUnit_iff_of_semilinear_conj`,
  `ContinuousLinearMap.spectrum_eq_star_image_of_semilinear_conj`,
  `ContinuousLinearMap.essentialSpectrum_eq_star_image_of_semilinear_conj`,
  `ContinuousLinearMap.index_smul_sub_of_semilinear_conj`,
  `ContinuousLinearMap.finrank_ker_smul_sub_of_semilinear_conj`,
  `ContinuousLinearMap.finrank_quotient_range_smul_sub_of_semilinear_conj`.
* Banach transpose and antidual adjoint Fredholm/spectral duality:
  `ContinuousLinearMap.isFredholm_precomp_iff`,
  `ContinuousLinearMap.finrank_ker_precomp_of_isFredholm`,
  `ContinuousLinearMap.finrank_quotient_range_precomp_of_isFredholm`,
  `ContinuousLinearMap.essentialSpectrum_precomp`,
  `ContinuousLinearMap.isFredholm_antidualAdjoint_iff`,
  `ContinuousLinearMap.index_antidualAdjoint`,
  `ContinuousLinearMap.finrank_ker_antidualAdjoint`,
  `ContinuousLinearMap.finrank_quotient_range_antidualAdjoint`,
  `ContinuousLinearMap.spectrum_antidualAdjoint`,
  `ContinuousLinearMap.essentialSpectrum_antidualAdjoint`.
* General sesquilinear and antidual duality transfer (via
  `Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X` and via `Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)`), plus
  real-symmetry corollaries removing complex conjugation in the presence of a commuting
  antilinear equivalence `J : X ≃SL[starRingEnd ℂ] X`:
  `ContinuousLinearMap.spectrum_eq_star_image_of_semilinear_dual_intertwine`,
  `ContinuousLinearMap.essentialSpectrum_eq_star_image_of_semilinear_dual_intertwine`,
  `ContinuousLinearMap.fredholm_transfer_of_semilinear_dual_intertwine`,
  `ContinuousLinearMap.spectrum_eq_of_semilinear_dual_intertwine_of_comm_conj`,
  `ContinuousLinearMap.essentialSpectrum_eq_of_semilinear_dual_intertwine_of_comm_conj`,
  `ContinuousLinearMap.fredholm_transfer_of_semilinear_dual_intertwine_of_comm_conj`,
  `ContinuousLinearMap.injective_iff_surjective_of_semilinear_dual_intertwine_of_comm_conj`,
  `ContinuousLinearMap.surjective_iff_injective_of_semilinear_dual_intertwine_of_comm_conj`,
  and the matching `*_of_antidual_intertwine*` family.
* Concrete witnesses on `ℂ`:
  `ContinuousLinearMap.spectrum_complexI_smul_id`,
  `ContinuousLinearMap.spectrum_antidualAdjoint_complexI_smul_id`,
  `ContinuousLinearMap.spectrum_antidualAdjoint_ne_spectrum_complexI_smul_id`,
  `ContinuousLinearMap.spectrum_antidualAdjoint_two_smul_id`.
-/

@[expose] public section

open Module Set Submodule

namespace ContinuousLinearMap

/-! ### Canonical antilinear isometry between strong dual and continuous antidual -/

section StrongDualAntidualEquiv

/-- Canonical antilinear isometric equivalence between the continuous dual `StrongDual ℂ X` and the
continuous antidual `X →L⋆[ℂ] ℂ`, given by postcomposition with complex conjugation `starₗᵢ ℂ`. -/
noncomputable def strongDualAntidualEquiv (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    StrongDual ℂ X ≃ₗᵢ⋆[ℂ] (X →L⋆[ℂ] ℂ) where
  toFun f := ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp f
  invFun φ := ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp φ
  left_inv f := by ext x; simp
  right_inv φ := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
      simpa using f.le_opNorm x
    · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx := (((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv :
        ℂ →L⋆[ℂ] ℂ).comp f).le_opNorm x
      simpa using hx

/-- Definitional expansion of `ContinuousLinearMap.strongDualAntidualEquiv`. -/
theorem strongDualAntidualEquiv_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (f : StrongDual ℂ X) :
    strongDualAntidualEquiv X f =
      ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp f := rfl

@[simp, grind =]
theorem strongDualAntidualEquiv_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (f : StrongDual ℂ X) (x : X) :
    strongDualAntidualEquiv X f x = star (f x) := rfl

@[simp, grind =]
theorem strongDualAntidualEquiv_symm_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (φ : X →L⋆[ℂ] ℂ) (x : X) :
    (strongDualAntidualEquiv X).symm φ x = star (φ x) := rfl

/-- `strongDualAntidualEquiv` intertwines the Banach transpose `precomp ℂ T` with the continuous
antidual adjoint `T.antidualAdjoint`. -/
theorem strongDualAntidualEquiv_precomp {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (f : StrongDual ℂ Y) :
    strongDualAntidualEquiv X (precomp ℂ T f) =
      T.antidualAdjoint (strongDualAntidualEquiv Y f) := by
  ext x
  simp [antidualAdjoint_apply]

/-- Inverse intertwining identity between `T.antidualAdjoint` and `precomp ℂ T`. -/
theorem strongDualAntidualEquiv_symm_antidualAdjoint {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] Y) (φ : Y →L⋆[ℂ] ℂ) :
    (strongDualAntidualEquiv X).symm (T.antidualAdjoint φ) =
      precomp ℂ T ((strongDualAntidualEquiv Y).symm φ) := by
  ext x
  simp [antidualAdjoint_apply]

end StrongDualAntidualEquiv

/-! ### Linear similarity invariance -/

section LinearSimilarity

section FinrankComp

variable {𝕜 E F G H : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
  [AddCommGroup H] [Module 𝕜 H] [TopologicalSpace H]

/-- Postcomposing with a continuous linear equivalence preserves kernel dimension. -/
theorem finrank_ker_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    finrank 𝕜 ((e : F →L[𝕜] G).comp T).ker = finrank 𝕜 T.ker := by
  rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearEquiv.ker_comp]

/-- Precomposing with a continuous linear equivalence preserves kernel dimension. -/
theorem finrank_ker_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    finrank 𝕜 (T.comp (e : G →L[𝕜] E)).ker = finrank 𝕜 T.ker := by
  rw [toLinearMap_comp, LinearMap.ker_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- Postcomposing with a continuous linear equivalence preserves cokernel dimension. -/
theorem finrank_quotient_range_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    finrank 𝕜 (G ⧸ ((e : F →L[𝕜] G).comp T).range) = finrank 𝕜 (F ⧸ T.range) := by
  rw [toLinearMap_comp, LinearMap.range_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  exact (Submodule.Quotient.equiv T.range (T.range.map (e : F →ₗ[𝕜] G)) e.toLinearEquiv rfl)
    |>.finrank_eq.symm

/-- Precomposing with a continuous linear equivalence preserves cokernel dimension. -/
theorem finrank_quotient_range_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    finrank 𝕜 (F ⧸ (T.comp (e : G →L[𝕜] E)).range) = finrank 𝕜 (F ⧸ T.range) := by
  rw [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective)]

/-- Operators intertwined by continuous linear equivalences have equal kernel dimension. -/
theorem finrank_ker_eq_of_comp_eq {T : E →L[𝕜] F} {S : G →L[𝕜] H}
    (e₁ : E ≃L[𝕜] G) (e₂ : F ≃L[𝕜] H)
    (h : (e₂ : F →L[𝕜] H).comp T = S.comp (e₁ : E →L[𝕜] G)) :
    finrank 𝕜 S.ker = finrank 𝕜 T.ker := by
  rw [← finrank_ker_comp_equiv S e₁, ← h, finrank_ker_equiv_comp]

/-- Operators intertwined by continuous linear equivalences have equal cokernel dimension. -/
theorem finrank_quotient_range_eq_of_comp_eq {T : E →L[𝕜] F} {S : G →L[𝕜] H}
    (e₁ : E ≃L[𝕜] G) (e₂ : F ≃L[𝕜] H)
    (h : (e₂ : F →L[𝕜] H).comp T = S.comp (e₁ : E →L[𝕜] G)) :
    finrank 𝕜 (H ⧸ S.range) = finrank 𝕜 (F ⧸ T.range) := by
  rw [← finrank_quotient_range_comp_equiv S e₁, ← h, finrank_quotient_range_equiv_comp]

/-- Operators intertwined by continuous linear equivalences have equal Fredholm index. -/
theorem index_eq_of_comp_eq {T : E →L[𝕜] F} {S : G →L[𝕜] H}
    (e₁ : E ≃L[𝕜] G) (e₂ : F ≃L[𝕜] H)
    (h : (e₂ : F →L[𝕜] H).comp T = S.comp (e₁ : E →L[𝕜] G)) :
    S.index = T.index := by
  rw [← index_comp_equiv S e₁, ← h, index_equiv_comp]

end FinrankComp

section EndomorphismSimilarity

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Linear similarity preserves `ContinuousLinearMap.IsWeyl`. -/
theorem isWeyl_iff_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    T.IsWeyl ↔ S.IsWeyl := by
  rw [isWeyl_iff, isWeyl_iff, isFredholm_iff_of_comp_eq e e h, index_eq_of_comp_eq e e h]

/-- Linear similarity preserves `ContinuousLinearMap.IsBrowder`. -/
theorem isBrowder_iff_of_comp_eq
    (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    T.IsBrowder ↔ S.IsBrowder := by
  have hS : (S : Module.End 𝕜 F) = e.toLinearEquiv.conjRingEquiv (T : Module.End 𝕜 E) := by
    ext y; simpa using (DFunLike.congr_fun h (e.symm y)).symm
  rw [isBrowder_iff, isBrowder_iff, isFredholm_iff_of_comp_eq e e h,
    ← Module.End.ascent_lt_top_iff, ← Module.End.ascent_lt_top_iff,
    ← Module.End.descent_lt_top_iff, ← Module.End.descent_lt_top_iff,
    hS, Module.End.ascent_conjRingEquiv, Module.End.descent_conjRingEquiv]

variable [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

private lemma eq_conjContinuousAlgEquiv_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    S = e.conjContinuousAlgEquiv T := by
  ext y
  simpa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply] using
    (DFunLike.congr_fun h (e.symm y)).symm

/-- Linear similarity preserves invertibility (`IsUnit`). -/
theorem isUnit_iff_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    IsUnit T ↔ IsUnit S := by
  rw [eq_conjContinuousAlgEquiv_of_comp_eq e h]
  exact (MulEquiv.isUnit_map e.conjContinuousAlgEquiv.toRingEquiv.toMulEquiv).symm

private lemma comp_sub_smul_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) (μ : 𝕜) :
    (e : E →L[𝕜] F).comp (T - μ • (1 : E →L[𝕜] E)) =
      (S - μ • (1 : F →L[𝕜] F)).comp (e : E →L[𝕜] F) := by
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [comp_apply, sub_apply, smul_apply, ContinuousLinearEquiv.coe_coe,
    map_sub, map_smul] at hx ⊢
  change e (T x) - μ • e x = S (e x) - μ • e x
  rw [hx]

/-- Linear similarity preserves `spectrum 𝕜`. -/
theorem spectrum_eq_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    spectrum 𝕜 S = spectrum 𝕜 T := by
  rw [eq_conjContinuousAlgEquiv_of_comp_eq e h]
  exact AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv T

/-- Linear similarity preserves `essentialSpectrum 𝕜`. -/
theorem essentialSpectrum_eq_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    essentialSpectrum 𝕜 S = essentialSpectrum 𝕜 T := by
  ext μ
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not]
  exact (isFredholm_iff_of_comp_eq e e (comp_sub_smul_eq e h μ)).symm

/-- Linear similarity preserves `weylSpectrum 𝕜`. -/
theorem weylSpectrum_eq_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    weylSpectrum 𝕜 S = weylSpectrum 𝕜 T := by
  ext μ
  rw [mem_weylSpectrum_iff, mem_weylSpectrum_iff, not_iff_not]
  exact (isWeyl_iff_of_comp_eq e (comp_sub_smul_eq e h μ)).symm

/-- Linear similarity preserves `browderSpectrum 𝕜`. -/
theorem browderSpectrum_eq_of_comp_eq (e : E ≃L[𝕜] F) {T : E →L[𝕜] E} {S : F →L[𝕜] F}
    (h : (e : E →L[𝕜] F).comp T = S.comp (e : E →L[𝕜] F)) :
    browderSpectrum 𝕜 S = browderSpectrum 𝕜 T := by
  ext μ
  rw [mem_browderSpectrum_iff, mem_browderSpectrum_iff, not_iff_not]
  exact (isBrowder_iff_of_comp_eq e (comp_sub_smul_eq e h μ)).symm

end EndomorphismSimilarity

end LinearSimilarity

/-! ### Semilinear (antilinear) continuous equivalence invariance -/

section SemilinearConjugation

universe u₁ u₂

private lemma semilinear_lift_rank_eq {M : Type u₁} {N : Type u₂}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₛₗ[starRingEnd ℂ] N) :
    Cardinal.lift.{u₂, u₁} (Module.rank ℂ M) = Cardinal.lift.{u₁, u₂} (Module.rank ℂ N) :=
  lift_rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv
    (Function.Involutive.bijective star_involutive) e.map_smulₛₗ

private lemma semilinear_finrank_eq {M : Type u₁} {N : Type u₂}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₛₗ[starRingEnd ℂ] N) :
    finrank ℂ M = finrank ℂ N := by
  have h := congrArg Cardinal.toNat (semilinear_lift_rank_eq e)
  simpa [Module.finrank] using h

private lemma semilinear_finiteDimensional {M : Type u₁} {N : Type u₂}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₛₗ[starRingEnd ℂ] N) [FiniteDimensional ℂ M] :
    FiniteDimensional ℂ N :=
  Module.rank_lt_aleph0_iff.mp <| Cardinal.lift_lt_aleph0.mp <|
    (semilinear_lift_rank_eq e) ▸ Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 ℂ M)

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]

private lemma ker_map_eq_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    T.ker.map e₁.toLinearMap = S.ker := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe]
  refine ⟨?_, fun hy ↦ ⟨e₁.symm y, e₂.map_eq_zero_iff.mp (by rw [h, e₁.apply_symm_apply, hy]),
    e₁.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  change S (e₁ x) = 0
  rw [← h x, hx, map_zero]

private lemma range_map_eq_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    T.range.map e₂.toLinearMap = S.range := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe]
  refine ⟨fun ⟨_, ⟨x, rfl⟩, hwx⟩ ↦ ⟨e₁ x, hwx ▸ (h x).symm⟩, fun ⟨y, hwy⟩ ↦
    ⟨T (e₁.symm y), ⟨e₁.symm y, rfl⟩, hwy ▸ (h (e₁.symm y)).trans (by rw [e₁.apply_symm_apply])⟩⟩

private lemma symm_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) (y : G) :
    e₂.symm (S y) = T (e₁.symm y) := by
  have hy := h (e₁.symm y)
  rw [e₁.apply_symm_apply] at hy
  exact e₂.symm_apply_eq.mpr hy.symm

private lemma isFredholm_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) (hT : T.IsFredholm) :
    S.IsFredholm := by
  have hker_eq := ker_map_eq_of_semilinear_conj e₁ e₂ h
  have hrange_eq := range_map_eq_of_semilinear_conj e₁ e₂ h
  have hfun : (S : G → H) = e₂.toHomeomorph ∘ (T : E → F) ∘ e₁.toHomeomorph.symm :=
    funext fun y ↦ (congrArg S (e₁.apply_symm_apply y)).symm.trans (h (e₁.symm y)).symm
  have := hT.finite_ker
  have := hT.finite_coker
  exact ⟨hfun ▸ e₂.toHomeomorph.comp_isStrictMap_iff.mpr
      (e₁.toHomeomorph.symm.isStrictMap_comp_iff.mpr hT.isStrictMap),
    hrange_eq ▸ by simpa [Submodule.map_coe] using e₂.isClosed_image.mpr hT.isClosed_range,
    hker_eq ▸ semilinear_finiteDimensional (e₁.toLinearEquiv.submoduleMap T.ker),
    semilinear_finiteDimensional
      (Submodule.Quotient.equiv T.range S.range e₂.toLinearEquiv hrange_eq),
    hker_eq ▸ hT.closedComplemented_ker.map e₁⟩

/-- Continuous antilinear conjugation preserves `ContinuousLinearMap.IsFredholm`. -/
theorem isFredholm_iff_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    T.IsFredholm ↔ S.IsFredholm :=
  ⟨isFredholm_of_semilinear_conj e₁ e₂ h,
    isFredholm_of_semilinear_conj e₁.symm e₂.symm (symm_semilinear_conj e₁ e₂ h)⟩

/-- Continuous antilinear conjugation preserves kernel dimension. -/
theorem finrank_ker_eq_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    finrank ℂ S.ker = finrank ℂ T.ker := by
  rw [← ker_map_eq_of_semilinear_conj e₁ e₂ h]
  exact (semilinear_finrank_eq (e₁.toLinearEquiv.submoduleMap T.ker)).symm

/-- Continuous antilinear conjugation preserves cokernel dimension. -/
theorem finrank_quotient_range_eq_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    finrank ℂ (H ⧸ S.range) = finrank ℂ (F ⧸ T.range) :=
  (semilinear_finrank_eq (Submodule.Quotient.equiv T.range S.range e₂.toLinearEquiv
    (range_map_eq_of_semilinear_conj e₁ e₂ h))).symm

/-- Continuous antilinear conjugation preserves Fredholm index. -/
theorem index_eq_of_semilinear_conj {T : E →L[ℂ] F} {S : G →L[ℂ] H}
    (e₁ : E ≃SL[starRingEnd ℂ] G) (e₂ : F ≃SL[starRingEnd ℂ] H)
    (h : ∀ x, e₂ (T x) = S (e₁ x)) :
    S.index = T.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    finrank_ker_eq_of_semilinear_conj e₁ e₂ h,
    finrank_quotient_range_eq_of_semilinear_conj e₁ e₂ h]

private lemma isUnit_of_semilinear_conj {A B : Type*}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    (f : A ≃SL[starRingEnd ℂ] B) {P : A →L[ℂ] A} {Q : B →L[ℂ] B}
    (hPQ : ∀ x, f (P x) = Q (f x)) (hP : IsUnit P) : IsUnit Q := by
  obtain ⟨u, rfl⟩ := hP
  let Qinv : B →L[ℂ] B :=
    ((f : A →SL[starRingEnd ℂ] B).comp u.inv).comp (f.symm : B →SL[starRingEnd ℂ] A)
  refine ⟨⟨Q, Qinv, ?_, ?_⟩, rfl⟩
  · ext y; change Q (f (u.inv (f.symm y))) = y
    rw [← hPQ]
    exact (congrArg f (DFunLike.congr_fun u.val_inv (f.symm y))).trans (f.apply_symm_apply y)
  · ext y; change f (u.inv (f.symm (Q y))) = y
    rw [symm_semilinear_conj f f hPQ y]
    exact (congrArg f (DFunLike.congr_fun u.inv_val (f.symm y))).trans (f.apply_symm_apply y)

/-- Continuous antilinear conjugation preserves invertibility (`IsUnit`). -/
theorem isUnit_iff_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) :
    IsUnit T ↔ IsUnit S :=
  ⟨isUnit_of_semilinear_conj e h,
    isUnit_of_semilinear_conj e.symm (symm_semilinear_conj e e h)⟩

section SemilinearSpectral

variable [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]

private lemma semilinear_conj_smul_sub (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) (z : ℂ) (x : E) :
    e ((z • (1 : E →L[ℂ] E) - T) x) = (star z • (1 : F →L[ℂ] F) - S) (e x) := by
  simp only [sub_apply, smul_apply, map_sub, e.map_smulₛₗ, h x, RCLike.star_def]
  rfl

private lemma semilinear_conj_sub_smul (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) (z : ℂ) (x : E) :
    e ((T - z • (1 : E →L[ℂ] E)) x) = (S - star z • (1 : F →L[ℂ] F)) (e x) := by
  simp only [sub_apply, smul_apply, map_sub, e.map_smulₛₗ, h x, RCLike.star_def]
  rfl

/-- Continuous antilinear conjugation conjugates the algebra spectrum:
$\sigma(S) = \{\bar z : z \in \sigma(T)\}$. -/
theorem spectrum_eq_star_image_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) :
    spectrum ℂ S = star '' spectrum ℂ T := by
  ext μ
  rw [Set.mem_image]
  constructor
  · intro hμ
    refine ⟨star μ, ?_, star_star μ⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
    intro hu
    exact hμ ((isUnit_iff_of_semilinear_conj e
      (by simpa only [star_star] using semilinear_conj_smul_sub e h (star μ))).mp hu)
  · rintro ⟨z, hz, rfl⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz ⊢
    intro hu
    exact hz ((isUnit_iff_of_semilinear_conj e (semilinear_conj_smul_sub e h z)).mpr hu)

/-- Continuous antilinear conjugation conjugates the Fredholm essential spectrum:
$\sigma_{\mathrm{ess}}(S) = \{\bar z : z \in \sigma_{\mathrm{ess}}(T)\}$. -/
theorem essentialSpectrum_eq_star_image_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) :
    essentialSpectrum ℂ S = star '' essentialSpectrum ℂ T := by
  ext μ
  rw [Set.mem_image]
  constructor
  · intro hμ
    refine ⟨star μ, ?_, star_star μ⟩
    rw [mem_essentialSpectrum_iff] at hμ ⊢
    intro hF
    exact hμ ((isFredholm_iff_of_semilinear_conj e e
      (by simpa only [star_star] using semilinear_conj_sub_smul e h (star μ))).mp hF)
  · rintro ⟨z, hz, rfl⟩
    rw [mem_essentialSpectrum_iff] at hz ⊢
    intro hF
    exact hz ((isFredholm_iff_of_semilinear_conj e e (semilinear_conj_sub_smul e h z)).mpr hF)

/-- Continuous antilinear conjugation preserves the Fredholm index of $\lambda I - T$ at conjugate
spectral parameters. -/
theorem index_smul_sub_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) (z : ℂ) :
    (star z • (1 : F →L[ℂ] F) - S).index = (z • (1 : E →L[ℂ] E) - T).index :=
  index_eq_of_semilinear_conj e e (semilinear_conj_smul_sub e h z)

/-- Continuous antilinear conjugation preserves kernel dimension of $\lambda I - T$ at conjugate
spectral parameters. -/
theorem finrank_ker_smul_sub_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) (z : ℂ) :
    finrank ℂ (star z • (1 : F →L[ℂ] F) - S).ker =
      finrank ℂ (z • (1 : E →L[ℂ] E) - T).ker :=
  finrank_ker_eq_of_semilinear_conj e e (semilinear_conj_smul_sub e h z)

/-- Continuous antilinear conjugation preserves cokernel dimension of $\lambda I - T$ at conjugate
spectral parameters. -/
theorem finrank_quotient_range_smul_sub_of_semilinear_conj (e : E ≃SL[starRingEnd ℂ] F)
    {T : E →L[ℂ] E} {S : F →L[ℂ] F} (h : ∀ x, e (T x) = S (e x)) (z : ℂ) :
    finrank ℂ (F ⧸ (star z • (1 : F →L[ℂ] F) - S).range) =
      finrank ℂ (E ⧸ (z • (1 : E →L[ℂ] E) - T).range) :=
  finrank_quotient_range_eq_of_semilinear_conj e e (semilinear_conj_smul_sub e h z)

end SemilinearSpectral

end SemilinearConjugation

/-! ### Fredholm and spectral duality for `precomp` and `antidualAdjoint` -/

section PrecompAndAntidualDuality

section PrecompBanach

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A bounded operator between complex Banach spaces is Fredholm if and only if its Banach
transpose `precomp ℂ T` is Fredholm. -/
theorem isFredholm_precomp_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).IsFredholm ↔ T.IsFredholm := by
  refine ⟨fun hT' ↦ ?_, IsFredholm.precomp⟩
  have hclosed_T : IsClosed (T.range : Set Y) :=
    (isClosed_range_precomp_iff T).mp hT'.isClosed_range
  -- Cokernel of `T` embeds into `Dual ℂ (ker (precomp ℂ T))` via Hahn–Banach on the closed-range
  -- Banach quotient `Y ⧸ T.range`.
  have hcoker : FiniteDimensional ℂ (Y ⧸ T.range) := by
    let : NormedAddCommGroup (Y ⧸ T.range) := Submodule.Quotient.normedAddCommGroup T.range
    let : NormedSpace ℂ (Y ⧸ T.range) := Submodule.Quotient.normedSpace T.range ℂ
    have hfin_ker' :
        FiniteDimensional ℂ (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker :=
      hT'.finite_ker
    let Φ : (Y ⧸ T.range) →ₗ[ℂ]
        Dual ℂ (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker :=
      T.range.liftQ
        { toFun := fun y ↦
            { toFun := fun g ↦ (g : StrongDual ℂ Y) y
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          map_add' := fun y₁ y₂ ↦ by ext g; exact map_add (g : StrongDual ℂ Y) y₁ y₂
          map_smul' := fun c y ↦ by ext g; exact map_smul (g : StrongDual ℂ Y) c y }
        (by
          rintro _ ⟨x, rfl⟩
          ext g
          exact DFunLike.congr_fun (LinearMap.mem_ker.mp g.2) x)
    refine FiniteDimensional.of_injective Φ (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T.range q
    by_contra hne
    have hny : ‖(Submodule.Quotient.mk y : Y ⧸ T.range)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    obtain ⟨ψ, _, hψ_val⟩ := exists_dual_vector ℂ (Submodule.Quotient.mk y : Y ⧸ T.range) hny
    let g : StrongDual ℂ Y := ψ.comp T.range.mkQL
    have hg_ker : g ∈ (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker := by
      rw [LinearMap.mem_ker]
      ext x
      change ψ (T.range.mkQL (T x)) = 0
      have hx : T.range.mkQL (T x) = 0 :=
        (Submodule.Quotient.mk_eq_zero T.range).mpr ⟨x, rfl⟩
      rw [hx, map_zero]
    have h0 : g y = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hq) ⟨g, hg_ker⟩
    exact hny (Complex.ofReal_eq_zero.mp (hψ_val.symm.trans h0))
  -- Kernel of `T` injects into `Dual ℂ (StrongDual ℂ X ⧸ (precomp ℂ T).range)` via Hahn–Banach.
  have hker : FiniteDimensional ℂ T.ker := by
    let P := (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X)
    have hfin_coker' : FiniteDimensional ℂ (StrongDual ℂ X ⧸ P.range) := hT'.finite_coker
    let Ψ : T.ker →ₗ[ℂ] Dual ℂ (StrongDual ℂ X ⧸ P.range) :=
      { toFun := fun x ↦
          P.range.liftQ
            { toFun := fun f ↦ f (x : X)
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
            (by
              rintro _ ⟨g, rfl⟩
              change g (T (x : X)) = 0
              have hx0 : T (x : X) = 0 := LinearMap.mem_ker.mp x.2
              rw [hx0, map_zero])
        map_add' := fun x₁ x₂ ↦ by
          ext f
          exact map_add f (x₁ : X) (x₂ : X)
        map_smul' := fun c x ↦ by
          ext f
          exact map_smul f c (x : X) }
    refine FiniteDimensional.of_injective Ψ (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hnx : ‖(x : X)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hne (Subtype.ext h0)
    obtain ⟨f, _, hf_val⟩ := exists_dual_vector ℂ (x : X) hnx
    have h0 : f (x : X) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk f)
    exact hnx (Complex.ofReal_eq_zero.mp (hf_val.symm.trans h0))
  exact IsFredholm.of_finite_ker_coker T hker hcoker

/-- For a Fredholm operator `T` between complex normed spaces, the kernel dimension of `precomp ℂ T`
equals the cokernel dimension of `T`. -/
theorem finrank_ker_precomp_of_isFredholm {T : X →L[ℂ] Y} (hT : T.IsFredholm) :
    finrank ℂ (precomp ℂ T : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X).ker =
      finrank ℂ (Y ⧸ T.range) := by
  have := hT.finite_coker
  exact finrank_ker_precomp_eq_finrank_quotient_range T hT.isClosed_range

/-- The Fredholm essential spectrum of the Banach transpose `precomp ℂ T` equals that of `T`. -/
theorem essentialSpectrum_precomp [CompleteSpace X] (T : X →L[ℂ] X) :
    essentialSpectrum ℂ (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      essentialSpectrum ℂ T := by
  ext μ
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not]
  have hshift :
      (precomp ℂ (T - μ • (1 : X →L[ℂ] X)) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) - μ • 1 := by
    ext f x; simp
  rw [← hshift, isFredholm_precomp_iff]

end PrecompBanach

section AntidualBanach

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A bounded operator between complex Banach spaces is Fredholm if and only if its continuous
antidual adjoint `T.antidualAdjoint` is Fredholm. -/
@[simp]
theorem isFredholm_antidualAdjoint_iff [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y) :
    T.antidualAdjoint.IsFredholm ↔ T.IsFredholm := by
  rw [← isFredholm_precomp_iff T]
  exact (isFredholm_iff_of_semilinear_conj
    (strongDualAntidualEquiv Y).toContinuousLinearEquiv
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T)).symm

/-- For a Fredholm operator `T` between complex normed spaces, `T.antidualAdjoint` negates the
Fredholm index. -/
@[simp]
theorem index_antidualAdjoint {T : X →L[ℂ] Y} (hT : T.IsFredholm) :
    T.antidualAdjoint.index = -T.index := by
  rw [index_eq_of_semilinear_conj
    (strongDualAntidualEquiv Y).toContinuousLinearEquiv
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T)]
  exact index_precomp hT

/-- For a Fredholm operator `T` between complex normed spaces, the kernel dimension of
`T.antidualAdjoint` equals the cokernel dimension of `T`. -/
theorem finrank_ker_antidualAdjoint {T : X →L[ℂ] Y} (hT : T.IsFredholm) :
    finrank ℂ T.antidualAdjoint.ker = finrank ℂ (Y ⧸ T.range) := by
  rw [finrank_ker_eq_of_semilinear_conj
    (strongDualAntidualEquiv Y).toContinuousLinearEquiv
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T)]
  exact finrank_ker_precomp_of_isFredholm hT

/-- For a Fredholm operator `T` between complex normed spaces, the cokernel dimension of
`T.antidualAdjoint` equals the kernel dimension of `T`. -/
theorem finrank_quotient_range_antidualAdjoint {T : X →L[ℂ] Y} (hT : T.IsFredholm) :
    finrank ℂ ((X →L⋆[ℂ] ℂ) ⧸ T.antidualAdjoint.range) = finrank ℂ T.ker := by
  rw [finrank_quotient_range_eq_of_semilinear_conj
    (strongDualAntidualEquiv Y).toContinuousLinearEquiv
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T)]
  exact finrank_quotient_range_precomp hT

/-- The spectrum of the continuous antidual adjoint `T.antidualAdjoint` is the complex conjugate of
the spectrum of `T`. -/
@[simp]
theorem spectrum_antidualAdjoint [CompleteSpace X] (T : X →L[ℂ] X) :
    spectrum ℂ T.antidualAdjoint = star '' spectrum ℂ T := by
  rw [spectrum_eq_star_image_of_semilinear_conj
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T), spectrum_precomp]

/-- The Fredholm essential spectrum of `T.antidualAdjoint` is the complex conjugate of the
essential spectrum of `T`. -/
theorem essentialSpectrum_antidualAdjoint [CompleteSpace X] (T : X →L[ℂ] X) :
    essentialSpectrum ℂ T.antidualAdjoint = star '' essentialSpectrum ℂ T := by
  rw [essentialSpectrum_eq_star_image_of_semilinear_conj
    (strongDualAntidualEquiv X).toContinuousLinearEquiv
    (strongDualAntidualEquiv_precomp T), essentialSpectrum_precomp]

end AntidualBanach

end PrecompAndAntidualDuality

/-! ### General sesquilinear and antidual duality transfer theorems -/

section SesquilinearDualityTransfer

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

section ViaStrongDual

private lemma semilinear_dual_intertwine_eq {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x)) (y : Y) :
    Φ (B y) = (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (Φ y) := by
  ext x; exact hΦ y x

private lemma star_image_eq_self_of_comm_conj {T : X →L[ℂ] X}
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x)) :
    star '' spectrum ℂ T = spectrum ℂ T ∧
      star '' essentialSpectrum ℂ T = essentialSpectrum ℂ T :=
  ⟨(spectrum_eq_star_image_of_semilinear_conj J hJ).symm,
    (essentialSpectrum_eq_star_image_of_semilinear_conj J hJ).symm⟩

private lemma eq_star_image_of_star_image_eq {s t : Set ℂ} (h : t = star '' s) :
    s = star '' t := by
  ext μ
  refine ⟨fun hμ ↦ ⟨star μ, h ▸ ⟨μ, hμ, rfl⟩, star_star μ⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rw [h] at hz
  obtain ⟨w, hw, hzw⟩ := hz
  have : w = star z := by rw [← hzw, star_star]
  rwa [← this]

/-- **Sesquilinear duality spectral transfer** via a continuous antilinear equivalence
$\Phi : Y \simeq_{SL} X'$ intertwining $B$ and $T$ ($\Phi(B y)(x) = \Phi(y)(T x)$):
$\sigma(B) = \overline{\sigma(T)}$. -/
theorem spectrum_eq_star_image_of_semilinear_dual_intertwine [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x)) :
    spectrum ℂ B = star '' spectrum ℂ T :=
  eq_star_image_of_star_image_eq <| by
    simpa [spectrum_precomp] using
      spectrum_eq_star_image_of_semilinear_conj Φ (semilinear_dual_intertwine_eq Φ hΦ)

/-- **Sesquilinear duality essential-spectrum transfer** via
$\Phi : Y \simeq_{SL} X'$: $\sigma_{\mathrm{ess}}(B) = \overline{\sigma_{\mathrm{ess}}(T)}$. -/
theorem essentialSpectrum_eq_star_image_of_semilinear_dual_intertwine [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x)) :
    essentialSpectrum ℂ B = star '' essentialSpectrum ℂ T := by
  have h1 :=
    essentialSpectrum_eq_star_image_of_semilinear_conj Φ (semilinear_dual_intertwine_eq Φ hΦ)
  rw [essentialSpectrum_precomp] at h1
  exact eq_star_image_of_star_image_eq h1

/-- **Sesquilinear duality Fredholm index and defect transfer** at conjugate spectral parameters
$\bar\lambda$ versus $\lambda$ via $\Phi : Y \simeq_{SL} X'$. -/
theorem fredholm_transfer_of_semilinear_dual_intertwine {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    (star z • (1 : Y →L[ℂ] Y) - B).IsFredholm ∧
      (z • (1 : X →L[ℂ] X) - T).IsFredholm ∧
      finrank ℂ (star z • (1 : Y →L[ℂ] Y) - B).ker =
        finrank ℂ (X ⧸ (z • (1 : X →L[ℂ] X) - T).range) ∧
      finrank ℂ (Y ⧸ (star z • (1 : Y →L[ℂ] Y) - B).range) =
        finrank ℂ (z • (1 : X →L[ℂ] X) - T).ker ∧
      (star z • (1 : Y →L[ℂ] Y) - B).index = -(z • (1 : X →L[ℂ] X) - T).index := by
  have hT_fred : (z • (1 : X →L[ℂ] X) - T).IsFredholm := by
    simpa only [neg_sub] using (not_not.mp ((mem_essentialSpectrum_iff).not.mp hz)).neg
  have hpre :
      (precomp ℂ (z • (1 : X →L[ℂ] X) - T) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        z • 1 - (precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
    ext f x; simp
  have hconj : ∀ y, Φ ((star z • (1 : Y →L[ℂ] Y) - B) y) =
      (precomp ℂ (z • (1 : X →L[ℂ] X) - T) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (Φ y) := by
    intro y
    rw [hpre]
    simpa only [star_star] using
      semilinear_conj_smul_sub Φ (semilinear_dual_intertwine_eq Φ hΦ) (star z) y
  exact ⟨(isFredholm_iff_of_semilinear_conj Φ Φ hconj).mpr hT_fred.precomp, hT_fred,
    (finrank_ker_eq_of_semilinear_conj Φ Φ hconj).symm.trans
      (finrank_ker_precomp_of_isFredholm hT_fred),
    (finrank_quotient_range_eq_of_semilinear_conj Φ Φ hconj).symm.trans
      (finrank_quotient_range_precomp hT_fred),
    (index_eq_of_semilinear_conj Φ Φ hconj).symm.trans (index_precomp hT_fred)⟩

/-- **Real-symmetry spectral transfer** via $\Phi : Y \simeq_{SL} X'$ when $T$ commutes with a
continuous antilinear equivalence $J : X \simeq_{SL} X$: $\sigma(B) = \sigma(T)$ without complex
conjugation. -/
theorem spectrum_eq_of_semilinear_dual_intertwine_of_comm_conj [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x)) :
    spectrum ℂ B = spectrum ℂ T := by
  rw [spectrum_eq_star_image_of_semilinear_dual_intertwine Φ hΦ,
    (star_image_eq_self_of_comm_conj J hJ).1]

/-- **Real-symmetry essential-spectrum transfer** via $\Phi : Y \simeq_{SL} X'$ when $T$ commutes
with $J : X \simeq_{SL} X$: $\sigma_{\mathrm{ess}}(B) = \sigma_{\mathrm{ess}}(T)$. -/
theorem essentialSpectrum_eq_of_semilinear_dual_intertwine_of_comm_conj [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x)) :
    essentialSpectrum ℂ B = essentialSpectrum ℂ T := by
  rw [essentialSpectrum_eq_star_image_of_semilinear_dual_intertwine Φ hΦ,
    (star_image_eq_self_of_comm_conj J hJ).2]

/-- **Real-symmetry Fredholm transfer** at the same spectral parameter $\lambda \notin
\sigma_{\mathrm{ess}}(T)$ via $\Phi : Y \simeq_{SL} X'$ when $T$ commutes with
$J : X \simeq_{SL} X$. -/
theorem fredholm_transfer_of_semilinear_dual_intertwine_of_comm_conj
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    (z • (1 : Y →L[ℂ] Y) - B).IsFredholm ∧
      (z • (1 : X →L[ℂ] X) - T).IsFredholm ∧
      finrank ℂ (z • (1 : Y →L[ℂ] Y) - B).ker =
        finrank ℂ (X ⧸ (z • (1 : X →L[ℂ] X) - T).range) ∧
      finrank ℂ (Y ⧸ (z • (1 : Y →L[ℂ] Y) - B).range) =
        finrank ℂ (z • (1 : X →L[ℂ] X) - T).ker ∧
      (z • (1 : Y →L[ℂ] Y) - B).index = -(z • (1 : X →L[ℂ] X) - T).index := by
  have hstar_notMem : star z ∉ essentialSpectrum ℂ T := fun hmem ↦
    hz ((star_image_eq_self_of_comm_conj J hJ).2 ▸ ⟨star z, hmem, star_star z⟩)
  obtain ⟨hB, _, hker, hcoker, hind⟩ :=
    fredholm_transfer_of_semilinear_dual_intertwine Φ hΦ hstar_notMem
  rw [star_star] at hB hker hcoker hind
  have hT : (z • (1 : X →L[ℂ] X) - T).IsFredholm := by
    simpa only [neg_sub] using (not_not.mp ((mem_essentialSpectrum_iff).not.mp hz)).neg
  exact ⟨hB, hT,
    hker.trans (finrank_quotient_range_smul_sub_of_semilinear_conj J hJ z),
    hcoker.trans (finrank_ker_smul_sub_of_semilinear_conj J hJ z),
    hind.trans (congrArg Neg.neg (index_smul_sub_of_semilinear_conj J hJ z))⟩

/-- Injectivity of $\lambda I - B$ is equivalent to surjectivity of $\lambda I - T$ for
$\lambda \notin \sigma_{\mathrm{ess}}(T)$ under real-symmetry sesquilinear duality via
$\Phi : Y \simeq_{SL} X'$. -/
theorem injective_iff_surjective_of_semilinear_dual_intertwine_of_comm_conj
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    Function.Injective (z • (1 : Y →L[ℂ] Y) - B) ↔
      Function.Surjective (z • (1 : X →L[ℂ] X) - T) := by
  obtain ⟨hB, hT, hker, _, _⟩ :=
    fredholm_transfer_of_semilinear_dual_intertwine_of_comm_conj Φ hΦ J hJ hz
  have := hB.finite_ker
  have := hT.finite_coker
  change Function.Injective (z • (1 : Y →L[ℂ] Y) - B).toLinearMap ↔
    Function.Surjective (z • (1 : X →L[ℂ] X) - T).toLinearMap
  rw [← LinearMap.ker_eq_bot, ← LinearMap.range_eq_top, ← Submodule.finrank_eq_zero,
    hker, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff]

/-- Surjectivity of $\lambda I - B$ is equivalent to injectivity of $\lambda I - T$ for
$\lambda \notin \sigma_{\mathrm{ess}}(T)$ under real-symmetry sesquilinear duality via
$\Phi : Y \simeq_{SL} X'$. -/
theorem surjective_iff_injective_of_semilinear_dual_intertwine_of_comm_conj
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Φ : Y ≃SL[starRingEnd ℂ] StrongDual ℂ X) (hΦ : ∀ y x, Φ (B y) x = Φ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    Function.Surjective (z • (1 : Y →L[ℂ] Y) - B) ↔
      Function.Injective (z • (1 : X →L[ℂ] X) - T) := by
  obtain ⟨hB, hT, _, hcoker, _⟩ :=
    fredholm_transfer_of_semilinear_dual_intertwine_of_comm_conj Φ hΦ J hJ hz
  have := hB.finite_coker
  have := hT.finite_ker
  change Function.Surjective (z • (1 : Y →L[ℂ] Y) - B).toLinearMap ↔
    Function.Injective (z • (1 : X →L[ℂ] X) - T).toLinearMap
  rw [← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot, ← Submodule.Quotient.subsingleton_iff,
    ← Module.finrank_zero_iff (R := ℂ), hcoker, Submodule.finrank_eq_zero]

end ViaStrongDual

section ViaAntidual

private noncomputable def toStrongDualEquiv (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) :
    Y ≃SL[starRingEnd ℂ] StrongDual ℂ X :=
  Ψ.trans (strongDualAntidualEquiv X).symm.toContinuousLinearEquiv

private lemma toStrongDualEquiv_intertwine {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x)) (y : Y) (x : X) :
    toStrongDualEquiv Ψ (B y) x = toStrongDualEquiv Ψ y (T x) :=
  congrArg star (hΨ y x)

/-- **Antidual duality spectral transfer** via a continuous linear equivalence
$\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$ intertwining $B$ and $T$
($\Psi(B y)(x) = \Psi(y)(T x)$): $\sigma(B) = \overline{\sigma(T)}$. -/
theorem spectrum_eq_star_image_of_antidual_intertwine [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x)) :
    spectrum ℂ B = star '' spectrum ℂ T :=
  spectrum_eq_star_image_of_semilinear_dual_intertwine (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ)

/-- **Antidual duality essential-spectrum transfer** via
$\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$:
$\sigma_{\mathrm{ess}}(B) = \overline{\sigma_{\mathrm{ess}}(T)}$. -/
theorem essentialSpectrum_eq_star_image_of_antidual_intertwine [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x)) :
    essentialSpectrum ℂ B = star '' essentialSpectrum ℂ T :=
  essentialSpectrum_eq_star_image_of_semilinear_dual_intertwine (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ)

/-- **Antidual duality Fredholm index and defect transfer** at conjugate spectral parameters
$\bar\lambda$ versus $\lambda$ via $\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$. -/
theorem fredholm_transfer_of_antidual_intertwine {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    (star z • (1 : Y →L[ℂ] Y) - B).IsFredholm ∧
      (z • (1 : X →L[ℂ] X) - T).IsFredholm ∧
      finrank ℂ (star z • (1 : Y →L[ℂ] Y) - B).ker =
        finrank ℂ (X ⧸ (z • (1 : X →L[ℂ] X) - T).range) ∧
      finrank ℂ (Y ⧸ (star z • (1 : Y →L[ℂ] Y) - B).range) =
        finrank ℂ (z • (1 : X →L[ℂ] X) - T).ker ∧
      (star z • (1 : Y →L[ℂ] Y) - B).index = -(z • (1 : X →L[ℂ] X) - T).index :=
  fredholm_transfer_of_semilinear_dual_intertwine (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) hz

/-- **Real-symmetry spectral transfer** via $\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$ when
$T$ commutes with $J : X \simeq_{SL} X$: $\sigma(B) = \sigma(T)$. -/
theorem spectrum_eq_of_antidual_intertwine_of_comm_conj [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x)) :
    spectrum ℂ B = spectrum ℂ T :=
  spectrum_eq_of_semilinear_dual_intertwine_of_comm_conj (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) J hJ

/-- **Real-symmetry essential-spectrum transfer** via
$\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$ when $T$ commutes with $J : X \simeq_{SL} X$:
$\sigma_{\mathrm{ess}}(B) = \sigma_{\mathrm{ess}}(T)$. -/
theorem essentialSpectrum_eq_of_antidual_intertwine_of_comm_conj [CompleteSpace X]
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x)) :
    essentialSpectrum ℂ B = essentialSpectrum ℂ T :=
  essentialSpectrum_eq_of_semilinear_dual_intertwine_of_comm_conj (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) J hJ

/-- **Real-symmetry Fredholm transfer** at the same spectral parameter $\lambda \notin
\sigma_{\mathrm{ess}}(T)$ via $\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$ when $T$ commutes
with $J : X \simeq_{SL} X$. -/
theorem fredholm_transfer_of_antidual_intertwine_of_comm_conj {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    (z • (1 : Y →L[ℂ] Y) - B).IsFredholm ∧
      (z • (1 : X →L[ℂ] X) - T).IsFredholm ∧
      finrank ℂ (z • (1 : Y →L[ℂ] Y) - B).ker =
        finrank ℂ (X ⧸ (z • (1 : X →L[ℂ] X) - T).range) ∧
      finrank ℂ (Y ⧸ (z • (1 : Y →L[ℂ] Y) - B).range) =
        finrank ℂ (z • (1 : X →L[ℂ] X) - T).ker ∧
      (z • (1 : Y →L[ℂ] Y) - B).index = -(z • (1 : X →L[ℂ] X) - T).index :=
  fredholm_transfer_of_semilinear_dual_intertwine_of_comm_conj (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) J hJ hz

/-- Injectivity of $\lambda I - B$ is equivalent to surjectivity of $\lambda I - T$ for
$\lambda \notin \sigma_{\mathrm{ess}}(T)$ under real-symmetry antidual duality via
$\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$. -/
theorem injective_iff_surjective_of_antidual_intertwine_of_comm_conj
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    Function.Injective (z • (1 : Y →L[ℂ] Y) - B) ↔
      Function.Surjective (z • (1 : X →L[ℂ] X) - T) :=
  injective_iff_surjective_of_semilinear_dual_intertwine_of_comm_conj (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) J hJ hz

/-- Surjectivity of $\lambda I - B$ is equivalent to injectivity of $\lambda I - T$ for
$\lambda \notin \sigma_{\mathrm{ess}}(T)$ under real-symmetry antidual duality via
$\Psi : Y \simeq_L (X \to_{L\star} \mathbb{C})$. -/
theorem surjective_iff_injective_of_antidual_intertwine_of_comm_conj
    {T : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (Ψ : Y ≃L[ℂ] (X →L⋆[ℂ] ℂ)) (hΨ : ∀ y x, Ψ (B y) x = Ψ y (T x))
    (J : X ≃SL[starRingEnd ℂ] X) (hJ : ∀ x, J (T x) = T (J x))
    {z : ℂ} (hz : z ∉ essentialSpectrum ℂ T) :
    Function.Surjective (z • (1 : Y →L[ℂ] Y) - B) ↔
      Function.Injective (z • (1 : X →L[ℂ] X) - T) :=
  surjective_iff_injective_of_semilinear_dual_intertwine_of_comm_conj (toStrongDualEquiv Ψ)
    (toStrongDualEquiv_intertwine Ψ hΨ) J hJ hz

end ViaAntidual

end SesquilinearDualityTransfer

/-! ### Nontrivial positive and negative witnesses on `ℂ` -/

section Witnesses

private lemma spectrum_scalar_id (c : ℂ) :
    spectrum ℂ (c • ContinuousLinearMap.id ℂ ℂ) = {c} := by
  ext z
  rw [spectrum.mem_iff, Set.mem_singleton_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_bijective]
  have hsub : (z • (1 : ℂ →L[ℂ] ℂ) - c • ContinuousLinearMap.id ℂ ℂ) =
      (z - c) • ContinuousLinearMap.id ℂ ℂ := by ext; simp
  rw [hsub]
  refine ⟨fun hnot ↦ by_contra fun hne ↦ ?_, fun hzc hbij ↦ zero_ne_one (hbij.1 (by simp [hzc]))⟩
  have hzc : z - c ≠ 0 := sub_ne_zero.mpr hne
  exact hnot ⟨fun x y hxy ↦ mul_left_cancel₀ hzc (by simpa using hxy),
    fun y ↦ ⟨(z - c)⁻¹ * y, by simp [mul_inv_cancel_left₀ hzc]⟩⟩

/-- On `ℂ`, the scalar operator `Complex.I • id` has spectrum `{Complex.I}`. -/
theorem spectrum_complexI_smul_id :
    spectrum ℂ (Complex.I • ContinuousLinearMap.id ℂ ℂ) = {Complex.I} :=
  spectrum_scalar_id Complex.I

/-- On `ℂ`, the continuous antidual adjoint of `Complex.I • id` has spectrum `{-Complex.I}`,
confirming that complex conjugation genuinely occurs in antidual spectral duality. -/
theorem spectrum_antidualAdjoint_complexI_smul_id :
    spectrum ℂ (Complex.I • ContinuousLinearMap.id ℂ ℂ).antidualAdjoint = {-Complex.I} := by
  rw [spectrum_antidualAdjoint, spectrum_complexI_smul_id, Set.image_singleton, Complex.star_def,
    Complex.conj_I]

/-- Negative sharpness witness: without a commuting antilinear involution, the spectrum of the
antidual adjoint strictly differs from the spectrum of the operator (`{-I} ≠ {I}`). -/
theorem spectrum_antidualAdjoint_ne_spectrum_complexI_smul_id :
    spectrum ℂ (Complex.I • ContinuousLinearMap.id ℂ ℂ).antidualAdjoint ≠
      spectrum ℂ (Complex.I • ContinuousLinearMap.id ℂ ℂ) := by
  rw [spectrum_antidualAdjoint_complexI_smul_id, spectrum_complexI_smul_id]
  intro h
  have hmem : (-Complex.I : ℂ) = Complex.I :=
    (Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton (-Complex.I)))
  have him := congrArg Complex.im hmem
  norm_num at him

/-- Positive real-symmetry witness on `ℂ`: `T = (2 : ℂ) • id` commutes with complex conjugation
`starₗᵢ ℂ`, so its antidual adjoint has the exact same spectrum `{2}` without conjugation. -/
theorem spectrum_antidualAdjoint_two_smul_id :
    spectrum ℂ ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).antidualAdjoint =
        spectrum ℂ ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      spectrum ℂ ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) = {2} := by
  have heq := spectrum_eq_of_antidual_intertwine_of_comm_conj
    (T := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (B := ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).antidualAdjoint)
    (ContinuousLinearEquiv.refl ℂ (ℂ →L⋆[ℂ] ℂ))
    (fun φ x ↦ antidualAdjoint_apply ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) φ x)
    (starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv
    (fun x ↦ by simp)
  exact ⟨heq, spectrum_scalar_id 2⟩

end Witnesses

end ContinuousLinearMap

end
