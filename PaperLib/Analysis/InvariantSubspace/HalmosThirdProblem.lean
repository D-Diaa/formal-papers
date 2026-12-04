/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.ODE.OperatorRiccati

import PaperLib.Analysis.Fredholm.SemiFredholm
import PaperLib.Analysis.InnerProductSpace.CowenDouglas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Hyperinvariant Subspaces, One-Sided Essential Spectra, and Halmos's Third Problem

This module develops hyperinvariant subspaces of bounded linear operators, left and right Calkin
essential spectra, rich invariant-subspace lattices, and P. R. Halmos's third problem on complex
Hilbert spaces under standard Lean axioms.

## Main declarations

* `PaperLib.ContinuousLinearMap.IsHyperinvariantSubspace`,
  `PaperLib.ContinuousLinearMap.IsProperNonzeroHyperinvariant`,
  `PaperLib.ContinuousLinearMap.HasNontrivialHyperinvariantSubspace`: closed subspaces invariant
  under the commutant of `T`, similarity and affine-shift symmetries, implication
  `HasNontrivialHyperinvariantSubspace.isIntransitive`, inverse invariance under `Ring.inverse`,
  and bicommutant zero-divisor criteria
  (`isProperNonzeroHyperinvariant_topologicalClosure_range_of_bicommutant`,
  `isProperNonzeroHyperinvariant_ker_of_bicommutant`).
* `PaperLib.ContinuousLinearMap.leftEssentialSpectrum`,
  `PaperLib.ContinuousLinearMap.rightEssentialSpectrum`,
  `PaperLib.ContinuousLinearMap.HasRichInvariantSubspaceLattice`,
  `PaperLib.ContinuousLinearMap.essentialSpectrum_eq_left_union_right`,
  `hasNontrivialHyperinvariantSubspace_of_essentialSpectrum_ne_spectrum`,
  `hasRichInvariantSubspaceLattice_of_leftEssentialSpectrum_ne_right`:
  one-sided Calkin essential spectra, union decomposition of `essentialSpectrum`, Fredholm spectral
  hyperinvariance when `σ_ess(T) ≠ σ(T)`, and infinite-dimensional Banach lattice embeddings into
  `Lat(T)` when `σ_le(T) ≠ σ_re(T)`.
* `PaperLib.ContinuousLinearMap.isIntransitive_blockOp_upper`,
  `PaperLib.ContinuousLinearMap.HalmosThirdProblem`,
  `PaperLib.ContinuousLinearMap.halmosThirdProblem_of_finiteDimensional`: upper-triangular
  block-operator intransitivity, Halmos's third problem on a complex inner product space, and its
  unconditional validity in finite dimensions.
-/

noncomputable section

universe u

open Set Submodule
open scoped ENNReal InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### 1. Hyperinvariant subspaces, inverse invariance, and bicommutant zero divisors -/

section Hyperinvariant

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A submodule `M` of `E` is a **hyperinvariant subspace** of `T : E →L[𝕜] E` if `M` is closed
and `M` is invariant under every bounded linear endomorphism `S : E →L[𝕜] E` commuting with `T`. -/
public def IsHyperinvariantSubspace (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsClosed (M : Set E) ∧
    ∀ S : E →L[𝕜] E, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap

public theorem isHyperinvariantSubspace_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsHyperinvariantSubspace T M =
      (IsClosed (M : Set E) ∧
        ∀ S : E →L[𝕜] E, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap) := (rfl)

@[grind =]
public theorem isHyperinvariantSubspace_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsHyperinvariantSubspace T M ↔
      IsClosed (M : Set E) ∧
        ∀ S : E →L[𝕜] E, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := Iff.rfl

public theorem IsHyperinvariantSubspace.isClosed {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsHyperinvariantSubspace T M) : IsClosed (M : Set E) := hM.1

public theorem IsHyperinvariantSubspace.mem_invtSubmodule {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsHyperinvariantSubspace T M) {S : E →L[𝕜] E} (hST : Commute S T) :
    M ∈ Module.End.invtSubmodule S.toLinearMap := hM.2 S hST

public theorem IsHyperinvariantSubspace.apply_mem {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsHyperinvariantSubspace T M) {S : E →L[𝕜] E} (hST : Commute S T)
    {x : E} (hx : x ∈ M) : S x ∈ M :=
  hM.mem_invtSubmodule hST hx

public theorem IsHyperinvariantSubspace.self_mem_invtSubmodule {T : E →L[𝕜] E}
    {M : Submodule 𝕜 E} (hM : IsHyperinvariantSubspace T M) :
    M ∈ Module.End.invtSubmodule T.toLinearMap :=
  hM.mem_invtSubmodule (Commute.refl T)

public theorem IsHyperinvariantSubspace.apply_self_mem {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsHyperinvariantSubspace T M) {x : E} (hx : x ∈ M) : T x ∈ M :=
  hM.apply_mem (Commute.refl T) hx

/-- The whole space `⊤` is hyperinvariant for every bounded linear operator. -/
public theorem isHyperinvariantSubspace_top (T : E →L[𝕜] E) : IsHyperinvariantSubspace T ⊤ :=
  ⟨isClosed_univ, fun _ _ ↦ by simp [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]⟩

/-- A submodule `M` is a **proper nonzero hyperinvariant subspace** of `T` if it is hyperinvariant
for `T` and satisfies `M ≠ ⊥` and `M ≠ ⊤`. -/
public def IsProperNonzeroHyperinvariant (T : E →L[𝕜] E) (M : Submodule 𝕜 E) : Prop :=
  IsHyperinvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤

public theorem isProperNonzeroHyperinvariant_def (T : E →L[𝕜] E) (M : Submodule 𝕜 E) :
    IsProperNonzeroHyperinvariant T M = (IsHyperinvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤) := (rfl)

@[grind =]
public theorem isProperNonzeroHyperinvariant_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} :
    IsProperNonzeroHyperinvariant T M ↔ IsHyperinvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := Iff.rfl

public theorem IsProperNonzeroHyperinvariant.isHyperinvariantSubspace {T : E →L[𝕜] E}
    {M : Submodule 𝕜 E} (hM : IsProperNonzeroHyperinvariant T M) :
    IsHyperinvariantSubspace T M := hM.1

public theorem IsProperNonzeroHyperinvariant.ne_bot {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsProperNonzeroHyperinvariant T M) : M ≠ ⊥ := hM.2.1

public theorem IsProperNonzeroHyperinvariant.ne_top {T : E →L[𝕜] E} {M : Submodule 𝕜 E}
    (hM : IsProperNonzeroHyperinvariant T M) : M ≠ ⊤ := hM.2.2

/-- A bounded operator `T : E →L[𝕜] E` **has a nontrivial hyperinvariant subspace** if it admits a
proper nonzero hyperinvariant subspace. -/
public def HasNontrivialHyperinvariantSubspace (T : E →L[𝕜] E) : Prop :=
  ∃ M : Submodule 𝕜 E, IsProperNonzeroHyperinvariant T M

public theorem hasNontrivialHyperinvariantSubspace_def (T : E →L[𝕜] E) :
    HasNontrivialHyperinvariantSubspace T =
      ∃ M : Submodule 𝕜 E, IsProperNonzeroHyperinvariant T M := (rfl)

@[grind =]
public theorem hasNontrivialHyperinvariantSubspace_iff {T : E →L[𝕜] E} :
    HasNontrivialHyperinvariantSubspace T ↔
      ∃ M : Submodule 𝕜 E, IsProperNonzeroHyperinvariant T M := Iff.rfl

/-- Every operator having a nontrivial hyperinvariant subspace is intransitive. -/
public theorem HasNontrivialHyperinvariantSubspace.isIntransitive {T : E →L[𝕜] E}
    (hT : HasNontrivialHyperinvariantSubspace T) : T.IsIntransitive := by
  obtain ⟨M, hM, hbot, htop⟩ := hT
  exact ⟨M, hM.isClosed, hbot, htop, hM.self_mem_invtSubmodule⟩

private lemma commute_conj_cle_iff (e : E ≃L[𝕜] F) (S : F →L[𝕜] F) (T : E →L[𝕜] E) :
    Commute S ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) ↔
      Commute ((e.symm : F →L[𝕜] E) ∘L S ∘L (e : E →L[𝕜] F)) T := by
  constructor <;> intro h
  · change ((e.symm : F →L[𝕜] E) ∘L S ∘L (e : E →L[𝕜] F)) * T =
      T * ((e.symm : F →L[𝕜] E) ∘L S ∘L (e : E →L[𝕜] F))
    ext x
    have hx := DFunLike.congr_fun h.eq (e x)
    simp only [mul_apply_eq_comp, comp_apply] at hx ⊢
    simpa using congrArg e.symm hx
  · change S * ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) * S
    ext y
    have hy := DFunLike.congr_fun h.eq (e.symm y)
    simp only [mul_apply_eq_comp, comp_apply] at hy ⊢
    simpa using congrArg e hy

/-- Similarity by a continuous linear equivalence preserves hyperinvariant subspaces. -/
public theorem isHyperinvariantSubspace_map_cle_iff (e : E ≃L[𝕜] F) (T : E →L[𝕜] E)
    (M : Submodule 𝕜 E) :
    IsHyperinvariantSubspace ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E))
        (M.map e.toLinearMap) ↔
      IsHyperinvariantSubspace T M := by
  have hset : (M.map e.toLinearMap : Set F) = e.symm ⁻¹' (M : Set E) := by
    ext y; simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hcl : IsClosed (M.map e.toLinearMap : Set F) ↔ IsClosed (M : Set E) := by
    rw [hset]
    refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e.symm.continuous⟩
    have himg : (M : Set E) = e ⁻¹' (e.symm ⁻¹' (M : Set E)) := by ext x; simp
    rw [himg]; exact h.preimage e.continuous
  refine and_congr hcl ⟨fun h S hST ↦ ?_, fun h S hST ↦ ?_⟩
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]; intro x hx
    let S' : F →L[𝕜] F := (e : E →L[𝕜] F) ∘L S ∘L (e.symm : F →L[𝕜] E)
    have hS' : Commute S' ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) := by
      rw [commute_conj_cle_iff]
      convert hST using 1; ext z; simp [S']
    have hmem : S' (e x) ∈ M.map e.toLinearMap := h S' hS' (Submodule.mem_map_of_mem hx)
    obtain ⟨u, hu, hue⟩ := Submodule.mem_map.mp hmem
    have hu_eq : u = S x := e.injective (hue.trans (by simp [S']))
    exact hu_eq ▸ hu
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro _ ⟨x, hx, rfl⟩
    have hST' := (commute_conj_cle_iff e S T).mp hST
    have hmem : ((e.symm : F →L[𝕜] E) ∘L S ∘L (e : E →L[𝕜] F)) x ∈ M := h _ hST' hx
    refine Submodule.mem_map.mpr ⟨((e.symm : F →L[𝕜] E) ∘L S ∘L (e : E →L[𝕜] F)) x, hmem, ?_⟩
    simp

/-- Similarity invariance of `HasNontrivialHyperinvariantSubspace`. -/
public theorem hasNontrivialHyperinvariantSubspace_conj_iff (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    HasNontrivialHyperinvariantSubspace ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) ↔
      HasNontrivialHyperinvariantSubspace T := by
  constructor
  · rintro ⟨N, hN, hbot, htop⟩
    let M : Submodule 𝕜 E := N.map e.symm.toLinearMap
    have hMN : M.map e.toLinearMap = N := by
      rw [← Submodule.map_comp]
      convert Submodule.map_id N
      ext y; simp
    refine ⟨M, (isHyperinvariantSubspace_map_cle_iff e T M).mp (hMN.symm ▸ hN),
      fun hb ↦ hbot (by rw [← hMN, hb, Submodule.map_bot]),
      fun ht ↦ htop (by
        rw [← hMN, ht, eq_top_iff]; intro y _
        exact ⟨e.symm y, Submodule.mem_top, e.apply_symm_apply y⟩)⟩
  · rintro ⟨M, hM, hbot, htop⟩
    refine ⟨M.map e.toLinearMap, (isHyperinvariantSubspace_map_cle_iff e T M).mpr hM, ?_, ?_⟩
    · intro hb; apply hbot; rw [eq_bot_iff]; intro x hx
      have hex : e x ∈ (⊥ : Submodule 𝕜 F) := hb ▸ Submodule.mem_map_of_mem hx
      rw [Submodule.mem_bot] at hex ⊢
      exact e.injective (hex.trans (map_zero e).symm)
    · intro ht; apply htop; rw [eq_top_iff]; intro x _
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (ht.symm ▸ Submodule.mem_top : e x ∈ _)
      exact (e.injective hyx) ▸ hy

/-- Nonzero scalar multiples have the exact same hyperinvariant subspaces as `T`. -/
public theorem isHyperinvariantSubspace_smul_iff {T : E →L[𝕜] E} {M : Submodule 𝕜 E} {c : 𝕜}
    (hc : c ≠ 0) :
    IsHyperinvariantSubspace (c • T) M ↔ IsHyperinvariantSubspace T M := by
  refine and_congr_right fun _ ↦ ⟨fun h S hST ↦ h S (hST.smul_right c), fun h S hST ↦ h S ?_⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hST.smul_right c⁻¹

/-- Scalar shifts `T - μ • 1` have the exact same hyperinvariant subspaces as `T`. -/
public theorem isHyperinvariantSubspace_sub_smul_one_iff (T : E →L[𝕜] E) (M : Submodule 𝕜 E)
    (μ : 𝕜) :
    IsHyperinvariantSubspace (T - μ • (1 : E →L[𝕜] E)) M ↔ IsHyperinvariantSubspace T M := by
  refine and_congr_right fun _ ↦ ⟨fun h S hST ↦ ?_, fun h S hST ↦ ?_⟩
  · exact h S (hST.sub_right ((Commute.one_right S).smul_right μ))
  · have h1 : Commute S (μ • (1 : E →L[𝕜] E)) := (Commute.one_right S).smul_right μ
    exact h S (by simpa only [sub_add_cancel] using hST.add_right h1)

/-- Commutation with an invertible operator `T` is equivalent to commutation with
`Ring.inverse T`. -/
public theorem commute_ringInverse_iff {S T : E →L[𝕜] E} (hT : IsUnit T) :
    Commute S (Ring.inverse T) ↔ Commute S T := by
  have hTR : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hT
  have hRT : Ring.inverse T * T = 1 := Ring.inverse_mul_cancel T hT
  constructor <;> intro h
  · change S * T = T * S
    calc S * T = (T * Ring.inverse T) * S * T := by rw [hTR, one_mul]
      _ = T * (Ring.inverse T * S) * T := by rw [mul_assoc T (Ring.inverse T) S]
      _ = T * (S * Ring.inverse T) * T := by rw [h.eq]
      _ = T * S * (Ring.inverse T * T) := by simp only [mul_assoc]
      _ = T * S := by rw [hRT, mul_one]
  · change S * Ring.inverse T = Ring.inverse T * S
    calc S * Ring.inverse T = (Ring.inverse T * T) * S * Ring.inverse T := by rw [hRT, one_mul]
      _ = Ring.inverse T * (T * S) * Ring.inverse T := by rw [mul_assoc (Ring.inverse T) T S]
      _ = Ring.inverse T * (S * T) * Ring.inverse T := by rw [h.eq]
      _ = Ring.inverse T * S * (T * Ring.inverse T) := by simp only [mul_assoc]
      _ = Ring.inverse T * S := by rw [hTR, mul_one]

/-- For an invertible operator `T`, `Ring.inverse T` and `T` have the exact same hyperinvariant
subspaces. -/
public theorem isHyperinvariantSubspace_ringInverse_iff {T : E →L[𝕜] E} (hT : IsUnit T)
    (M : Submodule 𝕜 E) :
    IsHyperinvariantSubspace (Ring.inverse T) M ↔ IsHyperinvariantSubspace T M :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_left (commute_ringInverse_iff hT)

/-- For an invertible operator `T`, `Ring.inverse T` and `T` have the exact same proper nonzero
hyperinvariant subspaces. -/
public theorem isProperNonzeroHyperinvariant_ringInverse_iff {T : E →L[𝕜] E} (hT : IsUnit T)
    (M : Submodule 𝕜 E) :
    IsProperNonzeroHyperinvariant (Ring.inverse T) M ↔ IsProperNonzeroHyperinvariant T M := by
  rw [isProperNonzeroHyperinvariant_iff, isProperNonzeroHyperinvariant_iff,
    isHyperinvariantSubspace_ringInverse_iff hT]

/-- For an invertible operator `T`, `Ring.inverse T` has a nontrivial hyperinvariant subspace if
and only if `T` does. -/
public theorem hasNontrivialHyperinvariantSubspace_ringInverse_iff {T : E →L[𝕜] E}
    (hT : IsUnit T) :
    HasNontrivialHyperinvariantSubspace (Ring.inverse T) ↔
      HasNontrivialHyperinvariantSubspace T :=
  exists_congr (isProperNonzeroHyperinvariant_ringInverse_iff hT)

/-- For any operator `V` in the bicommutant of `T`, `(range V).topologicalClosure` is
hyperinvariant for `T`. -/
public theorem isHyperinvariantSubspace_topologicalClosure_range_of_bicommutant
    {T V : E →L[𝕜] E} (hbicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S V) :
    IsHyperinvariantSubspace T (LinearMap.range V.toLinearMap).topologicalClosure := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun S hST ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  have hSV := hbicomm S hST
  have himg : S '' (LinearMap.range V.toLinearMap : Set E) ⊆
      (LinearMap.range V.toLinearMap : Set E) := by
    rintro _ ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨S z, ?_⟩
    simpa only [coe_coe, mul_apply_eq_comp] using (DFunLike.congr_fun hSV.eq z).symm
  exact image_closure_subset_closure_image S.continuous ⟨x, hx, rfl⟩ |>
    closure_mono himg

end Hyperinvariant

section HyperinvariantNormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a normed space, `⊥` is hyperinvariant for every bounded linear operator. -/
public theorem isHyperinvariantSubspace_bot (T : E →L[𝕜] E) : IsHyperinvariantSubspace T ⊥ :=
  ⟨by rw [Submodule.bot_coe]; exact isClosed_singleton,
    fun _ _ ↦ by simp [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]⟩

/-- For any operator `U` in the bicommutant of `T` on a normed space, `ker U` is hyperinvariant
for `T`. -/
public theorem isHyperinvariantSubspace_ker_of_bicommutant
    {T U : E →L[𝕜] E} (hbicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S U) :
    IsHyperinvariantSubspace T (LinearMap.ker U.toLinearMap) := by
  refine ⟨U.isClosed_ker, fun S hST ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  have hx' : U x = 0 := hx
  change U (S x) = 0
  have hSU : S (U x) = U (S x) := DFunLike.congr_fun (hbicomm S hST).eq x
  rw [← hSU, hx', map_zero]

/-- **Bicommutant zero-divisor lemma (range closure form)**: if `U ≠ 0`, `V ≠ 0`, `U ∘L V = 0`,
and `V` lies in the bicommutant of `T`, then `(range V).topologicalClosure` is a proper nonzero
hyperinvariant subspace of `T`. -/
public theorem isProperNonzeroHyperinvariant_topologicalClosure_range_of_bicommutant
    {T U V : E →L[𝕜] E} (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U ∘L V = 0)
    (hbicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S V) :
    IsProperNonzeroHyperinvariant T (LinearMap.range V.toLinearMap).topologicalClosure := by
  refine ⟨isHyperinvariantSubspace_topologicalClosure_range_of_bicommutant hbicomm, ?_, ?_⟩
  · intro hbot
    apply hV; ext x
    have hmem : V x ∈ (LinearMap.range V.toLinearMap).topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem
  · intro htop
    apply hU; ext x
    have hle : (LinearMap.range V.toLinearMap).topologicalClosure ≤
        LinearMap.ker U.toLinearMap := by
      refine (LinearMap.range V.toLinearMap).topologicalClosure_minimal ?_ U.isClosed_ker
      rintro _ ⟨z, rfl⟩
      change U (V z) = 0
      simpa only [comp_apply, zero_apply] using DFunLike.congr_fun hUV z
    have hx : x ∈ LinearMap.ker U.toLinearMap := hle (htop.symm ▸ Submodule.mem_top)
    exact LinearMap.mem_ker.mp hx

/-- **Bicommutant zero-divisor lemma (kernel form)**: if `U ≠ 0`, `V ≠ 0`, `U ∘L V = 0`, and `U`
lies in the bicommutant of `T`, then `ker U` is a proper nonzero hyperinvariant subspace of `T`. -/
public theorem isProperNonzeroHyperinvariant_ker_of_bicommutant
    {T U V : E →L[𝕜] E} (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U ∘L V = 0)
    (hbicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S U) :
    IsProperNonzeroHyperinvariant T (LinearMap.ker U.toLinearMap) := by
  refine ⟨isHyperinvariantSubspace_ker_of_bicommutant hbicomm, ?_, ?_⟩
  · intro hbot
    apply hV; ext x
    have hx : V x ∈ LinearMap.ker U.toLinearMap := by
      change U (V x) = 0
      simpa only [comp_apply, zero_apply] using DFunLike.congr_fun hUV x
    rw [hbot, Submodule.mem_bot] at hx; exact hx
  · intro htop
    apply hU; ext x
    have hx : x ∈ LinearMap.ker U.toLinearMap := htop.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hx

/-- Existence of a nontrivial hyperinvariant subspace from a bicommutant zero divisor. -/
public theorem hasNontrivialHyperinvariantSubspace_of_bicommutant_zero_divisor
    {T U V : E →L[𝕜] E} (hU : U ≠ 0) (hV : V ≠ 0) (hUV : U ∘L V = 0)
    (hbicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S V) :
    HasNontrivialHyperinvariantSubspace T :=
  ⟨_, isProperNonzeroHyperinvariant_topologicalClosure_range_of_bicommutant hU hV hUV hbicomm⟩

end HyperinvariantNormed

/-! ### 2. Left/right essential spectra, Fredholm hyperinvariance, and rich lattices -/

section LeftRightEssentialSpectra

section Defs

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The **left essential spectrum** `σ_le(T)` of `T : E →L[𝕜] E`: scalars `μ : 𝕜` such that the
Calkin coset `calkinMk 𝕜 E (T - μ • 1)` has no left inverse in `CalkinAlgebra 𝕜 E`. -/
public def leftEssentialSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ ∃ S : E →L[𝕜] E, calkinMk 𝕜 E S * calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) = 1}

/-- The **right essential spectrum** `σ_re(T)` of `T : E →L[𝕜] E`: scalars `μ : 𝕜` such that the
Calkin coset `calkinMk 𝕜 E (T - μ • 1)` has no right inverse in `CalkinAlgebra 𝕜 E`. -/
public def rightEssentialSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | ¬ ∃ S : E →L[𝕜] E, calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) * calkinMk 𝕜 E S = 1}

variable {𝕜}

public theorem leftEssentialSpectrum_def (T : E →L[𝕜] E) :
    leftEssentialSpectrum 𝕜 T =
      {μ : 𝕜 | ¬ ∃ S : E →L[𝕜] E,
        calkinMk 𝕜 E S * calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) = 1} := (rfl)

public theorem rightEssentialSpectrum_def (T : E →L[𝕜] E) :
    rightEssentialSpectrum 𝕜 T =
      {μ : 𝕜 | ¬ ∃ S : E →L[𝕜] E,
        calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) * calkinMk 𝕜 E S = 1} := (rfl)

@[grind =]
public theorem mem_leftEssentialSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ leftEssentialSpectrum 𝕜 T ↔
      ¬ ∃ S : E →L[𝕜] E, calkinMk 𝕜 E S * calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) = 1 := Iff.rfl

@[grind =]
public theorem mem_rightEssentialSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ rightEssentialSpectrum 𝕜 T ↔
      ¬ ∃ S : E →L[𝕜] E, calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E)) * calkinMk 𝕜 E S = 1 := Iff.rfl

end Defs

/-- A bounded operator `T : E →L[𝕜] E` has a **rich invariant-subspace lattice** if there exist an
infinite-dimensional Banach space `Y` (in the same universe as `E`) and an order embedding from
`ClosedSubmodule 𝕜 Y` into the lattice of closed `T`-invariant subspaces of `E`. -/
public def HasRichInvariantSubspaceLattice {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) : Prop :=
  ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : CompleteSpace Y),
    ¬ FiniteDimensional 𝕜 Y ∧
      Nonempty (ClosedSubmodule 𝕜 Y ↪o
        {M : ClosedSubmodule 𝕜 E // M.toSubmodule ∈ Module.End.invtSubmodule T.toLinearMap})

public theorem hasRichInvariantSubspaceLattice_def {𝕜 : Type*} {E : Type u}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) :
    HasRichInvariantSubspaceLattice T =
      ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : CompleteSpace Y),
        ¬ FiniteDimensional 𝕜 Y ∧
          Nonempty (ClosedSubmodule 𝕜 Y ↪o
            {M : ClosedSubmodule 𝕜 E //
              M.toSubmodule ∈ Module.End.invtSubmodule T.toLinearMap}) := (rfl)

@[grind =]
public theorem hasRichInvariantSubspaceLattice_iff {𝕜 : Type*} {E : Type u}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} :
    HasRichInvariantSubspaceLattice T ↔
      ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : CompleteSpace Y),
        ¬ FiniteDimensional 𝕜 Y ∧
          Nonempty (ClosedSubmodule 𝕜 Y ↪o
            {M : ClosedSubmodule 𝕜 E //
              M.toSubmodule ∈ Module.End.invtSubmodule T.toLinearMap}) := Iff.rfl

section SpectralHyperinvariance

variable {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Fredholm spectral hyperinvariance**: if `E` is an infinite-dimensional Banach space over `𝕜`
and `essentialSpectrum 𝕜 T ≠ spectrum 𝕜 T`, then `T` has a nontrivial hyperinvariant subspace. -/
public theorem hasNontrivialHyperinvariantSubspace_of_essentialSpectrum_ne_spectrum
    {T : E →L[𝕜] E} (hE : ¬ FiniteDimensional 𝕜 E)
    (hne : essentialSpectrum 𝕜 T ≠ spectrum 𝕜 T) :
    HasNontrivialHyperinvariantSubspace T := by
  have hnot_sub : ¬ spectrum 𝕜 T ⊆ essentialSpectrum 𝕜 T :=
    fun hsub ↦ hne (Subset.antisymm (essentialSpectrum_subset_spectrum T) hsub)
  obtain ⟨μ, hμ_spec, hμ_not_ess⟩ := Set.not_subset.mp hnot_sub
  have hF_fred : (T - μ • (1 : E →L[𝕜] E)).IsFredholm :=
    not_not.mp (mt mem_essentialSpectrum_iff.mpr hμ_not_ess)
  set F : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
  have hF_bicomm : ∀ S : E →L[𝕜] E, Commute S T → Commute S F :=
    fun S hST ↦ hST.sub_right ((Commute.one_right S).smul_right μ)
  have hF_not_unit : ¬ IsUnit F := by
    intro hF_unit
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ_spec
    exact hμ_spec (neg_sub T (μ • (1 : E →L[𝕜] E)) ▸ hF_unit.neg)
  by_cases hker : F.ker ≠ ⊥
  · refine ⟨F.ker, isHyperinvariantSubspace_ker_of_bicommutant hF_bicomm, hker, fun htop ↦ ?_⟩
    have : FiniteDimensional 𝕜 F.ker := hF_fred.finite_ker
    exact hE (FiniteDimensional.of_injective (LinearEquiv.ofTop F.ker htop).symm.toLinearMap
      (LinearEquiv.ofTop F.ker htop).symm.injective)
  · push Not at hker
    have hrange_ne_top : F.range ≠ ⊤ := by
      intro hrange
      let e : E ≃L[𝕜] E := ContinuousLinearEquiv.ofBijective F hker hrange
      exact hF_not_unit ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap,
        _root_.ContinuousLinearMap.ext e.right_inv,
        _root_.ContinuousLinearMap.ext e.left_inv⟩, rfl⟩
    have hrange_ne_bot : F.range ≠ ⊥ := by
      intro hbot
      have hsub : Subsingleton E := ⟨fun x y ↦ by
        have hx : x ∈ F.ker := by
          have : F x ∈ F.range := ⟨x, rfl⟩
          rw [hbot, Submodule.mem_bot] at this; exact this
        have hy : y ∈ F.ker := by
          have : F y ∈ F.range := ⟨y, rfl⟩
          rw [hbot, Submodule.mem_bot] at this; exact this
        rw [hker, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm⟩
      exact hE inferInstance
    refine ⟨F.range, ⟨hF_fred.isClosed_range, fun S hST ↦ ?_⟩, hrange_ne_bot, hrange_ne_top⟩
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro _ ⟨x, rfl⟩
    refine ⟨S x, ?_⟩
    simpa only [coe_coe, mul_apply_eq_comp] using (DFunLike.congr_fun (hF_bicomm S hST).eq x).symm

end SpectralHyperinvariance

section Banach

variable {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- On a real or complex Banach space, the Fredholm essential spectrum equals the union of the left
and right essential spectra. -/
public theorem essentialSpectrum_eq_left_union_right (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 T = leftEssentialSpectrum 𝕜 T ∪ rightEssentialSpectrum 𝕜 T := by
  ext μ
  rw [mem_essentialSpectrum_iff, Set.mem_union, mem_leftEssentialSpectrum_iff,
    mem_rightEssentialSpectrum_iff, ← isUnit_calkinMk_iff_isFredholm]
  set a : CalkinAlgebra 𝕜 E := calkinMk 𝕜 E (T - μ • (1 : E →L[𝕜] E))
  have hiff : IsUnit a ↔
      (∃ S : E →L[𝕜] E, calkinMk 𝕜 E S * a = 1) ∧
        (∃ S : E →L[𝕜] E, a * calkinMk 𝕜 E S = 1) := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨S, hS⟩ := calkinMk_surjective (u.inv : CalkinAlgebra 𝕜 E)
      exact ⟨⟨S, by rw [hS, ← hu, u.inv_val]⟩, ⟨S, by rw [hS, ← hu, u.val_inv]⟩⟩
    · rintro ⟨⟨S₁, h₁⟩, ⟨S₂, h₂⟩⟩
      have heq : calkinMk 𝕜 E S₁ = calkinMk 𝕜 E S₂ := by
        calc calkinMk 𝕜 E S₁ = calkinMk 𝕜 E S₁ * (a * calkinMk 𝕜 E S₂) := by rw [h₂, mul_one]
          _ = (calkinMk 𝕜 E S₁ * a) * calkinMk 𝕜 E S₂ := (mul_assoc _ _ _).symm
          _ = calkinMk 𝕜 E S₂ := by rw [h₁, one_mul]
      exact ⟨⟨a, calkinMk 𝕜 E S₁, heq ▸ h₂, h₁⟩, rfl⟩
  rw [hiff]; tauto

omit [IsRCLikeNormedField 𝕜] in
private def kerOrderEmbedding {T : E →L[𝕜] E} (μ : 𝕜) :
    let F : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
    ClosedSubmodule 𝕜 ↥F.ker ↪o
      {M : ClosedSubmodule 𝕜 E // M.toSubmodule ∈ Module.End.invtSubmodule T.toLinearMap} := by
  intro F
  let : CompleteSpace ↥F.ker := F.isClosed_ker.completeSpace_coe
  refine OrderEmbedding.ofMapLEIff
    (fun N ↦ ⟨⟨N.toSubmodule.map F.ker.subtype, ?_⟩, ?_⟩) fun N₁ N₂ ↦ ?_
  · have himg : ((N.toSubmodule.map F.ker.subtype : Submodule 𝕜 E) : Set E) =
        Set.range (fun z : ↥N ↦ ((z.1 : ↥F.ker) : E)) := by
      ext y; simp [ClosedSubmodule.coe_toSubmodule]
    change IsClosed ((N.toSubmodule.map F.ker.subtype : Submodule 𝕜 E) : Set E)
    rw [himg]
    let : CompleteSpace ↥N := N.isClosed.completeSpace_coe
    have hiso : Isometry (fun z : ↥N ↦ ((z.1 : ↥F.ker) : E)) := fun _ _ ↦ rfl
    exact hiso.isUniformInducing.isComplete_range.isClosed
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    rintro _ ⟨x, hxN, rfl⟩
    have hxF : (T - μ • (1 : E →L[𝕜] E)) (x : E) = 0 := x.2
    have hTx : T (x : E) = μ • (x : E) := sub_eq_zero.mp (by simpa [sub_apply] using hxF)
    change T (x : E) ∈ N.toSubmodule.map F.ker.subtype
    rw [hTx]
    exact ⟨μ • x, N.toSubmodule.smul_mem μ hxN, rfl⟩
  · change N₁.toSubmodule.map F.ker.subtype ≤ N₂.toSubmodule.map F.ker.subtype ↔ N₁ ≤ N₂
    rw [Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype F.ker),
      ClosedSubmodule.toSubmodule_le_toSubmodule]

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
private def rangeQuotOrderEmbedding {T : E →L[𝕜] E} (μ : 𝕜)
    (hclosed : IsClosed ((T - μ • (1 : E →L[𝕜] E)).range : Set E)) :
    let F : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
    have : IsClosed (F.range : Set E) := hclosed
    ClosedSubmodule 𝕜 (E ⧸ F.range) ↪o
      {M : ClosedSubmodule 𝕜 E // M.toSubmodule ∈ Module.End.invtSubmodule T.toLinearMap} := by
  intro F _
  refine OrderEmbedding.ofMapLEIff
    (fun N ↦ ⟨N.comap F.range.mkQL, ?_⟩) fun N₁ N₂ ↦ ?_
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro x hx
    rw [ClosedSubmodule.mem_toSubmodule_iff, ClosedSubmodule.mem_comap] at hx ⊢
    have hFx : F.range.mkQL (T x - μ • x) = 0 := by
      change F.range.mkQ (F x) = 0
      exact (Submodule.Quotient.mk_eq_zero F.range).mpr ⟨x, rfl⟩
    have hTx : F.range.mkQL (T x) = μ • F.range.mkQL x := by
      rw [map_sub, map_smul] at hFx; exact sub_eq_zero.mp hFx
    change F.range.mkQL (T x) ∈ N
    rw [hTx]; exact N.toSubmodule.smul_mem μ hx
  · change N₁.comap F.range.mkQL ≤ N₂.comap F.range.mkQL ↔ N₁ ≤ N₂
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ h hx⟩
    obtain ⟨x, rfl⟩ := F.range.mkQ_surjective y
    exact h hy

/-- **Left–right essential spectrum asymmetry theorem**: if
`leftEssentialSpectrum 𝕜 T ≠ rightEssentialSpectrum 𝕜 T` on a real or complex Banach space `E`,
then `T` has a rich invariant-subspace lattice. -/
public theorem hasRichInvariantSubspaceLattice_of_leftEssentialSpectrum_ne_right
    {T : E →L[𝕜] E} (hne : leftEssentialSpectrum 𝕜 T ≠ rightEssentialSpectrum 𝕜 T) :
    HasRichInvariantSubspaceLattice T := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  by_cases hsub : leftEssentialSpectrum 𝕜 T ⊆ rightEssentialSpectrum 𝕜 T
  · have hnot : ¬ rightEssentialSpectrum 𝕜 T ⊆ leftEssentialSpectrum 𝕜 T :=
      fun hsub' ↦ hne (Subset.antisymm hsub hsub')
    obtain ⟨μ, hμR, hμ_notL⟩ := Set.not_subset.mp hnot
    rw [mem_leftEssentialSpectrum_iff, not_not] at hμ_notL
    obtain ⟨S, hSF⟩ := hμ_notL
    set F : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
    have hcomp : IsCompactOperator (S.comp F - 1 : E →L[𝕜] E) := calkinMk_mul_eq_one_iff.mp hSF
    have hker : FiniteDimensional 𝕜 F.ker :=
      finiteDimensional_ker_of_isCompactOperator_comp_sub_one F hcomp
    have hclosed : IsClosed (F.range : Set E) :=
      isClosed_range_of_isCompactOperator_comp_sub_one F hcomp
    have hcoker_inf : ¬ FiniteDimensional 𝕜 (E ⧸ F.range) := by
      intro hcoker
      have hfred : F.IsFredholm :=
        (isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker F).mpr
          ⟨.of_isClosed_range_of_finite_ker F hclosed hker, .of_cofg_range F hcoker⟩
      obtain ⟨u, hu⟩ := isUnit_calkinMk_iff_isFredholm.mpr hfred
      obtain ⟨S', hS'⟩ := calkinMk_surjective (u.inv : CalkinAlgebra 𝕜 E)
      exact hμR ⟨S', by rw [hS', ← hu, u.val_inv]⟩
    have : IsClosed (F.range : Set E) := hclosed
    exact ⟨E ⧸ F.range, inferInstance, inferInstance, inferInstance, hcoker_inf,
      ⟨rangeQuotOrderEmbedding μ hclosed⟩⟩
  · obtain ⟨μ, hμL, hμ_notR⟩ := Set.not_subset.mp hsub
    rw [mem_rightEssentialSpectrum_iff, not_not] at hμ_notR
    obtain ⟨S, hFS⟩ := hμ_notR
    set F : E →L[𝕜] E := T - μ • (1 : E →L[𝕜] E)
    have hcomp : IsCompactOperator (F.comp S - 1 : E →L[𝕜] E) := calkinMk_mul_eq_one_iff.mp hFS
    have hcoker : F.range.CoFG := cofg_range_of_isCompactOperator_comp_sub_one F hcomp
    have hclosed : IsClosed (F.range : Set E) :=
      (HasClosedFiniteCoker.of_cofg_range F hcoker).isClosed_range
    have hker_inf : ¬ FiniteDimensional 𝕜 ↥F.ker := by
      intro hker
      have hfred : F.IsFredholm :=
        (isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker F).mpr
          ⟨.of_isClosed_range_of_finite_ker F hclosed hker, .of_cofg_range F hcoker⟩
      obtain ⟨u, hu⟩ := isUnit_calkinMk_iff_isFredholm.mpr hfred
      obtain ⟨S', hS'⟩ := calkinMk_surjective (u.inv : CalkinAlgebra 𝕜 E)
      exact hμL ⟨S', by rw [hS', ← hu, u.inv_val]⟩
    exact ⟨↥F.ker, inferInstance, inferInstance, F.isClosed_ker.completeSpace_coe, hker_inf,
      ⟨kerOrderEmbedding μ⟩⟩

omit [CompleteSpace E] in
/-- Every operator with a rich invariant-subspace lattice over `ℝ` or `ℂ` is intransitive. -/
public theorem HasRichInvariantSubspaceLattice.isIntransitive {T : E →L[𝕜] E}
    (hT : HasRichInvariantSubspaceLattice T) : T.IsIntransitive := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace 𝕜 := inferInstance
  obtain ⟨Y, _, _, _, hY_inf, ⟨ι⟩⟩ := hT
  have hY_nt : Nontrivial Y := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hY_inf inferInstance
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : Y)
  let S₁ : Submodule 𝕜 Y := 𝕜 ∙ v₁
  have hS₁_fin : FiniteDimensional 𝕜 S₁ := inferInstance
  have hS₁_cl : IsClosed (S₁ : Set Y) := Submodule.isClosed_of_finiteDimensional S₁
  have hS₁_ne_top : S₁ ≠ ⊤ := fun htop ↦
    hY_inf (FiniteDimensional.of_injective (LinearEquiv.ofTop S₁ htop).symm.toLinearMap
      (LinearEquiv.ofTop S₁ htop).symm.injective)
  have hv₂_ex : ∃ v₂ : Y, v₂ ∉ S₁ := by
    by_contra hall; push Not at hall
    exact hS₁_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨v₂, hv₂⟩ := hv₂_ex
  let S₂ : Submodule 𝕜 Y := S₁ ⊔ (𝕜 ∙ v₂)
  have hS₂_fin : FiniteDimensional 𝕜 S₂ := inferInstance
  have hS₂_cl : IsClosed (S₂ : Set Y) := Submodule.isClosed_of_finiteDimensional S₂
  let C₀ : ClosedSubmodule 𝕜 Y := ⊥
  let C₁ : ClosedSubmodule 𝕜 Y := ⟨S₁, hS₁_cl⟩
  let C₂ : ClosedSubmodule 𝕜 Y := ⟨S₂, hS₂_cl⟩
  have h01 : C₀ < C₁ := lt_of_le_of_ne bot_le fun hEq ↦ hv₁ <| by
    have hmem : v₁ ∈ C₁ := Submodule.mem_span_singleton_self v₁
    rwa [← hEq, ClosedSubmodule.mem_bot] at hmem
  have h12 : C₁ < C₂ := lt_of_le_of_ne
      (ClosedSubmodule.toSubmodule_le_toSubmodule.mp le_sup_left) fun hEq ↦ hv₂ <| by
    have hmem : v₂ ∈ C₂ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)
    have hmem' : v₂ ∈ C₁ := hEq ▸ hmem
    exact hmem'
  have hι01 : (ι C₀).1 < (ι C₁).1 := ι.strictMono h01
  have hι12 : (ι C₁).1 < (ι C₂).1 := ι.strictMono h12
  refine ⟨(ι C₁).1.toSubmodule, (ι C₁).1.isClosed, ?_, ?_, (ι C₁).2⟩
  · intro hbot
    exact (lt_of_le_of_lt bot_le hι01).ne'
      (ClosedSubmodule.toSubmodule_injective (hbot.trans ClosedSubmodule.toSubmodule_bot.symm))
  · intro htop
    exact (lt_of_lt_of_le hι12 le_top).ne
      (ClosedSubmodule.toSubmodule_injective (htop.trans ClosedSubmodule.toSubmodule_top.symm))

end Banach

end LeftRightEssentialSpectra

/-! ### 3. Upper-triangular block intransitivity and Halmos's third problem -/

section HalmosThirdProblem

/-- Every upper-triangular `2 × 2` block operator `blockOp A B 0 D` on `WithLp 2 (E₁ × E₂)` with
nontrivial summands `E₁` and `E₂` is intransitive. -/
public theorem isIntransitive_blockOp_upper {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [Nontrivial E₂]
    (A : E₁ →L[𝕜] E₁) (B : E₂ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    (blockOp A B 0 D).IsIntransitive := by
  let M : Submodule 𝕜 (WithLp 2 (E₁ × E₂)) :=
    LinearMap.ker (WithLp.sndL 2 𝕜 E₁ E₂).toLinearMap
  refine (isIntransitive_iff_forall_mem _).mpr ⟨M, (WithLp.sndL 2 𝕜 E₁ E₂).isClosed_ker,
    ?_, ?_, fun x hx ↦ ?_⟩
  · intro hbot
    obtain ⟨v₁, hv₁⟩ := exists_ne (0 : E₁)
    have hmem : WithLp.toLp 2 (v₁, (0 : E₂)) ∈ M := rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv₁ (congrArg WithLp.fst hmem)
  · intro htop
    obtain ⟨v₂, hv₂⟩ := exists_ne (0 : E₂)
    have hmem : WithLp.toLp 2 ((0 : E₁), v₂) ∈ M := htop.symm ▸ Submodule.mem_top
    exact hv₂ hmem
  · have hx2 : x.snd = 0 := hx
    change (blockOp A B 0 D x).snd = 0
    simp [hx2]

section PreHilbertDefs

/-- **Halmos's third problem** on a complex inner product space `H`: every invertible intransitive
bounded linear operator `T : H →L[ℂ] H` has an intransitive inverse `Ring.inverse T`. -/
public def HalmosThirdProblem (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Prop :=
  ∀ T : H →L[ℂ] H, IsUnit T → T.IsIntransitive → (Ring.inverse T).IsIntransitive

public theorem halmosThirdProblem_def (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    HalmosThirdProblem H =
      ∀ T : H →L[ℂ] H, IsUnit T → T.IsIntransitive → (Ring.inverse T).IsIntransitive := (rfl)

@[grind =]
public theorem halmosThirdProblem_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    HalmosThirdProblem H ↔
      ∀ T : H →L[ℂ] H, IsUnit T → T.IsIntransitive → (Ring.inverse T).IsIntransitive := Iff.rfl

end PreHilbertDefs

/-- Every finite-dimensional complex inner product space unconditionally satisfies
`HalmosThirdProblem`. -/
public theorem halmosThirdProblem_of_finiteDimensional (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    HalmosThirdProblem H := by
  intro T _ hInt
  obtain ⟨M, _, hM_bot, hM_top, _⟩ := hInt
  obtain ⟨u, huM, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_bot
  have : Nontrivial H := ⟨⟨u, 0, hu0⟩⟩
  have hfin2 : 2 ≤ Module.finrank ℂ H := by
    have hle : Module.finrank ℂ M ≤ Module.finrank ℂ H := Submodule.finrank_le M
    have hlt : Module.finrank ℂ M < Module.finrank ℂ H := lt_of_le_of_ne hle fun heq ↦
      hM_top (Submodule.eq_top_of_finrank_eq heq)
    have hpos : 0 < Module.finrank ℂ M :=
      have : Nontrivial M := ⟨⟨⟨u, huM⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
      Module.finrank_pos
    omega
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Ring.inverse T).toLinearMap
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  refine (isIntransitive_iff_forall_mem _).mpr
    ⟨ℂ ∙ v, Submodule.isClosed_of_finiteDimensional _, ?_, ?_, fun x hx ↦ ?_⟩
  · exact fun h0 ↦ hv0 ((Submodule.mem_bot ℂ).mp (h0 ▸ Submodule.mem_span_singleton_self v))
  · intro htop
    have hfr : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton hv0
    rw [htop, finrank_top] at hfr; omega
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    change c • (Ring.inverse T).toLinearMap v ∈ ℂ ∙ v
    rw [hv_mem, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * μ, rfl⟩

section Examples

example :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUnit T ∧ T.IsIntransitive ∧ (Ring.inverse T).IsIntransitive := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have hInt : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsIntransitive := by
    refine (isIntransitive_iff_forall_mem _).mpr ⟨ℂ ∙ e₀, Submodule.isClosed_of_finiteDimensional _,
      fun h0 ↦ he₀ ((Submodule.mem_bot ℂ).mp (h0 ▸ Submodule.mem_span_singleton_self e₀)),
      fun htop ↦ ?_, fun _ hx ↦ hx⟩
    have hmem : e₁ ∈ ℂ ∙ e₀ := htop.symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    simp [e₀, e₁] at h0
  exact ⟨1, isUnit_one, hInt,
    halmosThirdProblem_of_finiteDimensional (EuclideanSpace ℂ (Fin 2)) 1 isUnit_one hInt⟩

private lemma not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let b : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n 1
  let e : (ℕ →₀ ℂ) →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := Finsupp.linearCombination ℂ b
  have he_eval (u : ℕ →₀ ℂ) (n : ℕ) : e u n = u n := by
    induction u using Finsupp.induction_linear with
    | zero => simp [e]
    | add f g hf hg => simp [map_add, hf, hg]
    | single k c =>
      have hsingle : e (Finsupp.single k c) = lp.single 2 k c := by
        rw [Finsupp.linearCombination_single]
        simpa [b] using (lp.single_smul (E := fun _ : ℕ ↦ ℂ) 2 k c (1 : ℂ)).symm
      rw [hsingle, lp.single_apply, Pi.single_apply, Finsupp.single_apply]
      by_cases hnk : n = k <;> simp [hnk, eq_comm]
  have hinj : Function.Injective e := fun u v huv ↦ Finsupp.ext fun n ↦
    (he_eval u n).symm.trans ((congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) huv).trans
      (he_eval v n))
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective e hinj
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  exact not_finite ℕ

example :
    ∃ P₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      essentialSpectrum ℂ P₀ ≠ spectrum ℂ P₀ ∧ HasNontrivialHyperinvariantSubspace P₀ := by
  set P₀ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 - forwardShift ∘L backwardShift
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hP₀_eq : P₀ = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    ext x n
    rw [sub_apply, one_apply_eq_self, comp_apply, InnerProductSpace.rankOne_apply]
    have hinner : ⟪e₀, x⟫_ℂ = x 0 := by
      rw [lp.inner_eq_tsum, tsum_eq_single 0]
      · simp [e₀, lp.single_apply]
      · intro k hk; simp [e₀, lp.single_apply, hk]
    rw [hinner]
    cases n with
    | zero => simp [e₀, lp.single_apply]
    | succ k => simp [e₀, lp.single_apply]
  have hfin : LinearMap.HasFiniteRange P₀.toLinearMap := by
    rw [LinearMap.HasFiniteRange, hP₀_eq]
    have hle : LinearMap.range (InnerProductSpace.rankOne ℂ e₀ e₀).toLinearMap ≤ ℂ ∙ e₀ := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.mpr
        ⟨⟪e₀, x⟫_ℂ, (InnerProductSpace.rankOne_apply (𝕜 := ℂ) e₀ e₀ x).symm⟩
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)
  have hcomp : IsCompactOperator P₀ := hfin.isCompactOperator
  have h1_not_ess : (1 : ℂ) ∉ essentialSpectrum ℂ P₀ := by
    rw [essentialSpectrum_eq_spectrum_calkinMk, calkinMk_eq_zero_iff.mpr hcomp,
      spectrum.mem_iff, map_one, sub_zero, not_not]
    exact isUnit_one
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ P₀ := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    rintro ⟨u, hu⟩
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h; simp [e₀] at this
    have h0 : (1 - P₀) e₀ = 0 := by
      rw [sub_apply, one_apply_eq_self, hP₀_eq, InnerProductSpace.rankOne_apply]
      have : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
      rw [this, one_smul, sub_self]
    have hinv := DFunLike.congr_fun u.inv_mul e₀
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
    rw [hu, h0, map_zero] at hinv
    exact he₀_ne hinv.symm
  have hne : essentialSpectrum ℂ P₀ ≠ spectrum ℂ P₀ := fun heq ↦
    h1_not_ess (heq ▸ h1_spec)
  exact ⟨P₀, hne,
    hasNontrivialHyperinvariantSubspace_of_essentialSpectrum_ne_spectrum
      not_finiteDimensional_l2_nat hne⟩

example :
    ∃ V : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2,
      leftEssentialSpectrum ℂ V ≠ rightEssentialSpectrum ℂ V ∧
        HasRichInvariantSubspaceLattice V := by
  let f : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2 :=
    { lpDoubleShift.toLinearMap with norm_map' := norm_lpDoubleShift_apply }
  have hiso : (lpDoubleShift†) ∘L lpDoubleShift = 1 := f.adjoint_comp_self
  have h0_notL : (0 : ℂ) ∉ leftEssentialSpectrum ℂ lpDoubleShift := by
    rw [mem_leftEssentialSpectrum_iff, not_not]
    refine ⟨lpDoubleShift†, ?_⟩
    rw [zero_smul, sub_zero, ← map_mul, show (lpDoubleShift†) * lpDoubleShift = 1 from hiso,
      map_one]
  have h0_ess : (0 : ℂ) ∈ essentialSpectrum ℂ lpDoubleShift :=
    zero_mem_essentialSpectrum_iff.mpr not_isFredholm_lpDoubleShift
  have h0R : (0 : ℂ) ∈ rightEssentialSpectrum ℂ lpDoubleShift := by
    rw [essentialSpectrum_eq_left_union_right] at h0_ess
    exact h0_ess.resolve_left h0_notL
  have hne : leftEssentialSpectrum ℂ lpDoubleShift ≠ rightEssentialSpectrum ℂ lpDoubleShift :=
    fun heq ↦ h0_notL (heq ▸ h0R)
  exact ⟨lpDoubleShift, hne, hasRichInvariantSubspaceLattice_of_leftEssentialSpectrum_ne_right hne⟩

end Examples

end HalmosThirdProblem

end PaperLib.ContinuousLinearMap
