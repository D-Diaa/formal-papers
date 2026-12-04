/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.CartanIwasawaCosets
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Topology

import PaperLib.MeasureTheory.Group.QuotientCompactHaar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Normalized Haar Measures and Unimodularity for `GL_n(F)` and `N_n(F)`

Over a nonarchimedean local field `F` with ring of integers `𝒪[F]`, this module constructs the
canonical normalized Borel Haar measures on the general linear group `GL_n(F)` and its upper
unitriangular subgroup `N_n(F)`, together with unimodularity of `GL_n(F)`:

* **Locally profinite & modular-character helpers**: `isLocallyProfinite_gl`,
  `isLocallyProfinite_of_isClosed_subgroup`, `continuous_indicator_const_of_isClopen`, and
  `modularCharacter_pos_real`.
* **Normalized Haar measure and unimodularity of `GL_n(F)`**: `glHaarMeasure` (normalized so
  `K₀ = integralSubgroup (Fin n) 𝒪[F]` has measure `1`), `glHaarMeasure_def`,
  `isHaarMeasure_glHaarMeasure`, `glHaarMeasure_integralSubgroup`, `glHaarMeasure_leftCoset`,
  `modularCharacter_gl_eq_one` (proved via `g ↦ (g⁻¹)ᵀ` and the Cartan decomposition),
  `integral_glHaarMeasure_mul_right`, `integral_glHaarMeasure_inv`, and
  `integral_glHaarMeasure_mul_left`.
* **Normalized Haar measure on `N_n(F)`**: `locallyCompactSpace_upperUnitriangular`,
  `unipotentHaarMeasure` (normalized so `N(𝒪[F])` has measure `1`),
  `unipotentHaarMeasure_def`, `isHaarMeasure_unipotentHaarMeasure`,
  `unipotentHaarMeasure_integral`, and `unipotentHaarMeasure_leftCoset`.
* **Non-vacuity sanity check**: verified privately over `GL_2(ℚ_[2])`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* B. Gross, *On the Satake isomorphism*, Galois Representations in Arithmetic Algebraic Geometry,
  LMS Lecture Notes 254 (1998), 223–237.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField MeasureTheory
open Matrix.GeneralLinearGroup
open scoped Pointwise NNReal ENNReal Topology

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Locally Profinite, Clopen-Indicator, and Modular-Character Helpers -/

section TopologicalGroupHelpers

/-- Over a nonarchimedean local field `F`, `GL (Fin n) F` is locally profinite: Hausdorff, locally
compact, totally disconnected, with a neighborhood basis of compact open subgroups at `1`. -/
theorem isLocallyProfinite_gl (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    T2Space (GL (Fin n) F) ∧ LocallyCompactSpace (GL (Fin n) F) ∧
      TotallyDisconnectedSpace (GL (Fin n) F) ∧
      ∀ U ∈ 𝓝 (1 : GL (Fin n) F),
        ∃ H : OpenSubgroup (GL (Fin n) F), IsCompact (H : Set (GL (Fin n) F)) ∧
          (H : Set (GL (Fin n) F)) ⊆ U := by
  have _ : LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))
  have _ : LocallyCompactSpace (GL (Fin n) F) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have _ : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → F))
  have _ : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have htd : TotallyDisconnectedSpace (GL (Fin n) F) :=
    Units.isEmbedding_embedProduct.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have hvan := (TauCeti.IsTopologicalGroup.locallyCompact_totallyDisconnected_tfae
    (G := GL (Fin n) F)).out 1 3
  exact ⟨inferInstance, inferInstance, htd, hvan.mp ⟨inferInstance, htd⟩⟩

/-- Every closed subgroup of a locally profinite topological group is locally profinite. -/
theorem isLocallyProfinite_of_isClosed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {S : Subgroup G} (hS : IsClosed (S : Set G)) :
    T2Space S ∧ LocallyCompactSpace S ∧ TotallyDisconnectedSpace S ∧
      ∀ U ∈ 𝓝 (1 : S),
        ∃ H : OpenSubgroup S, IsCompact (H : Set S) ∧ (H : Set S) ⊆ U := by
  have _ : LocallyCompactSpace S := hS.locallyCompactSpace
  have hvan := (TauCeti.IsTopologicalGroup.locallyCompact_totallyDisconnected_tfae
    (G := S)).out 1 3
  exact ⟨inferInstance, inferInstance, inferInstance, hvan.mp ⟨inferInstance, inferInstance⟩⟩

/-- The indicator function of a clopen set with a constant value is continuous. -/
theorem continuous_indicator_const_of_isClopen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero Y] {E : Set X} (hE : IsClopen E) (c : Y) :
    Continuous (E.indicator fun _ ↦ c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ E
  · refine (continuousAt_const (y := c)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hE.2.mem_nhds hx) fun y hy ↦ Set.indicator_of_mem hy _)
  · refine (continuousAt_const (y := (0 : Y))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hE.1.isOpen_compl.mem_nhds hx) fun y hy ↦
        Set.indicator_of_notMem hy _)

/-- The modular character of a locally compact topological group takes strictly positive real
values. -/
theorem modularCharacter_pos_real {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) :
    (0 : ℝ) < (MeasureTheory.Measure.modularCharacter g : ℝ) := by
  have hne : (MeasureTheory.Measure.modularCharacter g : ℝ) ≠ 0 := by
    intro h0
    have hmul := TauCeti.modularCharacter_mul_inv g
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  exact lt_of_le_of_ne (NNReal.coe_nonneg _) hne.symm

end TopologicalGroupHelpers

/-! ### 2. Normalized Haar Measure on `GL_n(F)` and Unimodularity -/

section HaarAndUnimodularity

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Every left coset `g • K₀` of `K₀ = integralSubgroup (Fin n) 𝒪[F]` is open in `GL (Fin n) F`. -/
theorem isOpen_leftCoset_integralSubgroup (n : ℕ) (g : GL (Fin n) F) :
    IsOpen (g • (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) :=
  (Homeomorph.mulLeft g).isOpenMap _ (isOpen_integralSubgroup (F := F) n)

/-- Every left coset `g • K₀` of `K₀ = integralSubgroup (Fin n) 𝒪[F]` is compact in `GL (Fin n) F`.
-/
theorem isCompact_leftCoset_integralSubgroup (n : ℕ) (g : GL (Fin n) F) :
    IsCompact (g • (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) :=
  (Homeomorph.mulLeft g).isCompact_image.mpr (isCompact_integralSubgroup (F := F) n)

/-- Normalized Haar measure on `GL (Fin n) F` (with respect to the Borel σ-algebra) giving
the maximal compact open subgroup `K₀ = integralSubgroup (Fin n) 𝒪[F]` measure `1`. -/
noncomputable def glHaarMeasure (n : ℕ) : @MeasureTheory.Measure (GL (Fin n) F) (borel _) :=
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  MeasureTheory.Measure.haarMeasure
    { carrier := (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      isCompact' := isCompact_integralSubgroup (F := F) n
      interior_nonempty' := by
        rw [(isOpen_integralSubgroup (F := F) n).interior_eq]
        exact ⟨1, (integralSubgroup (Fin n) 𝒪[F]).one_mem⟩ }

/-- Definitional unfolding of `glHaarMeasure`. -/
theorem glHaarMeasure_def (n : ℕ) :
    glHaarMeasure F n =
      let _ : MeasurableSpace (GL (Fin n) F) := borel _
      let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
      let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
      MeasureTheory.Measure.haarMeasure
        { carrier := (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
          isCompact' := isCompact_integralSubgroup (F := F) n
          interior_nonempty' := by
            rw [(isOpen_integralSubgroup (F := F) n).interior_eq]
            exact ⟨1, (integralSubgroup (Fin n) 𝒪[F]).one_mem⟩ } := by
  dsimp only [glHaarMeasure]

/-- `glHaarMeasure F n` is a Haar measure on `GL (Fin n) F` with respect to the Borel
σ-algebra. -/
theorem isHaarMeasure_glHaarMeasure (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) F) := borel _
    (glHaarMeasure F n).IsHaarMeasure := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  rw [glHaarMeasure_def]
  infer_instance

/-- Normalization `μ_G(K₀) = 1` of `glHaarMeasure F n` on `K₀ = integralSubgroup (Fin n) 𝒪[F]`. -/
@[simp]
theorem glHaarMeasure_integralSubgroup (n : ℕ) :
    glHaarMeasure F n (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) = 1 := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  rw [glHaarMeasure_def]
  exact MeasureTheory.Measure.haarMeasure_self

/-- Every left coset `g • K₀` has normalized Haar measure `1`. -/
@[simp]
theorem glHaarMeasure_leftCoset (n : ℕ) (g : GL (Fin n) F) :
    glHaarMeasure F n (g • (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) = 1 := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  have := isHaarMeasure_glHaarMeasure F n
  have hpre : ((fun h : GL (Fin n) F ↦ g⁻¹ * h) ⁻¹'
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) =
      g • (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  rw [← hpre, MeasureTheory.measure_preimage_mul, glHaarMeasure_integralSubgroup]

private noncomputable def glInverseTransposeEquiv (n : ℕ) :
    GL (Fin n) F ≃ₜ* GL (Fin n) F where
  toMulEquiv := Matrix.GeneralLinearGroup.inverseTranspose
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun g : GL (Fin n) F ↦
          ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
        Units.continuous_val.comp continuous_inv
      have h1 : (fun g : GL (Fin n) F ↦
          ((inverseTranspose g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) =
          fun g : GL (Fin n) F ↦ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).transpose := by
        ext g i j
        rw [coe_inverseTranspose]
      change Continuous fun g : GL (Fin n) F ↦
        ((inverseTranspose g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
      rw [h1]
      exact hc.matrix_transpose
    · have hc : Continuous fun g : GL (Fin n) F ↦ (g : Matrix (Fin n) (Fin n) F) :=
        Units.continuous_val
      have hinv : (fun g : GL (Fin n) F ↦
          (((inverseTranspose g)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) =
          fun g : GL (Fin n) F ↦ g.val.transpose := by
        ext g i j
        rw [← map_inv (inverseTranspose : GL (Fin n) F ≃* GL (Fin n) F), coe_inverseTranspose,
          inv_inv]
      change Continuous fun g : GL (Fin n) F ↦
        (((inverseTranspose g)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
      rw [hinv]
      exact hc.matrix_transpose
  continuous_invFun := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun g : GL (Fin n) F ↦
          ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
        Units.continuous_val.comp continuous_inv
      have hcoe : (fun g : GL (Fin n) F ↦
          (((inverseTranspose (A := F) (n := Fin n)).symm g : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F)) =
          fun g : GL (Fin n) F ↦ ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).transpose := by
        ext g i j
        rw [inverseTranspose_symm, coe_inverseTranspose]
      change Continuous fun g : GL (Fin n) F ↦
        (((inverseTranspose (A := F) (n := Fin n)).symm g : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F)
      rw [hcoe]
      exact hc.matrix_transpose
    · have hc : Continuous fun g : GL (Fin n) F ↦ (g : Matrix (Fin n) (Fin n) F) :=
        Units.continuous_val
      have hinv : (fun g : GL (Fin n) F ↦
          ((((inverseTranspose (A := F) (n := Fin n)).symm g)⁻¹ : GL (Fin n) F) :
            Matrix (Fin n) (Fin n) F)) =
          fun g : GL (Fin n) F ↦ g.val.transpose := by
        ext g i j
        rw [inverseTranspose_symm,
          ← map_inv (inverseTranspose : GL (Fin n) F ≃* GL (Fin n) F), coe_inverseTranspose,
          inv_inv]
      change Continuous fun g : GL (Fin n) F ↦
        ((((inverseTranspose (A := F) (n := Fin n)).symm g)⁻¹ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F)
      rw [hinv]
      exact hc.matrix_transpose

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma inverseTranspose_mem_integralSubgroup_iff (n : ℕ) (g : GL (Fin n) F) :
    inverseTranspose g ∈ integralSubgroup (Fin n) 𝒪[F] ↔
      g ∈ integralSubgroup (Fin n) 𝒪[F] := by
  rw [mem_integralSubgroup_iff, mem_integralSubgroup_iff, coe_inverseTranspose,
    show (((inverseTranspose g)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (g : Matrix (Fin n) (Fin n) F).transpose from by
      rw [← map_inv (inverseTranspose : GL (Fin n) F ≃* GL (Fin n) F), coe_inverseTranspose,
        inv_inv]]
  simp only [Matrix.transpose_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h2 j i, fun i j ↦ h1 j i⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h2 j i, fun i j ↦ h1 j i⟩⟩

private lemma modularCharacter_comp_continuousMulEquiv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] {K : Subgroup G} (hK_open : IsOpen (K : Set G)) (hK_comp : IsCompact (K : Set G))
    (φ : G ≃ₜ* G) (hφK : ∀ g, φ g ∈ K ↔ g ∈ K) (g : G) :
    MeasureTheory.Measure.modularCharacter (φ g) = MeasureTheory.Measure.modularCharacter g := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let P : TopologicalSpace.PositiveCompacts G :=
    { carrier := (K : Set G)
      isCompact' := hK_comp
      interior_nonempty' := by rw [hK_open.interior_eq]; exact ⟨1, K.one_mem⟩ }
  let μ : Measure G := MeasureTheory.Measure.haarMeasure P
  have : μ.IsHaarMeasure := inferInstance
  let μ' : Measure G := μ.map φ.symm.toMonoidHom
  have hprop : Filter.Tendsto (⇑φ.symm.toMonoidHom) (Filter.cocompact G) (Filter.cocompact G) :=
    (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).mpr fun s hs ↦
      ⟨φ.symm.toHomeomorph ⁻¹' s, φ.symm.toHomeomorph.isCompact_preimage.mpr hs,
        fun _ hx hmem ↦ hx hmem⟩
  have : μ'.IsHaarMeasure :=
    MeasureTheory.Measure.isHaarMeasure_map μ φ.symm.toMonoidHom φ.symm.continuous
      φ.symm.surjective hprop
  let f : G → ℝ := Set.indicator (K : Set G) (fun _ ↦ 1)
  have hf_cont : Continuous f :=
    continuous_indicator_const_of_isClopen ⟨hK_comp.isClosed, hK_open⟩ (1 : ℝ)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hK_comp (fun x hx ↦ by
      by_contra hnx
      exact hx (Set.indicator_of_notMem hnx _))
  have hf_int_ne : ∫ x, f x ∂μ ≠ 0 := by
    rw [MeasureTheory.integral_indicator hK_open.measurableSet,
      MeasureTheory.setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    have hμK : μ (K : Set G) = 1 := MeasureTheory.Measure.haarMeasure_self
    rw [hμK, ENNReal.toReal_one]
    norm_num
  have hf_comp : ∀ x, f (φ x) = f x := fun x ↦ by
    dsimp [f]
    by_cases hx : x ∈ (K : Set G)
    · rw [Set.indicator_of_mem ((hφK x).mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (fun h ↦ hx ((hφK x).mp h)), Set.indicator_of_notMem hx]
  have h1 : ∫ x, f (x * φ g) ∂μ =
      (MeasureTheory.Measure.modularCharacter (φ g) : ℝ) * ∫ x, f x ∂μ := by
    simpa [smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ) hf_cont hf_supp (φ g)
  have h2 : ∫ y, f (y * g) ∂μ' =
      (MeasureTheory.Measure.modularCharacter g : ℝ) * ∫ y, f y ∂μ' := by
    simpa [smul_eq_mul] using
      TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := μ') hf_cont hf_supp g
  have hφc : Continuous (⇑φ.symm.toMonoidHom) := φ.symm.continuous
  have hfg_meas : AEStronglyMeasurable (fun y ↦ f (y * g)) (Measure.map φ.symm.toMonoidHom μ) :=
    (hf_cont.comp (continuous_mul_const g)).aestronglyMeasurable
  have hmap_lhs : ∫ y, f (y * g) ∂μ' = ∫ x, f (x * φ g) ∂μ := by
    dsimp only [μ']
    rw [MeasureTheory.integral_map hφc.aemeasurable hfg_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change f (φ.symm x * g) = f (x * φ g)
    rw [← hf_comp, map_mul]
    simp
  have hmap_rhs : ∫ y, f y ∂μ' = ∫ x, f x ∂μ := by
    dsimp only [μ']
    rw [MeasureTheory.integral_map hφc.aemeasurable hf_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change f (φ.symm x) = f x
    have := hf_comp (φ.symm x)
    simpa using this.symm
  rw [hmap_lhs, hmap_rhs, h1] at h2
  have hreal : (MeasureTheory.Measure.modularCharacter (φ g) : ℝ) =
      (MeasureTheory.Measure.modularCharacter g : ℝ) :=
    mul_right_cancel₀ hf_int_ne h2
  exact NNReal.coe_injective hreal

/-- `GL_n(F)` is unimodular: the modular character `Measure.modularCharacter` is identically `1`.
Proof: on `K₀ = GL_n(𝒪[F])` it equals `1` by compactness; on diagonal elements `diagGL d`,
the continuous outer automorphism `g ↦ (g⁻¹)ᵀ` preserves `K₀` and hence the modular character while
inverting `diagGL d`; Cartan decomposition extends this to all of `GL_n(F)`. -/
theorem modularCharacter_gl_eq_one (n : ℕ) (g : GL (Fin n) F) :
    let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
    MeasureTheory.Measure.modularCharacter g = 1 := by
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have hK : ∀ k ∈ integralSubgroup (Fin n) 𝒪[F],
      MeasureTheory.Measure.modularCharacter k = 1 := fun k hk ↦
    MeasureTheory.Measure.modularCharacter_eq_one_of_mem_isCompact
      (isCompact_integralSubgroup (F := F) n) hk
  have hdiag : ∀ d : Fin n → Fˣ, MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) = 1 := by
    intro d
    have hinv_eq : MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) =
        (MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d))⁻¹ := by
      have hφ := modularCharacter_comp_continuousMulEquiv (isOpen_integralSubgroup (F := F) n)
        (isCompact_integralSubgroup (F := F) n) (glInverseTransposeEquiv F n)
        (inverseTranspose_mem_integralSubgroup_iff F n) (TauCeti.diagGL d)
      have hdiag_inv : glInverseTransposeEquiv F n (TauCeti.diagGL d) = (TauCeti.diagGL d)⁻¹ := by
        change inverseTranspose (TauCeti.diagGL d) = (TauCeti.diagGL d)⁻¹
        rw [TauCeti.inverseTranspose_diagGL]
        refine (inv_eq_of_mul_eq_one_right (Units.ext ?_)).symm
        ext i j
        by_cases h : i = j <;>
          simp [TauCeti.diagGL_coe, Matrix.mul_diagonal, h]
      rw [hdiag_inv, map_inv] at hφ
      exact hφ.symm
    have hsq : MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) *
        MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) = 1 := by
      nth_rw 2 [hinv_eq]
      exact mul_inv_cancel₀
        (NNReal.coe_ne_zero.mp (modularCharacter_pos_real (TauCeti.diagGL d)).ne')
    have hpos : (0 : ℝ) < (MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) : ℝ) :=
      modularCharacter_pos_real _
    have hsq_r : (MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) : ℝ) ^ 2 = 1 := by
      simpa [sq] using congrArg ((↑) : ℝ≥0 → ℝ) hsq
    have h1 : (MeasureTheory.Measure.modularCharacter (TauCeti.diagGL d) : ℝ) = 1 := by
      nlinarith
    exact NNReal.coe_injective h1
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨lam, hlam⟩ := exists_cartan_decomp hπ g
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hlam
  dsimp only
  rw [map_mul, map_mul, hK k₁ hk₁, hK k₂ hk₂, one_mul, mul_one]
  have hcd : (cartanDiag π lam.val : GL (Fin n) F) =
      TauCeti.diagGL fun i ↦ π ^ (Multiplicative.toAdd lam.val i) := by
    ext i j; rw [coe_cartanDiag, TauCeti.diagGL_coe]; simp [Units.val_zpow_eq_zpow_val]
  rw [hcd]
  exact hdiag _

/-- Right-translation invariance of `glHaarMeasure F n` on compactly supported continuous
functions, by unimodularity of `GL_n(F)`. -/
theorem integral_glHaarMeasure_mul_right (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : GL (Fin n) F → E} (hf : Continuous f)
    (hfc : HasCompactSupport f) (g : GL (Fin n) F) :
    @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) (fun x ↦ f (x * g)) =
      @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) f := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  have := isHaarMeasure_glHaarMeasure F n
  rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hf hfc g,
    modularCharacter_gl_eq_one F n g, NNReal.coe_one, one_smul]

/-- Inversion invariance of `glHaarMeasure F n` on compactly supported continuous functions,
by unimodularity of `GL_n(F)`. -/
theorem integral_glHaarMeasure_inv (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : GL (Fin n) F → E} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) (fun x ↦ f x⁻¹) =
      @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) f := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  have := isHaarMeasure_glHaarMeasure F n
  rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul hf hfc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [modularCharacter_gl_eq_one F n x, NNReal.coe_one, one_smul]

/-- Left-translation invariance of `glHaarMeasure F n`. -/
theorem integral_glHaarMeasure_mul_left (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : GL (Fin n) F → E) (g : GL (Fin n) F) :
    @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) (fun x ↦ f (g * x)) =
      @MeasureTheory.integral _ E _ _ (borel _) (glHaarMeasure F n) f := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _
  let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  have := isHaarMeasure_glHaarMeasure F n
  exact MeasureTheory.integral_mul_left_eq_self f g

/-! ### 3. Normalized Haar Measure on the Upper Unitriangular Group `N_n(F)` -/

/-- The upper unitriangular subgroup `N_n(F)` is locally compact as a closed subgroup of
`GL_n(F)`. -/
theorem locallyCompactSpace_upperUnitriangular (n : ℕ) :
    LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
  let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
  (isClosed_upperUnitriangularGroup (F := F) n).locallyCompactSpace

/-- Normalized Haar measure on the upper unitriangular subgroup
`N = TauCeti.upperUnitriangularGroup (Fin n) F` giving
`N(𝒪[F]) = integralUpperUnitriangularSubgroup F n` measure `1`. -/
noncomputable def unipotentHaarMeasure (n : ℕ) :
    @MeasureTheory.Measure (TauCeti.upperUnitriangularGroup (Fin n) F) (borel _) :=
  let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    locallyCompactSpace_upperUnitriangular F n
  MeasureTheory.Measure.haarMeasure
    { carrier := (integralUpperUnitriangularSubgroup F n :
        Set (TauCeti.upperUnitriangularGroup (Fin n) F))
      isCompact' := isCompact_integralUpperUnitriangularSubgroup (F := F) n
      interior_nonempty' := by
        rw [(isOpen_integralUpperUnitriangularSubgroup (F := F) n).interior_eq]
        exact ⟨1, (integralUpperUnitriangularSubgroup F n).one_mem⟩ }

/-- Definitional unfolding of `unipotentHaarMeasure`. -/
theorem unipotentHaarMeasure_def (n : ℕ) :
    unipotentHaarMeasure F n =
      let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
      let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
      let _ : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
        locallyCompactSpace_upperUnitriangular F n
      MeasureTheory.Measure.haarMeasure
        { carrier := (integralUpperUnitriangularSubgroup F n :
            Set (TauCeti.upperUnitriangularGroup (Fin n) F))
          isCompact' := isCompact_integralUpperUnitriangularSubgroup (F := F) n
          interior_nonempty' := by
            rw [(isOpen_integralUpperUnitriangularSubgroup (F := F) n).interior_eq]
            exact ⟨1, (integralUpperUnitriangularSubgroup F n).one_mem⟩ } := by
  dsimp only [unipotentHaarMeasure]

/-- `unipotentHaarMeasure F n` is a Haar measure on `N_n(F)` with respect to the Borel
σ-algebra. -/
theorem isHaarMeasure_unipotentHaarMeasure (n : ℕ) :
    let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
    (unipotentHaarMeasure F n).IsHaarMeasure := by
  let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    locallyCompactSpace_upperUnitriangular F n
  rw [unipotentHaarMeasure_def]
  infer_instance

/-- Normalization `μ_N(N(𝒪[F])) = 1` of `unipotentHaarMeasure F n`. -/
@[simp]
theorem unipotentHaarMeasure_integral (n : ℕ) :
    unipotentHaarMeasure F n (integralUpperUnitriangularSubgroup F n :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F)) = 1 := by
  let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  let _ : LocallyCompactSpace (TauCeti.upperUnitriangularGroup (Fin n) F) :=
    locallyCompactSpace_upperUnitriangular F n
  rw [unipotentHaarMeasure_def]
  exact MeasureTheory.Measure.haarMeasure_self

/-- Every left coset `u • N(𝒪[F])` has normalized Haar measure `1`. -/
@[simp]
theorem unipotentHaarMeasure_leftCoset (n : ℕ)
    (u : TauCeti.upperUnitriangularGroup (Fin n) F) :
    unipotentHaarMeasure F n (u • (integralUpperUnitriangularSubgroup F n :
      Set (TauCeti.upperUnitriangularGroup (Fin n) F))) = 1 := by
  let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := borel _
  let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin n) F) := ⟨rfl⟩
  have := isHaarMeasure_unipotentHaarMeasure F n
  have hpre : ((fun h : TauCeti.upperUnitriangularGroup (Fin n) F ↦ u⁻¹ * h) ⁻¹'
      (integralUpperUnitriangularSubgroup F n :
        Set (TauCeti.upperUnitriangularGroup (Fin n) F))) =
      u • (integralUpperUnitriangularSubgroup F n :
        Set (TauCeti.upperUnitriangularGroup (Fin n) F)) := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  rw [← hpre, MeasureTheory.measure_preimage_mul, unipotentHaarMeasure_integral]

end HaarAndUnimodularity

/-! ### 4. Non-Degenerate Witness over `ℚ_[2]` -/

section PadicHaarWitness

/-- Concrete non-vacuity witness over `ℚ_[2]` verifying local profiniteness of `GL_2(ℚ_[2])`,
non-triviality and coset additivity of `glHaarMeasure` and `unipotentHaarMeasure` on distinct
compact open cosets, unimodularity at `diag(2, 1) ∉ K₀`, and right-translation and inversion
invariance of the normalized Haar integral of `1_{K₀}`. -/
private theorem exists_glHaarMeasure_padic_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : LocallyCompactSpace (GL (Fin 2) ℚ_[2]) := (isLocallyProfinite_gl ℚ_[2] 2).2.1
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let g₀ : GL (Fin 2) ℚ_[2] := cartanDiag π₂ (Multiplicative.ofAdd ![1, 0])
    let K₀ : Set (GL (Fin 2) ℚ_[2]) := (integralSubgroup (Fin 2) 𝒪[ℚ_[2]] : Set _)
    let u₀ : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
      upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 / 2 : ℚ_[2])
    let N₀ : Set (TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2]) :=
      (integralUpperUnitriangularSubgroup ℚ_[2] 2 : Set _)
    let f : GL (Fin 2) ℚ_[2] → ℝ := K₀.indicator fun _ ↦ 1
    (T2Space (GL (Fin 2) ℚ_[2]) ∧ LocallyCompactSpace (GL (Fin 2) ℚ_[2]) ∧
        TotallyDisconnectedSpace (GL (Fin 2) ℚ_[2])) ∧
      Disjoint K₀ (g₀ • K₀) ∧
      glHaarMeasure ℚ_[2] 2 (K₀ ∪ g₀ • K₀) = 2 ∧
      MeasureTheory.Measure.modularCharacter g₀ = 1 ∧
      @MeasureTheory.integral _ ℝ _ _ (borel _) (glHaarMeasure ℚ_[2] 2) (fun x ↦ f (x * g₀)) = 1 ∧
      @MeasureTheory.integral _ ℝ _ _ (borel _) (glHaarMeasure ℚ_[2] 2) (fun x ↦ f x⁻¹) = 1 ∧
      Disjoint N₀ (u₀ • N₀) ∧
      unipotentHaarMeasure ℚ_[2] 2 (N₀ ∪ u₀ • N₀) = 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : LocallyCompactSpace (GL (Fin 2) ℚ_[2]) := (isLocallyProfinite_gl ℚ_[2] 2).2.1
  let _ : MeasurableSpace (GL (Fin 2) ℚ_[2]) := borel _
  let _ : BorelSpace (GL (Fin 2) ℚ_[2]) := ⟨rfl⟩
  let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
  have hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
  let g₀ : GL (Fin 2) ℚ_[2] := cartanDiag π₂ (Multiplicative.ofAdd ![1, 0])
  let K₀sg := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
  let K₀ : Set (GL (Fin 2) ℚ_[2]) := (K₀sg : Set _)
  let u₀ : TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2] :=
    upperTransvectionUnit (n := 2) (F := ℚ_[2]) Fin.zero_lt_one (1 / 2 : ℚ_[2])
  let N₀sg := integralUpperUnitriangularSubgroup ℚ_[2] 2
  let N₀ : Set (TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2]) := (N₀sg : Set _)
  let f : GL (Fin 2) ℚ_[2] → ℝ := K₀.indicator fun _ ↦ 1
  have hg₀_not_K₀ : g₀ ∉ K₀sg := by
    intro hg
    have hinv00 := hg.2 0 0
    have hval : ((↑g₀⁻¹ : GL (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 0 =
        ((π₂⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) := by
      rw [cartanDiag_inv, coe_cartanDiag, Matrix.diagonal_apply_eq, toAdd_inv]
      simp
    rw [hval, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
      (TauCeti.isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd] at hinv00
    omega
  have hdisjK : Disjoint K₀ (g₀ • K₀) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨k, hk, rfl⟩
    exact hg₀_not_K₀ (by simpa using K₀sg.mul_mem hx (K₀sg.inv_mem hk))
  have hgl_union : glHaarMeasure ℚ_[2] 2 (K₀ ∪ g₀ • K₀) = 2 := by
    have hmeas : MeasurableSet (g₀ • K₀) :=
      (isOpen_leftCoset_integralSubgroup ℚ_[2] 2 g₀).measurableSet
    rw [MeasureTheory.measure_union hdisjK hmeas, glHaarMeasure_integralSubgroup,
      glHaarMeasure_leftCoset]
    norm_num
  have hf_cont : Continuous f :=
    continuous_indicator_const_of_isClopen
      ⟨(isCompact_integralSubgroup (F := ℚ_[2]) 2).isClosed,
        isOpen_integralSubgroup (F := ℚ_[2]) 2⟩ (1 : ℝ)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_integralSubgroup (F := ℚ_[2]) 2)
      fun x hx ↦ by
        by_contra hnx
        exact hx (Set.indicator_of_notMem hnx _)
  have hf_int : @MeasureTheory.integral _ ℝ _ _ (borel _) (glHaarMeasure ℚ_[2] 2) f = 1 := by
    have := isHaarMeasure_glHaarMeasure ℚ_[2] 2
    rw [MeasureTheory.integral_indicator (isOpen_integralSubgroup (F := ℚ_[2]) 2).measurableSet,
      MeasureTheory.setIntegral_const, Measure.real, glHaarMeasure_integralSubgroup,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  have hf_mul : @MeasureTheory.integral _ ℝ _ _ (borel _) (glHaarMeasure ℚ_[2] 2)
      (fun x ↦ f (x * g₀)) = 1 := by
    rw [integral_glHaarMeasure_mul_right ℚ_[2] 2 hf_cont hf_supp g₀, hf_int]
  have hf_inv : @MeasureTheory.integral _ ℝ _ _ (borel _) (glHaarMeasure ℚ_[2] 2)
      (fun x ↦ f x⁻¹) = 1 := by
    rw [integral_glHaarMeasure_inv ℚ_[2] 2 hf_cont hf_supp, hf_int]
  have hu₀_not_N₀ : u₀ ∉ N₀sg := by
    rw [mem_integralUpperUnitriangularSubgroup_iff, upperTransvectionUnit_mem_integral_iff,
      show (1 / 2 : ℚ_[2]) = ((π₂⁻¹ : ℚ_[2]ˣ) : ℚ_[2]) from by simp [π₂],
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
      (TauCeti.isUniformizer_def π₂).mp hπ₂, toAdd_ofAdd]
    omega
  have hdisjN : Disjoint N₀ (u₀ • N₀) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨k, hk, rfl⟩
    exact hu₀_not_N₀ (by simpa using N₀sg.mul_mem hx (N₀sg.inv_mem hk))
  have huni_union : unipotentHaarMeasure ℚ_[2] 2 (N₀ ∪ u₀ • N₀) = 2 := by
    let _ : MeasurableSpace (TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2]) := borel _
    let _ : BorelSpace (TauCeti.upperUnitriangularGroup (Fin 2) ℚ_[2]) := ⟨rfl⟩
    have hmeas : MeasurableSet (u₀ • N₀) :=
      ((Homeomorph.mulLeft u₀).isOpenMap _
        (isOpen_integralUpperUnitriangularSubgroup (F := ℚ_[2]) 2)).measurableSet
    rw [MeasureTheory.measure_union hdisjN hmeas, unipotentHaarMeasure_integral,
      unipotentHaarMeasure_leftCoset]
    norm_num
  have hlp := isLocallyProfinite_gl ℚ_[2] 2
  exact ⟨⟨hlp.1, hlp.2.1, hlp.2.2.1⟩, hdisjK, hgl_union,
    modularCharacter_gl_eq_one ℚ_[2] 2 g₀, hf_mul, hf_inv, hdisjN, huni_union⟩

end PadicHaarWitness

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
