/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.FanoKStability.Basic
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
public import PaperLib.Geometry.Complex.KahlerRicci.Einstein

import PaperLib.Geometry.ComplexGeometricAnalysis.ConformalKahler
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Proof of Matsushima's Reductivity Theorem

Pure-proof under standard Lean axioms of
`PaperLib.Geometry.Complex.matsushima_isReductive_realHolomorphicFields` via Kähler Bochner,
Lichnerowicz–Matsushima, and Yano integral identities, together with compact-real-form reductivity.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Manifold MeasureTheory Set
open TauCeti.Manifold VectorField PaperLib.Geometry.Complex PaperLib.SmoothAlmostComplexStructure
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

open TauCeti

namespace PaperLib.Geometry.Complex

private theorem isReductive_of_compactRealForm {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [Module ℝ L] [IsScalarTower ℝ ℂ L]
    (K : Submodule ℝ L) (hK_fin : FiniteDimensional ℝ K)
    (hK_br : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ K)
    (hK_span : ∀ z : L, ∃ x ∈ K, ∃ y ∈ K, z = x + Complex.I • y)
    (hK_disj : ∀ x ∈ K, Complex.I • x ∈ K → x = 0)
    (β : L → L → ℝ) (hβ_add : ∀ x₁ x₂ y, β (x₁ + x₂) y = β x₁ y + β x₂ y)
    (hβ_smul : ∀ (c : ℝ) x y, β (c • x) y = c * β x y)
    (hβ_symm : ∀ x y, β x y = β y x) (hβ_pos : ∀ x ∈ K, x ≠ 0 → 0 < β x x)
    (hβ_ad : ∀ a ∈ K, ∀ x ∈ K, ∀ y ∈ K, β ⁅a, x⁆ y + β x ⁅a, y⁆ = 0) :
    FiniteDimensional ℂ L ∧ PaperLib.LieAlgebra.IsReductive ℂ L := by
  have hβ_negL (x y : L) : β (-x) y = -β x y := by simpa [neg_one_smul] using hβ_smul (-1) x y
  have hβ_negR (x y : L) : β x (-y) = -β x y := by rw [hβ_symm, hβ_negL, hβ_symm]
  have hβ_nn {x : L} (hx : x ∈ K) : 0 ≤ β x x := by
    by_cases h : x = 0
    · exact (by simpa [h] using hβ_smul 0 0 0 : β x x = 0).ge
    · exact (hβ_pos x hx h).le
  have hreal (c : ℝ) (u : L) : c • u = (c : ℂ) • u := by
    simpa [Complex.real_smul] using (smul_assoc c (1 : ℂ) u).symm
  let φ : K × K →ₗ[ℝ] L :=
    { toFun := fun p ↦ (p.1 : L) + Complex.I • (p.2 : L)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]; abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
        congr 1
        rw [hreal c (p.2 : L), hreal c (Complex.I • (p.2 : L)), smul_smul, smul_smul, mul_comm] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
    change x + Complex.I • y = 0 at hxy
    have hy0 : y = 0 := hK_disj y hy ((eq_neg_of_add_eq_zero_right hxy) ▸ K.neg_mem hx)
    exact Prod.ext (Subtype.ext (by simpa [hy0] using hxy)) (Subtype.ext hy0)
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := hK_span z; exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  let e : (K × K) ≃ₗ[ℝ] L := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hfinR : FiniteDimensional ℝ L := e.finiteDimensional
  have hfinC : FiniteDimensional ℂ L := Module.Finite.of_restrictScalars_finite ℝ ℂ L
  let B : L → L → ℝ := fun u v ↦
    β (e.symm u).1.1 (e.symm v).1.1 + β (e.symm u).2.1 (e.symm v).2.1
  have heI (u : L) : e.symm (Complex.I • u) = (-(e.symm u).2, (e.symm u).1) := by
    apply e.injective; rw [e.apply_symm_apply]
    have hu : u = (e.symm u).1.1 + Complex.I • (e.symm u).2.1 := (e.apply_symm_apply u).symm
    change Complex.I • u = -(e.symm u).2.1 + Complex.I • (e.symm u).1.1
    conv_lhs => rw [hu, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hBI (u v : L) : B (Complex.I • u) v = -B u (Complex.I • v) := by
    dsimp only [B]; rw [heI, heI]; simp only [Submodule.coe_neg, hβ_negL, hβ_negR]; ring
  have heK {a : L} (ha : a ∈ K) (u : L) :
      e.symm ⁅a, u⁆ = (⟨⁅a, (e.symm u).1.1⁆, hK_br a ha _ (e.symm u).1.2⟩,
        ⟨⁅a, (e.symm u).2.1⁆, hK_br a ha _ (e.symm u).2.2⟩) := by
    apply e.injective; rw [e.apply_symm_apply]
    have hu : u = (e.symm u).1.1 + Complex.I • (e.symm u).2.1 := (e.apply_symm_apply u).symm
    change ⁅a, u⁆ = ⁅a, (e.symm u).1.1⁆ + Complex.I • ⁅a, (e.symm u).2.1⁆
    conv_lhs => rw [hu, lie_add, lie_smul]
  have hBK {a : L} (ha : a ∈ K) (u v : L) : B ⁅a, u⁆ v = -B u ⁅a, v⁆ := by
    dsimp only [B]; rw [heK ha u, heK ha v]
    linarith [hβ_ad a ha _ (e.symm u).1.2 _ (e.symm v).1.2,
      hβ_ad a ha _ (e.symm u).2.2 _ (e.symm v).2.2]
  have hBIK {b : L} (hb : b ∈ K) (u v : L) : B ⁅Complex.I • b, u⁆ v = B u ⁅Complex.I • b, v⁆ := by
    rw [smul_lie, hBI, hBK hb, neg_neg, lie_smul, ← smul_lie]
  have hB_add (u₁ u₂ v : L) : B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    dsimp only [B]; simp only [map_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, hβ_add]; ring
  have hB_symm (u v : L) : B u v = B v u := by
    dsimp only [B]; rw [hβ_symm, hβ_symm (e.symm u).2.1]
  have hB_def (u : L) (hu : B u u = 0) : u = 0 := by
    have h1 := hβ_nn (e.symm u).1.2; have h2 := hβ_nn (e.symm u).2.2
    have hu1 : (e.symm u).1.1 = 0 := by by_contra h; linarith [hβ_pos _ (e.symm u).1.2 h]
    have hu2 : (e.symm u).2.1 = 0 := by by_contra h; linarith [hβ_pos _ (e.symm u).2.2 h]
    exact (LinearEquiv.map_eq_zero_iff e.symm).mp (Prod.ext (Subtype.ext hu1) (Subtype.ext hu2))
  let core : PreInnerProductSpace.Core ℝ L :=
    { inner := B
      conj_inner_symm := fun u v ↦ by rw [RCLike.conj_to_real, hB_symm]
      re_inner_nonneg := fun u ↦ add_nonneg (hβ_nn (e.symm u).1.2) (hβ_nn (e.symm u).2.2)
      add_left := hB_add
      smul_left := fun u v c ↦ by
        dsimp only [B]
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, hβ_smul,
          RCLike.conj_to_real]
        ring }
  let _ : NormedAddCommGroup L :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ L _ _ _ ⟨core, hB_def⟩
  let _ : InnerProductSpace ℝ L := InnerProductSpace.ofCore core
  have horth (I : LieIdeal ℂ L) {z y : L} (hy : y ∈ (I.toSubmodule.restrictScalars ℝ)ᗮ) :
      ⁅z, y⁆ ∈ (I.toSubmodule.restrictScalars ℝ)ᗮ := by
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hK_span z
    change B w ⁅a + Complex.I • b, y⁆ = 0
    rw [hB_symm, add_lie, hB_add, hBK ha, hBIK hb, hB_symm y, hB_symm y]
    have h1 : B ⁅a, w⁆ y = 0 := hy ⁅a, w⁆ (I.lie_mem hw)
    have h2 : B ⁅Complex.I • b, w⁆ y = 0 := hy ⁅Complex.I • b, w⁆ (I.lie_mem hw)
    linarith
  have hinter (I : LieIdeal ℂ L) {x : L} (hx : x ∈ I)
      (hx' : x ∈ (I.toSubmodule.restrictScalars ℝ)ᗮ) : x = 0 :=
    hB_def x ((Submodule.mem_orthogonal _ _).mp hx' x hx)
  have hsolv : ∀ (k : ℕ) (I : LieIdeal ℂ L),
      LieAlgebra.derivedSeriesOfIdeal ℂ L k I = ⊥ → I ≤ LieAlgebra.center ℂ L := by
    intro k; induction k with
    | zero => intro I hI; rw [LieAlgebra.derivedSeriesOfIdeal_zero] at hI; rw [hI]; exact bot_le
    | succ k ih =>
      intro I hI
      let J : LieIdeal ℂ L := LieAlgebra.derivedSeriesOfIdeal ℂ L 1 I
      have hJc : J ≤ LieAlgebra.center ℂ L :=
        ih J (by simpa only [J, ← LieAlgebra.derivedSeriesOfIdeal_add] using hI)
      have hIab : ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0 := fun x hx y hy ↦ by
        obtain ⟨x₁, hx₁, x₂, _, rfl⟩ :=
          (J.toSubmodule.restrictScalars ℝ).exists_add_mem_mem_orthogonal x
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
          (J.toSubmodule.restrictScalars ℝ).exists_add_mem_mem_orthogonal y
        have hx₁c (w : L) : ⁅x₁, w⁆ = 0 := by
          have h := (LieModule.mem_maxTrivSubmodule ℂ L L x₁).mp (hJc hx₁) w
          rwa [← lie_skew, neg_eq_zero] at h
        have hy₁c : ∀ w : L, ⁅w, y₁⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ L L y₁).mp (hJc hy₁)
        have hbr : ⁅x₁ + x₂, y₁ + y₂⁆ = ⁅x₂, y₂⁆ := by
          rw [add_lie, lie_add, lie_add, hx₁c, hx₁c, hy₁c, zero_add, zero_add, zero_add]
        exact hinter J (LieSubmodule.lie_mem_lie hx hy) (hbr ▸ horth J hy₂)
      intro x hx; rw [LieModule.mem_maxTrivSubmodule]; intro z
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ :=
        (I.toSubmodule.restrictScalars ℝ).exists_add_mem_mem_orthogonal z
      have hbr : ⁅z₁ + z₂, x⁆ = ⁅z₂, x⁆ := by rw [add_lie, hIab z₁ hz₁ x hx, zero_add]
      exact hinter I (I.lie_mem hx) (by
        rw [hbr, ← lie_skew]; exact (I.toSubmodule.restrictScalars ℝ)ᗮ.neg_mem (horth I hz₂))
  refine ⟨hfinC, (PaperLib.LieAlgebra.isReductive_iff_radical_le_center ℂ L).mpr ?_⟩
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff ℂ (LieAlgebra.radical ℂ L)).mp
    (LieAlgebra.radicalIsSolvable ℂ L)
  exact hsolv k _ ((LieIdeal.derivedSeries_eq_bot_iff _ _).mp hk)

private theorem eq_zero_of_sum_sum_sq {ι : Type*} [Fintype ι] {g : ι → ι → ℝ}
    (h : ∑ i, ∑ j, g i j ^ 2 = 0) (i j : ι) : g i j = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 j (Finset.mem_univ j))

section ComplexScalarTower

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem isScalarTower_realHolomorphicFields :
    IsScalarTower ℝ ℂ
      (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) where
  smul_assoc r z V := by
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    have hsmul (w : ℂ) (W : realHolomorphicFields J) :
        ((w • W : realHolomorphicFields J) :
          Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) =
          w.re • W.1 + w.im • applyField J W.1 :=
      coe_realHolomorphicFieldsModuleComplex_smul J
        SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold w W
    apply Subtype.ext; rw [hsmul (r • z) V]
    change (r • z).re • V.1 + (r • z).im • applyField J V.1 = r • (z • V).1
    rw [hsmul z V, smul_add, smul_smul, smul_smul, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, smul_eq_mul]

private theorem coe_I_smul_realHolomorphicFields
    (W : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    ((Complex.I • W :
        realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
      Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) =
      applyField (SmoothAlmostComplexStructure.ofComplexManifold E M) W.1 := by
  have h := coe_realHolomorphicFieldsModuleComplex_smul
    (SmoothAlmostComplexStructure.ofComplexManifold E M)
    SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold Complex.I W
  rwa [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add] at h

end ComplexScalarTower

section IntegralHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem int_of_cont {f : M → ℝ} (hf : Continuous f) :
    Integrable f (riemannianVolume 𝓘(ℝ, E) M) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem eq_zero_of_int_nonneg {f : M → ℝ} (hfc : Continuous f)
    (hnn : ∀ x, 0 ≤ f x) (hint : ∫ x, f x ∂riemannianVolume 𝓘(ℝ, E) M = 0) (x : M) : f x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg hnn (int_of_cont hfc)).mp hint
  exact congrFun ((hfc.ae_eq_iff_eq _ continuous_zero).mp hae) x

end IntegralHelpers

section RealKahler

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

private theorem cmdiff_inner {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ ⟪A y, B y⟫_ℝ) :=
  ContMDiff.inner_bundle (IB := 𝓘(ℝ, E)) (F := E)
    (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) (b := id) hA hB

private theorem cmdiff_norm_sq {A : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hA : CMDiff ∞ (T% A)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ ‖A y‖ ^ 2) := by
  have h : (fun y ↦ ‖A y‖ ^ 2) = fun y ↦ ⟪A y, A y⟫_ℝ :=
    funext fun y ↦ (real_inner_self_eq_norm_sq (A y)).symm
  rw [h]; exact cmdiff_inner hA hA

variable [FiniteDimensional ℝ E]

private theorem isKillingField_mlieBracket {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hA : IsKillingField 𝓘(ℝ, E) A) (hB : IsKillingField 𝓘(ℝ, E) B) :
    IsKillingField 𝓘(ℝ, E) (mlieBracket 𝓘(ℝ, E) A B) where
  contMDiff := contMDiff_mlieBracket hA.contMDiff hB.contMDiff
  mvfderiv_inner Y Z hY hZ x := by
    let _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 3) M :=
      IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
    have hAY := contMDiff_mlieBracket hA.contMDiff hY
    have hAZ := contMDiff_mlieBracket hA.contMDiff hZ
    have hBY := contMDiff_mlieBracket hB.contMDiff hY
    have hBZ := contMDiff_mlieBracket hB.contMDiff hZ
    have hcomm := mvfderiv_mlieBracket (I := 𝓘(ℝ, E)) (n := ∞) (x := x)
      (cmdiff_inner hY hZ).contMDiffAt (by simp) (hA.contMDiff.mdifferentiableAt (by simp))
      (hB.contMDiff.mdifferentiableAt (by simp))
    have hBf : (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪Y z, Z z⟫_ℝ) y (B y)) =
        fun y ↦ ⟪mlieBracket 𝓘(ℝ, E) B Y y, Z y⟫_ℝ + ⟪Y y, mlieBracket 𝓘(ℝ, E) B Z y⟫_ℝ :=
      funext fun y ↦ hB.mvfderiv_inner hY hZ y
    have hAf : (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪Y z, Z z⟫_ℝ) y (A y)) =
        fun y ↦ ⟪mlieBracket 𝓘(ℝ, E) A Y y, Z y⟫_ℝ + ⟪Y y, mlieBracket 𝓘(ℝ, E) A Z y⟫_ℝ :=
      funext fun y ↦ hA.mvfderiv_inner hY hZ y
    rw [hcomm, hBf, hAf,
      mvfderiv_fun_add ((cmdiff_inner hBY hZ).mdifferentiableAt (by simp))
        ((cmdiff_inner hY hBZ).mdifferentiableAt (by simp)),
      mvfderiv_fun_add ((cmdiff_inner hAY hZ).mdifferentiableAt (by simp))
        ((cmdiff_inner hY hAZ).mdifferentiableAt (by simp)),
      add_apply, add_apply,
      hA.mvfderiv_inner hBY hZ x, hA.mvfderiv_inner hY hBZ x,
      hB.mvfderiv_inner hAY hZ x, hB.mvfderiv_inner hY hAZ x,
      leibniz_identity_mlieBracket_apply (hA.contMDiff.contMDiffAt.of_le (by simp))
        (hB.contMDiff.contMDiffAt.of_le (by simp)) (hY.contMDiffAt.of_le (by simp)),
      leibniz_identity_mlieBracket_apply (hA.contMDiff.contMDiffAt.of_le (by simp))
        (hB.contMDiff.contMDiffAt.of_le (by simp)) (hZ.contMDiffAt.of_le (by simp)),
      inner_add_left, inner_add_right]
    ring

private theorem divergence_eq_zero_of_isKillingField [T2Space M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hK : IsKillingField 𝓘(ℝ, E) X) (x : M) :
    divergence 𝓘(ℝ, E) X x = 0 := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hself := ((hLC.isMetricCompatible.isKillingField_iff_inner_self hLC.torsion).mp hK).2 x
  rw [divergence_eq_sum_inner 𝓘(ℝ, E) X x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x))]
  exact Finset.sum_eq_zero fun i _ ↦ hself _

private theorem eq_zero_of_isKillingField_of_apply_eq_zero_of_cov_eq_zero
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {X : Π x : M, TangentSpace 𝓘(ℝ, E) x} (hK : IsKillingField 𝓘(ℝ, E) X) {p : M}
    (hXp : X p = 0) (hcovp : leviCivitaConnection 𝓘(ℝ, E) M X p = 0) (q : M) : X q = 0 := by
  obtain ⟨v, hvq⟩ := surjective_riemannianExp_of_compactSpace (I := 𝓘(ℝ, E)) p q
  let γ : ℝ → M := maximalGeodesic 𝓘(ℝ, E) M p v
  have hγ := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := 𝓘(ℝ, E)) p v
  have hγ0 : γ 0 = p := maximalGeodesic_zero p v
  have hX0 : X (γ 0) = 0 := by rw [hγ0, hXp]
  have hD0 : alongCurveWithin (leviCivitaConnection 𝓘(ℝ, E) M) γ (fun t ↦ X (γ t)) univ 0 = 0 := by
    rw [alongCurveWithin_pullback_curveVelocityWithin (leviCivitaConnection 𝓘(ℝ, E) M) γ X
      uniqueDiffWithinAt_univ (hγ.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
      (hK.contMDiff.mdifferentiable (by simp) (γ 0))]
    have hcov0 : leviCivitaConnection 𝓘(ℝ, E) M X (γ 0) = 0 := by rw [hγ0, hcovp]
    rw [hcov0, zero_apply]
  have hX1 :=
    (hK.isJacobiFieldOn hγ.isGeodesicCurveOn).eq_zero_of_eq_zero_of_alongCurveWithin_eq_zero
      isPreconnected_univ (mem_univ 0) hX0 hD0 (mem_univ 1)
  rwa [(riemannianExp_def p v).symm.trans hvq] at hX1

private def kahlerFiberIsometry {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) (x : M) :
    TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x where
  toLinearEquiv :=
    { toFun := fun v ↦ J x v
      map_add' := (J.toEndomorphism x).map_add
      map_smul' := (J.toEndomorphism x).map_smul
      invFun := fun v ↦ -(J x v)
      left_inv := fun v ↦ by simp only [J.apply_apply, _root_.neg_neg]
      right_inv := fun v ↦ by
        change J.toEndomorphism x (-(J.toEndomorphism x v)) = v
        rw [map_neg]; simp only [J.apply_apply, _root_.neg_neg] }
  norm_map' := hJ.isRiemannianHermitian.norm_apply x

private theorem leviCivita_apply_J {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) {W : Π y : M, TangentSpace 𝓘(ℝ, E) y} {x : M}
    (hW : MDiffAt (T% W) x) (v : TangentSpace 𝓘(ℝ, E) x) :
    leviCivitaConnection 𝓘(ℝ, E) M (fun y ↦ J y (W y)) x v =
      J x (leviCivitaConnection 𝓘(ℝ, E) M W x v) := by
  have h0 : (leviCivitaConnection 𝓘(ℝ, E) M).hom (leviCivitaConnection 𝓘(ℝ, E) M)
      (fun y ↦ J.toEndomorphism y) x v (W x) = 0 := by rw [hJ.leviCivita_hom_eq_zero]
  rw [(leviCivitaConnection 𝓘(ℝ, E) M).hom_apply (leviCivitaConnection 𝓘(ℝ, E) M)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)) hW v] at h0
  exact sub_eq_zero.mp h0

private theorem isRealHolomorphicField_iff_cov_comm [T2Space M]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : J.IsKahlerStructure)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) :
    IsRealHolomorphicField J X ↔
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        leviCivitaConnection 𝓘(ℝ, E) M X x (J x v) =
          J x (leviCivitaConnection 𝓘(ℝ, E) M X x v) := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hbr (Y : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯) (x : M) :
      (mlieBracket 𝓘(ℝ, E) X (applyField J Y) x = J x (mlieBracket 𝓘(ℝ, E) X Y x)) ↔
        leviCivitaConnection 𝓘(ℝ, E) M X x (J x (Y x)) =
          J x (leviCivitaConnection 𝓘(ℝ, E) M X x (Y x)) := by
    have hX : MDiffAt (T% ⇑X) x := X.contMDiff.mdifferentiableAt (by simp)
    have hY : MDiffAt (T% ⇑Y) x := Y.contMDiff.mdifferentiableAt (by simp)
    have hJY : MDiffAt (T% ⇑(applyField J Y)) x :=
      (applyField J Y).contMDiff.mdifferentiableAt (by simp)
    have hpar : leviCivitaConnection 𝓘(ℝ, E) M (applyField J Y) x (X x) =
        J x (leviCivitaConnection 𝓘(ℝ, E) M Y x (X x)) := by
      rw [coe_applyField]; exact leviCivita_apply_J hJ hY (X x)
    rw [((leviCivitaConnection 𝓘(ℝ, E) M).torsion_eq_zero_iff.mp hLC.torsion hX hJY).symm,
      ((leviCivitaConnection 𝓘(ℝ, E) M).torsion_eq_zero_iff.mp hLC.torsion hX hY).symm,
      hpar, applyField_apply]
    change (J x _ - _ = J.toEndomorphism x (_ - _)) ↔ _
    rw [map_sub]; exact sub_right_inj
  rw [isRealHolomorphicField_iff J]
  refine ⟨fun h x v ↦ ?_, fun h Y x ↦ (hbr Y x).mpr (h x (Y x))⟩
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  exact (hbr ⟨Y, hY⟩ x).mp (h ⟨Y, hY⟩ x)

private theorem sum_apply_J_eq_sum {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ) :
    ∑ i, B (J x (b i)) (J x (b i)) = ∑ i, B (b i) (b i) := by
  let bJ := b.map (kahlerFiberIsometry hJ x)
  change ∑ i, B (bJ i) (bJ i) = ∑ i, B (b i) (b i)
  rw [← TauCeti.bilinFormTrace_eq_sum B bJ, ← TauCeti.bilinFormTrace_eq_sum B b]

private theorem sum_inner_J_curvatureTensor_eq_neg_two_ricci [T2Space M]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : J.IsKahlerStructure) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (u w : TangentSpace 𝓘(ℝ, E) x) :
    ∑ i, ⟪J x ((leviCivitaConnection 𝓘(ℝ, E) M).curvatureTensor x (J x (b i)) (b i) u), w⟫_ℝ =
      -2 * (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u w := by
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  let bJ := b.map (kahlerFiberIsometry hJ x)
  have hterm (i : ι) : ⟪J x (cov.curvatureTensor x (J x (b i)) (b i) u), w⟫_ℝ =
      -⟪b i, cov.curvatureTensor x (b i) u w⟫_ℝ - ⟪bJ i, cov.curvatureTensor x (bJ i) u w⟫_ℝ := by
    have hbi := eq_neg_of_add_eq_zero_left (by
      simpa [add_assoc] using cov.curvatureTensor_cyclic_eq_zero hLC.torsion x (J x (b i)) (b i) u)
    have h1 : J x (cov.curvatureTensor x (b i) u (J x (b i))) =
        -cov.curvatureTensor x (b i) u (b i) := by
      rw [hJ.curvatureTensor_apply_right, J.apply_apply]
    have h2 : J x (cov.curvatureTensor x u (J x (b i)) (b i)) =
        -cov.curvatureTensor x (J x (b i)) u (J x (b i)) := by
      rw [← hJ.curvatureTensor_apply_right]
      simpa using congrArg (fun T ↦ T (J x (b i))) (cov.curvatureTensor_antisymm x u (J x (b i)))
    have hJs : J x (cov.curvatureTensor x (J x (b i)) (b i) u) =
        cov.curvatureTensor x (b i) u (b i) + cov.curvatureTensor x (J x (b i)) u (J x (b i)) := by
      rw [hbi]; change J.toEndomorphism x (-(_ + _)) = _
      rw [map_neg, map_add]; change -(J x _ + J x _) = _; rw [h1, h2]; abel
    rw [hJs, inner_add_left,
      hLC.isMetricCompatible.inner_curvatureTensor_eq_neg x (b i) u (b i) w,
      hLC.isMetricCompatible.inner_curvatureTensor_eq_neg x (J x (b i)) u (J x (b i)) w]
    change -⟪b i, cov.curvatureTensor x (b i) u w⟫_ℝ +
      -⟪bJ i, cov.curvatureTensor x (bJ i) u w⟫_ℝ = _; ring
  change ∑ i, ⟪J x (cov.curvatureTensor x (J x (b i)) (b i) u), w⟫_ℝ = -2 * cov.ricciTensor x u w
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← cov.ricciTensor_eq_sum_inner x b u w,
    ← cov.ricciTensor_eq_sum_inner x bJ u w]; ring

private theorem sum_inner_secondCovariantDerivative_of_hol [T2Space M]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : J.IsKahlerStructure)
    {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiff ∞ (T% X))
    (hXhol : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      leviCivitaConnection 𝓘(ℝ, E) M X y (J y w) = J y (leviCivitaConnection 𝓘(ℝ, E) M X y w))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    ∑ i, ⟪(leviCivitaConnection 𝓘(ℝ, E) M).secondCovariantDerivative
        (leviCivitaConnection 𝓘(ℝ, E) M) X x (b i) (b i), w⟫_ℝ =
      -(leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x (X x) w := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have ht : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).mpr hLC.torsion
  have h2J (u v : TangentSpace 𝓘(ℝ, E) x) :
      cov.secondCovariantDerivative cov X x u (J x v) =
        J x (cov.secondCovariantDerivative cov X x u v) := by
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
    have hJV : CMDiff ∞ (T% (fun y ↦ J y (V y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hV
    have hcV : CMDiff ∞ (T% (fun y ↦ cov X y (V y))) := cov.contMDiff_apply hV (by simpa using hX)
    have hfun : (fun y ↦ cov X y (J y (V y))) = fun y ↦ J y (cov X y (V y)) :=
      funext fun y ↦ hXhol y (V y)
    rw [cov.secondCovariantDerivative_apply cov hX x hJV u,
      cov.secondCovariantDerivative_apply cov hX x hV u, hfun,
      leviCivita_apply_J hJ (hcV.mdifferentiableAt (by simp)) u,
      leviCivita_apply_J hJ (hV.mdifferentiableAt (by simp)) u, hXhol x (cov V x u)]
    exact ((J.toEndomorphism x).map_sub _ _).symm
  have hpt (i : ι) :
      ⟪cov.secondCovariantDerivative cov X x (J x (b i)) (J x (b i)), w⟫_ℝ +
        ⟪cov.secondCovariantDerivative cov X x (b i) (b i), w⟫_ℝ =
      ⟪J x (cov.curvatureTensor x (J x (b i)) (b i) (X x)), w⟫_ℝ := by
    have hJR := congrArg (J x)
      (cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hX x (J x (b i)) (b i))
    change J.toEndomorphism x (_ - _) = _ at hJR
    rw [map_sub] at hJR
    change J x _ - J x _ = _ at hJR
    rw [← h2J (J x (b i)) (b i), h2J (b i) (b i), J.apply_apply, sub_neg_eq_add] at hJR
    rw [← inner_add_left, hJR]
  let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪cov.secondCovariantDerivative cov X x u v, w⟫_ℝ
          map_add' := fun _ _ ↦ by simp [inner_add_left]
          map_smul' := fun _ _ ↦ by simp [inner_smul_left] }
      map_add' := fun _ _ ↦ by ext v; simp [inner_add_left]
      map_smul' := fun _ _ ↦ by ext v; simp [inner_smul_left] }
  have htr : ∑ i, ⟪cov.secondCovariantDerivative cov X x (J x (b i)) (J x (b i)), w⟫_ℝ =
      ∑ i, ⟪cov.secondCovariantDerivative cov X x (b i) (b i), w⟫_ℝ := sum_apply_J_eq_sum hJ x b B
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, htr,
    sum_inner_J_curvatureTensor_eq_neg_two_ricci hJ x b] at hsum
  linarith

private theorem half_laplaceBeltrami_norm_sq_of_hol [T2Space M]
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (hJ : J.IsKahlerStructure)
    {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiff ∞ (T% X))
    (hXhol : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      leviCivitaConnection 𝓘(ℝ, E) M X y (J y w) = J y (leviCivitaConnection 𝓘(ℝ, E) M X y w))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ ‖X y‖ ^ 2) x =
      (∑ i, ‖leviCivitaConnection 𝓘(ℝ, E) M X x (b i)‖ ^ 2) -
        (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x (X x) (X x) := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x b]
  simp only [(isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)).hessian_norm_sq hX x,
    real_inner_self_eq_norm_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_inner_secondCovariantDerivative_of_hol hJ hX hXhol x b (X x)]
  ring

private theorem laplaceBeltrami_inner [T2Space M] {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ ⟪A y, B y⟫_ℝ) x =
      (∑ i, ⟪(leviCivitaConnection 𝓘(ℝ, E) M).secondCovariantDerivative
        (leviCivitaConnection 𝓘(ℝ, E) M) A x (b i) (b i), B x⟫_ℝ) +
      2 * (∑ i, ⟪leviCivitaConnection 𝓘(ℝ, E) M A x (b i),
        leviCivitaConnection 𝓘(ℝ, E) M B x (b i)⟫_ℝ) +
      (∑ i, ⟪A x, (leviCivitaConnection 𝓘(ℝ, E) M).secondCovariantDerivative
        (leviCivitaConnection 𝓘(ℝ, E) M) B x (b i) (b i)⟫_ℝ) := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hAB : CMDiff ∞ (T% (A + B)) := hA.add_section hB
  have hfun : (fun y ↦ ⟪A y, B y⟫_ℝ) =
      (1 / 2 : ℝ) • ((fun y ↦ ‖(A + B) y‖ ^ 2) - (fun y ↦ ‖A y‖ ^ 2) - (fun y ↦ ‖B y‖ ^ 2)) := by
    funext y; change ⟪A y, B y⟫_ℝ = (1 / 2 : ℝ) * (‖A y + B y‖ ^ 2 - ‖A y‖ ^ 2 - ‖B y‖ ^ 2)
    rw [norm_add_sq_real]; ring
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ ‖(A + B) y‖ ^ 2) :=
    (cmdiff_norm_sq hAB).of_le (by simp)
  have h2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ ‖A y‖ ^ 2) := (cmdiff_norm_sq hA).of_le (by simp)
  have h3 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ ‖B y‖ ^ 2) := (cmdiff_norm_sq hB).of_le (by simp)
  have h12 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ((fun y ↦ ‖(A + B) y‖ ^ 2) - (fun y ↦ ‖A y‖ ^ 2)) := h1.sub h2
  have h123 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2
      (((fun y ↦ ‖(A + B) y‖ ^ 2) - (fun y ↦ ‖A y‖ ^ 2)) - (fun y ↦ ‖B y‖ ^ 2)) := h12.sub h3
  rw [hfun, laplaceBeltrami_smul 𝓘(ℝ, E) (1 / 2 : ℝ) h123 x,
    laplaceBeltrami_sub 𝓘(ℝ, E) h12 h3 x, laplaceBeltrami_sub 𝓘(ℝ, E) h1 h2 x,
    laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x b, laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x b,
    laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ x b]
  have hmc := isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  simp only [hmc.hessian_norm_sq hAB x, hmc.hessian_norm_sq hA x, hmc.hessian_norm_sq hB x]
  have hterm (i : ι) :
      (2 * ⟪cov.secondCovariantDerivative cov (A + B) x (b i) (b i), (A + B) x⟫_ℝ +
          2 * ⟪cov (A + B) x (b i), cov (A + B) x (b i)⟫_ℝ) -
        (2 * ⟪cov.secondCovariantDerivative cov A x (b i) (b i), A x⟫_ℝ +
          2 * ⟪cov A x (b i), cov A x (b i)⟫_ℝ) -
        (2 * ⟪cov.secondCovariantDerivative cov B x (b i) (b i), B x⟫_ℝ +
          2 * ⟪cov B x (b i), cov B x (b i)⟫_ℝ) =
      2 * (⟪cov.secondCovariantDerivative cov A x (b i) (b i), B x⟫_ℝ +
        2 * ⟪cov A x (b i), cov B x (b i)⟫_ℝ +
        ⟪A x, cov.secondCovariantDerivative cov B x (b i) (b i)⟫_ℝ) := by
    have hadd1 : cov (A + B) x (b i) = cov A x (b i) + cov B x (b i) :=
      congrArg (fun L ↦ L (b i)) (cov.isCovariantDerivativeOnUniv.add
        (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp)) (mem_univ x))
    have hadd2 : cov.secondCovariantDerivative cov (A + B) x (b i) (b i) =
        cov.secondCovariantDerivative cov A x (b i) (b i) +
          cov.secondCovariantDerivative cov B x (b i) (b i) := by
      rw [cov.secondCovariantDerivative_add cov hA hB x]; rfl
    rw [hadd1, hadd2, Pi.add_apply, inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (cov B x (b i)) (cov A x (b i)),
      real_inner_comm (cov.secondCovariantDerivative cov B x (b i) (b i)) (A x)]
    ring
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  dsimp only [cov] at hterm
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem laplaceBeltrami_divergence_eq_of_hol [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) {lam : ℝ}
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ)
    {X : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hX : CMDiff ∞ (T% X))
    (hXhol : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      leviCivitaConnection 𝓘(ℝ, E) M X y (J y w) = J y (leviCivitaConnection 𝓘(ℝ, E) M X y w)) :
    ∀ x : M, laplaceBeltrami 𝓘(ℝ, E) (divergence 𝓘(ℝ, E) X) x =
      -(2 * lam) * divergence 𝓘(ℝ, E) X x := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hdivX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (divergence 𝓘(ℝ, E) X) :=
    contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hX
  have hlapDivX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (laplaceBeltrami 𝓘(ℝ, E) (divergence 𝓘(ℝ, E) X)) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hdivX
  have hpair (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (x : M) :
      2 * divergence 𝓘(ℝ, E) (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y)) x -
          laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ ⟪mgradient 𝓘(ℝ, E) φ y, X y⟫_ℝ) x =
        mvfderiv 𝓘(ℝ, E) (laplaceBeltrami 𝓘(ℝ, E) φ) x (X x) +
          2 * cov.ricciTensor x (X x) (mgradient 𝓘(ℝ, E) φ x) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    have hG : CMDiff ∞ (T% (mgradient 𝓘(ℝ, E) φ)) := contMDiff_mgradient (n := ∞) hφ
    have hdiv : divergence 𝓘(ℝ, E) (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y)) x =
        mvfderiv 𝓘(ℝ, E) (laplaceBeltrami 𝓘(ℝ, E) φ) x (X x) +
          cov.ricciTensor x (X x) (mgradient 𝓘(ℝ, E) φ x) +
          ∑ i, ⟪cov (mgradient 𝓘(ℝ, E) φ) x (b i), cov X x (b i)⟫_ℝ := by
      rw [divergence_eq_sum_inner 𝓘(ℝ, E) _ x b]
      have hpt (i : _) : ⟪cov (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y)) x (b i), b i⟫_ℝ =
          ⟪cov.secondCovariantDerivative cov (mgradient 𝓘(ℝ, E) φ) x (b i) (b i), X x⟫_ℝ +
            ⟪cov (mgradient 𝓘(ℝ, E) φ) x (b i), cov X x (b i)⟫_ℝ := by
        rw [eq_add_of_sub_eq (cov.secondCovariantDerivative_apply cov hG x hX (b i)).symm,
          inner_add_left, inner_secondCovariantDerivative_mgradient_comm hφ x (b i) (X x) (b i)]
        congr 1
        simpa only [hessian_def, real_inner_comm (cov X x (b i))] using
          hessian_symm x (hφ.of_le (by simp)).contMDiffAt (cov X x (b i)) (b i)
      change ∑ i, ⟪cov (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y)) x (b i), b i⟫_ℝ = _
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, sum_inner_secondCovariantDerivative_mgradient_self hφ x b (X x)]
    have hlap := laplaceBeltrami_inner hG hX x b
    rw [sum_inner_secondCovariantDerivative_mgradient_self hφ x b (X x)] at hlap
    have hXs : ∑ i, ⟪mgradient 𝓘(ℝ, E) φ x, cov.secondCovariantDerivative cov X x (b i) (b i)⟫_ℝ =
        -cov.ricciTensor x (X x) (mgradient 𝓘(ℝ, E) φ x) := by
      rw [← sum_inner_secondCovariantDerivative_of_hol hJ hX hXhol x b (mgradient 𝓘(ℝ, E) φ x)]
      exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    rw [hXs] at hlap; linarith
  let φ : M → ℝ := fun y ↦ laplaceBeltrami 𝓘(ℝ, E) (divergence 𝓘(ℝ, E) X) y +
    2 * lam * divergence 𝓘(ℝ, E) X y
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ := hlapDivX.add (contMDiff_const.mul hdivX)
  have hG : CMDiff ∞ (T% (mgradient 𝓘(ℝ, E) φ)) := contMDiff_mgradient hφ
  have hW : CMDiff ∞ (T% (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y))) :=
    cov.contMDiff_apply hX (by simpa using hG)
  have hψ := cmdiff_inner hG hX
  have hΔφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (laplaceBeltrami 𝓘(ℝ, E) φ) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hφ
  have hdivW_c := (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hW.of_le (by simp))).continuous
  have hlapψ_c := (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hψ.of_le (by simp))).continuous
  have hLHS0 : ∫ x, (2 * divergence 𝓘(ℝ, E) (fun y ↦ cov (mgradient 𝓘(ℝ, E) φ) y (X y)) x -
      laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ ⟪mgradient 𝓘(ℝ, E) φ y, X y⟫_ℝ) x)
        ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [integral_sub ((int_of_cont hdivW_c).const_mul 2) (int_of_cont hlapψ_c), integral_const_mul,
      integral_divergence_eq_zero (hW.of_le (by simp))
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)),
      integral_laplaceBeltrami_eq_zero (hψ.of_le (by simp)) (HasCompactSupport.of_compactSpace _)]
    ring
  have ht1 : Integrable (fun x ↦ mvfderiv 𝓘(ℝ, E) (laplaceBeltrami 𝓘(ℝ, E) φ) x (X x))
      (riemannianVolume 𝓘(ℝ, E) M) := by
    simpa only [inner_mgradient] using
      int_of_cont (cmdiff_inner (contMDiff_mgradient hΔφ) hX).continuous
  have ht2 : Integrable (fun x ↦ 2 * lam * mvfderiv 𝓘(ℝ, E) φ x (X x))
      (riemannianVolume 𝓘(ℝ, E) M) := by
    simpa only [inner_mgradient] using (int_of_cont hψ.continuous).const_mul (2 * lam)
  have hRHS0 : ∫ x, (mvfderiv 𝓘(ℝ, E) (laplaceBeltrami 𝓘(ℝ, E) φ) x (X x) +
      2 * lam * mvfderiv 𝓘(ℝ, E) φ x (X x)) ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [← hLHS0]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hpt := hpair φ hφ x
    rw [hRic x (X x) (mgradient 𝓘(ℝ, E) φ x), inner_mgradient_right] at hpt; linarith
  rw [integral_add ht1 ht2, integral_const_mul] at hRHS0
  have hibp1 := integral_mul_divergence (hΔφ.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
    (hX.of_le (by simp))
  have hibp1' := integral_mul_laplaceBeltrami_right_eq_left (hφ.of_le (by simp))
    (HasCompactSupport.of_compactSpace _) (hdivX.of_le (by simp))
  have hibp2 := integral_mul_divergence (hφ.of_le (by simp)) (HasCompactSupport.of_compactSpace _)
    (hX.of_le (by simp))
  have hsq0 : ∫ x, φ x ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    have hmul : (fun x ↦ φ x ^ 2) = fun x ↦ φ x * laplaceBeltrami 𝓘(ℝ, E) (divergence 𝓘(ℝ, E) X) x +
        (2 * lam) * (φ x * divergence 𝓘(ℝ, E) X x) := funext fun x ↦ by dsimp only [φ]; ring
    have hI1 : Integrable (fun x ↦ φ x * laplaceBeltrami 𝓘(ℝ, E) (divergence 𝓘(ℝ, E) X) x)
        (riemannianVolume 𝓘(ℝ, E) M) := int_of_cont (hφ.continuous.mul hlapDivX.continuous)
    have hI2 : Integrable (fun x ↦ φ x * divergence 𝓘(ℝ, E) X x)
        (riemannianVolume 𝓘(ℝ, E) M) := int_of_cont (hφ.continuous.mul hdivX.continuous)
    rw [hmul, integral_add hI1 (hI2.const_mul _), integral_const_mul, hibp1', hibp1, hibp2]
    linear_combination -hRHS0
  intro x
  have hφx : φ x = 0 := sq_eq_zero_iff.mp (eq_zero_of_int_nonneg (hφ.continuous.pow 2)
    (fun y ↦ sq_nonneg _) hsq0 x)
  dsimp only [φ] at hφx; linarith

private theorem isKillingPotential_of_laplaceBeltrami_eq [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) {lam : ℝ}
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (heig : ∀ x : M, laplaceBeltrami 𝓘(ℝ, E) f x = -(2 * lam) * f x) :
    J.IsKillingPotential f := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have ht : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).mpr hLC.torsion
  let G := mgradient 𝓘(ℝ, E) f
  let V : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (cov G y (J y (G y)))
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := f.contMDiff
  have hG : CMDiff ∞ (T% G) := contMDiff_mgradient hf
  have hJG : CMDiff ∞ (T% (fun y ↦ J y (G y))) := J.toEndomorphism.contMDiff.clm_bundle_apply hG
  have hZ : CMDiff ∞ (T% (fun y ↦ cov G y (J y (G y)))) :=
    cov.contMDiff_apply hJG (by simpa using hG)
  have hV : CMDiff ∞ (T% V) := J.toEndomorphism.contMDiff.clm_bundle_apply hZ
  have hnormG := cmdiff_norm_sq hG
  let Q : M → ℝ := fun y ↦
    laplaceBeltrami 𝓘(ℝ, E) (fun z ↦ ‖G z‖ ^ 2) y + 2 * divergence 𝓘(ℝ, E) V y
  have hQ_eq (x : M) : Q x = ∑ i, ∑ j,
      (hessian 𝓘(ℝ, E) f x (J x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i))
          (J x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) j)) -
        hessian 𝓘(ℝ, E) f x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i)
          (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) j)) ^ 2 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    let bJ := b.map (kahlerFiberIsometry hJ x)
    have hdivV : divergence 𝓘(ℝ, E) V x = cov.ricciTensor x (G x) (G x) -
        ∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) *
          hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) := by
      rw [divergence_eq_sum_inner 𝓘(ℝ, E) V x b]
      have hpt (i : _) : ⟪cov V x (b i), b i⟫_ℝ =
          -⟪cov.secondCovariantDerivative cov G x (b i) (J x (b i)), J x (G x)⟫_ℝ -
            ∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) * hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) := by
        have h3 : cov (fun y ↦ cov G y (J y (G y))) x (b i) =
            cov.secondCovariantDerivative cov G x (b i) (J x (G x)) +
              cov G x (J x (cov G x (b i))) := by
          rw [← leviCivita_apply_J hJ (hG.mdifferentiableAt (by simp)) (b i)]
          exact eq_add_of_sub_eq (cov.secondCovariantDerivative_apply cov hG x hJG (b i)).symm
        rw [leviCivita_apply_J hJ (hZ.mdifferentiableAt (by simp)) (b i), h3]
        change ⟪(J.toEndomorphism x) (_ + _), b i⟫_ℝ = _
        rw [(J.toEndomorphism x).map_add, inner_add_left]
        change ⟪J x _, b i⟫_ℝ + ⟪J x _, b i⟫_ℝ = _
        have hA : ⟪J x (cov.secondCovariantDerivative cov G x (b i) (J x (G x))), b i⟫_ℝ =
            -⟪cov.secondCovariantDerivative cov G x (b i) (J x (b i)), J x (G x)⟫_ℝ := by
          rw [hJ.isRiemannianHermitian.inner_apply_left,
            inner_secondCovariantDerivative_mgradient_comm hf x (b i) (J x (G x)) (J x (b i))]
        have hB : ⟪J x (cov G x (J x (cov G x (b i)))), b i⟫_ℝ =
            -∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) *
              hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) := by
          rw [hJ.isRiemannianHermitian.inner_apply_left]
          have hsym := hessian_symm x (hf.of_le (by simp)).contMDiffAt
            (J x (cov G x (b i))) (J x (b i))
          simp only [hessian_def] at hsym; rw [hsym]
          change -⟪cov G x (J x (b i)), J x (cov G x (b i))⟫_ℝ = _
          rw [← bJ.sum_inner_mul_inner]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ⟪cov G x (J x (b i)), J x (b j)⟫_ℝ * ⟪J x (b j), J x (cov G x (b i))⟫_ℝ = _
          rw [hJ.isRiemannianHermitian.inner_apply, real_inner_comm (cov G x (b i)) (b j),
            hessian_def, hessian_def, mul_comm]
        rw [hA, hB]; ring
      let T : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
        { toFun := fun u ↦
            { toFun := fun v ↦ ⟪cov.secondCovariantDerivative cov G x u (J x v), J x (G x)⟫_ℝ
              map_add' := fun v₁ v₂ ↦ by
                change ⟪cov.secondCovariantDerivative cov G x u (J.toEndomorphism x (v₁ + v₂)),
                  J x (G x)⟫_ℝ = _; rw [map_add, map_add, inner_add_left]
              map_smul' := fun c v ↦ by
                change ⟪cov.secondCovariantDerivative cov G x u (J.toEndomorphism x (c • v)),
                  J x (G x)⟫_ℝ = _; rw [map_smul, map_smul, inner_smul_left]; rfl }
          map_add' := fun _ _ ↦ by ext v; simp [inner_add_left]
          map_smul' := fun _ _ ↦ by ext v; simp [inner_smul_left] }
      have htr : ∑ i, ⟪cov.secondCovariantDerivative cov G x (b i) (J x (b i)), J x (G x)⟫_ℝ =
          -∑ i, ⟪cov.secondCovariantDerivative cov G x (J x (b i)) (b i), J x (G x)⟫_ℝ := by
        have h := (sum_apply_J_eq_sum hJ x b T).symm
        dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h
        rw [h, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪cov.secondCovariantDerivative cov G x (J x (b i)) (J x (J x (b i))),
          J x (G x)⟫_ℝ = _
        rw [J.apply_apply, map_neg, inner_neg_left]
      have hdiff : ∑ i, ⟪cov.secondCovariantDerivative cov G x (b i) (J x (b i)) -
          cov.secondCovariantDerivative cov G x (J x (b i)) (b i), J x (G x)⟫_ℝ =
          -2 * cov.ricciTensor x (G x) (G x) := by
        rw [← sum_inner_J_curvatureTensor_eq_neg_two_ricci hJ x b (G x) (G x)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hG x (b i) (J x (b i))]
        have hanti := congrArg (fun S ↦ S (G x)) (cov.curvatureTensor_antisymm x (b i) (J x (b i)))
        simp only [LinearMap.neg_apply] at hanti
        rw [hanti, inner_neg_left, ← hJ.isRiemannianHermitian.inner_apply_left]
      simp_rw [inner_sub_left] at hdiff; rw [Finset.sum_sub_distrib] at hdiff
      change ∑ i, ⟪cov V x (b i), b i⟫_ℝ = _
      simp_rw [hpt]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]; linarith
    have hboch_b := laplaceBeltrami_norm_sq_mgradient hf x b
    have hboch_bJ := laplaceBeltrami_norm_sq_mgradient hf x bJ
    have hsqJ : ∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) ^ 2 =
        ∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) ^ 2 := by
      change ∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (bJ i) (bJ j) ^ 2 = _; linarith
    have hexp : ∑ i, ∑ j, (hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) -
        hessian 𝓘(ℝ, E) f x (b i) (b j)) ^ 2 =
        (∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) ^ 2) +
          (∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) ^ 2) -
          2 * (∑ i, ∑ j, hessian 𝓘(ℝ, E) f x (b i) (b j) *
            hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j))) := by
      have hp (i j : _) : (hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) -
          hessian 𝓘(ℝ, E) f x (b i) (b j)) ^ 2 =
          hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) ^ 2 +
            hessian 𝓘(ℝ, E) f x (b i) (b j) ^ 2 -
            2 * (hessian 𝓘(ℝ, E) f x (b i) (b j) *
              hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j))) := by ring
      simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfunΔ : laplaceBeltrami 𝓘(ℝ, E) f = fun y ↦ (-(2 * lam) : ℝ) • f y :=
      funext fun y ↦ by simpa [smul_eq_mul] using heig y
    have hdΔ : mvfderiv 𝓘(ℝ, E) (laplaceBeltrami 𝓘(ℝ, E) f) x (G x) = -(2 * lam) * ‖G x‖ ^ 2 := by
      rw [hfunΔ, mvfderiv_const_smul (hf.mdifferentiable (by simp) x) (-(2 * lam))]
      simp only [smul_apply, smul_eq_mul, ← inner_mgradient, G, real_inner_self_eq_norm_sq]
    have hricG : cov.ricciTensor x (G x) (G x) = lam * ‖G x‖ ^ 2 := by
      rw [hRic x (G x) (G x), real_inner_self_eq_norm_sq]
    dsimp only [Q]; linarith
  have h1c := (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hnormG.of_le (by simp))).continuous
  have h2c := (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hV.of_le (by simp))).continuous
  have hQc : Continuous Q := h1c.add (continuous_const.mul h2c)
  have hQ_int : ∫ x, Q x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    dsimp only [Q]
    rw [integral_add (int_of_cont h1c) ((int_of_cont h2c).const_mul 2), integral_const_mul,
      integral_laplaceBeltrami_eq_zero (hnormG.of_le (by simp))
        (HasCompactSupport.of_compactSpace _),
      integral_divergence_eq_zero (hV.of_le (by simp))
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))]
    ring
  have hQ0 (x : M) : Q x = 0 := eq_zero_of_int_nonneg hQc
    (fun y ↦ by
      rw [hQ_eq y]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hQ_int x
  refine SmoothAlmostComplexStructure.isKillingPotential_of_hessian_eq hJ fun x u v ↦ ?_
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  have hbasis (i j : _) :
      hessian 𝓘(ℝ, E) f x (J x (b i)) (J x (b j)) = hessian 𝓘(ℝ, E) f x (b i) (b j) :=
    sub_eq_zero.mp (eq_zero_of_sum_sum_sq (by rw [← hQ_eq x, hQ0 x]) i j)
  rw [← b.sum_repr' u, ← b.sum_repr' v]
  have hJl (w : TangentSpace 𝓘(ℝ, E) x) :
      J x (∑ i, ⟪b i, w⟫_ℝ • b i) = ∑ i, ⟪b i, w⟫_ℝ • J x (b i) := by
    change J.toEndomorphism x _ = _; simp only [map_sum, map_smul]
  rw [hJl u, hJl v]
  simp only [hessian_def, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_)
  simpa only [hessian_def] using hbasis j i

private theorem isKillingField_of_hol_of_divergence_eq_zero [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : J.IsKahlerStructure) {Y : Π y : M, TangentSpace 𝓘(ℝ, E) y} (hY : CMDiff ∞ (T% Y))
    (hYhol : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      leviCivitaConnection 𝓘(ℝ, E) M Y y (J y w) = J y (leviCivitaConnection 𝓘(ℝ, E) M Y y w))
    (hdiv0 : ∀ x : M, divergence 𝓘(ℝ, E) Y x = 0) : IsKillingField 𝓘(ℝ, E) Y := by
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have ht : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).mpr hLC.torsion
  have hYY : CMDiff ∞ (T% (fun y ↦ cov Y y (Y y))) := cov.contMDiff_apply hY (by simpa using hY)
  have hnormY := cmdiff_norm_sq hY
  let Q : M → ℝ := fun y ↦ (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, E) (fun z ↦ ‖Y z‖ ^ 2) y +
    divergence 𝓘(ℝ, E) (fun z ↦ cov Y z (Y z)) y
  have hQ_eq (x : M) : Q x = (1 / 2 : ℝ) * ∑ i, ∑ j,
      (⟪cov Y x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i),
          stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) j⟫_ℝ +
        ⟪cov Y x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) j),
          stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i⟫_ℝ) ^ 2 := by
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    let A : (y : M) → TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
      fun y ↦ (innerSL ℝ (E := TangentSpace 𝓘(ℝ, E) y)).comp (cov Y y)
    have hAd : ∀ ⦃σ τ : Π y : M, TangentSpace 𝓘(ℝ, E) y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y ↦ A y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
      have hhom : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov Y y)) univ :=
        (inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff hY.contMDiffOn
      exact mdifferentiableAt_inner
        (((hhom.contMDiffAt univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply hσ) hτ
    have hd_div : ∑ i, ⟪cov.secondCovariantDerivative cov Y x (Y x) (b i), b i⟫_ℝ = 0 := by
      have htr := hLC.isMetricCompatible.mvfderiv_bilinFormTrace hAd b (Y x)
      have htrA : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (A y))) =
          fun _ ↦ (0 : ℝ) := funext fun y ↦ by
        rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) y))]
        have hd := hdiv0 y
        rwa [divergence_eq_sum_inner 𝓘(ℝ, E) Y y
          (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) y))] at hd
      rw [htrA, mvfderiv_const, zero_apply] at htr
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans htr.symm
      obtain ⟨U, hU, hu⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (b i)
      have hUd := hU.mdifferentiable (by simp) x
      rw [← hu, cov.derivBilinearTensor_apply (fun _ _ hσ hτ ↦ hAd hσ hτ) hUd hUd (Y x)]
      have hYU := (cov.contMDiff_apply hU (by simpa using hY)).mdifferentiable (by simp) x
      have hd := hLC.isMetricCompatible.mvfderiv_inner_eq (FiberBundle.extend E (Y x)) hYU hUd
      simp only [FiberBundle.extend_apply_self] at hd
      change _ = mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪cov Y y (U y), U y⟫_ℝ) x (Y x) -
        ⟪cov Y x (cov U x (Y x)), U x⟫_ℝ - ⟪cov Y x (U x), cov U x (Y x)⟫_ℝ
      rw [hd, cov.secondCovariantDerivative_apply cov hY x hU (Y x), inner_sub_left]; ring
    have hdivYY : divergence 𝓘(ℝ, E) (fun y ↦ cov Y y (Y y)) x = cov.ricciTensor x (Y x) (Y x) +
        ∑ i, ∑ j, ⟪cov Y x (b i), b j⟫_ℝ * ⟪cov Y x (b j), b i⟫_ℝ := by
      rw [divergence_eq_sum_inner 𝓘(ℝ, E) _ x b]
      have hpt (i : _) : ⟪cov (fun y ↦ cov Y y (Y y)) x (b i), b i⟫_ℝ =
          ⟪cov.secondCovariantDerivative cov Y x (Y x) (b i), b i⟫_ℝ +
            ⟪b i, cov.curvatureTensor x (b i) (Y x) (Y x)⟫_ℝ +
            ∑ j, ⟪cov Y x (b i), b j⟫_ℝ * ⟪cov Y x (b j), b i⟫_ℝ := by
        have hcovYY := eq_add_of_sub_eq (cov.secondCovariantDerivative_apply cov hY x hY (b i)).symm
        have hswap := eq_add_of_sub_eq
          (cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hY x (b i) (Y x))
        have hexp : ⟪cov Y x (cov Y x (b i)), b i⟫_ℝ =
            ∑ j, ⟪cov Y x (b i), b j⟫_ℝ * ⟪cov Y x (b j), b i⟫_ℝ := by
          conv_lhs => rw [← b.sum_repr' (cov Y x (b i))]
          simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j)]
        rw [hcovYY, hswap, inner_add_left, inner_add_left, real_inner_comm _ (b i), hexp]; ring
      change ∑ i, ⟪cov (fun y ↦ cov Y y (Y y)) x (b i), b i⟫_ℝ = _
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hd_div, zero_add,
        ← cov.ricciTensor_eq_sum_inner x b (Y x) (Y x)]
    have h1 := half_laplaceBeltrami_norm_sq_of_hol hJ hY hYhol x b
    have hnorm (i : _) : ‖cov Y x (b i)‖ ^ 2 = ∑ j, ⟪cov Y x (b i), b j⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b j), sq]
    change (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, E) (fun z ↦ ‖Y z‖ ^ 2) x =
      ∑ i, ‖cov Y x (b i)‖ ^ 2 - cov.ricciTensor x (Y x) (Y x) at h1
    simp_rw [hnorm] at h1
    have hsw : (∑ i, ∑ j, ⟪cov Y x (b j), b i⟫_ℝ ^ 2) = ∑ i, ∑ j, ⟪cov Y x (b i), b j⟫_ℝ ^ 2 :=
      Finset.sum_comm
    have hexp : ∑ i, ∑ j, (⟪cov Y x (b i), b j⟫_ℝ + ⟪cov Y x (b j), b i⟫_ℝ) ^ 2 =
        (∑ i, ∑ j, ⟪cov Y x (b i), b j⟫_ℝ ^ 2) +
          2 * (∑ i, ∑ j, ⟪cov Y x (b i), b j⟫_ℝ * ⟪cov Y x (b j), b i⟫_ℝ) +
          (∑ i, ∑ j, ⟪cov Y x (b j), b i⟫_ℝ ^ 2) := by
      have hp (i j : _) : (⟪cov Y x (b i), b j⟫_ℝ + ⟪cov Y x (b j), b i⟫_ℝ) ^ 2 =
          ⟪cov Y x (b i), b j⟫_ℝ ^ 2 + 2 * (⟪cov Y x (b i), b j⟫_ℝ * ⟪cov Y x (b j), b i⟫_ℝ) +
            ⟪cov Y x (b j), b i⟫_ℝ ^ 2 := by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [Q]; linarith
  have h1c := (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hnormY.of_le (by simp))).continuous
  have h2c := (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
    (hYY.of_le (by simp))).continuous
  have hQc : Continuous Q := (continuous_const.mul h1c).add h2c
  have hQ_int : ∫ x, Q x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    dsimp only [Q]
    rw [integral_add ((int_of_cont h1c).const_mul _) (int_of_cont h2c), integral_const_mul,
      integral_laplaceBeltrami_eq_zero (hnormY.of_le (by simp))
        (HasCompactSupport.of_compactSpace _),
      integral_divergence_eq_zero (hYY.of_le (by simp))
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))]
    ring
  have hQ0 (x : M) : Q x = 0 := eq_zero_of_int_nonneg hQc
    (fun y ↦ by
      rw [hQ_eq y]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hQ_int x
  rw [hLC.isMetricCompatible.isKillingField_iff hLC.torsion]
  refine ⟨hY, fun x u v ↦ ?_⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  have hbasis (i j : _) : ⟪cov Y x (b i), b j⟫_ℝ = -⟪b i, cov Y x (b j)⟫_ℝ := by
    have h0 := eq_zero_of_sum_sum_sq (by linarith [hQ_eq x, hQ0 x]) i j
    rw [real_inner_comm (cov Y x (b j)) (b i)]; linarith
  rw [← b.sum_repr' u, ← b.sum_repr' v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hji : ⟪cov Y x (b j), b i⟫_ℝ = -⟪b j, cov Y x (b i)⟫_ℝ := hbasis j i
  dsimp only [cov] at hji; rw [hji]; ring

end RealKahler

section MatsushimaCases

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [ConnectedSpace M] in
private theorem matsushima_of_ricci_neg
    (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure) {lam : ℝ}
    (hneg : lam < 0)
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ) :
    FiniteDimensional ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
      PaperLib.LieAlgebra.IsReductive ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hsub : Subsingleton (realHolomorphicFields J) :=
    subsingleton_iff_forall_eq 0 |>.mpr fun X ↦ by
    have hXhol := (isRealHolomorphicField_iff_cov_comm hJ X.1).mp
      ((mem_realHolomorphicFields_iff J).mp X.2)
    have hnorm := cmdiff_norm_sq X.1.contMDiff
    have h1c := (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞) (by simp) (by simp)
      (hnorm.of_le (by simp))).continuous
    have hint_nn : 0 ≤ ∫ x, ((1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ ‖X.1 y‖ ^ 2) x +
        lam * ‖X.1 x‖ ^ 2) ∂riemannianVolume 𝓘(ℝ, E) M := integral_nonneg fun x ↦ by
      change (0 : ℝ) ≤ _
      have h := half_laplaceBeltrami_norm_sq_of_hol hJ X.1.contMDiff hXhol x
        (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x))
      rw [hRic x (X.1 x) (X.1 x), real_inner_self_eq_norm_sq] at h
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg ‖leviCivitaConnection 𝓘(ℝ, E) M X.1 x
          (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i)‖]
    rw [integral_add ((int_of_cont h1c).const_mul _) ((int_of_cont hnorm.continuous).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_laplaceBeltrami_eq_zero (hnorm.of_le (by simp))
        (HasCompactSupport.of_compactSpace _),
      mul_zero, zero_add] at hint_nn
    have hsq0 : ∫ x, ‖X.1 x‖ ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
      nlinarith [integral_nonneg (μ := riemannianVolume 𝓘(ℝ, E) M) fun y : M ↦ sq_nonneg ‖X.1 y‖]
    exact Subtype.ext <| ContMDiffSection.ext fun x ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      eq_zero_of_int_nonneg hnorm.continuous (fun y ↦ sq_nonneg _) hsq0 x
  have _ : IsLieAbelian (realHolomorphicFields J) := ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨inferInstance, PaperLib.LieAlgebra.isReductive_of_isLieAbelian ℂ (realHolomorphicFields J)⟩

private theorem matsushima_of_ricci_zero
    (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure)
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = 0 * ⟪u, v⟫_ℝ) :
    FiniteDimensional ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
      PaperLib.LieAlgebra.IsReductive ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have _ : IsScalarTower ℝ ℂ
      (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :=
    isScalarTower_realHolomorphicFields
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hpar (X : realHolomorphicFields J) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      cov X.1 x v = 0 := by
    have hXhol := (isRealHolomorphicField_iff_cov_comm hJ X.1).mp
      ((mem_realHolomorphicFields_iff J).mp X.2)
    have hnorm := cmdiff_norm_sq X.1.contMDiff
    let f : M → ℝ := fun y ↦ (1 / 2 : ℝ) * laplaceBeltrami 𝓘(ℝ, E) (fun z ↦ ‖X.1 z‖ ^ 2) y
    have hf_eq (y : M) : f y = ∑ i,
        ‖cov X.1 y (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) y) i)‖ ^ 2 := by
      have h := half_laplaceBeltrami_norm_sq_of_hol hJ X.1.contMDiff hXhol y
        (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) y))
      rwa [hRic y (X.1 y) (X.1 y), zero_mul, sub_zero] at h
    have hfc : Continuous f := continuous_const.mul (contMDiff_laplaceBeltrami (n := 0) (m := ∞)
      (k := ∞) (by simp) (by simp) (hnorm.of_le (by simp))).continuous
    have hfx := eq_zero_of_int_nonneg hfc
      (fun y ↦ by rw [hf_eq y]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by dsimp only [f]; rw [integral_const_mul,
        integral_laplaceBeltrami_eq_zero (hnorm.of_le (by simp))
          (HasCompactSupport.of_compactSpace _), mul_zero]) x
    rw [hf_eq x] at hfx
    let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
    rw [← b.sum_repr' v, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hbi : cov X.1 x (b i) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hfx i (Finset.mem_univ i)
    rw [map_smul, hbi, smul_zero]
  have _ : IsLieAbelian (realHolomorphicFields J) :=
    ⟨fun X Y ↦ Subtype.ext <| ContMDiffSection.ext fun x ↦ by
      rw [coe_lie_realHolomorphicFields, PaperLib.ContMDiffSection.mlieBracket_apply]
      rw [((leviCivitaConnection 𝓘(ℝ, E) M).torsion_eq_zero_iff.mp hLC.torsion
        (X.1.contMDiff.mdifferentiableAt (by simp))
        (Y.1.contMDiff.mdifferentiableAt (by simp))).symm,
        hpar Y x (X.1 x), hpar X x (Y.1 x), sub_self]; rfl⟩
  let p : M := Classical.arbitrary M
  let ev : realHolomorphicFields J →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p :=
    { toFun := fun X ↦ X.1 p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]; intro X hXp
    have hmf0 (y : M) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun z ↦ ‖X.1 z‖ ^ 2) y = 0 := by
      rw [← mvfderiv_eq_zero_iff]; ext v
      have hfun : (fun z ↦ ‖X.1 z‖ ^ 2) = fun z ↦ ⟪X.1 z, X.1 z⟫_ℝ :=
        funext fun z ↦ (real_inner_self_eq_norm_sq (X.1 z)).symm
      rw [hfun]
      have hXd := X.1.contMDiff.mdifferentiable (by simp) y
      have hd := hLC.isMetricCompatible.mvfderiv_inner_eq (FiberBundle.extend E v) hXd hXd
      simp only [FiberBundle.extend_apply_self] at hd
      rw [hd, hpar X y v, inner_zero_left, inner_zero_right, add_zero]; rfl
    refine Subtype.ext <| ContMDiffSection.ext fun y ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_
    have hc := ((cmdiff_norm_sq X.1.contMDiff).mdifferentiable
      (by simp)).apply_eq_of_mfderiv_eq_zero
      hmf0 y p
    have hXp' : X.1 p = 0 := hXp
    rw [hc, hXp', norm_zero, sq, mul_zero]
  have hfinR : FiniteDimensional ℝ (realHolomorphicFields J) :=
    FiniteDimensional.of_injective ev hev_inj
  exact ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ _,
    PaperLib.LieAlgebra.isReductive_of_isLieAbelian ℂ (realHolomorphicFields J)⟩

omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem matsushima_pos_disj
    (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure) {lam : ℝ}
    (hpos : 0 < lam)
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ)
    (X : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hXK : IsKillingField 𝓘(ℝ, E) X.1)
    (hIXK : IsKillingField 𝓘(ℝ, E) (Complex.I • X).1) : X = 0 := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hXhol := (isRealHolomorphicField_iff_cov_comm hJ X.1).mp
    ((mem_realHolomorphicFields_iff J).mp X.2)
  have hJXK : IsKillingField 𝓘(ℝ, E) (applyField J X.1) := by
    rwa [coe_I_smul_realHolomorphicFields X] at hIXK
  have hXs := ((hLC.isMetricCompatible.isKillingField_iff hLC.torsion).mp hXK).2
  have hJXs := ((hLC.isMetricCompatible.isKillingField_iff hLC.torsion).mp hJXK).2
  have hcov0 (x : M) (u : TangentSpace 𝓘(ℝ, E) x) : cov X.1 x u = 0 := by
    have hJ0 : J x (cov X.1 x u) = 0 := ext_inner_right ℝ fun v ↦ by
      have h4 : J x (cov X.1 x v) = cov (applyField J X.1) x v := by
        rw [coe_applyField]
        exact (leviCivita_apply_J hJ (X.1.contMDiff.mdifferentiableAt (by simp)) v).symm
      have h6 : cov (applyField J X.1) x u = J x (cov X.1 x u) := by
        rw [coe_applyField]
        exact leviCivita_apply_J hJ (X.1.contMDiff.mdifferentiableAt (by simp)) u
      have h5 : ⟪u, cov (applyField J X.1) x v⟫_ℝ = -⟪cov (applyField J X.1) x u, v⟫_ℝ := by
        linarith [hJXs x u v]
      have hneg : ⟪J x (cov X.1 x u), v⟫_ℝ = -⟪J x (cov X.1 x u), v⟫_ℝ := by
        conv_lhs => rw [hJ.isRiemannianHermitian.inner_apply_left, hXs x u (J x v), neg_neg,
          hXhol x v, h4, h5, h6]
      rw [inner_zero_left]; linarith
    have h := congrArg (J x) hJ0
    rw [J.apply_apply] at h; change -cov X.1 x u = (J.toEndomorphism x) 0 at h
    rwa [map_zero, neg_eq_zero] at h
  refine Subtype.ext <| ContMDiffSection.ext fun x ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_
  have hgrad0 : mgradient 𝓘(ℝ, E) (fun z ↦ ‖X.1 z‖ ^ 2) = 0 := funext fun y ↦ by
    rw [Pi.zero_apply, mgradient_eq_zero_iff]; ext v
    have hfun : (fun z ↦ ‖X.1 z‖ ^ 2) = fun z ↦ ⟪X.1 z, X.1 z⟫_ℝ :=
      funext fun z ↦ (real_inner_self_eq_norm_sq (X.1 z)).symm
    rw [hfun]
    have hXd := X.1.contMDiff.mdifferentiable (by simp) y
    have hd := hLC.isMetricCompatible.mvfderiv_inner_eq (FiberBundle.extend E v) hXd hXd
    simp only [FiberBundle.extend_apply_self] at hd
    rw [hd, hcov0 y v, inner_zero_left, inner_zero_right, add_zero]; rfl
  have hboch := half_laplaceBeltrami_norm_sq_of_hol hJ X.1.contMDiff hXhol x
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x))
  rw [laplaceBeltrami_def, hgrad0, divergence_zero, mul_zero, hRic x (X.1 x) (X.1 x),
    real_inner_self_eq_norm_sq, Finset.sum_eq_zero fun i _ ↦ by
      rw [hcov0 x, norm_zero, sq, mul_zero]] at hboch
  exact (mul_eq_zero.mp (by linarith)).resolve_left hpos.ne'

omit [ConnectedSpace M] in
private theorem matsushima_pos_decomp
    (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure) {lam : ℝ}
    (hpos : 0 < lam)
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ)
    (X : realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :
    ∃ K₁ K₂ : (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)),
      IsKillingField 𝓘(ℝ, E) K₁.1 ∧ IsKillingField 𝓘(ℝ, E) K₂.1 ∧ X = K₁ + Complex.I • K₂ := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hhol (W : realHolomorphicFields J) : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      leviCivitaConnection 𝓘(ℝ, E) M W.1 x (J x v) = J x (leviCivitaConnection 𝓘(ℝ, E) M W.1 x v) :=
    (isRealHolomorphicField_iff_cov_comm hJ W.1).mp ((mem_realHolomorphicFields_iff J).mp W.2)
  have hJhol (W : realHolomorphicFields J) : ∀ (y : M) (w : TangentSpace 𝓘(ℝ, E) y),
      leviCivitaConnection 𝓘(ℝ, E) M (applyField J W.1) y (J y w) =
        J y (leviCivitaConnection 𝓘(ℝ, E) M (applyField J W.1) y w) := fun y w ↦ by
    have h' := hhol (Complex.I • W) y w; rwa [coe_I_smul_realHolomorphicFields W] at h'
  have hdivX := contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) X.1.contMDiff
  have hdivJX := contMDiff_divergence (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp)
    (applyField J X.1).contMDiff
  let f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y ↦ -(2 * lam)⁻¹ * divergence 𝓘(ℝ, E) X.1 y, contMDiff_const.mul hdivX⟩
  let h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y ↦ (2 * lam)⁻¹ * divergence 𝓘(ℝ, E) (applyField J X.1) y, contMDiff_const.mul hdivJX⟩
  have h2ne : (2 * lam : ℝ) ≠ 0 := by positivity
  have hf_val (x : M) : f x = -(2 * lam)⁻¹ * divergence 𝓘(ℝ, E) X.1 x := rfl
  have hh_val (x : M) : h x = (2 * lam)⁻¹ * divergence 𝓘(ℝ, E) (applyField J X.1) x := rfl
  have hf_eig (x : M) : laplaceBeltrami 𝓘(ℝ, E) f x = -(2 * lam) * f x := by
    change laplaceBeltrami 𝓘(ℝ, E) ((-(2 * lam)⁻¹) • divergence 𝓘(ℝ, E) X.1) x = _
    rw [laplaceBeltrami_smul 𝓘(ℝ, E) (-(2 * lam)⁻¹) (hdivX.of_le (by simp)) x,
      laplaceBeltrami_divergence_eq_of_hol hJ hRic X.1.contMDiff (hhol X) x, hf_val x]; ring
  have hh_eig (x : M) : laplaceBeltrami 𝓘(ℝ, E) h x = -(2 * lam) * h x := by
    change laplaceBeltrami 𝓘(ℝ, E) ((2 * lam)⁻¹ • divergence 𝓘(ℝ, E) (applyField J X.1)) x = _
    rw [laplaceBeltrami_smul 𝓘(ℝ, E) (2 * lam)⁻¹ (hdivJX.of_le (by simp)) x,
      laplaceBeltrami_divergence_eq_of_hol hJ hRic (applyField J X.1).contMDiff (hJhol X) x,
      hh_val x]; ring
  have hfKP := isKillingPotential_of_laplaceBeltrami_eq hJ hRic f hf_eig
  have hhKP := isKillingPotential_of_laplaceBeltrami_eq hJ hRic h hh_eig
  let K₁ : realHolomorphicFields J :=
    ⟨J.rotatedGradient h, (mem_realHolomorphicFields_iff J).mpr
      (hhKP.isRealHolomorphicField_rotatedGradient hJ)⟩
  let K₂ : realHolomorphicFields J :=
    ⟨-(J.rotatedGradient f), (realHolomorphicFields J).neg_mem
      ((mem_realHolomorphicFields_iff J).mpr (hfKP.isRealHolomorphicField_rotatedGradient hJ))⟩
  have hK₁ : IsKillingField 𝓘(ℝ, E) K₁.1 :=
    (SmoothAlmostComplexStructure.isKillingPotential_iff J h).mp hhKP
  have hK₂ : IsKillingField 𝓘(ℝ, E) K₂.1 := by
    simpa [K₂, neg_one_smul] using
      ((SmoothAlmostComplexStructure.isKillingPotential_iff J f).mp hfKP).const_smul (-1 : ℝ)
  let Y : realHolomorphicFields J := X - K₁ - Complex.I • K₂
  have hJK₂ : (applyField J K₂.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) = mgradient 𝓘(ℝ, E) f :=
    funext fun y ↦ by
      rw [applyField_apply]
      change (J.toEndomorphism y) (-(J.rotatedGradient f y)) = _
      rw [map_neg, SmoothAlmostComplexStructure.rotatedGradient_apply]
      change -(J y (J y _)) = _; rw [J.apply_apply, neg_neg]
  have hY_div0 (x : M) : divergence 𝓘(ℝ, E) Y.1 x = 0 := by
    have hYf : (Y.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) = (X.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) +
        ((-1 : ℝ) • (K₁.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) + (-1 : ℝ) • mgradient 𝓘(ℝ, E) f) :=
      funext fun y ↦ by
        change X.1 y - K₁.1 y - (Complex.I • K₂).1 y = _
        rw [coe_I_smul_realHolomorphicFields K₂, hJK₂]; simp [sub_eq_add_neg, add_assoc]
    have hGf := contMDiff_mgradient (n := ∞) f.contMDiff
    have hnK₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% ((-1 : ℝ) • (K₁.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y))) :=
      (contMDiff_const (I := 𝓘(ℝ, E)) (c := (-1 : ℝ))).smul_section K₁.1.contMDiff
    have hnGf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% ((-1 : ℝ) • mgradient 𝓘(ℝ, E) f)) :=
      (contMDiff_const (I := 𝓘(ℝ, E)) (c := (-1 : ℝ))).smul_section hGf
    rw [hYf, divergence_add 𝓘(ℝ, E) _ _ x (X.1.contMDiff.mdifferentiable (by simp) x)
        ((hnK₁.add_section hnGf).mdifferentiable (by simp) x),
      divergence_add 𝓘(ℝ, E) _ _ x (hnK₁.mdifferentiable (by simp) x)
        (hnGf.mdifferentiable (by simp) x),
      divergence_smul 𝓘(ℝ, E) (-1 : ℝ) _ x (K₁.1.contMDiff.mdifferentiable (by simp) x),
      divergence_smul 𝓘(ℝ, E) (-1 : ℝ) _ x (hGf.mdifferentiable (by simp) x),
      divergence_eq_zero_of_isKillingField hK₁ x, ← laplaceBeltrami_def, hf_eig x, hf_val x]
    field_simp [h2ne]; ring
  have hJY_div0 (x : M) : divergence 𝓘(ℝ, E) (applyField J Y.1) x = 0 := by
    have hJYf : (applyField J Y.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) =
        (applyField J X.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) +
          (mgradient 𝓘(ℝ, E) h + (K₂.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y)) := funext fun y ↦ by
      rw [Pi.add_apply, Pi.add_apply, applyField_apply, applyField_apply]
      change J y (X.1 y - K₁.1 y - (Complex.I • K₂).1 y) = _
      rw [coe_I_smul_realHolomorphicFields K₂, applyField_apply]
      change J.toEndomorphism y (X.1 y - K₁.1 y - J y (K₂.1 y)) = _
      rw [map_sub, map_sub]
      change J y (X.1 y) - J y (J.rotatedGradient h y) - J y (J y (K₂.1 y)) =
        J y (X.1 y) + (mgradient 𝓘(ℝ, E) h y + K₂.1 y)
      rw [SmoothAlmostComplexStructure.rotatedGradient_apply, J.apply_apply, J.apply_apply]; abel
    have hGh := contMDiff_mgradient (n := ∞) h.contMDiff
    rw [hJYf, divergence_add 𝓘(ℝ, E) _ _ x
        ((applyField J X.1).contMDiff.mdifferentiable (by simp) x)
        ((hGh.add_section K₂.1.contMDiff).mdifferentiable (by simp) x),
      divergence_add 𝓘(ℝ, E) _ _ x (hGh.mdifferentiable (by simp) x)
        (K₂.1.contMDiff.mdifferentiable (by simp) x),
      divergence_eq_zero_of_isKillingField hK₂ x, ← laplaceBeltrami_def, hh_eig x, hh_val x]
    field_simp [h2ne]; ring
  have hYK := isKillingField_of_hol_of_divergence_eq_zero hJ Y.1.contMDiff (hhol Y) hY_div0
  have hIYK : IsKillingField 𝓘(ℝ, E) (Complex.I • Y).1 := by
    rw [coe_I_smul_realHolomorphicFields Y]
    exact isKillingField_of_hol_of_divergence_eq_zero hJ
      (applyField J Y.1).contMDiff (hJhol Y) hJY_div0
  have hY0 : Y = 0 := matsushima_pos_disj hJ hpos hRic Y hYK hIYK
  exact ⟨K₁, K₂, hK₁, hK₂, eq_of_sub_eq_zero (by simpa [Y, sub_sub] using hY0)⟩

private theorem matsushima_of_ricci_pos
    (hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure) {lam : ℝ}
    (hpos : 0 < lam)
    (hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ) :
    FiniteDimensional ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
      PaperLib.LieAlgebra.IsReductive ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have _ : IsScalarTower ℝ ℂ
      (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) :=
    isScalarTower_realHolomorphicFields
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let K : Submodule ℝ (realHolomorphicFields J) :=
    { carrier := {X | IsKillingField 𝓘(ℝ, E) X.1}
      zero_mem' := isKillingField_zero
      add_mem' := fun hX hY ↦ hX.add hY
      smul_mem' := fun c _ hX ↦ hX.const_smul c }
  let p : M := Classical.arbitrary M
  let jet : K →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, E) p × (TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)) :=
    { toFun := fun X ↦ (X.1.1 p, (cov X.1.1 p).toLinearMap)
      map_add' := fun X Y ↦ Prod.ext rfl <| LinearMap.ext fun v ↦ congrArg (fun L ↦ L v)
        (cov.isCovariantDerivativeOnUniv.add (X.1.1.contMDiff.mdifferentiableAt (by simp))
          (Y.1.1.contMDiff.mdifferentiableAt (by simp)) (mem_univ p))
      map_smul' := fun c X ↦ Prod.ext rfl <| LinearMap.ext fun v ↦ by
        have hfun : ((c • X).1.1 : Π y : M, TangentSpace 𝓘(ℝ, E) y) = (fun _ : M ↦ c) • X.1.1 := rfl
        have h := cov.covariantDerivative_smul_section_apply (f := fun _ : M ↦ c) (σ := X.1.1)
          ((contMDiff_const (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp))
          (X.1.1.contMDiff.mdifferentiableAt (by simp)) v
        change cov (c • X).1.1 p v = c • cov X.1.1 p v
        rw [hfun]; simpa only [mvfderiv_const, zero_apply, zero_smul, add_zero] using h }
  have hK_fin : FiniteDimensional ℝ K := FiniteDimensional.of_injective jet <| by
    rw [injective_iff_map_eq_zero]; intro X hX0
    exact Subtype.ext <| Subtype.ext <| ContMDiffSection.ext fun q ↦
      eq_zero_of_isKillingField_of_apply_eq_zero_of_cov_eq_zero X.2 (congrArg Prod.fst hX0)
        (ContinuousLinearMap.ext fun v ↦ congrArg (fun f ↦ f v) (congrArg Prod.snd hX0)) q
  let β : realHolomorphicFields J → realHolomorphicFields J → ℝ :=
    fun X Y ↦ ∫ x, ⟪X.1 x, Y.1 x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M
  exact isReductive_of_compactRealForm K hK_fin
    (fun X hX Y hY ↦ by
      change IsKillingField 𝓘(ℝ, E) ⁅X, Y⁆.1
      rw [coe_lie_realHolomorphicFields, PaperLib.ContMDiffSection.coe_mlieBracket]
      exact isKillingField_mlieBracket hX hY)
    (fun X ↦ by
      obtain ⟨K₁, K₂, hK₁, hK₂, hX⟩ := matsushima_pos_decomp hJ hpos hRic X
      exact ⟨K₁, hK₁, K₂, hK₂, hX⟩)
    (fun X hX hIX ↦ matsushima_pos_disj hJ hpos hRic X hX hIX) β
    (fun X₁ X₂ Y ↦ by
      dsimp only [β]
      have h : (fun x ↦ ⟪(X₁ + X₂).1 x, Y.1 x⟫_ℝ) =
          fun x ↦ ⟪X₁.1 x, Y.1 x⟫_ℝ + ⟪X₂.1 x, Y.1 x⟫_ℝ := funext fun x ↦ inner_add_left _ _ _
      rw [h, integral_add (int_of_cont (cmdiff_inner X₁.1.contMDiff Y.1.contMDiff).continuous)
        (int_of_cont (cmdiff_inner X₂.1.contMDiff Y.1.contMDiff).continuous)])
    (fun c X Y ↦ by
      dsimp only [β]
      have h : (fun x ↦ ⟪(c • X).1 x, Y.1 x⟫_ℝ) = fun x ↦ c * ⟪X.1 x, Y.1 x⟫_ℝ :=
        funext fun x ↦ inner_smul_left _ _ c
      rw [h, integral_const_mul])
    (fun X Y ↦ integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _))
    (fun X _ hXne ↦ lt_of_le_of_ne (integral_nonneg fun _ ↦ real_inner_self_nonneg) fun h0 ↦ hXne <|
      Subtype.ext <| ContMDiffSection.ext fun x ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        eq_zero_of_int_nonneg (cmdiff_norm_sq X.1.contMDiff).continuous (fun _ ↦ sq_nonneg _)
          (by simpa only [β, real_inner_self_eq_norm_sq] using h0.symm) x)
    (fun A hA X _ Y _ ↦ by
      dsimp only [β]
      have hpt : ∀ x, ⟪⁅A, X⁆.1 x, Y.1 x⟫_ℝ + ⟪X.1 x, ⁅A, Y⁆.1 x⟫_ℝ =
          mvfderiv 𝓘(ℝ, E) (fun z ↦ ⟪X.1 z, Y.1 z⟫_ℝ) x (A.1 x) := fun x ↦ by
        rw [coe_lie_realHolomorphicFields, coe_lie_realHolomorphicFields,
          PaperLib.ContMDiffSection.mlieBracket_apply, PaperLib.ContMDiffSection.mlieBracket_apply]
        exact (hA.mvfderiv_inner X.1.contMDiff Y.1.contMDiff x).symm
      rw [← integral_add (int_of_cont (cmdiff_inner ⁅A, X⁆.1.contMDiff Y.1.contMDiff).continuous)
        (int_of_cont (cmdiff_inner X.1.contMDiff ⁅A, Y⁆.1.contMDiff).continuous),
        integral_congr_ae (Eventually.of_forall hpt)]
      have hibp := integral_mul_divergence ((cmdiff_inner X.1.contMDiff Y.1.contMDiff).of_le
        (by simp)) (HasCompactSupport.of_compactSpace _) (A.1.contMDiff.of_le (by simp))
      have hdiv0 : (fun x ↦ ⟪X.1 x, Y.1 x⟫_ℝ * divergence 𝓘(ℝ, E) A.1 x) = fun _ ↦ (0 : ℝ) :=
        funext fun x ↦ by rw [divergence_eq_zero_of_isKillingField hA x, mul_zero]
      rw [hdiv0, integral_zero] at hibp; linarith)

end MatsushimaCases


section MainBridge

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- Pure-proof under standard Lean axioms of Matsushima's reductivity theorem
(`PaperLib.Geometry.Complex.matsushima_isReductive_realHolomorphicFields`). -/
theorem matsushima_isReductive_realHolomorphicFields_proof
    [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {lam : ℝ} (hKE : IsKahlerEinstein hσ lam) :
    FiniteDimensional ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) ∧
      PaperLib.LieAlgebra.IsReductive ℂ
        (realHolomorphicFields (SmoothAlmostComplexStructure.ofComplexManifold E M)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hHerm : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsRiemannianHermitian :=
    fun x u v ↦ by
      change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x u v
      simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u _
  have hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
    have hfund : (SmoothAlmostComplexStructure.ofComplexManifold E M).fundamentalTwoForm = σ :=
      SmoothBundleForm.ext_eval₂ fun x u v ↦ by
        rw [hHerm.fundamentalTwoForm_eval₂_eq]
        change hσ.toContMDiffRiemannianMetric.inner x _ v = σ.eval₂ x u v
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
        exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
    rwa [hfund]
  have hRic : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x u v = lam * ⟪u, v⟫_ℝ := fun x u v ↦ by
    rw [← hσ.ricciTensor_eq_leviCivitaConnection]
    exact (isKahlerEinstein_iff_ricciTensor_eq hσ lam).mp hKE x u v
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact matsushima_of_ricci_neg hJ hneg hRic
  · exact matsushima_of_ricci_zero hJ hRic
  · exact matsushima_of_ricci_pos hJ hpos hRic

end MainBridge

end PaperLib.Geometry.Complex
