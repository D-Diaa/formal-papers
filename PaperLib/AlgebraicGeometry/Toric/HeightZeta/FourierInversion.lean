module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanFourier
public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanDecay
import PaperLib.AlgebraicGeometry.Toric.HeightZeta.CoordinateFourier
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Explicit Fourier Transform and Inversion for Toric Anticanonical Weights

For a regular complete fan `Φ` in an integral lattice `i : N →+ V` equipped with a `ℤ`-basis
`b : Module.Basis (Fin m) ℤ N`, this module computes the explicit Fourier transform of the
anticanonical archimedean weight `y ↦ exp (-s * ψ_{-K}(y))` as `toricArchimedeanFourier Φ b s x`
and justifies Fourier inversion on `ℝ^m` via the weighted `L¹` decay bounds from
`PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanDecay`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.fourier_exp_neg_canonicalSupportFunction_eq`: explicit Fourier
  transform
  of `y ↦ exp (-s * ψ_{-K}(y))`.
- `PaperLib.AlgebraicGeometry.Toric.exp_neg_canonicalSupportFunction_eq_integral`: Fourier inversion
  of
  `y ↦ exp (-s * ψ_{-K}(y))`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric MeasureTheory Complex Filter Topology
open scoped BigOperators Real

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma finite_maximalCone (Φ : Fan i) :
    Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} :=
  Finite.of_injective (fun σ ↦ (⟨σ.1, (Φ.isMaximalCone_iff.mp σ.2).1⟩ : Φ.cones))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Φ.cones ↦ x.1) h)

private lemma equivFun_sum_smul_eq (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (w : Fin m → ℝ) :
    (Φ.lattice.isBaseChange.basis b).equivFun (∑ k : Fin m, w k • i (b k)) = w := by
  have hsymm : (Φ.lattice.isBaseChange.basis b).equivFun.symm w = ∑ k : Fin m, w k • i (b k) := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Φ.lattice.isBaseChange.basis_apply b k, AddMonoidHom.coe_toIntLinearMap]
  rw [← hsymm, LinearEquiv.apply_symm_apply]

private noncomputable def maxConeRayEquiv {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    Fin m ≃ {ρ : Φ.Ray // ρ.toCone.1 ≤ σ} := by
  have hcard := isMaximalCone_card_rays hreg b hσ
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  exact (Fintype.equivFinOfCardEq hcard).symm

private noncomputable def matrixLinearEquivOfAbsDetOne {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hdet : |A.det| = 1) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    rw [h, abs_zero] at hdet; norm_num at hdet
  LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A hunit, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A hunit, Matrix.toLin'_one])

private lemma measurePreserving_matrixLinearEquivOfAbsDetOne {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hdet : |A.det| = 1) :
    MeasurePreserving (matrixLinearEquivOfAbsDetOne A hdet) volume volume := by
  let e := matrixLinearEquivOfAbsDetOne A hdet
  have hcont : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  have hdet_e : |LinearMap.det e.toLinearMap| = 1 := by
    change |LinearMap.det (Matrix.toLin' A)| = 1; rw [LinearMap.det_toLin']; exact hdet
  have hdet_symm : |LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
    have hmul : LinearMap.det e.toLinearMap *
        LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    have habs : |LinearMap.det e.toLinearMap| *
        |LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    rw [hdet_e, one_mul] at habs; exact habs
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    Measure.addHaar_preimage_linearEquiv volume e s, hdet_symm, ENNReal.ofReal_one, one_mul]

/-! ### 4. Explicit Fourier Transform and Fourier Inversion -/

private def coneCoordSet {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (σ : PointedCone ℝ V) :
    Set (Fin m → ℝ) :=
  {y : Fin m → ℝ | ∑ j : Fin m, y j • i (b j) ∈ σ}

private lemma iUnion_coneCoordSet_eq_univ {Φ : Fan i} (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) :
    ⋃ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}, coneCoordSet (i :=
      i) b σ.1 = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, coneCoordSet, Set.mem_ofPred_eq]
  obtain ⟨σ, hσ, hy⟩ := hcomp.exists_mem_isMaximalCone (∑ j : Fin m, y j • i (b j))
  exact ⟨⟨σ, hσ⟩, hy⟩

private lemma sum_equivFun_smul_eq (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (v : V) :
    ∑ j : Fin m, (Φ.lattice.isBaseChange.basis b).equivFun v j • i (b j) = v := by
  conv_rhs => rw [← (Φ.lattice.isBaseChange.basis b).equivFun.symm_apply_apply v]
  rw [Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Φ.lattice.isBaseChange.basis_apply b j, AddMonoidHom.coe_toIntLinearMap]

private lemma canonicalSupportFunction_eq_sum_maxConeCoord {Φ : Fan i} (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ)
    [Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ}] {y : V} (hy : y ∈ σ) :
    (Φ.canonicalSupportFunction hreg) ⟨y, mem_support_of_isComplete hcomp y⟩ =
      ∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ}, maxConeCoord Φ hreg hσ ρ y := by
  have hσm := (Φ.isMaximalCone_iff.mp hσ).1
  obtain ⟨m', hm'⟩ := (Φ.canonicalSupportFunction hreg).exists_character σ hσm
  have hm'_coe : ∀ (z : V) (hz : z ∈ σ),
      Φ.canonicalSupportFunction hreg ⟨z, Φ.subset_support hσm hz⟩ =
        Φ.lattice.realCharacter m' z := fun z hz ↦ by
    simpa only [Fan.SupportFunction.toFun_eq_coe] using hm' z hz
  change Φ.canonicalSupportFunction hreg ⟨y, Φ.subset_support hσm hy⟩ = _
  rw [hm'_coe y hy]
  conv_lhs => rw [← sum_maxConeCoord_smul Φ hreg hσ y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hval := hm'_coe (i (Φ.rayGenerator ρ.1)) (Φ.rayGenerator_mem_of_le (σ := ⟨σ, hσm⟩) ρ.2)
  rw [Φ.canonicalSupportFunction_apply_rayGenerator hreg ρ.1] at hval
  rw [map_smul, smul_eq_mul, ← hval, mul_one]

private lemma isClosed_coneCoordSet (Φ : Fan i) (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    IsClosed (coneCoordSet (i := i) b σ) := by
  have heq : coneCoordSet (i := i) b σ =
      ⋂ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ},
        {y : Fin m → ℝ | 0 ≤ maxConeCoord Φ hreg hσ ρ (∑ j : Fin m, y j • i (b j))} := by
    ext y; simp only [coneCoordSet, Set.mem_ofPred_eq, Set.mem_iInter]
    exact mem_isMaximalCone_iff_maxConeCoord_nonneg hreg hσ _
  rw [heq]
  refine isClosed_iInter fun ρ ↦ isClosed_le continuous_const ?_
  let E : V ≃ₗ[ℝ] (Fin m → ℝ) := (Φ.lattice.isBaseChange.basis b).equivFun
  have hfun : (fun y : Fin m → ℝ ↦
        maxConeCoord Φ hreg hσ ρ (∑ j : Fin m, y j • i (b j))) =
      (maxConeCoord Φ hreg hσ ρ ∘ₗ E.symm.toLinearMap) := by
    ext y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E, Module.Basis.equivFun_symm_apply]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Φ.lattice.isBaseChange.basis_apply b j, AddMonoidHom.coe_toIntLinearMap]
  rw [hfun]; exact LinearMap.continuous_of_finiteDimensional _

private lemma continuous_canonicalSupportFunction_coord (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) :
    Continuous (fun y : Fin m → ℝ ↦
      (Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩) := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalCone Φ
  have hcontOn : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}, ContinuousOn (fun y ↦
      (Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩)
      (coneCoordSet (i := i) b σ.1) := fun σ ↦ by
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    let E : V ≃ₗ[ℝ] (Fin m → ℝ) := (Φ.lattice.isBaseChange.basis b).equivFun
    let L : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      (∑ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, maxConeCoord Φ hreg σ.2 ρ) ∘ₗ E.symm.toLinearMap
    refine (LinearMap.continuous_of_finiteDimensional L).continuousOn.congr fun y hy ↦ ?_
    rw [canonicalSupportFunction_eq_sum_maxConeCoord hreg hcomp σ.2 hy]
    simp only [L, LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearEquiv.coe_coe,
      E, Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Φ.lattice.isBaseChange.basis_apply b j, AddMonoidHom.coe_toIntLinearMap]
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : (fun y : Fin m → ℝ ↦ (Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩) ⁻¹' C =
      ⋃ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        (coneCoordSet (i := i) b σ.1 ∩ (fun y : Fin m → ℝ ↦ (Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩) ⁻¹' C) := by
    rw [← Set.iUnion_inter, iUnion_coneCoordSet_eq_univ hcomp b, Set.univ_inter]
  rw [hpre]
  exact isClosed_iUnion_of_finite fun σ ↦
    (hcontOn σ).preimage_isClosed_of_isClosed (isClosed_coneCoordSet Φ hreg b σ.2) hC

private lemma cone_integral_and_integrable (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 0 < s.re) (x : Fin m → ℝ)
    (σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}) :
    let f : (Fin m → ℝ) → ℂ := fun y ↦
      Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (y j : ℂ) * (x j : ℂ))
    IntegrableOn f (coneCoordSet (i := i) b σ.1) volume ∧
      (∫ y in coneCoordSet (i := i) b σ.1, f y) =
        ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
          (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ.1)⁻¹ := by
  classical
  let f : (Fin m → ℝ) → ℂ := fun y ↦
    Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
      2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (y j : ℂ) * (x j : ℂ))
  let Sσ : Set (Fin m → ℝ) := coneCoordSet (i := i) b σ.1
  have hSσ_meas : MeasurableSet Sσ := (isClosed_coneCoordSet Φ hreg b σ.2).measurableSet
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
  let e := maxConeRayEquiv hreg b σ.2
  let Mmat : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k ↦ rayCoordVec Φ b (e k).1 j
  have hdetM : |Mmat.det| = 1 := isMaximalCone_abs_det_eq_one hreg b σ.2 e
  let eLin := matrixLinearEquivOfAbsDetOne Mmat hdetM
  have hmp := measurePreserving_matrixLinearEquivOfAbsDetOne Mmat hdetM
  have heLin_vec : ∀ c : Fin m → ℝ,
      ∑ j : Fin m, eLin c j • i (b j) = ∑ k : Fin m, c k • i (Φ.rayGenerator (e k).1) := fun c ↦ by
    calc
      ∑ j : Fin m, eLin c j • i (b j)
          = ∑ j, ∑ k : Fin m, (c k * rayCoordVec Φ b (e k).1 j) • i (b j) :=
            Finset.sum_congr rfl fun j _ ↦ by
              change (∑ k, rayCoordVec Φ b (e k).1 j * c k) • i (b j) = _
              rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
      _ = ∑ k : Fin m, ∑ j : Fin m, c k • (rayCoordVec Φ b (e k).1 j • i (b j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.smul_sum, sum_rayCoordVec_smul]
  have hcoord_eLin : ∀ (c : Fin m → ℝ) (k : Fin m),
      maxConeCoord Φ hreg σ.2 (e k) (∑ j : Fin m, eLin c j • i (b j)) = c k := fun c k ↦ by
    rw [heLin_vec c, map_sum, Finset.sum_eq_single k]
    · rw [map_smul, smul_eq_mul, maxConeCoord_rayGenerator_self, mul_one]
    · intro l _ hlk
      rw [map_smul, smul_eq_mul,
        maxConeCoord_rayGenerator_of_ne Φ hreg σ.2 (fun h ↦ hlk (e.injective h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  let Q : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ici (0 : ℝ)
  have hpre : eLin ⁻¹' Sσ = Q := by
    ext c
    simp only [Set.mem_preimage, Sσ, coneCoordSet, Set.mem_ofPred_eq, Q, Set.mem_univ_pi,
      Set.mem_Ici]
    rw [mem_isMaximalCone_iff_maxConeCoord_nonneg hreg σ.2]
    exact ⟨fun h k ↦ by rw [← hcoord_eLin c k]; exact h (e k),
      fun h ρ ↦ by rw [← e.apply_symm_apply ρ, hcoord_eLin c (e.symm ρ)]; exact h (e.symm ρ)⟩
  let z : Fin m → ℂ := fun k ↦ toricRayShift Φ b s (fun j ↦ (x j : ℂ)) (e k).1
  let g : Fin m → ℝ → ℂ := fun k u ↦
    Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ Complex.exp (-z k * t)) u
  have h1d_int : ∀ k : Fin m, Integrable (g k) volume := fun k ↦ by
    have hz_re : 0 < (z k).re := by dsimp only [z]; rw [toricRayShift_re_ofReal]; exact hs
    have hIoi : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z k * t)) (Set.Ioi 0) volume := by
      refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz_re) 0).norm.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
    exact (integrable_indicator_iff measurableSet_Ici).mpr
      (by rwa [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici])
  have h1d_val : ∀ k : Fin m, ∫ u : ℝ, g k u = (z k)⁻¹ := fun k ↦ by
    have hz_re : 0 < (z k).re := by dsimp only [z]; rw [toricRayShift_re_ofReal]; exact hs
    dsimp only [g]
    rw [integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici,
      integral_exp_mul_complex_Ioi (by simp [hz_re]) 0]
    simp
  have hind_eq : Set.indicator Q (f ∘ eLin) = fun c : Fin m → ℝ ↦ ∏ k : Fin m, g k (c k) := by
    ext c
    by_cases hc : c ∈ Q
    · rw [Set.indicator_of_mem hc]
      have hc_nn : ∀ k : Fin m, 0 ≤ c k := fun k ↦ hc k (Set.mem_univ k)
      have hmem : ∑ j : Fin m, eLin c j • i (b j) ∈ σ.1 := by rw [← hpre] at hc; exact hc
      have hψ : (Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, eLin c j • i (b j), mem_support_of_isComplete hcomp _⟩ =
          ∑ k : Fin m, c k := by
        rw [canonicalSupportFunction_eq_sum_maxConeCoord hreg hcomp σ.2 hmem,
          ← Fintype.sum_equiv e (fun k ↦ c k) _ (fun k ↦ (hcoord_eLin c k).symm)]
      have hdot : ∑ j : Fin m, (eLin c j : ℂ) * (x j : ℂ) =
          ∑ k : Fin m, (c k : ℂ) * ∑ j : Fin m, (x j : ℂ) * (rayCoordVec Φ b (e k).1 j : ℂ) := by
        calc
          ∑ j : Fin m, (eLin c j : ℂ) * (x j : ℂ)
              = ∑ j, ∑ k : Fin m, (c k : ℂ) * ((x j : ℂ) * (rayCoordVec Φ b (e k).1 j : ℂ)) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  change ((∑ k, rayCoordVec Φ b (e k).1 j * c k : ℝ) : ℂ) * (x j : ℂ) = _
                  push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ k : Fin m, ∑ j : Fin m,
                (c k : ℂ) * ((x j : ℂ) * (rayCoordVec Φ b (e k).1 j : ℂ)) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hexp_arg : -s * ((Φ.canonicalSupportFunction hreg)
            ⟨∑ j : Fin m, eLin c j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (eLin c j : ℂ) * (x j : ℂ) =
          ∑ k : Fin m, -z k * (c k : ℂ) := by
        rw [hψ, hdot]; push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; rw [toricRayShift_def]; ring
      change Complex.exp _ = _; rw [hexp_arg, Complex.exp_sum]
      exact Finset.prod_congr rfl fun k _ ↦ by simp [g, hc_nn k]
    · rw [Set.indicator_of_notMem hc]
      simp only [Q, Set.mem_univ_pi, Set.mem_Ici, not_forall] at hc
      obtain ⟨k₀, hk₀⟩ := hc
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [g, hk₀])).symm
  have hQ_int : Integrable (Set.indicator Q (f ∘ eLin)) volume := by
    rw [hind_eq]; exact MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin m ↦ volume) h1d_int
  have hS_ind_eq : Set.indicator Q (f ∘ eLin) = (Set.indicator Sσ f) ∘ eLin := by
    ext c
    have hmem : eLin c ∈ Sσ ↔ c ∈ Q := by rw [← hpre]; rfl
    by_cases hc : c ∈ Q
    · rw [Set.indicator_of_mem hc, Function.comp_apply, Function.comp_apply,
        Set.indicator_of_mem (hmem.mpr hc)]
    · rw [Set.indicator_of_notMem hc, Function.comp_apply,
        Set.indicator_of_notMem (mt hmem.mp hc)]
  have hS_int : IntegrableOn f Sσ volume := by
    rw [← integrable_indicator_iff hSσ_meas,
      show Set.indicator Sσ f = (Set.indicator Q (f ∘ eLin)) ∘ eLin.symm from
        funext fun y ↦ by rw [hS_ind_eq]; simp]
    have hdet_inv : |Mmat⁻¹.det| = 1 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, hdetM, inv_one]
    exact (measurePreserving_matrixLinearEquivOfAbsDetOne Mmat⁻¹
      hdet_inv).integrable_comp_of_integrable hQ_int
  refine ⟨hS_int, ?_⟩
  rw [← integral_indicator hSσ_meas]
  have hmeas_eLin : MeasurableEmbedding eLin :=
    (Homeomorph.mk eLin.toEquiv (LinearMap.continuous_of_finiteDimensional eLin.toLinearMap)
      (LinearMap.continuous_of_finiteDimensional eLin.symm.toLinearMap)).measurableEmbedding
  rw [← hmp.integral_comp hmeas_eLin (Set.indicator Sσ f),
    show (fun c ↦ Set.indicator Sσ f (eLin c)) = fun c ↦ ∏ k : Fin m, g k (c k) from by
      rw [← hind_eq, hS_ind_eq]; rfl,
    integral_fintype_prod_volume_eq_prod g]
  simp_rw [h1d_val]; rw [finprod_eq_prod_of_fintype]
  exact Fintype.prod_equiv e (fun k ↦ (z k)⁻¹)
    (fun ρ ↦ (toricRayShift Φ b s (fun j ↦ (x j : ℂ)) ρ.1)⁻¹) (fun _ ↦ rfl)

private lemma integrable_exp_neg_canonicalSupportFunction (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {s : ℂ} (hs : 0 < s.re)
    (x : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ ↦
      Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (y j : ℂ) * (x j : ℂ))) volume := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  have hunion : ⋃ σ ∈ (Finset.univ : Finset {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}),
      coneCoordSet (i := i) b σ.1 = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_coneCoordSet_eq_univ hcomp b
  rw [← integrableOn_univ, ← hunion]
  exact integrableOn_finset_iUnion.mpr fun σ _ ↦
    (cone_integral_and_integrable Φ hreg hcomp b hs x σ).1

/-- Explicit Fourier transform of `y ↦ exp (-s * ψ_{-K}(y))` on `ℝ^m` for `0 < s.re`. -/
theorem fourier_exp_neg_canonicalSupportFunction_eq
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {s : ℂ} (hs : 0 < s.re) (x : Fin m → ℝ) :
    (∫ y : Fin m → ℝ,
      Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (y j : ℂ) * (x j : ℂ))) =
      toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  have hunion := iUnion_coneCoordSet_eq_univ hcomp b
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      (fun σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} ↦ coneCoordSet (i := i) b σ.1)) :=
    fun σ₁ σ₂ hne ↦ by
      have hval_ne : σ₁.1 ≠ σ₂.1 := fun h ↦ hne (Subtype.ext h)
      let E : V ≃ₗ[ℝ] (Fin m → ℝ) := (Φ.lattice.isBaseChange.basis b).equivFun
      have hinter : coneCoordSet (i := i) b σ₁.1 ∩ coneCoordSet (i := i) b σ₂.1 =
          E '' ((σ₁.1 : Set V) ∩ (σ₂.1 : Set V)) := by
        ext y
        simp only [Set.mem_inter_iff, coneCoordSet, Set.mem_ofPred_eq, Set.mem_image]
        refine ⟨fun hy ↦ ⟨∑ j : Fin m, y j • i (b j), hy, equivFun_sum_smul_eq Φ b y⟩,
          fun ⟨v, hv, hEq⟩ ↦ ?_⟩
        subst hEq; rwa [sum_equivFun_smul_eq Φ b v]
      change volume (coneCoordSet (i := i) b σ₁.1 ∩ coneCoordSet (i := i) b σ₂.1) = 0
      rw [hinter]; exact volume_inter_isMaximalCone_eq_zero hreg b σ₁.2 σ₂.2 hval_ne
  have hint : IntegrableOn (fun y : Fin m → ℝ ↦
      Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
          ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ) -
        2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (y j : ℂ) * (x j : ℂ)))
      (⋃ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}, coneCoordSet (i :=
        i) b σ.1) volume := by
    rw [hunion, integrableOn_univ]
    exact integrable_exp_neg_canonicalSupportFunction Φ hreg hcomp b hs x
  rw [← setIntegral_univ, ← hunion,
    integral_iUnion_ae
      (fun σ ↦ (isClosed_coneCoordSet Φ hreg b σ.2).measurableSet.nullMeasurableSet)
      hdisj hint, tsum_fintype, toricArchimedeanFourier_def, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun σ _ ↦ (cone_integral_and_integrable Φ hreg hcomp b hs x σ).2

private lemma integrable_toricArchimedeanFourier_ofReal (Φ : Fan i) (hreg : Φ.IsRegular)
    (hcomp : Φ.IsComplete) {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : Fin m → ℝ ↦ toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) volume := by
  obtain ⟨M, hM_int, _, hM_dom⟩ := exists_integrable_toricArchimedeanFourier_dom Φ hreg hcomp hm b
    hs (norm_nonneg s) zero_lt_one
  have hcont : Continuous (fun x : Fin m → ℝ ↦
      toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) :=
    continuous_toricArchimedeanFourier_of_ne_zero Φ b continuous_const
      (fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)) fun x ρ h0 ↦ by
        have := toricRayShift_re_ofReal Φ b s x ρ; rw [h0, Complex.zero_re] at this; linarith
  refine hM_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdom := hM_dom s x 0 le_rfl fun ρ ↦ by rw [toricRayShift_re_add_im_smul]; simp
  have hfun : (fun j : Fin m ↦ (x j : ℂ) + ((0 : Fin m → ℝ) j : ℂ) * Complex.I) =
      fun j : Fin m ↦ (x j : ℂ) := by ext j; simp
  rw [hfun, Real.rpow_zero, one_mul] at hdom; exact hdom

/-- Fourier inversion for `y ↦ exp (-s * ψ_{-K}(y))` on `ℝ^m` (`1 ≤ m`, `0 < s.re`). -/
theorem exp_neg_canonicalSupportFunction_eq_integral
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {s : ℂ} (hs : 0 < s.re) (y : Fin m → ℝ) :
    Complex.exp (-s * ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, y j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ)) =
      ∫ x : Fin m → ℝ,
        toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin m, (x j : ℂ) * (y j : ℂ)) := by
  have hf_cont : Continuous (fun u : Fin m → ℝ ↦ Complex.exp (-s *
      ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, u j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_canonicalSupportFunction_coord Φ hreg hcomp b)))
  have hf_int : Integrable (fun u : Fin m → ℝ ↦ Complex.exp (-s *
      ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, u j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ))) volume :=
    (integrable_exp_neg_canonicalSupportFunction Φ hreg hcomp b hs 0).congr
      (Filter.Eventually.of_forall fun u ↦ by simp)
  have hf_bdd : ∃ B : ℝ, ∀ u : Fin m → ℝ, ‖Complex.exp (-s *
      ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, u j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ))‖ ≤ B := by
    refine ⟨1, fun u ↦ ?_⟩
    obtain ⟨σ, hσ, hmem⟩ := hcomp.exists_mem_isMaximalCone (∑ j : Fin m, u j • i (b j))
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ} := Fintype.ofFinite _
    have hψ_nn : 0 ≤ (Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, u j • i (b j), mem_support_of_isComplete hcomp _⟩ := by
      rw [canonicalSupportFunction_eq_sum_maxConeCoord hreg hcomp hσ hmem]
      exact Finset.sum_nonneg fun ρ _ ↦
        (mem_isMaximalCone_iff_maxConeCoord_nonneg hreg hσ _).mp hmem ρ
    rw [Complex.norm_exp]
    have hre : (-s * ((Φ.canonicalSupportFunction hreg)
        ⟨∑ j : Fin m, u j • i (b j), mem_support_of_isComplete hcomp _⟩ : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      nlinarith
    exact Real.exp_le_one_iff.mpr hre
  have hg_int : Integrable (fun x : Fin m → ℝ ↦
      toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ))) volume :=
    integrable_toricArchimedeanFourier_ofReal Φ hreg hcomp hm b hs
  refine fourier_inversion_pi hf_cont hf_int hf_bdd hg_int (fun x ↦ ?_) y
  rw [← fourier_exp_neg_canonicalSupportFunction_eq Φ hreg hcomp b hs x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; ring

end PaperLib.AlgebraicGeometry.Toric
