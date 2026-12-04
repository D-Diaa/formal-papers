module

public import PaperLib.AlgebraicGeometry.ArithmeticOkounkovFujita.FlagValuationFiltration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Real Scalar Extensions, Small Sections, and the Boucksom–Chen Concave Transform

Building on `FlagValuationFiltration`, this module develops the lattice-geometric and
convex-analytic foundations of the Boucksom–Chen formula for a `NormFilteredGradedAlgebra K A`:

* **Integral lattice & real scalar extension**: Using finite generation and torsion-freeness
  of `L.integralSections m` over `ℤ`, we construct a `ℤ`-basis `L.integralBasis m` of rank
  `[K : ℚ] * finrank K (L.series m)` and an `ℝ`-linear equivalence
  `L.realExtensionEquiv m : (ℝ ⊗[ℤ] L.series m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)` mapping
  `1 ⊗ₜ L.integralSections m` onto `ℤ^N`. Norm equivalence on `EuclideanSpace ℝ (Fin N)`
  yields finiteness of every threshold set `L.thresholdIntegral m lam`.
* **Small sections & arithmetic volume**: We define the small integral section set
  `L.smallIntegralSections m`, section count `L.arithSectionCount m`, arithmetic dimension
  `L.h0Hat m = Real.log (L.arithSectionCount m)` (and normalized `L.normalizedH0Hat m`), and the
  arithmetic volume `L.arakelovVol d`.
* **Boucksom–Chen concave transform**: Given an admissible flag valuation `v`, we define the
  concave transform `L.concaveTransform v : (Fin d → ℝ) → EReal` and its real-valued part
  `L.concaveTransformReal v`, prove concavity and interior continuity on `L.okounkovBody v`,
  establish integrability of `max (L.concaveTransformReal v x) 0`, and prove the layer-cake
  integral identity equating `∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0` with
  `∫ t in Set.Ioi 0, volume.real (L.okounkovSlice v t)` (and over `Set.Ioc 0 C` under linear
  boundedness).

## Main declarations

* `NormFilteredGradedAlgebra.integralBasis`, `NormFilteredGradedAlgebra.realExtensionEquiv`,
  `NormFilteredGradedAlgebra.euclideanNorm`, `NormFilteredGradedAlgebra.finite_thresholdIntegral`:
  integral `ℤ`-basis, real scalar extension equivalence onto `EuclideanSpace`, norm equivalence,
  and finiteness of norm-thresholded integral sections.
* `NormFilteredGradedAlgebra.smallIntegralSections`,
  `NormFilteredGradedAlgebra.arithSectionCount`, `NormFilteredGradedAlgebra.h0Hat`,
  `NormFilteredGradedAlgebra.normalizedH0Hat`, `NormFilteredGradedAlgebra.arakelovVol`,
  `NormFilteredGradedAlgebra.normalizedArakelovVol`: arithmetic section counts and volume.
* `NormFilteredGradedAlgebra.concaveTransform`, `NormFilteredGradedAlgebra.concaveTransformReal`,
  `NormFilteredGradedAlgebra.concaveOn_concaveTransformReal_interior`,
  `NormFilteredGradedAlgebra.continuousOn_concaveTransformReal_interior`,
  `NormFilteredGradedAlgebra.integral_max_concaveTransformReal_zero_eq_integral_Ioc`:
  Boucksom–Chen concave transform and layer-cake volume formula.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Filter MeasureTheory Module Pointwise Set
open scoped ENNReal NumberField TensorProduct Topology

namespace NormFilteredGradedAlgebra

public section

variable {K A : Type*} [Field K] [NumberField K] [CommRing A] [Algebra K A]

/-! ### Integral Basis, Real Scalar Extension Equivalence, and Threshold Finiteness -/

private lemma exists_nz_int_smul_mem_integralSections
    (L : NormFilteredGradedAlgebra K A) (m : ℕ) (x : L.series m) :
    ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ L.integralSections m := by
  have hx : x ∈ Submodule.span K (L.integralSections m : Set (L.series m)) := by
    rw [L.span_integral_eq_top m]
    trivial
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hx
  have hden : ∀ i : Fin n, ∃ a : 𝓞 K, ∃ d : ℤ, d ≠ 0 ∧
      (d : K) * f i = algebraMap (𝓞 K) K a := by
    intro i
    obtain ⟨⟨a, s, hs⟩, h_eq⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) (f i)
    obtain ⟨d, hd, rfl⟩ := hs
    refine ⟨a, d, nonZeroDivisors.ne_zero hd, ?_⟩
    simpa [mul_comm] using h_eq
  choose a d hd_ne h_eq using hden
  classical
  refine ⟨∏ i : Fin n, d i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i, ?_⟩
  have hprod_eq : (∏ i : Fin n, d i) • x =
      ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, d j) • (a i • (g i : L.series m)) := by
    rw [← hfg, ← Int.cast_smul_eq_zsmul K, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdprod : (∏ j : Fin n, d j : ℤ) = (∏ j ∈ Finset.univ.erase i, d j) * d i :=
      (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm.trans (mul_comm _ _)
    rw [hdprod, Int.cast_mul, mul_smul, ← Int.cast_smul_eq_zsmul K (∏ j ∈ Finset.univ.erase i, d j)]
    congr 1
    calc
      (d i : K) • (f i • (g i : L.series m))
        = ((d i : K) * f i) • (g i : L.series m) := smul_smul (d i : K) (f i) (g i : L.series m)
      _ = (algebraMap (𝓞 K) K (a i)) • (g i : L.series m) := by rw [h_eq i]
      _ = a i • (g i : L.series m) := (algebraMap_smul K (a i) (g i : L.series m)).symm
  rw [hprod_eq]
  exact (L.integralSections m).sum_mem fun i _ ↦
    zsmul_mem ((L.integralSections m).smul_mem (a i) (g i).2) _

private lemma isTorsionFree_int_series
    (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Module.IsTorsionFree ℤ (L.series m) :=
  { isSMulRegular := fun n hn x y hxy ↦ by
      rw [isRegular_iff_ne_zero] at hn
      have h1 : (n : K) • x = (n : K) • y := by
        simpa [Int.cast_smul_eq_zsmul K] using hxy
      have hnK : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
      simpa [hnK] using congrArg ((n : K)⁻¹ • ·) h1 }

private lemma isTorsionFree_int_integralSections
    (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Module.IsTorsionFree ℤ (L.integralSections m) := by
  have := isTorsionFree_int_series L m
  exact Subtype.coe_injective.moduleIsTorsionFree _ (fun _ _ ↦ rfl)

private lemma finite_int_integralSections
    (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Module.Finite ℤ (L.integralSections m) := by
  have : Module.Finite ℤ (𝓞 K) := Module.Finite.of_basis (NumberField.RingOfIntegers.basis K)
  exact Module.Finite.trans (𝓞 K) (L.integralSections m)

private lemma rat_basis_of_int_basis
    (L : NormFilteredGradedAlgebra K A) (m : ℕ) {ι : Type*} [Finite ι]
    (bZ : Basis ι ℤ (L.integralSections m)) :
    let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
    LinearIndependent ℚ (fun i : ι ↦ (bZ i : L.series m)) ∧
      ⊤ ≤ Submodule.span ℚ (Set.range (fun i : ι ↦ (bZ i : L.series m))) := by
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  let _ : Fintype ι := Fintype.ofFinite ι
  let v : ι → L.series m := fun i ↦ (bZ i).1
  constructor
  · rw [linearIndependent_iff']
    intro s c hc i hi
    classical
    let D : ℕ := ∏ j ∈ s, (c j).den
    let a : ι → ℤ := fun j ↦ if j ∈ s then (c j).num * ∏ k ∈ s.erase j, ((c k).den : ℤ) else 0
    have hsum_Z : (∑ j ∈ s, a j • bZ j) = 0 := by
      apply Subtype.ext
      have h_eq : (∑ j ∈ s, a j • (bZ j : L.series m)) =
          (D : ℚ) • (∑ j ∈ s, c j • v j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_smul]
        have hD_mul : (D : ℚ) * c j = (a j : ℚ) := by
          simp only [D, a, hj, ↓reduceIte, Nat.cast_prod, Int.cast_mul, Int.cast_prod,
            Int.cast_natCast]
          calc
            (∏ x ∈ s, ((c x).den : ℚ)) * c j
              = (∏ x ∈ s.erase j, ((c x).den : ℚ)) * (c j * ((c j).den : ℚ)) := by
                rw [← Finset.mul_prod_erase s (fun k ↦ ((c k).den : ℚ)) hj]; ring
            _ = ((c j).num : ℚ) * ∏ x ∈ s.erase j, ((c x).den : ℚ) := by
                rw [Rat.mul_den_eq_num, mul_comm]
        change a j • v j = ((D : ℚ) * c j) • v j
        rw [hD_mul]
        change a j • v j = (algebraMap ℚ K ((a j : ℤ) : ℚ)) • v j
        rw [map_intCast, Int.cast_smul_eq_zsmul K]
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      change ∑ j ∈ s, a j • (bZ j : L.series m) = 0
      rw [h_eq, hc, smul_zero]
    have ha_zero : a i = 0 := (linearIndependent_iff'.mp bZ.linearIndependent) s a hsum_Z i hi
    simp only [a, hi, ↓reduceIte, mul_eq_zero] at ha_zero
    have hnum_zero : (c i).num = 0 :=
      ha_zero.resolve_right (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Int.natCast_ne_zero.mpr (c k).pos.ne')
    exact Rat.num_eq_zero.mp hnum_zero
  · intro x _
    obtain ⟨d, hd, hdx⟩ := exists_nz_int_smul_mem_integralSections L m x
    let x' : L.integralSections m := ⟨d • x, hdx⟩
    have hx'_eq : x' = ∑ i, bZ.repr x' i • bZ i := (bZ.sum_repr x').symm
    have hx'_val : d • x = ∑ i, (bZ.repr x' i) • v i := by
      have hval := congrArg Subtype.val hx'_eq
      rw [Submodule.coe_sum] at hval
      exact hval
    have hx_eq : x = ∑ i, (((bZ.repr x' i : ℤ) : ℚ) / (d : ℚ)) • v i := by
      have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have hsmul : (d : ℚ) • x = d • x := by
        change (algebraMap ℚ K (d : ℤ)) • x = d • x
        rw [map_intCast, Int.cast_smul_eq_zsmul K]
      calc
        x = (d : ℚ)⁻¹ • ((d : ℚ) • x) := by rw [smul_smul, inv_mul_cancel₀ hdQ, one_smul]
        _ = (d : ℚ)⁻¹ • ∑ i, (bZ.repr x' i) • v i := by rw [hsmul, hx'_val]
        _ = ∑ i, (((bZ.repr x' i : ℤ) : ℚ) / (d : ℚ)) • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_eq_inv_mul, mul_smul]
          congr 1
          change (bZ.repr x' i : ℤ) • v i = (algebraMap ℚ K ((bZ.repr x' i : ℤ) : ℚ)) • v i
          rw [map_intCast, Int.cast_smul_eq_zsmul K]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_integralBasis (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Nonempty (Basis (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) ℤ
      (L.integralSections m)) := by
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  have _ : IsScalarTower ℚ K (L.series m) :=
    { smul_assoc := fun q k x ↦ by
        rw [Algebra.smul_def]
        change (algebraMap ℚ K q * k) • x = (algebraMap ℚ K q) • (k • x)
        rw [mul_smul] }
  let _ : Module.IsTorsionFree ℤ (L.integralSections m) :=
    isTorsionFree_int_integralSections L m
  let _ : Module.Finite ℤ (L.integralSections m) := finite_int_integralSections L m
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ (L.integralSections m)) := Fintype.ofFinite _
  let bZ := Module.Free.chooseBasis ℤ (L.integralSections m)
  obtain ⟨hv_indep, hv_span⟩ := rat_basis_of_int_basis L m bZ
  let bQ : Basis (Module.Free.ChooseBasisIndex ℤ (L.integralSections m)) ℚ (L.series m) :=
    Basis.mk hv_indep hv_span
  have hfin : Module.finrank ℚ (L.series m) =
      Module.finrank ℚ K * Module.finrank K (L.series m) :=
    (Module.finrank_mul_finrank ℚ K (L.series m)).symm
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (L.integralSections m)) =
      Module.finrank ℚ K * Module.finrank K (L.series m) := by
    rw [← hfin]
    exact (Module.finrank_eq_card_basis bQ).symm
  exact ⟨bZ.reindex (Fintype.equivFinOfCardEq hcard)⟩

/-- A `ℤ`-basis of `L.integralSections m` indexed by `Fin ([K : ℚ] * finrank K (L.series m))`. -/
noncomputable def integralBasis (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Basis (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) ℤ (L.integralSections m) :=
  Classical.choice (exists_integralBasis L m)

private lemma exists_common_den_rat {N : ℕ} (q : Fin N → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : Fin N → ℤ, ∀ i : Fin N, (D : ℚ) * q i = (a i : ℚ) := by
  let D : ℕ := ∏ i : Fin N, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
  refine ⟨D, hD_pos, fun i ↦ (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), fun i ↦ ?_⟩
  simp only [D, Nat.cast_prod, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
  calc
    (∏ x : Fin N, ((q x).den : ℚ)) * q i
      = (∏ x ∈ Finset.univ.erase i, ((q x).den : ℚ)) * (q i * ((q i).den : ℚ)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((q j).den : ℚ)) (Finset.mem_univ i)]
        ring
    _ = ((q i).num : ℚ) * ∏ x ∈ Finset.univ.erase i, ((q x).den : ℚ) := by
        rw [Rat.mul_den_eq_num, mul_comm]

private lemma exists_realExtensionEquiv (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    ∃ e : (ℝ ⊗[ℤ] L.series m) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))),
      ∀ i, e ((1 : ℝ) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m)) =
        EuclideanSpace.basisFun (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) ℝ i := by
  let _ : Module ℚ (L.series m) := Module.compHom (L.series m) (algebraMap ℚ K)
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  obtain ⟨hv_indep, hv_span⟩ := rat_basis_of_int_basis L m (L.integralBasis m)
  let bQ : Basis (Fin N) ℚ (L.series m) := Basis.mk hv_indep hv_span
  have hbQ_apply : ∀ i : Fin N, bQ i = (L.integralBasis m i : L.series m) := fun i ↦ by
    simp [bQ]
  let bil : ℝ →ₗ[ℝ] L.series m →ₗ[ℤ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun r ↦
        { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ r * (bQ.repr x i : ℝ))
          map_add' := fun x y ↦ by
            ext i
            simp only [PiLp.add_apply, map_add, Finsupp.coe_add, Pi.add_apply,
              Rat.cast_add, mul_add]
          map_smul' := fun n x ↦ by
            ext i
            have hsmul : n • x = (n : ℚ) • x := by
              change n • x = (algebraMap ℚ K (n : ℤ)) • x
              rw [map_intCast, Int.cast_smul_eq_zsmul K]
            simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, hsmul,
              map_smul, Finsupp.coe_smul, Pi.smul_apply, Rat.cast_mul, Rat.cast_intCast]
            ring }
      map_add' := fun r s ↦ by
        ext x i
        simp [add_mul]
      map_smul' := fun c r ↦ by
        ext x i
        simp [smul_eq_mul, mul_assoc] }
  let toFun : (ℝ ⊗[ℤ] L.series m) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    TensorProduct.AlgebraTensorModule.lift bil
  let invFun : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (ℝ ⊗[ℤ] L.series m) :=
    { toFun := fun v ↦ ∑ i : Fin N, (v i) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m)
      map_add' := fun u v ↦ by
        simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hleft : toFun.comp invFun = LinearMap.id := by
    ext v i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      toFun, invFun, map_sum, TensorProduct.AlgebraTensorModule.lift_tmul, bil,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin N, (bQ.repr (L.integralBasis m j : L.series m) i : ℝ) =
        if j = i then 1 else 0 := fun j ↦ by
      rw [← hbQ_apply j, bQ.repr_self]
      classical
      by_cases h : j = i <;> simp [h]
    simp_rw [hterm]
    classical
    refine (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp)
  have hright : invFun.comp toFun = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      toFun, invFun, TensorProduct.AlgebraTensorModule.lift_tmul, bil,
      LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨D, hD_pos, a, hD_mul⟩ := exists_common_den_rat (fun i : Fin N ↦ bQ.repr x i)
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hDx : (D : ℤ) • x = ∑ i : Fin N, a i • (L.integralBasis m i : L.series m) := by
      have hrepr : x = ∑ i : Fin N, (bQ.repr x i) • bQ i := (bQ.sum_repr x).symm
      have hD_smul : (D : ℤ) • x = (D : ℚ) • x := by
        change (D : ℤ) • x = (algebraMap ℚ K ((D : ℤ) : ℚ)) • x
        rw [map_intCast, Int.cast_smul_eq_zsmul K]
      rw [hD_smul, hrepr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← hbQ_apply i]
      change ((D : ℚ) * bQ.repr x i) • bQ i = a i • bQ i
      rw [hD_mul i]
      change (algebraMap ℚ K ((a i : ℤ) : ℚ)) • bQ i = a i • bQ i
      rw [map_intCast, Int.cast_smul_eq_zsmul K]
    calc
      ∑ i : Fin N, (r * ((bQ.repr x i : ℚ) : ℝ)) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m)
        = ∑ i : Fin N, ((r / (D : ℝ)) * (a i : ℝ)) ⊗ₜ[ℤ]
            (L.integralBasis m i : L.series m) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have ha_eq : (bQ.repr x i : ℝ) = (a i : ℝ) / (D : ℝ) := by
            rw [eq_div_iff hD_ne]
            have := congrArg (Rat.cast : ℚ → ℝ) (hD_mul i)
            simpa [mul_comm] using this
          rw [ha_eq, div_mul_eq_mul_div, mul_div_assoc]
      _ = ∑ i : Fin N, (r / (D : ℝ)) ⊗ₜ[ℤ] (a i • (L.integralBasis m i : L.series m)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_comm]
      _ = (r / (D : ℝ)) ⊗ₜ[ℤ] ((D : ℤ) • x) := by
          rw [← TensorProduct.tmul_sum, hDx]
      _ = ((D : ℤ) • (r / (D : ℝ))) ⊗ₜ[ℤ] x := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = r ⊗ₜ[ℤ] x := by
          have : (D : ℤ) • (r / (D : ℝ)) = r := by
            rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ r hD_ne]
          rw [this]
  let e : (ℝ ⊗[ℤ] L.series m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := toFun
      map_add' := toFun.map_add
      map_smul' := toFun.map_smul
      invFun := invFun
      left_inv := LinearMap.congr_fun hright
      right_inv := LinearMap.congr_fun hleft }
  refine ⟨e, fun i ↦ ?_⟩
  ext j
  have h1 : e ((1 : ℝ) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m)) =
      WithLp.toLp 2 (fun k ↦ (1 : ℝ) * (bQ.repr (bQ i) k : ℝ)) := by
    rw [← hbQ_apply i]
    change toFun ((1 : ℝ) ⊗ₜ[ℤ] (bQ i)) = _
    simp [toFun, bil]
  rw [h1]
  classical
  by_cases h : i = j <;> simp [bQ.repr_self, EuclideanSpace.basisFun_apply, h, eq_comm]

/-- Canonical `ℝ`-linear equivalence `(ℝ ⊗[ℤ] L.series m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)`
sending `1 ⊗ₜ[ℤ] (L.integralBasis m i)` to the `i`-th standard basis vector. -/
noncomputable def realExtensionEquiv (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    (ℝ ⊗[ℤ] L.series m) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :=
  Classical.choose (exists_realExtensionEquiv L m)

@[simp]
theorem realExtensionEquiv_tmul_integralBasis (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :
    L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m)) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) ℝ i :=
  Classical.choose_spec (exists_realExtensionEquiv L m) i

theorem realExtensionEquiv_symm_basisFun (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (i : Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) :
    (L.realExtensionEquiv m).symm
        (EuclideanSpace.basisFun (Fin (Module.finrank ℚ K * Module.finrank K (L.series m))) ℝ i) =
      (1 : ℝ) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m) := by
  rw [← L.realExtensionEquiv_tmul_integralBasis m i]
  exact (L.realExtensionEquiv m).symm_apply_apply _

@[simp]
theorem realExtensionEquiv_symm_apply (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    (L.realExtensionEquiv m).symm v =
      ∑ i, (v i) ⊗ₜ[ℤ] (L.integralBasis m i : L.series m) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  have hv_eq : v = ∑ i : Fin N, v i • EuclideanSpace.basisFun (Fin N) ℝ i := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v).symm
  conv_lhs => rw [hv_eq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.map_smul, L.realExtensionEquiv_symm_basisFun m i, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

private def intVecToEuclidean (n : ℕ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

private lemma intVecToEuclidean_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToEuclidean n z i = (z i : ℝ) := rfl

private lemma finite_preimage_intVecToEuclidean_of_isBounded {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    (intVecToEuclidean n ⁻¹' A).Finite := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (Int.floor (-R)) (Int.ceil R)
  refine B.finite_toSet.subset fun z hz ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, B]
  intro i
  have hi : |(z i : ℝ)| ≤ R := by
    have hnorm := PiLp.norm_apply_le (intVecToEuclidean n z) i
    rw [intVecToEuclidean_apply, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hR _ hz)
  rw [abs_le] at hi
  exact ⟨Int.floor_le_iff.mpr (by linarith [hi.1]), Int.le_ceil_iff.mpr (by linarith [hi.2])⟩

theorem realExtensionEquiv_tmul_integralSection (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (x : L.integralSections m) :
    L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] (x : L.series m)) =
      WithLp.toLp 2 (fun i ↦ ((L.integralBasis m).equivFun x i : ℝ)) := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  have hx : (x : L.series m) = ∑ i, ((L.integralBasis m).equivFun x i) •
      (L.integralBasis m i : L.series m) := by
    have h := congrArg Subtype.val ((L.integralBasis m).sum_equivFun x).symm
    rw [Submodule.coe_sum] at h
    exact h
  rw [hx, TensorProduct.tmul_sum, map_sum]
  have hterm : ∀ i : Fin N, L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ]
      (((L.integralBasis m).equivFun x i) • (L.integralBasis m i : L.series m))) =
      (((L.integralBasis m).equivFun x i : ℝ)) • EuclideanSpace.basisFun (Fin N) ℝ i := by
    intro i
    rw [TensorProduct.tmul_smul, map_zsmul, realExtensionEquiv_tmul_integralBasis,
      ← Int.cast_smul_eq_zsmul ℝ]
  simp_rw [hterm]
  exact ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr
    (intVecToEuclidean N ((L.integralBasis m).equivFun x)))

/-- Characterization of integral sections `L.integralSections m` via integer coordinates under
`L.realExtensionEquiv m`. -/
theorem mem_integralSections_iff_exists_intVec (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (x : L.series m) :
    x ∈ L.integralSections m ↔
      ∃ z : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)) → ℤ,
        L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] x) =
          WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by
  constructor
  · intro hx
    exact ⟨(L.integralBasis m).equivFun ⟨x, hx⟩,
      L.realExtensionEquiv_tmul_integralSection m ⟨x, hx⟩⟩
  · rintro ⟨z, hz⟩
    let y : L.integralSections m := (L.integralBasis m).equivFun.symm z
    have hy : L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] (y : L.series m)) =
        intVecToEuclidean (Module.finrank ℚ K * Module.finrank K (L.series m)) z := by
      rw [L.realExtensionEquiv_tmul_integralSection m y,
        (L.integralBasis m).equivFun.apply_symm_apply z]
      rfl
    have hxy_tmul : ((1 : ℝ) ⊗ₜ[ℤ] x) = ((1 : ℝ) ⊗ₜ[ℤ] (y : L.series m)) :=
      (L.realExtensionEquiv m).injective (hz.trans hy.symm)
    obtain ⟨d, hd, hdx⟩ := exists_nz_int_smul_mem_integralSections L m (x - y)
    have hdiff_tmul : ((1 : ℝ) ⊗ₜ[ℤ] (x - y : L.series m)) = 0 := by
      rw [TensorProduct.tmul_sub, hxy_tmul, sub_self]
    have hd_tmul : ((1 : ℝ) ⊗ₜ[ℤ] (d • (x - y : L.series m))) = 0 := by
      rw [TensorProduct.tmul_smul, hdiff_tmul, smul_zero]
    have hdx_img : L.realExtensionEquiv m ((1 : ℝ) ⊗ₜ[ℤ] (d • (x - y : L.series m))) = 0 := by
      rw [hd_tmul, map_zero]
    rw [L.realExtensionEquiv_tmul_integralSection m ⟨d • (x - y), hdx⟩] at hdx_img
    have hrepr0 : (L.integralBasis m).equivFun ⟨d • (x - y), hdx⟩ = 0 := by
      ext i
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin _) ↦ u i) hdx_img
      change (((L.integralBasis m).equivFun ⟨d • (x - y), hdx⟩ i : ℤ) : ℝ) = 0 at hi
      exact Int.cast_eq_zero.mp hi
    have hdx0 : d • (x - y : L.series m) = 0 := by
      have : (⟨d • (x - y), hdx⟩ : L.integralSections m) = 0 :=
        (L.integralBasis m).equivFun.injective
          (hrepr0.trans (LinearEquiv.map_zero (L.integralBasis m).equivFun).symm)
      exact congrArg Subtype.val this
    have hxy0 : x - (y : L.series m) = 0 :=
      (isTorsionFree_int_series L m).isSMulRegular (isRegular_iff_ne_zero.mpr hd)
        (by simpa using hdx0)
    rw [sub_eq_zero.mp hxy0]
    exact y.2

/-- Global archimedean norm transported along `(L.realExtensionEquiv m).symm` to
`EuclideanSpace ℝ (Fin ([K : ℚ] * finrank K (L.series m)))`. -/
@[expose] noncomputable def euclideanNorm (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) : ℝ :=
  L.realExtensionNorm m ((L.realExtensionEquiv m).symm v)

theorem euclideanNorm_def (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    L.euclideanNorm m v = L.realExtensionNorm m ((L.realExtensionEquiv m).symm v) := rfl

@[simp]
theorem euclideanNorm_zero (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.euclideanNorm m 0 = 0 := by
  simp [euclideanNorm]

theorem euclideanNorm_nonneg (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    0 ≤ L.euclideanNorm m v :=
  apply_nonneg (L.realExtensionNorm m) _

theorem euclideanNorm_eq_zero_iff (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    L.euclideanNorm m v = 0 ↔ v = 0 := by
  rw [euclideanNorm, L.realExtensionNorm_eq_zero_iff, (L.realExtensionEquiv m).symm.map_eq_zero_iff]

theorem euclideanNorm_pos_of_ne_zero (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    {v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))}
    (hv : v ≠ 0) : 0 < L.euclideanNorm m v :=
  lt_of_le_of_ne (L.euclideanNorm_nonneg m v)
    (Ne.symm (mt (L.euclideanNorm_eq_zero_iff m v).mp hv))

theorem euclideanNorm_add_le (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (u v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    L.euclideanNorm m (u + v) ≤ L.euclideanNorm m u + L.euclideanNorm m v := by
  rw [euclideanNorm, map_add]
  exact map_add_le_add (L.realExtensionNorm m) _ _

theorem euclideanNorm_smul (L : NormFilteredGradedAlgebra K A) (m : ℕ) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    L.euclideanNorm m (r • v) = |r| * L.euclideanNorm m v := by
  rw [euclideanNorm, map_smul, map_smul_eq_mul, Real.norm_eq_abs, euclideanNorm]

theorem euclideanNorm_neg (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℚ K * Module.finrank K (L.series m)))) :
    L.euclideanNorm m (-v) = L.euclideanNorm m v := by
  simpa using L.euclideanNorm_smul m (-1) v

theorem euclideanNorm_intVecToEuclidean_equivFun (L : NormFilteredGradedAlgebra K A) (m : ℕ)
    (x : L.integralSections m) :
    L.euclideanNorm m (WithLp.toLp 2 (fun i ↦ ((L.integralBasis m).equivFun x i : ℝ))) =
      L.sectionNorm m x.1 := by
  rw [← L.realExtensionEquiv_tmul_integralSection m x, euclideanNorm,
    (L.realExtensionEquiv m).symm_apply_apply, sectionNorm_def]

theorem exists_pos_euclideanNorm_le_mul_norm (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, L.euclideanNorm m v ≤ C * ‖v‖ := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  refine ⟨1 + ∑ i : Fin N, L.sectionNorm m (L.integralBasis m i).1,
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ ↦ L.sectionNorm_nonneg m _), fun v ↦ ?_⟩
  have hv_eq : v = ∑ i : Fin N, v i • EuclideanSpace.basisFun (Fin N) ℝ i := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v).symm
  have hle : L.euclideanNorm m v ≤
      ∑ i : Fin N, |v i| * L.sectionNorm m (L.integralBasis m i).1 := by
    conv_lhs => rw [hv_eq]
    calc
      L.euclideanNorm m (∑ i : Fin N, v i • EuclideanSpace.basisFun (Fin N) ℝ i)
        ≤ ∑ i : Fin N, L.euclideanNorm m (v i • EuclideanSpace.basisFun (Fin N) ℝ i) := by
          clear hv_eq
          induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (L.euclideanNorm_add_le m _ _).trans (add_le_add_right ih _)
      _ = ∑ i : Fin N, |v i| * L.sectionNorm m (L.integralBasis m i).1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [L.euclideanNorm_smul m, L.euclideanNorm_def, realExtensionEquiv_symm_basisFun,
            L.sectionNorm_def]
  calc
    L.euclideanNorm m v ≤ ∑ i : Fin N, |v i| * L.sectionNorm m (L.integralBasis m i).1 := hle
    _ ≤ ∑ i : Fin N, ‖v‖ * L.sectionNorm m (L.integralBasis m i).1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (L.sectionNorm_nonneg m _)
      have := PiLp.norm_apply_le v i
      simpa [Real.norm_eq_abs] using this
    _ = (∑ i : Fin N, L.sectionNorm m (L.integralBasis m i).1) * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ i : Fin N, L.sectionNorm m (L.integralBasis m i).1) * ‖v‖ := by
      gcongr
      linarith

theorem continuous_euclideanNorm (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Continuous (L.euclideanNorm m) := by
  obtain ⟨C, hC, hle⟩ := L.exists_pos_euclideanNorm_le_mul_norm m
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / C, div_pos hε hC, fun u hu ↦ ?_⟩
  have h1 : L.euclideanNorm m u - L.euclideanNorm m v ≤ L.euclideanNorm m (u - v) := by
    have := L.euclideanNorm_add_le m (u - v) v
    simpa [sub_add_cancel] using this
  have h2 : L.euclideanNorm m v - L.euclideanNorm m u ≤ L.euclideanNorm m (u - v) := by
    have := L.euclideanNorm_add_le m (v - u) u
    rw [sub_add_cancel, show v - u = -(u - v) from (neg_sub u v).symm,
      L.euclideanNorm_neg] at this
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hdiff : L.euclideanNorm m (u - v) < ε := by
    calc
      L.euclideanNorm m (u - v) ≤ C * ‖u - v‖ := hle (u - v)
      _ = C * dist u v := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hu hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  constructor <;> linarith

theorem exists_pos_mul_norm_le_euclideanNorm (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ L.euclideanNorm m v := by
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  by_cases hN : N = 0
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have : Subsingleton (EuclideanSpace ℝ (Fin N)) := by
      rw [hN]
      infer_instance
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    let S : Set (EuclideanSpace ℝ (Fin N)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN_pos⟩, ?_⟩
      simp [S]
    obtain ⟨v₀, hv₀, hv₀_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (L.continuous_euclideanNorm m).continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv₀
    have hv₀_ne : v₀ ≠ 0 := by intro h; rw [h, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
    refine ⟨L.euclideanNorm m v₀, L.euclideanNorm_pos_of_ne_zero m hv₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hw_mem : (‖v‖⁻¹ • v) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hv_norm.ne']
      have hmin : L.euclideanNorm m v₀ ≤ L.euclideanNorm m (‖v‖⁻¹ • v) := hv₀_min hw_mem
      rw [L.euclideanNorm_smul m, abs_inv, abs_of_pos hv_norm] at hmin
      calc
        L.euclideanNorm m v₀ * ‖v‖ ≤ (‖v‖⁻¹ * L.euclideanNorm m v) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hmin hv_norm.le
        _ = L.euclideanNorm m v := by
          rw [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_norm.ne', mul_one]

/-- Every norm-thresholded integral section set `L.thresholdIntegral m lam` is finite. -/
theorem finite_thresholdIntegral (L : NormFilteredGradedAlgebra K A) (m : ℕ) (lam : ℝ) :
    (L.thresholdIntegral m lam).Finite := by
  classical
  obtain ⟨c, hc, hle⟩ := L.exists_pos_mul_norm_le_euclideanNorm m
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  have hfin_int :
      (intVecToEuclidean N ⁻¹' Metric.closedBall 0 (Real.exp (-lam) / c)).Finite :=
    finite_preimage_intVecToEuclidean_of_isBounded Metric.isBounded_closedBall
  let f : L.series m → Fin N → ℤ := fun x ↦
    if hx : x ∈ L.integralSections m then (L.integralBasis m).equivFun ⟨x, hx⟩ else 0
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine Set.Finite.subset hfin_int fun z hz ↦ ?_
    rcases hz with ⟨x, hx, rfl⟩
    simp only [mem_thresholdIntegral_iff] at hx
    simp only [f, hx.1, ↓reduceDIte, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm := hle (intVecToEuclidean N ((L.integralBasis m).equivFun ⟨x, hx.1⟩))
    rw [show intVecToEuclidean N ((L.integralBasis m).equivFun ⟨x, hx.1⟩) =
      WithLp.toLp 2 (fun i ↦ ((L.integralBasis m).equivFun ⟨x, hx.1⟩ i : ℝ)) from rfl,
      L.euclideanNorm_intVecToEuclidean_equivFun m ⟨x, hx.1⟩] at hnorm
    exact (le_div_iff₀' hc).mpr (hnorm.trans hx.2)
  · intro x hx y hy hxy
    simp only [mem_thresholdIntegral_iff] at hx hy
    simp only [f, hx.1, hy.1, ↓reduceDIte] at hxy
    have h_eq : (⟨x, hx.1⟩ : L.integralSections m) = ⟨y, hy.1⟩ :=
      (L.integralBasis m).equivFun.injective hxy
    exact congrArg Subtype.val h_eq

/-! ### Small Integral Sections and Arithmetic Volume -/

/-- The set of small integral sections `{x ∈ L.integralSections m | L.sectionNorm m x ≤ 1}`. -/
@[expose] def smallIntegralSections (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    Set (L.series m) :=
  L.thresholdIntegral m 0

theorem smallIntegralSections_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.smallIntegralSections m = L.thresholdIntegral m 0 := rfl

@[simp]
theorem mem_smallIntegralSections_iff (L : NormFilteredGradedAlgebra K A) {m : ℕ}
    {x : L.series m} :
    x ∈ L.smallIntegralSections m ↔ x ∈ L.integralSections m ∧ L.sectionNorm m x ≤ 1 := by
  simp [smallIntegralSections, mem_thresholdIntegral_iff]

theorem smallIntegralSections_finite (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    (L.smallIntegralSections m).Finite :=
  L.finite_thresholdIntegral m 0

theorem zero_mem_smallIntegralSections (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    (0 : L.series m) ∈ L.smallIntegralSections m := by
  simp [(L.integralSections m).zero_mem]

theorem one_mem_smallIntegralSections_zero (L : NormFilteredGradedAlgebra K A) :
    (⟨1, L.isGraded.one_mem_zero⟩ : L.series 0) ∈ L.smallIntegralSections 0 :=
  L.mem_smallIntegralSections_iff.mpr ⟨L.one_mem_integral, L.sectionNorm_one_le⟩

theorem mul_mem_smallIntegralSections (L : NormFilteredGradedAlgebra K A) {m n : ℕ}
    {x : L.series m} {y : L.series n} (hx : x ∈ L.smallIntegralSections m)
    (hy : y ∈ L.smallIntegralSections n) :
    (⟨x.1 * y.1, L.isGraded.mul_mem x.2 y.2⟩ : L.series (m + n)) ∈
      L.smallIntegralSections (m + n) := by
  rw [mem_smallIntegralSections_iff] at hx hy ⊢
  refine ⟨L.mul_mem_integral hx.1 hy.1, ?_⟩
  exact (L.sectionNorm_mul_le x y).trans
    ((mul_le_mul hx.2 hy.2 (L.sectionNorm_nonneg n y) zero_le_one).trans_eq (one_mul 1))

/-- Number `#(M_m ∩ B_1)` of small integral sections in degree `m`. -/
@[expose] noncomputable def arithSectionCount (L : NormFilteredGradedAlgebra K A) (m : ℕ) : ℕ :=
  (L.smallIntegralSections m).ncard

theorem arithSectionCount_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.arithSectionCount m = (L.smallIntegralSections m).ncard := rfl

theorem one_le_arithSectionCount (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    1 ≤ L.arithSectionCount m := by
  rw [arithSectionCount_def]
  exact Nat.succ_le_of_lt ((Set.ncard_pos (L.smallIntegralSections_finite m)).2
    ⟨0, L.zero_mem_smallIntegralSections m⟩)

theorem arithSectionCount_pos (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    0 < L.arithSectionCount m :=
  L.one_le_arithSectionCount m

/-- Number-of-small-sections formula identifying `L.arithSectionCount m` with integer lattice
points in the Euclidean norm unit ball. -/
theorem arithSectionCount_eq_ncard_intVec (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.arithSectionCount m =
      {z : Fin (Module.finrank ℚ K * Module.finrank K (L.series m)) → ℤ |
        L.euclideanNorm m (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) ≤ 1}.ncard := by
  rw [arithSectionCount_def]
  let N := Module.finrank ℚ K * Module.finrank K (L.series m)
  let S_int : Set (Fin N → ℤ) :=
    {z | L.euclideanNorm m (WithLp.toLp 2 (fun i ↦ (z i : ℝ))) ≤ 1}
  refine Set.ncard_congr
    (fun x hx ↦ (L.integralBasis m).equivFun ⟨x, (L.mem_smallIntegralSections_iff.mp hx).1⟩)
    ?_ ?_ ?_
  · intro x hx
    have hx' := L.mem_smallIntegralSections_iff.mp hx
    change L.euclideanNorm m
      (WithLp.toLp 2 (fun i ↦ ((L.integralBasis m).equivFun ⟨x, hx'.1⟩ i : ℝ))) ≤ 1
    rw [L.euclideanNorm_intVecToEuclidean_equivFun m ⟨x, hx'.1⟩]
    exact hx'.2
  · intro x y hx hy hxy
    have h1 : (⟨x, (L.mem_smallIntegralSections_iff.mp hx).1⟩ : L.integralSections m) =
        ⟨y, (L.mem_smallIntegralSections_iff.mp hy).1⟩ :=
      (L.integralBasis m).equivFun.injective hxy
    exact congrArg Subtype.val h1
  · intro z hz
    let x : L.series m := ((L.integralBasis m).equivFun.symm z : L.series m)
    refine ⟨x, ?_, ?_⟩
    · rw [mem_smallIntegralSections_iff]
      refine ⟨((L.integralBasis m).equivFun.symm z).2, ?_⟩
      have hrepr : (L.integralBasis m).equivFun
          ⟨x, ((L.integralBasis m).equivFun.symm z).2⟩ = z :=
        (L.integralBasis m).equivFun.apply_symm_apply z
      rw [← L.euclideanNorm_intVecToEuclidean_equivFun m
        ⟨x, ((L.integralBasis m).equivFun.symm z).2⟩, hrepr]
      exact hz
    · exact (L.integralBasis m).equivFun.apply_symm_apply z

/-- Arithmetic section dimension `ĥ^0(L̄^{\otimes m}) = log #(M_m ∩ B_1)`. -/
@[expose] noncomputable def h0Hat (L : NormFilteredGradedAlgebra K A) (m : ℕ) : ℝ :=
  Real.log (L.arithSectionCount m)

theorem h0Hat_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.h0Hat m = Real.log (L.arithSectionCount m) := rfl

theorem h0Hat_nonneg (L : NormFilteredGradedAlgebra K A) (m : ℕ) : 0 ≤ L.h0Hat m := by
  rw [h0Hat_def]
  exact Real.log_nonneg (by exact_mod_cast L.one_le_arithSectionCount m)

/-- Degree-normalized arithmetic section dimension `ĥ^0(L̄^{\otimes m}) / [K : ℚ]`. -/
@[expose] noncomputable def normalizedH0Hat (L : NormFilteredGradedAlgebra K A) (m : ℕ) : ℝ :=
  L.h0Hat m / (Module.finrank ℚ K : ℝ)

theorem normalizedH0Hat_def (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    L.normalizedH0Hat m = L.h0Hat m / (Module.finrank ℚ K : ℝ) := rfl

theorem normalizedH0Hat_nonneg (L : NormFilteredGradedAlgebra K A) (m : ℕ) :
    0 ≤ L.normalizedH0Hat m :=
  div_nonneg (L.h0Hat_nonneg m) (Nat.cast_nonneg _)

theorem normalizedH0Hat_eq_h0Hat_of_finrank_eq_one (L : NormFilteredGradedAlgebra K A)
    (hK : Module.finrank ℚ K = 1) (m : ℕ) : L.normalizedH0Hat m = L.h0Hat m := by
  simp [normalizedH0Hat, hK]

/-- Arakelov volume `vol̂(L̄) = limsup_{m → ∞} ĥ^0(L̄^{\otimes m}) / (m^{d+1}/(d+1)!)`. -/
@[expose] noncomputable def arakelovVol (L : NormFilteredGradedAlgebra K A) (d : ℕ) : ℝ :=
  Filter.limsup (fun m : ℕ ↦
    L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) atTop

theorem arakelovVol_def (L : NormFilteredGradedAlgebra K A) (d : ℕ) :
    L.arakelovVol d = Filter.limsup (fun m : ℕ ↦
      L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) atTop := rfl

/-- Degree-normalized arithmetic volume `vol̂(L̄) / [K : ℚ]`. -/
@[expose] noncomputable def normalizedArakelovVol (L : NormFilteredGradedAlgebra K A)
    (d : ℕ) : ℝ :=
  L.arakelovVol d / (Module.finrank ℚ K : ℝ)

theorem normalizedArakelovVol_def (L : NormFilteredGradedAlgebra K A) (d : ℕ) :
    L.normalizedArakelovVol d = L.arakelovVol d / (Module.finrank ℚ K : ℝ) := rfl

theorem arakelovVol_eq_of_tendsto (L : NormFilteredGradedAlgebra K A) (d : ℕ) {V : ℝ}
    (hV : Tendsto (fun m : ℕ ↦ L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)))
      atTop (𝓝 V)) :
    L.arakelovVol d = V :=
  hV.limsup_eq

theorem arakelovVol_nonneg (L : NormFilteredGradedAlgebra K A) (d : ℕ)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
      (fun m : ℕ ↦ L.h0Hat m / ((m : ℝ) ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)))) :
    0 ≤ L.arakelovVol d := by
  rw [arakelovVol_def]
  exact Filter.le_limsup_of_le hbdd fun b hb ↦ by
    obtain ⟨m, hm⟩ := hb.exists
    exact le_trans (div_nonneg (L.h0Hat_nonneg m) (by positivity)) hm

theorem normalizedArakelovVol_eq_arakelovVol_of_finrank_eq_one (L : NormFilteredGradedAlgebra K A)
    (hK : Module.finrank ℚ K = 1) (d : ℕ) :
    L.normalizedArakelovVol d = L.arakelovVol d := by
  simp [normalizedArakelovVol, hK]

/-! ### Boucksom–Chen Concave Transform, Continuity, and Layer-Cake Volume Formula -/

/-- The Boucksom–Chen concave transform `G_{L̄}(x) = sup {t : ℝ | x ∈ Δ_t(L̄)}` in `EReal`. -/
@[expose] noncomputable def concaveTransform (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (x : Fin d → ℝ) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | x ∈ L.okounkovSlice v t})

theorem concaveTransform_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (x : Fin d → ℝ) :
    L.concaveTransform v x =
      sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | x ∈ L.okounkovSlice v t}) := rfl

theorem le_concaveTransform_of_mem_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t : ℝ} {x : Fin d → ℝ}
    (hx : x ∈ L.okounkovSlice v t) : (t : EReal) ≤ L.concaveTransform v x :=
  le_sSup ⟨t, hx, rfl⟩

theorem mem_okounkovSlice_of_lt_concaveTransform (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {t : ℝ} {x : Fin d → ℝ}
    (ht : (t : EReal) < L.concaveTransform v x) : x ∈ L.okounkovSlice v t := by
  rw [concaveTransform_def] at ht
  obtain ⟨_, ⟨t', ht', rfl⟩, htt'⟩ := lt_sSup_iff.mp ht
  exact L.okounkovSlice_anti v (EReal.coe_lt_coe_iff.mp htt').le ht'

theorem concaveTransform_eq_bot_iff (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (x : Fin d → ℝ) :
    L.concaveTransform v x = ⊥ ↔ x ∉ ⋃ t : ℝ, L.okounkovSlice v t := by
  rw [concaveTransform_def, sSup_eq_bot, Set.mem_iUnion, not_exists]
  constructor
  · intro h t ht
    have hbot := h (t : EReal) ⟨t, ht, rfl⟩
    exact EReal.coe_ne_bot t hbot
  · rintro h _ ⟨t, ht, rfl⟩
    exact absurd ht (h t)

theorem concaveTransform_eq_bot_of_notMem_okounkovBody (L : NormFilteredGradedAlgebra K A)
    {d : ℕ} (v : AdmissibleFlagValuation K A d) {x : Fin d → ℝ}
    (hx : x ∉ L.okounkovBody v) : L.concaveTransform v x = ⊥ := by
  rw [concaveTransform_eq_bot_iff, Set.mem_iUnion]
  rintro ⟨t, ht⟩
  exact hx (L.okounkovSlice_subset_okounkovBody v t ht)

theorem concaveTransform_le_of_linearlyBounded (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {C : ℝ}
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ s ∈ L.integralSections m, s ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m s)
    (x : Fin d → ℝ) : L.concaveTransform v x ≤ (C : EReal) := by
  rw [concaveTransform_def]
  refine sSup_le ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (not_lt.mp fun hCt ↦ by
    have hempty := L.okounkovSlice_eq_empty_of_lt v hC hCt
    change x ∈ L.okounkovSlice v t at ht
    rw [hempty] at ht
    exact ht)

theorem concaveTransform_lt_top_of_linearlyBounded (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) (x : Fin d → ℝ) :
    L.concaveTransform v x < ⊤ := by
  obtain ⟨C, _, hC⟩ := hlin
  exact (L.concaveTransform_le_of_linearlyBounded v hC x).trans_lt (EReal.coe_lt_top C)

/-- Concavity inequality for the `EReal`-valued Boucksom–Chen transform `L.concaveTransform v`. -/
theorem concaveTransform_combo_le (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {x₁ x₂ : Fin d → ℝ}
    (hx₁ : x₁ ∈ ⋃ t : ℝ, L.okounkovSlice v t)
    (hx₂ : x₂ ∈ ⋃ t : ℝ, L.okounkovSlice v t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * L.concaveTransform v x₁ + (b : EReal) * L.concaveTransform v x₂ ≤
      L.concaveTransform v (a • x₁ + b • x₂) := by
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  rcases eq_or_lt_of_le ha with h1b | h1b
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0
    simp
  have hx_mem : ∀ t₁ t₂ : ℝ, x₁ ∈ L.okounkovSlice v t₁ → x₂ ∈ L.okounkovSlice v t₂ →
      ((1 - b) * t₁ + b * t₂ : EReal) ≤ L.concaveTransform v ((1 - b) • x₁ + b • x₂) := by
    intro t₁ t₂ ht₁ ht₂
    apply L.le_concaveTransform_of_mem_okounkovSlice v
    exact L.smul_okounkovSlice_add_smul_okounkovSlice_subset v hb0.le (by linarith)
      ⟨(1 - b) • x₁, Set.smul_mem_smul_set ht₁, b • x₂, Set.smul_mem_smul_set ht₂, rfl⟩
  have hne₁ : L.concaveTransform v x₁ ≠ ⊥ := by
    rw [ne_eq, L.concaveTransform_eq_bot_iff]; exact not_not.mpr hx₁
  have hne₂ : L.concaveTransform v x₂ ≠ ⊥ := by
    rw [ne_eq, L.concaveTransform_eq_bot_iff]; exact not_not.mpr hx₂
  have hne_target : L.concaveTransform v ((1 - b) • x₁ + b • x₂) ≠ ⊥ := by
    rw [ne_eq, L.concaveTransform_eq_bot_iff, not_not]
    exact (L.convex_iUnion_okounkovSlice v) hx₁ hx₂ h1b.le hb0.le (by linarith)
  by_cases htop₁ : L.concaveTransform v x₁ = ⊤
  · obtain ⟨t₂, ht₂⟩ := Set.mem_iUnion.mp hx₂
    have htop_target : L.concaveTransform v ((1 - b) • x₁ + b • x₂) = ⊤ := by
      by_contra hnt
      set r := (L.concaveTransform v ((1 - b) • x₁ + b • x₂)).toReal
      let t₁ : ℝ := (r - b * t₂) / (1 - b) + 1
      have ht₁ : x₁ ∈ L.okounkovSlice v t₁ :=
        L.mem_okounkovSlice_of_lt_concaveTransform v (by rw [htop₁]; exact EReal.coe_lt_top t₁)
      have hle := hx_mem t₁ t₂ ht₁ ht₂
      rw [← EReal.coe_toReal hnt hne_target] at hle
      have hle' : (1 - b) * t₁ + b * t₂ ≤ r := by
        rw [← EReal.coe_le_coe_iff]
        simpa [r] using hle
      have hgt : r < (1 - b) * t₁ + b * t₂ := by
        dsimp [t₁]
        have h1b_ne : (1 - b) ≠ 0 := h1b.ne'
        field_simp [h1b_ne]
        linarith
      exact not_lt.mpr hle' hgt
    rw [htop_target]
    exact le_top
  by_cases htop₂ : L.concaveTransform v x₂ = ⊤
  · obtain ⟨t₁, ht₁⟩ := Set.mem_iUnion.mp hx₁
    have htop_target : L.concaveTransform v ((1 - b) • x₁ + b • x₂) = ⊤ := by
      by_contra hnt
      set r := (L.concaveTransform v ((1 - b) • x₁ + b • x₂)).toReal
      let t₂ : ℝ := (r - (1 - b) * t₁) / b + 1
      have ht₂ : x₂ ∈ L.okounkovSlice v t₂ :=
        L.mem_okounkovSlice_of_lt_concaveTransform v (by rw [htop₂]; exact EReal.coe_lt_top t₂)
      have hle := hx_mem t₁ t₂ ht₁ ht₂
      rw [← EReal.coe_toReal hnt hne_target] at hle
      have hle' : (1 - b) * t₁ + b * t₂ ≤ r := by
        rw [← EReal.coe_le_coe_iff]
        simpa [r] using hle
      have hgt : r < (1 - b) * t₁ + b * t₂ := by
        dsimp [t₂]
        have hb_ne : b ≠ 0 := hb0.ne'
        field_simp [hb_ne]
        linarith
      exact not_lt.mpr hle' hgt
    rw [htop_target]
    exact le_top
  rw [← EReal.coe_toReal htop₁ hne₁, ← EReal.coe_toReal htop₂ hne₂]
  set r₁ : ℝ := (L.concaveTransform v x₁).toReal
  set r₂ : ℝ := (L.concaveTransform v x₂).toReal
  have hr_eq : ((1 - b : ℝ) : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) =
      (((1 - b) * r₁ + b * r₂ : ℝ) : EReal) := by
    norm_cast
  rw [hr_eq]
  by_cases htop_target : L.concaveTransform v ((1 - b) • x₁ + b • x₂) = ⊤
  · rw [htop_target]
    exact le_top
  rw [← EReal.coe_toReal htop_target hne_target, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have ht₁ : x₁ ∈ L.okounkovSlice v (r₁ - ε / 2) :=
    L.mem_okounkovSlice_of_lt_concaveTransform v (by
      rw [← EReal.coe_toReal htop₁ hne₁, EReal.coe_lt_coe_iff]
      linarith)
  have ht₂ : x₂ ∈ L.okounkovSlice v (r₂ - ε / 2) :=
    L.mem_okounkovSlice_of_lt_concaveTransform v (by
      rw [← EReal.coe_toReal htop₂ hne₂, EReal.coe_lt_coe_iff]
      linarith)
  have hle := hx_mem (r₁ - ε / 2) (r₂ - ε / 2) ht₁ ht₂
  rw [← EReal.coe_toReal htop_target hne_target] at hle
  have hle' : ((1 - b) * (r₁ - ε / 2) + b * (r₂ - ε / 2)) ≤
      (L.concaveTransform v ((1 - b) • x₁ + b • x₂)).toReal := by
    rw [← EReal.coe_le_coe_iff]
    simpa using hle
  have hcalc : (1 - b) * r₁ + b * r₂ ≤ ((1 - b) * (r₁ - ε / 2) + b * (r₂ - ε / 2)) + ε := by
    ring_nf; linarith
  linarith

/-- Real-valued Boucksom–Chen concave transform `G_{L̄}(x).toReal`. -/
@[expose] noncomputable def concaveTransformReal (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (x : Fin d → ℝ) : ℝ :=
  (L.concaveTransform v x).toReal

theorem concaveTransformReal_def (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (x : Fin d → ℝ) :
    L.concaveTransformReal v x = (L.concaveTransform v x).toReal := rfl

theorem coe_concaveTransformReal_of_mem_iUnion (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) {x : Fin d → ℝ}
    (hx : x ∈ ⋃ t : ℝ, L.okounkovSlice v t) :
    (L.concaveTransformReal v x : EReal) = L.concaveTransform v x := by
  have hne_top : L.concaveTransform v x ≠ ⊤ :=
    (L.concaveTransform_lt_top_of_linearlyBounded v hlin x).ne
  have hne_bot : L.concaveTransform v x ≠ ⊥ := by
    rw [ne_eq, L.concaveTransform_eq_bot_iff]; exact not_not.mpr hx
  exact EReal.coe_toReal hne_top hne_bot

theorem concaveTransformReal_eq_zero_of_notMem_okounkovBody (L : NormFilteredGradedAlgebra K A)
    {d : ℕ} (v : AdmissibleFlagValuation K A d) {x : Fin d → ℝ}
    (hx : x ∉ L.okounkovBody v) : L.concaveTransformReal v x = 0 := by
  rw [concaveTransformReal_def, L.concaveTransform_eq_bot_of_notMem_okounkovBody v hx]
  rfl

theorem concaveTransformReal_le_of_linearlyBounded (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ s ∈ L.integralSections m, s ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m s)
    (x : Fin d → ℝ) : L.concaveTransformReal v x ≤ C := by
  rw [concaveTransformReal_def]
  by_cases hx : L.concaveTransform v x = ⊥
  · simp [hx, hC₀]
  · have htop : L.concaveTransform v x ≠ ⊤ :=
      ((L.concaveTransform_le_of_linearlyBounded v hC x).trans_lt (EReal.coe_lt_top C)).ne
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hx]
    exact L.concaveTransform_le_of_linearlyBounded v hC x

theorem lt_concaveTransformReal_mem_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) {t : ℝ} (ht : 0 < t)
    {x : Fin d → ℝ} (hx : t < L.concaveTransformReal v x) : x ∈ L.okounkovSlice v t := by
  have hpos : 0 < L.concaveTransformReal v x := ht.trans hx
  have hne_bot : L.concaveTransform v x ≠ ⊥ := by
    intro hbot
    rw [concaveTransformReal_def, hbot] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hne_top : L.concaveTransform v x ≠ ⊤ :=
    (L.concaveTransform_lt_top_of_linearlyBounded v hlin x).ne
  apply L.mem_okounkovSlice_of_lt_concaveTransform v
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_lt_coe_iff]
  exact hx

theorem le_concaveTransformReal_of_mem_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) {t : ℝ}
    {x : Fin d → ℝ} (hx : x ∈ L.okounkovSlice v t) : t ≤ L.concaveTransformReal v x := by
  rw [← EReal.coe_le_coe_iff,
    L.coe_concaveTransformReal_of_mem_iUnion v hlin (Set.mem_iUnion.mpr ⟨t, hx⟩)]
  exact L.le_concaveTransform_of_mem_okounkovSlice v hx

/-- `L.concaveTransformReal v` is concave on the union `⋃ t, Δ_t(L̄)`. -/
theorem concaveOn_concaveTransformReal_iUnion (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    ConcaveOn ℝ (⋃ t : ℝ, L.okounkovSlice v t) (L.concaveTransformReal v) := by
  refine ⟨L.convex_iUnion_okounkovSlice v, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hx_combo : a • x₁ + b • x₂ ∈ ⋃ t : ℝ, L.okounkovSlice v t :=
    (L.convex_iUnion_okounkovSlice v) hx₁ hx₂ ha hb hab
  have hle := L.concaveTransform_combo_le v hx₁ hx₂ ha hb hab
  rw [← L.coe_concaveTransformReal_of_mem_iUnion v hlin hx₁,
    ← L.coe_concaveTransformReal_of_mem_iUnion v hlin hx₂,
    ← L.coe_concaveTransformReal_of_mem_iUnion v hlin hx_combo] at hle
  have hcast : ((a * L.concaveTransformReal v x₁ + b * L.concaveTransformReal v x₂ : ℝ) : EReal) ≤
      ((L.concaveTransformReal v (a • x₁ + b • x₂) : ℝ) : EReal) := by
    simpa [smul_eq_mul] using hle
  exact EReal.coe_le_coe_iff.mp hcast

/-- `L.concaveTransformReal v` is concave on `interior (L.okounkovBody v)`. -/
theorem concaveOn_concaveTransformReal_interior (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    ConcaveOn ℝ (interior (L.okounkovBody v)) (L.concaveTransformReal v) := by
  refine (L.concaveOn_concaveTransformReal_iUnion v hlin).subset ?_
    (L.convex_okounkovBody v).interior
  rw [← L.interior_iUnion_okounkovSlice_eq v]
  exact interior_subset

/-- `L.concaveTransformReal v` is continuous on `interior (L.okounkovBody v)`. -/
theorem continuousOn_concaveTransformReal_interior (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded) :
    ContinuousOn (L.concaveTransformReal v) (interior (L.okounkovBody v)) := by
  simpa [interior_interior] using
    (L.concaveOn_concaveTransformReal_interior v hlin).continuousOn_interior

/-- Integrability of the positive part `max (L.concaveTransformReal v x) 0` on `Fin d → ℝ`. -/
theorem integrable_max_concaveTransformReal_zero (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    Integrable (fun x : Fin d → ℝ ↦ max (L.concaveTransformReal v x) 0) volume := by
  obtain ⟨C, hC₀, hC⟩ := hlin
  let f : (Fin d → ℝ) → ℝ := fun x ↦ max (L.concaveTransformReal v x) 0
  let S : Set (Fin d → ℝ) := interior (L.okounkovBody v)
  have hf_cont : ContinuousOn f S :=
    (L.continuousOn_concaveTransformReal_interior v ⟨C, hC₀, hC⟩).sup continuousOn_const
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) :=
    hf_cont.aestronglyMeasurable isOpen_interior.measurableSet
  have hS_lt_top : volume S ≠ ∞ :=
    (measure_lt_top_of_subset interior_subset
      (L.isCompact_okounkovBody hbdd).measure_lt_top.ne).ne
  have hf_intOn : IntegrableOn f S volume := by
    refine (integrableOn_const hS_lt_top (C := C)).mono' hf_meas ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (L.concaveTransformReal_le_of_linearlyBounded v hC₀ hC x) hC₀
  have hg_int : Integrable (S.indicator f) volume :=
    hf_intOn.integrable_indicator isOpen_interior.measurableSet
  refine hg_int.congr ?_
  have hfront : volume (frontier (L.okounkovBody v)) = 0 :=
    (L.convex_okounkovBody v).addHaar_frontier (μ := volume)
  have hdiff_zero : volume (L.okounkovBody v \ S) = 0 := by
    have h_eq : frontier (L.okounkovBody v) = L.okounkovBody v \ S := by
      rw [frontier, (L.isClosed_okounkovBody v).closure_eq]
    simpa [h_eq] using hfront
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hdiff_zero
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hnot
  simp only [Set.mem_sdiff, not_and, not_not] at hnot
  by_cases hxB : x ∈ L.okounkovBody v
  · exact hx (Set.indicator_of_mem (hnot hxB) f)
  · have hxS : x ∉ S := fun h ↦ hxB (interior_subset h)
    dsimp only [f] at hx
    rw [Set.indicator_of_notMem hxS,
      L.concaveTransformReal_eq_zero_of_notMem_okounkovBody v hxB, max_self] at hx
    exact hx rfl

theorem integrableOn_max_concaveTransformReal_zero (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hlin : L.IsLinearlyBounded)
    (hbdd : L.HasBoundedBody v) :
    IntegrableOn (fun x : Fin d → ℝ ↦ max (L.concaveTransformReal v x) 0)
      (L.okounkovBody v) volume :=
  (L.integrable_max_concaveTransformReal_zero v hlin hbdd).integrableOn

theorem setIntegral_okounkovBody_max_concaveTransformReal_zero_eq
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d) :
    ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 =
      ∫ x : Fin d → ℝ, max (L.concaveTransformReal v x) 0 := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [L.concaveTransformReal_eq_zero_of_notMem_okounkovBody v hx]

/-- Antitonicity of `t ↦ volume.real (L.okounkovSlice v t)`. -/
theorem antitone_volume_real_okounkovSlice (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hbdd : L.HasBoundedBody v) :
    Antitone (fun t : ℝ ↦ volume.real (L.okounkovSlice v t)) := by
  intro t₁ t₂ ht
  exact measureReal_mono (L.okounkovSlice_anti v ht)
    (L.isCompact_okounkovSlice hbdd t₁).measure_lt_top.ne

/-- Integrability of `t ↦ volume.real (L.okounkovSlice v t)` on every bounded interval `(a, b]`. -/
theorem integrableOn_volume_real_okounkovSlice_Ioc (L : NormFilteredGradedAlgebra K A) {d : ℕ}
    (v : AdmissibleFlagValuation K A d) (hbdd : L.HasBoundedBody v) (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ volume.real (L.okounkovSlice v t)) (Set.Ioc a b) volume := by
  refine (integrableOn_const (C := volume.real (L.okounkovBody v))
    (by simp)).mono' ?_ ?_
  · exact (L.antitone_volume_real_okounkovSlice v hbdd).measurable.aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (L.okounkovSlice_subset_okounkovBody v t)
      (L.isCompact_okounkovBody hbdd).measure_lt_top.ne

/-- **Boucksom–Chen layer-cake volume formula (improper `Ioi 0` form)**:
`∫ x in Δ(L), max (G_{L̄}(x)) 0 = ∫ t in (0, ∞), vol(Δ_t(L̄))`. -/
theorem integral_max_concaveTransformReal_zero_eq_integral_Ioi
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hlin : L.IsLinearlyBounded) (hbdd : L.HasBoundedBody v) :
    ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 =
      ∫ t in Set.Ioi (0 : ℝ), volume.real (L.okounkovSlice v t) := by
  let f : (Fin d → ℝ) → ℝ := fun x ↦ max (L.concaveTransformReal v x) 0
  have hf_int : Integrable f volume := L.integrable_max_concaveTransformReal_zero v hlin hbdd
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun x ↦ le_max_right _ _
  rw [L.setIntegral_okounkovBody_max_concaveTransformReal_zero_eq v,
    hf_int.integral_eq_integral_meas_lt hf_nn]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [meas_le_ae_eq_meas_lt volume volume f] with t hmeas
  intro ht
  have ht_pos : (0 : ℝ) < t := ht
  have hsub₁ : {x : Fin d → ℝ | t < f x} ⊆ L.okounkovSlice v t := fun x hx ↦ by
    have hlt : t < L.concaveTransformReal v x :=
      (lt_max_iff.mp hx).resolve_right (not_lt.mpr ht_pos.le)
    exact L.lt_concaveTransformReal_mem_okounkovSlice v hlin ht_pos hlt
  have hsub₂ : L.okounkovSlice v t ⊆ {x : Fin d → ℝ | t ≤ f x} := fun x hx ↦
    le_trans (L.le_concaveTransformReal_of_mem_okounkovSlice v hlin hx) (le_max_left _ _)
  have hsub_body : {x : Fin d → ℝ | t ≤ f x} ⊆ L.okounkovBody v := fun x hx ↦ by
    by_contra hnot
    have hf0 : f x = 0 := by simp [f, L.concaveTransformReal_eq_zero_of_notMem_okounkovBody v hnot]
    rw [Set.mem_ofPred_eq, hf0] at hx
    linarith
  have hfin : volume {x : Fin d → ℝ | t ≤ f x} ≠ ∞ :=
    (measure_lt_top_of_subset hsub_body (L.isCompact_okounkovBody hbdd).measure_lt_top.ne).ne
  have hle_eq : volume.real {x : Fin d → ℝ | t ≤ f x} = volume.real {x : Fin d → ℝ | t < f x} := by
    simp only [measureReal_def, hmeas]
  exact le_antisymm
    (measureReal_mono hsub₁ (L.isCompact_okounkovSlice hbdd t).measure_lt_top.ne)
    (hle_eq ▸ measureReal_mono hsub₂ hfin)

/-- **Boucksom–Chen layer-cake volume formula (bounded `Ioc 0 C` form)**:
under a linear boundedness constant `C ≥ 0`,
`∫ x in Δ(L), max (G_{L̄}(x)) 0 = ∫ t in (0, C], vol(Δ_t(L̄))`. -/
theorem integral_max_concaveTransformReal_zero_eq_integral_Ioc
    (L : NormFilteredGradedAlgebra K A) {d : ℕ} (v : AdmissibleFlagValuation K A d)
    (hbdd : L.HasBoundedBody v) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ m : ℕ, 1 ≤ m → ∀ s ∈ L.integralSections m, s ≠ 0 →
      Real.exp (-m * C) ≤ L.sectionNorm m s) :
    ∫ x in L.okounkovBody v, max (L.concaveTransformReal v x) 0 =
      ∫ t in Set.Ioc 0 C, volume.real (L.okounkovSlice v t) := by
  rw [L.integral_max_concaveTransformReal_zero_eq_integral_Ioi v ⟨C, hC₀, hC⟩ hbdd]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_
  refine Eventually.of_forall fun t ht ↦ ?_
  have hCt : C < t := by
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
    exact ht.2 ht.1
  rw [L.okounkovSlice_eq_empty_of_lt v hC hCt, measureReal_empty]

end

end NormFilteredGradedAlgebra

end AlgebraicGeometry.ArithmeticOkounkovFujita
