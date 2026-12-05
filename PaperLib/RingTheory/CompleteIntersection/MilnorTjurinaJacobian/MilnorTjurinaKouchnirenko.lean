/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.FiniteDeterminacy
public import PaperLib.AlgebraicGeometry.SingularityTheory.SebastianiThom
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence

import PaperLib.AlgebraicGeometry.SingularityTheory.SimpleCurveSingularity
import PaperLib.AlgebraicGeometry.SingularityTheory.WeightedJacobian
import PaperLib.RingTheory.MvPowerSeries.Derivation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.DirectSum.FiniteSupport
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Milnor–Tjurina Theory, Weighted Complete Intersections, Sebastiani–Thom, and Hamm–Greuel

Derivation-ring `τ_D ≤ μ_D`, weighted Euler `M(f) ≃ₐ[k] T(f)`, weighted Koszul–Hilbert Bézout and
Milnor–Orlik formulas, Sebastiani–Thom tensor decompositions, and Hamm–Greuel alternating sums.
-/

public section

open scoped DirectSum TensorProduct Pointwise

namespace AlgebraicGeometry.MilnorSwanCharacteristic

open IsLocalRing (maximalIdeal)
open MvPolynomial (coeToMvPowerSeries weightedHomogeneousComponent weightedHomogeneousSubmodule)
open RingTheory (derivation_mem_jacobianIdeal hasFiniteMilnorNumber_iff_finite
  jacobianIdeal_algebraMap liftMilnor liftMilnor_mkMilnor mem_jacobianIdeal_of_euler
  milnorAlgebra_algHom_ext milnorEquivTjurinaOfEuler milnorEquivTjurinaOfEuler_apply
  milnorEquivTjurinaOfEuler_symm_mkTjurina milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le
  milnorToTjurina_mkMilnor milnorToTjurina_surjective mkMilnor_derivation mkMilnor_eq_iff
  mkMilnor_eq_zero_iff mkMilnor_surjective tjurinaNumber_le_milnorNumber)
open RingTheory.Sequence (IsWeaklyRegular isWeaklyRegular_cons_iff isWeaklyRegular_iff
  isWeaklyRegular_singleton_iff)
open TauCeti.GradedAlgebra (quotientPiece)

/-! ### 1. Milnor–Tjurina Inequalities, Weighted Euler Identities, and Strict Separation -/

private lemma single_le_of_ne_zero {σ : Type*} {d : σ →₀ ℕ} {i : σ} (hi : d i ≠ 0) :
    Finsupp.single i 1 ≤ d := fun j ↦ by
  classical by_cases h : j = i <;> simp [h, Nat.one_le_iff_ne_zero.mpr hi]

section MilnorTjurina

/-- The Tjurina number never exceeds the Milnor number for any derivation frame `D` on `A`. -/
theorem jacobianMilnorAlgebra_milnorTjurina_le {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
    (D : σ → Derivation k A A) (f : A) :
    RingTheory.tjurinaNumber D f ≤ RingTheory.milnorNumber D f :=
  tjurinaNumber_le_milnorNumber D f

section
open MvPowerSeries
private lemma coeff_X_mul_pderiv_mvPowerSeries {R σ : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) (i : σ) (e : σ →₀ ℕ) :
    coeff e (X i * pderiv i f) = e i • coeff e f := by
  classical
  rw [X_def, coeff_monomial_mul]; split_ifs with hle
  · have hei : ((e - Finsupp.single i (1 : ℕ)) i : R) + 1 = (e i : R) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      exact (by push_cast; rfl : ((e i - 1 : ℕ) : R) + 1 = ((e i - 1 + 1 : ℕ) : R)).trans
        (congrArg Nat.cast (Nat.sub_add_cancel (by simpa using hle i)))
    rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le hle, hei, mul_comm, nsmul_eq_mul]
  · rw [show e i = 0 from by_contra fun hnz ↦ hle (single_le_of_ne_zero hnz), zero_smul]

/-- **Weighted Euler identity (`ℕ`-scalar form) for formal power series**. -/
theorem mvPowerSeries_weightedEuler_nsmul_identity {R σ : Type*} [CommSemiring R] [Fintype σ]
    {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ R} (hf : f.IsWeightedHomogeneous w d) :
    ∑ i : σ, w i • (MvPowerSeries.X i * MvPowerSeries.pderiv i f) = d • f := by
  ext e; simp only [map_sum, map_nsmul, coeff_X_mul_pderiv_mvPowerSeries]
  rw [show (∑ i : σ, w i • (e i • coeff e f)) = (Finsupp.weight w e) • coeff e f by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, nsmul_eq_mul, Finset.sum_mul, mul_comm,
      mul_assoc]]
  by_cases hwt : Finsupp.weight w e = d <;> simp [hwt, hf.coeff_eq_zero]

/-- **Weighted Euler identity for multivariate formal power series**. -/
theorem mvPowerSeries_weightedEuler_identity {R σ : Type*} [CommSemiring R] [Fintype σ]
    {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ R} (hf : f.IsWeightedHomogeneous w d) :
    ∑ i : σ, ((w i : MvPowerSeries σ R) * MvPowerSeries.X i) * MvPowerSeries.pderiv i f =
      MvPowerSeries.C (d : R) * f := by
  simpa only [nsmul_eq_mul, Nat.cast_mul, mul_assoc, map_natCast] using
    mvPowerSeries_weightedEuler_nsmul_identity hf

/-- For weighted-homogeneous `f` of degree `d` with `IsUnit (d : k)`, `f ∈ jacobianIdeal f`. -/
theorem mvPowerSeries_mem_jacobianIdeal_of_isWeightedHomogeneous {k σ : Type*} [CommRing k]
    [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k} (hf : f.IsWeightedHomogeneous w d)
    (hd : IsUnit (d : k)) : f ∈ MvPowerSeries.jacobianIdeal f := by
  cases nonempty_fintype σ
  exact mem_jacobianIdeal_of_euler (s := Finset.univ)
    (c := fun i ↦ (w i : MvPowerSeries σ k) * X i) (hd.map (algebraMap k _))
    (by simpa [algebraMap_apply] using mvPowerSeries_weightedEuler_identity hf)

/-- Weighted-homogeneous power series with `IsUnit (d : k)` give `M(f) ≃ₐ[k] T(f)`. -/
@[expose] noncomputable def mvPowerSeriesMilnorEquivTjurina {k σ : Type*}
    [CommRing k] [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k}
    (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k)) :
    MvPowerSeries.MilnorAlgebra f ≃ₐ[k] MvPowerSeries.TjurinaAlgebra f :=
  let _ := Fintype.ofFinite σ
  milnorEquivTjurinaOfEuler (s := Finset.univ) (c := fun i ↦ (w i : MvPowerSeries σ k) * X i)
    (hd.map (algebraMap k _))
    (by simpa [algebraMap_apply] using mvPowerSeries_weightedEuler_identity hf)

theorem mvPowerSeriesMilnorEquivTjurina_def {k σ : Type*} [CommRing k]
    [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k} (hf : f.IsWeightedHomogeneous w d)
    (hd : IsUnit (d : k)) : let _ := Fintype.ofFinite σ
    mvPowerSeriesMilnorEquivTjurina hf hd =
    RingTheory.milnorEquivTjurinaOfEuler (s := Finset.univ) (c := fun i ↦
    (w i : MvPowerSeries σ k) * MvPowerSeries.X i) (hd.map (algebraMap k _)) (by
      simpa [MvPowerSeries.algebraMap_apply] using mvPowerSeries_weightedEuler_identity hf) := rfl

@[simp] theorem mvPowerSeriesMilnorEquivTjurina_apply {k σ : Type*}
    [CommRing k] [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k}
    (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k)) (x : MvPowerSeries.MilnorAlgebra f) :
    mvPowerSeriesMilnorEquivTjurina hf hd x =
      MvPowerSeries.milnorToTjurina f x := milnorEquivTjurinaOfEuler_apply _ _ x

@[simp] theorem mvPowerSeriesMilnorEquivTjurina_symm_mkTjurina {k σ : Type*}
    [CommRing k] [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k}
    (hf : f.IsWeightedHomogeneous w d) (hd : IsUnit (d : k)) (φ : MvPowerSeries σ k) :
    (mvPowerSeriesMilnorEquivTjurina hf hd).symm
      (MvPowerSeries.mkTjurina f φ) = MvPowerSeries.mkMilnor f φ :=
  milnorEquivTjurinaOfEuler_symm_mkTjurina _ _ φ

/-- For weighted-homogeneous formal power series of degree `d` with `(d : k) ≠ 0`, `τ = μ`. -/
theorem mvPowerSeries_tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous {k σ : Type*} [Field k]
    [Finite σ] {w : σ → ℕ} {d : ℕ} {f : MvPowerSeries σ k} (hf : f.IsWeightedHomogeneous w d)
    (hd : (d : k) ≠ 0) : MvPowerSeries.tjurinaNumber f = MvPowerSeries.milnorNumber f := by
  rw [tjurinaNumber_def, milnorNumber_def]
  exact (mvPowerSeriesMilnorEquivTjurina hf
    (isUnit_iff_ne_zero.mpr hd)).toLinearEquiv.symm.length_eq

/-- In characteristic zero, positive-degree weighted-homogeneous power series satisfy `τ = μ`. -/
theorem mvPowerSeries_tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous_charZero
    {k σ : Type*} [Field k] [CharZero k] [Finite σ] {w : σ → ℕ} {d : ℕ} (hd : 0 < d)
    {f : MvPowerSeries σ k} (hf : f.IsWeightedHomogeneous w d) :
    MvPowerSeries.tjurinaNumber f = MvPowerSeries.milnorNumber f :=
  mvPowerSeries_tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hf
    (Nat.cast_ne_zero.mpr hd.ne')

private lemma coeff_add_mul_C_X_pow (u : MvPowerSeries (Fin 2) ℚ) (c : ℚ) (a b i j : ℕ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j) (u * (C c * X 0 ^ a * X 1 ^ b)) =
      if a ≤ i ∧ b ≤ j then
        c * coeff (Finsupp.single 0 (i - a) + Finsupp.single 1 (j - b)) u else 0 := by
  rw [show C c * (X (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) ^ a * X 1 ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c by
    rw [← monomial_zero_eq_C_apply, X_pow_eq, X_pow_eq, monomial_mul_monomial,
      monomial_mul_monomial, zero_add, mul_one, mul_one], mul_comm, coeff_monomial_mul]
  exact if_congr (by simp [Finsupp.le_def, Fin.forall_fin_two])
    (congrArg (fun d ↦ c * coeff d u) (by ext k; fin_cases k <;> simp)) rfl

/-- The power series `x^5 + y^5 + x^2 y^2` in `ℚ⟦x, y⟧` has finite Milnor number and `τ < μ`. -/
theorem nonQuasihomogeneous_strict_tjurina_lt_milnor_witness :
    let f : MvPowerSeries (Fin 2) ℚ :=
      MvPowerSeries.X 0 ^ 5 + MvPowerSeries.X 1 ^ 5 + MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2
    MvPowerSeries.HasFiniteMilnorNumber f ∧
      MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 2 ∉ MvPowerSeries.jacobianIdeal f ∧
      f ∉ MvPowerSeries.jacobianIdeal f ∧
        MvPowerSeries.tjurinaNumber f < MvPowerSeries.milnorNumber f := by
  intro f; let x : MvPowerSeries (Fin 2) ℚ := X 0; let y : MvPowerSeries (Fin 2) ℚ := X 1
  let fx := pderiv (0 : Fin 2) f; let fy := pderiv (1 : Fin 2) f
  let half : MvPowerSeries (Fin 2) ℚ := C (1 / 2 : ℚ); let u := C (10 : ℚ) - 125 * half * x * y
  have h2h : 2 * half = 1 := by rw [← map_ofNat (C : ℚ →+* _) 2, ← map_mul]; norm_num
  obtain ⟨u₀, hu₀⟩ : IsUnit u := by rw [isUnit_iff_constantCoeff]; simp [u, x, y]
  have hfx : fx = C 5 * x ^ 4 * y ^ 0 + C 2 * x ^ 1 * y ^ 2 := by
    simp only [fx, f, x, y, map_add, Derivation.leibniz, pderiv_pow, pderiv_X,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, map_ofNat]; norm_num; ring
  have hfy : fy = C 5 * x ^ 0 * y ^ 4 + C 2 * x ^ 2 * y ^ 1 := by
    simp only [fy, f, x, y, map_add, Derivation.leibniz, pderiv_pow, pderiv_X,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, map_ofNat]; norm_num; ring
  have umem (p a b) (h : u * p = a * fx + b * fy) : p ∈ jacobianIdeal f := by
    have hm := Ideal.mul_mem_left _ (↑u₀⁻¹ : MvPowerSeries (Fin 2) ℚ) (h ▸ Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (derivation_mem_jacobianIdeal _ f 0))
      (Ideal.mul_mem_left _ _ (derivation_mem_jacobianIdeal _ f 1)))
    rwa [← hu₀, ← mul_assoc, Units.inv_mul, one_mul] at hm
  have hx6 := umem (x ^ 6) (2 * x ^ 2 + 5 * y ^ 3 - 25 * half * x ^ 3 * y) (-(2 * x * y))
    (by rw [hfx, hfy]; simp [u, map_ofNat]; linear_combination 25 * x ^ 4 * y ^ 3 * h2h)
  have hy6 := umem (y ^ 6) (-(2 * x * y)) (2 * y ^ 2 + 5 * x ^ 3 - 25 * half * x * y ^ 3)
    (by rw [hfx, hfy]; simp [u, map_ofNat]; linear_combination 25 * x ^ 3 * y ^ 4 * h2h)
  have hm11 : maximalIdeal (MvPowerSeries (Fin 2) ℚ) ^ 11 ≤ jacobianIdeal f := fun φ hφ ↦ by
    have hbox := sub_sum_box_mem_span_X_pow (fun _ : Fin 2 ↦ 6) φ
    rw [Finset.sum_eq_zero fun m _ ↦ by rw [coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (by
        simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
          Fin.sum_univ_two]; have := (m 0).isLt; have := (m 1).isLt; omega))
        (mem_maximalIdeal_pow_iff_le_order.mp hφ)), zero_smul], sub_zero] at hbox
    exact (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hx6; exact hy6])) hbox
  have := instModuleFiniteResidueField (k := ℚ) (σ := Fin 2)
  have hfin : HasFiniteMilnorNumber f := (hasFiniteMilnorNumber_def f).mpr
    ((milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le _ f).mpr ⟨11, by norm_num, hm11⟩)
  have hrel (g) (hg : g ∈ jacobianIdeal f) : 5 * coeff (Finsupp.single 0 2 + Finsupp.single 1 2)
      g = 2 * coeff (Finsupp.single 0 5 + Finsupp.single 1 0) g +
        2 * coeff (Finsupp.single 0 0 + Finsupp.single 1 5) g := by
    change g ∈ RingTheory.jacobianIdeal (pderiv (R := ℚ)) f at hg
    rw [RingTheory.jacobianIdeal_def, Finsupp.mem_ideal_span_range_iff_exists_finsupp] at hg
    obtain ⟨q, rfl⟩ := hg; rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp only [show pderiv 0 f = fx from rfl, show pderiv 1 f = fy from rfl, hfx, hfy, x, y,
      mul_add, map_add, coeff_add_mul_C_X_pow]; norm_num; ring
  have hc1 (a b i j : ℕ) : coeff (Finsupp.single 0 i + Finsupp.single 1 j) (x ^ a * y ^ b) =
      if a = i ∧ b = j then 1 else 0 := by
    rw [show x ^ a * y ^ b = monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 by
      rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one], coeff_monomial]
    exact if_congr (by simp [Finsupp.ext_iff, Fin.forall_fin_two, eq_comm]) rfl rfl
  have hf_not : f ∉ jacobianIdeal f := fun hm ↦ by
    have h := hrel _ hm
    rw [(by dsimp only [f, x, y]; ring : f = x ^ 5 * y ^ 0 + x ^ 0 * y ^ 5 + x ^ 2 * y ^ 2)] at h
    simp only [map_add, hc1] at h; norm_num at h
  refine ⟨hfin, fun hm ↦ ?_, hf_not, lt_of_le_of_ne (tjurinaNumber_le_milnorNumber _ f) fun h ↦
    hf_not ((mkMilnor_eq_zero_iff (D := pderiv (R := ℚ))).mp
      (TauCeti.injective_of_surjective_of_length_eq (f := (milnorToTjurina f).toLinearMap)
        (milnorToTjurina_surjective _ f)
        (by rw [← tjurinaNumber_def, h]; exact ((hasFiniteMilnorNumber_def f).mp hfin).ne)
        (by rw [← milnorNumber_def, ← tjurinaNumber_def]; exact h.symm) (by simp)))⟩
  have h := hrel (x ^ 2 * y ^ 2) hm; simp only [hc1] at h; norm_num at h
end
end MilnorTjurina
/-! ### 2. Weighted Koszul–Hilbert Series, Artinian Complete Intersections, and Milnor–Orlik -/
section WeightedCompleteIntersectionHilbert
open MvPolynomial (HasFiniteMilnorNumber MilnorAlgebra TjurinaAlgebra aeval algHom_ext
  algebraMap_eq constantCoeff constantCoeff_eq isWeaklyRegular_map_X isWeightedHomogeneous_X
  isWeightedHomogeneous_one jacobianIdeal mem_iff_weightedHomogeneousComponent_mem
  mem_pow_idealOfVars_iff mem_support_iff mem_weightedHomogeneousSubmodule milnorNumber mkMilnor
  mkTjurina notMem_support_iff pderiv pderiv_eq_zero_of_lt_weight tjurinaNumber
  weightedGradedAlgebra weightedHomogeneousComponent_eq_self
  weightedHomogeneousComponent_mem_jacobianIdeal_of_mem weightedHomogeneousComponent_mem_of_mem
  weightedHomogeneousComponent_zero weightedHomogeneousSubmodule_fg)
open TauCeti.GradedAlgebra (isInternal_quotientPiece mem_quotientPiece_iff
  mk_finrank_quotientPiece_of_isWeaklyRegular mk_mem_quotientPiece quotientPiece_def
  quotientPiece_eq_bot_iff)
private lemma mvPolynomial_jacobianIdeal_def {k σ : Type*} [CommRing k] (f : MvPolynomial σ k) :
    jacobianIdeal f = Ideal.span (Set.range fun j : σ ↦ pderiv j f) :=
  RingTheory.jacobianIdeal_def _ f

private noncomputable def quotientEquivMilnorAlgebra {R σ : Type*} [CommRing R]
    {f : MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)} (hI : I = jacobianIdeal f) :
    (MvPolynomial σ R ⧸ I) ≃ₐ[R] MilnorAlgebra f :=
  let fwd := Ideal.Quotient.liftₐ I (mkMilnor f) fun _ ha ↦
    mkMilnor_eq_zero_iff.mpr (by change _ ∈ jacobianIdeal f; rwa [← hI])
  AlgEquiv.ofAlgHom fwd (liftMilnor (pderiv (R := R)) f (Ideal.Quotient.mkₐ R I) fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ derivation_mem_jacobianIdeal _ f i))
    (milnorAlgebra_algHom_ext (algHom_ext fun _ ↦ congrArg fwd (liftMilnor_mkMilnor _ _ _ _ _)))
    (Ideal.Quotient.algHom_ext _ (algHom_ext fun _ ↦ liftMilnor_mkMilnor _ _ _ _ _))

private lemma quotientEquivMilnorAlgebra_mk {R σ : Type*} [CommRing R] {f : MvPolynomial σ R}
    {I : Ideal (MvPolynomial σ R)} (hI : I = jacobianIdeal f) (p : MvPolynomial σ R) :
    quotientEquivMilnorAlgebra hI (Ideal.Quotient.mk I p) = mkMilnor f p := by
  rw [← AlgEquiv.eq_symm_apply]; change Ideal.Quotient.mkₐ R I p = _
  dsimp [quotientEquivMilnorAlgebra]; rw [AlgEquiv.ofAlgHom_symm_apply]
  exact (liftMilnor_mkMilnor (pderiv (R := R)) f (Ideal.Quotient.mkₐ R I) _ p).symm

/-- Weighted degree-`m` homogeneous piece of `k[X_i] / I`. -/
@[expose] noncomputable def weightedQuotientPiece (k : Type*) [CommRing k] {σ : Type*}
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) (m : ℕ) : Submodule k (MvPolynomial σ k ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ k I).toLinearMap (weightedHomogeneousSubmodule k w m)

theorem weightedQuotientPiece_def (k : Type*) [CommRing k] {σ : Type*} (w : σ → ℕ)
    (I : Ideal (MvPolynomial σ k)) (m : ℕ) : weightedQuotientPiece k w I m =
    Submodule.map (Ideal.Quotient.mkₐ k I).toLinearMap (weightedHomogeneousSubmodule k w m) := rfl

theorem mem_weightedQuotientPiece_iff {k : Type*} [CommRing k] {σ : Type*}
    {w : σ → ℕ} {I : Ideal (MvPolynomial σ k)} {m : ℕ} {x : MvPolynomial σ k ⧸ I} :
    x ∈ weightedQuotientPiece k w I m ↔
      ∃ p : MvPolynomial σ k, p.IsWeightedHomogeneous w m ∧ Ideal.Quotient.mk I p = x := by
  simp [weightedQuotientPiece, mem_weightedHomogeneousSubmodule]

private lemma weightedQuotientPiece_eq_quotientPiece (k : Type*) [CommRing k] {σ : Type*}
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) (m : ℕ) :
    weightedQuotientPiece k w I m = quotientPiece (weightedHomogeneousSubmodule k w) I m := by
  rw [weightedQuotientPiece_def, quotientPiece_def]

/-- The weighted Hilbert series `∑ m, dim_k (k[X_i]/I)_m t^m ∈ ℤ⟦t⟧`. -/
@[expose] noncomputable def weightedIdealHilbertSeries (k : Type*) [Field k] {σ : Type*}
    (w : σ → ℕ) (I : Ideal (MvPolynomial σ k)) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ (Module.finrank k (weightedQuotientPiece k w I m) : ℤ)

theorem weightedIdealHilbertSeries_def (k : Type*) [Field k] {σ : Type*} (w : σ → ℕ)
    (I : Ideal (MvPolynomial σ k)) : weightedIdealHilbertSeries k w I =
    PowerSeries.mk fun m ↦ (Module.finrank k (weightedQuotientPiece k w I m) : ℤ) := rfl

@[simp, grind =] theorem coeff_weightedIdealHilbertSeries (k : Type*) [Field k] {σ : Type*} (w : σ
    → ℕ) (I : Ideal (MvPolynomial σ k)) (m : ℕ) : PowerSeries.coeff m (weightedIdealHilbertSeries k
    w I) = (Module.finrank k (weightedQuotientPiece k w I m) : ℤ) := by
  rw [weightedIdealHilbertSeries_def, PowerSeries.coeff_mk]

private lemma eq_C_coeff_zero_of_isWeightedHomog {k σ : Type*} [CommSemiring k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {p : MvPolynomial σ k} (hp : p.IsWeightedHomogeneous w 0) :
    p = MvPolynomial.C (p.coeff 0) :=
  (weightedHomogeneousComponent_eq_self hp).symm.trans <|
    weightedHomogeneousComponent_zero p fun i ↦ (hw i).ne'

private lemma finrank_quotientPiece_span_X_aux (k : Type*) [Field k] {σ : Type*} {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) (n : ℕ) : Module.finrank k (quotientPiece
      (weightedHomogeneousSubmodule k w) (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial
      σ k))) n) = if n = 0 then 1 else 0 := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span (Set.range MvPolynomial.X)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]; refine finrank_eq_one_iff'.mpr ⟨⟨Ideal.Quotient.mk I 1,
      mk_mem_quotientPiece _ I (isWeightedHomogeneous_one k w)⟩, fun h0 ↦ ?_, fun ⟨_, hx⟩ ↦ ?_⟩
    · have h := (Ideal.span_le.mpr (by rintro _ ⟨_, rfl⟩; simp) :
          I ≤ RingHom.ker (aeval (0 : σ → k)).toRingHom)
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)); simp at h
    · obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ I).mp hx; refine ⟨p.coeff 0, Subtype.ext ?_⟩
      change p.coeff 0 • Ideal.Quotient.mkₐ k I 1 = Ideal.Quotient.mkₐ k I p
      rw [← map_smul, ← Algebra.algebraMap_eq_smul_one, algebraMap_eq,
        ← eq_C_coeff_zero_of_isWeightedHomog hw ((mem_weightedHomogeneousSubmodule k w 0 p).mp hp)]
  · simp only [hn.ne', ↓reduceIte]; suffices quotientPiece _ I n = ⊥ by rw [this, finrank_bot]
    rw [quotientPiece_eq_bot_iff]; intro p hp; rw [p.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hwt := (mem_weightedHomogeneousSubmodule k w n p).mp hp (mem_support_iff.mp hd)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (fun h0 ↦ by rw [h0, map_zero] at hwt; omega : d ≠ 0)
    exact (by rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
      tsub_add_cancel_of_le (single_le_of_ne_zero hi)] :
      MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) *
        (MvPolynomial.X i : MvPolynomial σ k) = MvPolynomial.monomial d (p.coeff d)) ▸
      Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **Weighted Koszul Poincaré series identity for regular sequences**. -/
theorem weightedIdealHilbertSeries_mul_prod_of_isWeaklyRegular {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {r : ℕ} {fs : Fin r → MvPolynomial σ k} {d : Fin r → ℕ}
    (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    weightedIdealHilbertSeries k w (Ideal.span (Set.range fs)) *
      ∏ i : σ, (1 - PowerSeries.X ^ w i) = ∏ j : Fin r, (1 - PowerSeries.X ^ d j) := by
  classical
  let S := weightedHomogeneousSubmodule k w; let := weightedGradedAlgebra k w
  have : ∀ n, Module.Finite k (S n) := fun n ↦
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg k w (fun i ↦ (hw i).ne') n)
  let xs := Finset.univ.toList.map fun i : σ ↦ ((MvPolynomial.X i : MvPolynomial σ k), w i)
  have hxs := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) S xs
    (fun _ hp ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hp; hi ▸ isWeightedHomogeneous_X k w i)
    (by rw [List.map_map]; exact isWeaklyRegular_map_X _ (Finset.nodup_toList _))
  rw [show PowerSeries.mk (fun n ↦ (Module.finrank k (quotientPiece S
      (Ideal.ofList (xs.map Prod.fst)) n) : ℤ)) = 1 by
    have hI : Ideal.ofList (xs.map Prod.fst) = Ideal.span (Set.range MvPolynomial.X) := by
      rw [List.map_map, Ideal.ofList]; congr 1; ext p; simp
    ext n; rw [PowerSeries.coeff_mk, hI, finrank_quotientPiece_span_X_aux k hw n,
      PowerSeries.coeff_one]; split_ifs <;> simp,
    show (xs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      ∏ i : σ, (1 - PowerSeries.X ^ w i) by
    rw [List.map_map, ← List.prod_toFinset _ (Finset.nodup_toList _)]; congr 1; ext i; simp] at hxs
  let pairs := List.ofFn fun j : Fin r ↦ (fs j, d j)
  have hpairs : pairs.map Prod.fst = List.ofFn fs := by simp [pairs, Function.comp_def]
  have hhilb := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) S pairs
    (fun _ hp ↦ let ⟨j, hj⟩ := List.mem_ofFn.mp hp
      hj ▸ (mem_weightedHomogeneousSubmodule k w (d j) (fs j)).mpr (hhom j)) (hpairs ▸ hreg)
  rw [show PowerSeries.mk (fun n ↦ (Module.finrank k (quotientPiece S
      (Ideal.ofList (pairs.map Prod.fst)) n) : ℤ)) =
      weightedIdealHilbertSeries k w (Ideal.span (Set.range fs)) by
    ext n; rw [PowerSeries.coeff_mk, coeff_weightedIdealHilbertSeries, hpairs, Ideal.ofList_ofFn,
      weightedQuotientPiece_eq_quotientPiece],
    show (pairs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      ∏ j : Fin r, (1 - PowerSeries.X ^ d j) by simp [pairs, List.map_ofFn, List.prod_ofFn]]
    at hhilb
  rw [hhilb, mul_right_comm, ← hxs, one_mul]

private noncomputable def geomSumPolyCI (r : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range r, Polynomial.X ^ j

private lemma coeff_geomSumPolyCI (r m : ℕ) : (geomSumPolyCI r).coeff m = if m < r then 1 else 0 :=
  by simp [geomSumPolyCI]

private lemma prod_geomSumPolyCI_monic_deg {ι : Type*} [Fintype ι] (g : ι → ℕ)
    (hg : ∀ i, 0 < g i) : (∏ i : ι, geomSumPolyCI (g i)).Monic ∧
      (∏ i : ι, geomSumPolyCI (g i)).natDegree = ∑ i : ι, (g i - 1) := by
  have h1 (r : ℕ) (hr : 1 ≤ r) : (geomSumPolyCI r).Monic ∧ (geomSumPolyCI r).natDegree = r - 1 := by
    have hd : (geomSumPolyCI r).natDegree = r - 1 := le_antisymm
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (Polynomial.natDegree_X_pow_le j).trans (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
      (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_geomSumPolyCI]; split_ifs <;> omega))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, coeff_geomSumPolyCI]
              split_ifs <;> [rfl; omega], hd⟩
  exact ⟨Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (h1 _ (hg i)).1,
    (Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (h1 _ (hg i)).1).trans
      (Finset.sum_congr rfl fun i _ ↦ (h1 _ (hg i)).2)⟩

private lemma one_sub_X_pow_prod_eq_geomSum {ι : Type*} [Fintype ι] (g : ι → ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card ι *
      ((∏ i : ι, geomSumPolyCI (g i) : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ i : ι, (1 - PowerSeries.X ^ g i) := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← Polynomial.coeToPowerSeries.ringHom_apply,
    map_prod]; simp only [Polynomial.coeToPowerSeries.ringHom_apply]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using congrArg
    (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
    (by rw [geomSumPolyCI, mul_comm]; exact geom_sum_mul_neg _ (g i) :
      (1 - Polynomial.X : Polynomial ℤ) * geomSumPolyCI (g i) = 1 - Polynomial.X ^ g i)

private lemma weightedIdealHilbertSeries_mul_geom_prod {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    weightedIdealHilbertSeries k w (Ideal.span (Set.range fs)) *
      ((∏ i : σ, geomSumPolyCI (w i) : Polynomial ℤ) : PowerSeries ℤ) =
      ((∏ j : Fin (Fintype.card σ), geomSumPolyCI (d j) : Polynomial ℤ) : PowerSeries ℤ) := by
  refine ((PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 - PowerSeries.X : PowerSeries ℤ)).pow (Fintype.card σ)).mul_left_cancel ?_
  have hR := one_sub_X_pow_prod_eq_geomSum d; rw [Fintype.card_fin] at hR
  rw [← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ), mul_assoc,
    one_sub_X_pow_prod_eq_geomSum w,
    weightedIdealHilbertSeries_mul_prod_of_isWeaklyRegular hw hhom hreg, hR]

private lemma sum_sub_one_add_card {ι : Type*} [Fintype ι] (g : ι → ℕ) (hg : ∀ i, 0 < g i) :
    ∑ i : ι, (g i - 1) + Fintype.card ι = ∑ i : ι, g i := by
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hg i)

/-- Above `∑ j, d j - ∑ i, w i`, every weighted graded piece of `k[X_i] / (fs)` vanishes. -/
theorem finrank_weightedQuotientPiece_eq_zero_of_gt {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs))
    {m : ℕ} (hm : ∑ j : Fin (Fintype.card σ), d j < m + ∑ i : σ, w i) :
    Module.finrank k (weightedQuotientPiece k w (Ideal.span (Set.range fs)) m) = 0 := by
  classical
  let I := Ideal.span (Set.range fs); let Q := ∏ i : σ, geomSumPolyCI (w i)
  let R := ∏ j : Fin (Fintype.card σ), geomSumPolyCI (d j)
  have hQ := prod_geomSumPolyCI_monic_deg w hw
  have hQ_lead : Q.coeff (∑ i : σ, (w i - 1)) = 1 := hQ.2 ▸ hQ.1.leadingCoeff
  have hid := congrArg (PowerSeries.coeff (m + ∑ i : σ, (w i - 1)))
    (weightedIdealHilbertSeries_mul_geom_prod hw hhom hreg)
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at hid
  have hnonneg (s : Finset σ) (t : ℕ) : 0 ≤ (∏ i ∈ s, geomSumPolyCI (w i)).coeff t := by
    induction s using Finset.induction_on generalizing t with
    | empty => rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (by rw [coeff_geomSumPolyCI]; split_ifs <;> norm_num) (ih x.2)
  have hle : (Module.finrank k (weightedQuotientPiece k w I m) : ℤ) ≤
      R.coeff (m + ∑ i : σ, (w i - 1)) := by
    rw [← hid]; simpa [coeff_weightedIdealHilbertSeries, Polynomial.coeff_coe, hQ_lead] using
      Finset.single_le_sum (f := fun x : ℕ × ℕ ↦ PowerSeries.coeff x.1
          (weightedIdealHilbertSeries k w I) * PowerSeries.coeff x.2 (Q : PowerSeries ℤ))
        (fun x _ ↦ mul_nonneg (by simp) (by rw [Polynomial.coeff_coe]; exact hnonneg .univ x.2))
        (Finset.mem_antidiagonal.mpr rfl : (m, ∑ i : σ, (w i - 1)) ∈ Finset.antidiagonal _)
  have hR_zero : R.coeff (m + ∑ i : σ, (w i - 1)) = 0 := by
    by_cases hdpos : ∀ j : Fin (Fintype.card σ), 0 < d j
    · have hwsum := sum_sub_one_add_card w hw; have hdsum := sum_sub_one_add_card d hdpos
      rw [Fintype.card_fin] at hdsum
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [(prod_geomSumPolyCI_monic_deg d hdpos).2]; omega)
    · push Not at hdpos; obtain ⟨j₀, hj₀⟩ := hdpos
      rw [show R = 0 from Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp [geomSumPolyCI, Nat.eq_zero_of_le_zero hj₀]), Polynomial.coeff_zero]
  dsimp only [I] at hle; omega

private lemma weightedQuotient_directSum_finrank {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range fs)) ∧
      Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range fs)) = ∑ m ∈ Finset.range
        (∑ j : Fin (Fintype.card σ), d j + 1),
        Module.finrank k (weightedQuotientPiece k w (Ideal.span (Set.range fs)) m) := by
  classical
  let S := weightedHomogeneousSubmodule k w; let I := Ideal.span (Set.range fs)
  let := weightedGradedAlgebra k w
  have : ∀ n, Module.Finite k (S n) := fun n ↦
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg k w (fun i ↦ (hw i).ne') n)
  have hI_hom : I.IsHomogeneous S := Ideal.homogeneous_span _ _ fun _ ⟨j, hj⟩ ↦
    ⟨d j, hj ▸ (mem_weightedHomogeneousSubmodule k w (d j) (fs j)).mpr (hhom j)⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_quotientPiece S I hI_hom)
  let M : ℕ := ∑ j : Fin (Fintype.card σ), d j + 1
  have hfin_w (m : ℕ) : Module.Finite k (weightedQuotientPiece k w I m) :=
    weightedQuotientPiece_def k w I m ▸ Module.Finite.map _ _
  have : ∀ m, Module.Finite k (quotientPiece S I m) :=
    fun m ↦ weightedQuotientPiece_eq_quotientPiece k w I m ▸ hfin_w m
  have hs (m : ℕ) (hm : m ∉ Finset.range M) : Subsingleton (quotientPiece S I m) := by
    have := hfin_w m
    rw [← weightedQuotientPiece_eq_quotientPiece, Submodule.finrank_eq_zero.mp
      (finrank_weightedQuotientPiece_eq_zero_of_gt hw hhom hreg
        (m := m) (by rw [Finset.mem_range, not_lt] at hm; omega))]; infer_instance
  have : Module.Finite k (⨁ m, quotientPiece S I m) :=
    TauCeti.DirectSum.finite_of_subsingleton_notMem _ (Finset.range M) hs
  exact ⟨Module.Finite.equiv e, by
    rw [← e.finrank_eq, TauCeti.finrank_directSum_eq_sum _ (Finset.range M) hs]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [weightedQuotientPiece_eq_quotientPiece]⟩

/-- Weighted-homogeneous regular sequence of length `card σ` gives finite-dim quotient. -/
theorem finite_quotient_of_weightedRegularSequence {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range fs)) :=
  (weightedQuotient_directSum_finrank hw hhom hreg).1

/-- **Weighted Artinian complete intersection dimension (`ℕ` form)**. -/
theorem weightedArtinianCompleteIntersection_finrank_mul {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range fs)) * ∏ i : σ, w i =
      ∏ j : Fin (Fintype.card σ), d j := by
  let I := Ideal.span (Set.range fs)
  let P := PowerSeries.trunc (∑ j : Fin (Fintype.card σ), d j + 1)
    (weightedIdealHilbertSeries k w I)
  have hcoeP : ((P : Polynomial ℤ) : PowerSeries ℤ) = weightedIdealHilbertSeries k w I :=
    PowerSeries.coe_trunc_eq_self_of_coeff_eq_zero fun m hm ↦ by
      rw [coeff_weightedIdealHilbertSeries, finrank_weightedQuotientPiece_eq_zero_of_gt hw hhom hreg
        (m := m) (by omega), Nat.cast_zero]
  have hev := congrArg (Polynomial.eval (1 : ℤ)) (Polynomial.coe_injective ℤ (by
    push_cast; rw [hcoeP]; exact weightedIdealHilbertSeries_mul_geom_prod hw hhom hreg :
    ((P * ∏ i : σ, geomSumPolyCI (w i) : Polynomial ℤ) : PowerSeries ℤ) =
      ((∏ j : Fin (Fintype.card σ), geomSumPolyCI (d j) : Polynomial ℤ) : PowerSeries ℤ)))
  have hev_g (r : ℕ) : (geomSumPolyCI r).eval (1 : ℤ) = r := by
    rw [geomSumPolyCI, ← Polynomial.coe_evalRingHom, map_sum]; simp
  have hPeval : P.eval (1 : ℤ) = (Module.finrank k (MvPolynomial σ k ⧸ I) : ℤ) := by
    dsimp only [I]; rw [← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range,
      (weightedQuotient_directSum_finrank hw hhom hreg).2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [coeff_weightedIdealHilbertSeries]; rfl
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, hev_g, hPeval] at hev
  exact Int.ofNat.inj (by simpa using hev)

/-- **Weighted Artinian complete intersection Bézout formula**: `dim_k = ∏ d_j / ∏ w_i`. -/
theorem weightedArtinianCompleteIntersection_finrank {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {fs : Fin (Fintype.card σ) → MvPolynomial σ k}
    {d : Fin (Fintype.card σ) → ℕ} (hhom : ∀ j, (fs j).IsWeightedHomogeneous w (d j))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fs)) :
    (Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range fs)) : ℚ) =
      (∏ j : Fin (Fintype.card σ), (d j : ℚ)) / ∏ i : σ, (w i : ℚ) := by
  have hmulQ := congrArg (Nat.cast (R := ℚ))
    (weightedArtinianCompleteIntersection_finrank_mul hw hhom hreg); push_cast at hmulQ
  exact (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Nat.cast_ne_zero.mpr (hw i).ne')).mpr hmulQ

private lemma not_finite_mvPolynomial {k σ : Type*} [Field k] (i : σ) :
    ¬ Module.Finite k (MvPolynomial σ k) := fun _ ↦ by
  have h := ((MvPolynomial.basisMonomials σ k).linearIndependent.comp
    (fun n : Fin (Module.finrank k (MvPolynomial σ k) + 1) ↦ Finsupp.single i (n : ℕ))
    ((Finsupp.single_injective i).comp Fin.val_injective)).fintype_card_le_finrank
  rw [Fintype.card_fin] at h; omega

private lemma exists_X_pow_mem_of_hasFinite_aux {k σ : Type*} [Field k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hfin : HasFiniteMilnorNumber f) (i : σ) :
    ∃ N : ℕ, (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ jacobianIdeal f := by
  have := (hasFiniteMilnorNumber_iff_finite _ f).mp hfin; let μ :=
    Module.finrank k (MilnorAlgebra f)
  obtain ⟨c, hsum, m₀, hm₀⟩ := Fintype.not_linearIndependent_iff.mp (fun hli ↦ by
    have h := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at h; omega :
    ¬ LinearIndependent k (fun m : Fin (μ + 1) ↦ mkMilnor f (MvPolynomial.X i ^ (m : ℕ))))
  let P : MvPolynomial σ k := ∑ m : Fin (μ + 1), MvPolynomial.C (c m) * MvPolynomial.X i ^ (m : ℕ)
  have hP : P ∈ jacobianIdeal f := by
    rw [← mkMilnor_eq_zero_iff]; simpa [P, Algebra.smul_def, algebraMap_eq] using hsum
  have hm_hom (m : Fin (μ + 1)) : (MvPolynomial.C (c m) * MvPolynomial.X i ^
      (m : ℕ)).IsWeightedHomogeneous w ((m : ℕ) * w i) := by
    simpa [smul_eq_mul] using ((isWeightedHomogeneous_X k w i).pow (m : ℕ)).C_mul (c m)
  have hcomp := weightedHomogeneousComponent_mem_jacobianIdeal_of_mem hf hP ((m₀ : ℕ) * w i)
  rw [show weightedHomogeneousComponent w ((m₀ : ℕ) * w i) P =
      MvPolynomial.C (c m₀) * MvPolynomial.X i ^ (m₀ : ℕ) by
    rw [map_sum, Finset.sum_eq_single m₀]; · exact weightedHomogeneousComponent_eq_self (hm_hom m₀)
    · exact fun m _ hm ↦ (hm_hom m).weightedHomogeneousComponent_ne ((m₀ : ℕ) * w i)
        fun heq ↦ hm (Fin.ext (Nat.mul_right_cancel (hw i) heq.symm))
    · exact fun hm ↦ absurd (Finset.mem_univ m₀) hm] at hcomp
  exact ⟨m₀, by
    have hmul := Ideal.mul_mem_left _ (MvPolynomial.C (c m₀)⁻¹) hcomp
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm₀, map_one, one_mul] at hmul⟩

private lemma constantCoeff_pderiv_eq_zero_aux {k σ : Type*} [Field k] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hnontriv : Nontrivial (MilnorAlgebra f)) (j : σ) : constantCoeff (pderiv j f) = 0 := by
  by_contra hc; have hpj := hf.pderiv_nat j
  have hc' : (pderiv j f).coeff 0 ≠ 0 := by simpa [constantCoeff_eq] using hc
  have hd0 : d - w j = 0 := by have := hpj hc'; rw [map_zero] at this; exact this.symm
  have htop : jacobianIdeal f = ⊤ := Ideal.eq_top_of_isUnit_mem _ (derivation_mem_jacobianIdeal _
    f j) (eq_C_coeff_zero_of_isWeightedHomog hw (hd0 ▸ hpj) ▸ (IsUnit.mk0 _ hc').map MvPolynomial.C)
  exact one_ne_zero ((map_one (mkMilnor f)).symm.trans
    ((mkMilnor_eq_zero_iff (D := pderiv (R := k))).mpr (by
      change (1 : MvPolynomial σ k) ∈ jacobianIdeal f; rw [htop]; trivial)))

private lemma weight_lt_deg_of_hasFinite_nontrivial_aux {k σ : Type*} [Field k] [Finite σ] {w : σ →
    ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hfin
    : HasFiniteMilnorNumber f) (hnontriv : Nontrivial (MilnorAlgebra f)) (i : σ) : w i < d := by
  classical
  cases nonempty_fintype σ; by_contra hnot; have hle : d ≤ w i := Nat.le_of_not_lt hnot
  have hm_zero (m : σ →₀ ℕ) (hm : m ∈ f.support) : m i = 0 := by
    by_contra hmi; have hwt : Finsupp.weight w m = d := hf (mem_support_iff.mp hm)
    have hle_sum : m i * w i ≤ d := by
      rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa [smul_eq_mul] using Finset.single_le_sum (f := fun j ↦ m j * w j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hwi : w i = d := le_antisymm ((Nat.le_mul_of_pos_left _
      (Nat.pos_of_ne_zero hmi)).trans hle_sum) hle
    have hmi1 : m i = 1 :=
      Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by omega) (hw i)) (Nat.pos_of_ne_zero hmi)
    have hsingle : Finsupp.single i 1 = m := Finsupp.ext fun j ↦ by
      by_cases hji : j = i; · simp [hji, hmi1]
      · simp only [Finsupp.single_eq_of_ne hji]; by_contra hmj
        have := Nat.mul_pos (Nat.pos_of_ne_zero (Ne.symm hmj)) (hw j)
        have hs : m i * w i + m j * w j ≤ d := by
          rw [← hwt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
          simpa [smul_eq_mul] using (by
            rw [← Finset.sum_pair (f := fun x ↦ m x * w x) (Ne.symm hji)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ ↦ Nat.zero_le _) : m i * w i + m j * w j ≤ ∑ x, m x * w x)
        rw [hwi, hmi1] at hs; omega
    have hc0 := constantCoeff_pderiv_eq_zero_aux hw hf hnontriv i
    rw [constantCoeff_eq, MvPolynomial.coeff_pderiv, zero_add, hsingle] at hc0
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at hc0
    exact (mem_support_iff.mp hm) hc0
  obtain ⟨N, hN⟩ := exists_X_pow_mem_of_hasFinite_aux hw hf hfin i
  have hkill : jacobianIdeal f ≤ RingHom.ker (aeval (Pi.single i (1 : k))).toRingHom := by
    rw [mvPolynomial_jacobianIdeal_def, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    change aeval (Pi.single i (1 : k)) (pderiv j f) = 0; rw [(pderiv j f).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_ne : m ≠ 0 := fun h0 ↦ (mem_support_iff.mp hm)
      (h0 ▸ by simpa [constantCoeff_eq] using constantCoeff_pderiv_eq_zero_aux hw hf hnontriv j)
    have hmi : m i = 0 := by
      have h0 := hm_zero _ (mem_support_iff.mpr <| left_ne_zero_of_mul <| by
        rwa [mem_support_iff, MvPolynomial.coeff_pderiv] at hm)
      simp only [Finsupp.coe_add, Pi.add_apply] at h0; omega
    obtain ⟨r, hr⟩ := Finsupp.ne_iff.mp hm_ne; rw [MvPolynomial.aeval_monomial, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hr), mul_zero]
    simp [show r ≠ i from fun h ↦ hr (h ▸ hmi), zero_pow hr]
  have hev0 := hkill hN; simp at hev0

private lemma mvPowerSeries_fin_regular_and_dim (k : Type*) [Field k] (n : ℕ) : IsRegularLocalRing
    (MvPowerSeries (Fin n) k) ∧ ringKrullDim (MvPowerSeries (Fin n) k) = (n : WithBot ℕ∞) := by
  induction n with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv
    exact ⟨IsRegularLocalRing.of_ringEquiv e.symm,
      (ringKrullDim_eq_of_ringEquiv e).trans (by simp [ringKrullDim_eq_zero_of_field])⟩
  | succ n ih =>
    have := ih.1; let e := (MvPowerSeries.finSuccEquiv k n).toRingEquiv
    have := TauCeti.PowerSeries.isRegularLocalRing (R := MvPowerSeries (Fin n) k)
    exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, by rw [ringKrullDim_eq_of_ringEquiv e,
      PowerSeries.ringKrullDim_of_isNoetherianRing, ih.2, Nat.cast_succ]⟩

private lemma exists_poly_weightedComponent_eq_of_mem_span_coe {k σ τ : Type*} [Field k]
    [Finite σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i) (gs : τ → MvPolynomial σ k) {p : MvPolynomial σ k}
    (hp : (p : MvPowerSeries σ k) ∈ Ideal.span (Set.range fun j ↦ (gs j : MvPowerSeries σ k)))
    (n : ℕ) : ∃ Q : MvPolynomial σ k, Q ∈ Ideal.span (Set.range gs) ∧
      weightedHomogeneousComponent w n p = weightedHomogeneousComponent w n Q := by
  classical
  cases nonempty_fintype σ
  obtain ⟨q, hq⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hp
  let sN := (Finsupp.finite_of_nat_weight_le w (fun s ↦ (hw s).ne') n).toFinset
  have hsN_lower : IsLowerSet (sN : Set (σ →₀ ℕ)) := fun a b hab ha ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha ⊢
    exact (by rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum]; exact Finset.sum_le_sum fun s _ ↦
      Nat.mul_le_mul_right (w s) (hab s) : Finsupp.weight w b ≤ Finsupp.weight w a).trans ha
  refine ⟨q.sum fun j s ↦ MvPowerSeries.truncFinset k sN s * gs j,
    Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩), ?_⟩
  ext d; simp only [MvPolynomial.coeff_weightedHomogeneousComponent]; split_ifs with hwd
  · have hd_sN : d ∈ sN := (Set.Finite.mem_toFinset _).mpr hwd.le
    have hcoeff_ps : MvPowerSeries.coeff d (p : MvPowerSeries σ k) = MvPowerSeries.coeff d
        (q.sum fun j s ↦ s * (gs j : MvPowerSeries σ k)) := by
      simpa [Finsupp.sum, smul_eq_mul] using congrArg (MvPowerSeries.coeff d) hq.symm
    rw [← MvPolynomial.coeff_coe, hcoeff_ps, Finsupp.sum, map_sum]
    simp only [Finsupp.sum, MvPolynomial.coeff_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
    rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]; refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab; by_cases hb : b ∈ (gs j).support
    · have ha_mem : a ∈ sN := hsN_lower (by rw [← hab]; exact le_add_right le_rfl) hd_sN
      rw [MvPowerSeries.coeff_truncFinset, ite_eq_left_iff.mpr fun h ↦ absurd ha_mem h,
        MvPolynomial.coeff_coe]
    · simp [notMem_support_iff.mp hb]
  · rfl

private lemma isWeaklyRegular_of_coe_mvPowerSeries_aux {k σ : Type*} [Field k] [Finite σ] {w : σ →
    ℕ} (hw : ∀ i, 0 < w i) {gs : List (MvPolynomial σ k)} (hhom : ∀ g ∈ gs, ∃ m : ℕ,
    g.IsWeightedHomogeneous w m) (hreg : IsWeaklyRegular (MvPowerSeries σ k) (gs.map
    coeToMvPowerSeries.ringHom)) : IsWeaklyRegular (MvPolynomial σ k) gs := by
  classical
  cases nonempty_fintype σ; let := weightedGradedAlgebra k w
  let ι := coeToMvPowerSeries.ringHom (σ := σ) (R := k)
  rw [isWeaklyRegular_iff] at hreg ⊢; intro i hi; have hreg_i := hreg i (by simpa using hi)
  rw [Ideal.smul_eq_mul, Ideal.mul_top, List.getElem_map, ← List.map_take, ← Ideal.map_ofList]
    at hreg_i
  rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]; intro p hp
  have hp_mem : (gs[i] : MvPowerSeries σ k) • (p : MvPowerSeries σ k) ∈
      Ideal.map ι (Ideal.ofList (gs.take i)) := by
    rw [smul_eq_mul, ← coeToMvPowerSeries.ringHom_apply, ← coeToMvPowerSeries.ringHom_apply,
      ← map_mul]; exact Ideal.mem_map_of_mem _ (by simpa [smul_eq_mul] using hp)
  have hp_ps := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hreg_i _ hp_mem
  let rs := gs.take i
  choose deg hdeg using fun j : Fin rs.length ↦ hhom _ (List.mem_of_mem_take (List.getElem_mem j.2))
  have hI_eq := Ideal.ofList_eq_span_range_getElem rs
  have hI_hom : (Ideal.ofList rs).IsHomogeneous (weightedHomogeneousSubmodule k w) :=
    hI_eq ▸ Ideal.homogeneous_span _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨deg j, hdeg j⟩)
  rw [show Ideal.map ι (Ideal.ofList rs) = Ideal.span (Set.range fun j : Fin rs.length ↦
      (rs[j] : MvPowerSeries σ k)) by rw [hI_eq, Ideal.map_span]; congr 1; ext q; simp [ι]]
    at hp_ps
  rw [mem_iff_weightedHomogeneousComponent_mem k w hI_hom]; intro n
  obtain ⟨Q, hQ, hcomp⟩ :=
    exists_poly_weightedComponent_eq_of_mem_span_coe hw (fun j : Fin rs.length ↦ rs[j]) hp_ps n
  rw [hcomp]; exact weightedHomogeneousComponent_mem_of_mem k w hI_hom (hI_eq ▸ hQ) n

private lemma mvPowerSeries_jacobianIdeal_coe {k σ : Type*} [CommRing k] (f : MvPolynomial σ k) :
    MvPowerSeries.jacobianIdeal (f : MvPowerSeries σ k) = Ideal.span (Set.range fun j : σ ↦
      ((pderiv j f : MvPolynomial σ k) : MvPowerSeries σ k)) := by
  change RingTheory.jacobianIdeal (MvPowerSeries.pderiv (R := k)) _ = _
  rw [RingTheory.jacobianIdeal_def]; congr 1; ext q; simp [MvPowerSeries.pderiv_coe]

private lemma map_jacobianIdeal_coe {k σ : Type*} [CommRing k] (f : MvPolynomial σ k) :
    Ideal.map coeToMvPowerSeries.ringHom (jacobianIdeal f) =
      MvPowerSeries.jacobianIdeal (f : MvPowerSeries σ k) := by
  rw [mvPolynomial_jacobianIdeal_def, Ideal.map_span, mvPowerSeries_jacobianIdeal_coe]
  congr 1; ext q; simp

private lemma isWeaklyRegular_pderiv_of_equiv_aux {k σ : Type*} [Field k] [Fintype σ] {w : σ → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d) (hfin :
    HasFiniteMilnorNumber f) (hnontriv : Nontrivial (MilnorAlgebra f)) (e : Fin (Fintype.card σ) ≃
    σ) : IsWeaklyRegular (MvPolynomial σ k) (List.ofFn fun i : Fin (Fintype.card σ) ↦ pderiv (e i)
    f) := by
  classical
  refine isWeaklyRegular_of_coe_mvPowerSeries_aux hw (fun g hg ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg; exact ⟨d - w (e i), hf.pderiv_nat (e i)⟩) ?_
  let g_ps : Fin (Fintype.card σ) → MvPowerSeries σ k := fun i ↦ (pderiv (e i) f : _)
  rw [List.map_ofFn]
  have hsp : MvPowerSeries.jacobianIdeal (f : MvPowerSeries σ k) = Ideal.span (Set.range g_ps) :=
    mvPowerSeries_jacobianIdeal_coe f ▸ congrArg Ideal.span (Set.ext fun x ↦
      ⟨fun ⟨s, hs⟩ ↦ ⟨e.symm s, by simpa [g_ps] using hs⟩, fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩⟩)
  have hrad : maximalIdeal (MvPowerSeries σ k) ≤ (Ideal.span (Set.range g_ps)).radical := by
    rw [MvPowerSeries.maximalIdeal_eq_span_X, Ideal.span_le]; rintro _ ⟨j, rfl⟩
    obtain ⟨Nj, hNj⟩ := exists_X_pow_mem_of_hasFinite_aux hw hf hfin j
    exact ⟨Nj, by rw [← hsp, ← map_jacobianIdeal_coe f]; simpa using
      Ideal.mem_map_of_mem coeToMvPowerSeries.ringHom hNj⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  obtain ⟨_, hDim0⟩ := mvPowerSeries_fin_regular_and_dim k (Fintype.card σ)
  let eFin := (MvPowerSeries.renameEquiv k (Fintype.equivFin σ).symm).toRingEquiv
  have := IsRegularLocalRing.of_ringEquiv eFin
  have hmax : ∀ r ∈ List.ofFn g_ps, r ∈ maximalIdeal (MvPowerSeries σ k) := fun r hr ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    rw [MvPowerSeries.maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, ← constantCoeff_eq]
    exact constantCoeff_pderiv_eq_zero_aux hw hf hnontriv (e i)
  have hrad2 : maximalIdeal (MvPowerSeries σ k) ≤ (Ideal.ofList (List.ofFn g_ps) ⊔
      Module.annihilator (MvPowerSeries σ k) (MvPowerSeries σ k)).radical := by
    rw [Ideal.ofList_ofFn]; exact fun x hx ↦ ⟨N, Ideal.mem_sup_left (hN (Ideal.pow_mem_pow hx N))⟩
  exact (TauCeti.IsRegularLocalRing.isCohenMacaulay.isRegular_of_le_radical hmax hrad2 (by
    rw [List.length_ofFn, Module.supportDim_self_eq_ringKrullDim,
      (ringKrullDim_eq_of_ringEquiv eFin.symm).trans hDim0])).toIsWeaklyRegular

private lemma span_X_pow_le_of_forall_mem {k σ : Type*} [CommRing k] [Fintype σ] {I : Ideal
    (MvPolynomial σ k)} {N : ℕ} (hmem : ∀ i : σ, (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ I) :
    Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) ^ (Fintype.card σ * N + 1) ≤ I
    := by
  intro p hp; rw [p.as_sum]; refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hdeg := (mem_pow_idealOfVars_iff (Fintype.card σ * N + 1) p).mp hp d hd
  obtain ⟨i, hi⟩ : ∃ i : σ, N ≤ d i := by
    by_contra! hlt
    have : d.degree ≤ Fintype.card σ * N := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hlt i).le
    omega
  simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)] using
    Ideal.mul_mem_left _ (MvPolynomial.monomial (d - Finsupp.single i N) (p.coeff d)) (hmem i)

/-- Canonical isomorphism `MvPolynomial.MilnorAlgebra f ≃ₐ[k] MvPowerSeries.MilnorAlgebra f`. -/
noncomputable def mvPolynomialMilnorAlgebraEquivMvPowerSeries {k σ : Type*} [Field k] [Finite σ]
    {f : MvPolynomial σ k} (hpow : ∀ i : σ, ∃ N : ℕ,
      (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ MvPolynomial.jacobianIdeal f) :
    MvPolynomial.MilnorAlgebra f ≃ₐ[k] MvPowerSeries.MilnorAlgebra (f : MvPowerSeries σ k) :=
  let _ := Classical.decEq σ; let _ := Fintype.ofFinite σ
  let N (i : σ) := Classical.choose (hpow i); let N₀ := Finset.univ.sup N + 1
  let M : ℕ := Fintype.card σ * N₀ + 1; let fps : MvPowerSeries σ k := f
  let fwd := liftMilnor (pderiv (R := k)) f
    ((MvPowerSeries.mkMilnor fps).comp (coeToMvPowerSeries.algHom k)) fun i ↦ by
      change MvPowerSeries.mkMilnor fps ((pderiv i f : MvPolynomial σ k) : MvPowerSeries σ k) = 0
      rw [← MvPowerSeries.pderiv_coe]; exact mkMilnor_derivation _ _ i
  have hN₀_mem (i : σ) : (MvPolynomial.X i : MvPolynomial σ k) ^ N₀ ∈ jacobianIdeal f := by
    rw [show N₀ = (N₀ - N i) + N i by have := (Finset.le_sup (Finset.mem_univ i) : N i ≤ _); omega,
      pow_add]; exact Ideal.mul_mem_left _ _ (Classical.choose_spec (hpow i))
  have hfwd_mk (Q) : fwd (mkMilnor f Q) = MvPowerSeries.mkMilnor fps Q := liftMilnor_mkMilnor ..
  AlgEquiv.ofBijective fwd ⟨fun {x y} hxy ↦ by
    rw [← sub_eq_zero, ← map_sub] at hxy; rw [← sub_eq_zero]
    obtain ⟨P, hP⟩ := mkMilnor_surjective (pderiv (R := k)) f (x - y)
    rw [← hP] at hxy ⊢; change fwd (mkMilnor f P) = 0 at hxy; rw [hfwd_mk] at hxy
    have hmem_ps : (P : MvPowerSeries σ k) ∈ MvPowerSeries.jacobianIdeal fps :=
      (mkMilnor_eq_zero_iff (D := MvPowerSeries.pderiv (R := k))).mp hxy
    rw [mvPowerSeries_jacobianIdeal_coe, Finsupp.mem_ideal_span_range_iff_exists_finsupp] at hmem_ps
    obtain ⟨q, hq⟩ := hmem_ps
    let Qpoly := q.sum fun i s ↦ MvPowerSeries.truncTotal M s * pderiv i f
    have hR_vars : ((P - Qpoly : MvPolynomial σ k) : MvPowerSeries σ k) ∈
        MvPowerSeries.varsIdeal σ k ^ M := by
      let c := coeToMvPowerSeries.ringHom (σ := σ) (R := k)
      have hcP : c P = q.sum fun i s ↦ s * c (pderiv i f) := by
        simpa [c, Finsupp.sum, smul_eq_mul] using hq.symm
      have hcQ : c Qpoly = q.sum fun i s ↦ c (MvPowerSeries.truncTotal M s) * c (pderiv i f) := by
        simp [c, Qpoly, Finsupp.sum]
      rw [show ((P - Qpoly : MvPolynomial σ k) : MvPowerSeries σ k) = c P - c Qpoly from
          map_sub c P Qpoly, hcP, hcQ, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
        (MvPowerSeries.sub_truncTotal_mem_varsIdeal_pow (q i) M)
    have hR_mem : P - Qpoly ∈ jacobianIdeal f := span_X_pow_le_of_forall_mem hN₀_mem
      ((mem_pow_idealOfVars_iff M _).mpr fun e he ↦ by_contra fun hlt ↦ mem_support_iff.mp he (by
        simpa only [MvPolynomial.coeff_coe] using
          MvPowerSeries.coeff_eq_zero_of_mem_varsIdeal_pow hR_vars e (not_le.mp hlt)))
    exact (mkMilnor_eq_zero_iff (D := pderiv (R := k))).mpr ((sub_add_cancel P Qpoly) ▸
      add_mem hR_mem (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _
        (derivation_mem_jacobianIdeal _ f i))),
  fun y ↦ by
    obtain ⟨φ, rfl⟩ := mkMilnor_surjective (MvPowerSeries.pderiv (R := k)) fps y
    let P : MvPolynomial σ k := ∑ m : ∀ _ : σ, Fin N₀,
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)) φ •
        ∏ i : σ, MvPolynomial.X i ^ (m i : ℕ)
    refine ⟨mkMilnor f P, ?_⟩; rw [hfwd_mk, eq_comm, mkMilnor_eq_iff]
    have hspan_le : Ideal.span (Set.range fun i : σ ↦
        (MvPowerSeries.X i : MvPowerSeries σ k) ^ N₀) ≤ MvPowerSeries.jacobianIdeal fps := by
      rw [Ideal.span_le, Set.range_subset_iff]; intro i; rw [← map_jacobianIdeal_coe]
      simpa using Ideal.mem_map_of_mem (coeToMvPowerSeries.ringHom (σ := σ) (R := k)) (hN₀_mem i)
    rw [show (P : MvPowerSeries σ k) = ∑ m : ∀ _ : σ, Fin N₀,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (m i : ℕ)) φ •
          ∏ i : σ, (MvPowerSeries.X i : MvPowerSeries σ k) ^ (m i : ℕ) by
      change coeToMvPowerSeries.algHom k P = _; simp [P]]
    exact hspan_le (MvPowerSeries.sub_sum_box_mem_span_X_pow (fun _ : σ ↦ N₀) φ)⟩

theorem mvPolynomialMilnorAlgebraEquivMvPowerSeries_def {k σ : Type*} [Field k] [Finite σ]
    {f : MvPolynomial σ k} (hpow : ∀ i : σ, ∃ N : ℕ,
      (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ MvPolynomial.jacobianIdeal f)
    (p : MvPolynomial σ k) :
    mvPolynomialMilnorAlgebraEquivMvPowerSeries hpow (MvPolynomial.mkMilnor f p) =
      MvPowerSeries.mkMilnor (f : MvPowerSeries σ k) (p : MvPowerSeries σ k) :=
  liftMilnor_mkMilnor _ _ _ _ p

@[simp] theorem mvPolynomialMilnorAlgebraEquivMvPowerSeries_mkMilnor {k σ : Type*} [Field k]
    [Finite σ] {f : MvPolynomial σ k} (hpow : ∀ i : σ, ∃ N : ℕ,
      (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ MvPolynomial.jacobianIdeal f)
    (p : MvPolynomial σ k) :
    mvPolynomialMilnorAlgebraEquivMvPowerSeries hpow (MvPolynomial.mkMilnor f p) =
      MvPowerSeries.mkMilnor (f : MvPowerSeries σ k) (p : MvPowerSeries σ k) :=
  mvPolynomialMilnorAlgebraEquivMvPowerSeries_def hpow p

private lemma exists_X_pow_mem_of_mvPowerSeries_hasFinite {k σ : Type*} [Field k] [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d)
    (hfin : MvPowerSeries.HasFiniteMilnorNumber (f : MvPowerSeries σ k)) (i : σ) :
    ∃ N : ℕ, (MvPolynomial.X i : MvPolynomial σ k) ^ N ∈ jacobianIdeal f := by
  classical
  cases nonempty_fintype σ
  have := MvPowerSeries.instModuleFiniteResidueField (k := k) (σ := σ)
  obtain ⟨N, _, hN⟩ := (milnorNumber_lt_top_iff_exists_maximalIdeal_pow_le _
    (f : MvPowerSeries σ k)).mp ((MvPowerSeries.hasFiniteMilnorNumber_def _).mp hfin)
  have hmem_ps : ((MvPolynomial.X i ^ N : MvPolynomial σ k) : MvPowerSeries σ k) ∈
      Ideal.span (Set.range fun j : σ ↦ ((pderiv j f : MvPolynomial σ k) : MvPowerSeries σ k)) := by
    rw [← mvPowerSeries_jacobianIdeal_coe, MvPolynomial.coe_pow, MvPolynomial.coe_X]
    exact hN (Ideal.pow_mem_pow (by simp [MvPowerSeries.maximalIdeal_eq_ker_constantCoeff]) N)
  obtain ⟨_, _, hcomp⟩ :=
    exists_poly_weightedComponent_eq_of_mem_span_coe hw (fun j : σ ↦ pderiv j f) hmem_ps (N * w i)
  refine ⟨N, ?_⟩; rw [← (by simpa [smul_eq_mul] using (isWeightedHomogeneous_X k w i).pow N :
    ((MvPolynomial.X i : MvPolynomial σ k) ^ N).IsWeightedHomogeneous w
      (N * w i)).weightedHomogeneousComponent_same, hcomp]
  exact weightedHomogeneousComponent_mem_jacobianIdeal_of_mem hf
    (by rwa [mvPolynomial_jacobianIdeal_def]) (N * w i)

/-- For positive-weight weighted-homogeneous `f`, `μ(f_ps) = μ(f_poly)`. -/
theorem mvPowerSeries_milnorNumber_eq_mvPolynomial_of_hasFinite {k σ : Type*} [Field k] [Finite σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : MvPolynomial.HasFiniteMilnorNumber f) :
    MvPowerSeries.milnorNumber (f : MvPowerSeries σ k) = MvPolynomial.milnorNumber f := by
  rw [MvPolynomial.milnorNumber_def, MvPowerSeries.milnorNumber_def]
  exact (mvPolynomialMilnorAlgebraEquivMvPowerSeries
    (exists_X_pow_mem_of_hasFinite_aux hw hf hfin)).symm.toLinearEquiv.length_eq

/-- For positive weights, `HasFiniteMilnorNumber` agrees on `k[X]` and `k⟦X⟧`. -/
theorem mvPowerSeries_hasFiniteMilnorNumber_iff_mvPolynomial_of_isWeightedHomogeneous {k σ : Type*}
    [Field k] [Finite σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k} (hf :
    f.IsWeightedHomogeneous w d) : MvPowerSeries.HasFiniteMilnorNumber (f : MvPowerSeries σ k) ↔
    MvPolynomial.HasFiniteMilnorNumber f := by
  refine ⟨fun hps ↦ ?_, fun hpoly ↦ ?_⟩
  · have hlen : milnorNumber f = MvPowerSeries.milnorNumber (f : MvPowerSeries σ k) := by
      rw [MvPolynomial.milnorNumber_def, MvPowerSeries.milnorNumber_def]
      exact (mvPolynomialMilnorAlgebraEquivMvPowerSeries
        (exists_X_pow_mem_of_mvPowerSeries_hasFinite hw hf hps)).toLinearEquiv.length_eq
    rwa [MvPolynomial.hasFiniteMilnorNumber_def, hlen, ← MvPowerSeries.hasFiniteMilnorNumber_def]
  · rw [MvPowerSeries.hasFiniteMilnorNumber_def,
      mvPowerSeries_milnorNumber_eq_mvPolynomial_of_hasFinite hw hf hpoly]
    exact (MvPolynomial.hasFiniteMilnorNumber_def _).mp hpoly

private lemma exists_weight_eq_deg_of_subsingleton_strict {k σ : Type*} [Field k] {w : σ → ℕ}
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsWeightedHomogeneous w d)
    (hsub : Subsingleton (MilnorAlgebra f)) : ∃ i₀ : σ, d = w i₀ := by
  have h1 := (mkMilnor_eq_zero_iff (D := pderiv (R := k))).mp (Subsingleton.elim (mkMilnor f 1) 0)
  rw [RingTheory.jacobianIdeal_def, Finsupp.mem_ideal_span_range_iff_exists_finsupp] at h1
  obtain ⟨q, hq⟩ := h1; have h0 := congrArg constantCoeff hq
  rw [map_one, Finsupp.sum, map_sum] at h0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : σ, constantCoeff (q i₀ • pderiv i₀ f) ≠ 0 := by
    by_contra! hall; exact one_ne_zero (h0.symm.trans (Finset.sum_eq_zero fun i _ ↦ hall i))
  rw [smul_eq_mul, map_mul, constantCoeff_eq] at hi₀; have hp_c0 := right_ne_zero_of_mul hi₀
  have hwt := hf.pderiv_nat i₀ hp_c0; rw [map_zero] at hwt
  have hle : w i₀ ≤ d := by
    by_contra! hlt; exact (fun h0' ↦ by simp [h0'] at hp_c0) (pderiv_eq_zero_of_lt_weight hf hlt)
  exact ⟨i₀, by omega⟩

/-- **Milnor–Orlik dimension formula**: `((milnorNumber f).toNat : ℚ) = ∏ i, (d / w i - 1)`. -/
theorem weightedHomogeneous_milnorFormula_prod {k σ : Type*} [Field k] [Fintype σ]
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : MvPolynomial.HasFiniteMilnorNumber f) :
    ((MvPolynomial.milnorNumber f).toNat : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) := by
  have := (hasFiniteMilnorNumber_iff_finite _ f).mp hfin
  rw [show (milnorNumber f).toNat = Module.finrank k (MilnorAlgebra f) by
    rw [MvPolynomial.milnorNumber_def, Module.length_eq_finrank]; rfl]
  rcases subsingleton_or_nontrivial (MilnorAlgebra f) with hsub | hnontriv
  · rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, eq_comm]
    obtain ⟨i₀, hi₀⟩ := exists_weight_eq_deg_of_subsingleton_strict hf hsub
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hi₀, div_self (Nat.cast_ne_zero.mpr (hw i₀).ne'), sub_self])
  · have hlt := weight_lt_deg_of_hasFinite_nontrivial_aux hw hf hfin hnontriv
    let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
    have hI : Ideal.span (Set.range fun j ↦ pderiv (e j) f) = jacobianIdeal f :=
      mvPolynomial_jacobianIdeal_def f ▸ congrArg Ideal.span (Set.ext fun x ↦
        ⟨fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩, fun ⟨s, hs⟩ ↦ ⟨e.symm s, by simpa using hs⟩⟩)
    have hdim := weightedArtinianCompleteIntersection_finrank hw (fun j ↦ hf.pderiv_nat (e j))
      (isWeaklyRegular_pderiv_of_equiv_aux hw hf hfin hnontriv e)
    have hprod_eq : (∏ j : Fin (Fintype.card σ), ((d - w (e j) : ℕ) : ℚ)) =
        ∏ i : σ, ((d : ℚ) - (w i : ℚ)) := by
      rw [Fintype.prod_equiv e _ (fun i ↦ ((d - w i : ℕ) : ℚ)) fun _ ↦ rfl]
      exact Finset.prod_congr rfl fun i _ ↦ Nat.cast_sub (hlt i).le
    rw [(quotientEquivMilnorAlgebra hI).toLinearEquiv.finrank_eq, hprod_eq,
      ← Finset.prod_div_distrib] at hdim
    rw [hdim]; exact Finset.prod_congr rfl fun i _ ↦
      by rw [sub_div, div_self (Nat.cast_ne_zero.mpr (hw i).ne')]

/-- In char. zero, positive-degree weighted-homogeneous `f` has `μ = τ = μ_ps = ∏ (d/w_i - 1)`. -/
theorem weightedHomogeneous_milnor_tjurina_powerSeries_eq {k σ : Type*} [Field k] [CharZero k]
    [Fintype σ] {w : σ → ℕ} (hw : ∀ i, 0 < w i) {d : ℕ} (hd : 0 < d) {f : MvPolynomial σ k}
    (hf : f.IsWeightedHomogeneous w d) (hfin : MvPolynomial.HasFiniteMilnorNumber f) :
    ((MvPolynomial.milnorNumber f).toNat : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) ∧
      ((MvPolynomial.tjurinaNumber f).toNat : ℚ) = ∏ i : σ, ((d : ℚ) / (w i : ℚ) - 1) ∧
      MvPowerSeries.milnorNumber (f : MvPowerSeries σ k) = MvPolynomial.milnorNumber f := by
  refine ⟨weightedHomogeneous_milnorFormula_prod hw hf hfin, ?_,
    mvPowerSeries_milnorNumber_eq_mvPolynomial_of_hasFinite hw hf hfin⟩
  rw [MvPolynomial.tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hf
    (Nat.cast_ne_zero.mpr hd.ne')]
  exact weightedHomogeneous_milnorFormula_prod hw hf hfin

/-- **Weighted Brieskorn–Pham product formula** for both polynomials and formal power series. -/
theorem brieskornPham_weightedMilnorFormula_prod {k : Type*} [Field k] {n : ℕ} {w a : Fin n → ℕ}
    (hw : ∀ i, 0 < w i) {d : ℕ} (hda : ∀ i, w i * a i = d) (ha₀ : ∀ i, (a i : k) ≠ 0)
    : ((MvPolynomial.milnorNumber (MvPolynomial.brieskornPham a : MvPolynomial (Fin n) k)).toNat :
    ℚ) = ∏ i : Fin n, ((d : ℚ) / (w i : ℚ) - 1) ∧ ((MvPowerSeries.milnorNumber
    (MvPowerSeries.brieskornPham a : MvPowerSeries (Fin n) k)).toNat : ℚ) = ∏ i : Fin n, ((d : ℚ) /
    (w i : ℚ) - 1) := by
  have hai (i : Fin n) : 1 ≤ a i :=
    Nat.pos_of_ne_zero fun h0 ↦ ha₀ i (by simp [h0])
  have hprod : (∏ i : Fin n, ((a i - 1 : ℕ) : ℚ)) = ∏ i : Fin n, ((d : ℚ) / (w i : ℚ) - 1) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (hai i), Nat.cast_one, ← (by exact_mod_cast hda i :
        (w i : ℚ) * (a i : ℚ) = (d : ℚ)), mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hw i).ne')]
  exact ⟨by rw [MvPolynomial.milnorNumber_brieskornPham a ha₀, ← Nat.cast_prod,
      ENat.toNat_natCast, Nat.cast_prod, hprod],
    by rw [MvPowerSeries.milnorNumber_brieskornPham a ha₀, ← Nat.cast_prod,
      ENat.toNat_natCast, Nat.cast_prod, hprod]⟩
end WeightedCompleteIntersectionHilbert
/-! ### 3. Algebraic Sebastiani–Thom Tensor Decompositions -/
section SebastianiThomUnified
/-- **Sebastiani–Thom Milnor algebra multiplicativity** for `milnorNumber` and `finrank`. -/
theorem sebastianiThom_milnorAlgebra_tensorMul {σ₁ σ₂ k : Type*} [Field k] (f : MvPolynomial σ₁ k)
    (g : MvPolynomial σ₂ k) : MvPolynomial.milnorNumber (MvPolynomial.sebastianiThomJoin f g) =
    MvPolynomial.milnorNumber f * MvPolynomial.milnorNumber g ∧ Module.finrank k
    (MvPolynomial.MilnorAlgebra (MvPolynomial.sebastianiThomJoin f g)) = Module.finrank k
    (MvPolynomial.MilnorAlgebra f) * Module.finrank k (MvPolynomial.MilnorAlgebra g) :=
  ⟨MvPolynomial.milnorNumber_sebastianiThomJoin f g, by
    rw [← (MvPolynomial.sebastianiThomAlgEquiv f g).toLinearEquiv.finrank_eq,
      Module.finrank_tensorProduct]⟩

/-- **Formal power series Sebastiani–Thom Milnor and dimension multiplicativity**. -/
theorem mvPowerSeries_sebastianiThom_milnorMul {σ₁ σ₂ k : Type*} [Field k] [Finite σ₁] [Finite σ₂]
    {f : MvPowerSeries σ₁ k} {g : MvPowerSeries σ₂ k} (hf : MvPowerSeries.HasFiniteMilnorNumber f)
    (hg : MvPowerSeries.HasFiniteMilnorNumber g) : MvPowerSeries.milnorNumber
    (MvPowerSeries.sebastianiThomJoin f g) = MvPowerSeries.milnorNumber f *
    MvPowerSeries.milnorNumber g ∧ Module.finrank k (MvPowerSeries.MilnorAlgebra
    (MvPowerSeries.sebastianiThomJoin f g)) = Module.finrank k (MvPowerSeries.MilnorAlgebra f) *
    Module.finrank k (MvPowerSeries.MilnorAlgebra g) :=
  ⟨MvPowerSeries.milnorNumber_sebastianiThomJoin hf hg, by
    rw [← (MvPowerSeries.sebastianiThomAlgEquiv hf hg).toLinearEquiv.finrank_eq,
      Module.finrank_tensorProduct]⟩
section
open MvPolynomial
private lemma isWeightedHomogeneous_rename_scale {σ τ k : Type*} [CommSemiring k] (ι : σ → τ)
    {w₀ : σ → ℕ} {w : τ → ℕ} {c d : ℕ} (hw : ∀ i, w (ι i) = c * w₀ i) {p : MvPolynomial σ k}
    (hp : p.IsWeightedHomogeneous w₀ d) : (rename ι p).IsWeightedHomogeneous w (c * d) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp [isWeightedHomogeneous_zero]
  | add _ _ _ _ ihp ihq => rw [map_add]; exact ihp.add ihq
  | monomial e r he =>
    rw [rename_monomial]; refine isWeightedHomogeneous_monomial w _ r ?_
    rw [Finsupp.weight_apply] at he ⊢
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul]), ← he,
      Finsupp.mul_sum]
    exact Finsupp.sum_congr fun i _ ↦ by rw [hw i]; simp [smul_eq_mul, mul_left_comm]

/-- Weighted homogeneity is preserved under `MvPolynomial.sebastianiThomJoin`. -/
theorem isWeightedHomogeneous_sebastianiThomJoin {σ₁ σ₂ k : Type*} [CommSemiring k]
    {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {d₁ d₂ : ℕ} {f : MvPolynomial σ₁ k} {g : MvPolynomial σ₂ k}
    (hf : f.IsWeightedHomogeneous w₁ d₁) (hg : g.IsWeightedHomogeneous w₂ d₂) :
    (MvPolynomial.sebastianiThomJoin f g).IsWeightedHomogeneous
      (Sum.elim (fun i ↦ d₂ * w₁ i) (fun j ↦ d₁ * w₂ j)) (d₁ * d₂) := by
  rw [sebastianiThomJoin_def]
  exact (mul_comm d₁ d₂ ▸ isWeightedHomogeneous_rename_scale Sum.inl (fun _ ↦ rfl) hf).add
    (isWeightedHomogeneous_rename_scale Sum.inr (fun _ ↦ rfl) hg)

/-- Weighted-homogeneous polynomial Tjurina tensor isomorphism. -/
@[expose] noncomputable def mvPolynomialSebastianiThomTjurinaAlgEquiv {σ₁ σ₂ k : Type*} [Field k]
    [Finite σ₁] [Finite σ₂] {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {d₁ d₂ : ℕ}
    {f : MvPolynomial σ₁ k} {g : MvPolynomial σ₂ k} (hf : f.IsWeightedHomogeneous w₁ d₁)
    (hg : g.IsWeightedHomogeneous w₂ d₂) (hd₁ : (d₁ : k) ≠ 0) (hd₂ : (d₂ : k) ≠ 0) :
    MvPolynomial.TjurinaAlgebra f ⊗[k] MvPolynomial.TjurinaAlgebra g ≃ₐ[k]
      MvPolynomial.TjurinaAlgebra (MvPolynomial.sebastianiThomJoin f g) :=
  (Algebra.TensorProduct.congr
    (milnorEquivTjurinaOfWeightedHomogeneous hf (isUnit_iff_ne_zero.mpr hd₁)).symm
    (milnorEquivTjurinaOfWeightedHomogeneous hg (isUnit_iff_ne_zero.mpr hd₂)).symm).trans
    ((sebastianiThomAlgEquiv f g).trans (milnorEquivTjurinaOfWeightedHomogeneous
      (isWeightedHomogeneous_sebastianiThomJoin hf hg)
      (isUnit_iff_ne_zero.mpr (by push_cast; exact mul_ne_zero hd₁ hd₂))))

theorem mvPolynomialSebastianiThomTjurinaAlgEquiv_def {σ₁ σ₂ k : Type*} [Field k] [Finite σ₁]
    [Finite σ₂] {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {d₁ d₂ : ℕ} {f : MvPolynomial σ₁ k} {g : MvPolynomial
    σ₂ k} (hf : f.IsWeightedHomogeneous w₁ d₁) (hg : g.IsWeightedHomogeneous w₂ d₂) (hd₁ : (d₁ : k)
    ≠ 0) (hd₂ : (d₂ : k) ≠ 0) : mvPolynomialSebastianiThomTjurinaAlgEquiv hf hg hd₁ hd₂ =
    (Algebra.TensorProduct.congr (milnorEquivTjurinaOfWeightedHomogeneous hf
    (isUnit_iff_ne_zero.mpr hd₁)).symm (milnorEquivTjurinaOfWeightedHomogeneous hg
    (isUnit_iff_ne_zero.mpr hd₂)).symm).trans ((sebastianiThomAlgEquiv f g).trans
    (milnorEquivTjurinaOfWeightedHomogeneous (isWeightedHomogeneous_sebastianiThomJoin hf hg)
    (isUnit_iff_ne_zero.mpr (by push_cast; exact mul_ne_zero hd₁ hd₂)))) := rfl

@[simp] theorem mvPolynomialSebastianiThomTjurinaAlgEquiv_tmul {σ₁ σ₂ k : Type*} [Field k] [Finite
    σ₁] [Finite σ₂] {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {d₁ d₂ : ℕ} {f : MvPolynomial σ₁ k} {g :
    MvPolynomial σ₂ k} (hf : f.IsWeightedHomogeneous w₁ d₁) (hg : g.IsWeightedHomogeneous w₂ d₂)
    (hd₁ : (d₁ : k) ≠ 0) (hd₂ : (d₂ : k) ≠ 0) (u : MvPolynomial σ₁ k) (v : MvPolynomial σ₂ k) :
    mvPolynomialSebastianiThomTjurinaAlgEquiv hf hg hd₁ hd₂ (MvPolynomial.mkTjurina f u ⊗ₜ[k]
    MvPolynomial.mkTjurina g v) = MvPolynomial.mkTjurina (MvPolynomial.sebastianiThomJoin f g)
    (MvPolynomial.rename Sum.inl u * MvPolynomial.rename Sum.inr v) := by
  have hu : (milnorEquivTjurinaOfWeightedHomogeneous hf (isUnit_iff_ne_zero.mpr hd₁)).symm
      (mkTjurina f u) = mkMilnor f u :=
    (milnorEquivTjurinaOfWeightedHomogeneous hf (isUnit_iff_ne_zero.mpr hd₁)).injective (by simp)
  have hv : (milnorEquivTjurinaOfWeightedHomogeneous hg (isUnit_iff_ne_zero.mpr hd₂)).symm
      (mkTjurina g v) = mkMilnor g v :=
    (milnorEquivTjurinaOfWeightedHomogeneous hg (isUnit_iff_ne_zero.mpr hd₂)).injective (by simp)
  unfold mvPolynomialSebastianiThomTjurinaAlgEquiv
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, hu, hv]
  rw [sebastianiThomAlgEquiv_tmul, milnorEquivTjurinaOfWeightedHomogeneous_apply,
    milnorToTjurina_mkMilnor]

/-- **Weighted-homogeneous Tjurina number multiplicativity (characteristic zero)**. -/
theorem mvPolynomial_tjurinaNumber_sebastianiThomJoin {σ₁ σ₂ k : Type*} [Field k] [CharZero k]
    [Finite σ₁] [Finite σ₂] {w₁ : σ₁ → ℕ} {w₂ : σ₂ → ℕ} {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {f : MvPolynomial σ₁ k} {g : MvPolynomial σ₂ k} (hf : f.IsWeightedHomogeneous w₁ d₁) (hg :
    g.IsWeightedHomogeneous w₂ d₂) : MvPolynomial.tjurinaNumber (MvPolynomial.sebastianiThomJoin f
    g) = MvPolynomial.tjurinaNumber f * MvPolynomial.tjurinaNumber g ∧ Module.finrank k
    (MvPolynomial.TjurinaAlgebra (MvPolynomial.sebastianiThomJoin f g)) = Module.finrank k
    (MvPolynomial.TjurinaAlgebra f) * Module.finrank k (MvPolynomial.TjurinaAlgebra g) := by
  have h1 : (d₁ : k) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have h2 : (d₂ : k) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  have h12 : ((d₁ * d₂ : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hd₁ hd₂).ne'
  exact ⟨by rw [tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hf h1,
      tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous hg h2,
      tjurinaNumber_eq_milnorNumber_of_isWeightedHomogeneous
        (isWeightedHomogeneous_sebastianiThomJoin hf hg) h12, milnorNumber_sebastianiThomJoin],
    by rw [← (mvPolynomialSebastianiThomTjurinaAlgEquiv hf hg h1 h2).toLinearEquiv.finrank_eq,
      Module.finrank_tensorProduct]⟩

/-- **Smooth and zero Sebastiani–Thom witness over `ℚ`**. -/
theorem sebastianiThom_smooth_zero_witness :
    let fSmooth : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let fCube : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 ^ 3
    let fFourth : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0 ^ 4
    let fZero : MvPolynomial (Fin 1) ℚ := 0
    MvPolynomial.tjurinaNumber (MvPolynomial.sebastianiThomJoin fSmooth fCube) = 0 ∧
      MvPolynomial.tjurinaNumber (MvPolynomial.sebastianiThomJoin fZero fSmooth) = 0 ∧
      MvPolynomial.tjurinaNumber (MvPolynomial.sebastianiThomJoin fCube fFourth) = 6 := by
  intro fSmooth fCube fFourth fZero
  have htjur (n : ℕ) (h1 : 1 ≤ n) (hn : (n : ℚ) ≠ 0) :
      tjurinaNumber (X 0 ^ n : MvPolynomial (Fin 1) ℚ) = ((n - 1 : ℕ) : ℕ∞) := by
    simpa [brieskornPham_def] using tjurinaNumber_brieskornPham
      (σ := Fin 1) (k := ℚ) ![n] (Fin.forall_fin_one.mpr h1) (Fin.forall_fin_one.mpr hn)
  have hX := isWeightedHomogeneous_X ℚ ![1] (0 : Fin 1)
  have hSm : tjurinaNumber (X 0 : MvPolynomial (Fin 1) ℚ) = 0 :=
    (pow_one (X 0 : MvPolynomial (Fin 1) ℚ)) ▸ htjur 1 (by decide) (by norm_num)
  dsimp only [fSmooth, fCube, fFourth, fZero]
  exact ⟨by simp [(mvPolynomial_tjurinaNumber_sebastianiThomJoin (by norm_num) (by norm_num)
      hX (hX.pow 3)).1, hSm],
    by simp [(mvPolynomial_tjurinaNumber_sebastianiThomJoin (by norm_num) (by norm_num)
      (isWeightedHomogeneous_zero ℚ ![1] 1) hX).1, hSm],
    by simp [(mvPolynomial_tjurinaNumber_sebastianiThomJoin (by norm_num) (by norm_num)
      (hX.pow 3) (hX.pow 4)).1, htjur 3 (by decide) (by norm_num),
      htjur 4 (by decide) (by norm_num)]; norm_num⟩
end
end SebastianiThomUnified
/-! ### 4. ICIS Critical Ideals, Lê–Greuel Telescoping, and Hamm–Greuel Alternating Sum -/
section HammGreuelICIS
open MvPolynomial
/-- The defining ideal `Ideal.span (Set.range f)` of `f : Fin r → MvPolynomial σ R`. -/
@[expose] noncomputable def icisIdeal {σ R : Type*} [CommSemiring R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) : Ideal (MvPolynomial σ R) := Ideal.span (Set.range f)

theorem icisIdeal_def {σ R : Type*} [CommSemiring R] {r : ℕ} (f : Fin r → MvPolynomial σ R) :
    icisIdeal f = Ideal.span (Set.range f) := rfl

@[simp, grind =] theorem icisIdeal_le_iff {σ R : Type*} [CommSemiring R] {r : ℕ} {f : Fin r →
    MvPolynomial σ R} {I : Ideal (MvPolynomial σ R)} : icisIdeal f ≤ I ↔ ∀ i : Fin r, f i ∈ I := by
  rw [icisIdeal_def, Ideal.span_le, Set.range_subset_iff]; rfl

/-- The `r × σ` Jacobian matrix `J(f)_{i, s} = ∂_{X_s} f_i`. -/
@[expose] noncomputable def icisJacobianMatrix {σ R : Type*} [CommSemiring R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) : Matrix (Fin r) σ (MvPolynomial σ R) :=
  Matrix.of fun i s ↦ pderiv s (f i)

theorem icisJacobianMatrix_def {σ R : Type*} [CommSemiring R] {r : ℕ} (f : Fin r → MvPolynomial σ
    R) : icisJacobianMatrix f = Matrix.of fun i s ↦ MvPolynomial.pderiv s (f i) := rfl

@[simp, grind =] theorem icisJacobianMatrix_apply {σ R : Type*} [CommSemiring R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) (i : Fin r) (s : σ) :
    icisJacobianMatrix f i s = MvPolynomial.pderiv s (f i) := rfl

/-- The square Jacobian determinant `det J(f)` for `f : Fin r → MvPolynomial (Fin r) R`. -/
@[expose] noncomputable def icisJacobianDet {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) R) : MvPolynomial (Fin r) R := (icisJacobianMatrix f).det

theorem icisJacobianDet_def {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → MvPolynomial (Fin r) R) : icisJacobianDet f = (icisJacobianMatrix f).det := rfl

@[simp, grind =] theorem icisJacobianDet_fin_two {R : Type*} [CommRing R] (f₁ f₂ : MvPolynomial
    (Fin 2) R) : icisJacobianDet ![f₁, f₂] = MvPolynomial.pderiv 0 f₁ * MvPolynomial.pderiv 1 f₂ -
    MvPolynomial.pderiv 1 f₁ * MvPolynomial.pderiv 0 f₂ := by
  rw [icisJacobianDet_def, Matrix.det_fin_two]; simp

/-- The `j`-th critical (Lê–Greuel polar) ideal of `f : Fin r → MvPolynomial σ R`. -/
@[expose] noncomputable def icisCriticalIdeal {σ R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) (j : ℕ) : Ideal (MvPolynomial σ R) :=
  Ideal.span {p | ∃ i : Fin r, (i : ℕ) + 1 < j ∧ p = f i} ⊔
    Ideal.span {p | ∃ (row : Fin j ↪ {i : Fin r // (i : ℕ) < j}) (col : Fin j → σ),
      p = ((icisJacobianMatrix f).submatrix (fun t ↦ (row t).1) col).det}

theorem icisCriticalIdeal_def {σ R : Type*} [CommRing R] {r : ℕ} (f : Fin r → MvPolynomial σ R) (j
    : ℕ) : icisCriticalIdeal f j = Ideal.span {p | ∃ i : Fin r, (i : ℕ) + 1 < j ∧ p = f i} ⊔
    Ideal.span {p | ∃ (row : Fin j ↪ {i : Fin r // (i : ℕ) < j}) (col : Fin j → σ), p =
    ((icisJacobianMatrix f).submatrix (fun t ↦ (row t).1) col).det} := rfl

@[simp] theorem icisCriticalIdeal_zero {σ R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) : icisCriticalIdeal f 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr <| Ideal.mem_sup_right <|
    Ideal.subset_span ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, Fin.elim0, by simp⟩

@[simp] theorem icisCriticalIdeal_one {σ R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) (f : Fin r →
    MvPolynomial σ R) : icisCriticalIdeal f 1 = MvPolynomial.jacobianIdeal (f ⟨0, hr⟩) := by
  have hbot : Ideal.span {p : MvPolynomial σ R | ∃ i : Fin r, (i : ℕ) + 1 < 1 ∧ p = f i} = ⊥ :=
    Ideal.span_eq_bot.mpr fun _ ⟨_, hi, _⟩ ↦ absurd hi (by omega)
  rw [icisCriticalIdeal_def, hbot, bot_sup_eq, mvPolynomial_jacobianIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨row, col, rfl⟩
    rw [Matrix.det_unique, Matrix.submatrix_apply, icisJacobianMatrix_apply,
      Subsingleton.elim (default : Fin 1) 0,
      show (row 0).1 = ⟨0, hr⟩ from Fin.ext (Nat.lt_one_iff.mp (row 0).2)]
    exact Ideal.subset_span ⟨col 0, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact Ideal.subset_span ⟨⟨fun _ ↦ ⟨⟨0, hr⟩, Nat.zero_lt_one⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ s, by rw [Matrix.det_unique]; rfl⟩

/-- `icisCriticalIdeal f 2 = Ideal.span {f 0, icisJacobianDet f}` for `f : Fin 2 → k[x, y]`. -/
theorem icisCriticalIdeal_fin_two {R : Type*} [CommRing R] (f : Fin 2 → MvPolynomial (Fin 2) R) :
    icisCriticalIdeal f 2 = Ideal.span {f 0, icisJacobianDet f} := by
  have hleft : Ideal.span {p | ∃ i : Fin 2, (i : ℕ) + 1 < 2 ∧ p = f i} = Ideal.span {f 0} :=
    congrArg Ideal.span <| Set.ext fun p ↦ ⟨fun ⟨i, hi, hp⟩ ↦ by
      fin_cases i; exacts [hp, absurd hi (by decide)], fun hp ↦ ⟨0, by decide, hp⟩⟩
  rw [icisCriticalIdeal_def, hleft]
  refine le_antisymm (sup_le (Ideal.span_mono (by simp)) (Ideal.span_le.mpr ?_))
    (Ideal.span_le.mpr ?_)
  · rintro _ ⟨row, col, rfl⟩
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, icisJacobianMatrix_apply]
    have hne : (row 0).1 ≠ (row 1).1 := fun h ↦ (row.injective.ne (by decide)) (Subtype.ext h)
    have hd := icisJacobianDet_fin_two (f 0) (f 1)
    rw [show ![f 0, f 1] = f from List.ofFn_inj.mp rfl] at hd
    have hm' : pderiv 0 (f 0) * pderiv 1 (f 1) - pderiv 1 (f 0) * pderiv 0 (f 1) ∈
        Ideal.span {f 0, icisJacobianDet f} :=
      hd ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hn' := neg_sub (pderiv 0 (f 0) * pderiv 1 (f 1)) (pderiv 1 (f 0) * pderiv 0 (f 1)) ▸
      Submodule.neg_mem _ hm'
    have h01 (a b : Fin 2) (h : a ≠ b) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | simp
    by_cases hc : col 0 = col 1
    · simp only [hc, sub_self]; exact Submodule.zero_mem _
    · rcases h01 _ _ hne with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h01 _ _ hc with ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        simp only [h0, h1, c0, c1] <;> first | exact hm' | exact hn' |
        (rw [mul_comm (pderiv 0 (f 1)), mul_comm (pderiv 1 (f 1))]; exact hn') |
        (rw [mul_comm (pderiv 1 (f 1)), mul_comm (pderiv 0 (f 1))]; exact hm')
  · rintro p (rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · exact Ideal.mem_sup_right
        (Ideal.subset_span ⟨⟨fun i ↦ ⟨i, i.2⟩, fun _ _ h ↦ Subtype.ext_iff.mp h⟩, id, rfl⟩)

/-- The `j`-th ICIS critical algebra `k[X_i] / icisCriticalIdeal f j`. -/
noncomputable abbrev icisCriticalAlgebra {σ R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → MvPolynomial σ R) (j : ℕ) : Type _ := MvPolynomial σ R ⧸ icisCriticalIdeal f j

/-- The `j`-th critical length `ν_j(f) = dim_k (k[X_i] / icisCriticalIdeal f j)` in `ℕ`. -/
@[expose] noncomputable def icisCriticalLength {σ k : Type*} [Field k] {r : ℕ}
    (f : Fin r → MvPolynomial σ k) (j : ℕ) : ℕ := (Module.length k (icisCriticalAlgebra f j)).toNat

theorem icisCriticalLength_def {σ k : Type*} [Field k] {r : ℕ} (f : Fin r → MvPolynomial σ k)
    (j : ℕ) : icisCriticalLength f j = (Module.length k (icisCriticalAlgebra f j)).toNat := rfl

theorem icisCriticalLength_eq_finrank {σ k : Type*} [Field k] {r : ℕ} (f : Fin r → MvPolynomial σ
    k) (j : ℕ) : icisCriticalLength f j = Module.finrank k (icisCriticalAlgebra f j) := by
  rw [icisCriticalLength_def]; by_cases hfin : Module.Finite k (icisCriticalAlgebra f j)
  · rw [Module.length_eq_finrank]; rfl
  · simp [Module.length_eq_rank, Cardinal.toENat_eq_top.mpr
      (not_lt.mp (Module.rank_lt_aleph0_iff.not.mpr hfin)), Module.finrank_of_not_finite hfin]

/-- General base-case (`j = 1`, `1 ≤ r`) equivalence with `MilnorAlgebra (f ⟨0, hr⟩)`. -/
noncomputable def icisCriticalAlgebraOneEquivMilnorAlgebraOfPos {σ R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) (f : Fin r → MvPolynomial σ R) :
    icisCriticalAlgebra f 1 ≃ₐ[R] MvPolynomial.MilnorAlgebra (f ⟨0, hr⟩) :=
  quotientEquivMilnorAlgebra (icisCriticalIdeal_one hr f)

@[simp] theorem icisCriticalAlgebraOneEquivMilnorAlgebraOfPos_mk {σ R : Type*} [CommRing R]
    {r : ℕ} (hr : 1 ≤ r) (f : Fin r → MvPolynomial σ R) (p : MvPolynomial σ R) :
    icisCriticalAlgebraOneEquivMilnorAlgebraOfPos hr f
        (Ideal.Quotient.mk (icisCriticalIdeal f 1) p) = MvPolynomial.mkMilnor (f ⟨0, hr⟩) p :=
  quotientEquivMilnorAlgebra_mk (icisCriticalIdeal_one hr f) p

/-- **Base case (`r = 1`)**: `icisCriticalAlgebra f 1 ≃ₐ[R] MvPolynomial.MilnorAlgebra (f 0)`. -/
@[expose] noncomputable def icisCriticalAlgebraOneEquivMilnorAlgebra {σ R : Type*} [CommRing R]
    (f : Fin 1 → MvPolynomial σ R) :
    icisCriticalAlgebra f 1 ≃ₐ[R] MvPolynomial.MilnorAlgebra (f 0) :=
  icisCriticalAlgebraOneEquivMilnorAlgebraOfPos (le_refl 1) f

theorem icisCriticalAlgebraOneEquivMilnorAlgebra_def {σ R : Type*} [CommRing R]
    (f : Fin 1 → MvPolynomial σ R) : icisCriticalAlgebraOneEquivMilnorAlgebra f =
      icisCriticalAlgebraOneEquivMilnorAlgebraOfPos (le_refl 1) f := rfl

@[simp] theorem icisCriticalAlgebraOneEquivMilnorAlgebra_mk {σ R : Type*} [CommRing R] (f : Fin
    1 → MvPolynomial σ R) (p : MvPolynomial σ R) : icisCriticalAlgebraOneEquivMilnorAlgebra f
    (Ideal.Quotient.mk (icisCriticalIdeal f 1) p) = MvPolynomial.mkMilnor (f 0) p :=
  icisCriticalAlgebraOneEquivMilnorAlgebraOfPos_mk (le_refl 1) f p

/-- **General Hamm–Greuel alternating-sum identity from Lê–Greuel recurrences**. -/
theorem leGreuel_alternatingSum_of_recurrence {μ ν : ℕ → ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hbase : μ 1 = ν 1) (hrec : ∀ j, 1 ≤ j → j < r → μ (j + 1) + μ j = ν (j + 1)) :
    μ r = ∑ j ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (r - j) * ν j := by
  induction r, hr using Nat.le_induction with
  | base => simp [hbase]
  | succ k hk ih =>
    have ihk := ih fun j hj hjk ↦ hrec j hj (Nat.lt_succ_of_lt hjk)
    have := hrec k hk (Nat.lt_succ_self k)
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), Nat.sub_self, pow_zero, one_mul,
      show (∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * ν j) =
        -(∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * ν j) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [show k + 1 - j = k - j + 1 by have := (Finset.mem_Icc.mp hj).2; omega,
          pow_succ, mul_neg_one, neg_mul], ← ihk]; omega

private lemma isWeightedHomogeneous_icisJacobianDet_fin_two {k : Type*} [CommRing k]
    {w : Fin 2 → ℕ} {d₁ d₂ : ℕ} (hsum : w 0 + w 1 ≤ d₁ + d₂) {f₁ f₂ : MvPolynomial (Fin 2) k}
    (hf₁ : f₁.IsWeightedHomogeneous w d₁) (hf₂ : f₂.IsWeightedHomogeneous w d₂) :
    (icisJacobianDet ![f₁, f₂]).IsWeightedHomogeneous w (d₁ + d₂ - (w 0 + w 1)) := by
  have mh (a b : Fin 2) (hd : w a ≤ d₁ → w b ≤ d₂ → d₁ + d₂ - (w 0 + w 1) = d₁ - w a + (d₂ - w b)) :
      (pderiv a f₁ * pderiv b f₂).IsWeightedHomogeneous w (d₁ + d₂ - (w 0 + w 1)) := by
    rcases lt_or_ge d₁ (w a) with h1 | h1
    · simp [pderiv_eq_zero_of_lt_weight hf₁ h1, isWeightedHomogeneous_zero]
    rcases lt_or_ge d₂ (w b) with h2 | h2
    · simp [pderiv_eq_zero_of_lt_weight hf₂ h2, isWeightedHomogeneous_zero]
    rw [hd h1 h2]; exact (hf₁.pderiv_nat a).mul (hf₂.pderiv_nat b)
  rw [icisJacobianDet_fin_two]
  exact (mh 0 1 (fun _ _ ↦ by omega)).sub (mh 1 0 (fun _ _ ↦ by omega))

private lemma smul_top_eq_span_singleton {R : Type*} [CommRing R] (g : R) :
    g • (⊤ : Submodule R R) = Ideal.span {g} :=
  (Submodule.ideal_span_singleton_smul g ⊤).symm.trans (by rw [Ideal.smul_eq_mul, Ideal.mul_top])

private lemma weights_sum_le_degrees_of_icis_reg {k : Type*} [Field k] {w : Fin 2 → ℕ} (hw : ∀ i, 0
    < w i) {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) k} (hf₁ : f₁.IsWeightedHomogeneous w d₁) (hf₂
    : f₂.IsWeightedHomogeneous w d₂) (hregJ : IsWeaklyRegular (MvPolynomial (Fin 2) k) [f₁,
    icisJacobianDet ![f₁, f₂]]) (hfin₁ : HasFiniteMilnorNumber f₁) : w 0 + w 1 ≤ d₁ + d₂ := by
  by_contra! hgt
  have hm0 (a b : Fin 2) (h : d₁ < w a ∨ d₂ < w b) : pderiv a f₁ * pderiv b f₂ = 0 := by
    rcases h with h | h <;> [simp [pderiv_eq_zero_of_lt_weight hf₁ h];
      simp [pderiv_eq_zero_of_lt_weight hf₂ h]]
  rw [show icisJacobianDet ![f₁, f₂] = 0 by simp [hm0 0 1 (by omega), hm0 1 0 (by omega)],
    isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hregJ
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (by
    rw [← smul_top_eq_span_singleton]
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hregJ.2 1 (by simp) :
    (1 : MvPolynomial (Fin 2) k) ∈ Ideal.span {f₁})
  have hc0 : f₁.coeff 0 ≠ 0 := fun hf0 ↦ one_ne_zero (by
    have hc := congrArg constantCoeff hq
    rwa [map_one, map_mul, constantCoeff_eq, hf0, zero_mul] at hc)
  have hf10 : f₁.IsWeightedHomogeneous w 0 :=
    (by have := hf₁ hc0; rw [map_zero] at this; exact this.symm : d₁ = 0) ▸ hf₁
  have hJ_bot : jacobianIdeal f₁ = ⊥ :=
    eq_C_coeff_zero_of_isWeightedHomog hw hf10 ▸ jacobianIdeal_algebraMap _ _
  have := (hasFiniteMilnorNumber_iff_finite _ f₁).mp hfin₁
  exact not_finite_mvPolynomial (0 : Fin 2) (Module.Finite.of_surjective (liftMilnor (pderiv
    (R := k)) f₁ (AlgHom.id k _) fun i ↦ by simpa using (hJ_bot ▸ derivation_mem_jacobianIdeal _
    f₁ i : pderiv i f₁ ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)))).toLinearMap
    fun p ↦ ⟨mkMilnor f₁ p, liftMilnor_mkMilnor _ _ _ _ p⟩)

private lemma weightedArtinianCompleteIntersection_finrank_two {k : Type*} [Field k] {w : Fin 2 →
    ℕ} (hw : ∀ i, 0 < w i) {f₁ f₂ : MvPolynomial (Fin 2) k} {d₁ d₂ : ℕ} (hf₁ :
    f₁.IsWeightedHomogeneous w d₁) (hf₂ : f₂.IsWeightedHomogeneous w d₂) (hreg : IsWeaklyRegular
    (MvPolynomial (Fin 2) k) [f₁, f₂]) : (Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span
    {f₁, f₂}) : ℚ) = ((d₁ : ℚ) * (d₂ : ℚ)) / ((w 0 : ℚ) * (w 1 : ℚ)) := by
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  let fs := ![f₁, f₂] ∘ e; let d := ![d₁, d₂] ∘ e
  have hlist : List.ofFn fs = [f₁, f₂] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp at hi; interval_cases i <;> rfl
  have hdim := weightedArtinianCompleteIntersection_finrank hw (d := d) (fun j ↦ by
    dsimp only [fs, d, Function.comp_def]; rcases Fin.exists_fin_two.mp ⟨e j, rfl⟩ with hj | hj <;>
      [simpa [hj] using hf₁; simpa [hj] using hf₂]) (hlist.symm ▸ hreg)
  rwa [show Ideal.span (Set.range fs) = Ideal.span {f₁, f₂} by
      rw [← Ideal.ofList_ofFn, hlist]; simp [Ideal.ofList]; congr 1,
    show (∏ j : Fin (Fintype.card (Fin 2)), (d j : ℚ)) = (d₁ : ℚ) * (d₂ : ℚ) by
      rw [Fintype.prod_equiv e (fun j ↦ (d j : ℚ)) (fun i : Fin 2 ↦ ((![d₁, d₂] i : ℕ) : ℚ))
        fun _ ↦ rfl, Fin.prod_univ_two]; rfl, Fin.prod_univ_two] at hdim

/-- **Hamm–Greuel alternating-sum theorem for 2-variable weighted-homogeneous ICIS pairs**. -/
theorem hammGreuel_icisMilnor_alternatingSum {k : Type*} [Field k] {w : Fin 2 → ℕ} (hw : ∀ i, 0 < w
    i) {d₁ d₂ : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) k} (hf₁ : f₁.IsWeightedHomogeneous w d₁) (hf₂ :
    f₂.IsWeightedHomogeneous w d₂) (hreg₁₂ : IsWeaklyRegular (MvPolynomial (Fin 2) k) [f₁, f₂])
    (hregJ : IsWeaklyRegular (MvPolynomial (Fin 2) k) [f₁, icisJacobianDet ![f₁, f₂]]) (hfin₁ :
    MvPolynomial.HasFiniteMilnorNumber f₁) : (Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span
    {f₁, f₂}) : ℤ) - 1 = (icisCriticalLength ![f₁, f₂] 2 : ℤ) - (icisCriticalLength ![f₁, f₂] 1 :
    ℤ) ∧ ((Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span {f₁, f₂}) : ℤ) - 1) +
    (icisCriticalLength ![f₁, f₂] 1 : ℤ) = (icisCriticalLength ![f₁, f₂] 2 : ℤ) := by
  have hsum_le := weights_sum_le_degrees_of_icis_reg hw hf₁ hf₂ hregJ hfin₁
  have hdim12 := weightedArtinianCompleteIntersection_finrank_two hw hf₁ hf₂ hreg₁₂
  have hdimJ : (icisCriticalLength ![f₁, f₂] 2 : ℚ) = ((d₁ : ℚ) *
      ((d₁ : ℚ) + (d₂ : ℚ) - ((w 0 : ℚ) + (w 1 : ℚ)))) / ((w 0 : ℚ) * (w 1 : ℚ)) := by
    have hI2 := icisCriticalIdeal_fin_two ![f₁, f₂]
    let e2 : icisCriticalAlgebra ![f₁, f₂] 2 ≃ₐ[k]
        (MvPolynomial (Fin 2) k ⧸ Ideal.span {f₁, icisJacobianDet ![f₁, f₂]}) := AlgEquiv.ofAlgHom
        (Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ k _) fun _ ha ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr (hI2 ▸ ha))
        (Ideal.Quotient.liftₐ _ (Ideal.Quotient.mkₐ k _) fun _ ha ↦
          Ideal.Quotient.eq_zero_iff_mem.mpr (hI2.symm ▸ ha))
        (Ideal.Quotient.algHom_ext _ (algHom_ext fun _ ↦ rfl))
        (Ideal.Quotient.algHom_ext _ (algHom_ext fun _ ↦ rfl))
    rw [icisCriticalLength_eq_finrank, e2.toLinearEquiv.finrank_eq]
    have h := weightedArtinianCompleteIntersection_finrank_two hw hf₁
      (isWeightedHomogeneous_icisJacobianDet_fin_two hsum_le hf₁ hf₂) hregJ
    rw [Nat.cast_sub hsum_le] at h; push_cast at h; exact h
  have hdim1 : (icisCriticalLength ![f₁, f₂] 1 : ℚ) =
      ((d₁ : ℚ) / (w 0 : ℚ) - 1) * ((d₁ : ℚ) / (w 1 : ℚ) - 1) := by
    rw [show icisCriticalLength ![f₁, f₂] 1 = (milnorNumber f₁).toNat by
      rw [icisCriticalLength_eq_finrank, (icisCriticalAlgebraOneEquivMilnorAlgebraOfPos
        (by decide) ![f₁, f₂]).toLinearEquiv.finrank_eq]
      have := (hasFiniteMilnorNumber_iff_finite _ f₁).mp hfin₁
      rw [milnorNumber_def, Module.length_eq_finrank]; rfl]
    simpa [Fin.prod_univ_two] using weightedHomogeneous_milnorFormula_prod hw hf₁ hfin₁
  have hw0 : (w 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hw 0).ne'
  have hw1 : (w 1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hw 1).ne'
  have hZ : (Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span {f₁, f₂}) : ℤ) - 1 =
      (icisCriticalLength ![f₁, f₂] 2 : ℤ) - (icisCriticalLength ![f₁, f₂] 1 : ℤ) := by
    exact_mod_cast (by
      push_cast [Int.cast_natCast]; rw [hdim12, hdimJ, hdim1]; field_simp; ring :
      ((Module.finrank k (MvPolynomial (Fin 2) k ⧸ Ideal.span {f₁, f₂}) : ℤ) : ℚ) - 1 =
        ((icisCriticalLength ![f₁, f₂] 2 : ℤ) : ℚ) - ((icisCriticalLength ![f₁, f₂] 1 : ℤ) : ℚ))
  exact ⟨hZ, by omega⟩

private lemma isSMulRegular_quotSMulTop_X_of_evalZeroOn_ne_zero {k σ : Type*} [Field k]
    {g : MvPolynomial σ k} (i : σ) (hg : evalZeroOn ({i} : Set σ) g ≠ 0) :
    IsSMulRegular (QuotSMulTop g (MvPolynomial σ k)) (X i : MvPolynomial σ k) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem (R := MvPolynomial σ k)]; intro p hp
  rw [smul_top_eq_span_singleton, Ideal.mem_span_singleton, smul_eq_mul] at hp; obtain ⟨q, hq⟩ := hp
  have hev := congrArg (evalZeroOn (k := k) ({i} : Set σ)) hq
  rw [map_mul, map_mul, evalZeroOn_X_of_mem rfl, zero_mul, eq_comm] at hev
  obtain ⟨q', rfl⟩ : X i ∣ q := by
    have hq0 := (mul_eq_zero.mp hev).resolve_left hg
    rw [show q = ∑ d ∈ q.support, (monomial d (q.coeff d) - evalZeroOn ({i} : Set σ)
        (monomial d (q.coeff d))) by simp [← map_sum, ← q.as_sum, hq0]]
    refine Finset.dvd_sum fun d _ ↦ ?_; by_cases hdi : d i = 0
    · rw [evalZeroOn_monomial_of_forall_notMem _ fun _ hj ↦ (Set.mem_singleton_iff.mp hj) ▸ hdi,
        sub_self]; exact dvd_zero _
    · rw [evalZeroOn_monomial_of_exists_mem _ ⟨i, rfl, hdi⟩, sub_zero]
      exact ⟨monomial (d - Finsupp.single i 1) (q.coeff d), by rw [mul_comm, MvPolynomial.X,
        monomial_mul_monomial, mul_one, tsub_add_cancel_of_le (single_le_of_ne_zero hdi)]⟩
  rw [smul_top_eq_span_singleton, Ideal.mem_span_singleton]
  exact ⟨q', mul_left_cancel₀ (X_ne_zero i) (by rw [hq]; ring)⟩

/-- **Verified ICIS cusp Lê–Greuel witnesses** over `ℚ`. -/
theorem icis_cusp_leGreuel_witness :
    let f₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
    let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    (Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f₁, x}) = 2 ∧
        icisCriticalLength ![f₁, x] 1 = 2 ∧ icisCriticalLength ![f₁, x] 2 = 3 ∧
        (Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f₁, x}) : ℤ) - 1 =
          (icisCriticalLength ![f₁, x] 2 : ℤ) - (icisCriticalLength ![f₁, x] 1 : ℤ)) ∧
      (Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f₁, y}) = 3 ∧
        icisCriticalLength ![f₁, y] 1 = 2 ∧ icisCriticalLength ![f₁, y] 2 = 4 ∧
        (Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f₁, y}) : ℤ) - 1 =
          (icisCriticalLength ![f₁, y] 2 : ℤ) - (icisCriticalLength ![f₁, y] 1 : ℤ)) := by
  intro f₁ x y
  have hf1_eq : f₁ = (aSingularity 2 : MvPolynomial (Fin 2) ℚ) := (aSingularity_def 2).symm
  let w : Fin 2 → ℕ := ![2, 3]; have hw : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> decide
  have hf₁ : f₁.IsWeightedHomogeneous w 6 := hf1_eq ▸ isWeightedHomogeneous_aSingularity 2
  have hx_hom := isWeightedHomogeneous_X ℚ w 0; have hy_hom := isWeightedHomogeneous_X ℚ w 1
  have hfin₁ := hf1_eq ▸ hasFiniteMilnorNumber_aSingularity (K := ℚ) 2 (by norm_num) (by norm_num)
  have heval0 : evalZeroOn ({0} : Set (Fin 2)) f₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 1 2)) h0
    rw [show evalZeroOn ({0} : Set (Fin 2)) f₁ = y ^ 2 by
      dsimp only [f₁]; simp [y, evalZeroOn_X_of_mem, evalZeroOn_X_of_notMem],
      X_pow_eq_monomial] at hc; simp at hc
  have heval1 : evalZeroOn ({1} : Set (Fin 2)) f₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 3)) h0
    rw [show evalZeroOn ({1} : Set (Fin 2)) f₁ = -(x ^ 3) by
      dsimp only [f₁]; simp [x, evalZeroOn_X_of_mem, evalZeroOn_X_of_notMem],
      coeff_neg, X_pow_eq_monomial] at hc; simp at hc
  have hreg {g : MvPolynomial (Fin 2) ℚ} (hg : IsSMulRegular (QuotSMulTop f₁ (MvPolynomial
      (Fin 2) ℚ)) g) : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [f₁, g] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    exact ⟨hf1_eq ▸ isSMulRegular_aSingularity 2, hg⟩
  have hreg_x := hreg (isSMulRegular_quotSMulTop_X_of_evalZeroOn_ne_zero 0 heval0)
  have hreg_y := hreg (isSMulRegular_quotSMulTop_X_of_evalZeroOn_ne_zero 1 heval1)
  have hreg_mul {g} (hg : IsSMulRegular (QuotSMulTop f₁ (MvPolynomial (Fin 2) ℚ)) g) {c : ℚ}
      (hc : c ≠ 0) : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [f₁, g * C c] := hreg (hg.smul
    (((Ne.isUnit hc).map C).isSMulRegular (M := QuotSMulTop f₁ (MvPolynomial (Fin 2) ℚ))))
  have hreg_Jx : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [f₁, icisJacobianDet ![f₁, x]] :=
    (by rw [icisJacobianDet_fin_two]; simp [f₁, x, y, map_neg, map_ofNat]; ring :
      icisJacobianDet ![f₁, x] = y * C (-2 : ℚ)) ▸
      hreg_mul (isSMulRegular_quotSMulTop_X_of_evalZeroOn_ne_zero 1 heval1) (by norm_num)
  have hreg_Jy : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [f₁, icisJacobianDet ![f₁, y]] :=
    (by rw [icisJacobianDet_fin_two]; simp [f₁, x, y, map_neg, map_ofNat]; ring :
      icisJacobianDet ![f₁, y] = x ^ 2 * C (-3 : ℚ)) ▸
      hreg_mul ((isSMulRegular_quotSMulTop_X_of_evalZeroOn_ne_zero 0 heval0).pow 2) (by norm_num)
  have hlen1 (g : MvPolynomial (Fin 2) ℚ) : icisCriticalLength ![f₁, g] 1 = 2 := by
    rw [icisCriticalLength_eq_finrank, (icisCriticalAlgebraOneEquivMilnorAlgebraOfPos
      (by decide) ![f₁, g]).toLinearEquiv.finrank_eq, hf1_eq]
    exact finrank_milnorAlgebra_aSingularity 2 (by norm_num) (by norm_num)
  have hdim (g : MvPolynomial (Fin 2) ℚ) (dg : ℕ) (hg : g.IsWeightedHomogeneous w dg)
      (hr : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [f₁, g]) : Module.finrank ℚ
      (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {f₁, g}) = dg := by
    have h := weightedArtinianCompleteIntersection_finrank_two hw hf₁ hg hr
    norm_num [w] at h; exact_mod_cast h
  have hdx := hdim x 2 hx_hom hreg_x; have hdy := hdim y 3 hy_hom hreg_y
  have hx1 := hlen1 x; have hy1 := hlen1 y
  have hHGx := (hammGreuel_icisMilnor_alternatingSum hw hf₁ hx_hom hreg_x hreg_Jx hfin₁).1
  have hHGy := (hammGreuel_icisMilnor_alternatingSum hw hf₁ hy_hom hreg_y hreg_Jy hfin₁).1
  rw [hdx, hx1] at hHGx; rw [hdy, hy1] at hHGy
  have hx2 : icisCriticalLength ![f₁, x] 2 = 3 := by dsimp only [x] at *; omega
  have hy2 : icisCriticalLength ![f₁, y] 2 = 4 := by dsimp only [y] at *; omega
  exact ⟨⟨hdx, hx1, hx2, by omega⟩, ⟨hdy, hy1, hy2, by omega⟩⟩
end HammGreuelICIS
end AlgebraicGeometry.MilnorSwanCharacteristic
