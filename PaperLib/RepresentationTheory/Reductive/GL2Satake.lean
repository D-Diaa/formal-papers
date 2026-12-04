module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Real.Sqrt
import TauCeti.RingTheory.DiscreteValuationRing.Sphere
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# The Satake Transform and Iwasawa Fiber Counts for $\mathrm{GL}_2(F)$

Over a nonarchimedean local field `F`, we define the modular half-character `modularHalfChar`
on `Multiplicative (Fin n → ℤ)` (`δ(λ) = (√q)^{-∑_{i<j} (λ_i - λ_j)}`), establish elementary
transvections in `TauCeti.upperUnitriangularGroup` (`transvectionUnit`), parameterize Iwasawa
coweight fibers (`exists_cartanDiag_mul_upperUnitriangular_rep`), prove the exact `GL_2(F)`
Iwasawa-Cartan fiber cardinality formula (`gl2_iwasawa_coset_card_eq`), and deduce `S_2`-swap
invariance of the `GL_2(F)` Satake transform (`gl2_satake_swap_coeff_eq`).

## Main declarations

* `Matrix.GeneralLinearGroup.modularHalfChar`,
  `Matrix.GeneralLinearGroup.modularHalfChar_apply`
* `Matrix.GeneralLinearGroup.transvectionUnit`,
  `Matrix.GeneralLinearGroup.coe_transvectionUnit`,
  `Matrix.GeneralLinearGroup.transvectionUnit_mul`,
  `Matrix.GeneralLinearGroup.transvectionUnit_inv`,
  `Matrix.GeneralLinearGroup.transvectionUnit_mem_integral_iff`
* `Matrix.GeneralLinearGroup.exists_cartanDiag_mul_upperUnitriangular_rep`,
  `Matrix.GeneralLinearGroup.satakeTransform_single_coeff_eq`
* `Matrix.GeneralLinearGroup.gl2_iwasawa_coset_card_eq`,
  `Matrix.GeneralLinearGroup.gl2_satake_swap_coeff_eq`
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open scoped Pointwise HeckeCosetModule

namespace Matrix.GeneralLinearGroup

section ModularHalfChar

private noncomputable def sqrtResidueUnit (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : ℂˣ :=
  have hpos : (0 : ℝ) < Real.sqrt (Nat.card 𝓀[F] : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  Units.mk0 ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hpos.ne')

private lemma sqrtResidueUnit_sq (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ((sqrtResidueUnit F : ℂˣ) : ℂ) ^ 2 = (Nat.card 𝓀[F] : ℂ) := by
  change ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ 2) = _
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Modular half-character `δ_{1/2}(λ) = (√q)^{- ∑_{i < j} (λ_i - λ_j)}` in `ℂˣ`, where
`q = Nat.card 𝓀[F]` is the residue field cardinality. -/
noncomputable def modularHalfChar (n : ℕ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun lam :=
    (sqrtResidueUnit F) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      (Multiplicative.toAdd lam i - Multiplicative.toAdd lam j))
  map_one' := by simp
  map_mul' a b := by
    rw [show (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd (a * b) i - Multiplicative.toAdd (a * b) j)) =
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd a i - Multiplicative.toAdd a j)) +
      (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd b i - Multiplicative.toAdd b j)) by
      simp only [toAdd_mul, Pi.add_apply, ← Finset.sum_add_distrib, ← neg_add]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      ring, _root_.zpow_add]

/-- Explicit formula for `Matrix.GeneralLinearGroup.modularHalfChar F n lam`. -/
theorem modularHalfChar_apply (n : ℕ) (lam : Multiplicative (Fin n → ℤ)) :
    (modularHalfChar F n lam : ℂ) =
      ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        (Multiplicative.toAdd lam i - Multiplicative.toAdd lam j))) := by
  dsimp [modularHalfChar]; rw [Units.val_zpow_eq_zpow_val]; rfl

end ModularHalfChar

section TransvectionsAndFibers

variable {F : Type*} [Field F]

private lemma transvection_isUpperUnitriangular {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    (Matrix.transvection i j c).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun r s (hrs : s < r) ↦ ?_, fun r ↦ ?_⟩
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply_ne hrs.ne', zero_add]
    split_ifs with h
    · exact absurd hij (lt_asymm (h.1 ▸ h.2 ▸ hrs))
    · rfl
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · exact absurd hij (h.1 ▸ h.2 ▸ lt_irrefl _)
    · exact add_zero 1

/-- Elementary upper unitriangular transvection `I + c E_{i, j}` (`i < j`) as an element of
`TauCeti.upperUnitriangularGroup (Fin n) F`. -/
noncomputable def transvectionUnit {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    TauCeti.upperUnitriangularGroup (Fin n) F :=
  ⟨(transvection_isUpperUnitriangular hij c).toGL,
    TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩

/-- Underlying matrix of `transvectionUnit hij c`. -/
@[simp, grind =]
theorem coe_transvectionUnit {n : ℕ} {i j : Fin n} (hij : i < j) (c : F) :
    ((transvectionUnit hij c : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      Matrix.transvection i j c :=
  Matrix.IsUpperUnitriangular.coe_toGL _

/-- Addition law for elementary upper transvections
`transvectionUnit hij a * transvectionUnit hij b`. -/
@[simp]
theorem transvectionUnit_mul {n : ℕ} {i j : Fin n} (hij : i < j) (a b : F) :
    transvectionUnit hij a * transvectionUnit hij b = transvectionUnit hij (a + b) := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, coe_transvectionUnit, coe_transvectionUnit,
    coe_transvectionUnit]
  exact Matrix.transvection_mul_transvection_same i j hij.ne a b

/-- Inverse of an elementary upper transvection `transvectionUnit hij a`. -/
@[simp]
theorem transvectionUnit_inv {n : ℕ} {i j : Fin n} (hij : i < j) (a : F) :
    (transvectionUnit hij a)⁻¹ = transvectionUnit hij (-a) :=
  inv_eq_of_mul_eq_one_left (by
    rw [transvectionUnit_mul, neg_add_cancel]; apply Subtype.ext; apply Units.ext
    rw [coe_transvectionUnit, Matrix.transvection_zero, Subgroup.coe_one, Units.val_one])

/-- Integrality of `transvectionUnit hij c` is equivalent to `c ∈ 𝒪[F]`. -/
theorem transvectionUnit_mem_integral_iff [ValuativeRel F] {n : ℕ} {i j : Fin n}
    (hij : i < j) (c : F) :
    (transvectionUnit hij c : GL (Fin n) F) ∈ integralSubgroup (Fin n) 𝒪[F] ↔ c ∈ 𝒪[F] := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ⟨fun r s ↦ ?_, fun r s ↦ ?_⟩⟩
  · have hij_mem := h.1 i j
    rw [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply_ne hij.ne, Matrix.single_apply_same, zero_add] at hij_mem
    exact hij_mem
  · rw [coe_transvectionUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
    exact add_mem (by split_ifs <;> [exact one_mem _; exact zero_mem _])
      (by split_ifs <;> [exact hc; exact zero_mem _])
  · rw [show ((transvectionUnit hij c : GL (Fin n) F))⁻¹ =
        (transvectionUnit hij (-c) : GL (Fin n) F) from
      congrArg Subtype.val (transvectionUnit_inv hij c), coe_transvectionUnit, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    exact add_mem (by split_ifs <;> [exact one_mem _; exact zero_mem _])
      (by split_ifs <;> [exact neg_mem hc; exact zero_mem _])

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma coe_diagonalHom_coweight {n : ℕ} (π : Fˣ) (ν : Multiplicative (Fin n → ℤ)) :
    (TauCeti.UpperTriangularGroup.diagonalHom (R := F)
      (fun i ↦ π ^ (Multiplicative.toAdd ν i)) : GL (Fin n) F) = cartanDiag π ν := by
  ext i j
  rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, coe_cartanDiag, TauCeti.diagGL_coe,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private noncomputable def upperUnipotentFiberEquiv {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (ν : Multiplicative (Fin n → ℤ)) :
    (TauCeti.upperUnitriangularGroup (Fin n) F) ⧸
      ((integralSubgroup (Fin n) 𝒪[F]).subgroupOf
        (TauCeti.upperUnitriangularGroup (Fin n) F)) ≃
      { z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F]) //
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν } :=
  let U := TauCeti.upperUnitriangularGroup (Fin n) F
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  let U₀ := K₀.subgroupOf U
  let d_tri : TauCeti.upperTriangularGroup (Fin n) F :=
    TauCeti.UpperTriangularGroup.diagonalHom fun i ↦ π ^ (Multiplicative.toAdd ν i)
  have hd_coe : (d_tri : GL (Fin n) F) = cartanDiag π ν := coe_diagonalHom_coweight π ν
  have hwt (u : U) : HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n)
      (HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F),
        Submonoid.mem_top _⟩) = ν := by
    let u_tri : TauCeti.upperTriangularGroup (Fin n) F :=
      ⟨u, TauCeti.UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.2⟩
    have hmul_b : (cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F) = (d_tri * u_tri : _) := by
      simp [hd_coe, u_tri]
    refine (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F n)
      (integralSubgroup_le_ker_coweightHom (F := F) n) (d_tri * u_tri).2 K₀.one_mem
      (by rw [mul_one, hmul_b])).trans ?_
    rw [map_mul]; apply Multiplicative.toAdd.injective; ext i
    have hu_diag : TauCeti.UpperTriangularGroup.diag u_tri = 1 :=
      TauCeti.UpperTriangularGroup.diag_eq_one_iff.mpr u.2
    rw [toAdd_mul, Pi.add_apply, coweightHom_apply u_tri i, hu_diag, Pi.one_apply, map_one,
      toAdd_one, add_zero, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom,
      map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one]
  Equiv.ofBijective
    (Quotient.lift (s := QuotientGroup.leftRel U₀)
      (fun u : U ↦ (⟨HeckeCoset.mk ⊥ K₀
        ⟨(cartanDiag π ν : GL (Fin n) F) * (u : GL (Fin n) F), Submonoid.mem_top _⟩, hwt u⟩ :
        { z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀ //
          HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z = ν }))
      fun u₁ u₂ hu ↦ Subtype.ext <| by
        change (QuotientGroup.leftRel U₀) u₁ u₂ at hu
        rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hu
        rw [HeckeCoset.mk_bot_eq_mk_bot]
        exact (show ((cartanDiag π ν : GL (Fin n) F) * u₁)⁻¹ * ((cartanDiag π ν : _) * u₂) =
          (u₁ : GL (Fin n) F)⁻¹ * u₂ by group) ▸ hu)
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂' q₁ q₂ (fun u₁ u₂ h ↦ by
      have hmk := congrArg Subtype.val h
      change HeckeCoset.mk ⊥ K₀ _ = HeckeCoset.mk ⊥ K₀ _ at hmk
      rw [HeckeCoset.mk_bot_eq_mk_bot] at hmk
      apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]
      change ((u₁ : GL (Fin n) F)⁻¹ * (u₂ : GL (Fin n) F)) ∈ K₀
      exact (show (u₁ : GL (Fin n) F)⁻¹ * u₂ =
        ((cartanDiag π ν : GL (Fin n) F) * u₁)⁻¹ * ((cartanDiag π ν : _) * u₂) by group) ▸ hmk) hq,
     fun ⟨z, hz⟩ ↦ by
      obtain ⟨b, hb, k, hk, hzk⟩ := exists_iwasawa_upper F n (z.rep : GL (Fin n) F)
      have hz_eq_b : z = HeckeCoset.mk ⊥ K₀ ⟨b, Submonoid.mem_top b⟩ := by
        rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_eq_mk_bot, hzk]
        exact (show ((b * k)⁻¹ * b : GL (Fin n) F) = k⁻¹ by group) ▸ K₀.inv_mem hk
      have hcb : coweightHom F n ⟨b, hb⟩ = ν := (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul
        (exists_iwasawa_upper F n) (integralSubgroup_le_ker_coweightHom (F := F) n) hb K₀.one_mem
        (mul_one _).symm).symm.trans (hz_eq_b ▸ hz)
      let t := TauCeti.UpperTriangularGroup.diag ⟨b, hb⟩
      let d : Fin n → Fˣ := fun i ↦ t i * (π ^ (Multiplicative.toAdd ν i))⁻¹
      have hval_i (i : Fin n) : TauCeti.normalizedValuation F (d i) = 1 := by
        have hti : TauCeti.normalizedValuation F (t i) =
            Multiplicative.ofAdd (Multiplicative.toAdd ν i) := Multiplicative.toAdd.injective (by
          rw [← coweightHom_apply ⟨b, hb⟩ i, hcb]; rfl)
        rw [map_mul, map_inv, map_zpow, (TauCeti.isUniformizer_def π).mp hπ, hti, ← ofAdd_zsmul,
          smul_eq_mul, _root_.mul_one, mul_inv_cancel]
      have hd_mem : TauCeti.diagGL d ∈ K₀ := by
        have hinv : (TauCeti.diagGL d)⁻¹ = TauCeti.diagGL (fun i ↦ (d i)⁻¹) :=
          (map_inv (TauCeti.diagGL (k := F) (ι := Fin n)) d).symm
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> [simp only [TauCeti.diagGL_coe,
          Matrix.diagonal_apply]; rw [hinv, TauCeti.diagGL_coe, Matrix.diagonal_apply]] <;>
          split_ifs
        · rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hval_i, toAdd_one]
        · exact zero_mem _
        · rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_inv, toAdd_inv,
            hval_i, toAdd_one, neg_zero]
        · exact zero_mem _
      let d_diag : TauCeti.upperTriangularGroup (Fin n) F :=
        TauCeti.UpperTriangularGroup.diagonalHom d
      let u_tri : TauCeti.upperTriangularGroup (Fin n) F := d_tri⁻¹ * (⟨b, hb⟩ * d_diag⁻¹)
      have hu_mem : (u_tri : GL (Fin n) F) ∈ U := by
        rw [← TauCeti.UpperTriangularGroup.diag_eq_one_iff (g := u_tri)]
        simp only [u_tri, d_tri, d_diag, map_mul, map_inv,
          TauCeti.UpperTriangularGroup.diag_diagonalHom]
        ext i; exact congrArg Units.val (show ((π ^ Multiplicative.toAdd ν i)⁻¹ *
          (t i * (d i)⁻¹) : Fˣ) = 1 by dsimp [d]; rw [mul_comm (t i)]; group)
      refine ⟨QuotientGroup.mk ⟨u_tri, hu_mem⟩, Subtype.ext ?_⟩
      change HeckeCoset.mk ⊥ K₀ _ = z
      rw [hz_eq_b, HeckeCoset.mk_bot_eq_mk_bot]
      have h_eq : ((cartanDiag π ν : GL (Fin n) F) * (u_tri : GL (Fin n) F))⁻¹ * b =
          TauCeti.diagGL d := by
        have hu' : (u_tri : GL (Fin n) F) = (cartanDiag π ν)⁻¹ * (b * (TauCeti.diagGL d)⁻¹) := by
          change (d_tri : GL (Fin n) F)⁻¹ * (b * (d_diag : GL (Fin n) F)⁻¹) = _
          rw [hd_coe, TauCeti.UpperTriangularGroup.coe_diagonalHom]
        rw [hu']; group
      exact h_eq ▸ hd_mem⟩

/-- Every left coset `z ∈ GL_n(F) / K₀` has a representative `π^ν u` with `ν = iwasawaWeight z`
and `u ∈ TauCeti.upperUnitriangularGroup (Fin n) F`. -/
theorem exists_cartanDiag_mul_upperUnitriangular_rep {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])) :
    ∃ u : TauCeti.upperUnitriangularGroup (Fin n) F,
      z = HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F])
        ⟨(cartanDiag π (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n)
          (coweightHom F n) z) : GL (Fin n) F) * (u : GL (Fin n) F), Submonoid.mem_top _⟩ := by
  obtain ⟨q, hq⟩ := (upperUnipotentFiberEquiv hπ _).surjective ⟨z, rfl⟩
  induction q using Quotient.inductionOn' with
  | h u => exact ⟨u, (congrArg Subtype.val hq).symm⟩

/-- Coefficient formula for `satakeTransform` applied to a single double-coset basis element. -/
theorem satakeTransform_single_coeff_eq {n : ℕ}
    (g : (⊤ : Submonoid (GL (Fin n) F))) (μ : Multiplicative (Fin n → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
        (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F])
          (integralSubgroup (Fin n) 𝒪[F]) g) 1)).coeff μ =
      ((Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n)
        (coweightHom F n) z = μ)
        (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1)).card : ℂ) *
        (modularHalfChar F n μ : ℂ) := by
  classical
  rw [HeckeCosetModule.satakeTransform_single_smulOrbit, one_smul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ← Finset.sum_filter]
  have hsum : (∑ z ∈ Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight
      (exists_iwasawa_upper F n) (coweightHom F n) z = μ)
      (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1),
      (modularHalfChar F n (HeckeCosetModule.iwasawaWeight
        (exists_iwasawa_upper F n) (coweightHom F n) z) : ℂ)) =
      ∑ _z ∈ Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight
        (exists_iwasawa_upper F n) (coweightHom F n) z = μ)
        (HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) g 1),
        (modularHalfChar F n μ : ℂ) :=
    Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

end TransvectionsAndFibers

section GL2Satake

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma normalizedValuation_det_integral {n : ℕ} {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) :
    TauCeti.normalizedValuation F (det k) = 1 := by
  let k0 : GL (Fin n) 𝒪[F] := (equivIntegralSubgroup (Fin n) 𝒪[F]).symm ⟨k, hk⟩
  have hdet_eq : (det k : Fˣ) = Units.map (algebraMap 𝒪[F] F).toMonoidHom (det k0) := by
    apply Units.ext
    have hk0 : (k : Matrix (Fin n) (Fin n) F) =
        (k0 : Matrix (Fin n) (Fin n) 𝒪[F]).map (algebraMap 𝒪[F] F) := by
      ext i j
      exact (equivIntegralSubgroup_symm_apply_val (n := Fin n) (O := 𝒪[F]) ⟨k, hk⟩ i j).symm
    change (k : Matrix (Fin n) (Fin n) F).det = ((det k0 : 𝒪[F]) : F)
    rw [hk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [hdet_eq, TauCeti.normalizedValuation_eq_one_iff]
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (valuation F))).mp (det k0).isUnit

private lemma normalizedValuation_cartanDiag_det {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : Multiplicative (Fin n → ℤ)) :
    TauCeti.normalizedValuation F (det (cartanDiag π lam : GL (Fin n) F)) =
      Multiplicative.ofAdd (∑ i : Fin n, Multiplicative.toAdd lam i) := by
  have hdet_u : det (cartanDiag π lam : GL (Fin n) F) =
      ∏ i : Fin n, π ^ (Multiplicative.toAdd lam i) := Units.ext (by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
    change (cartanDiag π lam : Matrix (Fin n) (Fin n) F).det = _
    rw [coe_cartanDiag, Matrix.det_diagonal])
  rw [hdet_u, map_prod]; apply Multiplicative.toAdd.injective; rw [toAdd_prod, toAdd_ofAdd]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
      _root_.mul_one]

private lemma gl2_mem_doubleCoset_diag_pow_one_iff {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m : ℕ) (g : GL (Fin 2) F) :
    g ∈ DoubleCoset.doubleCoset (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
        GL (Fin 2) F) (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F]) ↔
      (∀ i j : Fin 2, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]) ∧
      TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (m : ℤ) ∧
      ∃ i j : Fin 2, ∃ h : (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F],
        IsUnit (⟨(g : Matrix (Fin 2) (Fin 2) F) i j, h⟩ : 𝒪[F]) := by
  let lam : HeckeCosetModule.DominantCoweight 2 :=
    ⟨Multiplicative.ofAdd ![(m : ℤ), 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  refine ⟨fun hg ↦ ?_, fun ⟨hg_int, hdet_val, i₀, j₀, hi₀j₀, hu⟩ ↦ ?_⟩
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hdiag_int (i j : Fin 2) : ((cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
        GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
      rw [coe_cartanDiag, Matrix.diagonal_apply]; split_ifs with hij
      · subst hij; fin_cases i <;> [simpa using (𝒪[F]).pow_mem hπ_int m; simp [one_mem]]
      · exact zero_mem _
    have hmul_int (i j : Fin 2) :
        ((k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
      simp only [Units.val_mul, Matrix.mul_apply]
      exact sum_mem fun r _ ↦ mul_mem (sum_mem fun s _ ↦ mul_mem (hk₁.1 i s) (hdiag_int s r))
        (hk₂.1 r j)
    refine ⟨hmul_int, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, map_mul, normalizedValuation_det_integral hk₁,
        normalizedValuation_det_integral hk₂, one_mul, mul_one,
        normalizedValuation_cartanDiag_det hπ]
      simp
    · by_contra hno; push Not at hno
      obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ :=
        (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
      have hdiv_mem (r s : Fin 2) : ((k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) *
          k₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) r s / (π : F) ∈ 𝒪[F] := by
        obtain ⟨a, ha⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul 1).subset
          ⟨⟨_, hmul_int r s⟩, (pow_one 𝓂[F]).symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr
            (hno r s (hmul_int r s)), rfl⟩
        simp only [pow_one, smul_eq_mul, hϖ_eq] at ha
        rw [← ha.2, mul_div_cancel_left₀ _ π.ne_zero]; exact ha.1
      have hinv1 : (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
          Matrix (Fin 2) (Fin 2) F) 1 1 / (π : F) ∈ 𝒪[F] := by
        have hkprod : (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
            Matrix (Fin 2) (Fin 2) F) = (↑k₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            ((k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ : GL (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F) * (↑k₂⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
          conv_lhs => rw [show cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) =
            k₁⁻¹ * (k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂) * k₂⁻¹ by group]
          simp only [Units.val_mul]
        rw [hkprod, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
        exact sum_mem fun s _ ↦ sum_mem fun r _ ↦ by
          rw [mul_assoc, mul_div_assoc]; exact mul_mem (hk₁.2 1 r) (by
            rw [mul_comm, mul_div_assoc]; exact mul_mem (hk₂.2 s 1) (hdiv_mem r s))
      rw [coe_cartanDiag, Matrix.diagonal_apply_eq, toAdd_ofAdd, Matrix.cons_val_one,
        Matrix.cons_val_zero, zpow_zero, one_div] at hinv1
      have hv := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg π⁻¹).mp
        (show ((π⁻¹ : Fˣ) : F) ∈ 𝒪[F] by simpa [Units.val_inv_eq_inv_val] using hinv1)
      rw [map_inv, toAdd_inv, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd] at hv; omega
  · obtain ⟨μ, hμ⟩ := exists_cartan_decomp hπ g
    suffices hμ_eq : μ = lam by simpa [hμ_eq, lam] using hμ
    obtain ⟨k₁, hk₁, k₂, hk₂, hgeq⟩ := DoubleCoset.mem_doubleCoset.mp hμ
    have hdet_μ : Multiplicative.toAdd μ.val 0 + Multiplicative.toAdd μ.val 1 = m := by
      have h1 : TauCeti.normalizedValuation F (det g) =
          TauCeti.normalizedValuation F (det (cartanDiag π μ.val : GL (Fin 2) F)) := by
        rw [hgeq, map_mul, map_mul, map_mul, map_mul, normalizedValuation_det_integral hk₁,
          normalizedValuation_det_integral hk₂, one_mul, mul_one]
      have h3 := congrArg Multiplicative.toAdd
        (hdet_val.symm.trans (h1.trans (normalizedValuation_cartanDiag_det hπ μ.val)))
      simpa [Fin.sum_univ_two] using h3.symm
    have hμ1_nonneg : 0 ≤ Multiplicative.toAdd μ.val 1 := by
      have hdiag_mem : (cartanDiag π μ.val : Matrix (Fin 2) (Fin 2) F) =
          (↑k₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) *
            (↑k₂⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
        rw [show (cartanDiag π μ.val : GL (Fin 2) F) = k₁⁻¹ * g * k₂⁻¹ by rw [hgeq]; group]
        simp only [Units.val_mul]
      have hmem : ((↑k₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) *
          (↑k₂⁻¹ : Matrix (Fin 2) (Fin 2) F)) 1 1 ∈ 𝒪[F] := by
        rw [Matrix.mul_apply]; refine sum_mem fun r _ ↦ mul_mem ?_ (hk₂.2 r 1)
        rw [Matrix.mul_apply]; exact sum_mem fun s _ ↦ mul_mem (hk₁.2 1 s) (hg_int s r)
      rw [← hdiag_mem, coe_cartanDiag, Matrix.diagonal_apply_eq] at hmem
      have hv := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
        (π ^ Multiplicative.toAdd μ.val 1)).mp
        (show ((π ^ Multiplicative.toAdd μ.val 1 : Fˣ) : F) ∈ 𝒪[F] by
          simpa [Units.val_zpow_eq_zpow_val] using hmem)
      rwa [map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
        smul_eq_mul, _root_.mul_one] at hv
    have hμ1_le_zero : Multiplicative.toAdd μ.val 1 ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hμ0_pos : 0 < Multiplicative.toAdd μ.val 0 :=
        lt_of_lt_of_le hgt (μ.antitone (Fin.zero_le 1))
      have hpow_div (r : Fin 2) : (cartanDiag π μ.val : Matrix (Fin 2) (Fin 2) F) r r / (π : F) ∈
          𝒪[F] := by
        rw [coe_cartanDiag, Matrix.diagonal_apply_eq, div_eq_mul_inv,
          show ((π : F) ^ Multiplicative.toAdd μ.val r * (π : F)⁻¹) =
            ((π ^ (Multiplicative.toAdd μ.val r - 1) : Fˣ) : F) by
            rw [Units.val_zpow_eq_zpow_val, zpow_sub_one₀ π.ne_zero],
          TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_zpow, toAdd_zpow,
          (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul, _root_.mul_one]
        fin_cases r <;> [exact Int.sub_nonneg_of_le hμ0_pos; exact Int.sub_nonneg_of_le hgt]
      have hg_div : (g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ / (π : F) ∈ 𝒪[F] := by
        rw [show (g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ = ((k₁ : Matrix (Fin 2) (Fin 2) F) *
            (cartanDiag π μ.val : Matrix (Fin 2) (Fin 2) F) *
            (k₂ : Matrix (Fin 2) (Fin 2) F)) i₀ j₀ by
          rw [hgeq]; simp only [Units.val_mul, Matrix.mul_assoc], Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
        refine sum_mem fun r _ ↦ sum_mem fun s _ ↦ ?_
        by_cases hrs : s = r
        · subst hrs; rw [mul_assoc, mul_div_assoc]; exact mul_mem (hk₁.1 i₀ s) (by
            rw [mul_comm, mul_div_assoc]; exact mul_mem (hk₂.1 s j₀) (hpow_div s))
        · rw [coe_cartanDiag, Matrix.diagonal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrs,
            mul_zero, zero_mul, zero_div]; exact zero_mem _
      have hu_eq : (⟨(g : Matrix (Fin 2) (Fin 2) F) i₀ j₀, hi₀j₀⟩ : 𝒪[F]) =
          ⟨(π : F), hπ_int⟩ * ⟨(g : Matrix (Fin 2) (Fin 2) F) i₀ j₀ / (π : F), hg_div⟩ :=
        Subtype.ext (by simp [mul_div_cancel₀ _ π.ne_zero])
      have hval1 := (TauCeti.normalizedValuation_eq_one_iff π).mpr
        ((Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (valuation F))).mp (isUnit_of_mul_isUnit_left (hu_eq ▸ hu)))
      rw [(TauCeti.isUniformizer_def π).mp hπ] at hval1
      exact absurd (congrArg Multiplicative.toAdd hval1) (by decide)
    apply HeckeCosetModule.DominantCoweight.ext; apply Multiplicative.toAdd.injective
    ext i; fin_cases i
    · change Multiplicative.toAdd μ.val 0 =
        (Multiplicative.toAdd (Multiplicative.ofAdd ![(m : ℤ), 0]) : Fin 2 → ℤ) 0
      rw [toAdd_ofAdd, Matrix.cons_val_zero]; linarith
    · exact le_antisymm hμ1_le_zero hμ1_nonneg

private noncomputable def upperUnitriangularGL2Mk (x : F) :
    TauCeti.upperUnitriangularGroup (Fin 2) F :=
  transvectionUnit (Fin.zero_lt_one) x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma coe_upperUnitriangularGL2Mk (x : F) :
    ((upperUnitriangularGL2Mk x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = x := by
  rw [upperUnitriangularGL2Mk, coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne Fin.zero_ne_one, Matrix.single_apply_same, zero_add]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma upperUnitriangularGL2_eq (u : TauCeti.upperUnitriangularGroup (Fin 2) F) :
    u = upperUnitriangularGL2Mk
      (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) := by
  apply TauCeti.UpperUnitriangularGroup.ext; intro i j hij
  have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
  have hj : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
  subst hi; subst hj; exact (coe_upperUnitriangularGL2Mk _).symm

private noncomputable def upperUnitriangularGL2_quot_equiv :
    (TauCeti.upperUnitriangularGroup (Fin 2) F) ⧸
      ((integralSubgroup (Fin 2) 𝒪[F]).subgroupOf
        (TauCeti.upperUnitriangularGroup (Fin 2) F)) ≃ F ⧸ (𝒪[F] : Subring F).toAddSubgroup :=
  let U := TauCeti.upperUnitriangularGroup (Fin 2) F
  let U₀ := (integralSubgroup (Fin 2) 𝒪[F]).subgroupOf U
  let φ : U ≃* Multiplicative F :=
    { toFun u := Multiplicative.ofAdd (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1)
      invFun x := upperUnitriangularGL2Mk (Multiplicative.toAdd x)
      left_inv u := (upperUnitriangularGL2_eq u).symm
      right_inv x := Multiplicative.toAdd.injective (coe_upperUnitriangularGL2Mk _)
      map_mul' a b := Multiplicative.toAdd.injective (by
        conv_lhs => rw [upperUnitriangularGL2_eq a, upperUnitriangularGL2_eq b,
          upperUnitriangularGL2Mk, upperUnitriangularGL2Mk, transvectionUnit_mul]
        exact (coe_upperUnitriangularGL2Mk _).trans rfl) }
  { toFun := Quotient.lift (fun u ↦ QuotientAddGroup.mk (Multiplicative.toAdd (φ u)))
      fun u₁ u₂ h ↦ by
        change (QuotientGroup.leftRel U₀) u₁ u₂ at h; rw [QuotientGroup.leftRel_apply] at h
        have hh : u₁⁻¹ * u₂ ∈ U₀ := h
        rw [Subgroup.mem_subgroupOf, show u₁⁻¹ * u₂ = upperUnitriangularGL2Mk _ from
          upperUnitriangularGL2_eq _, upperUnitriangularGL2Mk,
          transvectionUnit_mem_integral_iff] at hh
        change Multiplicative.toAdd (φ (u₁⁻¹ * u₂)) ∈ (𝒪[F] : Subring F).toAddSubgroup at hh
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hh
        exact QuotientAddGroup.eq.mpr hh
    invFun := Quotient.lift (fun x ↦ (QuotientGroup.mk (upperUnitriangularGL2Mk x) : U ⧸ U₀))
      fun x₁ x₂ h ↦ by
        change (QuotientAddGroup.leftRel (𝒪[F] : Subring F).toAddSubgroup) x₁ x₂ at h
        rw [QuotientAddGroup.leftRel_apply] at h; rw [QuotientGroup.eq]
        change (upperUnitriangularGL2Mk x₁)⁻¹ * upperUnitriangularGL2Mk x₂ ∈ U₀
        rwa [upperUnitriangularGL2Mk, transvectionUnit_inv, upperUnitriangularGL2Mk,
          transvectionUnit_mul, Subgroup.mem_subgroupOf, transvectionUnit_mem_integral_iff]
    left_inv q := Quotient.inductionOn' q fun u ↦
      congrArg QuotientGroup.mk (upperUnitriangularGL2_eq u).symm
    right_inv q := Quotient.inductionOn' q fun x ↦
      congrArg QuotientAddGroup.mk (coe_upperUnitriangularGL2Mk x) }

private lemma gl2_coset_mem_doubleCoset_iff {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m r : ℕ) (hr : r ≤ m) (u : F) :
    (cartanDiag π (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]) : GL (Fin 2) F) *
        (upperUnitriangularGL2Mk u : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) :
          GL (Fin 2) F) (integralSubgroup (Fin 2) 𝒪[F]) (integralSubgroup (Fin 2) 𝒪[F]) ↔
      if r = 0 then u ∈ 𝒪[F]
      else if r = m then ((π : F) ^ m) * u ∈ 𝒪[F]
      else ∃ x : Fˣ, ((π : F) ^ r) * u = (x : F) ∧
        Multiplicative.toAdd (TauCeti.normalizedValuation F x) = 0 := by
  let g : GL (Fin 2) F :=
    (cartanDiag π (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]) : GL (Fin 2) F) *
      (upperUnitriangularGL2Mk u : GL (Fin 2) F)
  have hg_mat : (g : Matrix (Fin 2) (Fin 2) F) =
      !![(π : F) ^ r, (π : F) ^ r * u; 0, (π : F) ^ (m - r)] := by
    ext i j
    change ((cartanDiag π (Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]) :
        Matrix (Fin 2) (Fin 2) F) *
      (((upperUnitriangularGL2Mk u : TauCeti.upperUnitriangularGroup (Fin 2) F) :
        GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) i j = _
    rw [coe_cartanDiag, upperUnitriangularGL2Mk, coe_transvectionUnit, Matrix.transvection]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.single_apply, zpow_natCast]
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  have hdet_g : TauCeti.normalizedValuation F (det g) = Multiplicative.ofAdd (m : ℤ) := by
    have hd : det g = π ^ m := Units.ext (by
      change (g : Matrix (Fin 2) (Fin 2) F).det = (π : F) ^ m
      rw [hg_mat, Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← pow_add,
        Nat.add_sub_cancel' hr])
    rw [hd, map_pow, (TauCeti.isUniformizer_def π).mp hπ, ← ofAdd_nsmul, nsmul_eq_mul,
      _root_.mul_one]
  rw [gl2_mem_doubleCoset_diag_pow_one_iff hπ m g]
  have hpow_int (k : ℕ) : (π : F) ^ k ∈ 𝒪[F] := (𝒪[F]).pow_mem hπ_int k
  have hpow_unit (k : ℕ) : IsUnit (⟨(π : F) ^ k, hpow_int k⟩ : 𝒪[F]) ↔ k = 0 := by
    refine ⟨fun hk ↦ ?_, fun hk ↦ by
      subst hk; exact (show (⟨(π : F) ^ 0, hpow_int 0⟩ : 𝒪[F]) = 1 from
        Subtype.ext (pow_zero _)) ▸ isUnit_one (M := 𝒪[F])⟩
    by_contra hk0
    have hv := (TauCeti.normalizedValuation_eq_one_iff (π ^ k)).mpr
      ((Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (valuation F))).mp hk)
    rw [map_pow, (TauCeti.isUniformizer_def π).mp hπ, ← ofAdd_nsmul, nsmul_eq_mul,
      _root_.mul_one] at hv
    exact hk0 (by simpa using congrArg Multiplicative.toAdd hv)
  by_cases hr0 : r = 0
  · subst hr0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine ⟨fun ⟨hint, _, _⟩ ↦ by simpa [hg_mat] using hint 0 1, fun hu ↦ ?_⟩
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, one_mem, zero_mem, hu,
      hpow_int], hdet_g, 0, 0, by simp [hg_mat, one_mem],
      (show (⟨(g : Matrix (Fin 2) (Fin 2) F) 0 0, by simp [hg_mat, one_mem]⟩ : 𝒪[F]) = 1 from
        Subtype.ext (by simp [hg_mat])) ▸ isUnit_one (M := 𝒪[F])⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    by_cases hrm : r = m
    · subst hrm; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine ⟨fun ⟨hint, _, _⟩ ↦ by simpa [hg_mat] using hint 0 1, fun hu ↦ ?_⟩
      exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, one_mem, zero_mem, hu,
        hpow_int], hdet_g, 1, 1, by simp [hg_mat, one_mem],
        (show (⟨(g : Matrix (Fin 2) (Fin 2) F) 1 1, by simp [hg_mat, one_mem]⟩ : 𝒪[F]) = 1 from
          Subtype.ext (by simp [hg_mat])) ▸ isUnit_one (M := 𝒪[F])⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
      have hmr : 0 < m - r := Nat.sub_pos_of_lt (lt_of_le_of_ne hr hrm)
      refine ⟨fun ⟨hint, _, i, j, hij, hu⟩ ↦ ?_, fun ⟨x, hx, hxv⟩ ↦ ?_⟩
      · have hi0 : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j
          · simp only [hg_mat, Matrix.of_apply] at hij hu
            exact absurd ((hpow_unit r).mp (by simpa using hu)) hr0
          · exact ⟨rfl, rfl⟩
          · simp only [hg_mat, Matrix.of_apply] at hu; exact absurd hu not_isUnit_zero
          · simp only [hg_mat, Matrix.of_apply] at hij hu
            exact absurd ((hpow_unit (m - r)).mp (by simpa using hu)) hmr.ne'
        rcases hi0 with ⟨rfl, rfl⟩
        have hnz : (π : F) ^ r * u ≠ 0 := fun h0 ↦ by
          have hzero : (0 : 𝒪[F]) = ⟨(g : Matrix (Fin 2) (Fin 2) F) 0 1, hij⟩ :=
            Subtype.ext (by simp [hg_mat, h0])
          rw [← hzero] at hu; exact not_isUnit_zero hu
        exact ⟨Units.mk0 _ hnz, rfl, congrArg Multiplicative.toAdd
          ((TauCeti.normalizedValuation_eq_one_iff _).mpr
            ((Valuation.Integers.isUnit_iff_valuation_eq_one
              (Valuation.integer.integers (valuation F))).mp (by simpa [hg_mat] using hu)))⟩
      · have hx_int : (x : F) ∈ 𝒪[F] := by
          rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hxv]
        exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hg_mat, zero_mem, hpow_int, hx,
          hx_int], hdet_g, 0, 1, by simpa [hg_mat, hx] using hx_int, by
          simpa [hg_mat, hx] using (Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (valuation F))).mpr
            ((TauCeti.normalizedValuation_eq_one_iff x).mp (Multiplicative.toAdd.injective
              (by simp [hxv])))⟩

/-- Exact cardinality of the weight-`(r, m - r)` Iwasawa fiber inside the `GL_2(F)` double coset
`K₀ diag(π^m, 1) K₀ / K₀` for `r ≤ m`. -/
theorem gl2_iwasawa_coset_card_eq {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (m r : ℕ) (hr : r ≤ m) :
    ((HeckeCoset.smulOrbit (integralSubgroup (Fin 2) 𝒪[F])
        ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1).filter fun z ↦
      HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) z =
        Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]).card =
      if r = 0 then 1
      else if r = m then Nat.card 𝓀[F] ^ m
      else Nat.card 𝓀[F] ^ r - Nat.card 𝓀[F] ^ (r - 1) := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let ν : Multiplicative (Fin 2 → ℤ) := Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)]
  let d : (⊤ : Submonoid (GL (Fin 2) F)) :=
    ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩
  let S := (HeckeCoset.smulOrbit K₀ d 1).filter fun z ↦
    HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) z = ν
  let e := (upperUnipotentFiberEquiv hπ ν).symm.trans (upperUnitriangularGL2_quot_equiv (F := F))
  let memD (u : F) : Prop :=
    (cartanDiag π ν : GL (Fin 2) F) * (upperUnitriangularGL2Mk u : GL (Fin 2) F) ∈
      DoubleCoset.doubleCoset (d : GL (Fin 2) F) K₀ K₀
  have hmemD_well (u₁ u₂ : F) (h : QuotientAddGroup.mk u₁ =
      (QuotientAddGroup.mk u₂ : F ⧸ (𝒪[F] : Subring F).toAddSubgroup)) : memD u₁ = memD u₂ := by
    rw [QuotientAddGroup.eq] at h
    have hdiff : u₂ - u₁ ∈ 𝒪[F] := by
      have h' : -u₁ + u₂ ∈ 𝒪[F] := h; rwa [neg_add_eq_sub] at h'
    have hmulK (a b : F) (hab : b - a ∈ 𝒪[F]) : memD a → memD b := fun ha ↦ by
      have hk : ((upperUnitriangularGL2Mk (b - a) : GL (Fin 2) F)) ∈ K₀ :=
        (transvectionUnit_mem_integral_iff Fin.zero_lt_one _).mpr hab
      have hmul : (cartanDiag π ν : GL (Fin 2) F) * (upperUnitriangularGL2Mk b : GL (Fin 2) F) =
          ((cartanDiag π ν : GL (Fin 2) F) * (upperUnitriangularGL2Mk a : GL (Fin 2) F)) *
            (upperUnitriangularGL2Mk (b - a) : GL (Fin 2) F) := by
        rw [mul_assoc]; congr 1
        rw [← Subgroup.coe_mul, upperUnitriangularGL2Mk, upperUnitriangularGL2Mk,
          upperUnitriangularGL2Mk, transvectionUnit_mul]
        congr 2; ring
      obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp ha
      refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * _, K₀.mul_mem hk₂ hk, ?_⟩
      rw [hmul, h]; group
    exact propext ⟨hmulK u₁ u₂ hdiff, hmulK u₂ u₁ (by simpa [neg_sub] using (𝒪[F]).neg_mem hdiff)⟩
  let T : Set (F ⧸ (𝒪[F] : Subring F).toAddSubgroup) :=
    { q | Quotient.lift memD (fun a b hab ↦ hmemD_well a b (Quotient.sound hab)) q }
  have hS_card : S.card = T.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun z hz ↦ e ⟨z, (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2⟩)
      (fun z hz ↦ ?_) (fun z₁ z₂ _ _ h ↦ congrArg Subtype.val (e.injective h)) (fun q hq ↦ ?_)
    · obtain ⟨hzmem, hwt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      set q0 := e ⟨z, hwt⟩
      have hzu' : (upperUnipotentFiberEquiv hπ ν)
          (upperUnitriangularGL2_quot_equiv.symm q0) = ⟨z, hwt⟩ := by simp [q0, e]
      change Quotient.lift memD _ q0
      revert hzu'; induction q0 using Quotient.inductionOn' with
      | h u =>
        intro hzu'
        have hzu : z = HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π ν : GL (Fin 2) F) *
            (upperUnitriangularGL2Mk u : GL (Fin 2) F), Submonoid.mem_top _⟩ :=
          (congrArg Subtype.val hzu').symm
        rw [hzu, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul] at hzmem
        exact hzmem
    · refine ⟨((upperUnipotentFiberEquiv hπ ν) (upperUnitriangularGL2_quot_equiv.symm q)).1,
        ?_, by simp [e]⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨?_, ((upperUnipotentFiberEquiv hπ ν) (upperUnitriangularGL2_quot_equiv.symm q)).2⟩
      induction q using Quotient.inductionOn' with
      | h u =>
        change HeckeCoset.mk ⊥ K₀ ⟨(cartanDiag π ν : GL (Fin 2) F) *
          (upperUnitriangularGL2Mk u : GL (Fin 2) F), Submonoid.mem_top _⟩ ∈ _
        rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
        exact hq
  rw [hS_card]
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := F) π).mp hπ
  have hpi_pow_mem_ideal (k : ℕ) (x : F) (hx : x ∈ 𝒪[F]) :
      (⟨(π : F) ^ k * x, (𝒪[F]).mul_mem ((𝒪[F]).pow_mem (hϖ_eq ▸ ϖ.2) k) hx⟩ : 𝒪[F]) ∈
        𝓂[F] ^ k := by
    have him : ((ϖ ^ k * ⟨x, hx⟩ : 𝒪[F]) : F) ∈ ((↑) : 𝒪[F] → F) '' ↑(𝓂[F] ^ k) := by
      rw [hϖ_irr.image_maximalIdeal_pow_eq_smul k]
      exact ⟨x, hx, by simp [smul_eq_mul]⟩
    obtain ⟨y, hy, hy_eq⟩ := him
    have hin : (ϖ ^ k * ⟨x, hx⟩ : 𝒪[F]) ∈ 𝓂[F] ^ k := (Subtype.ext hy_eq) ▸ hy
    convert hin using 1; ext; simp [hϖ_eq]
  have hquot_mk_eq (r' : ℕ) (a₁ a₂ : 𝒪[F]) :
      Ideal.Quotient.mk (𝓂[F] ^ r') a₁ = Ideal.Quotient.mk (𝓂[F] ^ r') a₂ ↔
        (QuotientAddGroup.mk ((a₁ : F) / (π : F) ^ r') :
          F ⧸ (𝒪[F] : Subring F).toAddSubgroup) =
          QuotientAddGroup.mk ((a₂ : F) / (π : F) ^ r') := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, QuotientAddGroup.eq]
    have hpow_ne : (π : F) ^ r' ≠ 0 := pow_ne_zero r' π.ne_zero
    refine ⟨fun hsub ↦ ?_, fun hdiv ↦ ?_⟩
    · obtain ⟨b, hb, hb_eq⟩ := (hϖ_irr.image_maximalIdeal_pow_eq_smul r').subset
        ⟨a₁ - a₂, hsub, rfl⟩
      have hb2 : (π : F) ^ r' * b = (a₁ : F) - (a₂ : F) := by simpa [hϖ_eq] using hb_eq
      change -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' ∈ 𝒪[F]
      rw [show -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' = -b by
        field_simp [hpow_ne]; rw [hb2]; ring]
      exact neg_mem hb
    · change -((a₁ : F) / (π : F) ^ r') + (a₂ : F) / (π : F) ^ r' ∈ 𝒪[F] at hdiv
      have hneg := (𝓂[F] ^ r').neg_mem (hpi_pow_mem_ideal r' _ hdiv)
      convert hneg using 1; ext; simp [mul_add, mul_div_cancel₀ _ hpow_ne]; ring
  let gq : 𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F]) → F ⧸ (𝒪[F] : Subring F).toAddSubgroup :=
    Quotient.lift (fun a ↦ QuotientAddGroup.mk ((a : F) / (π : F) ^ r))
      fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mp (Quotient.sound h)
  by_cases hr0 : r = 0
  · subst hr0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hT0 : T = {QuotientAddGroup.mk 0} := Set.ext fun q ↦ Quotient.inductionOn' q fun u ↦ by
      change memD u ↔ QuotientAddGroup.mk u = (QuotientAddGroup.mk 0 :
        F ⧸ (𝒪[F] : Subring F).toAddSubgroup)
      dsimp only [memD]
      rw [gl2_coset_mem_doubleCoset_iff hπ m 0 hr u, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        QuotientAddGroup.eq, add_zero]; exact (𝒪[F]).neg_mem_iff.symm
    rw [hT0, Set.ncard_singleton]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
    by_cases hrm : r = m
    · subst hrm; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hBij : Set.BijOn gq (Set.univ : Set (𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F]))) T := by
        refine ⟨fun q _ ↦ Quotient.inductionOn' q (fun a ↦ ?_), fun q₁ _ q₂ _ h ↦
          Quotient.inductionOn₂' q₁ q₂ (fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mpr h) h,
          fun q hq ↦ Quotient.inductionOn' q (fun u hu ↦ ?_) hq⟩
        · change memD ((a : F) / (π : F) ^ r); dsimp only [memD]
          rw [gl2_coset_mem_doubleCoset_iff hπ r r le_rfl,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_div_cancel₀ _ (pow_ne_zero r π.ne_zero)]
          exact a.2
        · change memD u at hu; dsimp only [memD] at hu
          rw [gl2_coset_mem_doubleCoset_iff hπ r r le_rfl,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hu
          refine ⟨Ideal.Quotient.mk (𝓂[F] ^ r) ⟨(π : F) ^ r * u, hu⟩, trivial, ?_⟩
          change QuotientAddGroup.mk (((π : F) ^ r * u) / (π : F) ^ r) = QuotientAddGroup.mk u
          rw [mul_div_cancel_left₀ _ (pow_ne_zero r π.ne_zero)]
      rw [← hBij.ncard_eq, Set.ncard_univ]
      exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow r
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
      let S₀ : Set (𝒪[F] ⧸ (𝓂[F] ^ r : Ideal 𝒪[F])) :=
        Ideal.Quotient.mk (𝓂[F] ^ r) ''
          {x : 𝒪[F] | _root_.IsDiscreteValuationRing.addVal 𝒪[F] x = 0}
      have hBij : Set.BijOn gq S₀ T := by
        refine ⟨?_, fun q₁ _ q₂ _ h ↦ Quotient.inductionOn₂' q₁ q₂
            (fun a₁ a₂ h ↦ (hquot_mk_eq r a₁ a₂).mpr h) h, ?_⟩
        · rintro q ⟨a, ha0, rfl⟩
          change memD ((a : F) / (π : F) ^ r); dsimp only [memD]
          rw [gl2_coset_mem_doubleCoset_iff hπ m r hr,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hrm, mul_div_cancel₀ _ (pow_ne_zero r π.ne_zero)]
          have ha_unit : IsUnit a := by
            rw [← IsLocalRing.notMem_maximalIdeal]
            intro hm
            have hle := (TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal
              (n := 1) (x := a)).mp (by simpa using hm)
            rw [ha0] at hle; exact absurd hle (by decide)
          have ha_nz : (a : F) ≠ 0 := fun h0 ↦
            not_isUnit_zero ((show (0 : 𝒪[F]) = a from Subtype.ext h0.symm) ▸ ha_unit)
          refine ⟨Units.mk0 (a : F) ha_nz, rfl, ?_⟩
          have hv1 := (TauCeti.normalizedValuation_eq_one_iff (Units.mk0 (a : F) ha_nz)).mpr
            ((Valuation.Integers.isUnit_iff_valuation_eq_one
              (Valuation.integer.integers (valuation F))).mp ha_unit)
          simpa using congrArg Multiplicative.toAdd hv1
        · intro q hq; induction q using Quotient.inductionOn' with
          | h u =>
            change memD u at hq; dsimp only [memD] at hq
            rw [gl2_coset_mem_doubleCoset_iff hπ m r hr,
              ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
              ite_eq_right_iff.mpr fun h ↦ absurd h hrm] at hq
            obtain ⟨x, hx, hxv⟩ := hq
            have hx_int : (x : F) ∈ 𝒪[F] := by
              rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, hxv]
            have hx_unit : IsUnit (⟨(x : F), hx_int⟩ : 𝒪[F]) :=
              (Valuation.Integers.isUnit_iff_valuation_eq_one
                (Valuation.integer.integers (valuation F))).mpr
                ((TauCeti.normalizedValuation_eq_one_iff x).mp (Multiplicative.toAdd.injective
                  (by simp [hxv])))
            refine ⟨Ideal.Quotient.mk (𝓂[F] ^ r) ⟨(x : F), hx_int⟩,
              ⟨⟨(x : F), hx_int⟩, _root_.IsDiscreteValuationRing.addVal_eq_zero_of_unit
                hx_unit.unit, rfl⟩, ?_⟩
            change QuotientAddGroup.mk ((x : F) / (π : F) ^ r) = QuotientAddGroup.mk u
            rw [← hx, mul_div_cancel_left₀ _ (pow_ne_zero r π.ne_zero)]
      rw [← hBij.ncard_eq]
      simpa [Nat.sub_zero] using TauCeti.ncard_image_quotient_mk_addVal_eq (A := 𝒪[F])
        (s := 0) (r := r) (Nat.pos_of_ne_zero hr0)

/-- `S_2`-swap invariance of the Satake transform on single Cartan basis elements of `GL_2(F)`. -/
theorem gl2_satake_swap_coeff_eq {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (lam : HeckeCosetModule.DominantCoweight 2)
    (ν : Multiplicative (Fin 2 → ℤ)) :
    (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F])
          (integralSubgroup (Fin 2) 𝒪[F]) ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff
        (Equiv.swap (0 : Fin 2) 1 • ν) =
      (HeckeCosetModule.satakeTransform (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) (modularHalfChar F 2)
        (HeckeCosetModule.single ℂ (HeckeCoset.mk (integralSubgroup (Fin 2) 𝒪[F])
          (integralSubgroup (Fin 2) 𝒪[F]) ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1)).coeff
        ν := by
  classical
  let K₀ := integralSubgroup (Fin 2) 𝒪[F]
  let b := Multiplicative.toAdd lam.val 1
  let m : ℕ := (Multiplicative.toAdd lam.val 0 - b).toNat
  have hm_eq : (m : ℤ) = Multiplicative.toAdd lam.val 0 - b :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone (Fin.zero_le 1)))
  let z_b : GL (Fin 2) F := scalar (Fin 2) (π ^ b)
  have hz_cent (g : GL (Fin 2) F) : z_b * g = g * z_b := Units.ext (by
    rw [Units.val_mul, Units.val_mul, coe_scalar, Matrix.scalar_apply]
    ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hlam_split : (cartanDiag π lam.val : GL (Fin 2) F) =
      z_b * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) := by
    ext i j; simp only [Units.val_mul, coe_cartanDiag, z_b, coe_scalar, Matrix.scalar_apply,
      Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]; split_ifs with hij
    · subst hij; revert i; rw [Fin.forall_fin_two]; constructor
      · simp only [toAdd_ofAdd, Matrix.cons_val_zero, Units.val_zpow_eq_zpow_val,
          ← zpow_add₀ π.ne_zero]
        exact congrArg ((π : F) ^ ·) (by linarith [hm_eq])
      · simp [b]
    · rfl
  let shift (μ : Multiplicative (Fin 2 → ℤ)) : Multiplicative (Fin 2 → ℤ) :=
    Multiplicative.ofAdd ![(Multiplicative.toAdd μ 0 - b), (Multiplicative.toAdd μ 1 - b)]
  have hshift_sum (μ : Multiplicative (Fin 2 → ℤ)) :
      (Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
        (coweightHom F 2) z = μ)
        (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1)).card =
      (Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
        (coweightHom F 2) z = shift μ)
        (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]),
          Submonoid.mem_top _⟩ 1)).card := by
    let φFun (c : GL (Fin 2) F) (z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀) :
        HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ :=
      HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩
    have hφ_cancel (c : GL (Fin 2) F) (hc : ∀ g, c * g = g * c) (z) : φFun c⁻¹ (φFun c z) = z := by
      conv_rhs => rw [← HeckeCoset.mk_rep z]
      rw [HeckeCoset.mk_bot_eq_mk_bot]
      have hmem := HeckeCoset.inv_rep_mul_mem (H := K₀)
        (⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩ : (⊤ : Submonoid (GL (Fin 2) F)))
      have heq : (c⁻¹ * ((HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F),
          Submonoid.mem_top _⟩).rep : GL (Fin 2) F))⁻¹ * (z.rep : GL (Fin 2) F) =
          ((HeckeCoset.mk ⊥ K₀ ⟨c * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩).rep :
            GL (Fin 2) F)⁻¹ * (c * (z.rep : GL (Fin 2) F)) := by
        rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
      exact heq ▸ hmem
    let φ : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ ≃
        HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀ :=
      { toFun := φFun z_b⁻¹, invFun := φFun z_b
        left_inv z := by
          simpa using hφ_cancel z_b⁻¹ (fun g ↦ (Commute.inv_left (hz_cent g)).eq) z
        right_inv z := hφ_cancel z_b hz_cent z }
    have hφ_wt (z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀) :
        HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2) (φ z) =
          shift (HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
            (coweightHom F 2) z) := by
      let z_tri : TauCeti.upperTriangularGroup (Fin 2) F :=
        TauCeti.UpperTriangularGroup.diagonalHom fun _ ↦ π ^ (-b)
      have hz_tri : (z_tri : GL (Fin 2) F) = z_b⁻¹ := Units.ext (by
        rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe]
        change Matrix.diagonal (fun _ : Fin 2 ↦ ((π ^ (-b) : Fˣ) : F)) =
          ((z_b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        rw [show z_b⁻¹ = scalar (Fin 2) (π ^ (-b)) by
              dsimp [z_b]; rw [← map_inv, ← _root_.zpow_neg],
            coe_scalar]
        ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply])
      have hrep := HeckeCosetModule.iwasawaWeight_mk_left_mul (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) z_tri (z.rep : GL (Fin 2) F)
      rw [HeckeCoset.mk_rep z] at hrep
      change HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2) (coweightHom F 2)
        (HeckeCoset.mk ⊥ K₀ ⟨z_b⁻¹ * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩) = _
      rw [← hz_tri, hrep]; apply Multiplicative.toAdd.injective; ext i
      rw [toAdd_mul, Pi.add_apply, coweightHom_apply, TauCeti.UpperTriangularGroup.diag_diagonalHom,
        map_zpow, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        _root_.mul_one]
      fin_cases i <;> simp [shift, sub_eq_add_neg, add_comm]
    have hφ_orb (z : HeckeCoset (⊤ : Submonoid (GL (Fin 2) F)) ⊥ K₀) :
        z ∈ HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1 ↔
          φ z ∈ HeckeCoset.smulOrbit K₀ ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]),
            Submonoid.mem_top _⟩ 1 := by
      have hz1 : z ∈ HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1 ↔
          (z.rep : GL (Fin 2) F) ∈ DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin 2) F)
            K₀ K₀ := by
        conv_lhs => rw [← HeckeCoset.mk_rep z]
        rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
      have hz2 : φ z ∈ HeckeCoset.smulOrbit K₀
            ⟨cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]), Submonoid.mem_top _⟩ 1 ↔
          z_b⁻¹ * (z.rep : GL (Fin 2) F) ∈ DoubleCoset.doubleCoset
            (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) : GL (Fin 2) F) K₀ K₀ := by
        change HeckeCoset.mk ⊥ K₀ ⟨z_b⁻¹ * (z.rep : GL (Fin 2) F), Submonoid.mem_top _⟩ ∈ _ ↔ _
        rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
      rw [hz1, hz2, hlam_split]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
        calc z_b⁻¹ * (z.rep : GL (Fin 2) F)
            = z_b⁻¹ * (k₁ * (z_b * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0])) * k₂) := by
              rw [h]
          _ = (z_b⁻¹ * (k₁ * z_b)) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by
              group
          _ = (z_b⁻¹ * (z_b * k₁)) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by
              rw [hz_cent k₁]
          _ = _ := by group
      · obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := DoubleCoset.mem_doubleCoset.mp h
        refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
        calc (z.rep : GL (Fin 2) F) = z_b * (z_b⁻¹ * (z.rep : GL (Fin 2) F)) := by group
          _ = z_b * (k₁ * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂) := by rw [h]
          _ = (z_b * k₁) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by group
          _ = (k₁ * z_b) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by
            rw [hz_cent k₁]
          _ = _ := by group
    refine Finset.card_bij (fun z _ ↦ φ z) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ φ.injective h)
      (fun w hw ↦ ?_)
    · rw [Finset.mem_filter] at hz ⊢; exact ⟨(hφ_orb z).mp hz.1, hz.2 ▸ hφ_wt z⟩
    · rw [Finset.mem_filter] at hw; refine ⟨φ.symm w, Finset.mem_filter.mpr ⟨?_, ?_⟩,
        φ.apply_symm_apply w⟩
      · exact (hφ_orb (φ.symm w)).mpr (by simpa using hw.1)
      · have hw' := hφ_wt (φ.symm w); rw [φ.apply_symm_apply, hw.2] at hw'
        exact Multiplicative.toAdd.injective (by
          ext i; have hi := congrFun (congrArg Multiplicative.toAdd hw') i
          fin_cases i <;> simp [shift] at hi ⊢ <;> omega)
  have hvanish (μ : Multiplicative (Fin 2 → ℤ))
      (hnot : ¬ (0 ≤ Multiplicative.toAdd μ 0 - b ∧ 0 ≤ Multiplicative.toAdd μ 1 - b ∧
        (Multiplicative.toAdd μ 0 - b) + (Multiplicative.toAdd μ 1 - b) = m)) :
      (Finset.filter (fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F 2)
        (coweightHom F 2) z = μ)
        (HeckeCoset.smulOrbit K₀ ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1)).card = 0 := by
    by_contra hne0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    rw [Finset.mem_filter] at hz
    have hz1 := hz.1
    rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff,
      Submonoid.coe_one, inv_one, one_mul] at hz1
    obtain ⟨b', hb', k', hk', hzk⟩ := exists_iwasawa_upper F 2 (z.rep : GL (Fin 2) F)
    have hμ_eq : coweightHom F 2 ⟨b', hb'⟩ = μ :=
      (HeckeCosetModule.iwasawaWeight_mk_of_eq_mul (exists_iwasawa_upper F 2)
        (integralSubgroup_le_ker_coweightHom (F := F) 2) hb' hk' hzk).symm.trans
        ((congrArg _ (HeckeCoset.mk_rep z)).trans hz.2)
    have hb'_mem : b' ∈ DoubleCoset.doubleCoset (cartanDiag π lam.val : GL (Fin 2) F) K₀ K₀ := by
      obtain ⟨k₁, hk₁, k₂, hk₂, hz_eq⟩ := DoubleCoset.mem_doubleCoset.mp hz1
      exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * k'⁻¹, K₀.mul_mem hk₂ (K₀.inv_mem hk'),
        by rw [show b' = z.rep * k'⁻¹ by rw [hzk]; group, hz_eq]; group⟩
    obtain ⟨k₁, hk₁, k₂, hk₂, hb'_eq⟩ := DoubleCoset.mem_doubleCoset.mp hb'_mem
    have hdet : Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 =
        Multiplicative.toAdd lam.val 0 + Multiplicative.toAdd lam.val 1 := by
      have h1 := normalizedValuation_cartanDiag_det hπ lam.val
      have h2 : TauCeti.normalizedValuation F (det b') =
          TauCeti.normalizedValuation F (det (cartanDiag π lam.val : GL (Fin 2) F)) := by
        rw [hb'_eq, map_mul, map_mul, map_mul, map_mul, normalizedValuation_det_integral hk₁,
          normalizedValuation_det_integral hk₂, one_mul, mul_one]
      have h3 : Multiplicative.toAdd (TauCeti.normalizedValuation F (det b')) =
          Multiplicative.toAdd μ 0 + Multiplicative.toAdd μ 1 := by
        have hdet_u : det b' = ∏ i : Fin 2, TauCeti.UpperTriangularGroup.diag ⟨b', hb'⟩ i :=
          Units.ext (by
            change (b' : Matrix (Fin 2) (Fin 2) F).det = _
            rw [Matrix.det_of_isUpperTriangular
              (TauCeti.UpperTriangularGroup.isUpperTriangular ⟨b', hb'⟩), Fin.prod_univ_two]
            simp [TauCeti.UpperTriangularGroup.diag_apply_val])
        rw [hdet_u, Fin.prod_univ_two, map_mul, toAdd_mul, ← coweightHom_apply ⟨b', hb'⟩ 0,
          ← coweightHom_apply ⟨b', hb'⟩ 1, hμ_eq]
      rw [← h3, h2, h1, toAdd_ofAdd, Fin.sum_univ_two]
    have hdiag_inv (i : Fin 2) : 0 ≤ Multiplicative.toAdd μ i - b := by
      have hm0 : z_b⁻¹ * b' ∈ DoubleCoset.doubleCoset
          (cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) : GL (Fin 2) F) K₀ K₀ := by
        rw [hb'_eq, hlam_split]
        refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
        calc z_b⁻¹ * (k₁ * (z_b * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0])) * k₂)
            = (z_b⁻¹ * (k₁ * z_b)) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by
              group
          _ = (z_b⁻¹ * (z_b * k₁)) * cartanDiag π (Multiplicative.ofAdd ![(m : ℤ), 0]) * k₂ := by
              rw [hz_cent k₁]
          _ = _ := by group
      have hm_int := ((gl2_mem_doubleCoset_diag_pow_one_iff hπ m _).mp hm0).1 i i
      have hb'ii : ((z_b⁻¹ * b' : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i i =
          ((π ^ (-b) * TauCeti.UpperTriangularGroup.diag ⟨b', hb'⟩ i : Fˣ) : F) := by
        rw [Units.val_mul, show ((z_b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
            Matrix.diagonal (fun _ ↦ ((π ^ (-b) : Fˣ) : F)) from by
          rw [show z_b⁻¹ = scalar (Fin 2) (π ^ (-b)) by
                dsimp [z_b]; rw [← map_inv, ← _root_.zpow_neg],
              coe_scalar]
          ext r c; simp [Matrix.scalar_apply, Matrix.diagonal_apply],
          Matrix.diagonal_mul, Units.val_mul]
        exact congrArg (((π ^ (-b) : Fˣ) : F) * ·)
          (TauCeti.UpperTriangularGroup.diag_apply_val ⟨b', hb'⟩ i).symm
      rw [hb'ii, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_zpow,
        toAdd_mul, toAdd_zpow, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd, smul_eq_mul,
        _root_.mul_one, ← coweightHom_apply ⟨b', hb'⟩ i, hμ_eq] at hm_int
      omega
    exact hnot ⟨hdiag_inv 0, hdiag_inv 1, by omega⟩
  rw [satakeTransform_single_coeff_eq, satakeTransform_single_coeff_eq]
  by_cases hvalid : 0 ≤ Multiplicative.toAdd ν 0 - b ∧ 0 ≤ Multiplicative.toAdd ν 1 - b ∧
      (Multiplicative.toAdd ν 0 - b) + (Multiplicative.toAdd ν 1 - b) = m
  · let r : ℕ := (Multiplicative.toAdd ν 0 - b).toNat
    have hr_eq : (r : ℤ) = Multiplicative.toAdd ν 0 - b := Int.toNat_of_nonneg hvalid.1
    have hr_le : r ≤ m := by omega
    have hshift_eq : shift ν = Multiplicative.ofAdd ![(r : ℤ), ((m - r : ℕ) : ℤ)] := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [shift] <;> omega
    have hshift_s_eq : shift (Equiv.swap (0 : Fin 2) 1 • ν) =
        Multiplicative.ofAdd ![((m - r : ℕ) : ℤ), ((m - (m - r) : ℕ) : ℤ)] := by
      apply Multiplicative.toAdd.injective; ext i; fin_cases i <;>
        simp [shift, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> omega
    rw [hshift_sum ν, hshift_sum (Equiv.swap (0 : Fin 2) 1 • ν), hshift_eq, hshift_s_eq,
      gl2_iwasawa_coset_card_eq hπ m r hr_le,
      gl2_iwasawa_coset_card_eq hπ m (m - r) (Nat.sub_le m r)]
    have hmod (μ : Multiplicative (Fin 2 → ℤ)) :
        (modularHalfChar F 2 μ : ℂ) = (sqrtResidueUnit F : ℂ) ^
          (Multiplicative.toAdd μ 1 - Multiplicative.toAdd μ 0) := by
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [modularHalfChar_apply, Fin.sum_univ_two, hf0, hf1]
      simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, neg_sub]; rfl
    rw [hmod ν, hmod (Equiv.swap (0 : Fin 2) 1 • ν)]
    have hexp_swap : Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 1 -
        Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 0 =
        Multiplicative.toAdd ν 0 - Multiplicative.toAdd ν 1 := by
      simp [HeckeCosetModule.perm_smul_multiplicative_apply]
    rw [hexp_swap]
    set q : ℂ := (Nat.card 𝓀[F] : ℂ)
    have hsq : ((sqrtResidueUnit F : ℂˣ) : ℂ) ^ 2 = q := sqrtResidueUnit_sq F
    have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hsr_ne : ((sqrtResidueUnit F : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have hexp : Multiplicative.toAdd ν 1 - Multiplicative.toAdd ν 0 = (m : ℤ) - 2 * (r : ℤ) := by
      omega
    have hexp_s : Multiplicative.toAdd ν 0 - Multiplicative.toAdd ν 1 = 2 * (r : ℤ) - (m : ℤ) := by
      omega
    rw [hexp, hexp_s]
    have hsplit_s : ((sqrtResidueUnit F : ℂˣ) : ℂ) ^ (2 * (r : ℤ) - (m : ℤ)) =
        ((sqrtResidueUnit F : ℂˣ) : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ)) *
          q ^ (2 * (r : ℤ) - (m : ℤ)) := by
      have hexp2 : (2 * (r : ℤ) - (m : ℤ)) =
          ((m : ℤ) - 2 * (r : ℤ)) + (2 : ℤ) * (2 * (r : ℤ) - (m : ℤ)) := by ring
      conv_lhs =>
        rw [hexp2, zpow_add₀ hsr_ne,
          show (2 : ℤ) * (2 * (r : ℤ) - (m : ℤ)) = ((2 : ℕ) : ℤ) * (2 * (r : ℤ) - (m : ℤ)) from
            rfl,
          _root_.zpow_mul, zpow_natCast, hsq]
    rw [hsplit_s, show ∀ a b c : ℂ, a * (b * c) = (a * c) * b from fun _ _ _ ↦ by ring]
    refine congrArg (· * ((sqrtResidueUnit F : ℂˣ) : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ))) ?_
    by_cases hm0 : m = 0
    · have hr0 : r = 0 := by omega
      rw [hm0, hr0]; simp
    · by_cases hr0 : r = 0
      · rw [hr0, Nat.sub_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          Nat.cast_pow, Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub]
        change q ^ (m : ℤ) * q ^ (-(m : ℤ)) = 1
        rw [← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero]
      · by_cases hrm : r = m
        · rw [hrm, Nat.sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hm0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            Nat.cast_one, one_mul,
            show 2 * (m : ℤ) - (m : ℤ) = ((m : ℕ) : ℤ) by ring, zpow_natCast, Nat.cast_pow]
        · have hmr0 : m - r ≠ 0 := by omega
          have hmr_ne : m - r ≠ m := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmr0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmr_ne,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hrm]
          have hq_sub1 : Nat.card 𝓀[F] ^ (r - 1) ≤ Nat.card 𝓀[F] ^ r :=
            Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le r 1)
          have hq_sub2 : Nat.card 𝓀[F] ^ (m - r - 1) ≤ Nat.card 𝓀[F] ^ (m - r) :=
            Nat.pow_le_pow_right Nat.card_pos (Nat.sub_le (m - r) 1)
          rw [Nat.cast_sub hq_sub2, Nat.cast_sub hq_sub1, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast]
          have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub (by omega)
          have hmr1 : ((m - r - 1 : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) - 1 := by omega
          have hmr_int : ((m - r : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) := Int.ofNat_sub hr_le
          rw [hr1, hmr1, hmr_int]
          have ha : q ^ (r : ℤ) ≠ 0 := zpow_ne_zero _ hq_ne
          have hb' : q ^ ((m : ℤ) - (r : ℤ)) ≠ 0 := zpow_ne_zero _ hq_ne
          change ((q ^ ((m : ℤ) - (r : ℤ)) - q ^ ((m : ℤ) - (r : ℤ) - 1)) *
              q ^ (2 * (r : ℤ) - (m : ℤ))) = q ^ (r : ℤ) - q ^ ((r : ℤ) - 1)
          rw [zpow_sub_one₀ hq_ne, zpow_sub_one₀ hq_ne, zpow_sub₀ hq_ne,
            show (2 * (r : ℤ) - (m : ℤ)) = (r : ℤ) - ((m : ℤ) - (r : ℤ)) by ring, zpow_sub₀ hq_ne]
          have hqm : q ^ (r : ℤ) * q ^ ((m : ℤ) - (r : ℤ)) = q ^ (m : ℤ) := by
            rw [← zpow_add₀ hq_ne]; congr 1; ring
          field_simp [hq_ne, ha, hb']; linear_combination -(q - 1) * hqm
  · have hnot_s : ¬ (0 ≤ Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 0 - b ∧
        0 ≤ Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 1 - b ∧
        (Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 0 - b) +
          (Multiplicative.toAdd (Equiv.swap (0 : Fin 2) 1 • ν) 1 - b) = m) := by
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    rw [hvanish ν hvalid, hvanish _ hnot_s]; simp

end GL2Satake

end Matrix.GeneralLinearGroup
