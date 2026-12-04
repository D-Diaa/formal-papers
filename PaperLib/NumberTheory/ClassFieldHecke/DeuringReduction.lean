/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.ComplexCM
public import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
public import PaperLib.NumberTheory.ClassFieldHecke.VeluReduction
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Reduction of CM Elliptic Curves to Positive Characteristic

This module constructs elliptic curves over `AlgebraicClosure F` carrying a prescribed quadratic
endomorphism in both odd characteristic and characteristic `2` via local-field good reduction
(`VeluReduction.exists_reduced_cm_curve`), and deduces Deuring's existence theorem for
supersingular elliptic curves over any finite field (`exists_supersingular_of_prime`).
-/

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.BurnsideMass
  ValuativeRel IsNonarchimedeanLocalField
open scoped WeierstrassCurve

namespace TauCeti.DeuringReduction

public lemma map_variableChangeIsogeny {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {W₁ W₂ : WeierstrassCurve.Affine F} (C : VariableChange F) (h : C • W₁ = W₂)
    (h' : C.map σ • W₁.map σ = W₂.map σ) :
    (Isogeny.variableChangeIsogeny C h).map σ = Isogeny.variableChangeIsogeny (C.map σ) h' := by
  have hinv : (C.map σ)⁻¹ = C⁻¹.map σ := (map_inv (VariableChange.mapHom σ) C).symm
  have hu : ((C.map σ)⁻¹.u : E) = σ (C⁻¹.u : F) := by rw [hinv]; rfl
  have hr : (C.map σ)⁻¹.r = σ C⁻¹.r := by rw [hinv]; rfl
  have hs : (C.map σ)⁻¹.s = σ C⁻¹.s := by rw [hinv]; rfl
  have ht : (C.map σ)⁻¹.t = σ C⁻¹.t := by rw [hinv]; rfl
  refine Isogeny.ext (WeierstrassCurve.Affine.CoordinateRing.algHom_ext ?_ ?_)
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_of_X,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_of_X,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hr]
  · simp only [Isogeny.map_pullback, CoordinatePullback.map_root,
      Isogeny.variableChangeIsogeny_pullback, Isogeny.variableChangePullback_apply,
      WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root,
      map_add, map_mul, map_pow,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap_coordinateRing,
      WeierstrassCurve.Affine.CoordinateRing.map_of_X,
      WeierstrassCurve.Affine.CoordinateRing.map_root,
      ← IsScalarTower.algebraMap_apply,
      WeierstrassCurve.Affine.FunctionField.map_algebraMap, hu, hs, ht]

/-! ### 1. Local-Field CM Model and Basic Algebraic Helpers -/

/-- A quadratic endomorphism of negative discriminant has degree equal to its constant term. -/
public lemma degree_eq_of_quadratic {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    [W.IsElliptic] {φ : Hom W W} {b c : ℤ}
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) (hdisc : b ^ 2 < 4 * c) :
    (φ.degree : ℤ) = c := by
  have hchar := Hom.mul_self_eq_polar_smul_sub_degree φ
  set tr : ℤ := QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) φ 1
  have h1 : φ * φ = b • φ - c • 1 := by
    rw [← sq]
    exact eq_sub_of_add_eq (by
      calc φ ^ 2 + c • 1 = φ ^ 2 - b • φ + c • 1 + b • φ := by abel
      _ = b • φ := by rw [hφ, zero_add])
  have hdiff : (b - tr) • φ = (c - (φ.degree : ℤ)) • 1 := by
    have h2 : b • φ - c • 1 = tr • φ - (φ.degree : ℤ) • 1 := h1.symm.trans hchar
    rw [sub_smul, sub_smul]
    have h3 : b • φ - c • 1 + c • 1 = tr • φ - (φ.degree : ℤ) • 1 + c • 1 :=
      congrArg (· + c • 1) h2
    calc b • φ - tr • φ = (b • φ - c • 1 + c • 1) - tr • φ := by abel
      _ = (tr • φ - (φ.degree : ℤ) • 1 + c • 1) - tr • φ := by rw [h3]
      _ = c • 1 - (φ.degree : ℤ) • 1 := by abel
  have htr : tr = b := by
    by_contra hne
    set m : ℤ := b - tr
    set n : ℤ := c - (φ.degree : ℤ)
    have hm : m ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hquad : (n ^ 2 - b * m * n + c * m ^ 2) • (1 : Hom W W) = 0 := by
      have hmφ : m • φ = n • 1 := hdiff
      have hsq : (m • φ) * (m • φ) = (n ^ 2) • (1 : Hom W W) := by
        rw [hmφ, smul_mul_smul_comm, mul_one, ← sq]
      have hsq2 : (m • φ) * (m • φ) = (m ^ 2) • (φ ^ 2) := by
        rw [smul_mul_smul_comm, ← sq, ← sq]
      have hzero : (m ^ 2) • (φ ^ 2 - b • φ + c • 1) = 0 := by rw [hφ, smul_zero]
      rw [smul_add, smul_sub, ← hsq2, hsq] at hzero
      have hmid : (m ^ 2) • (b • φ) = (b * m * n) • (1 : Hom W W) := by
        calc (m ^ 2) • (b • φ) = (b * m) • (m • φ) := by
              rw [smul_smul, smul_smul]; ring_nf
          _ = (b * m) • (n • 1) := by rw [hmφ]
          _ = (b * m * n) • (1 : Hom W W) := by rw [smul_smul]
      rw [hmid, smul_smul, mul_comm (m ^ 2) c] at hzero
      rwa [add_smul, sub_smul]
    have hZ : n ^ 2 - b * m * n + c * m ^ 2 = 0 := by
      rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at hquad
      exact hquad
    have hpos : 0 < (2 * n - b * m) ^ 2 + (4 * c - b ^ 2) * m ^ 2 := by
      have h1' : 0 ≤ (2 * n - b * m) ^ 2 := sq_nonneg _
      have h2' : 0 < m ^ 2 := sq_pos_of_ne_zero hm
      nlinarith
    nlinarith
  rw [htr, sub_self, zero_smul] at hdiff
  have h0 : (c - (φ.degree : ℤ)) • (1 : Hom W W) = 0 := hdiff.symm
  rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h0
  linarith

/-- Any element `x` of an extension `K` of a finite field `F` satisfying `x ^ |F| = x` lies in
the image of `algebraMap F K`. -/
public lemma mem_range_algebraMap_of_pow_card_eq {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] {x : K} (hx : x ^ Nat.card F = x) :
    x ∈ Set.range (algebraMap F K) := by
  classical
  let _ := Fintype.ofFinite F
  let q := Fintype.card F
  have hq_eq : Nat.card F = q := Nat.card_eq_fintype_card
  rw [hq_eq] at hx
  have hq1 : 1 < q := Fintype.one_lt_card
  let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hPdeg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq1
  let S : Finset K := Finset.univ.image (algebraMap F K)
  have hScard : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  have hSsub : S.val ⊆ P.roots := by
    intro y hy
    rw [Finset.mem_val, Finset.mem_image] at hy
    obtain ⟨a, -, rfl⟩ := hy
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, FiniteField.pow_card, sub_self]
  have hSle : S.card ≤ P.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hSsub)
  have hPcard : P.roots.card ≤ q := hPdeg ▸ Polynomial.card_roots' P
  have hcard_eq : S.val.card = P.roots.card := by
    change S.card = P.roots.card; omega
  have hmult_eq : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).mpr hSsub) hcard_eq.ge
  have hxroot : x ∈ P.roots := by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  rw [← hmult_eq, Finset.mem_val, Finset.mem_image] at hxroot
  obtain ⟨a, -, ha⟩ := hxroot
  exact ⟨a, ha⟩

/-- Base-changing a quadratic endomorphism along a ring homomorphism preserves the quadratic
equation. -/
public lemma map_quadratic {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] {φ : Hom W W} {b c : ℤ}
    (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    (φ.map σ) ^ 2 - b • (φ.map σ) + c • 1 = 0 := by
  have h := congrArg (Hom.mapRingHom (W₁ := W) σ) hφ
  simpa only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
    Hom.mapRingHom_apply] using h

/-- Conjugation of `Hom W₁ W₁` by `C : C • W₁ = W₂` is a ring equivalence
(specifically, it preserves `1`, addition, multiplication, and `ℤ`-scalar multiplication). -/
public lemma conjugate_quadratic {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K}
    [W₁.IsElliptic] [W₂.IsElliptic] (C : VariableChange K) (hC : C • W₁ = W₂)
    {φ : Hom W₁ W₁} {b c : ℤ} (hφ : φ ^ 2 - b • φ + c • 1 = 0) :
    let eC := Hom.ofIsogeny (variableChangeIsogeny C hC)
    let eCi := Hom.ofIsogeny (variableChangeIsogeny C⁻¹ (by rw [← hC, inv_smul_smul]))
    let ψ : Hom W₂ W₂ := eC.comp (φ.comp eCi)
    ψ ^ 2 - b • ψ + c • 1 = 0 := by
  intro eC eCi ψ
  have hL : eCi.comp eC = Hom.id W₁ := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]
  have hR : eC.comp eCi = Hom.id W₂ := by
    rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have h1 : C * C⁻¹ = 1 := mul_inv_cancel C
    have h2 : variableChangeIsogeny (C * C⁻¹) (by rw [mul_smul, ← hC, inv_smul_smul, hC]) =
        Isogeny.id W₂ := by
      have hv : ∀ {D : VariableChange K} (hd : D • W₂ = W₂), D = 1 →
          variableChangeIsogeny D hd = Isogeny.id W₂ := by
        rintro _ hd rfl; exact variableChangeIsogeny_one hd
      exact hv _ h1
    rw [h2, Hom.id_def]
  have hsq : ψ ^ 2 = eC.comp ((φ ^ 2).comp eCi) := by
    simp only [sq, ψ, Hom.mul_def, Hom.comp_assoc]
    rw [← Hom.comp_assoc eCi eC, hL, Hom.id_comp]
  calc ψ ^ 2 - b • ψ + c • 1
      = eC.comp ((φ ^ 2 - b • φ + c • 1).comp eCi) := by
        rw [Hom.add_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
          Hom.comp_sub, Hom.comp_zsmul, Hom.comp_zsmul, hsq]
        congr 2
        simp only [Hom.one_def, Hom.id_comp, hR]
    _ = 0 := by rw [hφ, Hom.zero_comp, Hom.comp_zero]

/-- Embed a CM elliptic curve over a number field (from `ComplexCM`) into a finite extension of
`ℚ_[p]`, obtaining a nonarchimedean local field of residue characteristic `p`. -/
private theorem exists_localField_cm_curve (p : ℕ) [Fact p.Prime] {b c : ℤ}
    (hdisc : b ^ 2 - 4 * c < 0) :
    ∃ (K : Type) (_ : Field K) (_ : ValuativeRel K) (_ : TopologicalSpace K)
      (_ : IsNonarchimedeanLocalField K) (_ : CharP 𝓀[K] p)
      (W : WeierstrassCurve K) (_ : W.IsElliptic)
      (φ : Hom W.toAffine W.toAffine),
      φ ^ 2 - b • φ + c • 1 = 0 := by
  obtain ⟨L, _, _, W_L, hW_L, φ_L, hφ_L⟩ :=
    ComplexCM.exists_numberField_ellipticCurve_with_quadratic_endomorphism hdisc
  let Ω := AlgebraicClosure ℚ_[p]
  let ι : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let B := Module.finBasis ℚ L
  let S : Set Ω := Set.range (fun i ↦ ι (B i))
  let K : IntermediateField ℚ_[p] Ω := IntermediateField.adjoin ℚ_[p] S
  have hS_fin : S.Finite := Set.finite_range _
  have _ : Finite S := hS_fin.to_subtype
  have hK_fd : FiniteDimensional ℚ_[p] K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] Ω K
  let _ := finiteIntermediateFieldTopology ℚ_[p] Ω K
  have _ := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω K
  have _ := finiteIntermediateField_valuativeExtension ℚ_[p] Ω K
  have hmem : ∀ x : L, ι x ∈ K := fun x ↦ by
    have hx := (B.sum_repr x).symm
    rw [hx, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    refine mul_mem ?_ (IntermediateField.subset_adjoin ℚ_[p] S ⟨i, rfl⟩)
    have hq : algebraMap ℚ Ω (B.repr x i) =
        algebraMap ℚ_[p] Ω (algebraMap ℚ ℚ_[p] (B.repr x i)) :=
      (IsScalarTower.algebraMap_apply ℚ ℚ_[p] Ω _).symm
    rw [hq]
    exact K.algebraMap_mem _
  let ι_K : L →+* K :=
    { toFun := fun x ↦ ⟨ι x, hmem x⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun x y ↦ Subtype.ext (map_mul ι x y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y ↦ Subtype.ext (map_add ι x y) }
  have hchar_Qp : CharP 𝓀[ℚ_[p]] p := by
    let e : 𝓀[ℚ_[p]] ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv p)).trans PadicInt.residueField
    exact charP_of_injective_ringHom e.symm.toRingHom.injective p
  have hchar_K : CharP 𝓀[K] p :=
    charP_of_injective_ringHom (algebraMap 𝓀[ℚ_[p]] 𝓀[K]).injective p
  let W_K : WeierstrassCurve K := W_L.map ι_K
  have hW_K : W_K.IsElliptic := inferInstanceAs (W_L.map ι_K).IsElliptic
  let φ_K : Hom W_K.toAffine W_K.toAffine := φ_L.map ι_K
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hchar_K,
    W_K, hW_K, φ_K, map_quadratic ι_K hφ_L⟩

/-! ### 2. Reduction of CM Curves to Algebraically Closed Fields of Characteristic `p` -/

/-- For an odd prime `p`, every negative-discriminant quadratic equation `φ² - b φ + c = 0` is
realized by an elliptic curve over `AlgebraicClosure F` (for any field `F` of char `p`). -/
public theorem exists_algClosed_cm_curve_of_odd_prime {F : Type*} [Field F] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) [CharP F p] {b c : ℤ} (hdisc : b ^ 2 - 4 * c < 0) :
    let Kbar := AlgebraicClosure F
    ∃ (W : WeierstrassCurve Kbar) (_ : W.IsElliptic) (φ : Hom W.toAffine W.toAffine),
      φ ^ 2 - b • φ + c • 1 = 0 := by
  intro Kbar
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, _, _, hchar_K, W_K, hW_K, φ_K, hφ_K⟩ := exists_localField_cm_curve p hdisc
  -- Choose `m ∈ {0, 1, 2}` with `p ∤ (m² + b m + c)` (`g(2) - 2 g(1) + g(0) = 2`, `p ≠ 2`).
  have hm_ex : ∃ m : ℤ, ¬ (p : ℤ) ∣ (m ^ 2 + b * m + c) := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have htwo : (p : ℤ) ∣ 2 := by
      have hcomb := dvd_add (dvd_sub h2 (dvd_mul_of_dvd_right h1 2)) h0
      have heq : 2 ^ 2 + b * 2 + c - 2 * (1 ^ 2 + b * 1 + c) + (0 ^ 2 + b * 0 + c) = 2 := by ring
      rwa [heq] at hcomb
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp htwo)
    have := hp.two_le
    omega
  obtain ⟨m, hm⟩ := hm_ex
  let b' : ℤ := 2 * m + b
  let c' : ℤ := m ^ 2 + b * m + c
  have hdisc' : b' ^ 2 - 4 * c' < 0 := by dsimp [b', c']; linarith
  have hc'_pos : 0 < c' := by nlinarith [sq_nonneg b']
  have hNk : (c'.natAbs : 𝓀[K]) ≠ 0 := by
    intro h0
    have hdvd : p ∣ c'.natAbs := (CharP.cast_eq_zero_iff 𝓀[K] p c'.natAbs).mp h0
    have hdvdZ : (p : ℤ) ∣ c' := by
      rw [← Int.natAbs_of_nonneg hc'_pos.le]
      exact Int.natCast_dvd_natCast.mpr hdvd
    exact hm hdvdZ
  let φ' : Hom W_K.toAffine W_K.toAffine := φ_K + m • 1
  have hφ' : φ' ^ 2 - b' • φ' + c' • 1 = 0 := by
    have h1 : φ' ^ 2 = φ_K ^ 2 + (2 * m) • φ_K + (m ^ 2) • 1 := by
      simp only [φ', sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul, one_mul, mul_one]
      rw [← add_assoc, add_assoc (φ_K * φ_K), ← add_smul, ← two_mul]
    have h2 : b' • φ' = b' • φ_K + (b' * m) • 1 := by
      rw [smul_add, smul_smul]
    calc φ' ^ 2 - b' • φ' + c' • 1
        = (φ_K ^ 2 - b • φ_K + c • 1) +
            ((2 * m - b' + b) • φ_K + (m ^ 2 - b' * m + c' - c) • 1) := by
          rw [h1, h2]
          simp only [sub_smul, add_smul]
          abel
      _ = 0 := by
          have hb0 : 2 * m - b' + b = 0 := by dsimp [b']; ring
          have hc0 : m ^ 2 - b' * m + c' - c = 0 := by dsimp [b', c']; ring
          rw [hφ_K, hb0, hc0, zero_smul, zero_smul, add_zero, zero_add]
  obtain ⟨k, _, _, _, W_k, hW_k, φ'_k, hφ'_k⟩ :=
    VeluReduction.exists_reduced_cm_curve W_K hdisc' hNk φ' hφ'
  have hchar_k : CharP k p :=
    charP_of_injective_ringHom (algebraMap 𝓀[K] k).injective p
  have hchar_Kbar : CharP Kbar p :=
    charP_of_injective_ringHom (algebraMap F Kbar).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  let ι : k →ₐ[ZMod p] Kbar := IsAlgClosed.lift
  let W_bar : WeierstrassCurve Kbar := W_k.map ι.toRingHom
  have hW_bar : W_bar.IsElliptic := inferInstanceAs (W_k.map ι.toRingHom).IsElliptic
  let φ'_bar : Hom W_bar.toAffine W_bar.toAffine := φ'_k.map ι.toRingHom
  have hφ'_bar : φ'_bar ^ 2 - b' • φ'_bar + c' • 1 = 0 := map_quadratic ι.toRingHom hφ'_k
  let φ_bar : Hom W_bar.toAffine W_bar.toAffine := φ'_bar - m • 1
  have hφ_bar : φ_bar ^ 2 - b • φ_bar + c • 1 = 0 := by
    have h1 : φ_bar ^ 2 = φ'_bar ^ 2 - (2 * m) • φ'_bar + (m ^ 2) • 1 := by
      simp only [φ_bar, sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, one_mul, mul_one]
      have h2m : (2 * m) • φ'_bar = m • φ'_bar + m • φ'_bar := by rw [two_mul, add_smul]
      rw [h2m]; abel
    have h2 : b • φ_bar = b • φ'_bar - (b * m) • 1 := by
      rw [smul_sub, smul_smul]
    calc φ_bar ^ 2 - b • φ_bar + c • 1
        = (φ'_bar ^ 2 - b' • φ'_bar + c' • 1) +
            ((b' - 2 * m - b) • φ'_bar + (m ^ 2 + b * m + c - c') • 1) := by
          rw [h1, h2]
          simp only [sub_smul, add_smul]
          abel
      _ = 0 := by
          have hb0 : b' - 2 * m - b = 0 := by dsimp [b']; ring
          have hc0 : m ^ 2 + b * m + c - c' = 0 := by dsimp [c']; ring
          rw [hφ'_bar, hb0, hc0, zero_smul, zero_smul, add_zero, zero_add]
  exact ⟨W_bar, hW_bar, φ_bar, hφ_bar⟩

/-- Over an algebraically closed field of characteristic `2`, if `α² + D_K • 1 = 0` with
`D_K % 8 = 7`, then `2` divides `α + 1` in `End(W)`. -/
private lemma exists_two_nsmul_eq_add_one_char_two {K : Type*} [Field K] [IsAlgClosed K]
    [CharP K 2] (W : WeierstrassCurve K) [W.IsElliptic] {D_K : ℕ} (hD8 : D_K % 8 = 7)
    (α : Hom W.toAffine W.toAffine) (hα : α ^ 2 + (D_K : ℤ) • 1 = 0) :
    ∃ φ : Hom W.toAffine W.toAffine, (2 : ℤ) • φ = α + 1 := by
  classical
  have _ : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have h2ne : (2 : ℤ) ≠ 0 := by decide
  have hDpos : 0 < D_K := by omega
  have hα_ne_neg1 : α + 1 ≠ 0 := fun h ↦ by
    have h1 : α = -1 := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_one_sq] at hα
    have h2 : ((1 + D_K : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0 := by
      push_cast; rw [add_smul, one_smul]; exact hα
    rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h2
    omega
  have hα_ne_1 : 1 - α ≠ 0 := fun h ↦ by
    have h1 : α = 1 := (sub_eq_zero.mp h).symm
    rw [h1, one_pow] at hα
    have h2 : ((1 + D_K : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) = 0 := by
      push_cast; rw [add_smul, one_smul]; exact hα
    rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h2
    omega
  obtain ⟨ι₁, hι₁⟩ := (α + 1).eq_zero_or_exists_ofIsogeny.resolve_left hα_ne_neg1
  obtain ⟨ι₂, hι₂⟩ := (1 - α).eq_zero_or_exists_ofIsogeny.resolve_left hα_ne_1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 + D_K = 8 * m := ⟨(1 + D_K) / 8, by omega⟩
  have hm_pos : 0 < m := by omega
  have hprod : ι₁.comp ι₂ =
      mulByIntIsogenyOfNeZero W.toAffine (n := ((1 + D_K : ℕ) : ℤ)) (by omega) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← hι₁, ← hι₂, ← Hom.mul_def,
      ofIsogeny_mulByIntIsogeny]
    have hcalc : (α + 1) * (1 - α) = 1 - α ^ 2 := by rw [sq]; noncomm_ring
    rw [hcalc, ← Hom.one_def]
    have h1 : 1 - α ^ 2 = (1 + (D_K : ℤ)) • (1 : Hom W.toAffine W.toAffine) := by
      rw [add_smul, one_smul]
      calc 1 - α ^ 2 = 1 + (D_K : ℤ) • 1 - (α ^ 2 + (D_K : ℤ) • 1) := by abel
        _ = 1 + (D_K : ℤ) • 1 := by rw [hα, sub_zero]
    simpa [Nat.cast_add] using h1
  have hprod_insep : ι₁.inseparableDegree * ι₂.inseparableDegree =
      (mulByIntIsogenyOfNeZero W.toAffine (n := (m : ℤ)) (by omega)).inseparableDegree *
        (mulByIntIsogenyOfNeZero W.toAffine (n := 2) h2ne).inseparableDegree ^ 3 := by
    rw [← inseparableDegree_comp, hprod]
    have hsplit : mulByIntIsogenyOfNeZero W.toAffine (n := ((1 + D_K : ℕ) : ℤ)) (by omega) =
        (mulByIntIsogenyOfNeZero W.toAffine (n := (m : ℤ)) (by omega)).comp
          (mulByIntIsogenyOfNeZero W.toAffine (n := (2 : ℤ) ^ 3) (pow_ne_zero 3 h2ne)) := by
      rw [mulByIntIsogenyOfNeZero_comp_mulByIntIsogenyOfNeZero]
      exact (mulByIntIsogeny_inj W.toAffine _ _).2 (by exact_mod_cast (by omega : 1 + D_K = m * 8))
    rw [hsplit, inseparableDegree_comp, inseparableDegree_mulByIntIsogenyOfNeZero_pow]
  obtain ⟨r₁, _, hsep₁, hr₁⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq 2 ι₁
  obtain ⟨r₂, _, hsep₂, hr₂⟩ :=
    exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq 2 ι₂
  have hinsep₁ : ι₁.inseparableDegree = 2 ^ r₁ :=
    inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hr₁
  have hinsep₂ : ι₂.inseparableDegree = 2 ^ r₂ :=
    inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hr₂
  set mul2 := mulByIntIsogenyOfNeZero W.toAffine (n := 2) h2ne
  have hmul2_deg : mul2.degree = 4 := by simp [mul2]
  by_cases hss : W.IsSupersingular 2
  · -- Supersingular case: `[2] = χ₂ ∘ Fr_4`, `deg χ₂ = 1`, `2⁶ ∣ 2^(r₁ + r₂)`.
    have hsep2 : mul2.separableDegree = 1 :=
      (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one 2 W).1
        hss
    have hins2 : mul2.inseparableDegree = 2 ^ 2 := by
      have h := mul2.separableDegree_mul_inseparableDegree
      rw [hsep2, one_mul, hmul2_deg] at h; exact h
    obtain ⟨χ₂, hχ₂, -⟩ :=
      existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq 2 mul2 hins2
    have _ := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins2 hχ₂
    have hχ₂_deg : χ₂.degree = 1 := by
      rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ₂, hsep2]
    obtain ⟨χ₂i, hχ₂iL, -⟩ :=
      exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one χ₂ hχ₂_deg
    have hFr4 : χ₂i.comp mul2 = iterateRelativeFrobeniusIsogeny 2 W.toAffine 2 := by
      rw [← hχ₂, ← comp_assoc, hχ₂iL, id_comp]
    have hsum_ge : 6 ≤ r₁ + r₂ := by
      rw [hinsep₁, hinsep₂, ← pow_add, hins2] at hprod_insep
      have hdvd : 2 ^ 6 ∣ 2 ^ (r₁ + r₂) := ⟨_, by rw [hprod_insep]; ring⟩
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hdvd
    have hcase : 2 ≤ r₁ ∨ 2 ≤ r₂ := by omega
    rcases hcase with h2r₁ | h2r₂
    · have hdvd1 : 2 ^ 2 ∣ ι₁.inseparableDegree := by
        rw [hinsep₁]; exact Nat.pow_dvd_pow 2 h2r₁
      obtain ⟨ξ, hξ, -⟩ :=
        (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff 2 ι₁).2 hdvd1
      refine ⟨Hom.ofIsogeny (ξ.comp χ₂i), ?_⟩
      have hcomp : (ξ.comp χ₂i).comp mul2 = ι₁ := by
        rw [comp_assoc, hFr4, hξ]
      have hhom := congrArg Hom.ofIsogeny hcomp
      rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul,
        Hom.comp_id, ← hι₁] at hhom
      exact hhom
    · have hdvd2 : 2 ^ 2 ∣ ι₂.inseparableDegree := by
        rw [hinsep₂]; exact Nat.pow_dvd_pow 2 h2r₂
      obtain ⟨ξ, hξ, -⟩ :=
        (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff 2 ι₂).2 hdvd2
      refine ⟨1 - Hom.ofIsogeny (ξ.comp χ₂i), ?_⟩
      have hcomp : (ξ.comp χ₂i).comp mul2 = ι₂ := by
        rw [comp_assoc, hFr4, hξ]
      have hhom := congrArg Hom.ofIsogeny hcomp
      rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul,
        Hom.comp_id, ← hι₂] at hhom
      rw [smul_sub, hhom]; abel
  · -- Ordinary case: `[2] = χ₂ ∘ Fr_2`, `χ₂` sep. of deg `2`, `2³ ∣ 2^(r₁ + r₂)`.
    have hord : W.IsOrdinary 2 := (WeierstrassCurve.not_isSupersingular).mp hss
    have hsep2 : mul2.separableDegree = 2 :=
      (WeierstrassCurve.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_eq 2 W
        Nat.prime_two).1 hord
    have hins2 : mul2.inseparableDegree = 2 ^ 1 := by
      have h := mul2.separableDegree_mul_inseparableDegree
      rw [hsep2, hmul2_deg] at h; omega
    obtain ⟨χ₂, hχ₂, -⟩ :=
      existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq 2 mul2 hins2
    have hχ₂_sep := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins2 hχ₂
    -- `α` fixes every `2`-torsion point of `W(K)`.
    have hα_fix : ∀ Q : W.toAffine.Point, (2 : ℕ) • Q = 0 → α.pointMap Q = Q := by
      intro Q hQ2
      rcases eq_or_ne Q 0 with rfl | hQ0
      · exact Hom.pointMap_zero α
      have hαQ2 : (2 : ℕ) • α.pointMap Q = 0 := by
        rw [← Hom.pointMap_nsmul, hQ2, Hom.pointMap_zero]
      have hmem : α.pointMap Q ∈ AddSubgroup.zmultiples Q := by
        rw [← WeierstrassCurve.torsionBy_eq_zmultiples 2 W hQ2 hQ0]
        exact AddSubgroup.torsionBy.nsmul_iff.2 hαQ2
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
      have hαQ_ne : α.pointMap Q ≠ 0 := by
        intro h0
        have hsq0 : (α ^ 2).pointMap Q = 0 := by
          rw [sq, Hom.mul_def, Hom.comp_pointMap, h0, Hom.pointMap_zero]
        have hD0 : (D_K : ℤ) • Q = 0 := by
          have h := congrArg (fun f : Hom W.toAffine W.toAffine ↦ f.pointMap Q) hα
          simp only [Hom.add_pointMap, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap,
            Hom.zero_pointMap, hsq0, zero_add] at h
          exact h
        have hDk : (D_K : ℕ) • Q = 0 := by rwa [← natCast_zsmul]
        obtain ⟨j, hj⟩ : ∃ j : ℕ, D_K = 2 * j + 1 := ⟨D_K / 2, by omega⟩
        rw [hj, add_nsmul, one_nsmul, mul_comm 2 j, mul_nsmul', hQ2, smul_zero, zero_add] at hDk
        exact hQ0 hDk
      have hk_odd : ¬ (2 : ℤ) ∣ k := by
        intro ⟨j, hj⟩
        apply hαQ_ne
        rw [← hk, hj, mul_comm, mul_zsmul, show (2 : ℤ) • Q = (2 : ℕ) • Q from rfl, hQ2,
          smul_zero]
      obtain ⟨j, rfl⟩ : ∃ j : ℤ, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      rw [← hk, add_zsmul, one_zsmul, mul_comm (2 : ℤ) j, mul_zsmul,
        show (2 : ℤ) • Q = (2 : ℕ) • Q from rfl, hQ2, smul_zero, zero_add]
    -- Helper: if `2 ∣ ι.inseparableDegree` and `ι` kills `W[2]`, it factors through `[2]`.
    have hfactor : ∀ (ι : Isogeny W.toAffine W.toAffine),
        2 ^ 1 ∣ ι.inseparableDegree →
        (∀ Q : W.toAffine.Point, (2 : ℕ) • Q = 0 → (Hom.ofIsogeny ι).pointMap Q = 0) →
        ∃ φ : Hom W.toAffine W.toAffine, (2 : ℤ) • φ = Hom.ofIsogeny ι := by
      intro ι hdvd hkill
      obtain ⟨ξ, hξ, -⟩ :=
        (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff 2 ι).2 hdvd
      obtain ⟨s, ξ_sep, hξ_sep, hξ_fac⟩ :=
        exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq 2 ξ
      let W2 : WeierstrassCurve.Affine K := W.toAffine.map (iterateFrobenius K 2 1)
      have _ : W2.IsElliptic := inferInstanceAs (W.map (iterateFrobenius K 2 1)).IsElliptic
      let χ₂s := χ₂.map (iterateFrobenius K 2 s)
      have _ : (W2.map (iterateFrobenius K 2 s)).IsElliptic :=
        inferInstanceAs ((W.map (iterateFrobenius K 2 1)).map (iterateFrobenius K 2 s)).IsElliptic
      have _ : (W.toAffine.map (iterateFrobenius K 2 s)).IsElliptic :=
        inferInstanceAs (W.map (iterateFrobenius K 2 s)).IsElliptic
      have _ : Algebra.IsSeparable χ₂s.fieldPullback.fieldRange
          (W2.map (iterateFrobenius K 2 s)).FunctionField :=
        (isSeparable_map_iff χ₂ (iterateFrobenius K 2 s)).2 hχ₂_sep
      have hker_le : χ₂s.ker ≤ ξ_sep.ker := by
        intro R hR
        let R₀ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).symm R
        have hR_eq : R = WeierstrassCurve.Affine.Point.equivBaseChangeSelf _ R₀ :=
          (AddEquiv.apply_symm_apply _ R).symm
        rw [hR_eq] at hR ⊢
        rw [mem_ker_iff_toPointHom_eq_zero] at hR ⊢
        -- Lift `R₀` along `Fr_{2^s} ∘ Fr_2` using surjectivity over algebraically closed `K`.
        obtain ⟨P₁, hP₁⟩ := Hom.pointMap_surjective
          (Hom.ofIsogeny_ne_zero (iterateRelativeFrobeniusIsogeny 2 W2 s)) R₀
        obtain ⟨Q, hQ⟩ := Hom.pointMap_surjective
          (Hom.ofIsogeny_ne_zero (iterateRelativeFrobeniusIsogeny 2 W.toAffine 1)) P₁
        have hcomm := iterateRelativeFrobeniusIsogeny_comp 2 χ₂ s
        have hQ2_fr : (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny 2 W.toAffine s)).pointMap
            ((2 : ℕ) • Q) = 0 := by
          have h1 : (2 : ℕ) • Q = (Hom.ofIsogeny χ₂).pointMap P₁ := by
            rw [← hQ, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hχ₂,
              ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap, Hom.id_pointMap]
            rfl
          rw [h1, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hcomm,
            ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, hP₁,
            Hom.pointMap_ofIsogeny_eq_toPointHom]
          exact hR
        rw [pointMap_iterateRelativeFrobeniusIsogeny] at hQ2_fr
        have hQ2 : (2 : ℕ) • Q = 0 :=
          WeierstrassCurve.Affine.Point.mapAlong_injective _ _
            (hQ2_fr.trans (WeierstrassCurve.Affine.Point.mapAlong_zero _ _).symm)
        have hξR : (Hom.ofIsogeny ξ_sep).pointMap R₀ = 0 := by
          rw [← hP₁, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hξ_fac,
            ← hQ, ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, hξ]
          exact hkill Q hQ2
        rwa [← Hom.pointMap_ofIsogeny_eq_toPointHom]
      obtain ⟨φ', hφ', -⟩ :=
        (existsUnique_comp_eq_iff_ker_le χ₂s.card_ker_eq_degree ξ_sep).2 hker_le
      have hcomm := iterateRelativeFrobeniusIsogeny_comp 2 χ₂ s
      have hξ_eq :
          (φ'.comp (iterateRelativeFrobeniusIsogeny 2 W.toAffine s)).comp χ₂ = ξ := by
        rw [comp_assoc, hcomm, ← comp_assoc, hφ', hξ_fac]
      have hι_eq : (φ'.comp (iterateRelativeFrobeniusIsogeny 2 W.toAffine s)).comp mul2 = ι := by
        rw [← hχ₂, ← comp_assoc, hξ_eq, hξ]
      refine ⟨Hom.ofIsogeny (φ'.comp (iterateRelativeFrobeniusIsogeny 2 W.toAffine s)), ?_⟩
      have hhom := congrArg Hom.ofIsogeny hι_eq
      rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul,
        Hom.comp_id] at hhom
      exact hhom
    have hsum_ge : 3 ≤ r₁ + r₂ := by
      rw [hinsep₁, hinsep₂, ← pow_add, hins2] at hprod_insep
      have hdvd : 2 ^ 3 ∣ 2 ^ (r₁ + r₂) := ⟨_, by rw [hprod_insep]; ring⟩
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp hdvd
    rcases (show 1 ≤ r₁ ∨ 1 ≤ r₂ by omega) with hr₁_pos | hr₂_pos
    · have hdvd1 : 2 ^ 1 ∣ ι₁.inseparableDegree := by
        rw [hinsep₁]; exact Nat.pow_dvd_pow 2 hr₁_pos
      obtain ⟨φ, hφ⟩ := hfactor ι₁ hdvd1 fun Q hQ2 ↦ by
        rw [← hι₁, Hom.add_pointMap, Hom.one_def, Hom.id_pointMap,
          hα_fix Q hQ2, ← two_nsmul]
        exact hQ2
      exact ⟨φ, hφ.trans hι₁.symm⟩
    · have hdvd2 : 2 ^ 1 ∣ ι₂.inseparableDegree := by
        rw [hinsep₂]; exact Nat.pow_dvd_pow 2 hr₂_pos
      obtain ⟨φ, hφ⟩ := hfactor ι₂ hdvd2 fun Q hQ2 ↦ by
        rw [← hι₂, Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap, hα_fix Q hQ2, sub_self]
      refine ⟨1 - φ, ?_⟩
      rw [smul_sub, hφ, ← hι₂]; abel

/-- In characteristic `2`, for any `D_K ≡ 7 (mod 8)`, the quadratic equation
`φ² - φ + ((1 + D_K) / 4) = 0` is realized by an elliptic curve over `AlgebraicClosure F`. -/
public theorem exists_algClosed_cm_curve_of_char_two {F : Type*} [Field F] [CharP F 2]
    {D_K : ℕ} (hD8 : D_K % 8 = 7) :
    let Kbar := AlgebraicClosure F
    let c : ℤ := ((1 + D_K : ℕ) / 4 : ℕ)
    ∃ (W : WeierstrassCurve Kbar) (_ : W.IsElliptic) (φ : Hom W.toAffine W.toAffine),
      φ ^ 2 - (1 : ℤ) • φ + c • 1 = 0 := by
  intro Kbar c
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc4 : 4 * c = 1 + (D_K : ℤ) := by dsimp [c]; omega
  have hdisc : (1 : ℤ) ^ 2 - 4 * c < 0 := by omega
  obtain ⟨K, _, _, _, _, hchar_K, W_K, hW_K, φ_K, hφ_K⟩ := exists_localField_cm_curve 2 hdisc
  let α_K : Hom W_K.toAffine W_K.toAffine := (2 : ℤ) • φ_K - 1
  have hα_K : α_K ^ 2 - (0 : ℤ) • α_K + (D_K : ℤ) • 1 = 0 := by
    rw [zero_smul, sub_zero]
    have hsq : α_K ^ 2 = (4 : ℤ) • (φ_K ^ 2) - (4 : ℤ) • φ_K + 1 := by
      simp only [α_K, sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, one_mul, mul_one]
      have h42 : (4 : ℤ) • φ_K = (2 : ℤ) • φ_K + (2 : ℤ) • φ_K := by
        rw [← add_smul]; norm_num
      have h44 : (2 * 2 : ℤ) = 4 := by norm_num
      rw [h44, h42]; abel
    have h4 : (4 : ℤ) • (φ_K ^ 2 - (1 : ℤ) • φ_K + c • 1) = 0 := by
      rw [hφ_K, smul_zero]
    rw [smul_add, smul_sub, smul_smul, smul_smul, mul_one, hc4, add_smul, one_smul] at h4
    rw [hsq]
    calc (4 : ℤ) • φ_K ^ 2 - (4 : ℤ) • φ_K + 1 + (D_K : ℤ) • 1
        = (4 : ℤ) • φ_K ^ 2 - (4 : ℤ) • φ_K + (1 + (D_K : ℤ) • 1) := by abel
      _ = 0 := h4
  have hdisc_α : (0 : ℤ) ^ 2 - 4 * (D_K : ℤ) < 0 := by omega
  have hNk : ((D_K : ℤ).natAbs : 𝓀[K]) ≠ 0 := by
    rw [Int.natAbs_natCast]
    intro h0
    have hdvd : 2 ∣ D_K := (CharP.cast_eq_zero_iff 𝓀[K] 2 D_K).mp h0
    omega
  obtain ⟨k, _, _, _, W_k, hW_k, α_k, hα_k⟩ :=
    VeluReduction.exists_reduced_cm_curve W_K hdisc_α hNk α_K hα_K
  have hchar_k : CharP k 2 :=
    charP_of_injective_ringHom (algebraMap 𝓀[K] k).injective 2
  have hchar_Kbar : CharP Kbar 2 :=
    charP_of_injective_ringHom (algebraMap F Kbar).injective 2
  let _ : Algebra (ZMod 2) k := ZMod.algebra k 2
  let _ : Algebra (ZMod 2) Kbar := ZMod.algebra Kbar 2
  let ι : k →ₐ[ZMod 2] Kbar := IsAlgClosed.lift
  let W_bar : WeierstrassCurve Kbar := W_k.map ι.toRingHom
  have hW_bar : W_bar.IsElliptic := inferInstanceAs (W_k.map ι.toRingHom).IsElliptic
  let α_bar : Hom W_bar.toAffine W_bar.toAffine := α_k.map ι.toRingHom
  have hα_bar : α_bar ^ 2 + (D_K : ℤ) • 1 = 0 := by
    have h := map_quadratic ι.toRingHom hα_k
    rwa [zero_smul, sub_zero] at h
  obtain ⟨φ_bar, hφ_bar⟩ := exists_two_nsmul_eq_add_one_char_two W_bar hD8 α_bar hα_bar
  have h4φ : (4 : ℤ) • (φ_bar ^ 2 - (1 : ℤ) • φ_bar + c • 1) = 0 := by
    have hsq : ((2 : ℤ) • φ_bar - 1) ^ 2 =
        (4 : ℤ) • (φ_bar ^ 2) - (4 : ℤ) • φ_bar + 1 := by
      simp only [sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
        smul_smul, one_mul, mul_one]
      have h42 : (4 : ℤ) • φ_bar = (2 : ℤ) • φ_bar + (2 : ℤ) • φ_bar := by
        rw [← add_smul]; norm_num
      have h44 : (2 * 2 : ℤ) = 4 := by norm_num
      rw [h44, h42]; abel
    have hα_eq : (2 : ℤ) • φ_bar - 1 = α_bar := by rw [hφ_bar, add_sub_cancel_right]
    rw [smul_add, smul_sub, smul_smul, smul_smul, mul_one, hc4, add_smul, one_smul]
    calc (4 : ℤ) • φ_bar ^ 2 - (4 : ℤ) • φ_bar + (1 + (D_K : ℤ) • 1)
        = ((2 : ℤ) • φ_bar - 1) ^ 2 + (D_K : ℤ) • 1 := by rw [hsq]; abel
      _ = 0 := by rw [hα_eq, hα_bar]
  have hφ_eq : φ_bar ^ 2 - (1 : ℤ) • φ_bar + c • 1 = 0 := by
    have h4ne : ((4 : ℤ) : Hom W_bar.toAffine W_bar.toAffine) ≠ 0 := by
      rw [Int.cast_ne_zero]; decide
    rw [zsmul_eq_mul] at h4φ
    exact (mul_eq_zero.mp h4φ).resolve_left h4ne
  exact ⟨W_bar, hW_bar, φ_bar, hφ_eq⟩


/-- **Deuring's existence theorem for supersingular curves**: every finite field `F` of prime
characteristic `p` admits a supersingular elliptic curve `W / F` (with `W.j ∈ 𝔽_p`). -/
public theorem exists_supersingular_of_prime.{u}
    {F : Type u} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p] :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.IsSupersingular p := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  have hdisc0 : (0 : ℤ) ^ 2 - 4 * (p : ℤ) < 0 := by have := hp.pos; omega
  obtain ⟨K, _, _, _, _, hchar_K, W_K, hW_K, φ_K, hφ_K⟩ := exists_localField_cm_curve p hdisc0
  -- Shift `φ' = φ + 1` so its norm `p + 1` is prime to `p`, then reduce to char `p`.
  let φ' : Hom W_K.toAffine W_K.toAffine := φ_K + 1
  have hφ' : φ' ^ 2 - (2 : ℤ) • φ' + ((p : ℤ) + 1) • 1 = 0 := by
    have hsq : φ' ^ 2 = φ_K ^ 2 + (2 : ℤ) • φ_K + 1 := by
      simp only [φ', sq, add_mul, mul_add, one_mul, mul_one]
      rw [← add_assoc, add_assoc (φ_K * φ_K), ← two_zsmul]
    rw [hsq, smul_add, add_smul, one_smul]
    rw [zero_smul, sub_zero] at hφ_K
    calc φ_K ^ 2 + (2 : ℤ) • φ_K + 1 -
          ((2 : ℤ) • φ_K + (2 : ℤ) • 1) + ((p : ℤ) • 1 + 1)
        = φ_K ^ 2 + (p : ℤ) • 1 := by
          rw [two_zsmul]; abel
      _ = 0 := hφ_K
  have hdisc' : (2 : ℤ) ^ 2 - 4 * ((p : ℤ) + 1) < 0 := by have := hp.pos; omega
  have hNk : (((p : ℤ) + 1).natAbs : 𝓀[K]) ≠ 0 := by
    have heq : ((p : ℤ) + 1).natAbs = p + 1 := by omega
    rw [heq]
    intro h0
    have hdvd : p ∣ p + 1 := (CharP.cast_eq_zero_iff 𝓀[K] p (p + 1)).mp h0
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
    exact hp.not_dvd_one h1
  obtain ⟨k, _, _, _, W_k, hW_k, φ'_k, hφ'_k⟩ :=
    VeluReduction.exists_reduced_cm_curve W_K hdisc' hNk φ' hφ'
  have _ : CharP k p := charP_of_injective_ringHom (algebraMap 𝓀[K] k).injective p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  let ι : k →ₐ[ZMod p] Kbar := IsAlgClosed.lift
  let W_bar : WeierstrassCurve Kbar := W_k.map ι.toRingHom
  have _ : W_bar.IsElliptic := inferInstanceAs (W_k.map ι.toRingHom).IsElliptic
  let φ'_bar : Hom W_bar.toAffine W_bar.toAffine := φ'_k.map ι.toRingHom
  have hφ'_bar : φ'_bar ^ 2 - (2 : ℤ) • φ'_bar + ((p : ℤ) + 1) • 1 = 0 :=
    map_quadratic ι.toRingHom hφ'_k
  let φ_bar : Hom W_bar.toAffine W_bar.toAffine := φ'_bar - 1
  have hφ_bar : φ_bar ^ 2 - (0 : ℤ) • φ_bar + (p : ℤ) • 1 = 0 := by
    rw [zero_smul, sub_zero]
    have hsq : φ_bar ^ 2 = φ'_bar ^ 2 - (2 : ℤ) • φ'_bar + 1 := by
      simp only [φ_bar, sq, sub_mul, mul_sub, one_mul, mul_one]
      rw [two_zsmul]; abel
    rw [hsq]
    rw [add_smul, one_smul] at hφ'_bar
    calc φ'_bar ^ 2 - (2 : ℤ) • φ'_bar + 1 + (p : ℤ) • 1
        = φ'_bar ^ 2 - (2 : ℤ) • φ'_bar + ((p : ℤ) • 1 + 1) := by abel
      _ = 0 := hφ'_bar
  have hdeg : (φ_bar.degree : ℤ) = (p : ℤ) :=
    degree_eq_of_quadratic hφ_bar (by have := hp.pos; omega)
  have hφ_ne : φ_bar ≠ 0 := fun h ↦ by
    rw [h, Hom.degree_zero] at hdeg
    exact hp.ne_zero (by exact_mod_cast hdeg.symm)
  obtain ⟨ι₀, hι₀⟩ := φ_bar.eq_zero_or_exists_ofIsogeny.resolve_left hφ_ne
  have hι₀_deg : ι₀.degree = p := by
    have : (ι₀.degree : ℤ) = (p : ℤ) := by
      rw [← Hom.degree_ofIsogeny, ← hι₀]; exact hdeg
    exact_mod_cast this
  have hι₀_sq : ι₀.comp ι₀ =
      mulByIntIsogenyOfNeZero W_bar.toAffine (n := -(p : ℤ)) (by have := hp.pos; omega) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← hι₀, ← Hom.mul_def, ← sq,
      ofIsogeny_mulByIntIsogeny,
      neg_smul]
    rw [zero_smul, sub_zero] at hφ_bar
    exact eq_neg_of_add_eq_zero_left hφ_bar
  have hneg_p : mulByIntIsogenyOfNeZero W_bar.toAffine (n := -(p : ℤ))
      (by have := hp.pos; omega) =
      (negIsogeny W_bar.toAffine).comp
        (mulByIntIsogenyOfNeZero W_bar.toAffine (n := (p : ℤ)) (by have := hp.pos; omega)) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, ofIsogeny_mulByIntIsogeny,
      Hom.ofIsogeny_negIsogeny, Hom.neg_comp, Hom.one_def, Hom.id_comp, neg_smul]
  have hsep_neg : (negIsogeny W_bar.toAffine).separableDegree = 1 := by
    have h := (negIsogeny W_bar.toAffine).separableDegree_mul_inseparableDegree
    rw [degree_negIsogeny] at h
    exact (mul_eq_one.mp h).1
  have hsep_p_le : (mulByIntIsogenyOfNeZero W_bar.toAffine
      (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).separableDegree ≤ p := by
    rw [← separableDegree_verschiebungIsogeny p W_bar.toAffine]
    have hV := (verschiebungIsogeny p W_bar.toAffine).separableDegree_mul_inseparableDegree
    rw [degree_verschiebungIsogeny] at hV
    exact Nat.le_of_dvd hp.pos ⟨_, hV.symm⟩
  have hsep_sq : ι₀.separableDegree ^ 2 =
      (mulByIntIsogenyOfNeZero W_bar.toAffine
        (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).separableDegree := by
    have h := congrArg Isogeny.separableDegree hι₀_sq
    rw [separableDegree_comp, ← sq, hneg_p, separableDegree_comp, hsep_neg, one_mul] at h
    exact h
  have hι₀_sep : ι₀.separableDegree = 1 := by
    have hdvd : ι₀.separableDegree ∣ p := by
      have h := ι₀.separableDegree_mul_inseparableDegree
      rw [hι₀_deg] at h
      exact ⟨_, h.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact h1
    · rw [hp_eq] at hsep_sq
      have hle : p ^ 2 ≤ p := hsep_sq ▸ hsep_p_le
      nlinarith [hp.two_le]
  have hW_bar_ss : W_bar.IsSupersingular p :=
    (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p
      W_bar).2 (by rw [← hsep_sq, hι₀_sep, one_pow])
  have hι₀_insep : ι₀.inseparableDegree = p ^ 1 := by
    have h := ι₀.separableDegree_mul_inseparableDegree
    rw [hι₀_sep, one_mul, hι₀_deg] at h; rw [pow_one]; exact h
  obtain ⟨χ, hχ, -⟩ :=
    existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p ι₀ hι₀_insep
  have _ := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hι₀_insep hχ
  have hχ_deg : χ.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hι₀_sep]
  have _ : (W_bar.toAffine.map (iterateFrobenius Kbar p 1)).IsElliptic :=
    inferInstanceAs (W_bar.map (iterateFrobenius Kbar p 1)).IsElliptic
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχ_deg
  have hj_pow : W_bar.j ^ p = W_bar.j := by
    have _ : (W_bar.map (iterateFrobenius Kbar p 1)).IsElliptic := inferInstance
    have hCE : C • W_bar.map (iterateFrobenius Kbar p 1) = W_bar := hC
    have _ : (C • W_bar.map (iterateFrobenius Kbar p 1)).IsElliptic := by
      rw [hCE]; infer_instance
    have hj' : (C • W_bar.map (iterateFrobenius Kbar p 1)).j = W_bar.j := by
      simp only [hCE]
    rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j] at hj'
    simpa [iterateFrobenius_def, frobenius_def] using hj'
  have hj_zmod : W_bar.j ∈ Set.range (algebraMap (ZMod p) Kbar) := by
    have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
    exact mem_range_algebraMap_of_pow_card_eq (by rw [hcard]; exact hj_pow)
  obtain ⟨z₀, hz₀⟩ := hj_zmod
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let j₀ : F := algebraMap (ZMod p) F z₀
  have hj₀ : algebraMap F Kbar j₀ = W_bar.j := by
    dsimp only [j₀]
    have hcomp : (algebraMap F Kbar).comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) Kbar :=
      Subsingleton.elim _ _
    exact (RingHom.congr_fun hcomp z₀).trans hz₀
  let W : WeierstrassCurve F := WeierstrassCurve.ofJ j₀
  have hW_ell : W.IsElliptic := inferInstance
  have hW_j : (W⁄Kbar).j = W_bar.j := by
    change (W.map (algebraMap F Kbar)).j = W_bar.j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j, hj₀]
  have hW_ss : W.IsSupersingular p := by
    rw [← W.isSupersingular_baseChange_iff Kbar]
    exact (SupersingularMass.isSupersingular_iff_of_j_eq hW_j).2 hW_bar_ss
  exact ⟨W, hW_ell, hW_ss⟩


end TauCeti.DeuringReduction
