/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.LocalFiberCounts

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Inert DVR Lattice Diagonalization and Equivariant Orthogonal Projection

Let $(R_0, K_0)$ be a discrete valuation ring in characteristic zero with uniformizer $\pi_0$
($2 \in R_0^\times$), and let $(R_1, K_1)$ be an unramified quadratic discrete valuation ring
extension with Galois involution $\sigma$ ($\sigma_{R_1}(\pi_0) = \pi_0$) inducing a quadratic
involution on the finite residue field $k_1 = R_1 / (\pi_0)$. Building on `LocalFiberCounts`,
following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465), G. Shimura (*Euler Products and
Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ.
Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module proves under standard Lean
axioms (`0` megatheorems):

1. **Canonical bases for self-dual and almost-self-dual odd inert DVR lattices**:
   `inert_selfDual_basis` and `inert_almostSelfDual_basis`.
2. **Equivariant orthogonal-projection map and target duality**:
   `inertOrthProj`, `inertOrthProj_equivariant`, `isInertSelfDual_inertOrthProj_even`, and
   `isInertAlmostSelfDual_inertOrthProj_odd`.
3. **Orthogonal-projection fibers and stratum decomposition**:
   `inertDVRFiber`, `mem_inertDVRFiber_iff`, `inertSelfDual_vec_decomp`, and
   `natCard_orthHyperplaneQuot`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing GenusInvariance
  AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts
open scoped Matrix Pointwise AdicLatticeGluing GenusInvariance AdicHermitianGenus
  HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertLatticeProjection
/-! ### 1. Canonical Diagonal Bases for Self-Dual and Almost-Self-Dual Inert Lattices -/

section InertDiagonalization


section OddInertBases
variable {K₀ K₁ R₀ R₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Algebra R₀ R₁] [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁]
  {σ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁}

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀]
  [IsDomain R₁] [IsDiscreteValuationRing R₁] in
/-- Invariance of `algebraMap R₀ R₁ r₀` under the integral conjugation `σR₁`. -/
theorem conj_algebraMap_base
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r)) (r₀ : R₀) :
    σR₁ (algebraMap R₀ R₁ r₀) = algebraMap R₀ R₁ r₀ := by
  refine FaithfulSMul.algebraMap_injective R₁ K₁ ?_
  rw [← hσ_compat, ← IsScalarTower.algebraMap_apply R₀ R₁ K₁,
    IsScalarTower.algebraMap_apply R₀ K₀ K₁, σ.commutes]

omit [IsDomain R₁] [IsDiscreteValuationRing R₁] in
private theorem smul_sup_le_of_le {M : Type*} [AddCommGroup M] [Module R₁ M]
    (a : R₁) {A B C : Submodule R₁ M} (hA : a • A ≤ C) (hB : a • B ≤ C) :
    a • (A ⊔ B) ≤ C := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  change a • (u₁ + u₂) ∈ C
  rw [smul_add]
  exact C.add_mem (hA (Submodule.smul_mem_pointwise_smul u₁ a A hu₁))
    (hB (Submodule.smul_mem_pointwise_smul u₂ a B hu₂))

private theorem exists_norm_one_mem_of_not_le_smul_inertDual
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (h2 : IsUnit (2 : R₀))
    (hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀)
    {W₁ : Type*} [AddCommGroup W₁] [Module K₁ W₁] [Module R₁ W₁] [IsScalarTower R₁ K₁ W₁]
    (HW₁ : CMHermitianSpace K₀ K₁ σ W₁) {N : Submodule R₁ W₁}
    (hN_int : N ≤ inertDual HW₁ N) (hnot : ¬ N ≤ (algebraMap R₀ R₁ π₀) • inertDual HW₁ N) :
    ∃ e ∈ N, HW₁.form e e = 1 := by
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  obtain ⟨u2₀, hu2₀⟩ := h2
  have hu2_inv : (2 : R₁) * algebraMap R₀ R₁ (↑u2₀⁻¹) = 1 := by
    rw [← map_ofNat (algebraMap R₀ R₁) 2, ← map_mul, ← hu2₀, Units.mul_inv, map_one]
  have hex_diag : ∃ v ∈ N, ¬ ∃ r ∈ Ideal.span ({π₁} : Set R₁),
      HW₁.form v v = algebraMap R₁ K₁ r := by
    by_contra! hall
    obtain ⟨zbar, hzbar⟩ : ∃ z : IsLocalRing.ResidueField R₁,
        inertResidueInvolution σR₁ hσm z ≠ z := by
      by_contra! hid
      exact hσ_res.ne_id (RingHom.ext hid)
    obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective zbar
    let δ : R₁ := z₀ - σR₁ z₀
    have hσδ : σR₁ δ = -δ := by
      dsimp only [δ]
      rw [map_sub, hσR_inv]
      ring
    have hδ_unit : IsUnit δ := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      intro h0
      rw [map_sub] at h0
      exact hzbar ((inertResidueInvolution_residue σR₁ hσm z₀).trans (sub_eq_zero.mp h0).symm)
    obtain ⟨uδ, huδ⟩ := hδ_unit
    refine hnot fun x hx ↦ ?_
    have hx_div : (algebraMap R₁ K₁ π₁)⁻¹ • x ∈ inertDual HW₁ N := fun y hy ↦ by
      obtain ⟨b, hb⟩ := hN_int hx y hy
      obtain ⟨rx, hrx_mem, hrx⟩ := hall x hx
      obtain ⟨ry, hry_mem, hry⟩ := hall y hy
      obtain ⟨rxy, hrxy_mem, hrxy⟩ := hall (x + y) (N.add_mem hx hy)
      have hpol1 : HW₁.form (x + y) (x + y) =
          HW₁.form x x + HW₁.form y y + HW₁.form x y + HW₁.form y x := by
        rw [map_add HW₁.form, LinearMap.add_apply, map_add (HW₁.form x), map_add (HW₁.form y)]
        ring
      have hb_plus : b + σR₁ b ∈ Ideal.span ({π₁} : Set R₁) := by
        have heq : algebraMap R₁ K₁ (b + σR₁ b) = algebraMap R₁ K₁ (rxy - rx - ry) := by
          rw [map_add, map_sub, map_sub, ← hrxy, ← hrx, ← hry, hpol1, HW₁.symm x y, ← hb, hσ_compat]
          ring
        rw [hinj₁ heq]
        exact Ideal.sub_mem _ (Ideal.sub_mem _ hrxy_mem hrx_mem) hry_mem
      obtain ⟨rδx, hrδx_mem, hrδx⟩ := hall (δ • x) (N.smul_mem δ hx)
      obtain ⟨rδxy, hrδxy_mem, hrδxy⟩ := hall (δ • x + y) (N.add_mem (N.smul_mem δ hx) hy)
      have hpol2 : HW₁.form (δ • x + y) (δ • x + y) =
          HW₁.form (δ • x) (δ • x) + HW₁.form y y + HW₁.form (δ • x) y + HW₁.form y (δ • x) := by
        rw [map_add HW₁.form, LinearMap.add_apply, map_add (HW₁.form (δ • x)), map_add (HW₁.form y)]
        ring
      have hδb_minus : δ * (b - σR₁ b) ∈ Ideal.span ({π₁} : Set R₁) := by
        have hrhs_alg : algebraMap R₁ K₁ (rδxy - rδx - ry) =
            algebraMap R₁ K₁ rδxy - algebraMap R₁ K₁ rδx - algebraMap R₁ K₁ ry := by
          rw [map_sub, map_sub]
        have hform_δxy : HW₁.form (δ • x) y = algebraMap R₁ K₁ (δ * b) := by
          rw [← algebraMap_smul K₁ δ x, HW₁.form_smul_left, ← hb, map_mul]
        have heq : algebraMap R₁ K₁ (δ * (b - σR₁ b)) = algebraMap R₁ K₁ (rδxy - rδx - ry) := by
          have hδb_R : δ * (b - σR₁ b) = δ * b + σR₁ (δ * b) := by
            rw [map_mul, hσδ]
            ring
          rw [hδb_R, map_add, hrhs_alg, ← hrδxy, ← hrδx, ← hry, hpol2, HW₁.symm (δ • x) y,
            hform_δxy, hσ_compat (δ * b)]
          ring
        rw [hinj₁ heq]
        exact Ideal.sub_mem _ (Ideal.sub_mem _ hrδxy_mem hrδx_mem) hry_mem
      have hb_minus : b - σR₁ b ∈ Ideal.span ({π₁} : Set R₁) := by
        have hm := Ideal.mul_mem_left _ (↑uδ⁻¹ : R₁) hδb_minus
        rwa [← huδ, Units.inv_mul_cancel_left] at hm
      have hb_mem : b ∈ Ideal.span ({π₁} : Set R₁) := by
        have hm := Ideal.mul_mem_left _ (algebraMap R₀ R₁ (↑u2₀⁻¹))
          ((show (2 : R₁) * b = (b + σR₁ b) + (b - σR₁ b) by ring) ▸
            Ideal.add_mem _ hb_plus hb_minus)
        rwa [← mul_assoc, mul_comm _ (2 : R₁), hu2_inv, one_mul] at hm
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb_mem
      refine ⟨c, ?_⟩
      rw [HW₁.form_smul_left, ← hb, map_mul]
      field_simp [hπ₁K_ne]
    rw [show x = π₁ • ((algebraMap R₁ K₁ π₁)⁻¹ • x) by
      rw [← algebraMap_smul K₁ π₁, smul_inv_smul₀ hπ₁K_ne]]
    exact Submodule.smul_mem_pointwise_smul _ π₁ _ hx_div
  obtain ⟨v, hvN, hv_not⟩ := hex_diag
  obtain ⟨α, hα⟩ := hN_int hvN v hvN
  have hα_not : α ∉ Ideal.span ({π₁} : Set R₁) := fun hm ↦ hv_not ⟨α, hm, hα.symm⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ hα_not (h0 ▸ Ideal.zero_mem _)
  have hα_fix : σR₁ α = α := hinj₁ (by rw [← hσ_compat, hα, HW₁.conj_form_self])
  obtain ⟨a, u₀, hu₀, hα_eq⟩ := exists_pow_mul_unit_of_fixed hσ_compat hfix_K₀
    hπ₀ hπ₁ hα_ne hα_fix
  have ha0 : a = 0 := by
    by_contra ha_ne
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
    exact hα_not (hα_eq ▸ Ideal.mem_span_singleton.mpr ⟨π₁ ^ a' * algebraMap R₀ R₁ u₀,
      by rw [pow_succ']
         ring⟩)
  subst ha0
  rw [pow_zero, one_mul] at hα_eq
  obtain ⟨uu₀, rfl⟩ := hu₀
  obtain ⟨c, _, hc⟩ := hnorm_surj (↑uu₀⁻¹) uu₀⁻¹.isUnit
  have huinv : algebraMap R₀ R₁ (↑uu₀⁻¹) * algebraMap R₀ R₁ uu₀.1 = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  refine ⟨c • v, N.smul_mem c hvN, ?_⟩
  rw [← algebraMap_smul K₁ c v, HW₁.form_smul_left, HW₁.form_smul_right, ← hα, hα_eq,
    hσ_compat, ← mul_assoc, ← map_mul, hc, ← map_mul, huinv, map_one]

/-- **Jacobowitz Orthonormal Basis Theorem for Self-Dual Odd Inert DVR Lattices**: every self-dual
full `R₁`-lattice `N` over an odd inert quadratic DVR extension admits an orthonormal `R₁`-basis. -/
theorem inert_selfDual_basis
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (h2 : IsUnit (2 : R₀))
    (hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀)
    (d : ℕ) :
    ∀ {W₁ : Type*} [AddCommGroup W₁] [Module K₁ W₁] [FiniteDimensional K₁ W₁]
      [Module R₁ W₁] [IsScalarTower R₁ K₁ W₁] (HW₁ : CMHermitianSpace K₀ K₁ σ W₁),
      Module.finrank K₁ W₁ = d → ∀ {N : Submodule R₁ W₁}, IsInertUnimodular HW₁ N →
      ∃ b : Module.Basis (Fin d) R₁ N,
        ∀ i j : Fin d, HW₁.form (b i).1 (b j).1 = if i = j then 1 else 0 := by
  induction d with
  | zero =>
    intro W₁ _ _ _ _ _ HW₁ hd N hN
    obtain ⟨b, _, _⟩ := exists_finBasis_of_isFullLocal hN.1
    exact ⟨b.reindex (finCongr hd), fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)⟩
  | succ d ih =>
    intro W₁ _ _ _ _ _ HW₁ hd N hN
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    have hnot_le : ¬ N ≤ π₁ • inertDual HW₁ N := by
      rw [hN.2]
      obtain ⟨b, _, _⟩ := exists_finBasis_of_isFullLocal hN.1
      let b0 := b (finCongr hd.symm 0)
      intro hle
      obtain ⟨w, hwN, hw_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hle b0.2)
      have hc := congrArg (fun x : N ↦ b.repr x (finCongr hd.symm 0))
        (Subtype.ext hw_eq : π₁ • (⟨w, hwN⟩ : N) = b0)
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_eq_same] at hc
      exact hπ₁.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hc⟩)
    obtain ⟨e, heN, he1⟩ := exists_norm_one_mem_of_not_le_smul_inertDual hσR_inv hσ_compat
      hfix_K₀ hπ₀ hπ₁ hσm hσ_res h2 hnorm_surj HW₁ hN.2.symm.le hnot_le
    have he_ne : HW₁.form e e ≠ 0 := he1 ▸ one_ne_zero
    obtain ⟨hN_eq, hD_eq, hN'_full, hN'_int, _⟩ :=
      inert_split_norm_one HW₁ hN.1 hN.2.symm.le heN he1
    have hN'_sd : IsInertUnimodular (orthComplementSpace HW₁ e he_ne)
        (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)) :=
      ⟨hN'_full, le_antisymm (fun u hu ↦ by
        have hu_W : (u : W₁) ∈ inertDual HW₁ N := hD_eq ▸ Submodule.mem_sup_right ⟨u, hu, rfl⟩
        rw [hN.2] at hu_W
        exact hu_W) hN'_int⟩
    have hd' : Module.finrank K₁ (orthComplement HW₁ e) = d := by
      have h := finrank_orthComplement_add_one HW₁ he_ne
      omega
    obtain ⟨b', hb'⟩ := ih (orthComplementSpace HW₁ e he_ne) hd' hN'_sd
    refine ⟨extendBasisSnoc HW₁ heN he1 hN_eq b', fun i j ↦ ?_⟩
    refine Fin.lastCases (Fin.lastCases ?_ (fun j₀ ↦ ?_) j)
      (fun i₀ ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j) i
    · rw [extendBasisSnoc_apply_last, ite_eq_left rfl, he1]
    · rw [extendBasisSnoc_apply_last, extendBasisSnoc_apply_castSucc,
        ite_eq_right (Fin.castSucc_ne_last j₀).symm, HW₁.symm (b' j₀).1.1 e,
        mem_orthComplement_iff.mp (b' j₀).1.2, map_zero]
    · rw [extendBasisSnoc_apply_castSucc, extendBasisSnoc_apply_last,
        ite_eq_right (Fin.castSucc_ne_last i₀)]
      exact mem_orthComplement_iff.mp (b' i₀).1.2
    · rw [extendBasisSnoc_apply_castSucc, extendBasisSnoc_apply_castSucc,
        ← orthComplementSpace_form_apply HW₁ e he_ne (b' i₀).1 (b' j₀).1]
      simp only [Fin.castSucc_inj]
      exact hb' i₀ j₀

/-- **Jacobowitz Canonical Basis Theorem for Almost-Self-Dual Odd Inert DVR Lattices**: every
`π₀`-almost-self-dual full `R₁`-lattice of rank `d ≥ 1` admits a `diag(π₀, 1, ..., 1)`-basis. -/
theorem inert_almostSelfDual_basis
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    (hfix_K₀ : ∀ z : K₁, σ z = z → z ∈ Set.range (algebraMap K₀ K₁))
    {π₀ : R₀} (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀))
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (h2 : IsUnit (2 : R₀))
    (hnorm_surj : ∀ u₀ : R₀, IsUnit u₀ → ∃ c : R₁, IsUnit c ∧ c * σR₁ c = algebraMap R₀ R₁ u₀)
    {d : ℕ} (hd1 : 1 ≤ d) :
    ∀ {W₁ : Type*} [AddCommGroup W₁] [Module K₁ W₁] [FiniteDimensional K₁ W₁]
      [Module R₁ W₁] [IsScalarTower R₁ K₁ W₁] (HW₁ : CMHermitianSpace K₀ K₁ σ W₁),
      Module.finrank K₁ W₁ = d → ∀ {N : Submodule R₁ W₁},
      IsAlmostUnimodular HW₁ (algebraMap R₀ R₁ π₀) N →
      ∃ b : Module.Basis (Fin d) R₁ N,
        ∀ i j : Fin d, HW₁.form (b i).1 (b j).1 =
          if i = j then (if (i : ℕ) = 0 then algebraMap R₁ K₁ (algebraMap R₀ R₁ π₀) else 1)
          else 0 := by
  have : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm) := hσ_res
  have hgt1_res : 1 < Nat.card (IsLocalRing.ResidueField R₁) := by
    have hq := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
      (σ := inertResidueInvolution σR₁ hσm)
    rw [hσ_res.natCard_eq_natCard_eqLocusField_sq]
    nlinarith
  induction d, hd1 using Nat.le_induction with
  | base =>
    intro W₁ _ _ _ _ _ HW₁ hd N ⟨hN_full, hN_int, _, hN_card⟩
    have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
    obtain ⟨b₀, bK₀, hbK₀⟩ := exists_finBasis_of_isFullLocal hN_full
    let b1 := b₀.reindex (finCongr hd)
    let bK1 := bK₀.reindex (finCongr hd)
    let e₀ : W₁ := (b1 0).1
    have hbK1_0 : bK1 0 = e₀ := by simp [bK1, b1, e₀, hbK₀]
    have he₀_ne : e₀ ≠ 0 := hbK1_0 ▸ bK1.ne_zero 0
    have hfe₀_ne : HW₁.form e₀ e₀ ≠ 0 := fun h0 ↦ he₀_ne <| HW₁.nondegenerate e₀ fun y ↦ by
      have hy := bK1.sum_repr y
      rw [Fin.sum_univ_one, hbK1_0] at hy
      rw [← hy, HW₁.form_smul_right, h0, mul_zero]
    obtain ⟨α, hα⟩ := hN_int (b1 0).2 e₀ (b1 0).2
    have hα_ne : α ≠ 0 := fun h0 ↦ hfe₀_ne (by rw [← hα, h0, map_zero])
    have hα_fix : σR₁ α = α := hinj₁ (by rw [← hσ_compat, hα, HW₁.conj_form_self])
    obtain ⟨a, u₀, ⟨uu₀, rfl⟩, hα_eq⟩ := exists_pow_mul_unit_of_fixed hσ_compat hfix_K₀
      hπ₀ hπ₁ hα_ne hα_fix
    let z₀ : W₁ := ((algebraMap R₁ K₁ π₁) ^ a)⁻¹ • e₀
    have hz₀_D : z₀ ∈ inertDual HW₁ N := fun y hy ↦ by
      have hy_eq : (b1.repr ⟨y, hy⟩ 0 • b1 0).1 = y := by
        simpa only [Fin.sum_univ_one, Submodule.coe_sum] using
          congrArg Subtype.val (b1.sum_repr ⟨y, hy⟩)
      dsimp only [z₀]
      rw [← hy_eq, Submodule.coe_smul, ← algebraMap_smul K₁ (b1.repr ⟨y, hy⟩ 0),
        HW₁.form_smul_right, HW₁.form_smul_left, ← hα, hα_eq,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, hσ_compat]
      refine ⟨σR₁ (b1.repr ⟨y, hy⟩ 0) * algebraMap R₀ R₁ uu₀.1, ?_⟩
      rw [map_mul, map_mul, map_pow]
      field_simp [hπ₁K_ne]
    let toQ : R₁ →ₗ[R₁] ↥(inertDual HW₁ N) ⧸ N.comap (inertDual HW₁ N).subtype :=
      (Submodule.mkQ (N.comap (inertDual HW₁ N).subtype)).comp
        ({ toFun := fun r ↦ ⟨r • z₀, (inertDual HW₁ N).smul_mem r hz₀_D⟩,
           map_add' := fun r₁ r₂ ↦ Subtype.ext (add_smul r₁ r₂ z₀),
           map_smul' := fun c r ↦ Subtype.ext (mul_smul c r z₀) } :
          R₁ →ₗ[R₁] ↥(inertDual HW₁ N))
    have htoQ_surj : Function.Surjective toQ := fun q ↦ by
      obtain ⟨⟨w, hwD⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨r, hr⟩ := hwD e₀ (b1 0).2
      have huinv : algebraMap R₀ R₁ (↑uu₀⁻¹) * algebraMap R₀ R₁ uu₀.1 = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hw_eq : w = (r * algebraMap R₀ R₁ (↑uu₀⁻¹)) • z₀ := by
        have h1 := bK1.sum_repr w
        rw [Fin.sum_univ_one, hbK1_0] at h1
        have hform_w : HW₁.form w e₀ = bK1.repr w 0 * algebraMap R₁ K₁ α := by
          conv_lhs => rw [← h1, HW₁.form_smul_left, ← hα]
        have h2 : bK1.repr w 0 * (algebraMap R₁ K₁ π₁ ^ a *
            algebraMap R₁ K₁ (algebraMap R₀ R₁ uu₀.1)) = algebraMap R₁ K₁ r := by
          rw [← map_pow, ← map_mul, ← hα_eq, ← hform_w, ← hr]
        have huK : algebraMap R₁ K₁ (algebraMap R₀ R₁ uu₀.1) *
            algebraMap R₁ K₁ (algebraMap R₀ R₁ (↑uu₀⁻¹)) = 1 := by
          rw [← map_mul, mul_comm, huinv, map_one]
        have hc : bK1.repr w 0 = algebraMap R₁ K₁ (r * algebraMap R₀ R₁ (↑uu₀⁻¹)) *
            ((algebraMap R₁ K₁ π₁) ^ a)⁻¹ := by
          calc bK1.repr w 0
              = bK1.repr w 0 * (algebraMap R₁ K₁ π₁ ^ a *
                  algebraMap R₁ K₁ (algebraMap R₀ R₁ uu₀.1)) *
                  algebraMap R₁ K₁ (algebraMap R₀ R₁ (↑uu₀⁻¹)) *
                  ((algebraMap R₁ K₁ π₁) ^ a)⁻¹ := by
                rw [mul_assoc (bK1.repr w 0), mul_assoc (algebraMap R₁ K₁ π₁ ^ a), huK, mul_one,
                  mul_assoc, mul_inv_cancel₀ (pow_ne_zero a hπ₁K_ne), mul_one]
            _ = algebraMap R₁ K₁ (r * algebraMap R₀ R₁ (↑uu₀⁻¹)) *
                  ((algebraMap R₁ K₁ π₁) ^ a)⁻¹ := by rw [h2, map_mul]
        conv_lhs => rw [← h1, hc, mul_smul, algebraMap_smul K₁]
      exact ⟨r * algebraMap R₀ R₁ (↑uu₀⁻¹),
        congrArg (Submodule.Quotient.mk (p := N.comap (inertDual HW₁ N).subtype))
          (Subtype.ext hw_eq.symm)⟩
    have htoQ_ker : LinearMap.ker toQ = Ideal.span {π₁ ^ a} := by
      ext r
      rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
      change Submodule.Quotient.mk (p := N.comap (inertDual HW₁ N).subtype)
        ⟨r • z₀, (inertDual HW₁ N).smul_mem r hz₀_D⟩ = 0 ↔ π₁ ^ a ∣ r
      rw [Submodule.Quotient.mk_eq_zero]
      change r • z₀ ∈ N ↔ π₁ ^ a ∣ r
      refine ⟨fun hrN ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · set c₀ : R₁ := b1.repr ⟨r • z₀, hrN⟩ 0
        have hrep : (c₀ • b1 0).1 = r • z₀ := by
          simpa only [Fin.sum_univ_one, Submodule.coe_sum] using
            congrArg Subtype.val (b1.sum_repr ⟨r • z₀, hrN⟩)
        have hsc : algebraMap R₁ K₁ (c₀ * π₁ ^ a) • e₀ = algebraMap R₁ K₁ r • e₀ := by
          have h2 := congrArg ((algebraMap R₁ K₁ π₁ ^ a) • ·) hrep
          dsimp only [z₀] at h2
          rw [Submodule.coe_smul, ← algebraMap_smul K₁ c₀ e₀, ← algebraMap_smul K₁ r,
            smul_comm (algebraMap R₁ K₁ π₁ ^ a) (algebraMap R₁ K₁ r),
            smul_inv_smul₀ (pow_ne_zero a hπ₁K_ne), smul_smul, mul_comm] at h2
          rwa [map_mul, map_pow]
        exact ⟨c₀, by linear_combination hinj₁ ((smul_left_inj he₀_ne).mp hsc).symm⟩
      · have hrz : r • z₀ = c • e₀ := by
          rw [hc, mul_comm, mul_smul, ← algebraMap_smul K₁ (π₁ ^ a) z₀, map_pow]
          dsimp only [z₀]
          rw [smul_inv_smul₀ (pow_ne_zero a hπ₁K_ne)]
        rw [hrz]
        exact N.smul_mem c (b1 0).2
    have hcard_eq : Nat.card (R₁ ⧸ Ideal.span {π₁ ^ a}) =
        Nat.card (IsLocalRing.ResidueField R₁) := by
      rw [← hN_card]
      exact Nat.card_congr ((Submodule.quotEquivOfEq _ _ htoQ_ker.symm).trans
        (toQ.quotKerEquivOfSurjective htoQ_surj)).toEquiv
    rw [natCard_quotient_span_pow_eq hπ₁.ne_zero a, ← hπ₁.maximalIdeal_eq] at hcard_eq
    change Nat.card (IsLocalRing.ResidueField R₁) ^ a =
      Nat.card (IsLocalRing.ResidueField R₁) at hcard_eq
    have ha1 : a = 1 := (Nat.pow_right_inj hgt1_res).mp (hcard_eq.trans (pow_one _).symm)
    subst ha1
    rw [pow_one] at hα_eq
    obtain ⟨c, ⟨uc, rfl⟩, hc⟩ := hnorm_surj (↑uu₀⁻¹) uu₀⁻¹.isUnit
    have huinv : algebraMap R₀ R₁ (↑uu₀⁻¹) * algebraMap R₀ R₁ uu₀.1 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    let bNew := b1.unitsSMul (fun _ ↦ uc)
    refine ⟨bNew, fun i j ↦ ?_⟩
    rw [Fin.eq_zero i, Fin.eq_zero j, ite_eq_left rfl, Fin.val_zero, ite_eq_left rfl]
    have hbNew0 : (bNew 0).1 = uc.1 • e₀ := by
      dsimp only [bNew]
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul]
    rw [hbNew0, show algebraMap R₀ R₁ π₀ = π₁ from rfl, ← algebraMap_smul K₁ uc.1 e₀,
      HW₁.form_smul_left, HW₁.form_smul_right, ← hα, hα_eq, hσ_compat]
    calc algebraMap R₁ K₁ uc.1 * (algebraMap R₁ K₁ (σR₁ uc.1) *
          algebraMap R₁ K₁ (π₁ * algebraMap R₀ R₁ uu₀.1))
        = algebraMap R₁ K₁ ((uc.1 * σR₁ uc.1) * algebraMap R₀ R₁ uu₀.1 * π₁) := by
          simp only [map_mul]
          ring
      _ = algebraMap R₁ K₁ π₁ := by rw [hc, huinv, one_mul]
  | succ d hd ih =>
    intro W₁ _ _ _ _ _ HW₁ hfin N ⟨hN_full, hN_int, hN_smul, hN_card⟩
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    have hnot_le : ¬ N ≤ π₁ • inertDual HW₁ N := by
      intro hle
      obtain ⟨bD, _, _⟩ := exists_finBasis_of_isFullLocal
        (inertDual_full_and_bidual hσ_compat HW₁ hN_full).1
      have hsub : N.comap (inertDual HW₁ N).subtype ≤ π₁ • (⊤ : Submodule R₁ (inertDual HW₁ N)) :=
        fun ⟨_, _⟩ hxN ↦ by
          obtain ⟨w, hwD, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hle hxN)
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
            ⟨⟨w, hwD⟩, Submodule.mem_top, rfl⟩
      have hcard_smul := natCard_quotient_smul_free bD hπ₁.ne_zero 1
      rw [pow_one, one_mul, ← hπ₁.maximalIdeal_eq, Fintype.card_fin, hfin] at hcard_smul
      have : Finite (↥(inertDual HW₁ N) ⧸ N.comap (inertDual HW₁ N).subtype) :=
        Nat.finite_of_card_ne_zero (by rw [hN_card]
                                       exact Nat.card_pos.ne')
      have hle_card : Nat.card (↥(inertDual HW₁ N) ⧸ (π₁ • (⊤ : Submodule R₁ (inertDual HW₁ N)))) ≤
          Nat.card (↥(inertDual HW₁ N) ⧸ N.comap (inertDual HW₁ N).subtype) :=
        Nat.card_le_card_of_surjective _ (Submodule.factor_surjective hsub)
      rw [show π₁ = algebraMap R₀ R₁ π₀ from rfl, hcard_smul, hN_card] at hle_card
      change Nat.card (IsLocalRing.ResidueField R₁) ^ (d + 1) ≤
        Nat.card (IsLocalRing.ResidueField R₁) at hle_card
      have hpow_gt : Nat.card (IsLocalRing.ResidueField R₁) ^ 1 <
          Nat.card (IsLocalRing.ResidueField R₁) ^ (d + 1) :=
        Nat.pow_lt_pow_right hgt1_res (by omega)
      rw [pow_one] at hpow_gt
      omega
    obtain ⟨e, heN, he1⟩ := exists_norm_one_mem_of_not_le_smul_inertDual hσR_inv hσ_compat
      hfix_K₀ hπ₀ hπ₁ hσm hσ_res h2 hnorm_surj HW₁ hN_int hnot_le
    have he_ne : HW₁.form e e ≠ 0 := he1 ▸ one_ne_zero
    obtain ⟨hN_eq, hD_eq, hN'_full, hN'_int, ⟨qEquiv⟩⟩ :=
      inert_split_norm_one HW₁ hN_full hN_int heN he1
    have hN'_smul : π₁ • inertDual (orthComplementSpace HW₁ e he_ne)
        (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)) ≤
        N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁) := by
      rintro _ ⟨u, hu, rfl⟩
      exact hN_smul <| Submodule.smul_mem_pointwise_smul u.1 π₁ _
        (hD_eq ▸ Submodule.mem_sup_right ⟨u, hu, rfl⟩)
    have hN'_asd : IsAlmostUnimodular (orthComplementSpace HW₁ e he_ne) π₁
        (N.comap ((orthComplement HW₁ e).subtype.restrictScalars R₁)) :=
      ⟨hN'_full, hN'_int, hN'_smul, (Nat.card_congr qEquiv.toEquiv).symm.trans hN_card⟩
    have hd' : Module.finrank K₁ (orthComplement HW₁ e) = d := by
      have h := finrank_orthComplement_add_one HW₁ he_ne
      omega
    obtain ⟨b', hb'⟩ := ih (orthComplementSpace HW₁ e he_ne) hd' hN'_asd
    refine ⟨extendBasisSnoc HW₁ heN he1 hN_eq b', fun i j ↦ ?_⟩
    refine Fin.lastCases (Fin.lastCases ?_ (fun j₀ ↦ ?_) j)
      (fun i₀ ↦ Fin.lastCases ?_ (fun j₀ ↦ ?_) j) i
    · rw [extendBasisSnoc_apply_last, ite_eq_left rfl, Fin.val_last,
        ite_eq_right (Nat.ne_of_gt hd), he1]
    · rw [extendBasisSnoc_apply_last, extendBasisSnoc_apply_castSucc,
        ite_eq_right (Fin.castSucc_ne_last j₀).symm, HW₁.symm (b' j₀).1.1 e,
        mem_orthComplement_iff.mp (b' j₀).1.2, map_zero]
    · rw [extendBasisSnoc_apply_castSucc, extendBasisSnoc_apply_last,
        ite_eq_right (Fin.castSucc_ne_last i₀)]
      exact mem_orthComplement_iff.mp (b' i₀).1.2
    · rw [extendBasisSnoc_apply_castSucc, extendBasisSnoc_apply_castSucc,
        Fin.val_castSucc, ← orthComplementSpace_form_apply HW₁ e he_ne (b' i₀).1 (b' j₀).1]
      simp only [Fin.castSucc_inj]
      exact hb' i₀ j₀

end OddInertBases

end InertDiagonalization

/-! ### 2. Equivariant Orthogonal-Projection Map and Target Duality -/

section InertOrthogonalProjection

section ProjectionDef
variable {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁] {σ : K₁ ≃ₐ[K₀] K₁}
  [CommRing R₁] [Algebra R₁ K₁]
  [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]

/-- Dual Riesz vector in `orthComplement H₁ v₀` representing pairing with `x`. -/
@[expose]
def inertPairVec (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁) : V₁ →ₗ[R₁] K₁ where
  toFun x := H₁.form x v₀
  map_add' x y := by rw [map_add, LinearMap.add_apply]
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    rw [← algebraMap_smul K₁ c x, H₁.form_smul_left, Algebra.smul_def]

/-- Evaluation of `inertPairVec` on `x : V₁`. -/
@[scoped simp]
theorem inertPairVec_apply (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ x : V₁) :
    inertPairVec (R₁ := R₁) H₁ v₀ x = H₁.form x v₀ := rfl

/-- `R₁`-linear orthogonal projection from `V₁` onto `orthComplement H₁ v₀`. -/
@[expose]
def inertPrW (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁)
    (hv₀ : H₁.form v₀ v₀ ≠ 0) : V₁ →ₗ[R₁] orthComplement H₁ v₀ where
  toFun x := ⟨x - (H₁.form x v₀ / H₁.form v₀ v₀) • v₀, by
    rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H₁.form_smul_left,
      div_mul_cancel₀ _ hv₀, sub_self]⟩
  map_add' x y := Subtype.ext <| by
    change (x + y) - _ = (x - _) + (y - _)
    rw [map_add, LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c x := Subtype.ext <| by
    change c • x - (H₁.form (c • x) v₀ / H₁.form v₀ v₀) • v₀ = c • (x - _)
    rw [← algebraMap_smul K₁ c x, H₁.form_smul_left, mul_div_assoc, mul_smul,
      algebraMap_smul K₁ c, algebraMap_smul K₁ c, smul_sub]

/-- Canonical `U(orthComplement H₁ v₀)`-equivariant orthogonal-projection lattice map sending `Λ`
to `pr_W {x ∈ Λ | H₁(x, v₀) ∈ (π₁^⌈k/2⌉)}`. -/
@[expose]
def inertOrthProj (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁) (hv₀ : H₁.form v₀ v₀ ≠ 0)
    (π₁ : R₁) (k : ℕ) (Λ : Submodule R₁ V₁) : Submodule R₁ (orthComplement H₁ v₀) :=
  (Λ ⊓ Submodule.comap (inertPairVec H₁ v₀)
    (Submodule.span R₁ {algebraMap R₁ K₁ (π₁ ^ ((k + 1) / 2))})).map (inertPrW (R₁ := R₁) H₁ v₀ hv₀)

/-- `inertOrthProj` commutes with every unitary isometry `ψ` of `orthComplementSpace H₁ v₀ hv₀`. -/
theorem inertOrthProj_equivariant (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁)
    (hv₀ : H₁.form v₀ v₀ ≠ 0) (π₁ : R₁) (k : ℕ) (Λ : Submodule R₁ V₁)
    (ψ : orthComplement H₁ v₀ ≃ₗ[K₁] orthComplement H₁ v₀)
    (hψ : ∀ x y : orthComplement H₁ v₀,
      (orthComplementSpace H₁ v₀ hv₀).form (ψ x) (ψ y) =
        (orthComplementSpace H₁ v₀ hv₀).form x y) :
    inertOrthProj H₁ v₀ hv₀ π₁ k
      (Λ.map ((extendOrthIsometry H₁ v₀ hv₀ ψ).toLinearMap.restrictScalars R₁)) =
      (inertOrthProj H₁ v₀ hv₀ π₁ k Λ).map (ψ.toLinearMap.restrictScalars R₁) := by
  let g := extendOrthIsometry H₁ v₀ hv₀ ψ
  have hg_form : ∀ x y : V₁, H₁.form (g x) (g y) = H₁.form x y :=
    extendOrthComplementIsometry_form H₁ v₀ hv₀ ψ hψ
  have hg_v₀ : g v₀ = v₀ := extendOrthIsometry_vec H₁ v₀ hv₀ ψ
  have hg_pair : ∀ x : V₁,
      inertPairVec (R₁ := R₁) H₁ v₀ (g x) = inertPairVec (R₁ := R₁) H₁ v₀ x := fun x ↦ by
    change H₁.form (g x) v₀ = H₁.form x v₀
    conv_lhs => rw [← hg_v₀]
    exact hg_form x v₀
  have hg_pr : ∀ x : V₁,
      inertPrW (R₁ := R₁) H₁ v₀ hv₀ (g x) = ψ (inertPrW (R₁ := R₁) H₁ v₀ hv₀ x) := fun x ↦ by
    apply Subtype.ext
    have hx : x = (H₁.form x v₀ / H₁.form v₀ v₀) • v₀ + (inertPrW (R₁ := R₁) H₁ v₀ hv₀ x).1 := by
      change x = _ + (x - _)
      abel
    have hgx : g x =
        (H₁.form x v₀ / H₁.form v₀ v₀) • v₀ + (ψ (inertPrW (R₁ := R₁) H₁ v₀ hv₀ x)).1 := by
      conv_lhs => rw [hx, map_add, g.map_smul, hg_v₀, extendOrthIsometry_coe H₁ v₀ hv₀ ψ]
    change g x - (H₁.form (g x) v₀ / H₁.form v₀ v₀) • v₀ = (ψ (inertPrW (R₁ := R₁) H₁ v₀ hv₀ x)).1
    rw [show H₁.form (g x) v₀ = H₁.form x v₀ from hg_pair x, hgx]
    abel
  ext w
  simp only [inertOrthProj, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hp⟩, rfl⟩
    exact ⟨inertPrW (R₁ := R₁) H₁ v₀ hv₀ x, ⟨x, ⟨hx, by rwa [hg_pair] at hp⟩, rfl⟩,
      (hg_pr x).symm⟩
  · rintro ⟨_, ⟨x, ⟨hx, hp⟩, rfl⟩, rfl⟩
    exact ⟨g x, ⟨⟨x, hx, rfl⟩, by rwa [hg_pair]⟩, hg_pr x⟩

/-- Fiber of self-dual `R₁`-lattices `Λ ⊆ V₁` containing `v₀` with `inertOrthProj ... Λ = NW`. -/
@[expose]
def inertDVRFiber (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁)
    (hv₀ : H₁.form v₀ v₀ ≠ 0) (π₁ : R₁) (k : ℕ)
    (NW : Submodule R₁ (orthComplement H₁ v₀)) : Set (Submodule R₁ V₁) :=
  {Λ : Submodule R₁ V₁ | IsInertUnimodular H₁ Λ ∧ v₀ ∈ Λ ∧ inertOrthProj H₁ v₀ hv₀ π₁ k Λ = NW}

/-- Defining membership criterion for `inertDVRFiber`. -/
theorem mem_inertDVRFiber_iff {H₁ : CMHermitianSpace K₀ K₁ σ V₁} {v₀ : V₁}
    {hv₀ : H₁.form v₀ v₀ ≠ 0} {π₁ : R₁} {k : ℕ} {NW : Submodule R₁ (orthComplement H₁ v₀)}
    {Λ : Submodule R₁ V₁} :
    Λ ∈ inertDVRFiber H₁ v₀ hv₀ π₁ k NW ↔
      IsInertUnimodular H₁ Λ ∧ v₀ ∈ Λ ∧ inertOrthProj H₁ v₀ hv₀ π₁ k Λ = NW := Iff.rfl


end ProjectionDef

section FiberCounting
variable {K₀ K₁ R₀ R₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Algebra R₀ R₁] [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁]
  {σ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁}

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- Stratum decomposition of a self-dual full `R₁`-lattice `Λ` containing `v₀` along `v₀^⊥`. -/
theorem inertSelfDual_vec_decomp {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) (k : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ k * algebraMap R₀ R₁ u_t))
    {Λ : Submodule R₁ V₁} (hΛ : IsInertUnimodular H₁ Λ) (hv₀_mem : v₀ ∈ Λ) :
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    let a_t : R₁ := algebraMap R₀ R₁ u_t
    let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
    let LW : Submodule R₁ (orthComplement H₁ v₀) := Λ.comap ιW
    let HW₁ := orthComplementSpace H₁ v₀ hv₀
    ∃ r : ℕ, (k + 1) / 2 ≤ r ∧ r ≤ k ∧
      ({r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀} : Set R₁) =
        Ideal.span {π₁ ^ (k - r)} ∧
      ∃ y₀ : orthComplement H₁ v₀,
        let z₀ : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1
        z₀ ∈ Λ ∧ Λ = LW.map ιW ⊔ Submodule.span R₁ {z₀} ∧
        IsFullLocal K₁ LW ∧ inertDual HW₁ LW = LW ⊔ Submodule.span R₁ {y₀} ∧
        inertOrthProj H₁ v₀ hv₀ π₁ k Λ = LW ⊔ Submodule.span R₁ {(π₁ ^ (r - k / 2)) • y₀} ∧
        ∃ b₀ : R₁, HW₁.form y₀ y₀ = algebraMap R₁ K₁ b₀ -
          ((algebraMap R₁ K₁ π₁) ^ (2 * r - k))⁻¹ * algebraMap R₁ K₁ a_t := by
  intro π₁ a_t ιW LW HW₁
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have ha_t_unit : IsUnit a_t := hu_t.map (algebraMap R₀ R₁)
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  have hσa_t : σR₁ a_t = a_t := conj_algebraMap_base hσ_compat u_t
  have hπ₁_max : (Ideal.span {π₁}).IsMaximal :=
    hπ₁.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal R₁
  let J : Ideal R₁ :=
    { carrier := {r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀},
      zero_mem' := ⟨0, Λ.zero_mem, by rw [H₁.form_zero_left, map_zero]⟩,
      add_mem' := fun ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩ ↦
        ⟨x₁ + x₂, Λ.add_mem hx₁ hx₂, by rw [map_add, LinearMap.add_apply, h₁, h₂, map_add]⟩,
      smul_mem' := fun c _ ⟨x, hx, h⟩ ↦ ⟨c • x, Λ.smul_mem c hx, by
        rw [← algebraMap_smul K₁ c, H₁.form_smul_left, h, smul_eq_mul, map_mul]⟩ }
  obtain ⟨m_j, hm_j, hJ_eq⟩ :=
    ideal_eq_span_pow_of_pow_mul_unit_mem hπ₁_max ha_t_unit k J ⟨v₀, hv₀_mem, hv₀_form⟩
  let r : ℕ := k - m_j
  have hr_hi : r ≤ k := Nat.sub_le k m_j
  have hkr : k - r = m_j := by omega
  have hv₀_div_mem : ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀ ∈ Λ := by
    rw [← hΛ.2]
    intro y hy
    obtain ⟨ry, hry⟩ := hΛ.2.symm.le hy v₀ hv₀_mem
    have hryJ : ry ∈ Ideal.span {π₁ ^ (k - r)} := hkr.symm ▸ hJ_eq ▸ ⟨y, hy, hry.symm⟩
    obtain ⟨cy, rfl⟩ := Ideal.mem_span_singleton.mp hryJ
    refine ⟨σR₁ cy, ?_⟩
    rw [H₁.form_smul_left, H₁.symm y v₀, ← hry, hσ_compat, map_mul, map_pow, hσπ, map_mul,
      map_pow]
    field_simp [pow_ne_zero (k - r) hπ₁K_ne]
  have h2r : k ≤ 2 * r := by
    have hp : π₁ ^ r * a_t ∈ J := ⟨((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀, hv₀_div_mem, by
      rw [H₁.form_smul_left, hv₀_form,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
        map_mul, map_pow, map_mul, map_pow,
        show (algebraMap R₁ K₁ π₁) ^ k =
          (algebraMap R₁ K₁ π₁) ^ (k - r) * (algebraMap R₁ K₁ π₁) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hr_hi]]
      field_simp [pow_ne_zero (k - r) hπ₁K_ne]⟩
    rw [hJ_eq, ← hkr, Ideal.mem_span_singleton] at hp
    obtain ⟨c, hc⟩ := hp
    by_contra hlt
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (k - r) - r ≠ 0)
    have h1 : π₁ ^ r * a_t = π₁ ^ r * (π₁ * (π₁ ^ d' * c)) := by
      calc π₁ ^ r * a_t = π₁ ^ (k - r) * c := hc
        _ = π₁ ^ (r + (d' + 1)) * c := by
            congr 2
            omega
        _ = π₁ ^ r * (π₁ * (π₁ ^ d' * c)) := by
            rw [pow_add, pow_succ']
            ring
    have ha_eq := mul_left_cancel₀ (pow_ne_zero r hπ₁.ne_zero) h1
    obtain ⟨ua, hua⟩ := ha_t_unit
    exact hπ₁.not_isUnit (isUnit_iff_exists_inv.mpr ⟨π₁ ^ d' * c * ↑ua⁻¹, by
      calc π₁ * (π₁ ^ d' * c * ↑ua⁻¹) = (π₁ * (π₁ ^ d' * c)) * ↑ua⁻¹ := by ring
        _ = 1 := by rw [← ha_eq, ← hua, Units.mul_inv]⟩)
  obtain ⟨z₁, hz₁Λ, hz₁_form⟩ : π₁ ^ (k - r) * a_t ∈ J := by
    rw [hkr, hJ_eq]
    exact Ideal.mem_span_singleton.mpr ⟨a_t, rfl⟩
  let y₀ : orthComplement H₁ v₀ := inertPrW (R₁ := R₁) H₁ v₀ hv₀ z₁
  let z₀ : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1
  have hz₀_eq_z₁ : z₀ = z₁ := by
    have hquot : H₁.form z₁ v₀ / H₁.form v₀ v₀ = ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ := by
      rw [hz₁_form, hv₀_form,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
        map_mul, map_pow, map_mul, map_pow,
        show (algebraMap R₁ K₁ π₁) ^ k =
          (algebraMap R₁ K₁ π₁) ^ (k - r) * (algebraMap R₁ K₁ π₁) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hr_hi]]
      have haK : algebraMap R₁ K₁ a_t ≠ 0 :=
        (map_ne_zero_iff _ hinj₁).mpr (IsUnit.ne_zero ha_t_unit)
      field_simp [pow_ne_zero (k - r) hπ₁K_ne, pow_ne_zero r hπ₁K_ne, haK]
    change ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (z₁ - (H₁.form z₁ v₀ / H₁.form v₀ v₀) • v₀) = z₁
    rw [hquot]
    abel
  have hz₀Λ : z₀ ∈ Λ := hz₀_eq_z₁ ▸ hz₁Λ
  have hz₀_form : H₁.form z₀ v₀ = algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t) := hz₀_eq_z₁ ▸ hz₁_form
  obtain ⟨ua, hua⟩ := ha_t_unit
  have hΛ_decomp : Λ = LW.map ιW ⊔ Submodule.span R₁ {z₀} := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (by rintro _ ⟨w, hw, rfl⟩
                                                   exact hw)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hz₀Λ))
    obtain ⟨rx, hrx⟩ := hΛ.2.symm.le hx v₀ hv₀_mem
    have hrxJ : rx ∈ Ideal.span {π₁ ^ (k - r)} := hkr.symm ▸ hJ_eq ▸ ⟨x, hx, hrx.symm⟩
    obtain ⟨cx, rfl⟩ := Ideal.mem_span_singleton.mp hrxJ
    set c : R₁ := cx * ↑ua⁻¹
    have hw_orth : x - c • z₀ ∈ orthComplement H₁ v₀ := by
      rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, ← hrx,
        ← algebraMap_smul K₁ c z₀, H₁.form_smul_left, hz₀_form, ← map_mul,
        show c * (π₁ ^ (k - r) * a_t) = π₁ ^ (k - r) * cx by
          dsimp only [c]
          rw [← hua]
          calc cx * ↑ua⁻¹ * (π₁ ^ (k - r) * ↑ua)
            = π₁ ^ (k - r) * cx * ((ua : R₁) * ↑ua⁻¹) := by ring
            _ = π₁ ^ (k - r) * cx := by rw [Units.mul_inv, mul_one], sub_self]
    rw [show x = ιW ⟨x - c • z₀, hw_orth⟩ + c • z₀ by change x = (x - c • z₀) + c • z₀
                                                      abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, Λ.sub_mem hx (Λ.smul_mem c hz₀Λ), rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
  have hLW_full : IsFullLocal K₁ LW := by
    have hspan : Submodule.span K₁ (LW : Set (orthComplement H₁ v₀)) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro w
      have hmul_mem : ∀ x ∈ Λ,
          inertPrW (R₁ := R₁) H₁ v₀ hv₀ ((π₁ ^ k * a_t) • x) ∈ LW := fun x hx ↦ by
        obtain ⟨rx, hrx⟩ := hΛ.2.symm.le hx v₀ hv₀_mem
        change (π₁ ^ k * a_t) • x -
          (H₁.form ((π₁ ^ k * a_t) • x) v₀ / H₁.form v₀ v₀) • v₀ ∈ Λ
        have hq : H₁.form ((π₁ ^ k * a_t) • x) v₀ / H₁.form v₀ v₀ = algebraMap R₁ K₁ rx := by
          rw [← algebraMap_smul K₁ (π₁ ^ k * a_t) x, H₁.form_smul_left, ← hrx, hv₀_form,
            show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
            mul_comm, mul_div_cancel_right₀ _ (hv₀_form ▸ hv₀)]
        rw [hq, algebraMap_smul K₁ rx v₀]
        exact Λ.sub_mem (Λ.smul_mem _ hx) (Λ.smul_mem rx hv₀_mem)
      let prK : V₁ →ₗ[K₁] orthComplement H₁ v₀ :=
        { toFun := inertPrW (R₁ := R₁) H₁ v₀ hv₀,
          map_add' := (inertPrW (R₁ := R₁) H₁ v₀ hv₀).map_add,
          map_smul' := fun a x ↦ Subtype.ext <| by
            change a • x - (H₁.form (a • x) v₀ / H₁.form v₀ v₀) • v₀ = a • (x - _)
            rw [H₁.form_smul_left, mul_div_assoc, mul_smul, smul_sub] }
      have hspan_map : ∀ v ∈ Submodule.span K₁ (Λ : Set V₁),
          algebraMap R₁ K₁ (π₁ ^ k * a_t) • prK v ∈
            Submodule.span K₁ (LW : Set (orthComplement H₁ v₀)) := fun v hv ↦ by
        induction hv using Submodule.span_induction with
        | mem x hx =>
          rw [← prK.map_smul, algebraMap_smul K₁]
          exact Submodule.subset_span (hmul_mem x hx)
        | zero =>
          rw [map_zero, smul_zero]
          exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ =>
          rw [map_add, smul_add]
          exact Submodule.add_mem _ h₁ h₂
        | smul a _ _ h =>
          rw [prK.map_smul, smul_comm]
          exact Submodule.smul_mem _ a h
      have hpr_w : prK w.1 = w := Subtype.ext <| by
        change w.1 - (H₁.form w.1 v₀ / H₁.form v₀ v₀) • v₀ = w.1
        rw [mem_orthComplement_iff.mp w.2, zero_div, zero_smul, sub_zero]
      have hc_ne : algebraMap R₁ K₁ (π₁ ^ k * a_t) ≠ 0 := hv₀_form ▸ hv₀
      have hmem := hspan_map ((algebraMap R₁ K₁ (π₁ ^ k * a_t))⁻¹ • w.1)
        (hΛ.1.1 ▸ Submodule.mem_top)
      rwa [prK.map_smul, hpr_w, smul_inv_smul₀ hc_ne] at hmem
    let incL : LW →ₗ[R₁] Λ :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have : Module.Finite R₁ Λ := hΛ.1.2
    exact ⟨hspan, Module.Finite.of_injective incL fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : Λ ↦ z.1) h))⟩
  have hy₀_DW : y₀ ∈ inertDual HW₁ LW := fun w hw ↦ by
    obtain ⟨r₀, hr₀⟩ := hΛ.2.symm.le hz₀Λ w.1 hw
    refine ⟨r₀, ?_⟩
    rw [hr₀, orthComplementSpace_form_apply]
    change H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) w.1 = H₁.form y₀.1 w.1
    rw [map_add, LinearMap.add_apply, H₁.form_smul_left, H₁.symm w.1 v₀,
      mem_orthComplement_iff.mp w.2, map_zero, mul_zero, zero_add]
  have hDW_eq : inertDual HW₁ LW = LW ⊔ Submodule.span R₁ {y₀} := by
    refine le_antisymm (fun u hu ↦ ?_) (sup_le (fun u hu w hw ↦ by
      rw [orthComplementSpace_form_apply]
      exact hΛ.2.symm.le hu w.1 hw)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy₀_DW))
    let cu : K₁ := -HW₁.form u y₀ / algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t)
    have hvec_Λ : cu • v₀ + u.1 ∈ Λ := by
      rw [← hΛ.2, hΛ_decomp, inertDual_sup]
      rw [Submodule.mem_inf]
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hw
        change H₁.form (cu • v₀ + u.1) w₀.1 ∈ _
        rw [map_add, LinearMap.add_apply, H₁.form_smul_left, H₁.symm w₀.1 v₀,
          mem_orthComplement_iff.mp w₀.2, map_zero, mul_zero, zero_add]
        rw [← orthComplementSpace_form_apply H₁ v₀ hv₀ u w₀]
        exact hu w₀ hw₀
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        change H₁.form (cu • v₀ + u.1) (c • z₀) ∈ _
        have hz0 : H₁.form (cu • v₀ + u.1) z₀ = 0 := by
          have hv₀z₀ : H₁.form v₀ z₀ = algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t) := by
            rw [H₁.symm z₀ v₀, hz₀_form, hσ_compat, map_mul, map_pow, hσπ, hσa_t]
          change H₁.form (cu • v₀ + u.1) (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) = 0
          rw [show ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1 = z₀ from rfl,
            map_add H₁.form, LinearMap.add_apply, H₁.form_smul_left, hv₀z₀]
          have huy₀ : H₁.form u.1 z₀ = HW₁.form u y₀ := by
            change H₁.form u.1 (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) = _
            rw [map_add (H₁.form u.1), H₁.form_smul_right, mem_orthComplement_iff.mp u.2,
              mul_zero, zero_add, orthComplementSpace_form_apply]
          have hden_ne : algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t) ≠ 0 :=
            (map_ne_zero_iff _ hinj₁).mpr
              (mul_ne_zero (pow_ne_zero _ hπ₁.ne_zero) (hu_t.map (algebraMap R₀ R₁)).ne_zero)
          rw [huy₀]
          dsimp only [cu]
          rw [div_mul_cancel₀ _ hden_ne, neg_add_cancel]
        rw [← algebraMap_smul K₁ c z₀, H₁.form_smul_right, hz0, mul_zero]
        exact ⟨0, map_zero _⟩
    obtain ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩ := Submodule.mem_sup.mp (hΛ_decomp ▸ hvec_Λ)
    obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hv₁
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hu_pr : inertPrW (R₁ := R₁) H₁ v₀ hv₀ (cu • v₀ + u.1) = u := Subtype.ext <| by
      change (cu • v₀ + u.1) - (H₁.form (cu • v₀ + u.1) v₀ / H₁.form v₀ v₀) • v₀ = u.1
      rw [map_add, LinearMap.add_apply, H₁.form_smul_left, mem_orthComplement_iff.mp u.2,
        add_zero, mul_div_cancel_right₀ _ hv₀]
      abel
    have hrhs_pr : inertPrW (R₁ := R₁) H₁ v₀ hv₀ (ιW w₀ + c • z₀) = w₀ + c • y₀ := Subtype.ext <| by
      have hw₀_pr : (inertPrW (R₁ := R₁) H₁ v₀ hv₀ (ιW w₀)).1 = w₀.1 := by
        change w₀.1 - (H₁.form w₀.1 v₀ / H₁.form v₀ v₀) • v₀ = w₀.1
        rw [mem_orthComplement_iff.mp w₀.2, zero_div, zero_smul, sub_zero]
      have hz₀_pr : (inertPrW (R₁ := R₁) H₁ v₀ hv₀ z₀).1 = y₀.1 := by
        change (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) -
          (H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) v₀ / H₁.form v₀ v₀) • v₀ = y₀.1
        rw [map_add, LinearMap.add_apply, H₁.form_smul_left, mem_orthComplement_iff.mp y₀.2,
          add_zero, mul_div_cancel_right₀ _ hv₀]
        abel
      simp only [map_add, LinearMap.map_smul, Submodule.coe_add, SetLike.val_smul_of_tower,
        hw₀_pr, hz₀_pr]
    rw [← hu_pr, ← hv_eq, hrhs_pr]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hw₀)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
  have hproj_eq : inertOrthProj H₁ v₀ hv₀ π₁ k Λ =
      LW ⊔ Submodule.span R₁ {(π₁ ^ (r - k / 2)) • y₀} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, ⟨hxΛ, hx_pair⟩, rfl⟩
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (hΛ_decomp ▸ hxΛ)
      obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hv₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
      obtain ⟨d₀, hd₀⟩ := Submodule.mem_span_singleton.mp hx_pair
      change d₀ • algebraMap R₁ K₁ (π₁ ^ ((k + 1) / 2)) =
        H₁.form (ιW w₀ + c • z₀) v₀ at hd₀
      rw [map_add, LinearMap.add_apply,
        show H₁.form (ιW w₀) v₀ = 0 from mem_orthComplement_iff.mp w₀.2, zero_add,
        ← algebraMap_smul K₁ c z₀, H₁.form_smul_left, hz₀_form, Algebra.smul_def,
        ← map_mul, ← map_mul] at hd₀
      have hc_dvd : π₁ ^ (r - k / 2) ∣ c := by
        have h1 : π₁ ^ (k - r) * (c * a_t) =
            π₁ ^ (k - r) * (π₁ ^ (r - k / 2) * d₀) := by
          calc π₁ ^ (k - r) * (c * a_t) = c * (π₁ ^ (k - r) * a_t) := by ring
            _ = d₀ * π₁ ^ ((k + 1) / 2) := (hinj₁ hd₀).symm
            _ = π₁ ^ (k - r + (r - k / 2)) * d₀ := by
              rw [show k - r + (r - k / 2) = (k + 1) / 2 by omega, mul_comm]
            _ = π₁ ^ (k - r) * (π₁ ^ (r - k / 2) * d₀) := by rw [pow_add, mul_assoc]
        have h2 := mul_left_cancel₀ (pow_ne_zero (k - r) hπ₁.ne_zero) h1
        exact ⟨d₀ * ↑ua⁻¹, by
          calc c = c * (a_t * ↑ua⁻¹) := by rw [← hua, Units.mul_inv, mul_one]
            _ = (c * a_t) * ↑ua⁻¹ := by ring
            _ = π₁ ^ (r - k / 2) * (d₀ * ↑ua⁻¹) := by rw [h2, mul_assoc]⟩
      obtain ⟨q₀, rfl⟩ := hc_dvd
      have hpr_sum : inertPrW (R₁ := R₁) H₁ v₀ hv₀ (ιW w₀ + (π₁ ^ (r - k / 2) * q₀) • z₀) =
          w₀ + q₀ • ((π₁ ^ (r - k / 2)) • y₀) := Subtype.ext <| by
        have hw₀_pr : (inertPrW (R₁ := R₁) H₁ v₀ hv₀ (ιW w₀)).1 = w₀.1 := by
          change w₀.1 - (H₁.form w₀.1 v₀ / H₁.form v₀ v₀) • v₀ = w₀.1
          rw [mem_orthComplement_iff.mp w₀.2, zero_div, zero_smul, sub_zero]
        have hz₀_pr : (inertPrW (R₁ := R₁) H₁ v₀ hv₀ z₀).1 = y₀.1 := by
          change (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) -
            (H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) v₀ / H₁.form v₀ v₀) • v₀ = y₀.1
          rw [map_add, LinearMap.add_apply, H₁.form_smul_left, mem_orthComplement_iff.mp y₀.2,
            add_zero, mul_div_cancel_right₀ _ hv₀]
          abel
        simp only [map_add, LinearMap.map_smul, Submodule.coe_add, SetLike.val_smul_of_tower,
          hw₀_pr, hz₀_pr, mul_comm (π₁ ^ (r - k / 2)) q₀, mul_smul]
      rw [hpr_sum]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw₀)
        (Submodule.mem_sup_right (Submodule.smul_mem _ q₀ (Submodule.subset_span rfl)))
    · intro w₀ hw₀
      refine ⟨ιW w₀, ⟨hw₀, ?_⟩, Subtype.ext ?_⟩
      · change H₁.form (ιW w₀) v₀ ∈ Submodule.span R₁ {algebraMap R₁ K₁ (π₁ ^ ((k + 1) / 2))}
        rw [show H₁.form (ιW w₀) v₀ = 0 from mem_orthComplement_iff.mp w₀.2]
        exact Submodule.zero_mem _
      · change w₀.1 - (H₁.form w₀.1 v₀ / H₁.form v₀ v₀) • v₀ = w₀.1
        rw [mem_orthComplement_iff.mp w₀.2, zero_div, zero_smul, sub_zero]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(π₁ ^ (r - k / 2)) • z₀, ⟨Λ.smul_mem _ hz₀Λ, ?_⟩, ?_⟩
      · refine Submodule.mem_span_singleton.mpr ⟨a_t, ?_⟩
        change a_t • algebraMap R₁ K₁ (π₁ ^ ((k + 1) / 2)) =
          H₁.form ((π₁ ^ (r - k / 2)) • z₀) v₀
        rw [← algebraMap_smul K₁ _ z₀, H₁.form_smul_left, hz₀_form, Algebra.smul_def,
          ← map_mul, ← map_mul]
        congr 1
        calc a_t * π₁ ^ ((k + 1) / 2) = π₁ ^ (r - k / 2 + (k - r)) * a_t := by
              rw [show r - k / 2 + (k - r) = (k + 1) / 2 by omega, mul_comm]
          _ = π₁ ^ (r - k / 2) * (π₁ ^ (k - r) * a_t) := by rw [pow_add, mul_assoc]
      · rw [(inertPrW (R₁ := R₁) H₁ v₀ hv₀).map_smul]
        congr 1
        apply Subtype.ext
        change (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) -
          (H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) v₀ / H₁.form v₀ v₀) • v₀ = y₀.1
        rw [map_add, LinearMap.add_apply, H₁.form_smul_left, mem_orthComplement_iff.mp y₀.2,
          add_zero, mul_div_cancel_right₀ _ hv₀]
        abel
  obtain ⟨b₀, hb₀⟩ := hΛ.2.symm.le hz₀Λ z₀ hz₀Λ
  have hy₀_norm : HW₁.form y₀ y₀ =
      algebraMap R₁ K₁ b₀ - ((algebraMap R₁ K₁ π₁) ^ (2 * r - k))⁻¹ * algebraMap R₁ K₁ a_t := by
    have hz₀z₀ : H₁.form z₀ z₀ =
        ((algebraMap R₁ K₁ π₁) ^ (2 * r - k))⁻¹ * algebraMap R₁ K₁ a_t + HW₁.form y₀ y₀ := by
      dsimp only [z₀]
      rw [map_add H₁.form, LinearMap.add_apply, map_add (H₁.form _), map_add (H₁.form y₀.1),
        H₁.form_smul_left, H₁.form_smul_right, H₁.form_smul_right, H₁.form_smul_left,
        mem_orthComplement_iff.mp y₀.2, H₁.symm y₀.1 v₀, mem_orthComplement_iff.mp y₀.2,
        map_zero, mul_zero, mul_zero, add_zero, zero_add, hv₀_form,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
        show σ (((algebraMap R₁ K₁ π₁) ^ r)⁻¹) = ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ by
          rw [map_inv₀, map_pow, hσ_compat, hσπ], map_mul, map_pow]
      rw [orthComplementSpace_form_apply H₁ v₀ hv₀ y₀ y₀]
      congr 1
      have hpow_split : (algebraMap R₁ K₁ π₁) ^ (r * 2) =
          (algebraMap R₁ K₁ π₁) ^ k * (algebraMap R₁ K₁ π₁) ^ (2 * r - k) := by
        rw [← pow_add, show r * 2 = k + (2 * r - k) by omega]
      field_simp [pow_ne_zero r hπ₁K_ne, pow_ne_zero (2 * r - k) hπ₁K_ne]
      rw [← pow_mul, hpow_split]
      ring
    linear_combination -hb₀ - hz₀z₀
  have hJ_set : ({r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀} : Set R₁) =
      Ideal.span {π₁ ^ (k - r)} := by
    change (J : Set R₁) = _
    rw [hJ_eq, hkr]
  exact ⟨r, by omega, hr_hi, hJ_set, y₀, hz₀Λ, hΛ_decomp, hLW_full, hDW_eq, hproj_eq, b₀, hy₀_norm⟩

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
private theorem inertDual_inertOrthProj_eq {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) {k r : ℕ}
    (hr_lo : (k + 1) / 2 ≤ r)
    {LW NW : Submodule R₁ (orthComplement H₁ v₀)} (hLW_full : IsFullLocal K₁ LW)
    {y₀ : orthComplement H₁ v₀}
    (hDW_eq : inertDual (orthComplementSpace H₁ v₀ hv₀) LW = LW ⊔ Submodule.span R₁ {y₀})
    (hproj_eq : NW = LW ⊔ Submodule.span R₁ {((algebraMap R₀ R₁ π₀) ^ (r - k / 2)) • y₀})
    {b₀ : R₁} (hy₀_norm : (orthComplementSpace H₁ v₀ hv₀).form y₀ y₀ =
      algebraMap R₁ K₁ b₀ - ((algebraMap R₁ K₁ (algebraMap R₀ R₁ π₀)) ^ (2 * r - k))⁻¹ *
        algebraMap R₁ K₁ (algebraMap R₀ R₁ u_t)) :
    IsFullLocal K₁ NW ∧
      inertDual (orthComplementSpace H₁ v₀ hv₀) NW =
        LW ⊔ Submodule.span R₁ {((algebraMap R₀ R₁ π₀) ^ (r - (k + 1) / 2)) • y₀} := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let a_t : R₁ := algebraMap R₀ R₁ u_t
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  obtain ⟨ua, hua⟩ := hu_t.map (algebraMap R₀ R₁)
  set a : ℕ := r - k / 2
  set b : ℕ := r - (k + 1) / 2
  have hab : a + b = 2 * r - k := by omega
  let DN : Submodule R₁ (orthComplement H₁ v₀) := LW ⊔ Submodule.span R₁ {(π₁ ^ b) • y₀}
  have hDW_full := (inertDual_full_and_bidual hσ_compat HW₁ hLW_full).1
  have hNW_le_DW : NW ≤ inertDual HW₁ LW := by
    rw [hproj_eq, hDW_eq]
    exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
  have hsmul_DW : π₁ ^ a • inertDual HW₁ LW ≤ NW := by
    rw [hDW_eq, hproj_eq]
    refine smul_sup_le_of_le (π₁ ^ a)
      ((show π₁ ^ a • LW ≤ LW by rintro _ ⟨x, hx, rfl⟩
                                 exact LW.smul_mem _ hx).trans
        le_sup_left) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    change π₁ ^ a • (c • y₀) ∈ _
    rw [smul_comm]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  have hNW_full : IsFullLocal K₁ NW :=
    isFullLocal_of_commensurable hDW_full (pow_ne_zero a hπ₁.ne_zero) one_ne_zero
      hsmul_DW (by rw [one_smul]
                   exact hNW_le_DW)
  have hw_pair : HW₁.form ((π₁ ^ b) • y₀) ((π₁ ^ a) • y₀) =
      algebraMap R₁ K₁ (π₁ ^ (2 * r - k) * b₀ - a_t) := by
    rw [← algebraMap_smul K₁ (π₁ ^ b) y₀, ← algebraMap_smul K₁ (π₁ ^ a) y₀, HW₁.form_smul_left,
      HW₁.form_smul_right, hσ_compat, map_pow σR₁, hσπ, map_pow, map_pow, hy₀_norm,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
      map_sub, map_mul, map_pow]
    rw [← hab, pow_add]
    field_simp [pow_ne_zero a hπ₁K_ne, pow_ne_zero b hπ₁K_ne]
  have hDN_le_dual : DN ≤ inertDual HW₁ NW := by
    rw [hproj_eq, inertDual_sup]
    refine le_inf (sup_le (fun x hx y hy ↦ by
        obtain ⟨r₀, hr₀⟩ := @hNW_le_DW y (by rw [hproj_eq]
                                             exact Submodule.mem_sup_left hy) x hx
        exact ⟨σR₁ r₀, by rw [HW₁.symm y x, ← hr₀, hσ_compat]⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr fun y hy ↦
        (inertDual HW₁ LW).smul_mem (π₁ ^ b)
          (hDW_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)) y hy)) ?_
    refine sup_le (fun x hx y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr fun y hy ↦ ?_)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨r₀, hr₀⟩ := @hNW_le_DW _ (by
        rw [hproj_eq]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))) x hx
      exact ⟨σR₁ r₀, by rw [HW₁.symm _ x, ← hr₀, hσ_compat]⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [← algebraMap_smul K₁ c, HW₁.form_smul_right,
        show algebraMap R₀ R₁ π₀ ^ (r - k / 2) = π₁ ^ a from rfl, hw_pair, hσ_compat, ← map_mul]
      exact ⟨_, rfl⟩
  refine ⟨hNW_full, le_antisymm (fun u hu ↦ ?_) hDN_le_dual⟩
  have hu_DW : u ∈ inertDual HW₁ LW := fun x hx ↦
    hu x (by rw [hproj_eq]
             exact Submodule.mem_sup_left hx)
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (hDW_eq ▸ hu_DW)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
  rcases eq_or_ne b 0 with hb0 | hb_pos
  · rw [hb0, pow_zero, one_smul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
  · obtain ⟨r_u, hr_u⟩ := hu ((π₁ ^ a) • y₀)
      (by rw [hproj_eq]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl))
    obtain ⟨r_v, hr_v⟩ := @hDN_le_dual v₁ (Submodule.mem_sup_left hv₁) ((π₁ ^ a) • y₀)
      (by rw [hproj_eq]
          exact Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hc_prod : algebraMap R₁ K₁ (r_u - r_v) =
        algebraMap R₁ K₁ c * ((algebraMap R₁ K₁ π₁) ^ a * HW₁.form y₀ y₀) := by
      rw [map_sub, hr_u, hr_v, show orthComplementSpace H₁ v₀ hv₀ = HW₁ from rfl, map_add,
        LinearMap.add_apply, add_sub_cancel_left, ← algebraMap_smul K₁ c y₀, HW₁.form_smul_left,
        ← algebraMap_smul K₁ (π₁ ^ a) y₀, HW₁.form_smul_right, hσ_compat, map_pow σR₁, hσπ, map_pow]
    have hmulK := congrArg (· * (algebraMap R₁ K₁ π₁) ^ b) hc_prod
    have hrhs_K : algebraMap R₁ K₁ c * ((algebraMap R₁ K₁ π₁) ^ a * HW₁.form y₀ y₀) *
          (algebraMap R₁ K₁ π₁) ^ b = algebraMap R₁ K₁ (c * (π₁ ^ (2 * r - k) * b₀ - a_t)) := by
      rw [hy₀_norm, show algebraMap R₀ R₁ π₀ = π₁ from rfl,
        show algebraMap R₀ R₁ u_t = a_t from rfl,
        map_mul, map_sub, map_mul, map_pow]
      rw [← hab, pow_add]
      field_simp [pow_ne_zero a hπ₁K_ne, pow_ne_zero b hπ₁K_ne]
    rw [hrhs_K, ← map_pow, ← map_mul] at hmulK
    have hc_mem : c * (π₁ ^ (2 * r - k) * b₀ - a_t) ∈ Ideal.span {π₁ ^ b} :=
      Ideal.mem_span_singleton.mpr ⟨r_u - r_v, by linear_combination (hinj₁ hmulK).symm⟩
    have hunit_fac : IsUnit (π₁ ^ (2 * r - k) * b₀ - a_t) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_mul, map_pow]
      obtain ⟨s₀, hs₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * r - k ≠ 0)
      rw [hs₀, pow_succ', show IsLocalRing.residue R₁ π₁ = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (hπ₁.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π₁),
        zero_mul, zero_mul, zero_sub, neg_ne_zero]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ⟨ua, hua⟩
    obtain ⟨uf, huf⟩ := hunit_fac
    have hm := Ideal.mul_mem_right (↑uf⁻¹ : R₁) _ hc_mem
    rw [mul_assoc, ← huf, Units.mul_inv, mul_one] at hm
    obtain ⟨q₀, rfl⟩ := Ideal.mem_span_singleton.mp hm
    rw [mul_comm (π₁ ^ b) q₀, mul_smul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁)
      (Submodule.mem_sup_right (Submodule.smul_mem _ q₀ (Submodule.subset_span rfl)))

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- At even valuation `k = 2m`, `inertOrthProj` sends self-dual lattices containing `v₀` to
self-dual lattices on `orthComplement H₁ v₀`. -/
theorem isInertSelfDual_inertOrthProj_even {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) (m : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m) * algebraMap R₀ R₁ u_t))
    {Λ : Submodule R₁ V₁} (hΛ : IsInertUnimodular H₁ Λ) (hv₀_mem : v₀ ∈ Λ) :
    IsInertUnimodular (orthComplementSpace H₁ v₀ hv₀)
      (inertOrthProj H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m) Λ) := by
  obtain ⟨r, hr_lo, _, _, y₀, _, _, hLW_full, hDW_eq, hproj_eq, b₀, hy₀_norm⟩ :=
    inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ (2 * m) hv₀_form hΛ hv₀_mem
  obtain ⟨hNW_full, hdual⟩ := inertDual_inertOrthProj_eq hσ_compat hπ₁ hu_t H₁ hv₀ hr_lo
    hLW_full hDW_eq hproj_eq hy₀_norm
  rw [show (2 * m + 1) / 2 = (2 * m) / 2 by omega] at hdual
  exact ⟨hNW_full, hdual.trans hproj_eq.symm⟩

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- At odd valuation `k = 2m + 1`, `inertOrthProj` sends self-dual lattices containing `v₀` to
`π₀`-almost-self-dual lattices on `orthComplement H₁ v₀`. -/
theorem isInertAlmostSelfDual_inertOrthProj_odd {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) (m : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m + 1) * algebraMap R₀ R₁ u_t))
    {Λ : Submodule R₁ V₁} (hΛ : IsInertUnimodular H₁ Λ) (hv₀_mem : v₀ ∈ Λ) :
    IsAlmostUnimodular (orthComplementSpace H₁ v₀ hv₀) (algebraMap R₀ R₁ π₀)
      (inertOrthProj H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m + 1) Λ) := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let a_t : R₁ := algebraMap R₀ R₁ u_t
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  obtain ⟨ua, hua⟩ := hu_t.map (algebraMap R₀ R₁)
  obtain ⟨r, hr_lo, _, _, y₀, _, _, hLW_full, hDW_eq, hproj_eq, b₀, hy₀_norm⟩ :=
    inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ (2 * m + 1) hv₀_form hΛ hv₀_mem
  obtain ⟨hNW_full, hdual_eq_DN⟩ := inertDual_inertOrthProj_eq hσ_compat hπ₁ hu_t H₁ hv₀ hr_lo
    hLW_full hDW_eq hproj_eq hy₀_norm
  set LW := Λ.comap ((orthComplement H₁ v₀).subtype.restrictScalars R₁)
  set NW := inertOrthProj H₁ v₀ hv₀ π₁ (2 * m + 1) Λ
  set s : ℕ := r - (m + 1)
  let w_tilde : orthComplement H₁ v₀ := (π₁ ^ s) • y₀
  have hNW_eq : NW = LW ⊔ Submodule.span R₁ {π₁ • w_tilde} := by
    rw [show NW = _ from hproj_eq, show (2 * m + 1) / 2 = m by omega,
      show r - m = s + 1 by omega]
    congr 2
    ext x
    simp only [Set.mem_singleton_iff, w_tilde, ← mul_smul, pow_succ', π₁]
  have hDN_eq : inertDual HW₁ NW = LW ⊔ Submodule.span R₁ {w_tilde} := by
    rw [show inertDual HW₁ NW = _ from hdual_eq_DN, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  have hNW_le_DN : NW ≤ inertDual HW₁ NW := by
    rw [hDN_eq, hNW_eq]
    exact sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_sup_right (Submodule.smul_mem _ π₁ (Submodule.subset_span rfl))))
  have hπ_DN : π₁ • inertDual HW₁ NW ≤ NW := by
    rw [hDN_eq, hNW_eq]
    refine smul_sup_le_of_le π₁
      ((show π₁ • LW ≤ LW by rintro _ ⟨x, hx, rfl⟩
                             exact LW.smul_mem _ hx).trans le_sup_left) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    change π₁ • (c • w_tilde) ∈ _
    rw [smul_comm π₁ c]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  have hw_self : HW₁.form w_tilde w_tilde =
      (algebraMap R₁ K₁ π₁)⁻¹ * algebraMap R₁ K₁ (π₁ ^ (2 * s + 1) * b₀ - a_t) := by
    dsimp only [w_tilde]
    rw [← algebraMap_smul K₁ (π₁ ^ s) y₀, HW₁.form_smul_left, HW₁.form_smul_right, hσ_compat,
      map_pow σR₁, hσπ, map_pow, hy₀_norm, show 2 * r - (2 * m + 1) = 2 * s + 1 by omega,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
      map_sub, map_mul, map_pow]
    field_simp [pow_ne_zero s hπ₁K_ne, hπ₁K_ne]
    ring
  have hunit_fac : IsUnit (π₁ ^ (2 * s + 1) * b₀ - a_t) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_mul, pow_succ', map_mul,
      show IsLocalRing.residue R₁ π₁ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (hπ₁.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π₁),
      zero_mul, zero_mul, zero_sub, neg_ne_zero]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ⟨ua, hua⟩
  obtain ⟨uf, huf⟩ := hunit_fac
  let qMap : R₁ →ₗ[R₁] ↥(inertDual HW₁ NW) ⧸ NW.comap (inertDual HW₁ NW).subtype :=
    (Submodule.mkQ (NW.comap (inertDual HW₁ NW).subtype)).comp
      ({ toFun := fun c ↦ ⟨c • w_tilde, by
           rw [hDN_eq]
           exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))⟩,
         map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ w_tilde),
         map_smul' := fun c₁ c₂ ↦ Subtype.ext (mul_smul c₁ c₂ w_tilde) } :
        R₁ →ₗ[R₁] ↥(inertDual HW₁ NW))
  have hqMap_surj : Function.Surjective qMap := fun q ↦ by
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (hDN_eq ▸ hu)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    refine ⟨c, (Submodule.Quotient.eq _).mpr ?_⟩
    change c • w_tilde - (v₁ + c • w_tilde) ∈ NW
    rw [show c • w_tilde - (v₁ + c • w_tilde) = -v₁ by abel]
    exact NW.neg_mem (by rw [hNW_eq]
                         exact Submodule.mem_sup_left hv₁)
  have hqMap_ker : LinearMap.ker qMap = Ideal.span {π₁} := by
    ext c
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    change Submodule.Quotient.mk (p := NW.comap (inertDual HW₁ NW).subtype) _ = 0 ↔ π₁ ∣ c
    rw [Submodule.Quotient.mk_eq_zero]
    change c • w_tilde ∈ NW ↔ π₁ ∣ c
    refine ⟨fun hcN ↦ ?_, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
    · obtain ⟨r₀, hr₀⟩ := (inertDual_full_and_bidual hσ_compat HW₁ hNW_full).2.symm.le hcN w_tilde
        (hDN_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
      rw [← algebraMap_smul K₁ c, HW₁.form_smul_left, hw_self] at hr₀
      have hmul := congrArg (· * algebraMap R₁ K₁ π₁) hr₀
      have hrhs : algebraMap R₁ K₁ c * ((algebraMap R₁ K₁ π₁)⁻¹ *
            algebraMap R₁ K₁ (π₁ ^ (2 * s + 1) * b₀ - a_t)) * algebraMap R₁ K₁ π₁ =
          algebraMap R₁ K₁ (c * (π₁ ^ (2 * s + 1) * b₀ - a_t)) := by
        rw [map_mul]
        field_simp [hπ₁K_ne]
      rw [← map_mul, hrhs] at hmul
      have hm := Ideal.mul_mem_right (↑uf⁻¹ : R₁) _
        (Ideal.mem_span_singleton.mpr ⟨r₀, by linear_combination (hinj₁ hmul).symm⟩ :
          c * (π₁ ^ (2 * s + 1) * b₀ - a_t) ∈ Ideal.span {π₁})
      rw [mul_assoc, ← huf, Units.mul_inv, mul_one] at hm
      exact Ideal.mem_span_singleton.mp hm
    · rw [hq₀, mul_comm, mul_smul, hNW_eq]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ q₀ (Submodule.subset_span rfl))
  refine ⟨hNW_full, hNW_le_DN, hπ_DN, ?_⟩
  have eqv := (qMap.quotKerEquivOfSurjective hqMap_surj).symm.trans
    (Submodule.quotEquivOfEq _ _ hqMap_ker)
  rw [Nat.card_congr eqv.toEquiv, ← hπ₁.maximalIdeal_eq]
  rfl

end FiberCounting

end InertOrthogonalProjection

/-- Quotient cardinality `|LW_s ⧸ (π₁^n • M ∩ LW_s)| = |k₁|^(n * (d - 1))` for the modulo-`π₁^n`
preimage `LW_s` of a linear functional `fw` with a unit value `fw w₀` on a rank-`d` free module. -/
theorem natCard_orthHyperplaneQuot {R₁ M_mod : Type*} [CommRing R₁] [IsDomain R₁] [IsLocalRing R₁]
    [AddCommGroup M_mod] [Module R₁ M_mod] {d : ℕ} (hd1 : 1 ≤ d)
    (bM : Module.Basis (Fin d) R₁ M_mod) {π₁ : R₁} (hπ₁_ne : π₁ ≠ 0)
    (hmax : IsLocalRing.maximalIdeal R₁ = Ideal.span {π₁})
    [Finite (IsLocalRing.ResidueField R₁)] (n_exp : ℕ) (fw : M_mod →ₗ[R₁] R₁) {w₀ : M_mod}
    (hw₀ : IsUnit (fw w₀)) :
    let LW_s := Submodule.comap fw (Ideal.span {π₁ ^ n_exp})
    let P_smul : Submodule R₁ M_mod := π₁ ^ n_exp • (⊤ : Submodule R₁ M_mod)
    Nat.card (↥LW_s ⧸ P_smul.comap LW_s.subtype) =
      (Nat.card (IsLocalRing.ResidueField R₁)) ^ (n_exp * (d - 1)) := by
  intro LW_s P_smul
  obtain ⟨u_vw, hu_vw⟩ := hw₀
  let K₀_sub : Submodule R₁ M_mod := LinearMap.ker fw
  let prK : M_mod →ₗ[R₁] K₀_sub :=
    { toFun := fun x ↦ ⟨x - (fw x * ↑u_vw⁻¹) • w₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
          show ↑u_vw⁻¹ * fw w₀ = (1 : R₁) by rw [← hu_vw, Units.inv_mul], mul_one, sub_self]⟩
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add, add_mul, add_smul]
        abel)
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul, map_smul, smul_eq_mul, mul_assoc,
          mul_smul, smul_sub]) }
  let eSplit : M_mod ≃ₗ[R₁] K₀_sub × R₁ :=
    { toFun := fun x ↦ (prK x, fw x * ↑u_vw⁻¹)
      invFun := fun p ↦ p.1.1 + p.2 • w₀
      map_add' := fun x₁ x₂ ↦ Prod.ext (prK.map_add x₁ x₂)
        (by dsimp only [Prod.snd_add]
            rw [map_add, add_mul])
      map_smul' := fun c x ↦ Prod.ext (prK.map_smul c x) (by
        dsimp only [RingHom.id_apply, Prod.smul_snd]
        rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
      left_inv := fun x ↦ by
        change (x - _) + _ = x
        abel
      right_inv := fun ⟨⟨u, hu⟩, r⟩ ↦ Prod.ext (Subtype.ext <| by
        change (u + r • w₀) - (fw (u + r • w₀) * ↑u_vw⁻¹) • w₀ = u
        rw [map_add, LinearMap.mem_ker.mp hu, zero_add, map_smul, smul_eq_mul, mul_assoc,
          show fw w₀ * ↑u_vw⁻¹ = (1 : R₁) by rw [← hu_vw, Units.mul_inv], mul_one,
          add_sub_cancel_right]) (by
        dsimp only
        rw [map_add, LinearMap.mem_ker.mp hu, zero_add, map_smul, smul_eq_mul,
          mul_assoc, show fw w₀ * ↑u_vw⁻¹ = (1 : R₁) by rw [← hu_vw, Units.mul_inv], mul_one]) }
  let I_s : Ideal R₁ := Ideal.span {π₁ ^ n_exp}
  let K_smul : Submodule R₁ K₀_sub := π₁ ^ n_exp • (⊤ : Submodule R₁ K₀_sub)
  let toProdQ : M_mod →ₗ[R₁] (K₀_sub ⧸ K_smul) × (R₁ ⧸ I_s) :=
    LinearMap.prod (K_smul.mkQ.comp prK)
      (I_s.mkQ.comp (LinearMap.snd R₁ K₀_sub R₁ ∘ₗ eSplit.toLinearMap))
  have htoProdQ_surj : Function.Surjective toProdQ := fun ⟨qk, qr⟩ ↦ by
    obtain ⟨uk, rfl⟩ := Submodule.Quotient.mk_surjective _ qk
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective qr
    refine ⟨eSplit.symm (uk, r₀), Prod.ext ?_ ?_⟩
    · change K_smul.mkQ (eSplit (eSplit.symm (uk, r₀))).1 = _
      rw [eSplit.apply_symm_apply]
      rfl
    · change I_s.mkQ (eSplit (eSplit.symm (uk, r₀))).2 = _
      rw [eSplit.apply_symm_apply]
      rfl
  have htoProdQ_ker : LinearMap.ker toProdQ = P_smul := by
    ext x
    rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    change Submodule.Quotient.mk (p := K_smul) (prK x) = 0 ∧
      Ideal.Quotient.mk I_s (fw x * ↑u_vw⁻¹) = 0 ↔ x ∈ P_smul
    rw [Submodule.Quotient.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun ⟨hk, hr⟩ ↦ ?_, fun hxP ↦ ?_⟩
    · obtain ⟨uk, _, huk⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hk
      obtain ⟨cr, hcr⟩ := Ideal.mem_span_singleton.mp hr
      have hx_eq : x = (π₁ ^ n_exp) • (uk.1 + cr • w₀) := by
        calc x = eSplit.symm (eSplit x) := (eSplit.symm_apply_apply x).symm
          _ = (prK x).1 + (fw x * ↑u_vw⁻¹) • w₀ := rfl
          _ = ((π₁ ^ n_exp) • uk).1 + (π₁ ^ n_exp * cr) • w₀ := by rw [huk, hcr]
          _ = (π₁ ^ n_exp) • (uk.1 + cr • w₀) := by
            rw [Submodule.coe_smul, mul_smul, smul_add]
      exact hx_eq ▸ Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    · obtain ⟨m₀, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxP
      refine ⟨?_, Ideal.mem_span_singleton.mpr ⟨fw m₀ * ↑u_vw⁻¹, ?_⟩⟩
      · rw [map_smul]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
      · rw [map_smul, smul_eq_mul, mul_assoc]
  have hK₀_le : K₀_sub ≤ LW_s := fun u hu ↦ by
    change fw u ∈ I_s
    rw [LinearMap.mem_ker.mp hu]
    exact Ideal.zero_mem _
  let kToQL : K₀_sub →ₗ[R₁] ↥LW_s ⧸ P_smul.comap LW_s.subtype :=
    (Submodule.mkQ (P_smul.comap LW_s.subtype)).comp (Submodule.inclusion hK₀_le)
  have hkToQL_surj : Function.Surjective kToQL := fun q ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨prK x, (Submodule.Quotient.eq _).mpr ?_⟩
    change (prK x).1 - x ∈ P_smul
    have hdiff : (prK x).1 - x = (π₁ ^ n_exp) • (-(cx * ↑u_vw⁻¹) • w₀) := by
      change (x - (fw x * ↑u_vw⁻¹) • w₀) - x = _
      rw [hcx, mul_assoc, mul_smul, neg_smul, smul_neg]
      abel
    rw [hdiff]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hkToQL_ker : LinearMap.ker kToQL = K_smul := by
    ext u
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := P_smul.comap LW_s.subtype) _ = 0 ↔ u ∈ K_smul
    rw [Submodule.Quotient.mk_eq_zero]
    change u.1 ∈ P_smul ↔ u ∈ K_smul
    refine ⟨fun huP ↦ ?_, fun huK ↦ ?_⟩
    · obtain ⟨m₀, _, hm₀⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp huP
      have hu_pr : u = (π₁ ^ n_exp) • prK m₀ := by
        rw [← prK.map_smul, hm₀]
        apply Subtype.ext
        symm
        change u.1 - (fw u.1 * ↑u_vw⁻¹) • w₀ = u.1
        rw [LinearMap.mem_ker.mp u.2, zero_mul, zero_smul, sub_zero]
      exact hu_pr ▸ Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    · obtain ⟨uk, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp huK
      exact Submodule.smul_mem_pointwise_smul uk.1 _ _ Submodule.mem_top
  let cardK := Nat.card (IsLocalRing.ResidueField R₁)
  have hcard_M_smul : Nat.card (M_mod ⧸ P_smul) = cardK ^ (n_exp * d) := by
    rw [natCard_quotient_smul_free bM hπ₁_ne n_exp, ← hmax, Fintype.card_fin]
    rfl
  have hcard_Is : Nat.card (R₁ ⧸ I_s) = cardK ^ n_exp := by
    rw [natCard_quotient_span_pow_eq hπ₁_ne n_exp, ← hmax]
    rfl
  have hcard_prod : Nat.card (M_mod ⧸ P_smul) =
      Nat.card (↥LW_s ⧸ P_smul.comap LW_s.subtype) * Nat.card (R₁ ⧸ I_s) := by
    have eqv1 := (Submodule.quotEquivOfEq _ _ htoProdQ_ker.symm).trans
      (toProdQ.quotKerEquivOfSurjective htoProdQ_surj)
    have eqv2 := (Submodule.quotEquivOfEq _ _ hkToQL_ker.symm).trans
      (kToQL.quotKerEquivOfSurjective hkToQL_surj)
    rw [Nat.card_congr eqv1.toEquiv, Nat.card_prod, Nat.card_congr eqv2.toEquiv]
  rw [hcard_M_smul, hcard_Is] at hcard_prod
  have hpow_split : cardK ^ (n_exp * d) = cardK ^ (n_exp * (d - 1)) * cardK ^ n_exp := by
    rw [← pow_add]
    congr 1
    calc n_exp * d = n_exp * ((d - 1) + 1) := by rw [Nat.sub_add_cancel hd1]
      _ = n_exp * (d - 1) + n_exp := by ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Nat.card_pos _) (hcard_prod.symm.trans hpow_split)

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertLatticeProjection
