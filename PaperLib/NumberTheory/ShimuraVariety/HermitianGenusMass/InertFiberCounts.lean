/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertLatticeProjection

import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Exact Even- and Odd-Valuation Inert DVR Fiber Cardinalities

Let $(R_0, K_0)$ be a discrete valuation ring in characteristic zero with uniformizer $\pi_0$
($2 \in R_0^\times$), and let $(R_1, K_1)$ be an unramified quadratic discrete valuation ring
extension with Galois involution $\sigma$ ($\sigma_{R_1}(\pi_0) = \pi_0$) inducing a quadratic
involution on the finite residue field $k_1 = R_1 / (\pi_0)$. Building on
`InertLatticeProjection`, following R. Jacobowitz (*Amer. J. Math.* **84** (1962), 441–465),
G. Shimura (*Euler Products and Eisenstein Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan,
J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this
module proves under standard Lean axioms (`0` megatheorems):

1. **Exact even- and odd-valuation inert DVR fiber cardinalities**:
   `natCard_inertDVRFiber_even` and `natCard_inertDVRFiber_odd`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Finset UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing GenusInvariance
  AdicHermitianGenus HermitianWittHasse
  LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts InertLatticeProjection
open scoped Matrix Pointwise AdicLatticeGluing GenusInvariance AdicHermitianGenus
  HermitianWittHasse LevelGenusMass QuasiSelfDual QuasiDualGenus LocalFiberCounts
  InertLatticeProjection

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertFiberCounts
/-! ### 1. Inert DVR Valuation Stratum Cardinalities -/

section InertFiberCardinalities

/-- Valuation stratum of `inertDVRFiber` at projection ideal `Ideal.span {π₁ ^ (k - r)}`. -/
@[expose]
def inertStratumSet {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
    {σ : K₁ ≃ₐ[K₀] K₁} [CommRing R₁] [Algebra R₁ K₁]
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁) (hv₀ : H₁.form v₀ v₀ ≠ 0) (π₁ : R₁) (k r : ℕ)
    (NW : Submodule R₁ (orthComplement H₁ v₀)) : Set (Submodule R₁ V₁) :=
  {Λ ∈ inertDVRFiber H₁ v₀ hv₀ π₁ k NW |
    ({r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀} : Set R₁) =
      Ideal.span {π₁ ^ (k - r)}}

/-- Membership in `inertStratumSet` unfolded to fiber membership and projection ideal span. -/
theorem mem_inertStratumSet_iff {K₀ K₁ R₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
    {σ : K₁ ≃ₐ[K₀] K₁} [CommRing R₁] [Algebra R₁ K₁]
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁) (hv₀ : H₁.form v₀ v₀ ≠ 0) (π₁ : R₁) (k r : ℕ)
    (NW : Submodule R₁ (orthComplement H₁ v₀)) (Λ : Submodule R₁ V₁) :
    Λ ∈ inertStratumSet H₁ v₀ hv₀ π₁ k r NW ↔
      Λ ∈ inertDVRFiber H₁ v₀ hv₀ π₁ k NW ∧
        ({r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀} : Set R₁) =
          Ideal.span {π₁ ^ (k - r)} :=
  Iff.rfl

private def inertPrW_ifc (R₁ : Type*) {K₀ K₁ V₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
    {σ : K₁ ≃ₐ[K₀] K₁} [CommRing R₁] [Algebra R₁ K₁]
    [AddCommGroup V₁] [Module K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) (v₀ : V₁)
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

variable {K₀ K₁ R₀ R₁ : Type*} [Field K₀] [Field K₁] [Algebra K₀ K₁]
  [CommRing R₀] [IsDomain R₀] [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]
  [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁]
  [Algebra R₀ R₁] [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁]
  {σ : K₁ ≃ₐ[K₀] K₁} {σR₁ : R₁ →+* R₁}

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
private theorem mem_inertStratumSet_of_decomp {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) {k r : ℕ}
    (hr_lo : (k + 1) / 2 ≤ r) (hr_hi : r ≤ k)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ k * algebraMap R₀ R₁ u_t))
    {LW NW : Submodule R₁ (orthComplement H₁ v₀)} (hLW_full : IsFullLocal K₁ LW)
    {y₀ : orthComplement H₁ v₀}
    (hDW_eq : inertDual (orthComplementSpace H₁ v₀ hv₀) LW = LW ⊔ Submodule.span R₁ {y₀})
    (hNW_eq : NW = LW ⊔ Submodule.span R₁ {((algebraMap R₀ R₁ π₀) ^ (r - k / 2)) • y₀})
    {b₀ : R₁} (hy₀_norm : (orthComplementSpace H₁ v₀ hv₀).form y₀ y₀ =
      algebraMap R₁ K₁ b₀ - ((algebraMap R₁ K₁ (algebraMap R₀ R₁ π₀)) ^ (2 * r - k))⁻¹ *
        algebraMap R₁ K₁ (algebraMap R₀ R₁ u_t)) :
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
    let z₀ : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1
    let Λ : Submodule R₁ V₁ := LW.map ιW ⊔ Submodule.span R₁ {z₀}
    Λ ∈ inertStratumSet H₁ v₀ hv₀ π₁ k r NW ∧ Λ.comap ιW = LW := by
  intro π₁ ιW z₀ Λ
  let a_t : R₁ := algebraMap R₀ R₁ u_t
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  have hσa_t : σR₁ a_t = a_t := conj_algebraMap_base hσ_compat u_t
  obtain ⟨ua, hua⟩ : IsUnit a_t := hu_t.map (algebraMap R₀ R₁)
  have hz₀_v₀ : H₁.form z₀ v₀ = algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t) := by
    dsimp only [z₀]
    rw [map_add, LinearMap.add_apply, H₁.form_smul_left,
      mem_orthComplement_iff.mp y₀.2, add_zero, hv₀_form,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
      map_mul, map_pow, map_mul, map_pow, show (algebraMap R₁ K₁ π₁) ^ k =
        (algebraMap R₁ K₁ π₁) ^ r * (algebraMap R₁ K₁ π₁) ^ (k - r) by
        rw [← pow_add, Nat.add_sub_of_le hr_hi]]
    field_simp [pow_ne_zero r hπ₁K_ne]
  have hz₀_self : H₁.form z₀ z₀ = algebraMap R₁ K₁ b₀ := by
    dsimp only [z₀]
    rw [map_add H₁.form, LinearMap.add_apply, map_add (H₁.form _), map_add (H₁.form y₀.1),
      H₁.form_smul_left, H₁.form_smul_right, H₁.form_smul_right, H₁.form_smul_left,
      mem_orthComplement_iff.mp y₀.2, H₁.symm y₀.1 v₀, mem_orthComplement_iff.mp y₀.2,
      map_zero, mul_zero, mul_zero, add_zero, zero_add, hv₀_form,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
      show σ (((algebraMap R₁ K₁ π₁) ^ r)⁻¹) = ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ by
        rw [map_inv₀, map_pow, hσ_compat, hσπ], map_mul, map_pow,
      ← orthComplementSpace_form_apply H₁ v₀ hv₀ y₀ y₀, hy₀_norm,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl]
    have hpow : (algebraMap R₁ K₁ π₁) ^ k =
        (algebraMap R₁ K₁ π₁) ^ r * (algebraMap R₁ K₁ π₁) ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le hr_hi]
    have hpow2 : (algebraMap R₁ K₁ π₁) ^ r =
        (algebraMap R₁ K₁ π₁) ^ (k - r) * (algebraMap R₁ K₁ π₁) ^ (2 * r - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, hpow2]
    field_simp [pow_ne_zero (k - r) hπ₁K_ne, pow_ne_zero (2 * r - k) hπ₁K_ne]
    ring
  have hcomap : Λ.comap ιW = LW := le_antisymm (fun u hu ↦ by
      obtain ⟨v₁, hv₁, v₂, hv₂, huv⟩ := Submodule.mem_sup.mp hu
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
      have hf := congrArg (fun x ↦ H₁.form x v₀) huv
      rw [show H₁.form (ιW u) v₀ = 0 from mem_orthComplement_iff.mp u.2, map_add,
        LinearMap.add_apply, show H₁.form (ιW w) v₀ = 0 from mem_orthComplement_iff.mp w.2,
        zero_add, ← algebraMap_smul K₁ c, H₁.form_smul_left, hz₀_v₀, ← map_mul] at hf
      have hc0 : c = 0 := (mul_eq_zero.mp ((map_eq_zero_iff _ hinj₁).mp hf)).resolve_right
        (mul_ne_zero (pow_ne_zero _ hπ₁.ne_zero) (hu_t.map (algebraMap R₀ R₁)).ne_zero)
      rw [hc0, zero_smul, add_zero] at huv
      exact Subtype.ext huv.symm ▸ hw)
    (fun w hw ↦ Submodule.mem_sup_left ⟨w, hw, rfl⟩)
  have hy₀_mul_LW : (π₁ ^ (2 * r - k)) • y₀ ∈ LW := by
    rw [← (inertDual_full_and_bidual hσ_compat HW₁ hLW_full).2, hDW_eq, inertDual_sup]
    refine ⟨(inertDual HW₁ LW).smul_mem _
      (hDW_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)), fun y hy ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← algebraMap_smul K₁ (π₁ ^ (2 * r - k)), ← algebraMap_smul K₁ c, HW₁.form_smul_left,
      HW₁.form_smul_right, hσ_compat, map_pow, hy₀_norm,
      show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl]
    refine ⟨σR₁ c * (π₁ ^ (2 * r - k) * b₀ - a_t), ?_⟩
    rw [map_mul, map_sub, map_mul, map_pow]
    field_simp [pow_ne_zero (2 * r - k) hπ₁K_ne]
  have hv₀_div_Λ : ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀ ∈ Λ := by
    have heq : ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀ =
        (π₁ ^ (2 * r - k)) • z₀ - ιW ((π₁ ^ (2 * r - k)) • y₀) := by
      dsimp only [z₀]
      rw [smul_add, ← algebraMap_smul K₁ (π₁ ^ (2 * r - k)) (_ • v₀), smul_smul,
        map_pow]
      have hsc : (algebraMap R₁ K₁ π₁) ^ (2 * r - k) * ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ =
          ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ := by
        rw [show (algebraMap R₁ K₁ π₁) ^ r =
          (algebraMap R₁ K₁ π₁) ^ (2 * r - k) * (algebraMap R₁ K₁ π₁) ^ (k - r) by
          rw [← pow_add]
          congr 1
          omega]
        field_simp [pow_ne_zero (2 * r - k) hπ₁K_ne, pow_ne_zero (k - r) hπ₁K_ne]
      rw [hsc]
      change _ = _ + (π₁ ^ (2 * r - k)) • y₀.1 - (π₁ ^ (2 * r - k)) • y₀.1
      abel
    rw [heq]
    exact Λ.sub_mem (Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.subset_span rfl))) (Submodule.mem_sup_left ⟨_, hy₀_mul_LW, rfl⟩)
  have hv₀_Λ : v₀ ∈ Λ := by
    have hv : (π₁ ^ (k - r)) • (((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀) = v₀ := by
      rw [← algebraMap_smul K₁ (π₁ ^ (k - r)), map_pow,
        smul_inv_smul₀ (pow_ne_zero (k - r) hπ₁K_ne)]
    exact hv ▸ Λ.smul_mem _ hv₀_div_Λ
  obtain ⟨bL, _, _⟩ := exists_finBasis_of_isFullLocal hLW_full
  let surjΛ : (Fin (Module.finrank K₁ (orthComplement H₁ v₀)) → R₁) × R₁ →ₗ[R₁] Λ :=
    { toFun := fun p ↦ ⟨ιW (bL.equivFun.symm p.1) + p.2 • z₀, Submodule.add_mem _
        (Submodule.mem_sup_left ⟨_, (bL.equivFun.symm p.1).2, rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ p.2 (Submodule.subset_span rfl)))⟩,
      map_add' := fun p₁ p₂ ↦ Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, add_smul]
        abel),
      map_smul' := fun c p ↦ Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, Submodule.coe_smul,
          smul_eq_mul, mul_smul, smul_add]) }
  have hΛ_full : IsFullLocal K₁ Λ := by
    refine ⟨?_, Module.Finite.of_surjective surjΛ fun ⟨x, hx⟩ ↦ ?_⟩
    · rw [Submodule.eq_top_iff']
      intro x
      have hx_sp : x = (H₁.form x v₀ / H₁.form v₀ v₀) • v₀ +
          (inertPrW_ifc R₁ H₁ v₀ hv₀ x).1 := by
            change x = _ + (x - _)
            abel
      have hw_sp : ∀ u ∈ Submodule.span K₁ (LW : Set (orthComplement H₁ v₀)),
          u.1 ∈ Submodule.span K₁ (Λ : Set V₁) := fun u hu ↦ by
        induction hu using Submodule.span_induction with
        | mem w hw => exact Submodule.subset_span (Submodule.mem_sup_left ⟨w, hw, rfl⟩)
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
        | smul a _ _ ih => exact Submodule.smul_mem _ a ih
      rw [hx_sp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hv₀_Λ))
        (hw_sp _ (hLW_full.1 ▸ Submodule.mem_top))
    · obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv₁
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
      refine ⟨(bL.equivFun ⟨w, hw⟩, c), Subtype.ext ?_⟩
      change ιW (bL.equivFun.symm (bL.equivFun ⟨w, hw⟩)).1 + c • z₀ = ιW w + c • z₀
      rw [bL.equivFun.symm_apply_apply]
  have hLW_int : LW ≤ inertDual HW₁ LW := le_sup_left.trans hDW_eq.symm.le
  have hy₀_DW : y₀ ∈ inertDual HW₁ LW :=
    hDW_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hΛ_int : Λ ≤ inertDual H₁ Λ := by
    rw [inertDual_sup]
    refine le_inf (sup_le ?_ ?_) (sup_le ?_ ?_)
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      change H₁.form w₁.1 w₂.1 ∈ _
      rw [← orthComplementSpace_form_apply H₁ v₀ hv₀ w₁ w₂]
      exact hLW_int hw₁ w₂ hw₂
    · rw [Submodule.span_singleton_le_iff_mem]
      rintro _ ⟨w, hw, rfl⟩
      change H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) w.1 ∈ _
      rw [map_add, LinearMap.add_apply, H₁.form_smul_left, H₁.symm w.1 v₀,
        mem_orthComplement_iff.mp w.2, map_zero, mul_zero, zero_add,
        ← orthComplementSpace_form_apply H₁ v₀ hv₀ y₀ w]
      exact hy₀_DW w hw
    · rintro _ ⟨w, hw, rfl⟩ _ hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change H₁.form w.1 (c • (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1)) ∈ _
      rw [← algebraMap_smul K₁ c, H₁.form_smul_right, map_add (H₁.form _), H₁.form_smul_right,
        mem_orthComplement_iff.mp w.2, mul_zero, zero_add,
        ← orthComplementSpace_form_apply H₁ v₀ hv₀ w y₀, HW₁.symm y₀ w]
      obtain ⟨r₀, hr₀⟩ := hy₀_DW w hw
      exact ⟨σR₁ c * σR₁ r₀, by rw [← hr₀, hσ_compat, hσ_compat, map_mul]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      intro _ hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [← algebraMap_smul K₁ c, H₁.form_smul_right, hz₀_self, hσ_compat, ← map_mul]
      exact ⟨_, rfl⟩
  have hΛ_sd : IsInertUnimodular H₁ Λ := ⟨hΛ_full, le_antisymm (fun x hx ↦ ?_) hΛ_int⟩
  · have hJ_Λ : ({r₀ : R₁ | ∃ x ∈ Λ, H₁.form x v₀ = algebraMap R₁ K₁ r₀} : Set R₁) =
        Ideal.span {π₁ ^ (k - r)} := by
      ext r₀
      constructor
      · rintro ⟨x, hx, hrx⟩
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hv₁
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
        rw [map_add, LinearMap.add_apply, show H₁.form (ιW w) v₀ = 0 from
          mem_orthComplement_iff.mp w.2, zero_add, ← algebraMap_smul K₁ c, H₁.form_smul_left,
          hz₀_v₀, ← map_mul] at hrx
        exact Ideal.mem_span_singleton.mpr ⟨c * a_t, by linear_combination hinj₁ hrx.symm⟩
      · intro hr₀
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr₀
        refine ⟨(c * ↑ua⁻¹) • z₀, Submodule.mem_sup_right (Submodule.smul_mem _ _
          (Submodule.subset_span rfl)), ?_⟩
        rw [← algebraMap_smul K₁, H₁.form_smul_left, hz₀_v₀, ← map_mul]
        congr 1
        calc c * ↑ua⁻¹ * (π₁ ^ (k - r) * a_t) = π₁ ^ (k - r) * c * (a_t * ↑ua⁻¹) := by ring
          _ = π₁ ^ (k - r) * c := by rw [← hua, Units.mul_inv, mul_one]
    obtain ⟨r', _, _, hJ_r', y₀', _, _, _, hDW_r', hproj_r', _⟩ :=
      inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ k hv₀_form hΛ_sd hv₀_Λ
    have hrr' : r' = r := by
      have hp := span_pow_eq_imp_eq hπ₁.ne_zero hπ₁.not_isUnit
        (SetLike.coe_injective (hJ_r'.symm.trans hJ_Λ))
      omega
    subst hrr'
    rw [show Λ.comap ((orthComplement H₁ v₀).subtype.restrictScalars R₁) = LW from hcomap]
      at hDW_r' hproj_r'
    have hproj_NW : inertOrthProj H₁ v₀ hv₀ π₁ k Λ = NW := by
      rw [show inertOrthProj H₁ v₀ hv₀ π₁ k Λ = _ from hproj_r', hNW_eq]
      have hy'_mem : y₀' ∈ LW ⊔ Submodule.span R₁ {y₀} :=
        hDW_eq ▸ hDW_r' ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hy_mem : y₀ ∈ LW ⊔ Submodule.span R₁ {y₀'} :=
        hDW_r' ▸ hDW_eq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · rw [Submodule.span_singleton_le_iff_mem]
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy'_mem
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
        rw [smul_add, smul_comm _ c₁]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (LW.smul_mem _ hu₁))
          (Submodule.mem_sup_right (Submodule.smul_mem _ c₁ (Submodule.subset_span rfl)))
      · rw [Submodule.span_singleton_le_iff_mem]
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy_mem
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
        rw [smul_add, smul_comm _ c₂]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (LW.smul_mem _ hu₁))
          (Submodule.mem_sup_right (Submodule.smul_mem _ c₂ (Submodule.subset_span rfl)))
    exact ⟨⟨⟨hΛ_sd, hv₀_Λ, hproj_NW⟩, hJ_Λ⟩, hcomap⟩
  · have hu_DW : inertPrW_ifc R₁ H₁ v₀ hv₀ x ∈ inertDual HW₁ LW := fun w hw ↦ by
      rw [orthComplementSpace_form_apply]
      have hsub : H₁.form (inertPrW_ifc R₁ H₁ v₀ hv₀ x).1 w.1 = H₁.form x (ιW w) := by
        change H₁.form (x - (H₁.form x v₀ / H₁.form v₀ v₀) • v₀) w.1 = H₁.form x w.1
        rw [map_sub, LinearMap.sub_apply, H₁.form_smul_left, H₁.symm w.1 v₀,
          mem_orthComplement_iff.mp w.2, map_zero, mul_zero, sub_zero]
      rw [hsub]
      exact hx (ιW w) (Submodule.mem_sup_left ⟨w, hw, rfl⟩)
    obtain ⟨w₁, hw₁, v₂, hv₂, hpr_x⟩ := Submodule.mem_sup.mp (hDW_eq ▸ hu_DW)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
    have hv₀_mem_Λ : ιW w₁ + c • z₀ ∈ Λ := Submodule.add_mem _
      (Submodule.mem_sup_left ⟨w₁, hw₁, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    let x' : V₁ := x - (ιW w₁ + c • z₀)
    have hx'_D : x' ∈ inertDual H₁ Λ := (inertDual H₁ Λ).sub_mem hx (hΛ_int hv₀_mem_Λ)
    have hx'_pr : inertPrW_ifc R₁ H₁ v₀ hv₀ x' = 0 := by
      rw [map_sub, map_add, (inertPrW_ifc R₁ H₁ v₀ hv₀).map_smul, ← hpr_x]
      have hw₁_pr : inertPrW_ifc R₁ H₁ v₀ hv₀ (ιW w₁) = w₁ := Subtype.ext <| by
        change w₁.1 - (H₁.form w₁.1 v₀ / H₁.form v₀ v₀) • v₀ = w₁.1
        rw [mem_orthComplement_iff.mp w₁.2, zero_div, zero_smul, sub_zero]
      have hz₀_pr : inertPrW_ifc R₁ H₁ v₀ hv₀ z₀ = y₀ := Subtype.ext <| by
        change (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) -
          (H₁.form (((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + y₀.1) v₀ / H₁.form v₀ v₀) • v₀ = y₀.1
        rw [map_add, LinearMap.add_apply, H₁.form_smul_left, mem_orthComplement_iff.mp y₀.2,
          add_zero, mul_div_cancel_right₀ _ hv₀]
        abel
      rw [hw₁_pr, hz₀_pr, sub_self]
    set β : K₁ := H₁.form x' v₀ / H₁.form v₀ v₀
    have hx'_eq : x' = β • v₀ := sub_eq_zero.mp (congrArg Subtype.val hx'_pr)
    obtain ⟨d₀, hd₀⟩ := hx'_D z₀ (Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hv₀z₀ : H₁.form v₀ z₀ = algebraMap R₁ K₁ (π₁ ^ (k - r) * a_t) := by
      rw [H₁.symm z₀ v₀, hz₀_v₀, hσ_compat, map_mul, map_pow, hσπ, hσa_t]
    rw [hx'_eq, H₁.form_smul_left, hv₀z₀] at hd₀
    have hβ_eq : β • v₀ = (d₀ * ↑ua⁻¹) • (((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ • v₀) := by
      have huaK : algebraMap R₁ K₁ a_t * algebraMap R₁ K₁ (↑ua⁻¹ : R₁) = 1 := by
        rw [← map_mul, ← hua, Units.mul_inv, map_one]
      rw [map_mul, map_pow] at hd₀
      have hβ_val : β = algebraMap R₁ K₁ (d₀ * ↑ua⁻¹) * ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ := by
        rw [map_mul]
        calc β = β * ((algebraMap R₁ K₁ π₁) ^ (k - r) *
              (algebraMap R₁ K₁ a_t * algebraMap R₁ K₁ (↑ua⁻¹ : R₁))) *
              ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ := by
              rw [huaK, mul_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπ₁K_ne), mul_one]
          _ = (β * ((algebraMap R₁ K₁ π₁) ^ (k - r) * algebraMap R₁ K₁ a_t)) *
              algebraMap R₁ K₁ (↑ua⁻¹ : R₁) * ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ := by ring
          _ = algebraMap R₁ K₁ d₀ * algebraMap R₁ K₁ (↑ua⁻¹ : R₁) *
              ((algebraMap R₁ K₁ π₁) ^ (k - r))⁻¹ := by rw [hd₀]
      rw [← algebraMap_smul K₁ (d₀ * ↑ua⁻¹), smul_smul, hβ_val]
    have hx'_Λ : x' ∈ Λ := hx'_eq ▸ hβ_eq ▸ Λ.smul_mem _ hv₀_div_Λ
    rw [show x = x' + (ιW w₁ + c • z₀) by dsimp only [x']
                                          abel]
    exact Λ.add_mem hx'_Λ hv₀_mem_Λ

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- Exact cardinality `1` of the base (`r = m`) inert valuation stratum at even norm exponent. -/
theorem natCard_inertStratum_even_base {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0) (m : ℕ)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m) * algebraMap R₀ R₁ u_t))
    {NW : Submodule R₁ (orthComplement H₁ v₀)}
    (hNW : IsInertUnimodular (orthComplementSpace H₁ v₀ hv₀) NW) :
    Finite (inertStratumSet H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m) m NW) ∧
      Nat.card (inertStratumSet H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m) m NW) = 1 := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  let e₀ : V₁ := ((algebraMap R₁ K₁ π₁) ^ m)⁻¹ • v₀
  let Λ₀ : Submodule R₁ V₁ := NW.map ιW ⊔ Submodule.span R₁ {e₀}
  have hmem₀_raw := (mem_inertStratumSet_of_decomp hσ_compat hπ₁ hu_t H₁ hv₀
    (k := 2 * m) (r := m) (by omega) (by omega) hv₀_form hNW.1 (y₀ := 0)
    (by rw [hNW.2, Submodule.span_zero_singleton, sup_bot_eq])
    (by rw [smul_zero, Submodule.span_zero_singleton, sup_bot_eq])
    (b₀ := algebraMap R₀ R₁ u_t) (by
      rw [HW₁.form_zero_left, show 2 * m - 2 * m = 0 by omega, pow_zero, inv_one, one_mul,
        sub_self])).1
  have hmem₀ : Λ₀ ∈ inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) m NW := by
    simpa only [ZeroMemClass.coe_zero, add_zero] using hmem₀_raw
  have huniq : ∀ y : inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) m NW, y = ⟨Λ₀, hmem₀⟩ := by
    rintro ⟨Λ, ⟨hΛ_sd, hv₀_Λ, hproj_Λ⟩, hJ_Λ⟩
    apply Subtype.ext
    change Λ = Λ₀
    obtain ⟨r, _, hr_hi, hJ_r, y₀, _, hΛ_eq, hLW_full, hDW_eq, hproj_r, _⟩ :=
      inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ (2 * m) hv₀_form hΛ_sd hv₀_Λ
    have hrm : m = r := by
      have hp := span_pow_eq_imp_eq hπ₁.ne_zero hπ₁.not_isUnit
        (SetLike.coe_injective (hJ_r.symm.trans hJ_Λ))
      omega
    subst hrm
    rw [show (2 * m) / 2 = m by omega, Nat.sub_self, pow_zero, one_smul] at hproj_r
    have hNW_eq_DW : NW = inertDual HW₁ (Λ.comap ιW) :=
      hproj_Λ.symm.trans (hproj_r.trans hDW_eq.symm)
    have hLW_eq_NW : Λ.comap ιW = NW := by
      rw [← (inertDual_full_and_bidual hσ_compat HW₁ hLW_full).2, ← hNW_eq_DW, hNW.2]
    have hy₀_NW : y₀ ∈ NW := by
      rw [hNW_eq_DW, hDW_eq]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hΛ_eq, hLW_eq_NW]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Λ₀.add_mem (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left ⟨y₀, hy₀_NW, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      have he₀_sub : e₀ = (e₀ + y₀.1) - ιW y₀ := by
        change e₀ = (e₀ + y₀.1) - y₀.1
        abel
      rw [he₀_sub]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
        (Submodule.mem_sup_left ⟨y₀, hy₀_NW, rfl⟩)
  let _ : Unique (inertStratumSet H₁ v₀ hv₀ π₁ (2 * m) m NW) := ⟨⟨⟨Λ₀, hmem₀⟩⟩, huniq⟩
  exact ⟨Finite.of_subsingleton, Nat.card_unique⟩

omit [Field K₀] [Field K₁] [Algebra K₀ K₁] [CommRing R₀] [IsDomain R₀]
  [IsDiscreteValuationRing R₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀] [IsDomain R₁]
  [IsDiscreteValuationRing R₁] [Algebra R₁ K₁] [IsFractionRing R₁ K₁] [Algebra R₀ R₁]
  [Algebra R₀ K₁] [IsScalarTower R₀ R₁ K₁] [IsScalarTower R₀ K₀ K₁] in
private def inertValBLinear (σR₁ : R₁ →+* R₁) {M_mod : Type*} [AddCommGroup M_mod] [Module R₁ M_mod]
    {d : ℕ} (bM : Module.Basis (Fin d) R₁ M_mod) (π₁ : R₁) (ε : ℕ) (w : M_mod) :
    M_mod →ₗ[R₁] R₁ where
  toFun x := ∑ i : Fin d, bM.repr x i * (if (i : ℕ) = 0 then 1 else π₁ ^ ε) * σR₁ (bM.repr w i)
  map_add' x₁ x₂ := by simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    dsimp only [RingHom.id_apply]
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
private theorem inertStratum_mkLat_props {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0)
    {d ε : ℕ} (hd1 : 1 ≤ d) (hε : ε ≤ 1) (m s : ℕ) (hs : s + 1 ≤ m + ε)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m + ε) * algebraMap R₀ R₁ u_t))
    {NW : Submodule R₁ (orthComplement H₁ v₀)} (hNW_full : IsFullLocal K₁ NW)
    (hNW_le_M : NW ≤ inertDual (orthComplementSpace H₁ v₀ hv₀) NW)
    (hπM_le_NW : (algebraMap R₀ R₁ π₀) ^ ε • inertDual (orthComplementSpace H₁ v₀ hv₀) NW ≤ NW)
    (bM : Module.Basis (Fin d) R₁ (inertDual (orthComplementSpace H₁ v₀ hv₀) NW))
    (hbM_form : ∀ i j : Fin d, (orthComplementSpace H₁ v₀ hv₀).form (bM i).1 (bM j).1 =
      if i = j then
        (if (i : ℕ) = 0 then ((algebraMap R₁ K₁ (algebraMap R₀ R₁ π₀)) ^ ε)⁻¹ else 1)
      else 0)
    (hbM_NW : ∀ i : Fin d, (i : ℕ) ≠ 0 → (bM i).1 ∈ NW) :
    let π₁ : R₁ := algebraMap R₀ R₁ π₀
    let a_t : R₁ := algebraMap R₀ R₁ u_t
    let M : Submodule R₁ (orthComplement H₁ v₀) := inertDual (orthComplementSpace H₁ v₀ hv₀) NW
    let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
    let fw : M → M →ₗ[R₁] R₁ := inertValBLinear σR₁ bM π₁ ε
    let LW_sub : M → Submodule R₁ M := fun w ↦ Submodule.comap (fw w) (Ideal.span {π₁ ^ (s + 1)})
    let LW : M → Submodule R₁ (orthComplement H₁ v₀) := fun w ↦ (LW_sub w).map M.subtype
    let y₀ : M → orthComplement H₁ v₀ := fun w ↦ ((algebraMap R₁ K₁ π₁) ^ (s + 1 - ε))⁻¹ • w.1
    let mkLat : M → Submodule R₁ V₁ := fun w ↦
      (LW w).map ιW ⊔ Submodule.span R₁ {((algebraMap R₁ K₁ π₁) ^ (m + s + 1))⁻¹ • v₀ + (y₀ w).1}
    (∀ x y : M, (algebraMap R₁ K₁ π₁) ^ ε * (orthComplementSpace H₁ v₀ hv₀).form x.1 y.1 =
      algebraMap R₁ K₁ (fw y x)) ∧
    (∀ x y : M, σR₁ (fw y x) = fw x y) ∧
    (∀ w : M, a_t + fw w w ∈ Ideal.span {π₁ ^ (2 * (s + 1) - ε)} →
      IsUnit (fw w w) ∧ LW w ≤ NW ∧
        mkLat w ∈ inertStratumSet H₁ v₀ hv₀ π₁ (2 * m + ε) (m + s + 1) NW ∧
        (mkLat w).comap ιW = LW w) ∧
    (∀ w₁ w₂ : M,
      a_t + fw w₁ w₁ ∈ Ideal.span {π₁ ^ (2 * (s + 1) - ε)} →
      a_t + fw w₂ w₂ ∈ Ideal.span {π₁ ^ (2 * (s + 1) - ε)} →
      (mkLat w₁ = mkLat w₂ ↔ w₁ - w₂ ∈ (π₁ ^ (s + 1 - ε)) • LW_sub w₂)) := by
  intro π₁ a_t M ιW fw LW_sub LW y₀ mkLat
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
  set k : ℕ := 2 * m + ε
  set r : ℕ := m + s + 1
  set N_mod : ℕ := 2 * (s + 1) - ε
  have hN_pos : 1 ≤ N_mod := by omega
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  have hmax : IsLocalRing.maximalIdeal R₁ = Ideal.span {π₁} := hπ₁.maximalIdeal_eq
  obtain ⟨ua, hua⟩ : IsUnit a_t := hu_t.map (algebraMap R₀ R₁)
  obtain ⟨hM_full, hM_dual⟩ := inertDual_full_and_bidual hσ_compat HW₁ hNW_full
  let valB : M → M → R₁ := fun x y ↦ fw y x
  have hvalB_K : ∀ x y : M,
      (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form x.1 y.1 = algebraMap R₁ K₁ (valB x y) := fun x y ↦ by
    have hx_eq : ∑ i : Fin d, (bM.repr x i • bM i).1 = x.1 := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (bM.sum_repr x)
    have hy_eq : ∑ j : Fin d, (bM.repr y j • bM j).1 = y.1 := by
      simpa only [Submodule.coe_sum] using congrArg Subtype.val (bM.sum_repr y)
    conv_lhs => rw [← hx_eq, ← hy_eq, map_sum HW₁.form, LinearMap.sum_apply, Finset.mul_sum]
    change _ = algebraMap R₁ K₁ (∑ i : Fin d, _)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum (HW₁.form _), Finset.mul_sum]
    have hinner : ∑ j : Fin d, (algebraMap R₁ K₁ π₁) ^ ε *
          HW₁.form (bM.repr x i • bM i).1 (bM.repr y j • bM j).1 =
        (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form (bM.repr x i • bM i).1 (bM.repr y i • bM i).1 :=
      Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [Submodule.coe_smul, Submodule.coe_smul, ← algebraMap_smul K₁ (bM.repr x i),
          ← algebraMap_smul K₁ (bM.repr y j), HW₁.form_smul_left, HW₁.form_smul_right,
          hbM_form i j, ite_eq_right hji.symm, mul_zero, mul_zero, mul_zero])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    rw [hinner, Submodule.coe_smul, Submodule.coe_smul, ← algebraMap_smul K₁ (bM.repr x i),
      ← algebraMap_smul K₁ (bM.repr y i), HW₁.form_smul_left, HW₁.form_smul_right, hσ_compat,
      hbM_form i i, ite_eq_left rfl, show algebraMap R₀ R₁ π₀ = π₁ from rfl, map_mul, map_mul]
    by_cases hi0 : (i : ℕ) = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0, map_one]
      field_simp [pow_ne_zero ε hπ₁K_ne]
    · rw [ite_eq_right hi0, ite_eq_right hi0, map_pow]
      ring
  have hvalB_symm : ∀ x y : M, σR₁ (valB x y) = valB y x := fun x y ↦ by
    change σR₁ (∑ i : Fin d, _) = ∑ i : Fin d, _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hGi : σR₁ (if (i : ℕ) = 0 then (1 : R₁) else π₁ ^ ε) =
        if (i : ℕ) = 0 then 1 else π₁ ^ ε := by
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left hi0, map_one]
      · rw [ite_eq_right hi0, map_pow, hσπ]
    rw [map_mul, map_mul, hGi, hσR_inv]
    ring
  have hres_π : IsLocalRing.residue R₁ π₁ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ Ideal.mem_span_singleton_self π₁)
  have hw_props : ∀ w : M, a_t + valB w w ∈ Ideal.span {π₁ ^ N_mod} →
      IsUnit (valB w w) ∧ LW w ≤ NW ∧ mkLat w ∈ inertStratumSet H₁ v₀ hv₀ π₁ k r NW ∧
        (mkLat w).comap ιW = LW w := fun w hw_congr ↦ by
    obtain ⟨b₀, hb₀⟩ := Ideal.mem_span_singleton.mp hw_congr
    have hw_unit : IsUnit (valB w w) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_mod ≠ 0)
      have hsum_res : IsLocalRing.residue R₁ a_t + IsLocalRing.residue R₁ (valB w w) = 0 := by
        rw [← map_add, hb₀, hN', pow_succ', map_mul, map_mul, hres_π, zero_mul, zero_mul]
      rw [eq_neg_of_add_eq_zero_right hsum_res, neg_ne_zero]
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ⟨ua, hua⟩
    obtain ⟨u_vw, hu_vw⟩ := id hw_unit
    have hLW_le_NW : LW w ≤ NW := by
      rintro _ ⟨x, hx, rfl⟩
      rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
      · have hM_le : M ≤ NW := by simpa only [pow_zero, one_smul] using hπM_le_NW
        exact hM_le x.2
      · obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton.mp hx
        have hres_xw : IsLocalRing.residue R₁ (valB x w) = 0 := by
          change IsLocalRing.residue R₁ (fw w x) = 0
          rw [hcx, pow_succ', map_mul, map_mul, hres_π, zero_mul, zero_mul]
        have hval_res : ∀ u : M, IsLocalRing.residue R₁ (valB u w) =
            IsLocalRing.residue R₁ (bM.repr u ⟨0, hd1⟩) *
              IsLocalRing.residue R₁ (σR₁ (bM.repr w ⟨0, hd1⟩)) := fun u ↦ by
          change IsLocalRing.residue R₁ (∑ i : Fin d, _) = _
          rw [map_sum, Finset.sum_eq_single ⟨0, hd1⟩]
          · rw [ite_eq_left rfl, mul_one, map_mul]
          · intro i _ hi_ne
            have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi_ne (Fin.ext h0)
            rw [ite_eq_right hi0, pow_one, map_mul, map_mul, hres_π, mul_zero, zero_mul]
          · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ _))
        have hw0_ne : IsLocalRing.residue R₁ (σR₁ (bM.repr w ⟨0, hd1⟩)) ≠ 0 := fun h0 ↦ by
          have := hval_res w
          rw [h0, mul_zero] at this
          exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hw_unit) this
        have hx0_res : IsLocalRing.residue R₁ (bM.repr x ⟨0, hd1⟩) = 0 :=
          (mul_eq_zero.mp ((hval_res x).symm.trans hres_xw)).resolve_right hw0_ne
        obtain ⟨c₀, hc₀⟩ := Ideal.mem_span_singleton.mp
          (hmax ▸ (IsLocalRing.residue_eq_zero_iff _).mp hx0_res)
        have hx_sum : ∑ i : Fin d, (bM.repr x i • bM i).1 = x.1 := by
          simpa only [Submodule.coe_sum] using congrArg Subtype.val (bM.sum_repr x)
        change x.1 ∈ NW
        rw [← hx_sum]
        refine NW.sum_mem fun i _ ↦ ?_
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = ⟨0, hd1⟩ := Fin.ext hi0
          rw [hi_eq, Submodule.coe_smul, hc₀, mul_comm, mul_smul]
          have hπM1 : π₁ • M ≤ NW := by simpa only [pow_one] using hπM_le_NW
          exact NW.smul_mem c₀ (hπM1 (Submodule.smul_mem_pointwise_smul
            (bM ⟨0, hd1⟩).1 π₁ M (bM ⟨0, hd1⟩).2))
        · rw [Submodule.coe_smul]
          exact NW.smul_mem _ (hbM_NW i hi0)
    have hsmul_M_LW : π₁ ^ (s + 1) • M ≤ LW w := by
      rintro _ ⟨m₀, hm₀, rfl⟩
      refine ⟨π₁ ^ (s + 1) • ⟨m₀, hm₀⟩, Ideal.mem_span_singleton.mpr ⟨fw w ⟨m₀, hm₀⟩, ?_⟩, rfl⟩
      rw [map_smul, smul_eq_mul]
    have hLW_full : IsFullLocal K₁ (LW w) :=
      isFullLocal_of_commensurable hM_full (pow_ne_zero (s + 1) hπ₁.ne_zero) one_ne_zero
        hsmul_M_LW (by rw [one_smul]
                       rintro _ ⟨x, _, rfl⟩
                       exact x.2)
    have hNW_w : NW = LW w ⊔ Submodule.span R₁ {((algebraMap R₀ R₁ π₀) ^ (r - k / 2)) • y₀ w} := by
      have hy_pow : ((algebraMap R₀ R₁ π₀) ^ (r - k / 2)) • y₀ w = (π₁ ^ ε) • w.1 := by
        dsimp only [y₀]
        rw [show algebraMap R₀ R₁ π₀ = π₁ from rfl,
          show r - k / 2 = (s + 1 - ε) + ε by omega, pow_add, mul_comm, mul_smul,
          ← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), map_pow,
          smul_inv_smul₀ (pow_ne_zero _ hπ₁K_ne)]
      rw [hy_pow]
      refine le_antisymm (fun u hu ↦ ?_) (sup_le hLW_le_NW
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (hπM_le_NW (Submodule.smul_mem_pointwise_smul w.1 (π₁ ^ ε) M w.2))))
      let uM : M := ⟨u, hNW_le_M hu⟩
      obtain ⟨r₀, hr₀⟩ := w.2 u hu
      have hfu : fw w uM = π₁ ^ ε * σR₁ r₀ := hinj₁ <| by
        change algebraMap R₁ K₁ (valB uM w) = _
        rw [← hvalB_K uM w, HW₁.symm w.1 u, ← hr₀, hσ_compat, map_mul, map_pow]
      let q₀ : R₁ := σR₁ r₀ * ↑u_vw⁻¹
      have hq_mul : q₀ * π₁ ^ ε * fw w w = π₁ ^ ε * σR₁ r₀ := by
        change σR₁ r₀ * ↑u_vw⁻¹ * π₁ ^ ε * valB w w = _
        calc σR₁ r₀ * ↑u_vw⁻¹ * π₁ ^ ε * valB w w
            = π₁ ^ ε * σR₁ r₀ * (valB w w * ↑u_vw⁻¹) := by ring
          _ = π₁ ^ ε * σR₁ r₀ := by rw [← hu_vw, Units.mul_inv, mul_one]
      have hu' : uM - (q₀ * π₁ ^ ε) • w ∈ LW_sub w := by
        rw [Submodule.mem_comap, map_sub, map_smul, smul_eq_mul, hfu, hq_mul, sub_self]
        exact Ideal.zero_mem _
      rw [show u = (uM - (q₀ * π₁ ^ ε) • w).1 + q₀ • ((π₁ ^ ε) • w.1) by
        change u = (u - (q₀ * π₁ ^ ε) • w.1) + q₀ • ((π₁ ^ ε) • w.1)
        rw [mul_smul]
        abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, hu', rfl⟩)
        (Submodule.mem_sup_right (Submodule.smul_mem _ q₀ (Submodule.subset_span rfl)))
    have hDW_w : inertDual HW₁ (LW w) = LW w ⊔ Submodule.span R₁ {y₀ w} := by
      refine le_antisymm (fun u hu ↦ ?_) (sup_le
        (fun u hu y hy ↦ hNW_le_M (hLW_le_NW hu) y (hLW_le_NW hy))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr fun y hy ↦ ?_))
      · have hsmul_u_NW : (π₁ ^ (s + 1)) • u ∈ NW := by
          rw [← hM_dual]
          intro m₀ hm₀
          rw [← algebraMap_smul K₁ (π₁ ^ (s + 1)) u, HW₁.form_smul_left,
            show algebraMap R₁ K₁ (π₁ ^ (s + 1)) * HW₁.form u m₀ =
              HW₁.form u ((π₁ ^ (s + 1)) • m₀) by
              rw [← algebraMap_smul K₁ (π₁ ^ (s + 1)) m₀, HW₁.form_smul_right, hσ_compat,
                map_pow σR₁, hσπ]]
          exact hu _ (hsmul_M_LW (Submodule.smul_mem_pointwise_smul m₀ (π₁ ^ (s + 1)) M hm₀))
        let mu : M := ⟨(π₁ ^ (s + 1)) • u, hNW_le_M hsmul_u_NW⟩
        let d₀ : R₁ := fw w mu * ↑u_vw⁻¹
        let m₀ : M := mu - d₀ • w
        have hm₀_fw : fw w m₀ = 0 := by
          change fw w (mu - d₀ • w) = 0
          rw [map_sub, map_smul, smul_eq_mul]
          dsimp only [d₀]
          rw [mul_assoc, show ↑u_vw⁻¹ * fw w w = (1 : R₁) by
            change ↑u_vw⁻¹ * valB w w = 1
            rw [← hu_vw, Units.inv_mul], mul_one, sub_self]
        have hm₀_orth : HW₁.form m₀.1 w.1 = 0 :=
          (mul_eq_zero.mp ((hvalB_K m₀ w).trans (by change algebraMap R₁ K₁ (fw w m₀) = 0
                                                    rw [hm₀_fw, map_zero]))).resolve_left
            (pow_ne_zero ε hπ₁K_ne)
        obtain ⟨ru, hru⟩ := hu ((π₁ ^ (s + 1)) • w.1)
          (hsmul_M_LW (Submodule.smul_mem_pointwise_smul w.1 (π₁ ^ (s + 1)) M w.2))
        have hd₀_dvd : π₁ ^ ε ∣ d₀ := by
          have hpair : HW₁.form u ((π₁ ^ (s + 1)) • w.1) = HW₁.form mu.1 w.1 := by
            change HW₁.form u ((π₁ ^ (s + 1)) • w.1) = HW₁.form ((π₁ ^ (s + 1)) • u) w.1
            rw [← algebraMap_smul K₁ (π₁ ^ (s + 1)) w.1, ← algebraMap_smul K₁ (π₁ ^ (s + 1)) u,
              HW₁.form_smul_right, HW₁.form_smul_left, hσ_compat, map_pow σR₁, hσπ]
          have hmu_eq : mu.1 = m₀.1 + d₀ • w.1 := by
            change mu.1 = (mu.1 - d₀ • w.1) + _
            abel
          rw [hpair, hmu_eq, map_add, LinearMap.add_apply, hm₀_orth, zero_add,
            ← algebraMap_smul K₁ d₀, HW₁.form_smul_left] at hru
          have hmul : algebraMap R₁ K₁ (π₁ ^ ε * ru) = algebraMap R₁ K₁ (d₀ * valB w w) := by
            rw [map_mul, map_pow, hru, mul_left_comm, hvalB_K w w, ← map_mul]
          have hmem : d₀ * valB w w ∈ Ideal.span {π₁ ^ ε} :=
            Ideal.mem_span_singleton.mpr ⟨ru, (hinj₁ hmul).symm⟩
          have hm' := Ideal.mul_mem_right (↑u_vw⁻¹ : R₁) _ hmem
          rw [mul_assoc, ← hu_vw, Units.mul_inv, mul_one] at hm'
          exact Ideal.mem_span_singleton.mp hm'
        obtain ⟨c, hc_d₀⟩ := hd₀_dvd
        have hy₀_DW : y₀ w ∈ inertDual HW₁ (LW w) := fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
          obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton.mp hx
          refine ⟨σR₁ cx, ?_⟩
          dsimp only [y₀]
          rw [HW₁.form_smul_left]
          change _ = _ * HW₁.form w.1 x.1
          rw [HW₁.symm x.1 w.1]
          have h1 := hvalB_K x w
          change (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form x.1 w.1 = algebraMap R₁ K₁ (fw w x) at h1
          rw [hcx, map_mul, map_pow] at h1
          have hx_form : HW₁.form x.1 w.1 = (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) *
              algebraMap R₁ K₁ cx := by
            have hpow_s : (algebraMap R₁ K₁ π₁) ^ (s + 1) =
                (algebraMap R₁ K₁ π₁) ^ ε * (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hpow_s, mul_assoc] at h1
            exact mul_left_cancel₀ (pow_ne_zero ε hπ₁K_ne) h1
          rw [hx_form, map_mul, map_pow, hσ_compat, hσπ, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hπ₁K_ne), one_mul, hσ_compat]
        let u_rem : orthComplement H₁ v₀ := u - c • y₀ w
        have hcy : (π₁ ^ (s + 1)) • (c • y₀ w) = d₀ • w.1 := by
          dsimp only [y₀]
          rw [smul_comm (π₁ ^ (s + 1)) c,
            show π₁ ^ (s + 1) = π₁ ^ ε * π₁ ^ (s + 1 - ε) by rw [← pow_add]
                                                             congr 1
                                                             omega,
            mul_smul, ← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), map_pow,
            smul_inv_smul₀ (pow_ne_zero _ hπ₁K_ne), ← mul_smul, mul_comm c, ← hc_d₀]
        have hrem_smul : (π₁ ^ (s + 1)) • u_rem = m₀.1 := by
          dsimp only [u_rem]
          rw [smul_sub, hcy]
          rfl
        have hrem_orth : HW₁.form u_rem w.1 = 0 := by
          have h1 : algebraMap R₁ K₁ (π₁ ^ (s + 1)) * HW₁.form u_rem w.1 = 0 := by
            rw [← HW₁.form_smul_left, algebraMap_smul, hrem_smul, hm₀_orth]
          exact (mul_eq_zero.mp h1).resolve_left (map_pow (algebraMap R₁ K₁) π₁ (s + 1) ▸
            pow_ne_zero (s + 1) hπ₁K_ne)
        have hrem_M : u_rem ∈ M := by
          have hNW_eq2 : NW = LW w ⊔ Submodule.span R₁ {(π₁ ^ ε) • w.1} := by
            have hy_pow : ((algebraMap R₀ R₁ π₀) ^ (r - k / 2)) • y₀ w = (π₁ ^ ε) • w.1 := by
              dsimp only [y₀]
              rw [show algebraMap R₀ R₁ π₀ = π₁ from rfl,
                show r - k / 2 = (s + 1 - ε) + ε by omega, pow_add, mul_comm, mul_smul,
                ← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), map_pow,
                smul_inv_smul₀ (pow_ne_zero _ hπ₁K_ne)]
            rwa [hy_pow] at hNW_w
          change u_rem ∈ inertDual HW₁ NW
          rw [hNW_eq2, inertDual_sup]
          refine ⟨(inertDual HW₁ (LW w)).sub_mem hu ((inertDual HW₁ (LW w)).smul_mem c hy₀_DW),
            fun y hy ↦ ?_⟩
          obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [← mul_smul, ← algebraMap_smul K₁, HW₁.form_smul_right, hrem_orth, mul_zero]
          exact ⟨0, map_zero _⟩
        have hrem_sub : (⟨u_rem, hrem_M⟩ : M) ∈ LW_sub w := by
          rw [Submodule.mem_comap]
          have h0 : fw w ⟨u_rem, hrem_M⟩ = 0 := hinj₁ (by
            rw [map_zero]
            change algebraMap R₁ K₁ (valB ⟨u_rem, hrem_M⟩ w) = 0
            rw [← hvalB_K ⟨u_rem, hrem_M⟩ w, hrem_orth, mul_zero])
          rw [h0]
          exact Ideal.zero_mem _
        have hrem_LW : u_rem ∈ LW w := Submodule.mem_map.mpr ⟨⟨u_rem, hrem_M⟩, hrem_sub, rfl⟩
        rw [show u = u_rem + c • y₀ w by dsimp only [u_rem]
                                         abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hrem_LW)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
      · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
        obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton.mp hx
        refine ⟨σR₁ cx, ?_⟩
        dsimp only [y₀]
        rw [HW₁.form_smul_left]
        change _ = _ * HW₁.form w.1 x.1
        rw [HW₁.symm x.1 w.1]
        have h1 := hvalB_K x w
        change (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form x.1 w.1 = algebraMap R₁ K₁ (fw w x) at h1
        rw [hcx, map_mul, map_pow, show (algebraMap R₁ K₁ π₁) ^ (s + 1) =
          (algebraMap R₁ K₁ π₁) ^ ε * (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) by
          rw [← pow_add]
          congr 1
          omega, mul_assoc] at h1
        have hx_form := mul_left_cancel₀ (pow_ne_zero ε hπ₁K_ne) h1
        rw [hx_form, map_mul, map_pow, hσ_compat, hσπ, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ hπ₁K_ne), one_mul, hσ_compat]
    have hy₀_norm : HW₁.form (y₀ w) (y₀ w) =
        algebraMap R₁ K₁ b₀ - ((algebraMap R₁ K₁ π₁) ^ (2 * r - k))⁻¹ * algebraMap R₁ K₁ a_t := by
      dsimp only [y₀]
      rw [HW₁.form_smul_left, HW₁.form_smul_right, map_inv₀, map_pow, hσ_compat, hσπ]
      have h1 : (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form w.1 w.1 =
          (algebraMap R₁ K₁ π₁) ^ N_mod * algebraMap R₁ K₁ b₀ - algebraMap R₁ K₁ a_t := by
        rw [hvalB_K w w, show valB w w = π₁ ^ N_mod * b₀ - a_t by linear_combination hb₀,
          map_sub, map_mul, map_pow]
      have hpow_N : (algebraMap R₁ K₁ π₁) ^ N_mod =
          (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) *
            ((algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) * (algebraMap R₁ K₁ π₁) ^ ε) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have h2rk : 2 * r - k = N_mod := by omega
      rw [h2rk]
      rw [hpow_N] at h1 ⊢
      set P1 := (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε)
      set P2 := (algebraMap R₁ K₁ π₁) ^ ε
      have hP1 : P1 ≠ 0 := pow_ne_zero _ hπ₁K_ne
      have hP2 : P2 ≠ 0 := pow_ne_zero _ hπ₁K_ne
      rw [show HW₁.form w.1 w.1 = P2⁻¹ * (P2 * HW₁.form w.1 w.1) by rw [inv_mul_cancel_left₀ hP2],
        h1]
      field_simp [hP1, hP2]
    exact ⟨hw_unit, hLW_le_NW, mem_inertStratumSet_of_decomp hσ_compat hπ₁ hu_t H₁ hv₀
      (by omega) (by omega) hv₀_form hLW_full hDW_w hNW_w hy₀_norm⟩
  have hmk_eq_iff : ∀ w₁ w₂ : M,
      a_t + valB w₁ w₁ ∈ Ideal.span {π₁ ^ N_mod} →
      a_t + valB w₂ w₂ ∈ Ideal.span {π₁ ^ N_mod} →
      (mkLat w₁ = mkLat w₂ ↔ w₁ - w₂ ∈ (π₁ ^ (s + 1 - ε)) • LW_sub w₂) :=
    fun w₁ w₂ _ hw₂ ↦ ⟨fun heq ↦ by
      let z₁ : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (y₀ w₁).1
      let z₂ : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (y₀ w₂).1
      have hz₁_mem : z₁ ∈ mkLat w₂ := heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hz₂_mem : z₂ ∈ mkLat w₂ := Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hdiff_mem : y₀ w₁ - y₀ w₂ ∈ LW w₂ := by
        rw [← (hw_props w₂ hw₂).2.2.2]
        change ιW (y₀ w₁ - y₀ w₂) ∈ mkLat w₂
        have hsub_z : ιW (y₀ w₁ - y₀ w₂) = z₁ - z₂ := by
          change (y₀ w₁).1 - (y₀ w₂).1 = (_ + (y₀ w₁).1) - (_ + (y₀ w₂).1)
          abel
        rw [hsub_z]
        exact (mkLat w₂).sub_mem hz₁_mem hz₂_mem
      obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.mp hdiff_mem
      have hu_val : u.1 = y₀ w₁ - y₀ w₂ := hu_eq
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨u, hu, Subtype.ext ?_⟩
      rw [Submodule.coe_smul, hu_val, Submodule.coe_sub]
      dsimp only [y₀]
      rw [← smul_sub, ← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), map_pow,
        smul_inv_smul₀ (pow_ne_zero _ hπ₁K_ne)],
    fun hmem ↦ by
      obtain ⟨u, hu, hwu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
      have hu_NW : u.1 ∈ NW := (hw_props w₂ hw₂).2.1 ⟨u, hu, rfl⟩
      have hLW_sub_eq : LW_sub w₁ = LW_sub w₂ := by
        ext x
        change valB x w₁ ∈ Ideal.span {π₁ ^ (s + 1)} ↔ valB x w₂ ∈ Ideal.span {π₁ ^ (s + 1)}
        obtain ⟨rxu, hrxu⟩ := x.2 u.1 hu_NW
        have hval_xu : valB x u = π₁ ^ ε * rxu := hinj₁ <| by
          rw [← hvalB_K x u, ← hrxu, map_mul, map_pow]
        have hw₁_eq : w₁ = w₂ + (π₁ ^ (s + 1 - ε)) • u := by
          rw [hwu]
          abel
        have hval_diff : valB x w₁ = valB x w₂ + π₁ ^ (s + 1) * rxu := by
          have h1 : valB w₁ x = valB w₂ x + π₁ ^ (s + 1 - ε) * valB u x := by
            change fw x w₁ = fw x w₂ + π₁ ^ (s + 1 - ε) * fw x u
            rw [hw₁_eq, map_add, map_smul, smul_eq_mul]
          have h2 := congrArg σR₁ h1
          rw [hvalB_symm w₁ x, map_add, map_mul, map_pow, hσπ, hvalB_symm w₂ x,
            hvalB_symm u x, hval_xu, ← mul_assoc, ← pow_add,
            show s + 1 - ε + ε = s + 1 by omega] at h2
          exact h2
        rw [hval_diff]
        exact (Ideal.span {π₁ ^ (s + 1)}).add_mem_iff_left
          (Ideal.mem_span_singleton.mpr ⟨rxu, rfl⟩)
      have hLW_eq : LW w₁ = LW w₂ := congrArg (Submodule.map M.subtype) hLW_sub_eq
      have hy_diff : y₀ w₁ = y₀ w₂ + u.1 := by
        have hw₁_val : w₁.1 = w₂.1 + (π₁ ^ (s + 1 - ε)) • u.1 := by
          have hv := congrArg Subtype.val hwu
          rw [Submodule.coe_smul, Submodule.coe_sub] at hv
          rw [hv]
          abel
        dsimp only [y₀]
        rw [hw₁_val, smul_add,
          ← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)) u.1, map_pow,
          inv_smul_smul₀ (pow_ne_zero _ hπ₁K_ne)]
      dsimp only [mkLat]
      rw [hLW_eq, hy_diff, Submodule.coe_add, ← add_assoc]
      refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩)
      · rw [Submodule.span_singleton_le_iff_mem]
        let z_rhs : V₁ := ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (y₀ w₂).1 + u.1.1
        have hsub : ((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (y₀ w₂).1 = z_rhs - ιW u.1 := by
          dsimp only [z_rhs]
          change _ = _ - u.1.1
          abel
        change _ ∈ _ ⊔ Submodule.span R₁ {z_rhs}
        rw [hsub]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
          (Submodule.mem_sup_left ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩)⟩
  exact ⟨hvalB_K, hvalB_symm, hw_props, hmk_eq_iff⟩

omit [IsDomain R₀] [IsDiscreteValuationRing R₀] [IsFractionRing R₀ K₀] in
/-- Exact cardinality of positive-depth (`s + 1 ≤ m + ε`) inert valuation strata. -/
theorem natCard_inertStratum_pos {V₁ : Type*} [AddCommGroup V₁] [Module K₁ V₁]
    [FiniteDimensional K₁ V₁] [Module R₁ V₁] [IsScalarTower R₁ K₁ V₁]
    (hσR_inv : Function.Involutive σR₁)
    (hσ_compat : ∀ r : R₁, σ (algebraMap R₁ K₁ r) = algebraMap R₁ K₁ (σR₁ r))
    {π₀ u_t : R₀} (hπ₁ : Irreducible (algebraMap R₀ R₁ π₀)) (hu_t : IsUnit u_t)
    (hσm : ∀ x ∈ IsLocalRing.maximalIdeal R₁, σR₁ x ∈ IsLocalRing.maximalIdeal R₁)
    [Finite (IsLocalRing.ResidueField R₁)]
    (hσ_res : FiniteField.IsQuadraticInvolution (inertResidueInvolution σR₁ hσm))
    (H₁ : CMHermitianSpace K₀ K₁ σ V₁) {v₀ : V₁} (hv₀ : H₁.form v₀ v₀ ≠ 0)
    {d ε : ℕ} (hd1 : 1 ≤ d) (hε : ε ≤ 1) (m s : ℕ) (hs : s + 1 ≤ m + ε)
    (hv₀_form : H₁.form v₀ v₀ =
      algebraMap R₁ K₁ ((algebraMap R₀ R₁ π₀) ^ (2 * m + ε) * algebraMap R₀ R₁ u_t))
    {NW : Submodule R₁ (orthComplement H₁ v₀)} (hNW_full : IsFullLocal K₁ NW)
    (hNW_le_M : NW ≤ inertDual (orthComplementSpace H₁ v₀ hv₀) NW)
    (hπM_le_NW : (algebraMap R₀ R₁ π₀) ^ ε • inertDual (orthComplementSpace H₁ v₀ hv₀) NW ≤ NW)
    (bM : Module.Basis (Fin d) R₁ (inertDual (orthComplementSpace H₁ v₀ hv₀) NW))
    (hbM_form : ∀ i j : Fin d, (orthComplementSpace H₁ v₀ hv₀).form (bM i).1 (bM j).1 =
      if i = j then
        (if (i : ℕ) = 0 then ((algebraMap R₁ K₁ (algebraMap R₀ R₁ π₀)) ^ ε)⁻¹ else 1)
      else 0)
    (hbM_NW : ∀ i : Fin d, (i : ℕ) ≠ 0 → (bM i).1 ∈ NW) :
    Finite (inertStratumSet H₁ v₀ hv₀ (algebraMap R₀ R₁ π₀) (2 * m + ε) (m + s + 1) NW) ∧
      (Nat.card (inertStratumSet H₁ v₀ hv₀
          (algebraMap R₀ R₁ π₀) (2 * m + ε) (m + s + 1) NW) : ℤ) =
        let q : ℤ := Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm)
        if ε = 0 then q ^ ((2 * s + 1) * d) * (q ^ d - (-1 : ℤ) ^ d)
        else (q + 1) * q ^ (2 * s * d) := by
  let π₁ : R₁ := algebraMap R₀ R₁ π₀
  let a_t : R₁ := algebraMap R₀ R₁ u_t
  let M : Submodule R₁ (orthComplement H₁ v₀) := inertDual (orthComplementSpace H₁ v₀ hv₀) NW
  let HW₁ := orthComplementSpace H₁ v₀ hv₀
  let ιW : orthComplement H₁ v₀ →ₗ[R₁] V₁ := (orthComplement H₁ v₀).subtype.restrictScalars R₁
  set k : ℕ := 2 * m + ε
  set r : ℕ := m + s + 1
  set N_mod : ℕ := 2 * (s + 1) - ε
  have hN_pos : 1 ≤ N_mod := by omega
  have hinj₁ : Function.Injective (algebraMap R₁ K₁) := FaithfulSMul.algebraMap_injective R₁ K₁
  have hπ₁K_ne : algebraMap R₁ K₁ π₁ ≠ 0 := (map_ne_zero_iff _ hinj₁).mpr hπ₁.ne_zero
  have hσπ : σR₁ π₁ = π₁ := conj_algebraMap_base hσ_compat π₀
  have hσa_t : σR₁ a_t = a_t := conj_algebraMap_base hσ_compat u_t
  have hmax : IsLocalRing.maximalIdeal R₁ = Ideal.span {π₁} := hπ₁.maximalIdeal_eq
  obtain ⟨ua, hua⟩ : IsUnit a_t := hu_t.map (algebraMap R₀ R₁)
  have hrepr_symm : ∀ (c : Fin d → R₁) (i : Fin d), bM.repr (bM.equivFun.symm c) i = c i :=
    fun c i ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  let fw : M → M →ₗ[R₁] R₁ := inertValBLinear σR₁ bM π₁ ε
  let valB : M → M → R₁ := fun x y ↦ fw y x
  let G : Matrix (Fin d) (Fin d) R₁ :=
    Matrix.diagonal fun i : Fin d ↦ if (i : ℕ) = 0 then 1 else π₁ ^ ε
  have hvalB_quad : ∀ w : M,
      valB w w = ∑ i : Fin d, ∑ j : Fin d, σR₁ (bM.repr w i) * G i j * bM.repr w j := fun w ↦ by
    change (∑ i : Fin d, _) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      dsimp only [G]
      rw [Matrix.diagonal_apply_ne _ hji.symm, mul_zero, zero_mul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    dsimp only [G]
    rw [Matrix.diagonal_apply_eq]
    ring
  let LW_sub : M → Submodule R₁ M := fun w ↦ Submodule.comap (fw w) (Ideal.span {π₁ ^ (s + 1)})
  let LW : M → Submodule R₁ (orthComplement H₁ v₀) := fun w ↦ (LW_sub w).map M.subtype
  let y₀ : M → orthComplement H₁ v₀ := fun w ↦ ((algebraMap R₁ K₁ π₁) ^ (s + 1 - ε))⁻¹ • w.1
  let mkLat : M → Submodule R₁ V₁ := fun w ↦
    (LW w).map ιW ⊔ Submodule.span R₁ {((algebraMap R₁ K₁ π₁) ^ r)⁻¹ • v₀ + (y₀ w).1}
  have hres_π : IsLocalRing.residue R₁ π₁ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hmax ▸ Ideal.mem_span_singleton_self π₁)
  obtain ⟨hvalB_K, hvalB_symm, hw_props, hmk_eq_iff⟩ := inertStratum_mkLat_props hσR_inv
    hσ_compat hπ₁ hu_t H₁ hv₀ hd1 hε m s hs hv₀_form hNW_full hNW_le_M hπM_le_NW bM hbM_form hbM_NW
  let I_N : Ideal R₁ := Ideal.span {π₁ ^ N_mod}
  let liftVec : (Fin d → R₁ ⧸ I_N) → M := fun qVec ↦
    bM.equivFun.symm (fun i ↦ Quotient.out (qVec i))
  have hlift_congr : ∀ qVec : HermitianModFiber σR₁ hσπ N_mod G a_t,
      a_t + valB (liftVec qVec.1) (liftVec qVec.1) ∈ I_N := fun qVec ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, hvalB_quad, map_sum]
    have hsum : (∑ i : Fin d, Ideal.Quotient.mk I_N
          (∑ j : Fin d, σR₁ (bM.repr (liftVec qVec.1) i) * G i j * bM.repr (liftVec qVec.1) j)) =
        ∑ i : Fin d, ∑ j : Fin d, inertModInvolution σR₁ hσπ N_mod (qVec.1 i) *
          Ideal.Quotient.mk I_N (G i j) * qVec.1 j := Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hri : Ideal.Quotient.mk I_N (bM.repr (liftVec qVec.1) i) = qVec.1 i := by
        dsimp only [liftVec]
        rw [hrepr_symm]
        exact Quotient.out_eq (qVec.1 i)
      have hrj : Ideal.Quotient.mk I_N (bM.repr (liftVec qVec.1) j) = qVec.1 j := by
        dsimp only [liftVec]
        rw [hrepr_symm]
        exact Quotient.out_eq (qVec.1 j)
      rw [map_mul, map_mul, ← inertModInvolution_mk σR₁ hσπ N_mod, hri, hrj]
    rw [hsum]
    exact mem_hermitianModFiber_iff.mp qVec.2
  let Ψ : HermitianModFiber σR₁ hσπ N_mod G a_t → inertStratumSet H₁ v₀ hv₀ π₁ k r NW :=
    fun qVec ↦ ⟨mkLat (liftVec qVec.1), (hw_props _ (hlift_congr qVec)).2.2.1⟩
  have hdiff_mod_mem : ∀ w₁ w₂ : M,
      (∀ i : Fin d, Ideal.Quotient.mk I_N (bM.repr w₁ i) = Ideal.Quotient.mk I_N (bM.repr w₂ i)) →
      w₁ - w₂ ∈ (π₁ ^ (s + 1 - ε)) • LW_sub w₂ := fun w₁ w₂ hmk ↦ by
    have hmem_i : ∀ i : Fin d, bM.repr (w₁ - w₂) i ∈ I_N := fun i ↦ by
      rw [map_sub, Finsupp.sub_apply]
      exact Ideal.Quotient.eq.mp (hmk i)
    choose c hc using fun i : Fin d ↦ Ideal.mem_span_singleton.mp (hmem_i i)
    let m₀ : M := bM.equivFun.symm c
    have hw_sub : w₁ - w₂ = (π₁ ^ (s + 1 - ε)) • ((π₁ ^ (s + 1)) • m₀) :=
      bM.repr.injective <| Finsupp.ext fun i ↦ by
        rw [hc i, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
          smul_eq_mul, show bM.repr m₀ i = c i from by
            dsimp only [m₀]
            rw [hrepr_symm],
          ← mul_assoc, ← pow_add, show s + 1 - ε + (s + 1) = N_mod by omega]
    rw [hw_sub]
    exact Submodule.smul_mem_pointwise_smul _ _ _
      (Ideal.mem_span_singleton.mpr ⟨fw w₂ m₀, by rw [map_smul, smul_eq_mul]⟩)
  have hΨ_surj : Function.Surjective Ψ := fun ⟨Λ, ⟨hΛ_sd, hv₀_Λ, hproj_Λ⟩, hJ_Λ⟩ ↦ by
    obtain ⟨r', _, _, hJ_r', y₀', _, hΛ_eq, hLW'_full, hDW_r', hproj_r', b₀', hy₀'_norm⟩ :=
      inertSelfDual_vec_decomp hσ_compat hπ₁ hu_t H₁ hv₀ k hv₀_form hΛ_sd hv₀_Λ
    have hrr' : r' = r := by
      have hp := span_pow_eq_imp_eq hπ₁.ne_zero hπ₁.not_isUnit
        (SetLike.coe_injective (hJ_r'.symm.trans hJ_Λ))
      omega
    subst hrr'
    set LW' := Λ.comap ιW
    have hNW_eq' : NW = LW' ⊔ Submodule.span R₁ {(π₁ ^ (s + 1)) • y₀'} := by
      rw [← hproj_Λ, hproj_r', show r - k / 2 = s + 1 by omega]
    let w_vec : orthComplement H₁ v₀ := (π₁ ^ (s + 1 - ε)) • y₀'
    have hw_vec_pair : HW₁.form w_vec ((π₁ ^ (s + 1)) • y₀') =
        algebraMap R₁ K₁ (π₁ ^ N_mod * b₀' - a_t) := by
      dsimp only [w_vec]
      rw [← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)),
        ← algebraMap_smul K₁ (π₁ ^ (s + 1)), HW₁.form_smul_left, HW₁.form_smul_right, hσ_compat,
        map_pow σR₁, hσπ, map_pow, map_pow, hy₀'_norm,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
        show 2 * r - k = N_mod by omega, map_sub, map_mul, map_pow]
      have hp : (algebraMap R₁ K₁ π₁) ^ (s + 1 - ε) * (algebraMap R₁ K₁ π₁) ^ (s + 1) =
          (algebraMap R₁ K₁ π₁) ^ N_mod := by
            rw [← pow_add]
            congr 1
            omega
      rw [← mul_assoc, hp]
      field_simp [pow_ne_zero N_mod hπ₁K_ne]
    have hw_vec_M : w_vec ∈ M := by
      change w_vec ∈ inertDual HW₁ NW
      rw [hNW_eq', inertDual_sup]
      refine ⟨(inertDual HW₁ LW').smul_mem _
        (hDW_r' ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)), fun y hy ↦ ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [← algebraMap_smul K₁ c, HW₁.form_smul_right, hw_vec_pair, hσ_compat, ← map_mul]
      exact ⟨_, rfl⟩
    let w' : M := ⟨w_vec, hw_vec_M⟩
    have hw'_valB : valB w' w' = π₁ ^ N_mod * b₀' - a_t := hinj₁ <| by
      rw [← hvalB_K w' w']
      change (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form w_vec w_vec = _
      dsimp only [w_vec]
      rw [← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), HW₁.form_smul_left, HW₁.form_smul_right,
        hσ_compat, map_pow σR₁, hσπ, map_pow, hy₀'_norm,
        show algebraMap R₀ R₁ π₀ = π₁ from rfl, show algebraMap R₀ R₁ u_t = a_t from rfl,
        show 2 * r - k = N_mod by omega, map_sub, map_mul, map_pow]
      have hN_split : N_mod = ε + (s + 1 - ε) + (s + 1 - ε) := by omega
      rw [hN_split, pow_add, pow_add]
      field_simp [pow_ne_zero ε hπ₁K_ne, pow_ne_zero (s + 1 - ε) hπ₁K_ne]
    have hw'_congr : a_t + valB w' w' ∈ I_N :=
      Ideal.mem_span_singleton.mpr ⟨b₀', by linear_combination hw'_valB⟩
    let qVec : HermitianModFiber σR₁ hσπ N_mod G a_t :=
      ⟨fun i ↦ Ideal.Quotient.mk I_N (bM.repr w' i), by
        rw [mem_hermitianModFiber_iff]
        have hsum : (∑ i : Fin d, ∑ j : Fin d,
              inertModInvolution σR₁ hσπ N_mod (Ideal.Quotient.mk I_N (bM.repr w' i)) *
                Ideal.Quotient.mk I_N (G i j) * Ideal.Quotient.mk I_N (bM.repr w' j)) =
            Ideal.Quotient.mk I_N (valB w' w') := by
          rw [hvalB_quad, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inertModInvolution_mk, map_mul, map_mul]
        rw [hsum, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
        exact hw'_congr⟩
    have hmk_eq_w' : mkLat (liftVec qVec.1) = mkLat w' :=
      (hmk_eq_iff (liftVec qVec.1) w' (hlift_congr qVec) hw'_congr).mpr
        (hdiff_mod_mem (liftVec qVec.1) w' fun i ↦ by
          dsimp only [liftVec, qVec]
          rw [hrepr_symm]
          exact Quotient.out_eq _)
    have hLW_w' : LW w' = LW' := le_antisymm
      (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨cx, hcx⟩ := Ideal.mem_span_singleton.mp hx
        rw [← (inertDual_full_and_bidual hσ_compat HW₁ hLW'_full).2, hDW_r', inertDual_sup]
        refine ⟨fun u hu ↦ x.2 u (hNW_eq' ▸ Submodule.mem_sup_left hu), fun y hy ↦ ?_⟩
        obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have h1 := hvalB_K x w'
        change (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form x.1 ((π₁ ^ (s + 1 - ε)) • y₀') =
          algebraMap R₁ K₁ (fw w' x) at h1
        rw [← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), HW₁.form_smul_right, hσ_compat, map_pow σR₁,
          hσπ, map_pow, ← mul_assoc, ← pow_add, show ε + (s + 1 - ε) = s + 1 by omega,
          hcx, map_mul, map_pow] at h1
        have hxy₀ := mul_left_cancel₀ (pow_ne_zero (s + 1) hπ₁K_ne) h1
        rw [← algebraMap_smul K₁ cy, HW₁.form_smul_right]
        change σ (algebraMap R₁ K₁ cy) * HW₁.form x.1 y₀' ∈ _
        rw [hxy₀, hσ_compat, ← map_mul]
        exact ⟨_, rfl⟩)
      (fun u hu ↦ by
        have huM : u ∈ M := hNW_le_M (hNW_eq' ▸ Submodule.mem_sup_left hu)
        refine ⟨⟨u, huM⟩, ?_, rfl⟩
        obtain ⟨ru, hru⟩ := (hDW_r' ▸ Submodule.mem_sup_right (Submodule.subset_span rfl) :
          y₀' ∈ inertDual HW₁ LW') u hu
        have hfu : fw w' ⟨u, huM⟩ = π₁ ^ (s + 1) * σR₁ ru := hinj₁ <| by
          change algebraMap R₁ K₁ (valB ⟨u, huM⟩ w') = _
          rw [← hvalB_K ⟨u, huM⟩ w']
          change (algebraMap R₁ K₁ π₁) ^ ε * HW₁.form u ((π₁ ^ (s + 1 - ε)) • y₀') = _
          rw [← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)), HW₁.form_smul_right, hσ_compat,
            map_pow σR₁, hσπ, map_pow, HW₁.symm y₀' u, ← hru, hσ_compat, ← mul_assoc, ← pow_add,
            show ε + (s + 1 - ε) = s + 1 by omega, map_mul, map_pow]
        exact Ideal.mem_span_singleton.mpr ⟨σR₁ ru, hfu⟩)
    have hy₀_w' : y₀ w' = y₀' := by
      dsimp only [y₀, w', w_vec]
      rw [← algebraMap_smul K₁ (π₁ ^ (s + 1 - ε)) y₀', map_pow,
        inv_smul_smul₀ (pow_ne_zero _ hπ₁K_ne)]
    refine ⟨qVec, Subtype.ext ?_⟩
    change mkLat (liftVec qVec.1) = Λ
    rw [hmk_eq_w']
    dsimp only [mkLat]
    rw [hLW_w', hy₀_w', hΛ_eq]
  have : Finite (R₁ ⧸ IsLocalRing.maximalIdeal R₁) := ‹Finite (IsLocalRing.ResidueField R₁)›
  have : Finite (R₁ ⧸ I_N) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span_pow_eq hπ₁.ne_zero N_mod, ← hmax]
    exact pow_ne_zero _ Nat.card_pos.ne'
  have : Finite (HermitianModFiber σR₁ hσπ N_mod G a_t) := Subtype.finite
  have hFin_strat : Finite (inertStratumSet H₁ v₀ hv₀ π₁ k r NW) := Finite.of_surjective Ψ hΨ_surj
  refine ⟨hFin_strat, ?_⟩
  let qNat : ℕ := Matrix.fixedFieldCard (inertResidueInvolution σR₁ hσm)
  have hfib_const : ∀ y : inertStratumSet H₁ v₀ hv₀ π₁ k r NW,
      Nat.card {qVec : HermitianModFiber σR₁ hσπ N_mod G a_t // Ψ qVec = y} =
        qNat ^ (2 * (s + 1) * (d - 1)) := fun y ↦ by
    obtain ⟨q₀, hq₀⟩ := hΨ_surj y
    let w₀ : M := liftVec q₀.1
    have hw₀_congr : a_t + valB w₀ w₀ ∈ I_N := hlift_congr q₀
    have hw₀_unit : IsUnit (fw w₀ w₀) := (hw_props w₀ hw₀_congr).1
    let _ : AddCommGroup ↥(orthComplement H₁ v₀) := (orthComplement H₁ v₀).addCommGroup
    let _ : AddCommGroup ↥M := M.addCommGroup
    let _ : AddCommGroup ↥(LW_sub w₀) := (LW_sub w₀).addCommGroup
    let P_smul : Submodule R₁ M := π₁ ^ (s + 1) • (⊤ : Submodule R₁ M)
    let Q_L := ↥(LW_sub w₀) ⧸ P_smul.comap (LW_sub w₀).subtype
    have hu_congr : ∀ u : LW_sub w₀,
        a_t + valB (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) ∈ I_N :=
      fun u ↦ by
        obtain ⟨cu, hcu⟩ := Ideal.mem_span_singleton.mp u.2
        have hexp : valB (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) =
            valB w₀ w₀ + π₁ ^ (s + 1 - ε) * (valB u.1 w₀ + σR₁ (valB u.1 w₀)) +
              π₁ ^ (2 * (s + 1 - ε)) * valB u.1 u.1 := by
          let w_sum : M := w₀ + (π₁ ^ (s + 1 - ε)) • u.1
          have h1 : valB w_sum w_sum = valB w₀ w_sum + π₁ ^ (s + 1 - ε) * valB u.1 w_sum := by
            change fw w_sum (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) =
              fw w_sum w₀ + π₁ ^ (s + 1 - ε) * fw w_sum u.1
            rw [map_add, map_smul, smul_eq_mul]
          have h2 : ∀ z : M, valB z w_sum = valB z w₀ + π₁ ^ (s + 1 - ε) * valB z u.1 := fun z ↦ by
            have hlin : valB w_sum z = valB w₀ z + π₁ ^ (s + 1 - ε) * valB u.1 z := by
              change fw z (w₀ + (π₁ ^ (s + 1 - ε)) • u.1) = fw z w₀ + π₁ ^ (s + 1 - ε) * fw z u.1
              rw [map_add, map_smul, smul_eq_mul]
            have hσlin := congrArg σR₁ hlin
            rwa [hvalB_symm w_sum z, map_add, map_mul, map_pow, hσπ, hvalB_symm w₀ z,
              hvalB_symm u.1 z] at hσlin
          have hsymm_uw : valB w₀ u.1 = σR₁ (valB u.1 w₀) := (hvalB_symm u.1 w₀).symm
          rw [h1, h2 w₀, h2 u.1, hsymm_uw]
          ring
        have hmid_mem : π₁ ^ (s + 1 - ε) * (valB u.1 w₀ + σR₁ (valB u.1 w₀)) ∈ I_N := by
          change _ ∈ Ideal.span {π₁ ^ N_mod}
          have hval_u : valB u.1 w₀ = π₁ ^ (s + 1) * cu := hcu
          rw [hval_u, map_mul, map_pow, hσπ]
          exact Ideal.mem_span_singleton.mpr ⟨cu + σR₁ cu, by
            rw [show N_mod = (s + 1 - ε) + (s + 1) by omega, pow_add]
            ring⟩
        have hquad_mem : π₁ ^ (2 * (s + 1 - ε)) * valB u.1 u.1 ∈ I_N := by
          rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
          · exact Ideal.mem_span_singleton.mpr ⟨valB u.1 u.1, by simp [N_mod]⟩
          · have hu_NW : u.1.1 ∈ NW := (hw_props w₀ hw₀_congr).2.1 ⟨u.1, u.2, rfl⟩
            obtain ⟨ruu, hruu⟩ := u.1.2 u.1.1 hu_NW
            have hvuu : valB u.1 u.1 = π₁ * ruu := hinj₁ <| by
              rw [← hvalB_K u.1 u.1, pow_one, ← hruu, map_mul]
            exact Ideal.mem_span_singleton.mpr ⟨ruu, by
              rw [hvuu, show N_mod = 2 * (s + 1 - 1) + 1 by omega, pow_add, pow_one]
              ring⟩
        rw [hexp, show a_t + (valB w₀ w₀ + π₁ ^ (s + 1 - ε) * (valB u.1 w₀ + σR₁ (valB u.1 w₀)) +
              π₁ ^ (2 * (s + 1 - ε)) * valB u.1 u.1) =
            (a_t + valB w₀ w₀) + π₁ ^ (s + 1 - ε) * (valB u.1 w₀ + σR₁ (valB u.1 w₀)) +
              π₁ ^ (2 * (s + 1 - ε)) * valB u.1 u.1 by ring]
        exact I_N.add_mem (I_N.add_mem hw₀_congr hmid_mem) hquad_mem
    let rawToFib : LW_sub w₀ → {qVec : HermitianModFiber σR₁ hσπ N_mod G a_t // Ψ qVec = y} :=
      fun u ↦
        let w' := w₀ + (π₁ ^ (s + 1 - ε)) • u.1
        let q' : HermitianModFiber σR₁ hσπ N_mod G a_t :=
          ⟨fun i ↦ Ideal.Quotient.mk I_N (bM.repr w' i), by
            rw [mem_hermitianModFiber_iff]
            have hs1 : (∑ i : Fin d, ∑ j : Fin d,
                  inertModInvolution σR₁ hσπ N_mod (Ideal.Quotient.mk I_N (bM.repr w' i)) *
                    Ideal.Quotient.mk I_N (G i j) * Ideal.Quotient.mk I_N (bM.repr w' j)) =
                Ideal.Quotient.mk I_N (valB w' w') := by
              rw [hvalB_quad, map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inertModInvolution_mk, map_mul, map_mul]
            rw [hs1, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
            exact hu_congr u⟩
        ⟨q', by
          rw [← hq₀]
          apply Subtype.ext
          change mkLat (liftVec q'.1) = mkLat w₀
          have h1 : mkLat (liftVec q'.1) = mkLat w' :=
            (hmk_eq_iff _ w' (hlift_congr q') (hu_congr u)).mpr
              (hdiff_mod_mem _ w' fun i ↦ by
                dsimp only [liftVec, q']
                rw [hrepr_symm]
                exact Quotient.out_eq _)
          have h2 : mkLat w' = mkLat w₀ :=
            (hmk_eq_iff w' w₀ (hu_congr u) hw₀_congr).mpr
              ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨u.1, u.2, by dsimp [w']
                                                                                 abel⟩)
          exact h1.trans h2⟩
    let toFib : Q_L → {qVec : HermitianModFiber σR₁ hσπ N_mod G a_t // Ψ qVec = y} :=
      Quotient.lift rawToFib fun u₁ u₂ hrel ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
        have hmem_P : u₁.1 - u₂.1 ∈ P_smul := Submodule.mem_comap.mp
          ((Submodule.quotientRel_def (P_smul.comap (LW_sub w₀).subtype)).mp hrel)
        obtain ⟨m₀, _, hm₀⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem_P
        change Ideal.Quotient.mk I_N (bM.repr (w₀ + (π₁ ^ (s + 1 - ε)) • u₁.1) i) =
          Ideal.Quotient.mk I_N (bM.repr (w₀ + (π₁ ^ (s + 1 - ε)) • u₂.1) i)
        refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨bM.repr m₀ i, ?_⟩)
        have hsub_u : (w₀ + (π₁ ^ (s + 1 - ε)) • u₁.1) - (w₀ + (π₁ ^ (s + 1 - ε)) • u₂.1) =
            (π₁ ^ (s + 1 - ε)) • (u₁.1 - u₂.1) := by
          calc (w₀ + (π₁ ^ (s + 1 - ε)) • u₁.1) - (w₀ + (π₁ ^ (s + 1 - ε)) • u₂.1)
              = (π₁ ^ (s + 1 - ε)) • u₁.1 - (π₁ ^ (s + 1 - ε)) • u₂.1 := by abel
            _ = (π₁ ^ (s + 1 - ε)) • (u₁.1 - u₂.1) := (smul_sub _ _ _).symm
        have hdiff_m : (w₀ + (π₁ ^ (s + 1 - ε)) • u₁.1) - (w₀ + (π₁ ^ (s + 1 - ε)) • u₂.1) =
            (π₁ ^ N_mod) • m₀ := by
          rw [hsub_u, ← hm₀, smul_smul, ← pow_add, show s + 1 - ε + (s + 1) = N_mod by omega]
        have hr := congrArg (fun z ↦ bM.repr z i) hdiff_m
        rw [_root_.map_sub bM.repr, bM.repr.map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
          smul_eq_mul] at hr
        exact hr
    have htoFib_bij : Function.Bijective toFib := ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        rw [Submodule.Quotient.eq]
        change u₁.1 - u₂.1 ∈ P_smul
        have hvec := fun i ↦ Ideal.Quotient.eq.mp
          (congrFun (congrArg (fun z ↦ z.1.1) hq) i)
        have hdvd_i : ∀ i : Fin d, ∃ c : R₁, bM.repr (u₁.1 - u₂.1) i = π₁ ^ (s + 1) * c :=
          fun i ↦ by
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hvec i)
            refine ⟨c, mul_left_cancel₀ (pow_ne_zero (s + 1 - ε) hπ₁.ne_zero) ?_⟩
            have hlhs : π₁ ^ (s + 1 - ε) * bM.repr (u₁.1 - u₂.1) i =
                bM.repr (w₀ + (π₁ ^ (s + 1 - ε)) • u₁.1) i -
                  bM.repr (w₀ + (π₁ ^ (s + 1 - ε)) • u₂.1) i := by
              rw [_root_.map_sub bM.repr, _root_.map_add bM.repr, _root_.map_add bM.repr,
                bM.repr.map_smul, bM.repr.map_smul, Finsupp.add_apply, Finsupp.add_apply,
                Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
              ring
            rw [hlhs, hc, show N_mod = (s + 1 - ε) + (s + 1) by omega, pow_add, mul_assoc]
        choose c hc using hdvd_i
        refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨bM.equivFun.symm c, Submodule.mem_top, bM.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
        rw [bM.repr.map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr_symm, hc i],
      fun ⟨qVec, hqVec⟩ ↦ by
        have hmk : mkLat (liftVec qVec.1) = mkLat w₀ := congrArg Subtype.val (hqVec.trans hq₀.symm)
        obtain ⟨u, hu, hwu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
          ((hmk_eq_iff _ w₀ (hlift_congr qVec) hw₀_congr).mp hmk)
        refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, Subtype.ext (Subtype.ext (funext fun i ↦ ?_))⟩
        change Ideal.Quotient.mk I_N (bM.repr (w₀ + (π₁ ^ (s + 1 - ε)) • u) i) = qVec.1 i
        rw [hwu, add_sub_cancel]
        dsimp only [liftVec]
        rw [hrepr_symm]
        exact Quotient.out_eq (qVec.1 i)⟩
    rw [← Nat.card_congr (Equiv.ofBijective toFib htoFib_bij),
      natCard_orthHyperplaneQuot hd1 bM hπ₁.ne_zero hmax (s + 1) (fw w₀) hw₀_unit,
      hσ_res.natCard_eq_natCard_eqLocusField_sq, ← pow_mul]
    congr 1
    ring
  let _ : Fintype (inertStratumSet H₁ v₀ hv₀ π₁ k r NW) := Fintype.ofFinite _
  have : ∀ y, Finite {qVec : HermitianModFiber σR₁ hσπ N_mod G a_t // Ψ qVec = y} :=
    fun _ ↦ Subtype.finite
  have htotal_eq : Nat.card (HermitianModFiber σR₁ hσπ N_mod G a_t) =
      Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ k r NW) * qNat ^ (2 * (s + 1) * (d - 1)) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv Ψ), Nat.card_sigma]
    simp_rw [hfib_const, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      smul_eq_mul]
  have hG_herm : ∀ i j : Fin d, G j i = σR₁ (G i j) := fun i j ↦ by
    dsimp only [G]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      by_cases hi0 : (i : ℕ) = 0
      · rw [ite_eq_left hi0, map_one]
      · rw [ite_eq_right hi0, map_pow, hσπ]
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij, map_zero]
  have ha_t_res_ne : IsLocalRing.residue R₁ a_t ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr ⟨ua, hua⟩
  have hmod_card := natCard_hermitianModFiber σR₁ hσR_inv hπ₁.ne_zero hmax hσπ hσm hσ_res
    hd1 G hG_herm hσa_t ha_t_res_ne hN_pos
  let σbar := inertResidueInvolution σR₁ hσm
  let neg_a_fix : σbar.eqLocusField (RingHom.id (IsLocalRing.ResidueField R₁)) :=
    ⟨-IsLocalRing.residue R₁ a_t, by
      rw [RingHom.mem_eqLocusField, RingHom.id_apply, map_neg, inertResidueInvolution_residue,
        hσa_t]⟩
  have hneg_a_ne : neg_a_fix ≠ 0 := fun h0 ↦
    ha_t_res_ne (neg_eq_zero.mp (congrArg Subtype.val h0))
  have hGbar_eq : G.map (IsLocalRing.residue R₁) =
      Matrix.canonicalHermitianProj (IsLocalRing.ResidueField R₁) d (if ε = 0 then d else 1) := by
    ext i j
    dsimp only [G, Matrix.map_apply]
    rw [Matrix.canonicalHermitianProj_def]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
      · simp [i.isLt]
      · by_cases hi0 : (i : ℕ) = 0
        · rw [ite_eq_left hi0, map_one, ite_eq_right one_ne_zero,
            ite_eq_left (by omega : (i : ℕ) < 1)]
        · rw [ite_eq_right hi0, pow_one, hres_π, ite_eq_right one_ne_zero,
            ite_eq_right (by omega : ¬ (i : ℕ) < 1)]
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
  have hGbar_herm : (G.map (IsLocalRing.residue R₁)).IsSigmaHermitian σbar := by
    rw [hGbar_eq]
    exact Matrix.isSigmaHermitian_canonicalHermitianProj _ _ _
  have hGbar_rank : (G.map (IsLocalRing.residue R₁)).rank = if ε = 0 then d else 1 := by
    rw [hGbar_eq]
    exact Matrix.rank_canonicalHermitianProj_of_le _ (by
      split_ifs
      all_goals omega)
  have hfc_int := Matrix.hermitianFiberCount_of_ne_zero_int hd1 hσ_res hGbar_herm hneg_a_ne
  have htotal_Z : (Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ k r NW) : ℤ) *
        (qNat : ℤ) ^ (2 * (s + 1) * (d - 1)) =
      (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1)) *
        ((qNat : ℤ) ^ (2 * d - (if ε = 0 then d else 1) - 1) *
          ((qNat : ℤ) ^ (if ε = 0 then d else 1) - (-1 : ℤ) ^ (if ε = 0 then d else 1))) := by
    have h1 : (Nat.card (HermitianModFiber σR₁ hσπ N_mod G a_t) : ℤ) =
        (Nat.card (inertStratumSet H₁ v₀ hv₀ π₁ k r NW) : ℤ) *
          (qNat : ℤ) ^ (2 * (s + 1) * (d - 1)) := by exact_mod_cast htotal_eq
    have h2 : (Nat.card (HermitianModFiber σR₁ hσπ N_mod G a_t) : ℤ) =
        (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1)) *
          (Matrix.hermitianFiberCount σbar (G.map (IsLocalRing.residue R₁))
            (neg_a_fix : IsLocalRing.ResidueField R₁) : ℤ) := by exact_mod_cast hmod_card
    rw [← h1, h2, hfc_int, hGbar_rank]
  have hqZ_ne : (qNat : ℤ) ^ (2 * (s + 1) * (d - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine mul_right_cancel₀ hqZ_ne (htotal_Z.trans ?_)
  rcases (by omega : ε = 0 ∨ ε = 1) with rfl | rfl
  · simp only [↓reduceIte]
    have hexp : (2 * d - 1) * (N_mod - 1) + (2 * d - d - 1) =
        (2 * s + 1) * d + 2 * (s + 1) * (d - 1) := by
      have hN0 : N_mod - 1 = 2 * s + 1 := by omega
      have hd0 : 2 * d - d - 1 = d - 1 := by omega
      rw [hN0, hd0]
      calc (2 * d - 1) * (2 * s + 1) + (d - 1)
          = (2 * (d - 1) + 1) * (2 * s + 1) + (d - 1) := by
            rw [show 2 * d - 1 = 2 * (d - 1) + 1 by omega]
        _ = (2 * s + 1) * ((d - 1) + 1) + 2 * (s + 1) * (d - 1) := by ring
        _ = (2 * s + 1) * d + 2 * (s + 1) * (d - 1) := by rw [Nat.sub_add_cancel hd1]
    calc (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1)) *
          ((qNat : ℤ) ^ (2 * d - d - 1) * ((qNat : ℤ) ^ d - (-1 : ℤ) ^ d))
        = (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1) + (2 * d - d - 1)) *
            ((qNat : ℤ) ^ d - (-1 : ℤ) ^ d) := by
              rw [pow_add]
              ring
      _ = (qNat : ℤ) ^ ((2 * s + 1) * d) * ((qNat : ℤ) ^ d - (-1 : ℤ) ^ d) *
            (qNat : ℤ) ^ (2 * (s + 1) * (d - 1)) := by
              rw [hexp, pow_add]
              ring
  · simp only [one_ne_zero, ↓reduceIte, pow_one, sub_neg_eq_add]
    have hexp : (2 * d - 1) * (N_mod - 1) + (2 * d - 1 - 1) =
        2 * s * d + 2 * (s + 1) * (d - 1) := by
      have hN1 : N_mod - 1 = 2 * s := by omega
      have hd2 : 2 * d - 1 - 1 = 2 * (d - 1) := by omega
      rw [hN1, hd2]
      calc (2 * d - 1) * (2 * s) + 2 * (d - 1)
          = (2 * (d - 1) + 1) * (2 * s) + 2 * (d - 1) := by
            rw [show 2 * d - 1 = 2 * (d - 1) + 1 by omega]
        _ = 2 * s * ((d - 1) + 1) + 2 * (s + 1) * (d - 1) := by ring
        _ = 2 * s * d + 2 * (s + 1) * (d - 1) := by rw [Nat.sub_add_cancel hd1]
    calc (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1)) *
          ((qNat : ℤ) ^ (2 * d - 1 - 1) * ((qNat : ℤ) + 1))
        = ((qNat : ℤ) + 1) * (qNat : ℤ) ^ ((2 * d - 1) * (N_mod - 1) + (2 * d - 1 - 1)) := by
            rw [pow_add]
            ring
      _ = ((qNat : ℤ) + 1) * (qNat : ℤ) ^ (2 * s * d) *
            (qNat : ℤ) ^ (2 * (s + 1) * (d - 1)) := by
              rw [hexp, pow_add]
              ring

end InertFiberCardinalities


end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.InertFiberCounts
