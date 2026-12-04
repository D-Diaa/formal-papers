/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.StructurePairs
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.WeilQuotient

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemDual
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Pontryagin Dual Annihilators and Structural-Pair Duality

This module develops Pontryagin dual annihilator duality for structural pairs `(k', Γ')` of a
Hausdorff locally compact abelian group `G`:
- `isOpen_dualAnnihilator_of_isCompact` and `isCompact_dualAnnihilator_of_isOpen`: openness of
  `k'⊥` for compact `k' ≤ G` and compactness of `Γ'⊥` for open `Γ' ≤ G`.
- `exists_pow_eq_circle` and `exists_monoidHom_circle_extend`: divisibility of `Circle` and Zorn
  extension of characters `H →* Circle` on abelian groups.
- `structuralPairAnnihilatorResHom` and `structuralPairDualQuotientEquiv`: the canonical
  topological group isomorphism `k'⊥ ⧸ Γ'⊥ ≃ₜ* PontryaginDual (Γ' ⧸ k')`.

## Source correspondence

- `\label{sec:sb-dual-annihilator}`: module overview.
- `\label{prop:sb-dual-annihilator-topology}`:
  `SchwartzBruhat.isOpen_dualAnnihilator_of_isCompact`,
  `SchwartzBruhat.isCompact_dualAnnihilator_of_isOpen`.
- `\label{lem:sb-circle-divisible}`: `SchwartzBruhat.exists_pow_eq_circle`.
- `\label{thm:sb-character-extension}`: `SchwartzBruhat.exists_monoidHom_circle_extend`.
- `\label{prop:sb-open-subgroup-separation}`:
  `SchwartzBruhat.exists_dualAnnihilator_ne_one_of_not_mem`.
- `\label{def:sb-structural-pair-res-hom}`: `SchwartzBruhat.structuralPairAnnihilatorResHom`,
  `SchwartzBruhat.structuralPairAnnihilatorResHom_apply_mk`.
- `\label{thm:sb-structural-pair-dual-quotient}`:
  `SchwartzBruhat.dualAnnihilator_openSubgroup_le_compactSubgroup`,
  `SchwartzBruhat.ker_structuralPairAnnihilatorResHom`,
  `SchwartzBruhat.surjective_structuralPairAnnihilatorResHom`,
  `SchwartzBruhat.continuous_structuralPairAnnihilatorResHom`,
  `SchwartzBruhat.isOpenMap_structuralPairAnnihilatorResHom`,
  `SchwartzBruhat.structuralPairDualQuotientEquiv`,
  `SchwartzBruhat.structuralPairDualQuotientEquiv_apply_mk`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace SchwartzBruhat

/-! ### 1. Openness and compactness of dual annihilators -/

section AnnihilatorTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The dual annihilator `K^⊥ ≤ PontryaginDual G` of a compact subgroup `K ≤ G` is open in the
compact-open topology. -/
theorem isOpen_dualAnnihilator_of_isCompact (K : Subgroup G)
    (hK : IsCompact (K : Set G)) :
    IsOpen (PontryaginDual.dualAnnihilator K : Set (PontryaginDual G)) := by
  let V : Set (PontryaginDual G) :=
    {χ | Set.MapsTo χ (K : Set G) (Circle.centeredArc (Real.pi / 2))}
  have hV_open : IsOpen V :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK
      (Circle.isOpen_centeredArc (Real.pi / 2)))
  have h1_V : (1 : PontryaginDual G) ∈ V := fun x _ ↦ by
    rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  have hV_sub : V ⊆ (PontryaginDual.dualAnnihilator K : Set (PontryaginDual G)) := by
    intro χ hχ
    rw [SetLike.mem_coe, PontryaginDual.mem_dualAnnihilator_iff]
    intro x hx
    refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
    rw [← map_pow]
    exact hχ (K.pow_mem hx n)
  exact Subgroup.isOpen_of_mem_nhds (PontryaginDual.dualAnnihilator K)
    (Filter.mem_of_superset (hV_open.mem_nhds h1_V) hV_sub)

/-- The dual annihilator `Γ^⊥ ≤ PontryaginDual G` of an open subgroup `Γ ≤ G` of a locally compact
abelian group is compact in the compact-open topology. -/
theorem isCompact_dualAnnihilator_of_isOpen [IsTopologicalGroup G] [LocallyCompactSpace G]
    (Γ : Subgroup G) (hΓ : IsOpen (Γ : Set G)) :
    IsCompact (PontryaginDual.dualAnnihilator Γ : Set (PontryaginDual G)) := by
  have _ : DiscreteTopology (G ⧸ Γ) := QuotientGroup.discreteTopology_iff.mpr hΓ
  have _ : CompactSpace (PontryaginDual (G ⧸ Γ)) := inferInstance
  have hrange : (PontryaginDual.dualAnnihilator Γ : Set (PontryaginDual G)) =
      Set.range (fun ψ : PontryaginDual (G ⧸ Γ) ↦ (quotientDualContinuousMulEquiv Γ ψ).1) := by
    ext χ
    refine ⟨fun hχ ↦ ⟨(quotientDualContinuousMulEquiv Γ).symm ⟨χ, hχ⟩, ?_⟩, ?_⟩
    · exact congrArg Subtype.val ((quotientDualContinuousMulEquiv Γ).apply_symm_apply ⟨χ, hχ⟩)
    · rintro ⟨ψ, rfl⟩
      exact (quotientDualContinuousMulEquiv Γ ψ).2
  rw [hrange]
  exact isCompact_range
    (continuous_subtype_val.comp (quotientDualContinuousMulEquiv Γ).continuous)

end AnnihilatorTopology

/-! ### 2. Divisibility of `Circle` and Zorn character extension -/

section CharacterExtension

/-- Every element of `Circle` admits an `n`-th root for `n ≠ 0`. -/
theorem exists_pow_eq_circle (z : Circle) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : Circle, w ^ n = z := by
  refine ⟨Circle.exp (Complex.arg (z : ℂ) / n), ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hnR, Circle.exp_arg]

private lemma circle_exp_zpow (θ : ℝ) (k : ℤ) :
    (Circle.exp θ) ^ k = Circle.exp ((k : ℝ) * θ) := by
  cases k with
  | ofNat n =>
    simp [Circle.exp_natCast_mul]
  | negSucc n =>
    rw [zpow_negSucc, ← Circle.exp_natCast_mul, ← Circle.exp_neg]
    push_cast
    ring_nf

private def adjoinZPowersSubgroup {G : Type*} [CommGroup G] (K : Subgroup G) (g : G) :
    Subgroup G where
  carrier := {x : G | ∃ (k : K) (n : ℤ), x = k.1 * g ^ n}
  one_mem' := ⟨1, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, n₁, rfl⟩ ⟨k₂, n₂, rfl⟩
    refine ⟨k₁ * k₂, n₁ + n₂, ?_⟩
    rw [Subgroup.coe_mul, zpow_add]
    ac_rfl
  inv_mem' := by
    rintro _ ⟨k, n, rfl⟩
    refine ⟨k⁻¹, -n, ?_⟩
    rw [mul_inv, Subgroup.coe_inv, zpow_neg, mul_comm]

private lemma le_adjoinZPowersSubgroup {G : Type*} [CommGroup G] (K : Subgroup G) (g : G) :
    K ≤ adjoinZPowersSubgroup K g := fun x hx ↦ ⟨⟨x, hx⟩, 0, by simp⟩

private lemma mem_adjoinZPowersSubgroup_self {G : Type*} [CommGroup G] (K : Subgroup G) (g : G) :
    g ∈ adjoinZPowersSubgroup K g := ⟨1, 1, by simp⟩

private lemma exists_extend_adjoinZPowers {G : Type*} [CommGroup G]
    (K : Subgroup G) (φ : K →* Circle) (g : G) :
    ∃ φ' : adjoinZPowersSubgroup K g →* Circle,
      ∀ k : K, φ' ⟨k.1, le_adjoinZPowersSubgroup K g k.2⟩ = φ k := by
  classical
  by_cases hpow : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ K
  · let d : ℕ := Nat.find hpow
    have hd_pos : 0 < d := (Nat.find_spec hpow).1
    have hd_mem : g ^ d ∈ K := (Nat.find_spec hpow).2
    obtain ⟨w, hw⟩ := exists_pow_eq_circle (φ ⟨g ^ d, hd_mem⟩) hd_pos.ne'
    have hwd : ∀ (k₁ k₂ : K) (n₁ n₂ : ℤ), k₁.1 * g ^ n₁ = k₂.1 * g ^ n₂ →
        φ k₁ * w ^ n₁ = φ k₂ * w ^ n₂ := by
      intro k₁ k₂ n₁ n₂ heq
      have hdiff : g ^ (n₁ - n₂) = (k₁⁻¹ * k₂).1 := by
        rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv, mul_comm k₁.1⁻¹ k₂.1]
        calc g ^ n₁ * (g ^ n₂)⁻¹ = (k₁.1 * g ^ n₁) * k₁.1⁻¹ * (g ^ n₂)⁻¹ := by
              rw [mul_comm k₁.1 (g ^ n₁), mul_assoc (g ^ n₁) k₁.1 k₁.1⁻¹, mul_inv_cancel, mul_one]
          _ = (k₂.1 * g ^ n₂) * k₁.1⁻¹ * (g ^ n₂)⁻¹ := by rw [heq]
          _ = k₂.1 * k₁.1⁻¹ := by
              rw [mul_assoc k₂.1 (g ^ n₂) k₁.1⁻¹, mul_comm (g ^ n₂) k₁.1⁻¹,
                ← mul_assoc k₂.1 k₁.1⁻¹ (g ^ n₂), mul_inv_cancel_right]
      have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      let q : ℤ := (n₁ - n₂) / (d : ℤ)
      let r : ℤ := (n₁ - n₂) % (d : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_ne
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd_pos)
      have hdiv_eq : (d : ℤ) * q + r = n₁ - n₂ := Int.mul_ediv_add_emod (n₁ - n₂) (d : ℤ)
      have hr_mem : g ^ r ∈ K := by
        have h1 : g ^ r = g ^ (n₁ - n₂) * (g ^ d) ^ (-q) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
          congr 1
          linarith
        rw [h1, hdiff]
        exact K.mul_mem (k₁⁻¹ * k₂).2 (K.zpow_mem hd_mem (-q))
      have hr0 : r = 0 := by
        by_contra hr_ne
        have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
        have hr_lt_d : r.natAbs < d := by omega
        have hr_nat_mem : g ^ r.natAbs ∈ K := by
          have : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
          rw [← zpow_natCast, this]
          exact hr_mem
        exact Nat.find_min hpow hr_lt_d ⟨hr_pos, hr_nat_mem⟩
      have hnq : n₁ - n₂ = (d : ℤ) * q := by linarith
      have hk_eq : k₁⁻¹ * k₂ = ⟨g ^ d, hd_mem⟩ ^ q := by
        apply Subtype.ext
        rw [← hdiff, hnq, Subgroup.coe_zpow, zpow_mul, zpow_natCast]
      have hφ_eq : (φ k₁)⁻¹ * φ k₂ = (w ^ d) ^ q := by
        rw [← map_inv, ← map_mul, hk_eq, map_zpow, hw]
      have hw_eq : w ^ n₁ * (w ^ n₂)⁻¹ = (w ^ d) ^ q := by
        rw [← zpow_sub, hnq, zpow_mul, zpow_natCast]
      calc φ k₁ * w ^ n₁ = φ k₁ * (w ^ n₂ * ((w ^ n₂)⁻¹ * w ^ n₁)) := by
            rw [← mul_assoc (w ^ n₂), mul_inv_cancel, one_mul]
        _ = φ k₁ * (w ^ n₂ * ((φ k₁)⁻¹ * φ k₂)) := by
            rw [mul_comm (w ^ n₂)⁻¹ (w ^ n₁), hw_eq, ← hφ_eq]
        _ = φ k₂ * w ^ n₂ := by
            rw [← mul_assoc (φ k₁) (w ^ n₂), mul_comm (φ k₁) (w ^ n₂),
              mul_assoc (w ^ n₂) (φ k₁), ← mul_assoc (φ k₁) (φ k₁)⁻¹, mul_inv_cancel, one_mul,
              mul_comm (w ^ n₂) (φ k₂)]
    let f : adjoinZPowersSubgroup K g → Circle := fun x ↦
      φ x.2.choose * w ^ x.2.choose_spec.choose
    have hf_spec : ∀ (x : adjoinZPowersSubgroup K g) (k : K) (n : ℤ),
        x.1 = k.1 * g ^ n → f x = φ k * w ^ n := fun x k n hkn ↦
      hwd _ k _ n (x.2.choose_spec.choose_spec.symm.trans hkn)
    refine ⟨
      { toFun := f
        map_one' := by
          rw [hf_spec 1 1 0 (by simp), map_one, zpow_zero, mul_one]
        map_mul' := fun x y ↦ by
          obtain ⟨kx, nx, hkx⟩ := x.2
          obtain ⟨ky, ny, hky⟩ := y.2
          have hxy : (x * y).1 = (kx * ky).1 * g ^ (nx + ny) := by
            change x.1 * y.1 = _
            rw [hkx, hky, Subgroup.coe_mul, zpow_add]
            ac_rfl
          rw [hf_spec (x * y) (kx * ky) (nx + ny) hxy, hf_spec x kx nx hkx,
            hf_spec y ky ny hky, map_mul, zpow_add]
          ac_rfl },
      fun k ↦ (hf_spec ⟨k.1, le_adjoinZPowersSubgroup K g k.2⟩ k 0 (by simp)).trans (by simp)⟩
  · push Not at hpow
    have huniq : ∀ (k₁ k₂ : K) (n₁ n₂ : ℤ), k₁.1 * g ^ n₁ = k₂.1 * g ^ n₂ →
        φ k₁ = φ k₂ := by
      intro k₁ k₂ n₁ n₂ heq
      have hdiff : g ^ (n₁ - n₂) = (k₁⁻¹ * k₂).1 := by
        rw [zpow_sub, Subgroup.coe_mul, Subgroup.coe_inv, mul_comm k₁.1⁻¹ k₂.1]
        calc g ^ n₁ * (g ^ n₂)⁻¹ = (k₁.1 * g ^ n₁) * k₁.1⁻¹ * (g ^ n₂)⁻¹ := by
              rw [mul_comm k₁.1 (g ^ n₁), mul_assoc (g ^ n₁) k₁.1 k₁.1⁻¹, mul_inv_cancel, mul_one]
          _ = (k₂.1 * g ^ n₂) * k₁.1⁻¹ * (g ^ n₂)⁻¹ := by rw [heq]
          _ = k₂.1 * k₁.1⁻¹ := by
              rw [mul_assoc k₂.1 (g ^ n₂) k₁.1⁻¹, mul_comm (g ^ n₂) k₁.1⁻¹,
                ← mul_assoc k₂.1 k₁.1⁻¹ (g ^ n₂), mul_inv_cancel_right]
      have hn0 : n₁ - n₂ = 0 := by
        by_contra hne
        have hpos : 0 < (n₁ - n₂).natAbs := Int.natAbs_pos.mpr hne
        have hmem_abs : g ^ (n₁ - n₂).natAbs ∈ K := by
          rcases Int.natAbs_eq (n₁ - n₂) with hpos_eq | hneg_eq
          · have : g ^ (n₁ - n₂) = g ^ (n₁ - n₂).natAbs := by
              conv_lhs => rw [hpos_eq, zpow_natCast]
            rw [← this, hdiff]
            exact (k₁⁻¹ * k₂).2
          · have : g ^ (n₁ - n₂) = (g ^ (n₁ - n₂).natAbs)⁻¹ := by
              conv_lhs => rw [hneg_eq, zpow_neg, zpow_natCast]
            have hinv : g ^ (n₁ - n₂).natAbs = (g ^ (n₁ - n₂))⁻¹ := by
              rw [this, inv_inv]
            rw [hinv, hdiff]
            exact K.inv_mem (k₁⁻¹ * k₂).2
        exact hpow (n₁ - n₂).natAbs hpos hmem_abs
      have hk12 : k₁ = k₂ := by
        have : (k₁⁻¹ * k₂).1 = 1 := by rw [← hdiff, hn0, zpow_zero]
        have hmul1 : k₁⁻¹ * k₂ = 1 := Subtype.ext this
        exact inv_mul_eq_one.mp hmul1
      rw [hk12]
    let f : adjoinZPowersSubgroup K g → Circle := fun x ↦ φ x.2.choose
    have hf_spec : ∀ (x : adjoinZPowersSubgroup K g) (k : K) (n : ℤ),
        x.1 = k.1 * g ^ n → f x = φ k := fun x k n hkn ↦
      huniq _ k _ n (x.2.choose_spec.choose_spec.symm.trans hkn)
    refine ⟨
      { toFun := f
        map_one' := by rw [hf_spec 1 1 0 (by simp), map_one]
        map_mul' := fun x y ↦ by
          obtain ⟨kx, nx, hkx⟩ := x.2
          obtain ⟨ky, ny, hky⟩ := y.2
          have hxy : (x * y).1 = (kx * ky).1 * g ^ (nx + ny) := by
            change x.1 * y.1 = _
            rw [hkx, hky, Subgroup.coe_mul, zpow_add]
            ac_rfl
          rw [hf_spec (x * y) (kx * ky) (nx + ny) hxy, hf_spec x kx nx hkx,
            hf_spec y ky ny hky, map_mul] },
      fun k ↦ hf_spec ⟨k.1, le_adjoinZPowersSubgroup K g k.2⟩ k 0 (by simp)⟩

private structure PartialChar {G : Type*} [CommGroup G] (H : Subgroup G) (χ₀ : H →* Circle) where
  sub : Subgroup G
  hom : sub →* Circle
  le_sub : H ≤ sub
  extends_hom : ∀ h : H, hom ⟨h.1, le_sub h.2⟩ = χ₀ h

private instance {G : Type*} [CommGroup G] (H : Subgroup G) (χ₀ : H →* Circle) :
    Preorder (PartialChar H χ₀) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ x : p.sub, q.hom ⟨x.1, h x.2⟩ = p.hom x
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun x ↦ (h₂.2 ⟨x.1, h₁.1 x.2⟩).trans (h₁.2 x)⟩

/-- **Baer / Zorn character extension**: every homomorphism `χ₀ : H →* Circle` from a subgroup
`H ≤ G` of a commutative group `G` extends to a homomorphism `χ : G →* Circle`. -/
theorem exists_monoidHom_circle_extend {G : Type*} [CommGroup G] (H : Subgroup G)
    (χ₀ : H →* Circle) :
    ∃ χ : G →* Circle, ∀ h : H, χ h.1 = χ₀ h := by
  classical
  let p₀ : PartialChar H χ₀ := ⟨H, χ₀, le_rfl, fun _ ↦ rfl⟩
  have _ : Nonempty (PartialChar H χ₀) := ⟨p₀⟩
  obtain ⟨m, hm_max⟩ := zorn_le_nonempty (α := PartialChar H χ₀)
    (fun c hchain ⟨p_base, hp_base⟩ ↦ by
      let K_sup : Subgroup G :=
        { carrier := ⋃ p ∈ c, (p.sub : Set G)
          one_mem' := Set.mem_iUnion.mpr
            ⟨p_base, Set.mem_iUnion.mpr ⟨hp_base, p_base.sub.one_mem⟩⟩
          mul_mem' := by
            rintro x y hx hy
            obtain ⟨p₁, hp₁, hxp₁⟩ := Set.mem_iUnion₂.mp hx
            obtain ⟨p₂, hp₂, hyp₂⟩ := Set.mem_iUnion₂.mp hy
            rcases hchain.total hp₁ hp₂ with h12 | h21
            · exact Set.mem_iUnion₂.mpr ⟨p₂, hp₂, p₂.sub.mul_mem (h12.1 hxp₁) hyp₂⟩
            · exact Set.mem_iUnion₂.mpr ⟨p₁, hp₁, p₁.sub.mul_mem hxp₁ (h21.1 hyp₂)⟩
          inv_mem' := by
            rintro x hx
            obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact Set.mem_iUnion₂.mpr ⟨p, hp, p.sub.inv_mem hxp⟩ }
      have hcompat : ∀ (p₁ : PartialChar H χ₀) (_ : p₁ ∈ c) (p₂ : PartialChar H χ₀)
          (_ : p₂ ∈ c) (x : G) (hx₁ : x ∈ p₁.sub) (hx₂ : x ∈ p₂.sub),
          p₁.hom ⟨x, hx₁⟩ = p₂.hom ⟨x, hx₂⟩ := by
        intro p₁ hp₁ p₂ hp₂ x hx₁ hx₂
        rcases hchain.total hp₁ hp₂ with h12 | h21
        · exact (h12.2 ⟨x, hx₁⟩).symm
        · exact h21.2 ⟨x, hx₂⟩
      let f_sup : K_sup → Circle := fun x ↦
        let p := (Set.mem_iUnion₂.mp x.2).choose
        let hx := (Set.mem_iUnion₂.mp x.2).choose_spec.choose_spec
        p.hom ⟨x.1, hx⟩
      have hf_spec : ∀ (p : PartialChar H χ₀) (hp : p ∈ c) (x : K_sup) (hx : x.1 ∈ p.sub),
          f_sup x = p.hom ⟨x.1, hx⟩ := fun p hp x hx ↦
        hcompat _ (Set.mem_iUnion₂.mp x.2).choose_spec.choose p hp x.1
          (Set.mem_iUnion₂.mp x.2).choose_spec.choose_spec hx
      let φ_sup : K_sup →* Circle :=
        { toFun := f_sup
          map_one' := by
            rw [hf_spec p_base hp_base 1 p_base.sub.one_mem]
            exact p_base.hom.map_one
          map_mul' := fun x y ↦ by
            obtain ⟨p₁, hp₁, hxp₁⟩ := Set.mem_iUnion₂.mp x.2
            obtain ⟨p₂, hp₂, hyp₂⟩ := Set.mem_iUnion₂.mp y.2
            rcases hchain.total hp₁ hp₂ with h12 | h21
            · rw [hf_spec p₂ hp₂ (x * y) (p₂.sub.mul_mem (h12.1 hxp₁) hyp₂),
                hf_spec p₂ hp₂ x (h12.1 hxp₁), hf_spec p₂ hp₂ y hyp₂]
              exact p₂.hom.map_mul ⟨x.1, h12.1 hxp₁⟩ ⟨y.1, hyp₂⟩
            · rw [hf_spec p₁ hp₁ (x * y) (p₁.sub.mul_mem hxp₁ (h21.1 hyp₂)),
                hf_spec p₁ hp₁ x hxp₁, hf_spec p₁ hp₁ y (h21.1 hyp₂)]
              exact p₁.hom.map_mul ⟨x.1, hxp₁⟩ ⟨y.1, h21.1 hyp₂⟩ }
      let ub : PartialChar H χ₀ :=
        ⟨K_sup, φ_sup, p_base.le_sub.trans fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p_base, hp_base, hx⟩,
          fun h ↦ (hf_spec p_base hp_base ⟨h.1, _⟩ (p_base.le_sub h.2)).trans
            (p_base.extends_hom h)⟩
      refine ⟨ub, fun p hp ↦ ⟨fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩, fun x ↦ ?_⟩⟩
      exact hf_spec p hp ⟨x.1, Set.mem_iUnion₂.mpr ⟨p, hp, x.2⟩⟩ x.2)
  have hm_top : m.sub = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    by_contra hg
    obtain ⟨φ', hφ'⟩ := exists_extend_adjoinZPowers m.sub m.hom g
    let m' : PartialChar H χ₀ :=
      ⟨adjoinZPowersSubgroup m.sub g, φ',
        m.le_sub.trans (le_adjoinZPowersSubgroup m.sub g),
        fun h ↦ (hφ' ⟨h.1, m.le_sub h.2⟩).trans (m.extends_hom h)⟩
    have hle : m ≤ m' := ⟨le_adjoinZPowersSubgroup m.sub g, hφ'⟩
    have hback := hm_max hle
    exact hg (hback.1 (mem_adjoinZPowersSubgroup_self m.sub g))
  refine ⟨
    { toFun := fun g ↦ m.hom ⟨g, hm_top ▸ trivial⟩
      map_one' := m.hom.map_one
      map_mul' := fun a b ↦ m.hom.map_mul ⟨a, hm_top ▸ trivial⟩ ⟨b, hm_top ▸ trivial⟩ },
    fun h ↦ m.extends_hom h⟩

end CharacterExtension

/-! ### 3. Structural-pair dual annihilator quotient isomorphism -/

section StructuralPairDuality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma continuous_of_restrict_open {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : G →* H) (Γ : Subgroup G) (hΓ : IsOpen (Γ : Set G))
    (hfΓ : Continuous (f.comp Γ.subtype)) : Continuous f :=
  continuous_of_continuousAt_one f <|
    (continuousOn_iff_continuous_domRestrict.mpr hfΓ).continuousAt (hΓ.mem_nhds Γ.one_mem)

omit [IsTopologicalGroup G] in
/-- For a structural pair `P = (k', Γ')`, `Γ'⊥ ≤ k'⊥`. -/
theorem dualAnnihilator_openSubgroup_le_compactSubgroup (P : LieStructuralPair G) :
    PontryaginDual.dualAnnihilator P.openSubgroup ≤
      PontryaginDual.dualAnnihilator P.compactSubgroup := fun _ hχ ↦
  PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦
    (PontryaginDual.mem_dualAnnihilator_iff.mp hχ) x (P.le hx)

/-- Canonical restriction-and-descent homomorphism `k'⊥ →* PontryaginDual (Γ' ⧸ k')` associated
with a structural pair `P = (k', Γ')`. -/
def structuralPairAnnihilatorResHom (P : LieStructuralPair G) :
    PontryaginDual.dualAnnihilator P.compactSubgroup →*
      PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) where
  toFun χ :=
    { toMonoidHom := QuotientGroup.lift (P.compactSubgroup.subgroupOf P.openSubgroup)
        (χ.1.toMonoidHom.comp P.openSubgroup.subtype) fun x hx ↦
          (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) x.1 hx
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
          ((ContinuousMapClass.map_continuous χ.1).comp continuous_subtype_val) }
  map_one' := by
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  map_mul' _ _ := by
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl

omit [IsTopologicalGroup G] in
/-- Evaluation of `structuralPairAnnihilatorResHom P` on a coset `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem structuralPairAnnihilatorResHom_apply_mk (P : LieStructuralPair G)
    (χ : PontryaginDual.dualAnnihilator P.compactSubgroup) (x : P.openSubgroup) :
    structuralPairAnnihilatorResHom P χ (QuotientGroup.mk x) = χ.1 x.1 := by
  dsimp only [structuralPairAnnihilatorResHom]
  rfl

omit [IsTopologicalGroup G] in
/-- The kernel of `structuralPairAnnihilatorResHom P` equals `Γ'⊥` inside `k'⊥`. -/
theorem ker_structuralPairAnnihilatorResHom (P : LieStructuralPair G) :
    (structuralPairAnnihilatorResHom P).ker =
      (PontryaginDual.dualAnnihilator P.openSubgroup).subgroupOf
        (PontryaginDual.dualAnnihilator P.compactSubgroup) := by
  ext χ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, PontryaginDual.mem_dualAnnihilator_iff]
  constructor
  · intro hker g hg
    have hq := DFunLike.congr_fun hker (QuotientGroup.mk ⟨g, hg⟩)
    simpa only [structuralPairAnnihilatorResHom_apply_mk, PontryaginDual.one_apply] using hq
  · intro hχ
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [structuralPairAnnihilatorResHom_apply_mk, PontryaginDual.one_apply]
    exact hχ x.1 x.2

/-- Surjectivity of `structuralPairAnnihilatorResHom P`: every continuous character on `Γ' ⧸ k'`
lifts to a continuous character on `G` annihilating `k'`. -/
theorem surjective_structuralPairAnnihilatorResHom (P : LieStructuralPair G) :
    Function.Surjective (structuralPairAnnihilatorResHom P) := by
  intro ψ
  let ψ₀ : P.openSubgroup →* Circle :=
    (ψ : (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) →* Circle).comp
      (QuotientGroup.mk' (P.compactSubgroup.subgroupOf P.openSubgroup))
  have hψ₀_cont : Continuous ψ₀ :=
    (ContinuousMapClass.map_continuous ψ).comp QuotientGroup.continuous_mk
  obtain ⟨χ₀, hχ₀⟩ := exists_monoidHom_circle_extend P.openSubgroup ψ₀
  have hχ₀_comp : χ₀.comp P.openSubgroup.subtype = ψ₀ :=
    MonoidHom.ext fun x ↦ hχ₀ x
  have hχ₀_cont : Continuous χ₀ :=
    continuous_of_restrict_open χ₀ P.openSubgroup P.isOpen_openSubgroup (hχ₀_comp ▸ hψ₀_cont)
  let χ : PontryaginDual G := ⟨χ₀, hχ₀_cont⟩
  have hχ_ann : χ ∈ PontryaginDual.dualAnnihilator P.compactSubgroup := by
    rw [PontryaginDual.mem_dualAnnihilator_iff]
    intro x hx
    change χ₀ x = 1
    rw [hχ₀ ⟨x, P.le hx⟩]
    change ψ (QuotientGroup.mk (s := P.compactSubgroup.subgroupOf P.openSubgroup)
      ⟨x, P.le hx⟩) = 1
    rw [(QuotientGroup.eq_one_iff (⟨x, P.le hx⟩ : P.openSubgroup)).mpr hx, map_one]
  refine ⟨⟨χ, hχ_ann⟩, ?_⟩
  apply PontryaginDual.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [structuralPairAnnihilatorResHom_apply_mk]
  exact hχ₀ x

/-- Continuity of `structuralPairAnnihilatorResHom P` in the compact-open topologies. -/
theorem continuous_structuralPairAnnihilatorResHom [LocallyCompactSpace G]
    (P : LieStructuralPair G) :
    Continuous (structuralPairAnnihilatorResHom P) := by
  have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  let incl : P.openSubgroup →ₜ* G := ⟨P.openSubgroup.subtype, continuous_subtype_val⟩
  let res : PontryaginDual.dualAnnihilator P.compactSubgroup →
      PontryaginDual.dualAnnihilator (P.compactSubgroup.subgroupOf P.openSubgroup) :=
    fun χ ↦ ⟨PontryaginDual.map incl χ.1, PontryaginDual.mem_dualAnnihilator_iff.mpr fun x hx ↦
      (PontryaginDual.mem_dualAnnihilator_iff.mp χ.2) x.1 hx⟩
  have hres_cont : Continuous res :=
    Continuous.subtype_mk
      ((ContinuousMapClass.map_continuous (PontryaginDual.map incl)).comp
        continuous_subtype_val) _
  have hfactor : structuralPairAnnihilatorResHom P =
      (fun χ ↦ (quotientDualContinuousMulEquiv (P.compactSubgroup.subgroupOf P.openSubgroup)).symm
        (res χ)) := by
    funext χ
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [structuralPairAnnihilatorResHom_apply_mk, quotientDualContinuousMulEquiv_symm_apply_mk]
    rfl
  rw [hfactor]
  exact (quotientDualContinuousMulEquiv _).symm.continuous.comp hres_cont

private lemma isOpenMap_of_nhds_one {A B : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (f : A →* B)
    (hf_nhds : ∀ U : Set A, IsOpen U → (1 : A) ∈ U → f '' U ∈ 𝓝 (1 : B)) :
    IsOpenMap f := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxW, rfl⟩
  let U : Set A := (fun a ↦ x * a) ⁻¹' W
  have hU_open : IsOpen U := hW.preimage (continuous_const_mul x)
  have h1_U : (1 : A) ∈ U := by simpa [U] using hxW
  have hnhds := hf_nhds U hU_open h1_U
  have hmul := (Homeomorph.mulLeft (f x)).isOpenMap.image_mem_nhds hnhds
  have himg : (Homeomorph.mulLeft (f x)) '' (f '' U) ⊆ f '' W := by
    rintro _ ⟨_, ⟨a, haU, rfl⟩, rfl⟩
    exact ⟨x * a, haU, map_mul f x a⟩
  exact Filter.mem_of_superset (by simpa using hmul) himg

private lemma enlargeOpenSubgroup [T2Space G] (P : LieStructuralPair G) (C : Set G)
    (hC : IsCompact C) :
    ∃ P₂ : LieStructuralPair G,
      P₂.compactSubgroup = P.compactSubgroup ∧
        P.openSubgroup ≤ P₂.openSubgroup ∧
        C ⊆ (P₂.openSubgroup : Set G) := by
  let Γ₂ : Subgroup G := Subgroup.closure ((P.openSubgroup : Set G) ∪ C)
  have hP_le : P.openSubgroup ≤ Γ₂ :=
    fun g hg ↦ Subgroup.subset_closure (Or.inl hg)
  have hC_sub : C ⊆ (Γ₂ : Set G) :=
    Set.subset_union_right.trans Subgroup.subset_closure
  have hΓ₂_open : IsOpen (Γ₂ : Set G) :=
    Subgroup.isOpen_of_mem_nhds Γ₂
      (Filter.mem_of_superset (P.isOpen_openSubgroup.mem_nhds P.openSubgroup.one_mem) hP_le)
  have hΓ₂_cg : TopologicalGroup.IsCompactlyGenerated Γ₂ := by
    obtain ⟨K₁, hK₁_comp, hK₁_gen⟩ := P.isCompactlyGenerated_openSubgroup
    let K : Set G := (Subtype.val '' K₁) ∪ C
    have hK_comp : IsCompact K := (hK₁_comp.image continuous_subtype_val).union hC
    let K₂ : Set Γ₂ := Subtype.val ⁻¹' K
    have hK₂_sub : K ⊆ (Γ₂ : Set G) := by
      rintro x (⟨⟨u, hu⟩, _, rfl⟩ | hxC)
      · exact hP_le hu
      · exact hC_sub hxC
    have hK₂_img : (Subtype.val : Γ₂ → G) '' K₂ = K :=
      Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hK₂_sub)
    have hK₂_comp : IsCompact K₂ :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hK₂_img ▸ hK_comp)
    refine ⟨K₂, hK₂_comp, ?_⟩
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ _
    have h1 : P.openSubgroup ≤ (Subgroup.closure K₂).map Γ₂.subtype := by
      intro x hx
      have hxK₁ : (⟨x, hx⟩ : P.openSubgroup) ∈ Subgroup.closure K₁ := hK₁_gen ▸ Subgroup.mem_top _
      let j₁ : P.openSubgroup →* Γ₂ := Subgroup.inclusion hP_le
      have hj₁_mem : j₁ ⟨x, hx⟩ ∈ Subgroup.closure K₂ := by
        have hmap : j₁ ⟨x, hx⟩ ∈ (Subgroup.closure K₁).map j₁ := Subgroup.mem_map_of_mem _ hxK₁
        rw [MonoidHom.map_closure] at hmap
        refine Subgroup.closure_mono ?_ hmap
        rintro _ ⟨y, hy, rfl⟩
        exact Or.inl ⟨y, hy, rfl⟩
      exact ⟨j₁ ⟨x, hx⟩, hj₁_mem, rfl⟩
    have h2 : C ⊆ ((Subgroup.closure K₂).map Γ₂.subtype : Set G) := by
      intro x hxC
      refine ⟨⟨x, hC_sub hxC⟩, Subgroup.subset_closure ?_, rfl⟩
      exact Or.inr hxC
    have hle_map : Γ₂ ≤ (Subgroup.closure K₂).map Γ₂.subtype :=
      (Subgroup.closure_le ((Subgroup.closure K₂).map Γ₂.subtype)).mpr (Set.union_subset h1 h2)
    obtain ⟨y, hy, hyg⟩ := hle_map hg
    exact (show y = ⟨g, hg⟩ from Subtype.ext hyg) ▸ hy
  have hk_closed : IsClosed (P.compactSubgroup : Set G) := P.isCompact_compactSubgroup.isClosed
  have hk₂_closed : IsClosed ((P.compactSubgroup.subgroupOf Γ₂ : Subgroup Γ₂) : Set Γ₂) :=
    hk_closed.preimage continuous_subtype_val
  have _ : T2Space (Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂) := inferInstance
  let ι : P.openSubgroup →* Γ₂ := Subgroup.inclusion hP_le
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  have hι_open : IsOpenMap ι := by
    intro s hs
    have h1 : IsOpen ((Subtype.val : P.openSubgroup → G) '' s) :=
      P.isOpen_openSubgroup.isOpenMap_subtype_val s hs
    have heq : ι '' s =
        (Subtype.val : Γ₂ → G) ⁻¹' ((Subtype.val : P.openSubgroup → G) '' s) := by
      ext ⟨x, hxΓ⟩
      exact ⟨by rintro ⟨v, hvs, hvx⟩; exact ⟨v, hvs, congrArg Subtype.val hvx⟩,
        by rintro ⟨v, hvs, hvx⟩; exact ⟨v, hvs, Subtype.ext hvx⟩⟩
    rw [heq]
    exact h1.preimage continuous_subtype_val
  let f : P.openSubgroup →* Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂ :=
    (QuotientGroup.mk' (P.compactSubgroup.subgroupOf Γ₂)).comp ι
  have hf_cont : Continuous f := QuotientGroup.continuous_mk.comp hι_cont
  have hf_open : IsOpenMap f := QuotientGroup.isOpenMap_coe.comp hι_open
  have hrange_open : IsOpen (f.range : Set (Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂)) := by
    have heq : (f.range : Set (Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂)) = f '' Set.univ := by
      ext; simp
    exact heq ▸ hf_open _ isOpen_univ
  let U : OpenSubgroup (Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂) := ⟨f.range, hrange_open⟩
  let fU : P.openSubgroup →* U := f.rangeRestrict
  have hfU_cont : Continuous fU := hf_cont.subtype_mk _
  have hfU_open : IsOpenMap fU := by
    intro s hs
    have heq : fU '' s = (Subtype.val : U → _) ⁻¹' (f '' s) := by
      ext ⟨y, hy⟩
      exact ⟨by rintro ⟨v, hvs, hv⟩; exact ⟨v, hvs, congrArg Subtype.val hv⟩,
        by rintro ⟨v, hvs, hv⟩; exact ⟨v, hvs, Subtype.ext hv⟩⟩
    rw [heq]
    exact (hf_open s hs).preimage continuous_subtype_val
  have hfU_ker : fU.ker = P.compactSubgroup.subgroupOf P.openSubgroup := by
    ext v
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk (s := P.compactSubgroup.subgroupOf Γ₂) (ι v) :
        Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂) = 1 ↔ (v : G) ∈ P.compactSubgroup
    rw [QuotientGroup.eq_one_iff]
    rfl
  let e₁ : (P.openSubgroup ⧸ fU.ker) ≃ₜ* U :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective fU
      (hfU_open.isStrictMap hfU_cont) f.rangeRestrict_surjective
  let e₂ : (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ≃ₜ*
      (P.openSubgroup ⧸ fU.ker) :=
    continuousMulEquivOfQuotientEq hfU_ker.symm
  have hU_lie : TopologicalGroup.IsFiniteDimRealLieGroup U :=
    P.isFiniteDimRealLieGroup_quotient.of_continuousMulEquiv (e₂.trans e₁).symm
  have hΓ₂_lie :
      TopologicalGroup.IsFiniteDimRealLieGroup (Γ₂ ⧸ P.compactSubgroup.subgroupOf Γ₂) :=
    TopologicalGroup.isFiniteDimRealLieGroup_of_openSubgroup U hU_lie
  exact ⟨⟨P.compactSubgroup, Γ₂, P.isCompact_compactSubgroup, hΓ₂_open, hΓ₂_cg,
    P.le.trans hP_le, hΓ₂_lie⟩, rfl, hP_le, hC_sub⟩

private lemma sigmaCompactSpace_of_continuous_surjective {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [SigmaCompactSpace α] (f : α → β) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : SigmaCompactSpace β :=
  ⟨⟨fun n ↦ f '' compactCovering α n,
    fun n ↦ (isCompact_compactCovering α n).image hf_cont,
    by rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ_of_surjective hf_surj]⟩⟩

omit [IsTopologicalGroup G] in
private lemma sigmaCompactSpace_pontryaginDual_of_structuralPair
    (P : LieStructuralPair G) :
    SigmaCompactSpace
      (PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)) := by
  obtain ⟨n, m, r, F, _, _, _, _, ⟨e⟩⟩ := P.exists_continuousMulEquiv_elemAbelianModel
  have _ : CompactSpace (Multiplicative F) := Finite.compactSpace
  have _ : DiscreteTopology (Multiplicative F) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_discrete _
  have _ : Finite (ElemDualFinite F) :=
    (Equiv.finite_iff Additive.toMul).2 inferInstance
  have _ : SigmaCompactSpace (ElemLieModel n r m (ElemDualFinite F)) := inferInstance
  let e_add : ElemLieModel n r m (ElemDualFinite F) →
      Multiplicative (ElemLieModel n r m (ElemDualFinite F)) := Multiplicative.ofAdd
  have _ : SigmaCompactSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F))) :=
    sigmaCompactSpace_of_continuous_surjective
      e_add continuous_ofAdd Multiplicative.ofAdd.surjective
  let eSymm : Multiplicative (ElemLieModel n m r F) →ₜ*
      (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  let eFwd : (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) →ₜ*
      Multiplicative (ElemLieModel n m r F) :=
    ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let eD : PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) ≃ₜ
      PontryaginDual (Multiplicative (ElemLieModel n m r F)) :=
    { toFun := PontryaginDual.map eSymm
      invFun := PontryaginDual.map eFwd
      left_inv := fun χ ↦ by
        apply PontryaginDual.ext
        intro q
        change χ (e.symm (e q)) = χ q
        rw [e.symm_apply_apply]
      right_inv := fun ψ ↦ by
        apply PontryaginDual.ext
        intro x
        change ψ (e (e.symm x)) = ψ x
        rw [e.apply_symm_apply]
      continuous_toFun := ContinuousMapClass.map_continuous _
      continuous_invFun := ContinuousMapClass.map_continuous _ }
  let g : Multiplicative (ElemLieModel n r m (ElemDualFinite F)) →
      PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    eD.symm ∘ elemPontryaginDualEquiv.symm
  exact sigmaCompactSpace_of_continuous_surjective g
    (eD.symm.continuous.comp elemPontryaginDualEquiv.symm.continuous)
    (eD.symm.surjective.comp elemPontryaginDualEquiv.symm.surjective)

/-- Openness of `structuralPairAnnihilatorResHom P` onto `PontryaginDual (Γ' ⧸ k')`. -/
theorem isOpenMap_structuralPairAnnihilatorResHom [LocallyCompactSpace G] [T2Space G]
    (P : LieStructuralPair G) :
    IsOpenMap (structuralPairAnnihilatorResHom P) := by
  refine isOpenMap_of_nhds_one (structuralPairAnnihilatorResHom P) fun U hU h1U ↦ ?_
  have hbasis := (nhds_basis_opens (1 : Circle)).nhds_continuousMapConst (X := G)
  have hcomap_U : U ∈ 𝓝 (1 : PontryaginDual.dualAnnihilator P.compactSubgroup) := hU.mem_nhds h1U
  have hind := (Topology.IsInducing.subtypeVal (Y := PontryaginDual G)).nhds_eq_comap
    (1 : PontryaginDual.dualAnnihilator P.compactSubgroup)
  rw [hind, OneMemClass.coe_one, Filter.mem_comap] at hcomap_U
  obtain ⟨T, hT, hTU⟩ := hcomap_U
  have hind2 : Topology.IsInducing (fun χ : PontryaginDual G ↦ (χ : C(G, Circle))) :=
    ContinuousMonoidHom.isInducing_toContinuousMap G Circle
  rw [hind2.nhds_eq_comap, Filter.mem_comap] at hT
  obtain ⟨S, hS_sub, hST⟩ := hT
  obtain ⟨⟨C, V⟩, ⟨hC_comp, h1V, hV_open⟩, hCV_sub⟩ := hbasis.mem_iff.mp hS_sub
  have hsub_U : {χ : PontryaginDual.dualAnnihilator P.compactSubgroup | Set.MapsTo χ.1 C V} ⊆
      U := fun χ hχ ↦ hTU (hST (hCV_sub hχ))
  obtain ⟨P₂, hk₂_eq, hΓ_le, hC_sub⟩ := enlargeOpenSubgroup P C hC_comp
  let k₁ := P.compactSubgroup.subgroupOf P.openSubgroup
  let k₂ := P₂.compactSubgroup.subgroupOf P₂.openSubgroup
  let ιHom : (P.openSubgroup ⧸ k₁) →* (P₂.openSubgroup ⧸ k₂) :=
    QuotientGroup.lift k₁
      ((QuotientGroup.mk' k₂).comp (Subgroup.inclusion hΓ_le))
      fun x hx ↦ (QuotientGroup.eq_one_iff (Subgroup.inclusion hΓ_le x)).mpr
        (show (x : G) ∈ P₂.compactSubgroup from hk₂_eq ▸ hx)
  have hι_cont : Continuous ιHom :=
    (QuotientGroup.isQuotientMap_mk k₁).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _))
  let ι : (P.openSubgroup ⧸ k₁) →ₜ* (P₂.openSubgroup ⧸ k₂) := ⟨ιHom, hι_cont⟩
  let dualMap : PontryaginDual (P₂.openSubgroup ⧸ k₂) →* PontryaginDual (P.openSubgroup ⧸ k₁) :=
    (PontryaginDual.map ι).toMonoidHom
  have hdual_cont : Continuous dualMap := ContinuousMapClass.map_continuous (PontryaginDual.map ι)
  have hdual_surj : Function.Surjective dualMap := by
    intro ψ₁
    let ψ₀ : P.openSubgroup →* Circle :=
      (ψ₁ : (P.openSubgroup ⧸ k₁) →* Circle).comp (QuotientGroup.mk' k₁)
    have hψ₀_cont : Continuous ψ₀ :=
      (ContinuousMapClass.map_continuous ψ₁).comp QuotientGroup.continuous_mk
    let Hsub : Subgroup P₂.openSubgroup := P.openSubgroup.subgroupOf P₂.openSubgroup
    let eH : Hsub ≃* P.openSubgroup :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hΓ_le x.2⟩, x.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ rfl }
    obtain ⟨χ₂, hχ₂⟩ := exists_monoidHom_circle_extend Hsub (ψ₀.comp eH.toMonoidHom)
    have hHsub_open : IsOpen (Hsub : Set P₂.openSubgroup) :=
      P.isOpen_openSubgroup.preimage continuous_subtype_val
    have hχ₂_comp : Continuous (χ₂.comp Hsub.subtype) := by
      have heq : χ₂.comp Hsub.subtype = ψ₀.comp eH.toMonoidHom :=
        MonoidHom.ext fun x ↦ hχ₂ x
      rw [heq]
      exact hψ₀_cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hχ₂_cont : Continuous χ₂ := continuous_of_restrict_open χ₂ Hsub hHsub_open hχ₂_comp
    have hχ₂_ker : ∀ x ∈ k₂, χ₂ x = 1 := by
      intro x hx
      have hxk : x.1 ∈ P.compactSubgroup := hk₂_eq ▸ hx
      have hxH : x ∈ Hsub := P.le hxk
      rw [show x = (⟨x, hxH⟩ : Hsub).1 from rfl, hχ₂ ⟨x, hxH⟩]
      change ψ₁ (QuotientGroup.mk (s := k₁) ⟨x.1, P.le hxk⟩) = 1
      rw [(QuotientGroup.eq_one_iff (⟨x.1, P.le hxk⟩ : P.openSubgroup)).mpr hxk, map_one]
    let ψ₂ : PontryaginDual (P₂.openSubgroup ⧸ k₂) :=
      { toMonoidHom := QuotientGroup.lift k₂ χ₂ hχ₂_ker
        continuous_toFun := (QuotientGroup.isQuotientMap_mk k₂).continuous_iff.mpr hχ₂_cont }
    refine ⟨ψ₂, ?_⟩
    apply PontryaginDual.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change ψ₂ (QuotientGroup.mk ⟨x.1, hΓ_le x.2⟩) = ψ₁ (QuotientGroup.mk x)
    change χ₂ ⟨x.1, hΓ_le x.2⟩ = _
    have hxH : (⟨x.1, hΓ_le x.2⟩ : P₂.openSubgroup) ∈ Hsub := x.2
    simpa [ψ₀, eH] using hχ₂ ⟨⟨x.1, hΓ_le x.2⟩, hxH⟩
  have _ : SigmaCompactSpace (PontryaginDual (P₂.openSubgroup ⧸ k₂)) :=
    sigmaCompactSpace_pontryaginDual_of_structuralPair P₂
  have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  have _ : LocallyCompactSpace (P.openSubgroup ⧸ k₁) := inferInstance
  have hdual_open : IsOpenMap dualMap :=
    MonoidHom.isOpenMap_of_sigmaCompact dualMap hdual_surj hdual_cont
  let C₂ : Set P₂.openSubgroup := Subtype.val ⁻¹' C
  have hC₂_img : (Subtype.val : P₂.openSubgroup → G) '' C₂ = C :=
    Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hC_sub)
  have hC₂_comp : IsCompact C₂ :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hC₂_img ▸ hC_comp)
  let K₂ : Set (P₂.openSubgroup ⧸ k₂) := QuotientGroup.mk '' C₂
  have hK₂_comp : IsCompact K₂ := hC₂_comp.image QuotientGroup.continuous_mk
  let W₂ : Set (PontryaginDual (P₂.openSubgroup ⧸ k₂)) :=
    {ψ₂ | Set.MapsTo ψ₂ K₂ V}
  have hW₂_open : IsOpen W₂ :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK₂_comp hV_open)
  have h1_W₂ : (1 : PontryaginDual (P₂.openSubgroup ⧸ k₂)) ∈ W₂ := fun _ _ ↦ h1V
  have hW₁_open : IsOpen (dualMap '' W₂) := hdual_open W₂ hW₂_open
  have h1_W₁ : (1 : PontryaginDual (P.openSubgroup ⧸ k₁)) ∈ dualMap '' W₂ :=
    ⟨1, h1_W₂, map_one dualMap⟩
  refine Filter.mem_of_superset (hW₁_open.mem_nhds h1_W₁) ?_
  rintro ψ₁ ⟨ψ₂, hψ₂, rfl⟩
  let φ₂ : P₂.openSubgroup →* Circle :=
    (ψ₂ : (P₂.openSubgroup ⧸ k₂) →* Circle).comp (QuotientGroup.mk' k₂)
  have hφ₂_cont : Continuous φ₂ :=
    (ContinuousMapClass.map_continuous ψ₂).comp QuotientGroup.continuous_mk
  obtain ⟨χ₀, hχ₀⟩ := exists_monoidHom_circle_extend P₂.openSubgroup φ₂
  have hχ₀_comp : χ₀.comp P₂.openSubgroup.subtype = φ₂ :=
    MonoidHom.ext fun x ↦ hχ₀ x
  have hχ₀_cont : Continuous χ₀ :=
    continuous_of_restrict_open χ₀ P₂.openSubgroup P₂.isOpen_openSubgroup (hχ₀_comp ▸ hφ₂_cont)
  let χ : PontryaginDual G := ⟨χ₀, hχ₀_cont⟩
  have hχ_ann : χ ∈ PontryaginDual.dualAnnihilator P.compactSubgroup := by
    rw [PontryaginDual.mem_dualAnnihilator_iff]
    intro x hx
    have hxk₂ : x ∈ P₂.compactSubgroup := hk₂_eq.symm ▸ hx
    change χ₀ x = 1
    rw [hχ₀ ⟨x, P₂.le hxk₂⟩]
    change ψ₂ (QuotientGroup.mk (s := k₂) ⟨x, P₂.le hxk₂⟩) = 1
    rw [(QuotientGroup.eq_one_iff (⟨x, P₂.le hxk₂⟩ : P₂.openSubgroup)).mpr hxk₂, map_one]
  have hχ_U : (⟨χ, hχ_ann⟩ : PontryaginDual.dualAnnihilator P.compactSubgroup) ∈ U := by
    refine hsub_U ?_
    intro c hc
    have hc₂ : ⟨c, hC_sub hc⟩ ∈ C₂ := hc
    have hq₂ : QuotientGroup.mk (s := k₂) ⟨c, hC_sub hc⟩ ∈ K₂ := ⟨⟨c, hC_sub hc⟩, hc₂, rfl⟩
    change χ₀ c ∈ V
    rw [hχ₀ ⟨c, hC_sub hc⟩]
    exact hψ₂ hq₂
  refine ⟨⟨χ, hχ_ann⟩, hχ_U, ?_⟩
  apply PontryaginDual.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [structuralPairAnnihilatorResHom_apply_mk]
  exact hχ₀ ⟨x.1, hΓ_le x.2⟩

/-- **Structural-pair dual quotient isomorphism**: for every structural pair `P = (k', Γ')` of a
Hausdorff locally compact abelian group `G`, the restriction-and-descent map induces a canonical
topological group isomorphism `k'⊥ ⧸ Γ'⊥ ≃ₜ* PontryaginDual (Γ' ⧸ k')`. -/
def structuralPairDualQuotientEquiv [LocallyCompactSpace G] [T2Space G] (P : LieStructuralPair G) :
    (PontryaginDual.dualAnnihilator P.compactSubgroup ⧸
      (PontryaginDual.dualAnnihilator P.openSubgroup).subgroupOf
        (PontryaginDual.dualAnnihilator P.compactSubgroup)) ≃ₜ*
      PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
  (continuousMulEquivOfQuotientEq (ker_structuralPairAnnihilatorResHom P).symm).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective (structuralPairAnnihilatorResHom P)
      ((isOpenMap_structuralPairAnnihilatorResHom P).isStrictMap
        (continuous_structuralPairAnnihilatorResHom P))
      (surjective_structuralPairAnnihilatorResHom P))

/-- Evaluation of `structuralPairDualQuotientEquiv P` on a coset `QuotientGroup.mk χ`. -/
@[simp, grind =]
theorem structuralPairDualQuotientEquiv_apply_mk [LocallyCompactSpace G] [T2Space G]
    (P : LieStructuralPair G) (χ : PontryaginDual.dualAnnihilator P.compactSubgroup) :
    structuralPairDualQuotientEquiv P (QuotientGroup.mk χ) =
      structuralPairAnnihilatorResHom P χ := by
  dsimp only [structuralPairDualQuotientEquiv, ContinuousMulEquiv.trans_apply]
  have h1 : continuousMulEquivOfQuotientEq (ker_structuralPairAnnihilatorResHom P).symm
      (QuotientGroup.mk χ) = QuotientGroup.mk χ :=
    QuotientGroup.quotientMulEquivOfEq_mk _ χ
  rw [h1, ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]

/-- Evaluation of `(structuralPairDualQuotientEquiv P).symm` composed with
`structuralPairDualQuotientEquiv P`. -/
theorem structuralPairDualQuotientEquiv_apply_symm [LocallyCompactSpace G] [T2Space G]
    (P : LieStructuralPair G)
    (ψ : PontryaginDual (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)) :
    structuralPairDualQuotientEquiv P ((structuralPairDualQuotientEquiv P).symm ψ) = ψ :=
  (structuralPairDualQuotientEquiv P).apply_symm_apply ψ

/-- **Character separation for open subgroups**: for any open subgroup `H ≤ G` of a locally
compact abelian group `G` and any `g ∉ H`, there exists `η ∈ PontryaginDual.dualAnnihilator H`
with `η.1 g ≠ 1`. -/
theorem exists_dualAnnihilator_ne_one_of_not_mem [LocallyCompactSpace G] (H : Subgroup G)
    (hH : IsOpen (H : Set G)) {g : G} (hg : g ∉ H) :
    ∃ η : PontryaginDual.dualAnnihilator H, η.1 g ≠ 1 := by
  classical
  let q₀ : G ⧸ H := QuotientGroup.mk g
  have hq₀ : q₀ ≠ 1 := fun h1 ↦ hg ((QuotientGroup.eq_one_iff g).mp h1)
  let Z : Subgroup (G ⧸ H) := Subgroup.zpowers q₀
  have hZ_char : ∃ φ : Z →* Circle, φ ⟨q₀, Subgroup.mem_zpowers q₀⟩ ≠ 1 := by
    by_cases hfin : ∃ n : ℕ, 0 < n ∧ q₀ ^ n = 1
    · let d : ℕ := Nat.find hfin
      have hd_pos : 0 < d := (Nat.find_spec hfin).1
      have hd_pow : q₀ ^ d = 1 := (Nat.find_spec hfin).2
      have hd_gt : 1 < d := by
        by_contra hle
        have hd1 : d = 1 := by omega
        rw [hd1, pow_one] at hd_pow
        exact hq₀ hd_pow
      let θ₀ : ℝ := 2 * Real.pi / (d : ℝ)
      have hθ₀_pow : (Circle.exp θ₀) ^ d = 1 := by
        rw [← Circle.exp_natCast_mul]
        have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        rw [show (d : ℝ) * θ₀ = 2 * Real.pi by dsimp [θ₀]; field_simp, Circle.exp_two_pi]
      have hwell : ∀ k₁ k₂ : ℤ, q₀ ^ k₁ = q₀ ^ k₂ →
          (Circle.exp θ₀) ^ k₁ = (Circle.exp θ₀) ^ k₂ := by
        intro k₁ k₂ heq
        have hdiff : q₀ ^ (k₁ - k₂) = 1 := by
          rw [zpow_sub, heq, mul_inv_cancel]
        have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
        let q : ℤ := (k₁ - k₂) / (d : ℤ)
        let r : ℤ := (k₁ - k₂) % (d : ℤ)
        have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ hd_ne
        have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd_pos)
        have hdiv : (d : ℤ) * q + r = k₁ - k₂ := Int.mul_ediv_add_emod (k₁ - k₂) (d : ℤ)
        have hr_pow : q₀ ^ r = 1 := by
          have h1 : q₀ ^ r = q₀ ^ (k₁ - k₂) * (q₀ ^ d) ^ (-q) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
            congr 1; linarith
          rw [h1, hdiff, hd_pow, one_zpow, mul_one]
        have hr0 : r = 0 := by
          by_contra hr_ne
          have hr_pos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
          have hr_lt_d : r.natAbs < d := by omega
          have hr_nat : q₀ ^ r.natAbs = 1 := by
            have hcast : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr_nonneg
            rw [← zpow_natCast, hcast]; exact hr_pow
          exact Nat.find_min hfin hr_lt_d ⟨hr_pos, hr_nat⟩
        have hnq : k₁ - k₂ = (d : ℤ) * q := by linarith
        have hsub : (Circle.exp θ₀) ^ (k₁ - k₂) = 1 := by
          rw [hnq, zpow_mul, zpow_natCast, hθ₀_pow, one_zpow]
        calc (Circle.exp θ₀) ^ k₁ = (Circle.exp θ₀) ^ (k₁ - k₂) * (Circle.exp θ₀) ^ k₂ := by
              rw [← zpow_add, sub_add_cancel]
          _ = (Circle.exp θ₀) ^ k₂ := by rw [hsub, one_mul]
      let f : Z → Circle := fun z ↦ (Circle.exp θ₀) ^ (Subgroup.mem_zpowers_iff.mp z.2).choose
      have hf_spec : ∀ (z : Z) (k : ℤ), q₀ ^ k = z.1 → f z = (Circle.exp θ₀) ^ k :=
        fun z k hk ↦ hwell _ k ((Subgroup.mem_zpowers_iff.mp z.2).choose_spec.trans hk.symm)
      refine ⟨
        { toFun := f
          map_one' := by rw [hf_spec 1 0 (zpow_zero q₀), zpow_zero]
          map_mul' := fun z₁ z₂ ↦ by
            obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp z₁.2
            obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp z₂.2
            rw [hf_spec (z₁ * z₂) (k₁ + k₂) (by rw [zpow_add, hk₁, hk₂]; rfl),
              hf_spec z₁ k₁ hk₁, hf_spec z₂ k₂ hk₂, zpow_add] }, ?_⟩
      rw [MonoidHom.coe_mk, OneHom.coe_mk, hf_spec ⟨q₀, Subgroup.mem_zpowers q₀⟩ 1 (zpow_one q₀),
        zpow_one]
      intro h1
      have h1C : ((Circle.exp θ₀ : Circle) : ℂ) = 1 := congrArg Subtype.val h1
      rw [Circle.coe_exp, Complex.exp_eq_one_iff] at h1C
      obtain ⟨n, hn⟩ := h1C
      have hreal : θ₀ = n * (2 * Real.pi) := by
        have him := congrArg Complex.im hn
        simpa [mul_assoc, Complex.ofReal_mul] using him
      have hn_pos : 0 < n := by
        have hθ_pos : 0 < θ₀ := div_pos (by positivity) (Nat.cast_pos.mpr hd_pos)
        have h2pi_pos : 0 < 2 * Real.pi := by positivity
        have hnR : 0 < (n : ℝ) := by nlinarith
        exact_mod_cast hnR
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hθ_lt : θ₀ < 2 * Real.pi := by
        dsimp [θ₀]
        exact div_lt_self (by positivity) (by exact_mod_cast hd_gt)
      nlinarith [Real.pi_pos]
    · push Not at hfin
      have huniq : ∀ k₁ k₂ : ℤ, q₀ ^ k₁ = q₀ ^ k₂ → k₁ = k₂ := by
        intro k₁ k₂ heq
        have hdiff : q₀ ^ (k₁ - k₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
        by_contra hne
        have hpos : 0 < (k₁ - k₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
        have hpow : q₀ ^ (k₁ - k₂).natAbs = 1 := by
          rcases Int.natAbs_eq (k₁ - k₂) with hpos_eq | hneg_eq
          · conv_lhs => rw [← zpow_natCast, ← hpos_eq]
            exact hdiff
          · have hneg : ((k₁ - k₂).natAbs : ℤ) = -(k₁ - k₂) := by omega
            rw [← zpow_natCast, hneg, zpow_neg, hdiff, inv_one]
        exact hfin (k₁ - k₂).natAbs hpos hpow
      let f : Z → Circle := fun z ↦ (-1 : Circle) ^ (Subgroup.mem_zpowers_iff.mp z.2).choose
      have hf_spec : ∀ (z : Z) (k : ℤ), q₀ ^ k = z.1 → f z = (-1 : Circle) ^ k :=
        fun z k hk ↦ by
          dsimp [f]
          rw [huniq _ k ((Subgroup.mem_zpowers_iff.mp z.2).choose_spec.trans hk.symm)]
      refine ⟨
        { toFun := f
          map_one' := by rw [hf_spec 1 0 (zpow_zero q₀), zpow_zero]
          map_mul' := fun z₁ z₂ ↦ by
            obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp z₁.2
            obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp z₂.2
            rw [hf_spec (z₁ * z₂) (k₁ + k₂) (by rw [zpow_add, hk₁, hk₂]; rfl),
              hf_spec z₁ k₁ hk₁, hf_spec z₂ k₂ hk₂, zpow_add] }, ?_⟩
      rw [MonoidHom.coe_mk, OneHom.coe_mk, hf_spec ⟨q₀, Subgroup.mem_zpowers q₀⟩ 1 (zpow_one q₀),
        zpow_one]
      intro h1
      have h1C : ((-1 : Circle) : ℂ) = 1 := congrArg Subtype.val h1
      norm_num at h1C
  obtain ⟨φ, hφ⟩ := hZ_char
  obtain ⟨ψ₀, hψ₀⟩ := exists_monoidHom_circle_extend Z φ
  have _ : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology_iff.mpr hH
  let ψ : PontryaginDual (G ⧸ H) := ⟨ψ₀, continuous_of_discreteTopology⟩
  refine ⟨quotientDualContinuousMulEquiv H ψ, ?_⟩
  rw [quotientDualContinuousMulEquiv_apply_apply]
  change ψ q₀ ≠ 1
  change ψ₀ q₀ ≠ 1
  rw [hψ₀ ⟨q₀, Subgroup.mem_zpowers q₀⟩]
  exact hφ

end StructuralPairDuality

end SchwartzBruhat
