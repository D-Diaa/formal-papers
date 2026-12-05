module

public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Normal Tower and Abelianizations of Polyhedral and Binary Polyhedral Subgroups

This module establishes the classical normal subgroup towers in $\mathrm{SO}(3)$ and
$\mathrm{SU}(2)$ and the exact abelianization cardinalities of the binary polyhedral groups:

1. **Octahedral and tetrahedral permutation isomorphisms**:
   `TauCeti.SU2.so3OctahedralEquivPermFinFour : so3OctahedralSubgroup ≃* Equiv.Perm (Fin 4)` via
   the action on the four cube diagonals, and
   `TauCeti.SU2.so3TetrahedralEquivAlternatingFinFour : so3TetrahedralSubgroup ≃*
   alternatingGroup (Fin 4)`.
2. **Polyhedral normal tower** (`lem:normal_tower`):
   $V_4 \triangleleft T \triangleleft O$ and $V_4 \triangleleft O$, with quotient isomorphisms
   $O / T \simeq^* C_2$, $T / V_4 \simeq^* C_3$, and $O / V_4 \simeq^* S_3$
   (`TauCeti.SU2.so3OctahedralQuotTetrahedralEquiv`,
   `TauCeti.SU2.so3TetrahedralQuotDihedralEquiv`,
   `TauCeti.SU2.so3OctahedralQuotDihedralEquiv`).
3. **Binary polyhedral normal tower** (`cor:normal_tower_binary_poly`):
   $Q_8 \triangleleft T^* \triangleleft O^*$ and $Q_8 \triangleleft O^*$, with quotient isomorphisms
   $O^* / T^* \simeq^* C_2$, $T^* / Q_8 \simeq^* C_3$, and $O^* / Q_8 \simeq^* S_3$
   (`TauCeti.SU2.binaryOctahedralQuotTetrahedralEquiv`,
   `TauCeti.SU2.binaryTetrahedralQuotDihedralEquiv`,
   `TauCeti.SU2.binaryOctahedralQuotDihedralEquiv`).
4. **Abelianization cardinalities**:
   `Nat.card (Abelianization (binaryDihedralSubgroup m)) = 4` ($m \ge 1$),
   `Nat.card (Abelianization binaryTetrahedralSubgroup) = 3`,
   `Nat.card (Abelianization binaryOctahedralSubgroup) = 2`, and
   `Nat.card (Abelianization binaryIcosahedralSubgroup) = 1`.

## Main declarations

* `TauCeti.SU2.so3OctahedralEquivPermFinFour`,
  `TauCeti.SU2.so3TetrahedralEquivAlternatingFinFour`.
* `TauCeti.SU2.so3DihedralSubgroup_two_le_so3Tetrahedral`,
  `TauCeti.SU2.so3TetrahedralSubgroup_le_so3Octahedral`,
  `TauCeti.SU2.so3OctahedralQuotTetrahedralEquiv`,
  `TauCeti.SU2.so3TetrahedralQuotDihedralEquiv`,
  `TauCeti.SU2.so3OctahedralQuotDihedralEquiv`.
* `TauCeti.SU2.binaryOctahedralQuotTetrahedralEquiv`,
  `TauCeti.SU2.binaryTetrahedralQuotDihedralEquiv`,
  `TauCeti.SU2.binaryOctahedralQuotDihedralEquiv`.
* `TauCeti.SU2.natCard_abelianization_binaryDihedralSubgroup`,
  `TauCeti.SU2.natCard_abelianization_binaryTetrahedralSubgroup`,
  `TauCeti.SU2.natCard_abelianization_binaryOctahedralSubgroup`,
  `TauCeti.SU2.natCard_abelianization_binaryIcosahedralSubgroup`.
-/

public section

open Matrix
open scoped Real Quaternion commutatorElement

namespace TauCeti.SU2

/-! ### 1. Signed Axis Action of the Octahedral and Tetrahedral Subgroups -/

section PolyhedralTower

private lemma so3_mulVec_injective (R : specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Injective fun v : Fin 3 → ℝ ↦ (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v :=
  fun _ _ huv ↦ by
    have h := congrArg (((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·) huv
    simpa only [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
      one_mulVec] using h

private lemma toSO3_unitI_mulVec (x : Fin 3 → ℝ) :
    (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![-x 0, -x 1, x 2] := by
  apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp

private lemma toSO3_unitJ_mulVec (x : Fin 3 → ℝ) :
    (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![-x 0, x 1, -x 2] := by
  apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp

private lemma toSO3_octahedralGen_mulVec (x : Fin 3 → ℝ) :
    (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.octahedralGen) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![x 1, -x 0, x 2] := by
  apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]
  ext <;> simp <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

private lemma unitI_mem_quatT : Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup := by
  have h1 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by ext <;> simp
  exact Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (h1 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2)

private lemma unitJ_mem_quatT : Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitK_mem_quatT : Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup := by
  have h : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
  exact h ▸ mul_mem unitI_mem_quatT unitJ_mem_quatT

private lemma re_half_of_cubic_ne_one {q : Quaternion.binaryTetrahedralSubgroup}
    (hne : Quaternion.binaryTetrahedralCubicHom q ≠ 1) :
    (q.1 : ℍ[ℝ]).re = 1 / 2 ∨ (q.1 : ℍ[ℝ]).re = -1 / 2 := by
  by_contra hnot; push Not at hnot
  have hsum := Quaternion.sum_binaryTetrahedralSubgroup_cubic_re
    (fun (c : Multiplicative (ZMod 3)) (r : ℝ) ↦
      if c ≠ 1 ∧ r ≠ 1 / 2 ∧ r ≠ -1 / 2 then (1 : ℕ) else 0)
  have h0 : (∑ g : Quaternion.binaryTetrahedralSubgroup,
      if Quaternion.binaryTetrahedralCubicHom g ≠ 1 ∧ (g.1 : ℍ[ℝ]).re ≠ 1 / 2 ∧
        (g.1 : ℍ[ℝ]).re ≠ -1 / 2 then (1 : ℕ) else 0) = 0 := by
    rw [hsum]
    norm_num [show (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 0 from rfl,
      show Multiplicative.ofAdd (1 : ZMod 3) ≠ Multiplicative.ofAdd 0 by decide,
      show Multiplicative.ofAdd (2 : ZMod 3) ≠ Multiplicative.ofAdd 0 by decide]
  have hpos : 1 ≤ ∑ g : Quaternion.binaryTetrahedralSubgroup,
      if Quaternion.binaryTetrahedralCubicHom g ≠ 1 ∧ (g.1 : ℍ[ℝ]).re ≠ 1 / 2 ∧
        (g.1 : ℍ[ℝ]).re ≠ -1 / 2 then (1 : ℕ) else 0 :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)).trans' (by
      simp only [hne, hnot.1, hnot.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, le_refl])
  omega

private lemma quatT_sq_coords_of_cubic_ne_one {q : Quaternion.binaryTetrahedralSubgroup}
    (hne : Quaternion.binaryTetrahedralCubicHom q ≠ 1) :
    (q.1 : ℍ[ℝ]).re ^ 2 = 1 / 4 ∧ (q.1 : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧
      (q.1 : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧ (q.1 : ℍ[ℝ]).imK ^ 2 = 1 / 4 := by
  have hker (u : unitary ℍ[ℝ]) (huT : u ∈ Quaternion.binaryTetrahedralSubgroup)
      (hu2 : u ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
      Quaternion.binaryTetrahedralCubicHom ⟨u, huT⟩ = 1 := by
    rw [← MonoidHom.mem_ker, Quaternion.ker_binaryTetrahedralCubicHom, Subgroup.mem_subgroupOf]
    exact hu2
  have hmul (u : unitary ℍ[ℝ]) (huT : u ∈ Quaternion.binaryTetrahedralSubgroup)
      (hu2 : u ∈ Quaternion.binaryDihedralUnitarySubgroup 2) :
      (q.1 * u : ℍ[ℝ]).re = 1 / 2 ∨ (q.1 * u : ℍ[ℝ]).re = -1 / 2 := by
    have hne' : Quaternion.binaryTetrahedralCubicHom (q * ⟨u, huT⟩) ≠ 1 := by
      rw [map_mul, hker u huT hu2, mul_one]; exact hne
    simpa using re_half_of_cubic_ne_one hne'
  have hi2 : Quaternion.unitI ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
    have h1 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by ext <;> simp
    exact h1 ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2
  have hj2 : Quaternion.unitJ ∈ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2
  have hk2 : Quaternion.unitK ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
    have h : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
    exact h ▸ mul_mem hi2 hj2
  have hr := re_half_of_cubic_ne_one hne
  have hi := hmul _ unitI_mem_quatT hi2
  have hj := hmul _ unitJ_mem_quatT hj2
  have hk := hmul _ unitK_mem_quatT hk2
  simp only [Quaternion.re_mul, Quaternion.coe_unitI, Quaternion.coe_unitJ, Quaternion.coe_unitK,
    mul_zero, sub_zero, mul_one] at hi hj hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hr with h | h <;> rw [h] <;> norm_num
  · rcases hi with h | h <;> nlinarith
  · rcases hj with h | h <;> nlinarith
  · rcases hk with h | h <;> nlinarith

/-- Standard Hurwitz tetrahedral generator `(1 + i + j + k) / 2` in `unitary ℍ[ℝ]`. -/
noncomputable def tetGen : unitary ℍ[ℝ] :=
  ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by
    rw [Quaternion.normSq_def']; norm_num)⟩

@[simp] theorem coe_tetGen : (tetGen : ℍ[ℝ]) = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ := (rfl)

private lemma tetGen_mem_quatT : tetGen ∈ Quaternion.binaryTetrahedralSubgroup := by
  have hex : ∃ q : Quaternion.binaryTetrahedralSubgroup,
      Quaternion.binaryTetrahedralCubicHom q ≠ 1 ∧ (q.1 : ℍ[ℝ]).re = 1 / 2 := by
    by_contra hall; push Not at hall
    have hsum := Quaternion.sum_binaryTetrahedralSubgroup_cubic_re
      (fun (c : Multiplicative (ZMod 3)) (r : ℝ) ↦
        if c = Multiplicative.ofAdd 1 ∧ r = 1 / 2 then (1 : ℕ) else 0)
    have h0 : (∑ g : Quaternion.binaryTetrahedralSubgroup,
        if Quaternion.binaryTetrahedralCubicHom g = Multiplicative.ofAdd 1 ∧
          (g.1 : ℍ[ℝ]).re = 1 / 2 then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun ⟨hc, hr⟩ ↦ by
        have hne : Quaternion.binaryTetrahedralCubicHom g ≠ 1 := fun h1 ↦ by
          rw [h1] at hc; revert hc; decide
        exact absurd hr (hall g hne)
    rw [hsum] at h0; norm_num at h0
  obtain ⟨q, hne, hre⟩ := hex
  obtain ⟨_, hi, hj, hk⟩ := quatT_sq_coords_of_cubic_ne_one hne
  have hsign (x : ℝ) (hx : x ^ 2 = 1 / 4) : x = 1 / 2 ∨ x = -1 / 2 := by
    have : (x - 1 / 2) * (x + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hb := hsign _ hi; have hc := hsign _ hj; have hd := hsign _ hk
  let q₁ : unitary ℍ[ℝ] := if 0 < (q.1 : ℍ[ℝ]).imI * (q.1 : ℍ[ℝ]).imJ * (q.1 : ℍ[ℝ]).imK
    then q.1 else q.1⁻¹
  have hq₁_mem : q₁ ∈ Quaternion.binaryTetrahedralSubgroup := by
    dsimp only [q₁]; split_ifs; exacts [q.2, inv_mem q.2]
  have hq₁_re : (q₁ : ℍ[ℝ]).re = 1 / 2 := by
    dsimp only [q₁]; split_ifs
    · exact hre
    · rw [← Unitary.star_eq_inv, Unitary.coe_star, Quaternion.re_star]; exact hre
  have hq₁_pos : 0 < (q₁ : ℍ[ℝ]).imI * (q₁ : ℍ[ℝ]).imJ * (q₁ : ℍ[ℝ]).imK := by
    dsimp only [q₁]; split_ifs with hp
    · exact hp
    · rw [← Unitary.star_eq_inv, Unitary.coe_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star]
      rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd <;>
        simp [hb, hc, hd] at hp ⊢ <;> norm_num at *
  have him : (q₁ : ℍ[ℝ]).imI ^ 2 = 1 / 4 ∧ (q₁ : ℍ[ℝ]).imJ ^ 2 = 1 / 4 ∧
      (q₁ : ℍ[ℝ]).imK ^ 2 = 1 / 4 := by
    dsimp only [q₁]; split_ifs
    · exact ⟨hi, hj, hk⟩
    · simp [← Unitary.star_eq_inv, hi, hj, hk]
  have hi' := hsign _ him.1
  have hj' := hsign _ him.2.1
  have hk' := hsign _ him.2.2
  have hconj_eq (u : unitary ℍ[ℝ]) (hu : u ∈ Quaternion.binaryTetrahedralSubgroup)
      (heq : u * q₁ * u⁻¹ = tetGen) : tetGen ∈ Quaternion.binaryTetrahedralSubgroup :=
    heq ▸ mul_mem (mul_mem hu hq₁_mem) (inv_mem hu)
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;> rcases hk' with hk' | hk'
  · exact hconj_eq 1 (one_mem _)
      (Subtype.ext <| by ext <;> simp [coe_tetGen, hq₁_re, hi', hj', hk'])
  · exfalso; rw [hi', hj', hk'] at hq₁_pos; norm_num at hq₁_pos
  · exfalso; rw [hi', hj', hk'] at hq₁_pos; norm_num at hq₁_pos
  · exact hconj_eq Quaternion.unitI unitI_mem_quatT (Subtype.ext <| by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [coe_tetGen, hq₁_re, hi', hj', hk'] <;> norm_num)
  · exfalso; rw [hi', hj', hk'] at hq₁_pos; norm_num at hq₁_pos
  · exact hconj_eq Quaternion.unitJ unitJ_mem_quatT (Subtype.ext <| by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [coe_tetGen, hq₁_re, hi', hj', hk'] <;> norm_num)
  · exact hconj_eq Quaternion.unitK unitK_mem_quatT (Subtype.ext <| by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      ext <;> simp [coe_tetGen, hq₁_re, hi', hj', hk'] <;> norm_num)
  · exfalso; rw [hi', hj', hk'] at hq₁_pos; norm_num at hq₁_pos

private def axisSignSubgroup : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∀ j : Fin 3, ∃ k : Fin 3,
    (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = Pi.single k 1 ∨
    (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = -Pi.single k 1}
  one_mem' j := ⟨j, Or.inl (one_mulVec _)⟩
  mul_mem' {R₁ R₂} h₁ h₂ j := by
    obtain ⟨k, hk⟩ := h₂ j
    obtain ⟨l, hl⟩ := h₁ k
    refine ⟨l, ?_⟩
    rw [Submonoid.coe_mul, ← mulVec_mulVec]
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · left; rw [hk, hl]
    · right; rw [hk, hl]
    · right; rw [hk, mulVec_neg, hl]
    · left; rw [hk, mulVec_neg, hl, neg_neg]
  inv_mem' {R} h j := by
    let f : Fin 3 → Fin 3 := fun a ↦ (h a).choose
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
      have h₁ := (h a₁).choose_spec
      have h₂ := (h a₂).choose_spec
      change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₁ 1 = Pi.single (f a₁) 1 ∨
        (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₁ 1 = -Pi.single (f a₁) 1 at h₁
      change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₂ 1 = Pi.single (f a₂) 1 ∨
        (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₂ 1 = -Pi.single (f a₂) 1 at h₂
      rw [heq] at h₁
      by_contra hne
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · have h0 := congrFun (so3_mulVec_injective R (h₁.trans h₂.symm)) a₁; simp [hne] at h0
      · have heq' : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₁ 1 =
            (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single a₂ 1) := by
          rw [mulVec_neg, h₂, neg_neg, h₁]
        have h0 := congrFun (so3_mulVec_injective R heq') a₁; simp [hne] at h0
      · have heq' : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a₁ 1 =
            (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single a₂ 1) := by
          rw [mulVec_neg, h₂, h₁]
        have h0 := congrFun (so3_mulVec_injective R heq') a₁; simp [hne] at h0
      · have h0 := congrFun (so3_mulVec_injective R (h₁.trans h₂.symm)) a₁; simp [hne] at h0
    obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 j
    refine ⟨a, ?_⟩
    have ha' := (h a).choose_spec
    change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a 1 = Pi.single (f a) 1 ∨
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single a 1 = -Pi.single (f a) 1 at ha'
    rw [ha] at ha'
    have hinv_act (v w : Fin 3 → ℝ) (hvw : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = w) :
        ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w = v := by
      rw [← hvw, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
        one_mulVec]
    rcases ha' with hvw | hvw
    · left; exact hinv_act _ _ hvw
    · right; rw [← neg_inj, ← mulVec_neg, neg_neg]; exact hinv_act _ _ hvw

private lemma toSO3_unitI_mem_axisSignSubgroup :
    toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI) ∈ axisSignSubgroup := by
  intro j; fin_cases j
  · exact ⟨0, Or.inr (by rw [toSO3_unitI_mulVec]; ext k; fin_cases k <;> simp)⟩
  · exact ⟨1, Or.inr (by rw [toSO3_unitI_mulVec]; ext k; fin_cases k <;> simp)⟩
  · exact ⟨2, Or.inl (by rw [toSO3_unitI_mulVec]; ext k; fin_cases k <;> simp)⟩

private lemma toSO3_unitJ_mem_axisSignSubgroup :
    toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) ∈ axisSignSubgroup := by
  intro j; fin_cases j
  · exact ⟨0, Or.inr (by rw [toSO3_unitJ_mulVec]; ext k; fin_cases k <;> simp)⟩
  · exact ⟨1, Or.inl (by rw [toSO3_unitJ_mulVec]; ext k; fin_cases k <;> simp)⟩
  · exact ⟨2, Or.inr (by rw [toSO3_unitJ_mulVec]; ext k; fin_cases k <;> simp)⟩

private lemma toSO3_quatT_mem_axisSignSubgroup {q : unitary ℍ[ℝ]}
    (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
    toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) ∈ axisSignSubgroup := by
  by_cases hc : Quaternion.binaryTetrahedralCubicHom ⟨q, hq⟩ = 1
  · have hq2 : q ∈ Quaternion.binaryDihedralUnitarySubgroup 2 := by
      change (⟨q, hq⟩ : Quaternion.binaryTetrahedralSubgroup) ∈
        (Quaternion.binaryDihedralUnitarySubgroup 2).subgroupOf Quaternion.binaryTetrahedralSubgroup
      rw [← Quaternion.ker_binaryTetrahedralCubicHom]
      exact hc
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2] at hq2
    suffices hs : ∀ r ∈ Subgroup.closure {Quaternion.binaryDihedralUnitaryRotation 2,
        Quaternion.unitJ},
        toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup r) ∈ axisSignSubgroup from hs q hq2
    intro r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · have h1 : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by ext <;> simp
        exact h1 ▸ toSO3_unitI_mem_axisSignSubgroup
      · exact toSO3_unitJ_mem_axisSignSubgroup
    | one => simp [map_one, one_mem]
    | mul a b _ _ iha ihb => simp only [map_mul]; exact mul_mem iha ihb
    | inv a _ iha => simp only [map_inv]; exact inv_mem iha
  · obtain ⟨ha, hb, hc', hd⟩ := quatT_sq_coords_of_cubic_ne_one hc
    let a := (q : ℍ[ℝ]).re; let b := (q : ℍ[ℝ]).imI
    let c := (q : ℍ[ℝ]).imJ; let d := (q : ℍ[ℝ]).imK
    have hcoord : ∀ y : Fin 3 → ℝ,
        ((toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) =
          ![(a^2 - b^2 - c^2 + d^2)*y 0 + 2*(c*d + a*b)*y 1 + 2*(b*d - a*c)*y 2,
            2*(c*d - a*b)*y 0 + (a^2 - b^2 + c^2 - d^2)*y 1 + 2*(b*c + a*d)*y 2,
            2*(b*d + a*c)*y 0 + 2*(b*c - a*d)*y 1 + (a^2 + b^2 - c^2 - d^2)*y 2] := fun y ↦ by
      apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]
      ext <;> simp <;> ring
    have hpair (x y : ℝ) (hxy : x * y = 0) (hsq : x ^ 2 + y ^ 2 = 1) :
        (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
      rcases mul_eq_zero.mp hxy with hx0 | hy0
      · rw [hx0, zero_pow two_ne_zero, zero_add] at hsq
        rcases sq_eq_one_iff.mp hsq with hy1 | hy1 <;> simp [hx0, hy1]
      · rw [hy0, zero_pow two_ne_zero, add_zero] at hsq
        rcases sq_eq_one_iff.mp hsq with hx1 | hx1 <;> simp [hx1, hy0]
    intro j
    rw [hcoord]
    fin_cases j
    · have h0 : a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 = 0 := by linarith
      have hxy : (2 * (c * d - a * b)) * (2 * (b * d + a * c)) = 0 := by
        linear_combination 4 * b * c * (hd - ha) + 4 * a * d * (hc' - hb)
      have hsq : (2 * (c * d - a * b)) ^ 2 + (2 * (b * d + a * c)) ^ 2 = 1 := by
        rw [show (2 * (c * d - a * b)) ^ 2 + (2 * (b * d + a * c)) ^ 2 =
          4 * (c ^ 2 + b ^ 2) * (d ^ 2 + a ^ 2) by ring, ha, hb, hc', hd]; norm_num
      rcases hpair _ _ hxy hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨1, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨1, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨2, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨2, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
    · have h0 : a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = 0 := by linarith
      have hxy : (2 * (c * d + a * b)) * (2 * (b * c - a * d)) = 0 := by
        linear_combination 4 * b * d * (hc' - ha) + 4 * a * c * (hb - hd)
      have hsq : (2 * (c * d + a * b)) ^ 2 + (2 * (b * c - a * d)) ^ 2 = 1 := by
        rw [show (2 * (c * d + a * b)) ^ 2 + (2 * (b * c - a * d)) ^ 2 =
          4 * (c ^ 2 + a ^ 2) * (d ^ 2 + b ^ 2) by ring, ha, hb, hc', hd]; norm_num
      rcases hpair _ _ hxy hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨0, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨2, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨2, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
    · have h0 : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 0 := by linarith
      have hxy : (2 * (b * d - a * c)) * (2 * (b * c + a * d)) = 0 := by
        linear_combination 4 * c * d * (hb - ha) + 4 * a * b * (hd - hc')
      have hsq : (2 * (b * d - a * c)) ^ 2 + (2 * (b * c + a * d)) ^ 2 = 1 := by
        rw [show (2 * (b * d - a * c)) ^ 2 + (2 * (b * c + a * d)) ^ 2 =
          4 * (b ^ 2 + a ^ 2) * (d ^ 2 + c ^ 2) by ring, ha, hb, hc', hd]; norm_num
      rcases hpair _ _ hxy hsq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨0, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨1, Or.inl (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩
      · exact ⟨1, Or.inr (by ext i; fin_cases i <;> simp [h0, h1, h2])⟩

private lemma so3OctahedralSubgroup_le_axisSignSubgroup :
    so3OctahedralSubgroup ≤ axisSignSubgroup := by
  rw [so3OctahedralSubgroup_def]
  rintro _ ⟨g, hgO, rfl⟩
  rw [binaryOctahedralSubgroup_def] at hgO
  obtain ⟨q, hq, rfl⟩ := hgO
  have hoct : toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.octahedralGen) ∈
      axisSignSubgroup := by
    intro j; fin_cases j
    · exact ⟨1, Or.inr (by rw [toSO3_octahedralGen_mulVec]; ext k; fin_cases k <;> simp)⟩
    · exact ⟨0, Or.inl (by rw [toSO3_octahedralGen_mulVec]; ext k; fin_cases k <;> simp)⟩
    · exact ⟨2, Or.inl (by rw [toSO3_octahedralGen_mulVec]; ext k; fin_cases k <;> simp)⟩
  rcases Quaternion.mem_binaryOctahedralSubgroup_iff.mp hq with hT | hO
  · exact toSO3_quatT_mem_axisSignSubgroup hT
  · rw [show q = (q * Quaternion.octahedralGen⁻¹) * Quaternion.octahedralGen by group,
      map_mul, map_mul]
    exact mul_mem (toSO3_quatT_mem_axisSignSubgroup hO) hoct

/-- Vertices of the standard regular tetrahedron inscribed in `[-1, 1]³`. -/
def tetVec : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

@[simp] theorem tetVec_zero : tetVec 0 = ![1, 1, 1] := (rfl)

@[simp] theorem tetVec_one : tetVec 1 = ![1, -1, -1] := (rfl)

@[simp] theorem tetVec_two : tetVec 2 = ![-1, 1, -1] := (rfl)

@[simp] theorem tetVec_three : tetVec 3 = ![-1, -1, 1] := (rfl)

private lemma tetVec_pair_ne {i j : Fin 4} (hij : i ≠ j) :
    tetVec i ≠ tetVec j ∧ tetVec i ≠ -tetVec j := by
  have hprod (a : Fin 4) : tetVec a 0 * tetVec a 1 * tetVec a 2 = 1 := by
    fin_cases a <;> simp
  refine ⟨?_, fun h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
           simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, tetVec_zero,
             tetVec_one, tetVec_two, tetVec_three, Matrix.cons_val_zero,
             Matrix.cons_val_one] at h0 h1
           linarith)
  · have hi := hprod i
    have hj := hprod j
    rw [h] at hi
    simp only [Pi.neg_apply] at hi
    linarith

private lemma tetVec_mem_of_pm_one {w : Fin 3 → ℝ}
    (hw : ∀ k : Fin 3, w k = 1 ∨ w k = -1) :
    ∃ j : Fin 4, w = tetVec j ∨ w = -tetVec j := by
  have hmk : ∀ (j : Fin 4) (s0 s1 s2 : ℝ), w 0 = s0 → w 1 = s1 → w 2 = s2 →
      (-tetVec j) 0 = s0 → (-tetVec j) 1 = s1 → (-tetVec j) 2 = s2 → w = -tetVec j := by
    intro j s0 s1 s2 h0 h1 h2 g0 g1 g2
    ext k; fin_cases k
    · exact h0.trans g0.symm
    · exact h1.trans g1.symm
    · exact h2.trans g2.symm
  rcases hw 0 with h0 | h0 <;> rcases hw 1 with h1 | h1 <;> rcases hw 2 with h2 | h2
  · exact ⟨0, Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])⟩
  · exact ⟨3, Or.inr (hmk 3 1 1 (-1) h0 h1 h2 (by simp) (by simp) (by simp))⟩
  · exact ⟨2, Or.inr (hmk 2 1 (-1) 1 h0 h1 h2 (by simp) (by simp) (by simp))⟩
  · exact ⟨1, Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])⟩
  · exact ⟨1, Or.inr (hmk 1 (-1) 1 1 h0 h1 h2 (by simp) (by simp) (by simp))⟩
  · exact ⟨2, Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])⟩
  · exact ⟨3, Or.inl (by ext k; fin_cases k <;> simp [h0, h1, h2])⟩
  · exact ⟨0, Or.inr (hmk 0 (-1) (-1) (-1) h0 h1 h2 (by simp) (by simp) (by simp))⟩

private lemma axisSign_perm_diag {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : R ∈ axisSignSubgroup) (i : Fin 4) :
    ∃! j : Fin 4, (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = tetVec j ∨
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = -tetVec j := by
  have hinv := inv_mem hR
  have hcoord (k : Fin 3) :
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i) k = 1 ∨
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i) k = -1 := by
    obtain ⟨m, hm⟩ := hinv k
    have hRT : ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      rw [← Matrix.star_eq_inv]; rfl
    have hdot : ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i) k =
        (((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1) ⬝ᵥ tetVec i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hRT, Matrix.transpose_apply,
        Pi.single_apply]
      fin_cases k <;> simp
    rw [hdot]
    have ht (m : Fin 3) : tetVec i m = 1 ∨ tetVec i m = -1 := by
      fin_cases i <;> fin_cases m <;> simp [tetVec]
    rcases hm with hm | hm <;> rw [hm]
    · simp only [single_dotProduct, one_mul]; exact ht m
    · simp only [neg_dotProduct, single_dotProduct, one_mul]
      rcases ht m with h | h <;> [right; left] <;> linarith
  obtain ⟨j, hj⟩ := tetVec_mem_of_pm_one hcoord
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  have hp := tetVec_pair_ne hne
  rcases hj' with h1 | h1 <;> rcases hj with h2 | h2
  · exact hp.1 (h1.symm.trans h2)
  · exact hp.2 (h1.symm.trans h2)
  · exact hp.2 (neg_eq_iff_eq_neg.mp (h2.symm.trans h1).symm)
  · exact hp.1 (neg_injective (h1.symm.trans h2))

private lemma axisSign_perm_diag_injective {R : specialOrthogonalGroup (Fin 3) ℝ}
    (hR : R ∈ axisSignSubgroup) :
    Function.Injective fun i : Fin 4 ↦ (axisSign_perm_diag hR i).choose := fun i₁ i₂ heq ↦ by
  let f : Fin 4 → Fin 4 := fun i ↦ (axisSign_perm_diag hR i).choose
  change f i₁ = f i₂ at heq
  have h₁ := (axisSign_perm_diag hR i₁).choose_spec.1
  have h₂ := (axisSign_perm_diag hR i₂).choose_spec.1
  change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i₁ = tetVec (f i₁) ∨
    (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i₁ = -tetVec (f i₁) at h₁
  change (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i₂ = tetVec (f i₂) ∨
    (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i₂ = -tetVec (f i₂) at h₂
  rw [heq] at h₁
  by_contra hne
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (tetVec_pair_ne hne).1 (so3_mulVec_injective R (h₁.trans h₂.symm))
  · have heq' : R.1 *ᵥ tetVec i₁ = R.1 *ᵥ (-tetVec i₂) := by rw [mulVec_neg, h₂, neg_neg, h₁]
    exact (tetVec_pair_ne hne).2 (so3_mulVec_injective R heq')
  · have heq' : R.1 *ᵥ tetVec i₁ = R.1 *ᵥ (-tetVec i₂) := by rw [mulVec_neg, h₂, h₁]
    exact (tetVec_pair_ne hne).2 (so3_mulVec_injective R heq')
  · exact (tetVec_pair_ne hne).1 (so3_mulVec_injective R (h₁.trans h₂.symm))

private noncomputable def so3OctahedralToPermHom : so3OctahedralSubgroup →* Equiv.Perm (Fin 4) where
  toFun R := Equiv.ofBijective
    (fun i ↦ (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R.2) i).choose)
    (Finite.injective_iff_bijective.mp
      (axisSign_perm_diag_injective (so3OctahedralSubgroup_le_axisSignSubgroup R.2)))
  map_one' := Equiv.ext fun i ↦
    ((axisSign_perm_diag (one_mem _) i).choose_spec.2 i (Or.inl (one_mulVec _))).symm
  map_mul' R₁ R₂ := Equiv.ext fun i ↦ by
    let j₂ := (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R₂.2) i).choose
    let j₁ := (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R₁.2) j₂).choose
    have h2 := (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R₂.2) i).choose_spec.1
    have h1 :=
      (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R₁.2) j₂).choose_spec.1
    change (R₂.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = tetVec j₂ ∨
      (R₂.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = -tetVec j₂ at h2
    change (R₁.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec j₂ = tetVec j₁ ∨
      (R₁.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec j₂ = -tetVec j₁ at h1
    have hmul : (↑(R₁ * R₂ : so3OctahedralSubgroup) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i =
        tetVec j₁ ∨
        (↑(R₁ * R₂ : so3OctahedralSubgroup) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i =
        -tetVec j₁ := by
      rw [Subgroup.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec]
      rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
      · left; rw [h2, h1]
      · right; rw [h2, h1]
      · right; rw [h2, mulVec_neg, h1]
      · left; rw [h2, mulVec_neg, h1, neg_neg]
    exact
      ((axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup (R₁ * R₂).2) i).choose_spec.2
        j₁ hmul).symm

private lemma so3OctahedralToPermHom_injective : Function.Injective so3OctahedralToPermHom := by
  rw [injective_iff_map_eq_one]
  intro R hR
  have hdiag (i : Fin 4) : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = tetVec i ∨
      (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = -tetVec i := by
    have h := (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R.2) i).choose_spec.1
    have hi : (axisSign_perm_diag (so3OctahedralSubgroup_le_axisSignSubgroup R.2) i).choose = i :=
      DFunLike.congr_fun hR i
    rwa [hi] at h
  let s : Fin 4 → ℝ := fun i ↦
    if (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = tetVec i then 1 else -1
  have hs (i : Fin 4) : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = s i • tetVec i := by
    rcases hdiag i with h | h
    · simp [s, h]
    · have hne : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i ≠ tetVec i := fun heq ↦ by
        have ht0 := congrFun (h.symm.trans heq) 0
        fin_cases i <;> norm_num at ht0
      simp [s, h]
  have hsum_tet : ∑ i : Fin 4, tetVec i = 0 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_four, tetVec]
  have hsum : ∑ i : Fin 4, s i • tetVec i = 0 := by
    simp_rw [← hs, ← mulVec_sum, hsum_tet, mulVec_zero]
  have hs0 : s 0 = s 1 ∧ s 0 = s 2 ∧ s 0 = s 3 := by
    have c0 := congrFun hsum 0; have c1 := congrFun hsum 1; have c2 := congrFun hsum 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four, tetVec,
      Pi.zero_apply] at c0 c1 c2
    norm_num at c0 c1 c2; exact ⟨by linarith, by linarith, by linarith⟩
  have hmul_e (j : Fin 3) : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 =
      s 0 • Pi.single j 1 := by
    have heq : (2 : ℝ) • Pi.single j 1 = tetVec 0 + tetVec (Fin.succ j) := by
      fin_cases j <;> ext k <;> fin_cases k <;> simp [tetVec] <;> norm_num
    have hmul2 : (2 : ℝ) • ((R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1) =
        (2 : ℝ) • (s 0 • Pi.single j 1) := by
      rw [← mulVec_smul, heq, mulVec_add, hs 0, hs (Fin.succ j)]
      have hss : s (Fin.succ j) = s 0 := by
        fin_cases j
        · exact hs0.1.symm
        · exact hs0.2.1.symm
        · exact hs0.2.2.symm
      rw [hss, ← smul_add, ← heq, smul_comm]
    exact smul_right_injective (Fin 3 → ℝ) (by norm_num) hmul2
  have hRmat : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) = s 0 • 1 :=
    Matrix.ext_of_mulVec_single fun j ↦ by
      rw [hmul_e j, Matrix.mulVec_single_one]
      ext k; simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp R.1.2).2
  rw [hRmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
  have hs1 : s 0 = 1 := by
    have hsq : s 0 ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    nlinarith [pow_succ (s 0) 2]
  exact Subtype.ext (Subtype.ext (by rw [hRmat, hs1, one_smul]; rfl))

/-- **Isomorphism `so3OctahedralSubgroup ≃* Equiv.Perm (Fin 4)`**. -/
noncomputable def so3OctahedralEquivPermFinFour : so3OctahedralSubgroup ≃* Equiv.Perm (Fin 4) :=
  let _ := Fintype.ofFinite so3OctahedralSubgroup
  MulEquiv.ofBijective so3OctahedralToPermHom
    ((Fintype.bijective_iff_injective_and_card so3OctahedralToPermHom).mpr
      ⟨so3OctahedralToPermHom_injective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_so3OctahedralSubgroup,
          Nat.card_perm, Nat.card_fin]; decide⟩)

/-- `so3DihedralSubgroup 2` is a subgroup of `so3TetrahedralSubgroup`. -/
theorem so3DihedralSubgroup_two_le_so3Tetrahedral :
    so3DihedralSubgroup 2 ≤ so3TetrahedralSubgroup := by
  rw [so3DihedralSubgroup_def, so3TetrahedralSubgroup_def]
  exact Subgroup.map_mono binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup

/-- `so3TetrahedralSubgroup` is a subgroup of `so3OctahedralSubgroup`. -/
theorem so3TetrahedralSubgroup_le_so3Octahedral :
    so3TetrahedralSubgroup ≤ so3OctahedralSubgroup := by
  rw [so3TetrahedralSubgroup_def, so3OctahedralSubgroup_def]
  exact Subgroup.map_mono binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup

private lemma image_so3Tetrahedral_eq_alternating :
    (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).map
      so3OctahedralEquivPermFinFour.toMonoidHom = alternatingGroup (Fin 4) := by
  refine Equiv.Perm.eq_alternatingGroup_of_index_eq_two ?_
  have he1 := Nat.card_congr (Subgroup.equivMapOfInjective
    (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup)
    so3OctahedralEquivPermFinFour.toMonoidHom so3OctahedralEquivPermFinFour.injective).symm.toEquiv
  have he2 := Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    so3TetrahedralSubgroup_le_so3Octahedral).toEquiv
  have hcard : Nat.card ((so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).map
      so3OctahedralEquivPermFinFour.toMonoidHom) = 12 := by
    rw [he1, he2, natCard_so3TetrahedralSubgroup]
  have hmul := ((so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).map
    so3OctahedralEquivPermFinFour.toMonoidHom).card_mul_index
  rw [hcard, Nat.card_perm, Nat.card_fin, show (4 : ℕ).factorial = 24 by decide] at hmul
  omega

/-- **Isomorphism `so3TetrahedralSubgroup ≃* alternatingGroup (Fin 4)`**. -/
noncomputable def so3TetrahedralEquivAlternatingFinFour :
    so3TetrahedralSubgroup ≃* alternatingGroup (Fin 4) :=
  (Subgroup.subgroupOfEquivOfLe so3TetrahedralSubgroup_le_so3Octahedral).symm.trans
    ((Subgroup.equivMapOfInjective (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup)
      so3OctahedralEquivPermFinFour.toMonoidHom so3OctahedralEquivPermFinFour.injective).trans
      (MulEquiv.subgroupCongr image_so3Tetrahedral_eq_alternating))

/-- Normality of `so3TetrahedralSubgroup` in `so3OctahedralSubgroup`. -/
instance so3TetrahedralSubgroup_normal_so3Octahedral :
    (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).Normal := by
  have hidx : (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).index = 2 := by
    have hmul := (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        so3TetrahedralSubgroup_le_so3Octahedral).toEquiv,
      natCard_so3TetrahedralSubgroup, natCard_so3OctahedralSubgroup] at hmul
    omega
  exact Subgroup.normal_of_index_eq_two hidx

private noncomputable def so3OctahedralAxesHom : so3OctahedralSubgroup →* Equiv.Perm (Fin 3) where
  toFun R := Equiv.ofBijective
    (fun j ↦ (so3OctahedralSubgroup_le_axisSignSubgroup R.2 j).choose)
    (Finite.injective_iff_bijective.mp fun j₁ j₂ heq ↦ by
      let f : Fin 3 → Fin 3 := fun j ↦ (so3OctahedralSubgroup_le_axisSignSubgroup R.2 j).choose
      change f j₁ = f j₂ at heq
      have h₁ := (so3OctahedralSubgroup_le_axisSignSubgroup R.2 j₁).choose_spec
      have h₂ := (so3OctahedralSubgroup_le_axisSignSubgroup R.2 j₂).choose_spec
      change (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₁ 1 = Pi.single (f j₁) 1 ∨
        (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₁ 1 = -Pi.single (f j₁) 1 at h₁
      change (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₂ 1 = Pi.single (f j₂) 1 ∨
        (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₂ 1 = -Pi.single (f j₂) 1 at h₂
      rw [heq] at h₁
      by_contra hne
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · have h0 := congrFun (so3_mulVec_injective R.1 (h₁.trans h₂.symm)) j₁; simp [hne] at h0
      · have heq' : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₁ 1 =
            (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single j₂ 1) := by
          rw [mulVec_neg, h₂, neg_neg, h₁]
        have h0 := congrFun (so3_mulVec_injective R.1 heq') j₁; simp [hne] at h0
      · have heq' : (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j₁ 1 =
            (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single j₂ 1) := by
          rw [mulVec_neg, h₂, h₁]
        have h0 := congrFun (so3_mulVec_injective R.1 heq') j₁; simp [hne] at h0
      · have h0 := congrFun (so3_mulVec_injective R.1 (h₁.trans h₂.symm)) j₁; simp [hne] at h0)
  map_one' := Equiv.ext fun j ↦ by
    let f : Fin 3 → Fin 3 := fun j ↦
      (so3OctahedralSubgroup_le_axisSignSubgroup (1 : so3OctahedralSubgroup).2 j).choose
    change f j = j
    have h :=
      (so3OctahedralSubgroup_le_axisSignSubgroup (1 : so3OctahedralSubgroup).2 j).choose_spec
    change _ *ᵥ Pi.single j 1 = Pi.single (f j) 1 ∨
      _ *ᵥ Pi.single j 1 = -Pi.single (f j) 1 at h
    by_contra hne
    rcases h with h | h <;> have hc := congrFun h j <;> simp [Pi.single_apply] at hc
    · exact hne hc.symm
    · split_ifs at hc <;> norm_num at hc
  map_mul' R₁ R₂ := Equiv.ext fun j ↦ by
    let k₂ := (so3OctahedralSubgroup_le_axisSignSubgroup R₂.2 j).choose
    let k₁ := (so3OctahedralSubgroup_le_axisSignSubgroup R₁.2 k₂).choose
    let k₃ := (so3OctahedralSubgroup_le_axisSignSubgroup (R₁ * R₂).2 j).choose
    change k₃ = k₁
    have h2 := (so3OctahedralSubgroup_le_axisSignSubgroup R₂.2 j).choose_spec
    have h1 := (so3OctahedralSubgroup_le_axisSignSubgroup R₁.2 k₂).choose_spec
    change (R₂.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = Pi.single k₂ 1 ∨
      (R₂.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = -Pi.single k₂ 1 at h2
    change (R₁.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k₂ 1 = Pi.single k₁ 1 ∨
      (R₁.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k₂ 1 = -Pi.single k₁ 1 at h1
    have hmul : (↑(R₁ * R₂ : so3OctahedralSubgroup) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 =
        Pi.single k₁ 1 ∨
        (↑(R₁ * R₂ : so3OctahedralSubgroup) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 =
        -Pi.single k₁ 1 := by
      rw [Subgroup.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec]
      rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
      · left; rw [h2, h1]
      · right; rw [h2, h1]
      · right; rw [h2, mulVec_neg, h1]
      · left; rw [h2, mulVec_neg, h1, neg_neg]
    have hboth := (so3OctahedralSubgroup_le_axisSignSubgroup (R₁ * R₂).2 j).choose_spec
    change _ *ᵥ Pi.single j 1 = Pi.single k₃ 1 ∨
      _ *ᵥ Pi.single j 1 = -Pi.single k₃ 1 at hboth
    by_contra hne
    rcases hboth with hb | hb <;> rcases hmul with hm | hm <;>
      have hc := congrFun (hb.symm.trans hm) k₃ <;>
      simp only [Pi.single_apply, Pi.neg_apply, ↓reduceIte] at hc
    · split_ifs at hc with h
      · exact hne h
      · norm_num at hc
    · split_ifs at hc <;> norm_num at hc
    · split_ifs at hc <;> norm_num at hc
    · split_ifs at hc with h
      · exact hne h
      · norm_num at hc

private lemma ker_so3OctahedralAxesHom :
    so3OctahedralAxesHom.ker = (so3DihedralSubgroup 2).subgroupOf so3OctahedralSubgroup := by
  have hle : (so3DihedralSubgroup 2).subgroupOf so3OctahedralSubgroup ≤
      so3OctahedralAxesHom.ker := by
    intro R hR
    rw [Subgroup.mem_subgroupOf, so3DihedralSubgroup_def] at hR
    obtain ⟨g, hg, hgR⟩ := hR
    have hrot : binaryDihedralRotation 2 = Quaternion.unitaryEquivSpecialUnitaryGroup
        Quaternion.unitI := by
      apply Subtype.ext
      rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitI,
        coe_binaryDihedralRotation_eq_toComplexMatrix]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hweyl : weylElement⁻¹ = Quaternion.unitaryEquivSpecialUnitaryGroup
        Quaternion.unitJ := by
      apply Subtype.ext
      rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitJ,
        coe_weylElement_inv_eq_toComplexMatrix]
    let D : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
      { carrier := {M | ∀ k : Fin 3, (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1 =
          Pi.single k 1 ∨ (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1 = -Pi.single k 1}
        one_mem' := fun k ↦ Or.inl (one_mulVec _)
        mul_mem' := fun {A B} hA hB k ↦ by
          rw [Submonoid.coe_mul, ← mulVec_mulVec]
          rcases hB k with h | h <;> rcases hA k with h' | h'
          · left; rw [h, h']
          · right; rw [h, h']
          · right; rw [h, mulVec_neg, h']
          · left; rw [h, mulVec_neg, h', neg_neg]
        inv_mem' := fun {A} hA k ↦ by
          have hi (v w : Fin 3 → ℝ) (hvw : (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v = w) :
              ((A⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
                Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w = v := by
            rw [← hvw, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
              one_mulVec]
          rcases hA k with h | h
          · left; exact hi _ _ h
          · right; rw [← neg_inj, ← mulVec_neg, neg_neg]; exact hi _ _ h }
    have hD : R.1 ∈ D := by
      rw [← hgR]
      have hg' : g ∈ Subgroup.closure {binaryDihedralRotation 2, weylElement⁻¹} :=
        binaryDihedralSubgroup_eq_closure 2 ▸ hg
      suffices hs : ∀ r ∈ Subgroup.closure {binaryDihedralRotation 2, weylElement⁻¹},
          toSO3 r ∈ D from hs g hg'
      intro r hr
      induction hr using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [hrot]; intro k; fin_cases k <;> [right; right; left] <;>
            (ext m; rw [toSO3_unitI_mulVec]; fin_cases m <;> simp)
        · rw [hweyl]; intro k; fin_cases k <;> [right; left; right] <;>
            (ext m; rw [toSO3_unitJ_mulVec]; fin_cases m <;> simp)
      | one => simp [map_one, one_mem]
      | mul a b _ _ iha ihb => simp only [map_mul]; exact mul_mem iha ihb
      | inv a _ iha => simp only [map_inv]; exact inv_mem iha
    rw [MonoidHom.mem_ker]
    apply Equiv.ext fun k ↦ ?_
    let f : Fin 3 → Fin 3 := fun j ↦ (so3OctahedralSubgroup_le_axisSignSubgroup R.2 j).choose
    change f k = k
    have hboth := (so3OctahedralSubgroup_le_axisSignSubgroup R.2 k).choose_spec
    change _ *ᵥ Pi.single k 1 = Pi.single (f k) 1 ∨
      _ *ᵥ Pi.single k 1 = -Pi.single (f k) 1 at hboth
    by_contra hne
    rcases hboth with hb | hb <;> rcases hD k with hd | hd <;>
      have hc := congrFun (hb.symm.trans hd) k <;> simp [Pi.single_apply] at hc
    · exact hne hc.symm
    · split_ifs at hc <;> norm_num at hc
    · split_ifs at hc <;> norm_num at hc
    · exact hne hc.symm
  have hker_le : Nat.card so3OctahedralAxesHom.ker ≤ 4 := by
    let f : so3OctahedralAxesHom.ker → Bool × Bool × Bool := fun R ↦
      (decide ((R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1),
       decide ((R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1),
       decide ((R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1))
    have hdiag (R : so3OctahedralAxesHom.ker) (k : Fin 3) :
        (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1 = Pi.single k 1 ∨
        (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1 = -Pi.single k 1 := by
      have h := (so3OctahedralSubgroup_le_axisSignSubgroup R.1.2 k).choose_spec
      have hk : (so3OctahedralSubgroup_le_axisSignSubgroup R.1.2 k).choose = k :=
        DFunLike.congr_fun R.2 k
      rwa [hk] at h
    have himg : ∀ R : so3OctahedralAxesHom.ker, f R ∈
        ({(true, true, true), (true, false, false), (false, true, false), (false, false, true)} :
          Finset (Bool × Bool × Bool)) := fun R ↦ by
      have hc (k : Fin 3) : (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1 ∨
          (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = -1 := by
        rcases hdiag R k with h | h <;> have h' := congrFun h k <;>
          simp only [Matrix.mulVec_single_one, col_apply, Pi.single_eq_same, Pi.neg_apply] at h' <;>
          [left; right] <;> exact h'
      have hoff (j k : Fin 3) (hjk : j ≠ k) : (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) j k = 0 := by
        rcases hdiag R k with h | h <;> have h' := congrFun h j <;>
          simpa [Matrix.mulVec_single_one, hjk] using h'
      have hdet := (Matrix.mem_specialOrthogonalGroup_iff.mp R.1.1.2).2
      rw [Matrix.det_fin_three] at hdet
      simp only [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide),
        hoff 1 2 (by decide), hoff 2 0 (by decide), hoff 2 1 (by decide), mul_zero, zero_mul,
        add_zero, sub_zero] at hdet
      rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2
      · simp [f, h0, h1, h2]
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · simp [f, h0, h1, h2]; norm_num
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
      · simp [f, h0, h1, h2]; norm_num
      · simp [f, h0, h1, h2]; norm_num
      · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
    have hinj : Function.Injective f := fun R₁ R₂ heq ↦ by
      have h_entry (k : Fin 3) : (R₁.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k =
          (R₂.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k := by
        have hc (R : so3OctahedralAxesHom.ker) :
            (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1 ∨
            (R.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = -1 := by
          rcases hdiag R k with h | h <;> have h' := congrFun h k <;>
            simp only [Matrix.mulVec_single_one, col_apply, Pi.single_eq_same,
              Pi.neg_apply] at h' <;> [left; right] <;> exact h'
        have hbool (h1 : (R₁.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1)
            (h2 : (R₂.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = -1) : False := by
          have hb : (decide ((R₁.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1)) =
              (decide ((R₂.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1)) := by
            fin_cases k
            · exact congrArg Prod.fst heq
            · exact congrArg (fun p ↦ p.2.1) heq
            · exact congrArg (fun p ↦ p.2.2) heq
          rw [h1, h2] at hb; norm_num at hb
        rcases hc R₁ with h1 | h1 <;> rcases hc R₂ with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd (hbool h1 h2) False.elim
        · exact absurd (by
            have hb : (decide ((R₁.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1)) =
                (decide ((R₂.1.1 : Matrix (Fin 3) (Fin 3) ℝ) k k = 1)) := by
              fin_cases k
              · exact congrArg Prod.fst heq
              · exact congrArg (fun p ↦ p.2.1) heq
              · exact congrArg (fun p ↦ p.2.2) heq
            rw [h1, h2] at hb; norm_num at hb) False.elim
        · exact h1.trans h2.symm
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      refine Matrix.ext_of_mulVec_single fun k ↦ ?_
      rcases hdiag R₁ k with h1 | h1 <;> rcases hdiag R₂ k with h2 | h2
      · rw [h1, h2]
      · have := h_entry k; have c1 := congrFun h1 k; have c2 := congrFun h2 k
        simp only [Matrix.mulVec_single_one, col_apply, Pi.single_eq_same, Pi.neg_apply] at c1 c2
        linarith
      · have := h_entry k; have c1 := congrFun h1 k; have c2 := congrFun h2 k
        simp only [Matrix.mulVec_single_one, col_apply, Pi.single_eq_same, Pi.neg_apply] at c1 c2
        linarith
      · rw [h1, h2]
    let g : so3OctahedralAxesHom.ker →
        ({(true, true, true), (true, false, false), (false, true, false), (false, false, true)} :
          Finset (Bool × Bool × Bool)) := fun R ↦ ⟨f R, himg R⟩
    have hginj : Function.Injective g := fun _ _ h ↦ hinj (congrArg Subtype.val h)
    have hle' := Nat.card_le_card_of_injective g hginj
    have h4 : Nat.card ({(true, true, true), (true, false, false), (false, true, false),
        (false, false, true)} : Finset (Bool × Bool × Bool)) = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    exact hle'.trans h4.le
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (so3DihedralSubgroup_two_le_so3Tetrahedral.trans
    so3TetrahedralSubgroup_le_so3Octahedral)).toEquiv, natCard_so3DihedralSubgroup 2]
  exact hker_le

/-- Normality of `so3DihedralSubgroup 2` in `so3OctahedralSubgroup`. -/
instance so3DihedralSubgroup_two_normal_so3Octahedral :
    ((so3DihedralSubgroup 2).subgroupOf so3OctahedralSubgroup).Normal := by
  rw [← ker_so3OctahedralAxesHom]; infer_instance

/-- Normality of `so3DihedralSubgroup 2` in `so3TetrahedralSubgroup`. -/
instance so3DihedralSubgroup_two_normal_so3Tetrahedral :
    ((so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup).Normal := by
  have h : (so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup =
      ((so3DihedralSubgroup 2).subgroupOf so3OctahedralSubgroup).comap
        (Subgroup.inclusion so3TetrahedralSubgroup_le_so3Octahedral) := by
    ext R; rfl
  rw [h]; exact Subgroup.Normal.comap inferInstance _

/-- Quotient isomorphism `O / T ≃* Multiplicative (ZMod 2)`. -/
noncomputable def so3OctahedralQuotTetrahedralEquiv :
    so3OctahedralSubgroup ⧸ so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup ≃*
      Multiplicative (ZMod 2) := by
  have hindex : (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup).index = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup)
    rw [natCard_so3OctahedralSubgroup, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      so3TetrahedralSubgroup_le_so3Octahedral).toEquiv, natCard_so3TetrahedralSubgroup] at h
    rw [Subgroup.index_eq_card]; omega
  have hcyc := isCyclic_of_prime_card (p := 2) hindex
  exact mulEquivOfCyclicCardEq (by
    rw [← Subgroup.index_eq_card, hindex, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod] :
      Nat.card (so3OctahedralSubgroup ⧸
        so3TetrahedralSubgroup.subgroupOf so3OctahedralSubgroup) =
        Nat.card (Multiplicative (ZMod 2)))

/-- Quotient isomorphism `O / V₄ ≃* Equiv.Perm (Fin 3)`. -/
noncomputable def so3OctahedralQuotDihedralEquiv :
    so3OctahedralSubgroup ⧸ (so3DihedralSubgroup 2).subgroupOf so3OctahedralSubgroup ≃*
      Equiv.Perm (Fin 3) := by
  have hsurj : Function.Surjective so3OctahedralAxesHom := by
    have hq_card : Nat.card (so3OctahedralSubgroup ⧸ so3OctahedralAxesHom.ker) = 6 := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup so3OctahedralAxesHom.ker
      nth_rw 2 [ker_so3OctahedralAxesHom] at h
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (so3DihedralSubgroup_two_le_so3Tetrahedral.trans
            so3TetrahedralSubgroup_le_so3Octahedral)).toEquiv,
        natCard_so3DihedralSubgroup 2, natCard_so3OctahedralSubgroup] at h
      omega
    have hrange_card : Nat.card so3OctahedralAxesHom.range = 6 := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange so3OctahedralAxesHom).toEquiv,
        hq_card]
    have htop : so3OctahedralAxesHom.range = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [hrange_card, Nat.card_perm, Nat.card_fin]; decide)
    exact MonoidHom.range_eq_top.mp htop
  exact (QuotientGroup.quotientMulEquivOfEq ker_so3OctahedralAxesHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective so3OctahedralAxesHom hsurj)

/-- Quotient isomorphism `T / V₄ ≃* Multiplicative (ZMod 3)`. -/
noncomputable def so3TetrahedralQuotDihedralEquiv :
    so3TetrahedralSubgroup ⧸ (so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup ≃*
      Multiplicative (ZMod 3) := by
  have hindex : ((so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup).index = 3 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup)
    rw [natCard_so3TetrahedralSubgroup, Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      so3DihedralSubgroup_two_le_so3Tetrahedral).toEquiv, natCard_so3DihedralSubgroup 2] at h
    rw [Subgroup.index_eq_card]; omega
  have hcyc := isCyclic_of_prime_card (p := 3) hindex
  exact mulEquivOfCyclicCardEq (by
    rw [← Subgroup.index_eq_card, hindex, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod] :
      Nat.card (so3TetrahedralSubgroup ⧸
        (so3DihedralSubgroup 2).subgroupOf so3TetrahedralSubgroup) =
        Nat.card (Multiplicative (ZMod 3)))

private lemma normal_comap_of_normal_quotient {A B : Subgroup SU2}
    {A' B' : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    [hNorm : (A'.subgroupOf B').Normal] (hA : A'.comap toSO3 = A)
    (hB : B'.comap toSO3 = B) : (A.subgroupOf B).Normal := by
  let φ : B →* B' := MonoidHom.codRestrict (toSO3.comp B.subtype) B' fun g ↦
    (SetLike.ext_iff.mp hB g.1).mpr g.2
  let ψ : B →* (B' ⧸ A'.subgroupOf B') := (QuotientGroup.mk' (A'.subgroupOf B')).comp φ
  have hker : ψ.ker = A.subgroupOf B := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (⟨toSO3 g, _⟩ : B') = 1 ↔ g ∈ A
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ← hA, Subgroup.mem_comap]
  rw [← hker]; infer_instance

private noncomputable def liftSubgroupQuotient {A B : Subgroup SU2}
    {A' B' : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    [hNorm : (A'.subgroupOf B').Normal] (hA : A'.comap toSO3 = A)
    (hB : B'.comap toSO3 = B) :
    let _ := normal_comap_of_normal_quotient hA hB
    (B ⧸ A.subgroupOf B) ≃* (B' ⧸ A'.subgroupOf B') := by
  let _ := normal_comap_of_normal_quotient hA hB
  let φ : B →* B' := MonoidHom.codRestrict (toSO3.comp B.subtype) B' fun g ↦
    (SetLike.ext_iff.mp hB g.1).mpr g.2
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨g, rfl⟩ := toSO3_surjective y
    exact ⟨⟨g, hB ▸ hy⟩, rfl⟩
  let ψ : B →* (B' ⧸ A'.subgroupOf B') := (QuotientGroup.mk' (A'.subgroupOf B')).comp φ
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ_surj
  have hker : ψ.ker = A.subgroupOf B := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (⟨toSO3 g, _⟩ : B') = 1 ↔ g ∈ A
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ← hA, Subgroup.mem_comap]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-- Normality of `binaryTetrahedralSubgroup` in `binaryOctahedralSubgroup`. -/
instance binaryTetrahedralSubgroup_normal_binaryOctahedral :
    (binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup).Normal :=
  normal_comap_of_normal_quotient comap_toSO3_so3TetrahedralSubgroup
    comap_toSO3_so3OctahedralSubgroup

/-- Normality of `binaryDihedralSubgroup 2` in `binaryOctahedralSubgroup`. -/
instance binaryDihedralSubgroup_two_normal_binaryOctahedral :
    ((binaryDihedralSubgroup 2).subgroupOf binaryOctahedralSubgroup).Normal :=
  normal_comap_of_normal_quotient (comap_toSO3_so3DihedralSubgroup 2)
    comap_toSO3_so3OctahedralSubgroup

/-- Normality of `binaryDihedralSubgroup 2` in `binaryTetrahedralSubgroup`. -/
instance binaryDihedralSubgroup_two_normal_binaryTetrahedral :
    ((binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup).Normal :=
  normal_comap_of_normal_quotient (comap_toSO3_so3DihedralSubgroup 2)
    comap_toSO3_so3TetrahedralSubgroup

/-- Quotient isomorphism `O* / T* ≃* Multiplicative (ZMod 2)`. -/
noncomputable def binaryOctahedralQuotTetrahedralEquiv :
    binaryOctahedralSubgroup ⧸ binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup ≃*
      Multiplicative (ZMod 2) :=
  (liftSubgroupQuotient comap_toSO3_so3TetrahedralSubgroup
    comap_toSO3_so3OctahedralSubgroup).trans so3OctahedralQuotTetrahedralEquiv

/-- Quotient isomorphism `T* / Q₈ ≃* Multiplicative (ZMod 3)`. -/
noncomputable def binaryTetrahedralQuotDihedralEquiv :
    binaryTetrahedralSubgroup ⧸
      (binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup ≃*
      Multiplicative (ZMod 3) :=
  (liftSubgroupQuotient (comap_toSO3_so3DihedralSubgroup 2)
    comap_toSO3_so3TetrahedralSubgroup).trans so3TetrahedralQuotDihedralEquiv

/-- Quotient isomorphism `O* / Q₈ ≃* Equiv.Perm (Fin 3)`. -/
noncomputable def binaryOctahedralQuotDihedralEquiv :
    binaryOctahedralSubgroup ⧸
      (binaryDihedralSubgroup 2).subgroupOf binaryOctahedralSubgroup ≃* Equiv.Perm (Fin 3) :=
  (liftSubgroupQuotient (comap_toSO3_so3DihedralSubgroup 2)
    comap_toSO3_so3OctahedralSubgroup).trans so3OctahedralQuotDihedralEquiv

end PolyhedralTower

/-! ### 2. Abelianizations of Binary Polyhedral Subgroups -/

section Abelianizations

/-- For every `m ≥ 1`, the abelianization of `binaryDihedralSubgroup m` has cardinality `4`. -/
@[simp] theorem natCard_abelianization_binaryDihedralSubgroup (m : ℕ) [NeZero m] :
    Nat.card (Group.Abelianization (binaryDihedralSubgroup m)) = 4 := by
  rw [Nat.card_congr (MulEquiv.abelianizationCongr (binaryDihedralEquiv m).symm).toEquiv]
  rcases Nat.even_or_odd m with hm | hm
  · rw [Nat.card_congr (QuaternionGroup.abelianizationEvenMulEquiv hm).toEquiv,
      Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [Nat.card_congr (QuaternionGroup.abelianizationOddMulEquiv hm).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma binaryDihedral_two_le_commutator_binaryTetrahedral :
    (binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup ≤
      commutator binaryTetrahedralSubgroup := by
  have hmem_T (q : unitary ℍ[ℝ]) (hq : q ∈ Quaternion.binaryTetrahedralSubgroup) :
      Quaternion.unitaryEquivSpecialUnitaryGroup q ∈ binaryTetrahedralSubgroup := by
    rw [binaryTetrahedralSubgroup_def]; exact ⟨q, hq, rfl⟩
  let uI : binaryTetrahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI, hmem_T _ unitI_mem_quatT⟩
  let uJ : binaryTetrahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ, hmem_T _ unitJ_mem_quatT⟩
  let uK : binaryTetrahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitK, hmem_T _ unitK_mem_quatT⟩
  let uT : binaryTetrahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup tetGen, hmem_T _ tetGen_mem_quatT⟩
  have hcomm_eq (a b c : binaryTetrahedralSubgroup)
      (h : (Quaternion.unitaryEquivSpecialUnitaryGroup.symm a.1 : ℍ[ℝ]) *
        (Quaternion.unitaryEquivSpecialUnitaryGroup.symm b.1 : ℍ[ℝ]) *
        star (Quaternion.unitaryEquivSpecialUnitaryGroup.symm a.1 : ℍ[ℝ]) *
        star (Quaternion.unitaryEquivSpecialUnitaryGroup.symm b.1 : ℍ[ℝ]) =
        (Quaternion.unitaryEquivSpecialUnitaryGroup.symm c.1 : ℍ[ℝ])) : ⁅a, b⁆ = c := by
    apply Subtype.ext; apply Quaternion.unitaryEquivSpecialUnitaryGroup.symm.injective
    apply Subtype.ext
    simpa only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
      Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star] using h
  have hcI : ⁅uT, uI⁆ = uK := hcomm_eq uT uI uK (by
    simp only [uT, uI, uK, MulEquiv.symm_apply_apply, coe_tetGen, Quaternion.coe_unitI,
      Quaternion.coe_unitK]
    ext <;> simp; norm_num)
  have hcJ : ⁅uT, uJ⁆ = uI := hcomm_eq uT uJ uI (by
    simp only [uT, uJ, uI, MulEquiv.symm_apply_apply, coe_tetGen, Quaternion.coe_unitJ,
      Quaternion.coe_unitI]
    ext <;> simp; norm_num)
  have hcK : ⁅uT, uK⁆ = uJ := hcomm_eq uT uK uJ (by
    simp only [uT, uK, uJ, MulEquiv.symm_apply_apply, coe_tetGen, Quaternion.coe_unitK,
      Quaternion.coe_unitJ]
    ext <;> simp; norm_num)
  have hI_mem : uI ∈ commutator binaryTetrahedralSubgroup :=
    hcJ ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hJ_mem : uJ ∈ commutator binaryTetrahedralSubgroup :=
    hcK ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hrot : binaryDihedralRotation 2 = uI.1 := by
    apply Subtype.ext
    rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitI,
      coe_binaryDihedralRotation_eq_toComplexMatrix]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hweyl : weylElement⁻¹ = uJ.1 := by
    apply Subtype.ext
    rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitJ,
      coe_weylElement_inv_eq_toComplexMatrix]
  intro g hg
  rw [Subgroup.mem_subgroupOf, binaryDihedralSubgroup_eq_closure 2] at hg
  have hmap : Subgroup.closure {binaryDihedralRotation 2, weylElement⁻¹} ≤
      (commutator binaryTetrahedralSubgroup).map binaryTetrahedralSubgroup.subtype := by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff, hrot, hweyl]
    exact ⟨⟨uI, hI_mem, rfl⟩, ⟨uJ, hJ_mem, rfl⟩⟩
  rcases hmap hg with ⟨r, hr, hrg⟩
  exact (Subtype.ext hrg) ▸ hr

theorem commutator_binaryTetrahedralSubgroup_eq :
    commutator binaryTetrahedralSubgroup =
      (binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup := by
  refine le_antisymm ?_ binaryDihedral_two_le_commutator_binaryTetrahedral
  have hcomm : IsMulCommutative (binaryTetrahedralSubgroup ⧸
      (binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup) :=
    ⟨⟨fun a b ↦ by
      apply binaryTetrahedralQuotDihedralEquiv.injective; rw [map_mul, map_mul, mul_comm]⟩⟩
  let qHom := QuotientGroup.mk' ((binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup)
  have hle := Group.Abelianization.commutator_le_ker qHom
  rwa [QuotientGroup.ker_mk'] at hle

/-- The abelianization of `binaryTetrahedralSubgroup` has cardinality `3`. -/
@[simp] theorem natCard_abelianization_binaryTetrahedralSubgroup :
    Nat.card (Group.Abelianization binaryTetrahedralSubgroup) = 3 := by
  let e : Group.Abelianization binaryTetrahedralSubgroup ≃* Multiplicative (ZMod 3) :=
    (QuotientGroup.quotientMulEquivOfEq commutator_binaryTetrahedralSubgroup_eq).trans
      binaryTetrahedralQuotDihedralEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma subgroup_eq_of_q8_lt_le_tet {G : Type*} [Group G]
    {Q8 T K : Subgroup G} [Finite T] (hQ8K : Q8 ≤ K) (hKT : K ≤ T)
    (hQ8card : Nat.card Q8 = 8) (hTcard : Nat.card T = 24)
    {x : G} (hxK : x ∈ K) (hxQ8 : x ∉ Q8) : T ≤ K := by
  have hfinK : Finite K :=
    Finite.of_injective (Subgroup.inclusion hKT) (Subgroup.inclusion_injective _)
  have hdvd1 : 8 ∣ Nat.card K := hQ8card ▸ Subgroup.card_dvd_of_le hQ8K
  have hdvd2 : Nat.card K ∣ 24 := hTcard ▸ Subgroup.card_dvd_of_le hKT
  obtain ⟨k, hk⟩ := hdvd1
  have hk24 : k ∣ 3 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 8)).mp (hk ▸ hdvd2)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hk24 with hk1 | hk3
  · exfalso
    have hK8 : Nat.card K = 8 := by rw [hk, hk1, mul_one]
    have heq : Q8 = K := Subgroup.eq_of_le_of_card_ge hQ8K (by rw [hQ8card, hK8])
    exact hxQ8 (heq ▸ hxK)
  · have hK24 : Nat.card K = 24 := by rw [hk, hk3]
    exact (Subgroup.eq_of_le_of_card_ge hKT (by rw [hTcard, hK24])).symm.le

private lemma q8_le_commutator_of_tet_le {G : Subgroup SU2}
    (hTG : binaryTetrahedralSubgroup ≤ G) :
    (binaryDihedralSubgroup 2).subgroupOf G ≤ commutator G := by
  let inc : binaryTetrahedralSubgroup →* G := Subgroup.inclusion hTG
  have h1 : ((binaryDihedralSubgroup 2).subgroupOf binaryTetrahedralSubgroup).map inc ≤
      (commutator binaryTetrahedralSubgroup).map inc :=
    Subgroup.map_mono binaryDihedral_two_le_commutator_binaryTetrahedral
  have h2 : (commutator binaryTetrahedralSubgroup).map inc ≤ commutator G := by
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  intro g hg
  have hgT : g.1 ∈ binaryTetrahedralSubgroup :=
    binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup hg
  exact h2 (h1 ⟨⟨g.1, hgT⟩, hg, rfl⟩)

private lemma not_mem_quatQ8_of_re_eq {q : unitary ℍ[ℝ]}
    (hre : (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2) :
    q ∉ Quaternion.binaryDihedralUnitarySubgroup 2 := by
  intro hq2
  have heval : ∀ (r₀ : ℝ) (hr₀ : r₀ = 1 / 2 ∨ r₀ = -1 / 2),
      ∑ g : Quaternion.binaryDihedralUnitarySubgroup 2,
        (if (g.1 : ℍ[ℝ]).re = r₀ then (1 : ℕ) else 0) = 0 := fun r₀ hr₀ ↦ by
    rw [Quaternion.sum_binaryDihedralUnitarySubgroup_re 2
      (fun r ↦ if r = r₀ then (1 : ℕ) else 0)]
    have hsum4 : ∑ x ∈ Finset.range (2 * 2),
        (if Real.cos (Real.pi * x / ((2 : ℕ) : ℝ)) = r₀ then (1 : ℕ) else 0) = 0 := by
      rw [show 2 * 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      have hc0 : Real.cos (Real.pi * (0 : ℕ) / ((2 : ℕ) : ℝ)) = 1 := by simp
      have hc1 : Real.cos (Real.pi * (1 : ℕ) / ((2 : ℕ) : ℝ)) = 0 := by
        simp [Real.cos_pi_div_two]
      have hc2 : Real.cos (Real.pi * (2 : ℕ) / ((2 : ℕ) : ℝ)) = -1 := by simp
      have hc3 : Real.cos (Real.pi * (3 : ℕ) / ((2 : ℕ) : ℝ)) = 0 := by
        rw [show Real.pi * ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by
            push_cast; ring,
          Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rcases hr₀ with rfl | rfl <;> rw [hc0, hc1, hc2, hc3] <;> norm_num
    rcases hr₀ with rfl | rfl <;> (rw [hsum4]; norm_num)
  rcases hre with h | h
  · have hpos : 1 ≤ ∑ g : Quaternion.binaryDihedralUnitarySubgroup 2,
        if (g.1 : ℍ[ℝ]).re = 1 / 2 then (1 : ℕ) else 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨q, hq2⟩ : Quaternion.binaryDihedralUnitarySubgroup 2))).trans'
        (by simp [h])
    have h0 := heval (1 / 2) (Or.inl rfl); omega
  · have hpos : 1 ≤ ∑ g : Quaternion.binaryDihedralUnitarySubgroup 2,
        if (g.1 : ℍ[ℝ]).re = -1 / 2 then (1 : ℕ) else 0 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨q, hq2⟩ : Quaternion.binaryDihedralUnitarySubgroup 2))).trans'
        (by simp [h])
    have h0 := heval (-1 / 2) (Or.inr rfl); omega

private lemma not_mem_binaryDihedral_two_of_re_eq {q : unitary ℍ[ℝ]}
    (hre : (q : ℍ[ℝ]).re = 1 / 2 ∨ (q : ℍ[ℝ]).re = -1 / 2) :
    Quaternion.unitaryEquivSpecialUnitaryGroup q ∉ binaryDihedralSubgroup 2 := fun hmem ↦
  not_mem_quatQ8_of_re_eq hre (by rwa [Quaternion.mem_binaryDihedralUnitarySubgroup_iff])

theorem commutator_binaryOctahedralSubgroup_eq :
    commutator binaryOctahedralSubgroup =
      binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup := by
  have hle : commutator binaryOctahedralSubgroup ≤
      binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup := by
    have hcomm : IsMulCommutative (binaryOctahedralSubgroup ⧸
        binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup) :=
      ⟨⟨fun a b ↦ by
        apply binaryOctahedralQuotTetrahedralEquiv.injective; rw [map_mul, map_mul, mul_comm]⟩⟩
    let qHom := QuotientGroup.mk' (binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup)
    have h := Group.Abelianization.commutator_le_ker qHom
    rwa [QuotientGroup.ker_mk'] at h
  refine le_antisymm hle ?_
  have hmem_O (q : unitary ℍ[ℝ]) (hq : q ∈ Quaternion.binaryOctahedralSubgroup) :
      Quaternion.unitaryEquivSpecialUnitaryGroup q ∈ binaryOctahedralSubgroup := by
    rw [binaryOctahedralSubgroup_def]; exact ⟨q, hq, rfl⟩
  let uO : binaryOctahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.octahedralGen,
      hmem_O _ Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩
  let uT : binaryOctahedralSubgroup :=
    ⟨Quaternion.unitaryEquivSpecialUnitaryGroup tetGen,
      hmem_O _ (Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup tetGen_mem_quatT)⟩
  have hcomm_mem : ⁅uO, uT⁆ ∈ commutator binaryOctahedralSubgroup :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let q_comm : unitary ℍ[ℝ] := Quaternion.unitaryEquivSpecialUnitaryGroup.symm ⁅uO, uT⁆.1
  have hre : (q_comm : ℍ[ℝ]).re = 1 / 2 := by
    simp only [q_comm, Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def, map_mul, map_inv,
      MulEquiv.symm_apply_apply, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      uO, uT]
    simp [coe_tetGen]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hnotQ8 : ⁅uO, uT⁆ ∉ (binaryDihedralSubgroup 2).subgroupOf binaryOctahedralSubgroup := by
    intro hmem
    rw [Subgroup.mem_subgroupOf,
      ← show Quaternion.unitaryEquivSpecialUnitaryGroup q_comm = ⁅uO, uT⁆.1
        from Quaternion.unitaryEquivSpecialUnitaryGroup.apply_symm_apply _] at hmem
    exact not_mem_binaryDihedral_two_of_re_eq (Or.inl hre) hmem
  exact subgroup_eq_of_q8_lt_le_tet
    (q8_le_commutator_of_tet_le binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup) hle
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup.trans
        binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup)).toEquiv,
      natCard_binaryDihedralSubgroup 2])
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup).toEquiv,
      natCard_binaryTetrahedralSubgroup])
    hcomm_mem hnotQ8

/-- The abelianization of `binaryOctahedralSubgroup` has cardinality `2`. -/
@[simp] theorem natCard_abelianization_binaryOctahedralSubgroup :
    Nat.card (Group.Abelianization binaryOctahedralSubgroup) = 2 := by
  let e : Group.Abelianization binaryOctahedralSubgroup ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq commutator_binaryOctahedralSubgroup_eq).trans
      binaryOctahedralQuotTetrahedralEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The abelianization of `binaryIcosahedralSubgroup` is trivial (cardinality `1`). -/
@[simp] theorem natCard_abelianization_binaryIcosahedralSubgroup :
    Nat.card (Group.Abelianization binaryIcosahedralSubgroup) = 1 := by
  have hcomm : commutator binaryIcosahedralSubgroup = ⊤ := by
    rw [eq_top_iff]
    have hmem_I (q : unitary ℍ[ℝ]) (hq : q ∈ Quaternion.binaryIcosahedralSubgroup) :
        Quaternion.unitaryEquivSpecialUnitaryGroup q ∈ binaryIcosahedralSubgroup := by
      rw [binaryIcosahedralSubgroup_def]; exact ⟨q, hq, rfl⟩
    let t₀q : unitary ℍ[ℝ] := ⟨⟨-1 / 2, -1 / 2, 1 / 2, 1 / 2⟩,
      (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr (by rw [Quaternion.normSq_def']; norm_num)⟩
    have ht₀_mem_quatT : t₀q ∈ Quaternion.binaryTetrahedralSubgroup := by
      have heq : (-1) * (Quaternion.unitI * tetGen * Quaternion.unitI⁻¹) = t₀q := by
        apply Subtype.ext; rw [Submonoid.coe_mul, Unitary.coe_neg, OneMemClass.coe_one,
          neg_one_mul, Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv,
          Unitary.coe_star]
        ext <;> simp [coe_tetGen, t₀q] <;> norm_num
      exact heq ▸ mul_mem Quaternion.neg_one_mem_binaryTetrahedralSubgroup
        (mul_mem (mul_mem unitI_mem_quatT tetGen_mem_quatT) (inv_mem unitI_mem_quatT))
    let uI : binaryIcosahedralSubgroup :=
      ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitI,
        hmem_I _
          (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup unitI_mem_quatT)⟩
    let uG : binaryIcosahedralSubgroup :=
      ⟨Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.icosahedralGen,
        hmem_I _ Quaternion.icosahedralGen_mem_binaryIcosahedralSubgroup⟩
    let ut₀ : binaryIcosahedralSubgroup :=
      ⟨Quaternion.unitaryEquivSpecialUnitaryGroup t₀q,
        hmem_I _
          (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup ht₀_mem_quatT)⟩
    have hrel : ⁅uI, uG⁆ = ut₀ * uG ^ 2 := by
      apply Subtype.ext; apply Quaternion.unitaryEquivSpecialUnitaryGroup.symm.injective
      apply Subtype.ext
      simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, SubmonoidClass.coe_pow,
        map_mul, map_inv, map_pow, MulEquiv.symm_apply_apply, Submonoid.coe_mul,
        ← Unitary.star_eq_inv, Unitary.coe_star, uI, uG, ut₀]
      ext <;> simp [t₀q, sq] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
    have ht₀_cube : ut₀ ^ 3 = 1 := by
      apply Subtype.ext; apply Quaternion.unitaryEquivSpecialUnitaryGroup.symm.injective
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, map_pow, map_one,
        MulEquiv.symm_apply_apply, ut₀]
      ext <;> simp [pow_succ, t₀q] <;> norm_num
    have huG_five : uG ^ 5 = 1 := by
      apply Subtype.ext; apply Quaternion.unitaryEquivSpecialUnitaryGroup.symm.injective
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, map_pow, map_one,
        MulEquiv.symm_apply_apply, uG, Quaternion.icosahedralGen_pow_five]
    have hab_comm : Group.Abelianization.of (ut₀ * uG ^ 2) = 1 := by
      rw [← hrel, show Group.Abelianization.of ⁅uI, uG⁆ = 1 from by
        rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)]
    have hab_G : Group.Abelianization.of uG = 1 := by
      have h1 : Group.Abelianization.of ut₀ = (Group.Abelianization.of uG ^ 2)⁻¹ := by
        rw [map_mul, map_pow] at hab_comm; exact eq_inv_of_mul_eq_one_left hab_comm
      have h6 : (Group.Abelianization.of uG) ^ 6 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, ← _root_.inv_inj, ← inv_pow, ← h1, ← map_pow,
          ht₀_cube, map_one, inv_one]
      have h5 : (Group.Abelianization.of uG) ^ 5 = 1 := by rw [← map_pow, huG_five, map_one]
      have hmul : (Group.Abelianization.of uG) ^ 6 =
          (Group.Abelianization.of uG) ^ 5 * Group.Abelianization.of uG := by rw [← pow_succ]
      rw [h6, h5, one_mul] at hmul; exact hmul.symm
    have huG_mem : uG ∈ commutator binaryIcosahedralSubgroup := by
      rwa [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
    have hut₀_mem : ut₀ ∈ commutator binaryIcosahedralSubgroup := by
      have hcm : ⁅uI, uG⁆ ∈ commutator binaryIcosahedralSubgroup :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [hrel] at hcm; exact (mul_mem_cancel_right (pow_mem huG_mem 2)).mp hcm
    have hut₀_notQ8 : ut₀ ∉ (binaryDihedralSubgroup 2).subgroupOf binaryIcosahedralSubgroup :=
      fun hmem ↦ not_mem_binaryDihedral_two_of_re_eq (Or.inr rfl) hmem
    have hT_le : binaryTetrahedralSubgroup.subgroupOf binaryIcosahedralSubgroup ≤
        commutator binaryIcosahedralSubgroup := by
      have hinf := subgroup_eq_of_q8_lt_le_tet
        (Q8 := (binaryDihedralSubgroup 2).subgroupOf binaryIcosahedralSubgroup)
        (T := binaryTetrahedralSubgroup.subgroupOf binaryIcosahedralSubgroup)
        (K := commutator binaryIcosahedralSubgroup ⊓
          binaryTetrahedralSubgroup.subgroupOf binaryIcosahedralSubgroup)
        (le_inf (q8_le_commutator_of_tet_le binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup)
          (fun _ hx ↦ binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup hx))
        inf_le_right
        (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup.trans
            binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup)).toEquiv,
          natCard_binaryDihedralSubgroup 2])
        (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup).toEquiv,
          natCard_binaryTetrahedralSubgroup])
        ⟨hut₀_mem, by
          change (ut₀ : SU2) ∈ binaryTetrahedralSubgroup
          rw [binaryTetrahedralSubgroup_def]
          exact ⟨t₀q, ht₀_mem_quatT, rfl⟩⟩ hut₀_notQ8
      exact hinf.trans inf_le_left
    intro x _
    obtain ⟨g, hg⟩ := x
    rw [binaryIcosahedralSubgroup_def] at hg
    obtain ⟨q', hq', rfl⟩ := hg
    obtain ⟨t, ht, k, rfl⟩ := Quaternion.mem_binaryIcosahedralSubgroup_iff.mp hq'
    have hxt : (⟨Quaternion.unitaryEquivSpecialUnitaryGroup t,
        hmem_I _ (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup ht)⟩ :
        binaryIcosahedralSubgroup) ∈ commutator binaryIcosahedralSubgroup :=
      hT_le (by rw [Subgroup.mem_subgroupOf, binaryTetrahedralSubgroup_def]; exact ⟨t, ht, rfl⟩)
    have hxg : (⟨Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
          (t * Quaternion.icosahedralGen ^ (k : ℕ)),
        hmem_I _ (Quaternion.mem_binaryIcosahedralSubgroup_iff.mpr ⟨t, ht, k, rfl⟩)⟩ :
        binaryIcosahedralSubgroup) =
        ⟨Quaternion.unitaryEquivSpecialUnitaryGroup t,
          hmem_I _ (Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup ht)⟩ *
          uG ^ (k : ℕ) := by
      apply Subtype.ext; simp [uG]
    rw [hxg]; exact mul_mem hxt (pow_mem huG_mem _)
  have hsub : Subsingleton (Group.Abelianization binaryIcosahedralSubgroup) :=
    ⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr (hcomm ▸ Subgroup.mem_top _)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨1⟩⟩

/-- The generator `tetGen = (1 + i + j + k) / 2` together with `unitI, unitJ` generates
`Quaternion.binaryTetrahedralSubgroup`. -/
theorem binaryTetrahedralSubgroup_eq_closure_generators :
    Quaternion.binaryTetrahedralSubgroup =
      Subgroup.closure {Quaternion.unitI, Quaternion.unitJ, tetGen} := by
  let K := Subgroup.closure {Quaternion.unitI, Quaternion.unitJ, tetGen}
  have hKT : K ≤ Quaternion.binaryTetrahedralSubgroup := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [unitI_mem_quatT, unitJ_mem_quatT, tetGen_mem_quatT]
  have hQ8K : Quaternion.binaryDihedralUnitarySubgroup 2 ≤ K := by
    rw [Quaternion.binaryDihedralUnitarySubgroup_eq_closure 2, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · rw [show Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI by ext <;> simp]
      exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  have ht_notQ8 : tetGen ∉ Quaternion.binaryDihedralUnitarySubgroup 2 :=
    not_mem_quatQ8_of_re_eq (Or.inl rfl)
  exact le_antisymm (subgroup_eq_of_q8_lt_le_tet hQ8K hKT
    (Quaternion.natCard_binaryDihedralUnitarySubgroup 2)
    Quaternion.natCard_binaryTetrahedralSubgroup
    (Subgroup.subset_closure (by simp)) ht_notQ8) hKT

/-- Every element of `so3TetrahedralSubgroup` permutes the four cube diagonals
`tetVec 0, tetVec 1, tetVec 2, tetVec 3` without sign change. -/
theorem so3TetrahedralSubgroup_smul_tetVec (R : so3TetrahedralSubgroup) (i : Fin 4) :
    ∃ j : Fin 4, (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec i = tetVec j := by
  have htet : ∀ x : Fin 3 → ℝ,
      (toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup tetGen) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![x 1, x 2, x 0] := fun x ↦ by
    apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]
    ext <;> simp <;> ring
  let S : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    { carrier := {M | ∀ k : Fin 4, ∃ j : Fin 4, (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec k =
        tetVec j}
      one_mem' := fun k ↦ ⟨k, one_mulVec _⟩
      mul_mem' := fun {A B} hA hB k ↦ by
        obtain ⟨j, hj⟩ := hB k; obtain ⟨l, hl⟩ := hA j
        exact ⟨l, by rw [Submonoid.coe_mul, ← mulVec_mulVec, hj, hl]⟩
      inv_mem' := fun {A} hA k ↦ by
        let f : Fin 4 → Fin 4 := fun a ↦ (hA a).choose
        have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
          have h1 := (hA a₁).choose_spec; have h2 := (hA a₂).choose_spec
          change (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec a₁ = tetVec (f a₁) at h1
          rw [heq] at h1
          by_contra hne
          exact (tetVec_pair_ne hne).1 (so3_mulVec_injective A (h1.trans h2.symm))
        obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 k
        refine ⟨a, ?_⟩
        have ha' := (hA a).choose_spec
        change (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ tetVec a = tetVec (f a) at ha'
        rw [ha] at ha'
        rw [← ha', mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
          one_mulVec] }
  have hS : so3TetrahedralSubgroup ≤ S := by
    rw [so3TetrahedralSubgroup_def]
    rintro _ ⟨g, hg, rfl⟩
    rw [binaryTetrahedralSubgroup_def] at hg
    obtain ⟨q, hq, rfl⟩ := hg
    rw [binaryTetrahedralSubgroup_eq_closure_generators] at hq
    suffices hs : ∀ r ∈ Subgroup.closure {Quaternion.unitI, Quaternion.unitJ, tetGen},
        toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup r) ∈ S from hs q hq
    intro r hr
    induction hr using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · intro k; fin_cases k <;> [use 3; use 2; use 1; use 0] <;>
          (ext m; rw [toSO3_unitI_mulVec]; fin_cases m <;> simp)
      · intro k; fin_cases k <;> [use 2; use 3; use 0; use 1] <;>
          (ext m; rw [toSO3_unitJ_mulVec]; fin_cases m <;> simp)
      · intro k; fin_cases k <;> [use 0; use 3; use 1; use 2] <;>
          (ext m; rw [htet]; fin_cases m <;> simp)
    | one => simp [map_one, one_mem]
    | mul a b _ _ iha ihb => simp only [map_mul]; exact mul_mem iha ihb
    | inv a _ iha => simp only [map_inv]; exact inv_mem iha
  exact hS R.2 i

/-- Every element of `so3OctahedralSubgroup` maps standard basis vectors to signed standard basis
vectors. -/
theorem so3OctahedralSubgroup_smul_axis (R : so3OctahedralSubgroup) (j : Fin 3) :
    ∃ k : Fin 3, (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = Pi.single k 1 ∨
      (R.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1 = -Pi.single k 1 :=
  so3OctahedralSubgroup_le_axisSignSubgroup R.2 j

end Abelianizations

end TauCeti.SU2

end
