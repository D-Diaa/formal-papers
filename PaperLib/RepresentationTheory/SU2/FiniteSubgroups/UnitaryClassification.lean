module

public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.RotationClassification
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.PolyhedralTower

import Mathlib.GroupTheory.Sylow

/-!
# Classification of Finite Subgroups of $\mathrm{SU}(2)$

This module lifts the $\mathrm{SO}(3, \mathbb{R})$ conjugacy classification
(`TauCeti.SU2.so3_finite_subgroup_classification`) across the universal double cover
`TauCeti.SU2.toSO3 : SU2 →* specialOrthogonalGroup (Fin 3) ℝ` to classify every finite
subgroup of $\mathrm{SU}(2)$ up to $\mathrm{SU}(2)$-conjugacy (`ADE` classification):

1. **Uniqueness of the involution $-I \in \mathrm{SU}(2)$**
   (`TauCeti.SU2.sq_eq_one_iff_eq_one_or_spinNegOne`):
   `spinNegOne` is the unique element of order $2$ in $\mathrm{SU}(2)$, so every finite
   subgroup $G \le \mathrm{SU}(2)$ of even order contains `spinNegOne`
   (`TauCeti.SU2.spinNegOne_mem_of_even_card`).
2. **Complete $\mathrm{SU}(2)$ conjugacy classification**
   (`TauCeti.SU2.su2_finite_subgroup_classification`):
   every finite subgroup $G \le \mathrm{SU}(2)$ is $\mathrm{SU}(2)$-conjugate to one of
   `cyclicSubgroup n` ($n \ge 1$), `binaryDihedralSubgroup m` ($m \ge 2$),
   `binaryTetrahedralSubgroup`, `binaryOctahedralSubgroup`, or `binaryIcosahedralSubgroup`.
3. **ADE correspondence** (`TauCeti.SU2.ade_classification_su2_finite_subgroups`):
   upgrades the classification with the exact group cardinalities and abelianization
   cardinalities distinguishing the $A$, $D$, $E_6$, $E_7$, and $E_8$ families.

## Main declarations

* `TauCeti.SU2.sq_eq_one_iff_eq_one_or_spinNegOne`
* `TauCeti.SU2.spinNegOne_mem_of_even_card`
* `TauCeti.SU2.su2_finite_subgroup_classification`
* `TauCeti.SU2.ade_classification_su2_finite_subgroups`
-/

public section

open scoped Quaternion

namespace TauCeti.SU2

private lemma coe_spinNegOne_eq_unitary_neg_one :
    spinNegOne = Quaternion.unitaryEquivSpecialUnitaryGroup (-1) := by
  apply Subtype.ext
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Unitary.coe_neg, OneMemClass.coe_one,
    map_neg, map_one, coe_spinNegOne]

/-- In `SU2`, the only solutions to `g ^ 2 = 1` are `1` and `spinNegOne` (`-I`). -/
theorem sq_eq_one_iff_eq_one_or_spinNegOne (g : SU2) :
    g ^ 2 = 1 ↔ g = 1 ∨ g = spinNegOne := by
  constructor
  · intro hg
    let q : unitary ℍ[ℝ] := Quaternion.unitaryEquivSpecialUnitaryGroup.symm g
    have hq2 : q * q = 1 := by
      rw [← sq, ← map_pow, hg, map_one]
    have hq_star : q = star q := by
      have hmul : q * star q = 1 := mul_inv_cancel q
      calc q = q * (q * star q) := by rw [hmul, mul_one]
        _ = (q * q) * star q := (mul_assoc _ _ _).symm
        _ = star q := by rw [hq2, one_mul]
    have hval : (q : ℍ[ℝ]) = star (q : ℍ[ℝ]) := congrArg Subtype.val hq_star
    have himI : (q : ℍ[ℝ]).imI = 0 := by
      have h := congrArg (fun x : ℍ[ℝ] ↦ x.imI) hval
      rw [QuaternionAlgebra.imI_star] at h; linarith
    have himJ : (q : ℍ[ℝ]).imJ = 0 := by
      have h := congrArg (fun x : ℍ[ℝ] ↦ x.imJ) hval
      rw [QuaternionAlgebra.imJ_star] at h; linarith
    have himK : (q : ℍ[ℝ]).imK = 0 := by
      have h := congrArg (fun x : ℍ[ℝ] ↦ x.imK) hval
      rw [QuaternionAlgebra.imK_star] at h; linarith
    have hnorm : (q : ℍ[ℝ]).re ^ 2 = 1 := by
      have hn := (Quaternion.mem_unitary_iff_normSq_eq_one q.1).mp q.2
      rw [Quaternion.normSq_def', himI, himJ, himK] at hn
      nlinarith
    rcases sq_eq_one_iff.mp hnorm with hre | hre
    · left
      have hq1 : q = 1 := Subtype.ext (by ext <;> simp [hre, himI, himJ, himK])
      have := congrArg Quaternion.unitaryEquivSpecialUnitaryGroup hq1
      simpa [q] using this
    · right
      have hq1 : q = -1 := Subtype.ext (by
        ext
        · simpa [Unitary.coe_neg, OneMemClass.coe_one] using hre
        · simpa [Unitary.coe_neg, OneMemClass.coe_one] using himI
        · simpa [Unitary.coe_neg, OneMemClass.coe_one] using himJ
        · simpa [Unitary.coe_neg, OneMemClass.coe_one] using himK)
      have := congrArg Quaternion.unitaryEquivSpecialUnitaryGroup hq1
      dsimp only [q] at this
      rw [MulEquiv.apply_symm_apply] at this
      exact this.trans coe_spinNegOne_eq_unitary_neg_one.symm
  · rintro (rfl | rfl)
    · simp
    · apply Subtype.ext
      rw [SubmonoidClass.coe_pow, coe_spinNegOne, sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every finite subgroup `G ≤ SU2` of even order contains `spinNegOne` (`-I`). -/
theorem spinNegOne_mem_of_even_card {G : Subgroup SU2} [Finite G]
    (heven : 2 ∣ Nat.card G) : spinNegOne ∈ G := by
  let _ := Fintype.ofFinite G
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_eq_fintype_card] at heven
  obtain ⟨⟨g, hg⟩, hord⟩ := exists_prime_orderOf_dvd_card (G := G) 2 heven
  have hsq : g ^ 2 = 1 := by
    have h2 : (⟨g, hg⟩ : G) ^ 2 = 1 := by
      rw [← pow_orderOf_eq_one (⟨g, hg⟩ : G), hord]
    exact congrArg Subtype.val h2
  have hne : g ≠ 1 := fun h1 ↦ by
    have : (⟨g, hg⟩ : G) = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hord
    omega
  rcases (sq_eq_one_iff_eq_one_or_spinNegOne g).mp hsq with rfl | rfl
  · exact absurd rfl hne
  · exact hg

private lemma subgroup_eq_comap_of_ker_le {G : Subgroup SU2}
    (hneg : spinNegOne ∈ G) :
    G = (G.map toSO3).comap toSO3 := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_map]
  constructor
  · intro hg; exact ⟨g, hg, rfl⟩
  · rintro ⟨x, hx, hxg⟩
    have hker : g * x⁻¹ ∈ toSO3.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxg, mul_inv_cancel]
    rw [mem_ker_toSO3_iff] at hker
    rcases hker with h | h
    · have : g = x := eq_of_mul_inv_eq_one h
      rwa [this]
    · have : g = spinNegOne * x := eq_mul_of_mul_inv_eq h
      rw [this]; exact mul_mem hneg hx

private lemma odd_subgroup_of_cyclic_eq {G : Subgroup SU2} [Finite G]
    {n : ℕ} [NeZero n] (hG_le : G ≤ cyclicSubgroup (2 * n))
    (hcard : Nat.card G = n) : G = cyclicSubgroup n := by
  let _ := Fintype.ofFinite G
  have hsub : G ≤ cyclicSubgroup n := by
    intro g hg
    obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff (2 * n)).mp (hG_le hg)
    have hpow : torusHom (ZMod.toCircle j) ^ n = 1 := by
      have h1 : (⟨torusHom (ZMod.toCircle j), hg⟩ : G) ^ Fintype.card G = 1 := pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hcard] at h1
      exact congrArg Subtype.val h1
    have hcircle : ZMod.toCircle j ^ n = 1 := by
      rw [← map_pow] at hpow
      exact torusHom_injective (by simpa using hpow)
    have hcexp : Complex.exp ((2 * Real.pi * ((n * j.val : ℕ) : ℝ) / (2 * n : ℕ) : ℝ) *
        Complex.I) = 1 := by
      have h1 : ((ZMod.toCircle j : Circle) : ℂ) ^ n = 1 := congrArg Subtype.val hcircle
      rw [← ZMod.natCast_zmod_val j, ZMod.toCircle_natCast, ← Complex.exp_nat_mul] at h1
      convert h1 using 2; push_cast; ring
    rw [Complex.exp_eq_one_iff] at hcexp
    obtain ⟨k, hk⟩ := hcexp
    have hdvd : 2 * n ∣ n * j.val := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hre : (2 * Real.pi * ((n * j.val : ℕ) : ℝ) / (2 * n : ℕ) : ℝ) =
          k * (2 * Real.pi) := by
        have h' := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hk
        rw [mul_div_cancel_right₀ _ Complex.I_ne_zero,
          show (k : ℂ) * (2 * ↑Real.pi * Complex.I) = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
            by push_cast; ring,
          mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re, Complex.ofReal_re] at h'
        exact h'
      have hcast : ((n * j.val : ℕ) : ℝ) = ((k : ℝ) * (2 * n : ℕ)) := by
        field_simp [hn0, hpi] at hre ⊢; linarith
      have hk0 : 0 ≤ k := by
        have hnonneg : (0 : ℝ) ≤ (k : ℝ) * (2 * n : ℕ) := by
          rw [← hcast]; positivity
        exact (Int.cast_nonneg_iff (R := ℝ)).mp (nonneg_of_mul_nonneg_left hnonneg
          (Nat.cast_pos.mpr (mul_pos two_pos (NeZero.pos n))))
      lift k to ℕ using hk0
      exact ⟨k, by exact_mod_cast (by simpa [mul_comm] using hcast :
        ((n * j.val : ℕ) : ℝ) = ((2 * n * k : ℕ) : ℝ))⟩
    have h2 : 2 ∣ j.val := (Nat.mul_dvd_mul_iff_left (NeZero.pos n)).mp (by
      simpa [mul_comm] using hdvd)
    obtain ⟨m, hm⟩ := h2
    refine (mem_cyclicSubgroup_iff n).mpr ⟨(m : ZMod n), ?_⟩
    congr 1; apply Subtype.ext
    rw [← ZMod.natCast_zmod_val j, hm, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    congr 1; push_cast; field_simp
  exact Subgroup.eq_of_le_of_card_ge hsub (by rw [hcard, natCard_cyclicSubgroup n])

/-- **Complete conjugacy classification of finite subgroups of `SU2`**:
every finite subgroup `G ≤ SU2` is `SU2`-conjugate to one of `cyclicSubgroup n` (`n ≥ 1`),
`binaryDihedralSubgroup m` (`m ≥ 2`), `binaryTetrahedralSubgroup`, `binaryOctahedralSubgroup`,
or `binaryIcosahedralSubgroup`. -/
theorem su2_finite_subgroup_classification (G : Subgroup SU2) [Finite G] :
    ∃ u : SU2,
      (∃ (n : ℕ) (_ : NeZero n), G.map (MulAut.conj u).toMonoidHom = cyclicSubgroup n) ∨
      (∃ (m : ℕ) (_ : 2 ≤ m), let _ : NeZero m := ⟨by omega⟩
        G.map (MulAut.conj u).toMonoidHom = binaryDihedralSubgroup m) ∨
      G.map (MulAut.conj u).toMonoidHom = binaryTetrahedralSubgroup ∨
      G.map (MulAut.conj u).toMonoidHom = binaryOctahedralSubgroup ∨
      G.map (MulAut.conj u).toMonoidHom = binaryIcosahedralSubgroup := by
  let H := G.map toSO3
  have hfinH : Finite H :=
    Finite.of_surjective (fun g : G ↦ (⟨toSO3 g.1, g.1, g.2, rfl⟩ : H))
      fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨uSO, huSO⟩ := so3_finite_subgroup_classification H
  obtain ⟨u, rfl⟩ := toSO3_surjective uSO
  let G' := G.map (MulAut.conj u).toMonoidHom
  have hfinG' : Finite G' :=
    Finite.of_equiv G (Subgroup.equivMapOfInjective G _ (MulAut.conj u).injective).toEquiv
  have hmap_eq : G'.map toSO3 = H.map (MulAut.conj (toSO3 u)).toMonoidHom := by
    ext R
    simp only [G', H, Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨toSO3 g, ⟨g, hg, rfl⟩, by simp [map_mul, map_inv]⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨u * g * u⁻¹, ⟨g, hg, rfl⟩, by simp [map_mul, map_inv]⟩
  refine ⟨u, ?_⟩
  by_cases hneg : spinNegOne ∈ G'
  · have hcomap := subgroup_eq_comap_of_ker_le hneg
    rw [hmap_eq] at hcomap
    rcases huSO with ⟨n, hn, hC⟩ | ⟨m, hm, hD⟩ | hT | hO | hI
    · left; refine ⟨2 * n, inferInstance, ?_⟩
      change G' = cyclicSubgroup (2 * n)
      rw [hcomap, hC, comap_toSO3_so3CyclicSubgroup n]
    · right; left; refine ⟨m, hm, ?_⟩
      have : NeZero m := ⟨by omega⟩
      change G' = binaryDihedralSubgroup m
      rw [hcomap, hD, comap_toSO3_so3DihedralSubgroup m]
    · right; right; left
      change G' = binaryTetrahedralSubgroup
      rw [hcomap, hT, comap_toSO3_so3TetrahedralSubgroup]
    · right; right; right; left
      change G' = binaryOctahedralSubgroup
      rw [hcomap, hO, comap_toSO3_so3OctahedralSubgroup]
    · right; right; right; right
      change G' = binaryIcosahedralSubgroup
      rw [hcomap, hI, comap_toSO3_so3IcosahedralSubgroup]
  · have hG'_inj : Function.Injective (fun g : G' ↦ toSO3 g.1) := fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ by
      have hab' : toSO3 a = toSO3 b := hab
      have hker : a * b⁻¹ ∈ toSO3.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hab', mul_inv_cancel]
      rw [mem_ker_toSO3_iff] at hker
      rcases hker with h | h
      · exact Subtype.ext (eq_of_mul_inv_eq_one h)
      · exfalso; apply hneg
        have h1 : a * b⁻¹ = spinNegOne := h
        rw [← h1]
        exact mul_mem ha (inv_mem hb)
    have hcard_eq : Nat.card G' = Nat.card (G'.map toSO3) := by
      let f : G' → G'.map toSO3 := fun g ↦ ⟨toSO3 g.1, g.1, g.2, rfl⟩
      have hbij : Function.Bijective f :=
        ⟨fun a b hab ↦ hG'_inj (congrArg Subtype.val hab),
         fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩⟩
      exact Nat.card_congr (Equiv.ofBijective f hbij)
    rw [hmap_eq] at hcard_eq
    rcases huSO with ⟨n, hn, hC⟩ | ⟨m, hm, hD⟩ | hT | hO | hI
    · have hG'_le : G' ≤ cyclicSubgroup (2 * n) := by
        rw [← comap_toSO3_so3CyclicSubgroup n, ← hC, ← hmap_eq]
        intro g hg; exact ⟨g, hg, rfl⟩
      rw [hC, natCard_so3CyclicSubgroup n] at hcard_eq
      exact Or.inl ⟨n, hn, odd_subgroup_of_cyclic_eq hG'_le hcard_eq⟩
    · exfalso
      have : NeZero m := ⟨by omega⟩
      rw [hD, natCard_so3DihedralSubgroup m] at hcard_eq
      exact hneg (spinNegOne_mem_of_even_card ⟨m, hcard_eq⟩)
    · exfalso
      rw [hT, natCard_so3TetrahedralSubgroup] at hcard_eq
      exact hneg (spinNegOne_mem_of_even_card ⟨6, hcard_eq⟩)
    · exfalso
      rw [hO, natCard_so3OctahedralSubgroup] at hcard_eq
      exact hneg (spinNegOne_mem_of_even_card ⟨12, hcard_eq⟩)
    · exfalso
      rw [hI, natCard_so3IcosahedralSubgroup] at hcard_eq
      exact hneg (spinNegOne_mem_of_even_card ⟨30, hcard_eq⟩)

/-- **ADE classification of finite subgroups of `SU2`**: every finite subgroup `G ≤ SU2` is
`SU2`-conjugate to one of the five ADE families, accompanied by the exact order and
abelianization invariants `(n, n)` ($A_{n-1}$), `(4m, 4)` ($D_{m+2}$), `(24, 3)` ($E_6$),
`(48, 2)` ($E_7$), and `(120, 1)` ($E_8$). -/
theorem ade_classification_su2_finite_subgroups (G : Subgroup SU2) [Finite G] :
    ∃ u : SU2,
      (∃ (n : ℕ) (_ : NeZero n), G.map (MulAut.conj u).toMonoidHom = cyclicSubgroup n ∧
        Nat.card G = n ∧ Nat.card (Group.Abelianization G) = n) ∨
      (∃ (m : ℕ) (_ : 2 ≤ m), let _ : NeZero m := ⟨by omega⟩
        G.map (MulAut.conj u).toMonoidHom = binaryDihedralSubgroup m ∧
        Nat.card G = 4 * m ∧ Nat.card (Group.Abelianization G) = 4) ∨
      (G.map (MulAut.conj u).toMonoidHom = binaryTetrahedralSubgroup ∧
        Nat.card G = 24 ∧ Nat.card (Group.Abelianization G) = 3) ∨
      (G.map (MulAut.conj u).toMonoidHom = binaryOctahedralSubgroup ∧
        Nat.card G = 48 ∧ Nat.card (Group.Abelianization G) = 2) ∨
      (G.map (MulAut.conj u).toMonoidHom = binaryIcosahedralSubgroup ∧
        Nat.card G = 120 ∧ Nat.card (Group.Abelianization G) = 1) := by
  obtain ⟨u, hu⟩ := su2_finite_subgroup_classification G
  let e : G ≃* G.map (MulAut.conj u).toMonoidHom :=
    Subgroup.equivMapOfInjective G _ (MulAut.conj u).injective
  have hcard : Nat.card G = Nat.card (G.map (MulAut.conj u).toMonoidHom) :=
    Nat.card_congr e.toEquiv
  have hab : Nat.card (Group.Abelianization G) =
      Nat.card (Group.Abelianization (G.map (MulAut.conj u).toMonoidHom)) :=
    Nat.card_congr (MulEquiv.abelianizationCongr e).toEquiv
  refine ⟨u, ?_⟩
  rcases hu with ⟨n, hn, hC⟩ | ⟨m, hm, hD⟩ | hT | hO | hI
  · left
    rw [hC] at hcard hab
    refine ⟨n, hn, hC, hcard.trans (natCard_cyclicSubgroup n), ?_⟩
    rw [hab]
    have hcyc : IsMulCommutative (cyclicSubgroup n) :=
      ⟨⟨fun a b ↦ (cyclicSubgroupEquiv n).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    have hsurj : Function.Surjective (Group.Abelianization.of : cyclicSubgroup n →* _) :=
      QuotientGroup.mk_surjective
    have hinj : Function.Injective (Group.Abelianization.of : cyclicSubgroup n →* _) := by
      rw [injective_iff_map_eq_one]
      intro a ha
      rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of] at ha
      have hle : commutator (cyclicSubgroup n) ≤ ⊥ :=
        Subgroup.commutator_le.mpr fun x _ y _ ↦
          Subgroup.mem_bot.mpr (by
            rw [commutatorElement_def, hcyc.1.comm x y, mul_inv_cancel_right, mul_inv_cancel])
      exact Subgroup.mem_bot.mp (hle ha)
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), natCard_cyclicSubgroup n]
  · right; left
    have : NeZero m := ⟨by omega⟩
    rw [hD] at hcard hab
    refine ⟨m, hm, hD, hcard.trans (natCard_binaryDihedralSubgroup m),
      hab.trans (natCard_abelianization_binaryDihedralSubgroup m)⟩
  · right; right; left
    rw [hT] at hcard hab
    exact ⟨hT, hcard.trans natCard_binaryTetrahedralSubgroup,
      hab.trans natCard_abelianization_binaryTetrahedralSubgroup⟩
  · right; right; right; left
    rw [hO] at hcard hab
    exact ⟨hO, hcard.trans natCard_binaryOctahedralSubgroup,
      hab.trans natCard_abelianization_binaryOctahedralSubgroup⟩
  · right; right; right; right
    rw [hI] at hcard hab
    exact ⟨hI, hcard.trans natCard_binaryIcosahedralSubgroup,
      hab.trans natCard_abelianization_binaryIcosahedralSubgroup⟩

end TauCeti.SU2

end
