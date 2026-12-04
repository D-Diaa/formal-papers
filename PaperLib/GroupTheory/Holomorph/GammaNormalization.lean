module

public import PaperLib.GroupTheory.Holomorph.GammaFunction

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Conjugation Orbits of Gamma Functions and Odd Prime-Power Circle Groups

This module establishes two general structural results on gamma functions and regular subgroups of
the right holomorph (Campedel--Caranti--Del Corso):

1. **Odd prime-power cyclic circle groups**: For a finite group `G`, an odd prime `p`, and a
   cyclic subgroup `A ≤ G` of order `p ^ n`, every relative gamma function `γ : A → MulAut G`
   induces a cyclic circle group `GammaCircleGroup (hγ.restrict A)` of order `p ^ n`
   (`Holomorph.isCyclic_gammaCircleGroup_of_prime_pow_of_odd`,
   `Holomorph.isCyclic_gammaCircleGroup_restrict_of_isRelativeGammaFun`).
2. **Automorphism conjugacy orbits and counting**: For any group `G` and gamma function
   `γ : G → MulAut G` with regular subgroup `N = regularSubgroupOfGamma γ hγ`, `MulAut G` acts
   transitively by conjugation on `conjGammaOrbit γ`, with point stabilizer
   `autNormalizer G N = (normalizer N).comap (MulAut.toPerm G)` isomorphic to
   `normalizer N ⊓ (MulAut.toPerm G).range`. When `MulAut G` is abelian,
   `MulAut G ⧸ autNormalizer G N` acts regularly on `conjGammaOrbit γ`; for finite `G`, the
   orbit cardinalities equal
   `Nat.card (MulAut G) / Nat.card (normalizer N ⊓ (MulAut.toPerm G).range)`.
3. **Witness**: On `Multiplicative (ZMod 8)`, `zmodEightScaleGamma` exhibits a conjugation orbit
   and regular-subgroup orbit of cardinality `2 < |MulAut (ZMod 8)| = 4`
   (`Holomorph.exists_conjGammaOrbit_card_two_zmod_eight`).

All theorems hold under standard Lean axioms.

## Main declarations

- `Holomorph.isCyclic_gammaCircleGroup_of_prime_pow_of_odd`,
  `Holomorph.isCyclic_gammaCircleGroup_restrict_of_isRelativeGammaFun`.
- `Holomorph.autNormalizer`, `Holomorph.autNormalizer_def`, `Holomorph.mem_autNormalizer_iff`,
  `Holomorph.autNormalizerMulEquiv`, `Holomorph.autNormalizerMulEquiv_def`,
  `Holomorph.coe_autNormalizerMulEquiv_apply`,
  `Holomorph.toPerm_autNormalizerMulEquiv_symm_apply`.
- `Holomorph.regularSubgroupOfGamma_eq_iff`, `Holomorph.conjGammaOrbit`,
  `Holomorph.conjGammaOrbit_def`, `Holomorph.mem_conjGammaOrbit_iff`,
  `Holomorph.self_mem_conjGammaOrbit`, `Holomorph.isGammaFunEq_of_mem_conjGammaOrbit`.
- `Holomorph.regularSubgroupOrbit`, `Holomorph.regularSubgroupOrbit_def`,
  `Holomorph.mem_regularSubgroupOrbit_iff`, `Holomorph.isRegular_of_mem_regularSubgroupOrbit`,
  `Holomorph.le_rightHolomorph_of_mem_regularSubgroupOrbit`.
- `Holomorph.mem_autNormalizer_regularSubgroupOfGamma_iff`,
  `Holomorph.conjGamma_eq_self_iff_of_isMulCommutative`,
  `Holomorph.regularSubgroupOrbitEquivConjGammaOrbit`,
  `Holomorph.regularSubgroupOrbitEquivConjGammaOrbit_def`,
  `Holomorph.coe_regularSubgroupOrbitEquivConjGammaOrbit_apply`,
  `Holomorph.coe_regularSubgroupOrbitEquivConjGammaOrbit_symm_apply`.
- `Holomorph.conjGammaOrbitAction`, `Holomorph.conjGammaOrbitAction_def`,
  `Holomorph.conjGammaOrbitAction_smul`, `Holomorph.isPretransitive_conjGammaOrbitAction`,
  `Holomorph.autNormalizer_normal_of_isMulCommutative`, `Holomorph.conjGamma_eq_of_leftRel`,
  `Holomorph.conjGammaQuotientAction`, `Holomorph.conjGammaQuotientAction_def`,
  `Holomorph.conjGammaQuotientAction_smul_mk`, `Holomorph.conjGammaQuotientAction_isRegular`,
  `Holomorph.quotientAutNormalizerEquivConjGammaOrbit`,
  `Holomorph.quotientAutNormalizerEquivConjGammaOrbit_def`,
  `Holomorph.coe_quotientAutNormalizerEquivConjGammaOrbit_mk`,
  `Holomorph.quotientAutNormalizerEquivConjGammaOrbit_symm_conjGamma`,
  `Holomorph.natCard_conjGammaOrbit_mul_eq`, `Holomorph.natCard_conjGammaOrbit_eq_div`,
  `Holomorph.natCard_regularSubgroupOrbit_eq_div`.
- `Holomorph.exists_conjGammaOrbit_card_two_zmod_eight`.
-/

public section

namespace Holomorph

/-! ### 1. Cyclic circle groups of odd prime-power order -/

section OddPrimePowerCyclic

variable {G : Type*} [Group G]

private lemma geomSum_mul_split (r a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), r ^ i =
      (∑ i ∈ Finset.range a, r ^ i) * ∑ j ∈ Finset.range b, (r ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ihb =>
    calc ∑ i ∈ Finset.range (a * (b + 1)), r ^ i
        = ∑ i ∈ Finset.range (a * b + a), r ^ i := by rw [Nat.mul_succ]
      _ = ∑ i ∈ Finset.range (a * b), r ^ i + ∑ i ∈ Finset.range a, r ^ (a * b + i) :=
          Finset.sum_range_add _ _ _
      _ = (∑ i ∈ Finset.range a, r ^ i) * ∑ j ∈ Finset.range b, (r ^ a) ^ j +
            (∑ i ∈ Finset.range a, r ^ i) * (r ^ a) ^ b := by
          rw [ihb]
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, ← pow_mul, mul_comm a b, mul_comm]
      _ = (∑ i ∈ Finset.range a, r ^ i) * ∑ j ∈ Finset.range (b + 1), (r ^ a) ^ j := by
          rw [Finset.sum_range_succ, mul_add]

private lemma modEq_sum_range {M : ℕ} {f g : ℕ → ℕ} (n : ℕ)
    (h : ∀ i ∈ Finset.range n, f i ≡ g i [MOD M]) :
    (∑ i ∈ Finset.range n, f i) ≡ (∑ i ∈ Finset.range n, g i) [MOD M] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ihn =>
    rw [Finset.sum_range_succ f n, Finset.sum_range_succ g n]
    exact (ihn fun i hi ↦
        h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
      |>.add (h n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma geomSum_prime_pow_modEq {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r ≡ 1 [MOD p]) (m : ℕ) :
    (∑ i ∈ Finset.range (p ^ m), r ^ i) ≡ p ^ m [MOD p ^ (m + 1)] := by
  have h3 : 3 ≤ p := by have h2 : 2 ≤ p := hp.two_le; omega
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have hsplit : ∑ i ∈ Finset.range (p ^ (m + 1)), r ^ i =
        (∑ i ∈ Finset.range (p ^ m), r ^ i) *
          (∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j) := by
      rw [pow_succ]; exact geomSum_mul_split r (p ^ m) p
    have hR : r ^ (p ^ m) ≡ 1 [MOD p] := by simpa using hr.pow (p ^ m)
    have hR1 : 1 ≤ r ^ (p ^ m) := by
      by_contra hlt
      have h0 : r ^ (p ^ m) = 0 := by omega
      rw [h0] at hR
      have hdvd : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using Nat.ModEq.dvd hR)
      exact hp.not_dvd_one hdvd
    obtain ⟨w, hw⟩ : ∃ w : ℕ, r ^ (p ^ m) = 1 + p * w := by
      have hdvd : p ∣ r ^ (p ^ m) - 1 := (Nat.modEq_iff_dvd' hR1).mp hR.symm
      rcases hdvd with ⟨w, hw⟩
      exact ⟨w, by omega⟩
    have hpow_j : ∀ j : ℕ, (1 + p * w) ^ j ≡ 1 + j * p * w [MOD p ^ 2] := by
      intro j
      induction j with
      | zero => simp [Nat.ModEq]
      | succ j ihj =>
        calc (1 + p * w) ^ (j + 1)
            = (1 + p * w) ^ j * (1 + p * w) := pow_succ _ _
          _ ≡ (1 + j * p * w) * (1 + p * w) [MOD p ^ 2] := ihj.mul_right _
          _ = 1 + (j + 1) * p * w + j * w * w * p ^ 2 := by ring
          _ ≡ 1 + (j + 1) * p * w [MOD p ^ 2] := by
              rw [Nat.modEq_iff_dvd]
              refine ⟨-(j * w * w : ℤ), by push_cast; ring⟩
    have hsum_j : (∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j) ≡ p [MOD p ^ 2] := by
      calc (∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j)
          = ∑ j ∈ Finset.range p, (1 + p * w) ^ j := by simp_rw [hw]
        _ ≡ ∑ j ∈ Finset.range p, (1 + j * p * w) [MOD p ^ 2] :=
            modEq_sum_range p fun j _ ↦ hpow_j j
        _ = p + p * w * (∑ j ∈ Finset.range p, j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              smul_eq_mul, mul_one]
            have hlin :
                ∑ j ∈ Finset.range p, j * p * w = p * w * ∑ j ∈ Finset.range p, j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hlin]
        _ ≡ p [MOD p ^ 2] := by
            have hid : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) := fun n ↦ by
              induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, mul_add, ihn]
                rcases n with _ | n
                · simp
                · simp; ring
            have hp_odd : p % 2 = 1 := by
              have hne : p % 2 ≠ 0 :=
                fun h0 ↦ hp2 ((hp.eq_two_or_odd).resolve_right (by omega))
              omega
            obtain ⟨t, ht⟩ : ∃ t : ℕ, ∑ j ∈ Finset.range p, j = p * t := by
              refine ⟨(p - 1) / 2, ?_⟩
              have h2 := hid p
              have hdiv : p - 1 = 2 * ((p - 1) / 2) := by omega
              rw [hdiv, mul_left_comm] at h2
              exact Nat.mul_left_cancel (by decide) h2
            rw [ht, Nat.modEq_iff_dvd]
            refine ⟨-(w * t : ℤ), by push_cast; ring⟩
    have hmul_mod : (∑ i ∈ Finset.range (p ^ m), r ^ i) *
        (∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j) ≡ p ^ m * p [MOD p ^ (m + 2)] := by
      have hp_dvd1 : (p ^ (m + 1) : ℤ) ∣
          ((∑ i ∈ Finset.range (p ^ m), r ^ i : ℕ) : ℤ) - (p ^ m : ℕ) :=
        Nat.modEq_iff_dvd.mp ih.symm
      have hp_dvd2 : (p ^ 2 : ℤ) ∣
          ((∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j : ℕ) : ℤ) - (p : ℕ) :=
        Nat.modEq_iff_dvd.mp hsum_j.symm
      rcases hp_dvd1 with ⟨q₁, hq₁⟩
      rcases hp_dvd2 with ⟨q₂, hq₂⟩
      rw [Nat.modEq_iff_dvd]
      have hA : ((∑ i ∈ Finset.range (p ^ m), r ^ i : ℕ) : ℤ) =
          (p : ℤ) ^ m + (p : ℤ) ^ (m + 1) * q₁ :=
        eq_add_of_sub_eq' (by simpa [Nat.cast_pow] using hq₁)
      have hB : ((∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j : ℕ) : ℤ) =
          (p : ℤ) + (p : ℤ) ^ 2 * q₂ :=
        eq_add_of_sub_eq' (by simpa [Nat.cast_pow] using hq₂)
      refine ⟨-(q₁ + q₂ + (p : ℤ) * q₁ * q₂), ?_⟩
      change ((p ^ m * p : ℕ) : ℤ) -
          (((∑ i ∈ Finset.range (p ^ m), r ^ i : ℕ) : ℤ) *
            ((∑ j ∈ Finset.range p, (r ^ (p ^ m)) ^ j : ℕ) : ℤ)) =
        ((p ^ (m + 2) : ℕ) : ℤ) * -(q₁ + q₂ + (p : ℤ) * q₁ * q₂)
      rw [hA, hB]
      push_cast
      ring
    rw [hsplit, pow_succ p m]
    simpa only [pow_succ p (m + 1)] using hmul_mod

/-- For an odd prime `p`, a cyclic group `A` of order `p ^ n`, and any gamma function
`γA : A → MulAut A`, the induced circle group `GammaCircleGroup γA` is cyclic of order
`p ^ n`. -/
theorem isCyclic_gammaCircleGroup_of_prime_pow_of_odd {A : Type*} [Group A] [Finite A]
    [IsCyclic A] {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card A = p ^ n)
    (γA : A → MulAut A) [Fact (IsGammaFunEq γA)] :
    IsCyclic (GammaCircleGroup γA) ∧ Nat.card (GammaCircleGroup γA) = p ^ n := by
  have hcardC : Nat.card (GammaCircleGroup γA) = p ^ n := by
    rw [GammaCircleGroup.natCard_eq, hcard]
  refine ⟨?_, hcardC⟩
  rcases n with _ | m
  · have h1 : Nat.card (GammaCircleGroup γA) = 1 := by simpa using hcardC
    have hsub : Subsingleton (GammaCircleGroup γA) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact isCyclic_of_subsingleton
  · obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic A›
    have hord_g : orderOf g = p ^ (m + 1) := by
      rw [orderOf_eq_card_of_zpowers_eq_top hg, hcard]
    let x₀ : GammaCircleGroup γA := GammaCircleGroup.of g
    have hx₀_pow : x₀ ^ (p ^ (m + 1)) = 1 := by
      rw [← hcardC]
      exact pow_card_eq_one'
    let α : MulAut A := γA g
    have hα_pow : α ^ (p ^ (m + 1)) = 1 := by
      have hx : GammaCircleGroup.gammaHom γA (MulOpposite.op x₀) = α := by
        rw [GammaCircleGroup.gammaHom_apply, MulOpposite.unop_op, GammaCircleGroup.val_of]
      rw [← hx, ← map_pow, ← MulOpposite.op_pow, hx₀_pow, MulOpposite.op_one, map_one]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top (α g))
    let P : ℕ := p ^ (m + 1)
    have hpn_pos : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos _)
    let r : ℕ := (k % (P : ℤ)).natAbs
    have hr_g : α g = g ^ r := by
      have hmod : k ≡ (r : ℤ) [ZMOD orderOf g] := by
        have h1 : k % (P : ℤ) = (r : ℤ) := by
          dsimp [r]; rw [Int.natAbs_of_nonneg (Int.emod_nonneg _ hpn_pos.ne')]
        rw [hord_g, ← h1]
        exact (Int.mod_modEq k P).symm
      rw [← hk, ← zpow_natCast]
      exact zpow_eq_zpow_iff_modEq.mpr hmod
    have hr_apply : ∀ a : A, α a = a ^ r := fun a ↦ by
      obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top a)
      rw [← hs, map_zpow, hr_g, ← zpow_natCast, ← zpow_mul, mul_comm (r : ℤ) s, zpow_mul,
        zpow_natCast]
    have hα_iter : ∀ t : ℕ, (α ^ t) g = g ^ (r ^ t) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ', MulAut.mul_apply, iht, hr_apply, ← pow_mul, mul_comm (r ^ t) r,
          ← pow_succ']
    have hr_pow_eq : g ^ (r ^ (p ^ (m + 1))) = g := by
      have h := hα_iter (p ^ (m + 1))
      rw [hα_pow, MulAut.one_apply] at h
      exact h.symm
    have hr_mod_pn : r ^ (p ^ (m + 1)) ≡ 1 [MOD p ^ (m + 1)] := by
      have h1 : g ^ (r ^ (p ^ (m + 1))) = g ^ 1 := by simpa using hr_pow_eq
      rw [← hord_g, ← pow_eq_pow_iff_modEq]
      simpa [hord_g] using h1
    have hr_mod_p : r ≡ 1 [MOD p] := by
      have hpf : Fact p.Prime := ⟨hp⟩
      have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
      have h1 : r ^ (p ^ (m + 1)) ≡ 1 [MOD p] := hr_mod_pn.of_dvd hdvd
      have hr_cop : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr fun hdvd_r ↦ by
        have hpow_dvd : p ∣ r ^ (p ^ (m + 1)) :=
          hdvd_r.trans (dvd_pow_self r (pow_ne_zero _ hp.ne_zero))
        have h1_mod : r ^ (p ^ (m + 1)) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hpow_dvd
        have h1' : 0 = 1 % p := h1_mod ▸ h1
        rw [Nat.mod_eq_of_lt hp.one_lt] at h1'
        omega).symm
      let u : (ZMod p)ˣ := ZMod.unitOfCoprime r hr_cop
      have hu_pn : u ^ (p ^ (m + 1)) = 1 := by
        apply Units.ext
        push_cast
        have h1z : ((r ^ (p ^ (m + 1)) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
        simpa [u] using h1z
      have hu_pm1 : u ^ (p - 1) = 1 := by
        have hcop_ne : ∀ x : {x : ZMod p // x ≠ 0}, Nat.Coprime x.1.val p := fun x ↦
          (hp.coprime_iff_not_dvd.mpr fun hd ↦ x.2 (by
            rw [← ZMod.natCast_zmod_val x.1]
            exact (ZMod.natCast_eq_zero_iff x.1.val p).mpr hd)).symm
        let e : (ZMod p)ˣ ≃ {x : ZMod p // x ≠ 0} :=
          { toFun := fun v ↦ ⟨v.1, v.ne_zero⟩
            invFun := fun x ↦ ZMod.unitOfCoprime x.1.val (hcop_ne x)
            left_inv := fun v ↦ Units.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
        have hcard_u : Nat.card (ZMod p)ˣ = p - 1 := by
          classical
          have h0 : Fintype.card {x : ZMod p // x = 0} = 1 := Fintype.card_unique
          rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
            ZMod.card, h0]
        rw [← hcard_u]
        exact pow_card_eq_one'
      have hcop_exp : Nat.Coprime (p ^ (m + 1)) (p - 1) := by
        apply Nat.Coprime.pow_left
        have hpos : 0 < p := hp.pos
        have hsub : p - (p - 1) = 1 := by omega
        exact Nat.coprime_of_dvd fun k hk hk1 hk2 ↦
          hk.not_dvd_one (hsub ▸ Nat.dvd_sub hk1 hk2)
      have hord_dvd1 : orderOf u ∣ p ^ (m + 1) := orderOf_dvd_of_pow_eq_one hu_pn
      have hord_dvd2 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pm1
      have hord_eq : orderOf u = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop_exp hord_dvd1 hord_dvd2
      have hu1 : u = 1 := orderOf_eq_one_iff.mp hord_eq
      have hz1 : (r : ZMod p) = ((1 : ℕ) : ZMod p) := by
        have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu1
        simpa [u] using hval
      exact (ZMod.natCast_eq_natCast_iff r 1 p).mp hz1
    have hx₀_iter : ∀ t : ℕ, (x₀ ^ t).val = g ^ (∑ i ∈ Finset.range t, r ^ i) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ, GammaCircleGroup.val_mul]
        change α (x₀ ^ t).val * g = _
        rw [iht, hr_apply, ← pow_mul, ← pow_succ, Finset.sum_range_succ', pow_zero,
          Finset.sum_mul]
        simp_rw [← pow_succ]
    have hnot_dvd : ¬ (p ^ (m + 1) ∣ ∑ i ∈ Finset.range (p ^ m), r ^ i) := by
      intro hdvd
      have h0 : (∑ i ∈ Finset.range (p ^ m), r ^ i) ≡ 0 [MOD p ^ (m + 1)] :=
        Nat.modEq_zero_iff_dvd.mpr hdvd
      have hcong := (geomSum_prime_pow_modEq hp hp2 hr_mod_p m).symm.trans h0
      have hdvd2 : p ^ (m + 1) ∣ p ^ m := Nat.modEq_zero_iff_dvd.mp hcong
      have hle : p ^ (m + 1) ≤ p ^ m := Nat.le_of_dvd (pow_pos hp.pos m) hdvd2
      have hlt : p ^ m < p ^ (m + 1) := by
        rw [pow_succ]
        exact lt_mul_of_one_lt_right (pow_pos hp.pos m) hp.one_lt
      omega
    have hx₀_ne : x₀ ^ (p ^ m) ≠ 1 := by
      intro h1
      have hval := congrArg GammaCircleGroup.val h1
      rw [hx₀_iter, GammaCircleGroup.val_one] at hval
      exact hnot_dvd (hord_g ▸ orderOf_dvd_of_pow_eq_one hval)
    have hord_x₀ : orderOf x₀ = p ^ (m + 1) := by
      have hdvd : orderOf x₀ ∣ p ^ (m + 1) := orderOf_dvd_of_pow_eq_one hx₀_pow
      rw [Nat.dvd_prime_pow hp] at hdvd
      rcases hdvd with ⟨j, hjle, hj⟩
      by_cases hjm : j ≤ m
      · exfalso
        apply hx₀_ne
        have hpow_dvd : orderOf x₀ ∣ p ^ m := by rw [hj]; exact pow_dvd_pow p hjm
        exact orderOf_dvd_iff_pow_eq_one.mp hpow_dvd
      · have hj_eq : j = m + 1 := by omega
        rw [hj, hj_eq]
    exact isCyclic_of_orderOf_eq_card x₀ (by rw [hord_x₀, hcardC])

/-- For a finite group `G`, an odd prime `p`, a cyclic subgroup `A ≤ G` of order `p ^ n`, and a
relative gamma function `γ : A → MulAut G`, the induced circle group
`GammaCircleGroup (hγ.restrict A)` is cyclic of order `p ^ n`. -/
theorem isCyclic_gammaCircleGroup_restrict_of_isRelativeGammaFun [Finite G] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (A : Subgroup G) [IsCyclic A] (hcard : Nat.card A = p ^ n)
    {γ : A → MulAut G} (hγ : IsRelativeGammaFun A γ) :
    IsCyclic (GammaCircleGroup (hγ.restrict A)) ∧
      Nat.card (GammaCircleGroup (hγ.restrict A)) = p ^ n :=
  isCyclic_gammaCircleGroup_of_prime_pow_of_odd hp hp2 hcard (hγ.restrict A)

end OddPrimePowerCyclic

/-! ### 2. Automorphism conjugacy orbits, quotient regularity, and counting -/

section ConjugationOrbits

variable {G : Type*} [Group G]

variable (G) in
/-- Automorphism normalizer subgroup
`M = (normalizer N).comap (MulAut.toPerm G) ≤ MulAut G` for `N ≤ Equiv.Perm G`. -/
def autNormalizer (N : Subgroup (Equiv.Perm G)) : Subgroup (MulAut G) :=
  (Subgroup.normalizer (N : Set (Equiv.Perm G))).comap (MulAut.toPerm G)

variable (G) in
/-- Definitional unfolding of `Holomorph.autNormalizer`. -/
theorem autNormalizer_def (N : Subgroup (Equiv.Perm G)) :
    autNormalizer G N =
      (Subgroup.normalizer (N : Set (Equiv.Perm G))).comap (MulAut.toPerm G) := by rfl

/-- Membership characterization for `Holomorph.autNormalizer`. -/
@[simp, grind =]
theorem mem_autNormalizer_iff {N : Subgroup (Equiv.Perm G)} {α : MulAut G} :
    α ∈ autNormalizer G N ↔
      MulAut.toPerm G α ∈ Subgroup.normalizer (N : Set (Equiv.Perm G)) := Iff.rfl

/-- Explicit isomorphism `autNormalizer G N ≃* ↥(normalizer N ⊓ (MulAut.toPerm G).range)`. -/
noncomputable def autNormalizerMulEquiv (N : Subgroup (Equiv.Perm G)) :
    autNormalizer G N ≃*
      ↥(Subgroup.normalizer (N : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range) :=
  MulEquiv.ofBijective
    ({ toFun := fun α ↦ ⟨MulAut.toPerm G α.1, mem_autNormalizer_iff.mp α.2, α.1, rfl⟩
       map_one' := Subtype.ext (map_one (MulAut.toPerm G))
       map_mul' := fun α β ↦ Subtype.ext (map_mul (MulAut.toPerm G) α.1 β.1) } :
      autNormalizer G N →*
        ↥(Subgroup.normalizer (N : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range))
    ⟨fun _ _ h ↦ Subtype.ext
        (MulEquiv.ext fun x ↦ Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) x),
      fun ⟨_, hnorm, α, hα⟩ ↦ ⟨⟨α, by rw [mem_autNormalizer_iff, hα]; exact hnorm⟩,
        Subtype.ext hα⟩⟩

/-- Definitional unfolding of `Holomorph.autNormalizerMulEquiv`. -/
theorem autNormalizerMulEquiv_def (N : Subgroup (Equiv.Perm G)) :
    autNormalizerMulEquiv N =
      MulEquiv.ofBijective
        ({ toFun := fun α ↦ ⟨MulAut.toPerm G α.1, mem_autNormalizer_iff.mp α.2, α.1, rfl⟩
           map_one' := Subtype.ext (map_one (MulAut.toPerm G))
           map_mul' := fun α β ↦ Subtype.ext (map_mul (MulAut.toPerm G) α.1 β.1) } :
          autNormalizer G N →*
            ↥(Subgroup.normalizer (N : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range))
        ⟨fun _ _ h ↦ Subtype.ext
            (MulEquiv.ext fun x ↦ Equiv.Perm.ext_iff.mp (congrArg Subtype.val h) x),
          fun ⟨_, hnorm, α, hα⟩ ↦ ⟨⟨α, by rw [mem_autNormalizer_iff, hα]; exact hnorm⟩,
            Subtype.ext hα⟩⟩ := by
  rfl

/-- Evaluation of `Holomorph.autNormalizerMulEquiv` coerced to `Equiv.Perm G`. -/
@[simp, grind =]
theorem coe_autNormalizerMulEquiv_apply (N : Subgroup (Equiv.Perm G))
    (α : autNormalizer G N) :
    ((autNormalizerMulEquiv N α :
      ↥(Subgroup.normalizer (N : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range)) :
        Equiv.Perm G) = MulAut.toPerm G α.1 := by
  rfl

/-- Evaluation of `(Holomorph.autNormalizerMulEquiv N).symm` under `MulAut.toPerm G`. -/
@[simp, grind =]
theorem toPerm_autNormalizerMulEquiv_symm_apply (N : Subgroup (Equiv.Perm G))
    (π : ↥(Subgroup.normalizer (N : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range)) :
    MulAut.toPerm G ((autNormalizerMulEquiv N).symm π).1 = π.1 := by
  have h := congrArg (Subtype.val : _ → Equiv.Perm G)
    ((autNormalizerMulEquiv N).apply_symm_apply π)
  rwa [coe_autNormalizerMulEquiv_apply] at h

/-- Two gamma functions coincide iff their regular subgroups coincide. -/
theorem regularSubgroupOfGamma_eq_iff {γ₁ γ₂ : G → MulAut G}
    (hγ₁ : IsGammaFunEq γ₁) (hγ₂ : IsGammaFunEq γ₂) :
    regularSubgroupOfGamma γ₁ hγ₁ = regularSubgroupOfGamma γ₂ hγ₂ ↔ γ₁ = γ₂ := by
  refine ⟨fun heq ↦ funext fun g ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmem : (γ₁ g).affineMap g ∈ regularSubgroupOfGamma γ₂ hγ₂ := by
    rw [← heq]; exact affineMap_mem_regularSubgroupOfGamma hγ₁ g
  exact (affineMap_mem_regularSubgroupOfGamma_iff hγ₂ _ g).mp hmem

/-- Orbit `{conjGamma α γ | α : MulAut G}` of `γ` under conjugation by `MulAut G`. -/
def conjGammaOrbit (γ : G → MulAut G) : Set (G → MulAut G) :=
  Set.range fun α : MulAut G ↦ conjGamma α γ

/-- Definitional unfolding of `Holomorph.conjGammaOrbit`. -/
theorem conjGammaOrbit_def (γ : G → MulAut G) :
    conjGammaOrbit γ = Set.range fun α : MulAut G ↦ conjGamma α γ := by rfl

/-- Membership characterization for `Holomorph.conjGammaOrbit`. -/
@[simp, grind =]
theorem mem_conjGammaOrbit_iff {γ δ : G → MulAut G} :
    δ ∈ conjGammaOrbit γ ↔ ∃ α : MulAut G, conjGamma α γ = δ := Iff.rfl

/-- Every gamma function belongs to its own conjugation orbit. -/
theorem self_mem_conjGammaOrbit (γ : G → MulAut G) : γ ∈ conjGammaOrbit γ :=
  ⟨1, conjGamma_one γ⟩

/-- Every element in the conjugation orbit of a gamma function satisfies `IsGammaFunEq`. -/
theorem isGammaFunEq_of_mem_conjGammaOrbit {γ : G → MulAut G} (hγ : IsGammaFunEq γ)
    {δ : G → MulAut G} (hδ : δ ∈ conjGammaOrbit γ) : IsGammaFunEq δ := by
  rcases hδ with ⟨α, rfl⟩
  exact isGammaFunEq_conjGamma hγ α

/-- Orbit `{N.map (MulAut.conj (MulAut.toPerm G α)) | α : MulAut G}` of a subgroup
`N ≤ Equiv.Perm G` under conjugation by automorphisms of `G`. -/
def regularSubgroupOrbit (N : Subgroup (Equiv.Perm G)) : Set (Subgroup (Equiv.Perm G)) :=
  Set.range fun α : MulAut G ↦ N.map (MulAut.conj (MulAut.toPerm G α)).toMonoidHom

/-- Definitional unfolding of `Holomorph.regularSubgroupOrbit`. -/
theorem regularSubgroupOrbit_def (N : Subgroup (Equiv.Perm G)) :
    regularSubgroupOrbit N =
      Set.range fun α : MulAut G ↦
        N.map (MulAut.conj (MulAut.toPerm G α)).toMonoidHom := by rfl

/-- Membership characterization for `Holomorph.regularSubgroupOrbit`. -/
@[simp, grind =]
theorem mem_regularSubgroupOrbit_iff {N M : Subgroup (Equiv.Perm G)} :
    M ∈ regularSubgroupOrbit N ↔
      ∃ α : MulAut G, N.map (MulAut.conj (MulAut.toPerm G α)).toMonoidHom = M := Iff.rfl

/-- Every subgroup in the automorphism conjugation orbit of a regular subgroup of
`rightHolomorph G` is regular (`MulAction.IsRegular`). -/
theorem isRegular_of_mem_regularSubgroupOrbit {N : Subgroup (Equiv.Perm G)}
    (hreg : MulAction.IsRegular N G) {M : Subgroup (Equiv.Perm G)}
    (hM : M ∈ regularSubgroupOrbit N) : MulAction.IsRegular M G := by
  rcases hM with ⟨α, rfl⟩
  exact (Equiv.Perm.isRegular_map_conj_iff _ _).mpr hreg

/-- Every subgroup in the automorphism conjugation orbit of `N ≤ rightHolomorph G` lies in
`rightHolomorph G`. -/
theorem le_rightHolomorph_of_mem_regularSubgroupOrbit {N : Subgroup (Equiv.Perm G)}
    (hle : N ≤ rightHolomorph G) {M : Subgroup (Equiv.Perm G)}
    (hM : M ∈ regularSubgroupOrbit N) : M ≤ rightHolomorph G := by
  rcases hM with ⟨α, rfl⟩
  exact map_conj_toPerm_le_rightHolomorph hle α

/-- Characterization of `α ∈ autNormalizer G (regularSubgroupOfGamma γ hγ)` as
`conjGamma α γ = γ`. -/
theorem mem_autNormalizer_regularSubgroupOfGamma_iff (γ : G → MulAut G) (hγ : IsGammaFunEq γ)
    (α : MulAut G) :
    α ∈ autNormalizer G (regularSubgroupOfGamma γ hγ) ↔ conjGamma α γ = γ := by
  rw [mem_autNormalizer_iff, Subgroup.mem_normalizer_iff]
  refine ⟨fun hnorm ↦ funext fun g ↦ ?_, fun hconj π ↦ ?_⟩
  · have hmem : MulAut.toPerm G α * (γ (α.symm g)).affineMap (α.symm g) *
        (MulAut.toPerm G α)⁻¹ ∈ regularSubgroupOfGamma γ hγ :=
      (hnorm _).mp (affineMap_mem_regularSubgroupOfGamma hγ (α.symm g))
    change MulAut.conj (MulAut.toPerm G α) ((γ (α.symm g)).affineMap (α.symm g)) ∈
      regularSubgroupOfGamma γ hγ at hmem
    rw [conj_toPerm_affineMap, α.apply_symm_apply,
      affineMap_mem_regularSubgroupOfGamma_iff] at hmem
    exact (conjGamma_apply α γ g).trans hmem
  · have hconj_inv : conjGamma α⁻¹ γ = γ := by
      have h1 := congrArg (conjGamma α⁻¹) hconj
      rw [← conjGamma_mul, inv_mul_cancel, conjGamma_one] at h1
      exact h1.symm
    refine ⟨fun hπ ↦ ?_, fun hπ ↦ ?_⟩
    · rcases (mem_regularSubgroupOfGamma_iff hγ).mp hπ with ⟨g, rfl⟩
      change MulAut.conj (MulAut.toPerm G α) ((γ g).affineMap g) ∈
        regularSubgroupOfGamma γ hγ
      rw [conj_toPerm_affineMap, affineMap_mem_regularSubgroupOfGamma_iff]
      have hα := congrArg (fun δ : G → MulAut G ↦ δ (α g)) hconj
      simpa [conjGamma_apply, α.symm_apply_apply] using hα
    · have hback : π = MulAut.conj (MulAut.toPerm G α⁻¹)
          (MulAut.toPerm G α * π * (MulAut.toPerm G α)⁻¹) := by
        simp [mul_assoc]
      rcases (mem_regularSubgroupOfGamma_iff hγ).mp hπ with ⟨g, hg⟩
      rw [hback, ← hg, conj_toPerm_affineMap, affineMap_mem_regularSubgroupOfGamma_iff]
      have hα := congrArg (fun δ : G → MulAut G ↦ δ (α⁻¹ g)) hconj_inv
      simpa [conjGamma_apply, inv_eq_iff_eq_inv] using hα

/-- When `MulAut G` is commutative, `conjGamma α γ = γ` iff `∀ x : G, γ (α x) = γ x`. -/
theorem conjGamma_eq_self_iff_of_isMulCommutative [hcomm : IsMulCommutative (MulAut G)]
    (γ : G → MulAut G) (α : MulAut G) :
    conjGamma α γ = γ ↔ ∀ x : G, γ (α x) = γ x := by
  have hcommAut : ∀ a b : MulAut G, a * b * a⁻¹ = b := fun a b ↦ by
    rw [hcomm.is_comm.comm a b, mul_inv_cancel_right]
  refine ⟨fun h x ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
  · have hx := congrArg (fun δ : G → MulAut G ↦ δ (α x)) h
    simpa [conjGamma_apply, α.symm_apply_apply, hcommAut] using hx.symm
  · rw [conjGamma_apply, hcommAut, ← h (α.symm x), α.apply_symm_apply]

/-- Explicit bijection between `regularSubgroupOrbit (regularSubgroupOfGamma γ hγ)` and
`conjGammaOrbit γ`. -/
noncomputable def regularSubgroupOrbitEquivConjGammaOrbit (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) :
    regularSubgroupOrbit (regularSubgroupOfGamma γ hγ) ≃ conjGammaOrbit γ where
  toFun M :=
    let hreg :=
      isRegular_of_mem_regularSubgroupOrbit (regularSubgroupOfGamma_isRegular γ hγ) M.2
    let hle := le_rightHolomorph_of_mem_regularSubgroupOrbit
      (regularSubgroupOfGamma_le_rightHolomorph γ hγ) M.2
    ⟨gammaOfRegularSubgroup M.1 hreg hle, by
      obtain ⟨α, hα⟩ := mem_regularSubgroupOrbit_iff.mp M.2
      refine mem_conjGammaOrbit_iff.mpr ⟨α, funext fun g ↦ ?_⟩
      have hmem : (conjGamma α γ g).affineMap g ∈ M.1 := by
        rw [← hα, regularSubgroupOfGamma_conjGamma α hγ]
        exact affineMap_mem_regularSubgroupOfGamma _ g
      exact (affineMap_mem_iff_eq_gammaOfRegularSubgroup hreg hle _ g).mp hmem⟩
  invFun δ :=
    ⟨regularSubgroupOfGamma δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2), by
      obtain ⟨α, hα⟩ := mem_conjGammaOrbit_iff.mp δ.2
      refine mem_regularSubgroupOrbit_iff.mpr ⟨α, ?_⟩
      rw [regularSubgroupOfGamma_conjGamma]
      exact (regularSubgroupOfGamma_eq_iff _ _).mpr hα⟩
  left_inv M := by
    apply Subtype.ext; dsimp only
    exact regularSubgroupOfGamma_gammaOfRegularSubgroup _ _
  right_inv δ := Subtype.ext (by
    dsimp only
    funext g
    have hmem := affineMap_gammaOfRegularSubgroup_mem
      (regularSubgroupOfGamma δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2))
      (regularSubgroupOfGamma_isRegular δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2))
      (regularSubgroupOfGamma_le_rightHolomorph δ.1
        (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2)) g
    exact (affineMap_mem_regularSubgroupOfGamma_iff
      (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2) _ g).mp hmem)

/-- Definitional unfolding of `Holomorph.regularSubgroupOrbitEquivConjGammaOrbit`. -/
theorem regularSubgroupOrbitEquivConjGammaOrbit_def (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    regularSubgroupOrbitEquivConjGammaOrbit γ hγ =
      { toFun := fun M ↦
          let hreg :=
            isRegular_of_mem_regularSubgroupOrbit (regularSubgroupOfGamma_isRegular γ hγ) M.2
          let hle := le_rightHolomorph_of_mem_regularSubgroupOrbit
            (regularSubgroupOfGamma_le_rightHolomorph γ hγ) M.2
          ⟨gammaOfRegularSubgroup M.1 hreg hle, by
            obtain ⟨α, hα⟩ := mem_regularSubgroupOrbit_iff.mp M.2
            refine mem_conjGammaOrbit_iff.mpr ⟨α, funext fun g ↦ ?_⟩
            have hmem : (conjGamma α γ g).affineMap g ∈ M.1 := by
              rw [← hα, regularSubgroupOfGamma_conjGamma α hγ]
              exact affineMap_mem_regularSubgroupOfGamma _ g
            exact (affineMap_mem_iff_eq_gammaOfRegularSubgroup hreg hle _ g).mp hmem⟩
        invFun := fun δ ↦
          ⟨regularSubgroupOfGamma δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2), by
            obtain ⟨α, hα⟩ := mem_conjGammaOrbit_iff.mp δ.2
            refine mem_regularSubgroupOrbit_iff.mpr ⟨α, ?_⟩
            rw [regularSubgroupOfGamma_conjGamma]
            exact (regularSubgroupOfGamma_eq_iff _ _).mpr hα⟩
        left_inv := fun M ↦ by
          apply Subtype.ext; dsimp only
          exact regularSubgroupOfGamma_gammaOfRegularSubgroup _ _
        right_inv := fun δ ↦ Subtype.ext (by
          dsimp only
          funext g
          have hmem := affineMap_gammaOfRegularSubgroup_mem
            (regularSubgroupOfGamma δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2))
            (regularSubgroupOfGamma_isRegular δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2))
            (regularSubgroupOfGamma_le_rightHolomorph δ.1
              (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2)) g
          exact (affineMap_mem_regularSubgroupOfGamma_iff
            (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2) _ g).mp hmem) } := by
  rfl

/-- Evaluation of `Holomorph.regularSubgroupOrbitEquivConjGammaOrbit` on the underlying map. -/
@[simp, grind =]
theorem coe_regularSubgroupOrbitEquivConjGammaOrbit_apply (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) (M : regularSubgroupOrbit (regularSubgroupOfGamma γ hγ)) :
    (regularSubgroupOrbitEquivConjGammaOrbit γ hγ M : G → MulAut G) =
      gammaOfRegularSubgroup M.1
        (isRegular_of_mem_regularSubgroupOrbit (regularSubgroupOfGamma_isRegular γ hγ) M.2)
        (le_rightHolomorph_of_mem_regularSubgroupOrbit
          (regularSubgroupOfGamma_le_rightHolomorph γ hγ) M.2) := by
  rfl

/-- Evaluation of `(Holomorph.regularSubgroupOrbitEquivConjGammaOrbit γ hγ).symm` on the
underlying subgroup. -/
@[simp, grind =]
theorem coe_regularSubgroupOrbitEquivConjGammaOrbit_symm_apply (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) (δ : conjGammaOrbit γ) :
    ((regularSubgroupOrbitEquivConjGammaOrbit γ hγ).symm δ : Subgroup (Equiv.Perm G)) =
      regularSubgroupOfGamma δ.1 (isGammaFunEq_of_mem_conjGammaOrbit hγ δ.2) := by
  rfl

/-- Left action of `MulAut G` on `conjGammaOrbit γ` by conjugation. -/
@[expose, instance_reducible]
def conjGammaOrbitAction (γ : G → MulAut G) : MulAction (MulAut G) (conjGammaOrbit γ) where
  smul α δ := ⟨conjGamma α δ.1, by
    obtain ⟨β, hβ⟩ := mem_conjGammaOrbit_iff.mp δ.2
    exact mem_conjGammaOrbit_iff.mpr ⟨α * β, by rw [conjGamma_mul, hβ]⟩⟩
  one_smul δ := Subtype.ext (conjGamma_one δ.1)
  mul_smul α β δ := Subtype.ext (conjGamma_mul α β δ.1)

/-- Definitional unfolding of `Holomorph.conjGammaOrbitAction`. -/
theorem conjGammaOrbitAction_def (γ : G → MulAut G) :
    conjGammaOrbitAction γ =
      { smul := fun α δ ↦ ⟨conjGamma α δ.1, by
          obtain ⟨β, hβ⟩ := mem_conjGammaOrbit_iff.mp δ.2
          exact mem_conjGammaOrbit_iff.mpr ⟨α * β, by rw [conjGamma_mul, hβ]⟩⟩
        one_smul := fun δ ↦ Subtype.ext (conjGamma_one δ.1)
        mul_smul := fun α β δ ↦ Subtype.ext (conjGamma_mul α β δ.1) } := by
  rfl

/-- Scalar action formula for `Holomorph.conjGammaOrbitAction`. -/
@[simp, grind =]
theorem conjGammaOrbitAction_smul (γ : G → MulAut G) (α : MulAut G) (δ : conjGammaOrbit γ) :
    ((@HSMul.hSMul _ _ _
        (@instHSMul _ _ (conjGammaOrbitAction γ).toSemigroupAction.toSMul)
        α δ : conjGammaOrbit γ) : G → MulAut G) = conjGamma α δ.1 := by
  rfl

/-- The conjugation action of `MulAut G` on `conjGammaOrbit γ` is transitive. -/
theorem isPretransitive_conjGammaOrbitAction (γ : G → MulAut G) :
    let _instAct := conjGammaOrbitAction γ
    MulAction.IsPretransitive (MulAut G) (conjGammaOrbit γ) := by
  intro _instAct
  refine ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ?_⟩
  obtain ⟨α, rfl⟩ := mem_conjGammaOrbit_iff.mp hx
  obtain ⟨β, rfl⟩ := mem_conjGammaOrbit_iff.mp hy
  refine ⟨β * α⁻¹, Subtype.ext ?_⟩
  change conjGamma (β * α⁻¹) (conjGamma α γ) = conjGamma β γ
  rw [← conjGamma_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- When `MulAut G` is abelian, `autNormalizer G N` is a normal subgroup of `MulAut G`. -/
theorem autNormalizer_normal_of_isMulCommutative [hcomm : IsMulCommutative (MulAut G)]
    (N : Subgroup (Equiv.Perm G)) : (autNormalizer G N).Normal :=
  ⟨fun n hn α ↦ by rwa [hcomm.is_comm.comm α n, mul_inv_cancel_right]⟩

/-- When `MulAut G` is abelian, `conjGamma` descends across cosets of `autNormalizer`. -/
theorem conjGamma_eq_of_leftRel [hcomm : IsMulCommutative (MulAut G)]
    (γ : G → MulAut G) (hγ : IsGammaFunEq γ) (α₁ α₂ : MulAut G)
    (hrel : α₁⁻¹ * α₂ ∈ autNormalizer G (regularSubgroupOfGamma γ hγ)) (δ : G → MulAut G)
    (hδ : δ ∈ conjGammaOrbit γ) : conjGamma α₁ δ = conjGamma α₂ δ := by
  obtain ⟨β, rfl⟩ := mem_conjGammaOrbit_iff.mp hδ
  obtain ⟨m, hm, hα₂⟩ : ∃ m ∈ autNormalizer G (regularSubgroupOfGamma γ hγ), α₂ = α₁ * m :=
    ⟨α₁⁻¹ * α₂, hrel, (mul_inv_cancel_left α₁ α₂).symm⟩
  rw [hα₂, ← conjGamma_mul, ← conjGamma_mul, mul_assoc α₁ m β, hcomm.is_comm.comm m β,
    ← mul_assoc α₁ β m, conjGamma_mul (α₁ * β) m γ,
    (mem_autNormalizer_regularSubgroupOfGamma_iff γ hγ m).mp hm, conjGamma_mul]

/-- When `MulAut G` is abelian, the quotient
`MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)` acts on `conjGammaOrbit γ`. -/
@[expose, instance_reducible]
def conjGammaQuotientAction [hcomm : IsMulCommutative (MulAut G)] (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) :
    let _instNorm := autNormalizer_normal_of_isMulCommutative (regularSubgroupOfGamma γ hγ)
    MulAction (MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)) (conjGammaOrbit γ) :=
  let _instNorm := autNormalizer_normal_of_isMulCommutative (regularSubgroupOfGamma γ hγ)
  { smul q δ := Quotient.liftOn' q
      (fun α ↦ (⟨conjGamma α δ.1, by
        obtain ⟨β, hβ⟩ := mem_conjGammaOrbit_iff.mp δ.2
        exact mem_conjGammaOrbit_iff.mpr ⟨α * β, by rw [conjGamma_mul, hβ]⟩⟩ : conjGammaOrbit γ))
      (fun α₁ α₂ hrel ↦ Subtype.ext
        (conjGamma_eq_of_leftRel γ hγ α₁ α₂
          (QuotientGroup.leftRel_apply.mp hrel) δ.1 δ.2))
    one_smul δ := by
      change Quotient.liftOn' (QuotientGroup.mk (1 : MulAut G)) _ _ = δ
      exact Subtype.ext (conjGamma_one δ.1)
    mul_smul q₁ q₂ δ := by
      rcases QuotientGroup.mk_surjective q₁ with ⟨α₁, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨α₂, rfl⟩
      exact Subtype.ext (conjGamma_mul α₁ α₂ δ.1) }

/-- Definitional unfolding of `Holomorph.conjGammaQuotientAction`. -/
theorem conjGammaQuotientAction_def [hcomm : IsMulCommutative (MulAut G)] (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) :
    let _instNorm := autNormalizer_normal_of_isMulCommutative (regularSubgroupOfGamma γ hγ)
    conjGammaQuotientAction γ hγ =
      { smul := fun q δ ↦ Quotient.liftOn' q
          (fun α ↦ (⟨conjGamma α δ.1, by
            obtain ⟨β, hβ⟩ := mem_conjGammaOrbit_iff.mp δ.2
            exact mem_conjGammaOrbit_iff.mpr ⟨α * β, by rw [conjGamma_mul, hβ]⟩⟩ :
              conjGammaOrbit γ))
          (fun α₁ α₂ hrel ↦ Subtype.ext
            (conjGamma_eq_of_leftRel γ hγ α₁ α₂
              (QuotientGroup.leftRel_apply.mp hrel) δ.1 δ.2))
        one_smul := fun δ ↦ by
          change Quotient.liftOn' (QuotientGroup.mk (1 : MulAut G)) _ _ = δ
          exact Subtype.ext (conjGamma_one δ.1)
        mul_smul := fun q₁ q₂ δ ↦ by
          rcases QuotientGroup.mk_surjective q₁ with ⟨α₁, rfl⟩
          rcases QuotientGroup.mk_surjective q₂ with ⟨α₂, rfl⟩
          exact Subtype.ext (conjGamma_mul α₁ α₂ δ.1) } := by
  rfl

/-- Evaluation of `Holomorph.conjGammaQuotientAction` on a coset `QuotientGroup.mk α`. -/
@[simp]
theorem conjGammaQuotientAction_smul_mk [hcomm : IsMulCommutative (MulAut G)]
    (γ : G → MulAut G) (hγ : IsGammaFunEq γ) (α : MulAut G) (δ : conjGammaOrbit γ) :
    let _instNorm := autNormalizer_normal_of_isMulCommutative (regularSubgroupOfGamma γ hγ)
    let _instAct := conjGammaQuotientAction γ hγ
    (((QuotientGroup.mk α : MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)) • δ :
      conjGammaOrbit γ) : G → MulAut G) = conjGamma α δ.1 := by
  rfl

/-- When `MulAut G` is abelian, the quotient
`MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)` acts regularly (freely and
transitively) on `conjGammaOrbit γ`. -/
theorem conjGammaQuotientAction_isRegular [hcomm : IsMulCommutative (MulAut G)]
    (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    let _instNorm := autNormalizer_normal_of_isMulCommutative (regularSubgroupOfGamma γ hγ)
    let _instAct := conjGammaQuotientAction γ hγ
    ∀ x y : conjGammaOrbit γ,
      ∃! q : MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ), q • x = y := by
  intro _instNorm _instAct x y
  rcases x with ⟨_, hx⟩
  rcases y with ⟨_, hy⟩
  obtain ⟨α, rfl⟩ := mem_conjGammaOrbit_iff.mp hx
  obtain ⟨β, rfl⟩ := mem_conjGammaOrbit_iff.mp hy
  refine ⟨QuotientGroup.mk (β * α⁻¹), Subtype.ext ?_, fun q hq ↦ ?_⟩
  · change conjGamma (β * α⁻¹) (conjGamma α γ) = conjGamma β γ
    rw [← conjGamma_mul, mul_assoc, inv_mul_cancel, mul_one]
  · rcases QuotientGroup.mk_surjective q with ⟨θ, rfl⟩
    apply QuotientGroup.eq.mpr
    have hval : conjGamma (θ * α) γ = conjGamma β γ := by
      have h : conjGamma θ (conjGamma α γ) = conjGamma β γ := congrArg Subtype.val hq
      rwa [← conjGamma_mul] at h
    have hstab : conjGamma (β⁻¹ * (θ * α)) γ = γ := by
      rw [conjGamma_mul, hval, ← conjGamma_mul, inv_mul_cancel, conjGamma_one]
    have hcomm_eq : θ⁻¹ * (β * α⁻¹) = (β⁻¹ * (θ * α))⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, hcomm.is_comm.comm β α⁻¹, ← mul_assoc,
        hcomm.is_comm.comm θ⁻¹ α⁻¹]
    rw [hcomm_eq, Subgroup.inv_mem_iff, mem_autNormalizer_regularSubgroupOfGamma_iff]
    exact hstab

/-- Explicit bijection between `MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)` and
`conjGammaOrbit γ`. -/
noncomputable def quotientAutNormalizerEquivConjGammaOrbit (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) :
    (MulAut G ⧸ autNormalizer G (regularSubgroupOfGamma γ hγ)) ≃ conjGammaOrbit γ :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun α ↦ (⟨conjGamma α γ, mem_conjGammaOrbit_iff.mpr ⟨α, rfl⟩⟩ : conjGammaOrbit γ))
      (fun α₁ α₂ hrel ↦ Subtype.ext (by
        have h := (mem_autNormalizer_regularSubgroupOfGamma_iff γ hγ (α₁⁻¹ * α₂)).mp
          (QuotientGroup.leftRel_apply.mp hrel)
        have h1 := congrArg (conjGamma α₁) h
        rw [← conjGamma_mul, mul_inv_cancel_left] at h1
        exact h1.symm)))
    ⟨fun q₁ q₂ hq ↦ by
        rcases QuotientGroup.mk_surjective q₁ with ⟨α₁, rfl⟩
        rcases QuotientGroup.mk_surjective q₂ with ⟨α₂, rfl⟩
        apply QuotientGroup.eq.mpr
        rw [mem_autNormalizer_regularSubgroupOfGamma_iff]
        have hval : conjGamma α₁ γ = conjGamma α₂ γ := congrArg Subtype.val hq
        rw [conjGamma_mul, ← hval, ← conjGamma_mul, inv_mul_cancel, conjGamma_one],
      fun ⟨_, hδ⟩ ↦ by
        obtain ⟨α, rfl⟩ := mem_conjGammaOrbit_iff.mp hδ
        exact ⟨QuotientGroup.mk α, rfl⟩⟩

/-- Definitional unfolding of `Holomorph.quotientAutNormalizerEquivConjGammaOrbit`. -/
theorem quotientAutNormalizerEquivConjGammaOrbit_def (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    quotientAutNormalizerEquivConjGammaOrbit γ hγ =
      Equiv.ofBijective
        (fun q ↦ Quotient.liftOn' q
          (fun α ↦ (⟨conjGamma α γ, mem_conjGammaOrbit_iff.mpr ⟨α, rfl⟩⟩ : conjGammaOrbit γ))
          (fun α₁ α₂ hrel ↦ Subtype.ext (by
            have h := (mem_autNormalizer_regularSubgroupOfGamma_iff γ hγ (α₁⁻¹ * α₂)).mp
              (QuotientGroup.leftRel_apply.mp hrel)
            have h1 := congrArg (conjGamma α₁) h
            rw [← conjGamma_mul, mul_inv_cancel_left] at h1
            exact h1.symm)))
        ⟨fun q₁ q₂ hq ↦ by
            rcases QuotientGroup.mk_surjective q₁ with ⟨α₁, rfl⟩
            rcases QuotientGroup.mk_surjective q₂ with ⟨α₂, rfl⟩
            apply QuotientGroup.eq.mpr
            rw [mem_autNormalizer_regularSubgroupOfGamma_iff]
            have hval : conjGamma α₁ γ = conjGamma α₂ γ := congrArg Subtype.val hq
            rw [conjGamma_mul, ← hval, ← conjGamma_mul, inv_mul_cancel, conjGamma_one],
          fun ⟨_, hδ⟩ ↦ by
            obtain ⟨α, rfl⟩ := mem_conjGammaOrbit_iff.mp hδ
            exact ⟨QuotientGroup.mk α, rfl⟩⟩ := by
  rfl

/-- Evaluation of `Holomorph.quotientAutNormalizerEquivConjGammaOrbit` on `QuotientGroup.mk α`. -/
@[simp, grind =]
theorem coe_quotientAutNormalizerEquivConjGammaOrbit_mk (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) (α : MulAut G) :
    (quotientAutNormalizerEquivConjGammaOrbit γ hγ (QuotientGroup.mk α) : G → MulAut G) =
      conjGamma α γ := by
  rfl

/-- Evaluation of `(Holomorph.quotientAutNormalizerEquivConjGammaOrbit γ hγ).symm` on
`conjGamma α γ`. -/
@[simp, grind =]
theorem quotientAutNormalizerEquivConjGammaOrbit_symm_conjGamma (γ : G → MulAut G)
    (hγ : IsGammaFunEq γ) (α : MulAut G) :
    (quotientAutNormalizerEquivConjGammaOrbit γ hγ).symm
        ⟨conjGamma α γ, mem_conjGammaOrbit_iff.mpr ⟨α, rfl⟩⟩ =
      QuotientGroup.mk α := by
  apply (quotientAutNormalizerEquivConjGammaOrbit γ hγ).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Orbit-stabilizer product formula for `conjGammaOrbit γ`:
`|conjGammaOrbit γ| * |normalizer N ⊓ range (MulAut.toPerm G)| = |MulAut G|`. -/
theorem natCard_conjGammaOrbit_mul_eq (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    Nat.card (conjGammaOrbit γ) *
        Nat.card ↥(Subgroup.normalizer
          (regularSubgroupOfGamma γ hγ : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range) =
      Nat.card (MulAut G) := by
  have hq := Nat.card_congr (quotientAutNormalizerEquivConjGammaOrbit γ hγ)
  have hm := Nat.card_congr (autNormalizerMulEquiv (regularSubgroupOfGamma γ hγ)).toEquiv
  rw [← hq, ← Subgroup.index_eq_card, ← hm]
  exact Subgroup.index_mul_card (autNormalizer G (regularSubgroupOfGamma γ hγ))

/-- Orbit cardinality division formula for `conjGammaOrbit γ` on a finite group `G`. -/
theorem natCard_conjGammaOrbit_eq_div [Finite G] (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    Nat.card (conjGammaOrbit γ) =
      Nat.card (MulAut G) /
        Nat.card ↥(Subgroup.normalizer
          (regularSubgroupOfGamma γ hγ : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range) := by
  have hmul := natCard_conjGammaOrbit_mul_eq γ hγ
  have hfin : Finite (Equiv.Perm G) := inferInstance
  have hpos : 0 < Nat.card ↥(Subgroup.normalizer
      (regularSubgroupOfGamma γ hγ : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range) :=
    Nat.card_pos
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- Orbit cardinality division formula for `regularSubgroupOrbit (regularSubgroupOfGamma γ hγ)` on
a finite group `G`. -/
theorem natCard_regularSubgroupOrbit_eq_div [Finite G] (γ : G → MulAut G) (hγ : IsGammaFunEq γ) :
    Nat.card (regularSubgroupOrbit (regularSubgroupOfGamma γ hγ)) =
      Nat.card (MulAut G) /
        Nat.card ↥(Subgroup.normalizer
          (regularSubgroupOfGamma γ hγ : Set (Equiv.Perm G)) ⊓ (MulAut.toPerm G).range) := by
  rw [Nat.card_congr (regularSubgroupOrbitEquivConjGammaOrbit γ hγ)]
  exact natCard_conjGammaOrbit_eq_div γ hγ

end ConjugationOrbits

/-! ### 3. Concrete conjugation orbit witness on `ZMod 8` -/

section Witnesses

private lemma isMulCommutative_mulAut_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMulCommutative (MulAut G) :=
  ⟨⟨fun φ ψ ↦ (IsCyclic.mulAutMulEquiv G).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

private def zmodEightScaleGamma (x : Multiplicative (ZMod 8)) :
    MulAut (Multiplicative (ZMod 8)) where
  toFun y := Multiplicative.ofAdd ((2 * x.toAdd + 1) * y.toAdd)
  invFun y := Multiplicative.ofAdd ((2 * x.toAdd + 1) * y.toAdd)
  left_inv y := Multiplicative.toAdd.injective (by
    have h : (2 * x.toAdd + 1) * (2 * x.toAdd + 1) = 1 := by fin_cases x <;> decide
    simp [← mul_assoc, h])
  right_inv y := Multiplicative.toAdd.injective (by
    have h : (2 * x.toAdd + 1) * (2 * x.toAdd + 1) = 1 := by fin_cases x <;> decide
    simp [← mul_assoc, h])
  map_mul' y z := Multiplicative.toAdd.injective (by simp [mul_add])

private lemma isGammaFunEq_zmodEightScaleGamma : IsGammaFunEq zmodEightScaleGamma := by
  rw [isGammaFunEq_iff]
  intro a b; ext c
  change Multiplicative.toAdd (zmodEightScaleGamma ((zmodEightScaleGamma b) a * b) c) =
    Multiplicative.toAdd ((zmodEightScaleGamma b * zmodEightScaleGamma a) c)
  change (2 * ((2 * b.toAdd + 1) * a.toAdd + b.toAdd) + 1) * c.toAdd =
    (2 * b.toAdd + 1) * ((2 * a.toAdd + 1) * c.toAdd)
  ring

private lemma zmodEight_mulAut_toAdd (α : MulAut (Multiplicative (ZMod 8))) (x : ZMod 8) :
    (α (Multiplicative.ofAdd x)).toAdd = x * (α (Multiplicative.ofAdd 1)).toAdd := by
  have hnat : ∀ k : ℕ, (α (Multiplicative.ofAdd (k : ZMod 8))).toAdd =
      (k : ZMod 8) * (α (Multiplicative.ofAdd 1)).toAdd := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ofAdd_add, map_mul, toAdd_mul, ih, add_mul, one_mul]
  rw [← ZMod.natCast_zmod_val x, hnat]

private noncomputable def zmodEightAutEquivUnits :
    MulAut (Multiplicative (ZMod 8)) ≃ (ZMod 8)ˣ where
  toFun α :=
    { val := (α (Multiplicative.ofAdd 1)).toAdd
      inv := (α.symm (Multiplicative.ofAdd 1)).toAdd
      val_inv := by
        have h := zmodEight_mulAut_toAdd α (α.symm (Multiplicative.ofAdd 1)).toAdd
        rw [ofAdd_toAdd, α.apply_symm_apply, toAdd_ofAdd, mul_comm] at h
        exact h.symm
      inv_val := by
        have h := zmodEight_mulAut_toAdd α.symm (α (Multiplicative.ofAdd 1)).toAdd
        rw [ofAdd_toAdd, α.symm_apply_apply, toAdd_ofAdd, mul_comm] at h
        exact h.symm }
  invFun u :=
    { toFun := fun y ↦ Multiplicative.ofAdd ((u : ZMod 8) * y.toAdd)
      invFun := fun y ↦ Multiplicative.ofAdd ((u⁻¹ : (ZMod 8)ˣ).1 * y.toAdd)
      left_inv := fun y ↦ Multiplicative.toAdd.injective (by
        rw [toAdd_ofAdd, toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul])
      right_inv := fun y ↦ Multiplicative.toAdd.injective (by
        rw [toAdd_ofAdd, toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul])
      map_mul' := fun y z ↦ Multiplicative.toAdd.injective (by simp [mul_add]) }
  left_inv α := by
    ext y
    apply Multiplicative.toAdd.injective
    change (α (Multiplicative.ofAdd 1)).toAdd * y.toAdd = (α y).toAdd
    rw [mul_comm, ← zmodEight_mulAut_toAdd, ofAdd_toAdd]
  right_inv u := Units.ext <| by
    change (u : ZMod 8) * (1 : ZMod 8) = (u : ZMod 8)
    rw [mul_one]

private def zmodEightUnitsEquivFinFour : (ZMod 8)ˣ ≃ Fin 4 where
  toFun u := if (u : ZMod 8) = 1 then 0 else if (u : ZMod 8) = 3 then 1
    else if (u : ZMod 8) = 5 then 2 else 3
  invFun i := match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => ⟨3, 3, by decide, by decide⟩
    | ⟨2, _⟩ => ⟨5, 5, by decide, by decide⟩
    | ⟨3, _⟩ => ⟨7, 7, by decide, by decide⟩
  left_inv u := by
    have hmem : ∀ a b : ZMod 8, a * b = 1 → a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 := by decide
    rcases hmem u.1 u.2 u.val_inv with h | h | h | h <;>
      exact Units.ext (by dsimp only; rw [h]; decide)
  right_inv i := by
    fin_cases i <;> decide

private lemma mem_autNormalizer_zmodEightScaleGamma_iff
    (α : MulAut (Multiplicative (ZMod 8))) :
    α ∈ autNormalizer (Multiplicative (ZMod 8))
      (regularSubgroupOfGamma zmodEightScaleGamma isGammaFunEq_zmodEightScaleGamma) ↔
      (zmodEightAutEquivUnits α : ZMod 8) = 1 ∨
        (zmodEightAutEquivUnits α : ZMod 8) = 5 := by
  have hcomm : IsMulCommutative (MulAut (Multiplicative (ZMod 8))) :=
    isMulCommutative_mulAut_of_isCyclic
  rw [mem_autNormalizer_regularSubgroupOfGamma_iff, conjGamma_eq_self_iff_of_isMulCommutative]
  refine ⟨fun h ↦ ?_, fun hu x ↦ ?_⟩
  · have hx := MulEquiv.ext_iff.mp (h (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
    have hval := congrArg Multiplicative.toAdd hx
    have ha : (α (Multiplicative.ofAdd 1)).toAdd = (zmodEightAutEquivUnits α : ZMod 8) := rfl
    change (2 * (α (Multiplicative.ofAdd 1)).toAdd + 1) * 1 =
      (2 * (1 : ZMod 8) + 1) * 1 at hval
    rw [ha] at hval
    have hsol : ∀ a : ZMod 8, (2 * a + 1) * 1 = (2 * 1 + 1) * 1 → a = 1 ∨ a = 5 := by decide
    exact hsol _ hval
  · ext y
    change Multiplicative.toAdd (zmodEightScaleGamma (α x) y) =
      Multiplicative.toAdd (zmodEightScaleGamma x y)
    have hx := zmodEight_mulAut_toAdd α x.toAdd
    rw [ofAdd_toAdd] at hx
    change (2 * (α x).toAdd + 1) * y.toAdd = (2 * x.toAdd + 1) * y.toAdd
    rw [hx]
    have ha : (α (Multiplicative.ofAdd 1)).toAdd = (zmodEightAutEquivUnits α : ZMod 8) := rfl
    rw [ha]
    rcases hu with hu | hu
    · rw [hu, mul_one]
    · have h25 : (2 : ZMod 8) * 5 = 2 := by decide
      rw [hu, ← mul_assoc, mul_comm 2 x.toAdd, mul_assoc, h25, mul_comm x.toAdd 2]

/-- Conjugation orbit cardinality witness on `Multiplicative (ZMod 8)`: the gamma function
`zmodEightScaleGamma` has automorphism normalizer of cardinality `2` and conjugation orbit (and
regular-subgroup orbit) of cardinality `2 < |MulAut (ZMod 8)| = 4`. -/
theorem exists_conjGammaOrbit_card_two_zmod_eight :
    ∃ (γ : Multiplicative (ZMod 8) → MulAut (Multiplicative (ZMod 8)))
      (hγ : IsGammaFunEq γ),
      Nat.card (autNormalizer (Multiplicative (ZMod 8)) (regularSubgroupOfGamma γ hγ)) = 2 ∧
      Nat.card (conjGammaOrbit γ) = 2 ∧
      Nat.card (regularSubgroupOrbit (regularSubgroupOfGamma γ hγ)) = 2 := by
  let hγ := isGammaFunEq_zmodEightScaleGamma
  let N := regularSubgroupOfGamma zmodEightScaleGamma hγ
  have h1id : (zmodEightAutEquivUnits (1 : MulAut (Multiplicative (ZMod 8))) : ZMod 8) = 1 := by
    change ((1 : MulAut _) (Multiplicative.ofAdd 1)).toAdd = 1
    simp
  have h5mem :
      (zmodEightAutEquivUnits (zmodEightAutEquivUnits.symm ⟨5, 5, by decide, by decide⟩) :
        ZMod 8) = 5 := by
    rw [zmodEightAutEquivUnits.apply_symm_apply]
  let eNorm : autNormalizer (Multiplicative (ZMod 8)) N ≃ Bool :=
    { toFun := fun α ↦ decide ((zmodEightAutEquivUnits α.1 : ZMod 8) = 1)
      invFun := fun b ↦ if b then
          ⟨1, (mem_autNormalizer_zmodEightScaleGamma_iff 1).mpr (Or.inl h1id)⟩
        else
          ⟨zmodEightAutEquivUnits.symm ⟨5, 5, by decide, by decide⟩,
            (mem_autNormalizer_zmodEightScaleGamma_iff _).mpr (Or.inr h5mem)⟩
      left_inv := fun ⟨α, hα⟩ ↦ by
        rcases (mem_autNormalizer_zmodEightScaleGamma_iff α).mp hα with h1 | h5
        · have hαid : α = 1 :=
            zmodEightAutEquivUnits.injective (Units.ext (h1.trans h1id.symm))
          have hdec : decide ((zmodEightAutEquivUnits α : ZMod 8) = 1) = true :=
            decide_eq_true h1
          dsimp only
          rw [hdec]
          exact Subtype.ext hαid.symm
        · have h5ne1 : (zmodEightAutEquivUnits α : ZMod 8) ≠ 1 := by rw [h5]; decide
          have hαeq : α = zmodEightAutEquivUnits.symm ⟨5, 5, by decide, by decide⟩ :=
            zmodEightAutEquivUnits.injective (Units.ext (h5.trans h5mem.symm))
          have hdec : decide ((zmodEightAutEquivUnits α : ZMod 8) = 1) = false :=
            decide_eq_false h5ne1
          dsimp only
          rw [hdec]
          exact Subtype.ext hαeq.symm
      right_inv := fun b ↦ by
        cases b
        · have h5ne1 :
              (zmodEightAutEquivUnits
                (zmodEightAutEquivUnits.symm ⟨5, 5, by decide, by decide⟩) : ZMod 8) ≠ 1 := by
            rw [h5mem]; decide
          dsimp only
          exact decide_eq_false h5ne1
        · dsimp only
          exact decide_eq_true h1id }
  have hnorm_card : Nat.card (autNormalizer (Multiplicative (ZMod 8)) N) = 2 := by
    rw [Nat.card_congr eNorm, Nat.card_eq_fintype_card, Fintype.card_bool]
  have haut_card : Nat.card (MulAut (Multiplicative (ZMod 8))) = 4 := by
    rw [Nat.card_congr (zmodEightAutEquivUnits.trans zmodEightUnitsEquivFinFour),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hmul := natCard_conjGammaOrbit_mul_eq zmodEightScaleGamma hγ
  have hm := Nat.card_congr (autNormalizerMulEquiv N).toEquiv
  rw [← hm, hnorm_card, haut_card] at hmul
  have horb : Nat.card (conjGammaOrbit zmodEightScaleGamma) = 2 := by omega
  refine ⟨zmodEightScaleGamma, hγ, hnorm_card, horb, ?_⟩
  rw [Nat.card_congr (regularSubgroupOrbitEquivConjGammaOrbit zmodEightScaleGamma hγ)]
  exact horb

end Witnesses

end Holomorph
