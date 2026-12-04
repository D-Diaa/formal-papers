module

public import PaperLib.GroupTheory.Solvable.AndersonIhrig.SymmetricLift
public import PaperLib.GroupTheory.Solvable.AndersonIhrig.TwoCoreRigidity

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import PaperLib.GroupTheory.Solvable.AndersonIhrig.BaseTerraces
import PaperLib.GroupTheory.Solvable.AndersonIhrig.OddNormalLift

/-!
# Klein Four-Group Extensions and the Anderson–Ihrig Structure Proof

This module completes the proof of the Anderson–Ihrig (1993) theorem classifying sequenceability of
finite solvable binary groups:
1. Minimal-normal and Schur–Zassenhaus reduction showing that every finite group `G` possessing a
   nontrivial normal solvable subgroup `N` of odd cardinality with
   `G ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2)` reduces to an extension of the Klein four-group by
   `ZMod p` (`p ≥ 3` an odd prime), which is isomorphic either to
   `Multiplicative (ZMod 2 × ZMod (2 * p))` or to `DihedralGroup p × Multiplicative (ZMod 2)` and
   is therefore terraced.
2. Full structural case split on `P₀ = twoCore (G ⧸ oddCore G)` (via the Burnside–Roquette
   classification and `twoCore` automorphism rigidity) proving that the central quotient
   `G ⧸ binaryInvolutionSubgroup hbin` of every finite solvable binary group `G` not isomorphic to
   `QuaternionGroup 2` is terraced, and hence `G` is sequenceable by the Bailey–Anderson symmetric
   sequencing lift.

## Main results

- `PaperLib.AndersonIhrig.isTerraced_of_quotient_kleinFour_of_odd_nontrivial`: every finite group
  with a nontrivial normal odd-order solvable subgroup whose quotient is the Klein four-group is
  terraced.
- `PaperLib.AndersonIhrig.isTerraced_quotient_of_isSolvable_of_isBinaryGroup`: for every finite
  solvable binary group `G` with `¬ Nonempty (G ≃* QuaternionGroup 2)`, the central quotient
  `G ⧸ binaryInvolutionSubgroup hbin` is terraced.
- `PaperLib.AndersonIhrig.isSequenceable_of_isSolvable_of_isBinaryGroup`: every finite solvable
  binary group not isomorphic to `QuaternionGroup 2` is sequenceable.

## References

- B. A. Anderson and E. C. Ihrig, *Every finite solvable group with a unique element of order two,
  except the quaternion group, has a symmetric sequencing*, J. Combin. Des. **1**(1) (1993), 3–14.
-/

public section

open scoped commutatorElement

namespace PaperLib.AndersonIhrig

section Assembly

/-- Every finite group `G` possessing a nontrivial normal solvable subgroup `N` of odd
cardinality with `G ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2)` is terraced. -/
theorem isTerraced_of_quotient_kleinFour_of_odd_nontrivial {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (hodd : Odd (Nat.card N)) (hnt : N ≠ ⊥)
    (hklein : Nonempty (G ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2))) : IsTerraced G := by
  classical
  obtain ⟨eGN⟩ := hklein
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let cand : Finset (Subgroup G) := Finset.univ.filter fun M : Subgroup G ↦ M.Normal ∧ M < N
  have hbot_mem : (⊥ : Subgroup G) ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, bot_lt_iff_ne_bot.mpr hnt⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cand (fun K : Subgroup G ↦ Nat.card K)
    ⟨⊥, hbot_mem⟩
  obtain ⟨hM_norm, hMN⟩ := (Finset.mem_filter.mp hM_mem).2
  have hM_solv : Group.IsSolvable M := by
    let f : ↥(M.subgroupOf N) →* M :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hf_surj : Function.Surjective f := fun m ↦ ⟨⟨⟨m.1, hMN.le m.2⟩, m.2⟩, rfl⟩
    exact Group.isSolvable_of_surjective hf_surj
  have hM_odd : Odd (Nat.card M) := Odd.of_dvd_nat hodd (Subgroup.card_dvd_of_le hMN.le)
  refine @isTerraced_of_odd_isSolvable_normal G _ _ M hM_norm hM_solv hM_odd ?_
  let Q := G ⧸ M
  let πM := QuotientGroup.mk' M
  let V : Subgroup Q := N.map πM
  have hV_norm : V.Normal :=
    ⟨by
      rintro _ ⟨n, hn, rfl⟩ x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
      exact ⟨g * n * g⁻¹, (‹N.Normal›).conj_mem n hn g,
        by dsimp only [πM]; rw [map_mul, map_mul, map_inv]⟩⟩
  have hV_solv : Group.IsSolvable V := by
    let φ : N →* V :=
      { toFun := fun n ↦ ⟨πM n.1, ⟨n.1, n.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    exact Group.isSolvable_of_surjective hφ_surj
  have hV_odd : Odd (Nat.card V) := by
    let φ : N →* V :=
      { toFun := fun n ↦ ⟨πM n.1, ⟨n.1, n.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, n, hn, rfl⟩
      exact ⟨⟨n, hn⟩, rfl⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hQ : Nat.card (N ⧸ φ.ker) = Nat.card V :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [hQ] at hmul
    exact Odd.of_dvd_nat hodd ⟨Nat.card φ.ker, hmul⟩
  have hV_ne_bot : V ≠ ⊥ := fun hbot ↦ hMN.ne <| le_antisymm hMN.le fun n hn ↦ by
    have h1 : πM n = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨n, hn, rfl⟩)
    exact (QuotientGroup.eq_one_iff n).mp h1
  have hV_min : ∀ W : Subgroup Q, W.Normal → W ≤ V → W = ⊥ ∨ W = V := fun W hWn hWV ↦ by
    let M' : Subgroup G := W.comap πM
    have hM'_norm : M'.Normal := hWn.comap πM
    have hMM' : M ≤ M' := fun m hm ↦ by
      have h1 : πM m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      rw [Subgroup.mem_comap, h1]
      exact one_mem W
    have hM'N : M' ≤ N := fun g hg ↦ by
      obtain ⟨n, hn, hgn⟩ := hWV hg
      have hdiff : n⁻¹ * g ∈ M := (QuotientGroup.eq.mp hgn)
      simpa using N.mul_mem hn (hMN.le hdiff)
    rcases eq_or_lt_of_le hM'N with rfl | hlt
    · right
      apply le_antisymm hWV
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    · left
      have hle_card : Nat.card M' ≤ Nat.card M :=
        hM_max M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_norm, hlt⟩)
      have hMM'_eq : M = M' := Subgroup.eq_of_le_of_card_ge hMM' hle_card
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M w
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hMM'_eq.symm ▸ hw))
  -- Q ⧸ V ≃* Multiplicative (ZMod 2 × ZMod 2)
  have heQV : Nonempty (Q ⧸ V ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
    let ψ : Q →* G ⧸ N := QuotientGroup.lift M (QuotientGroup.mk' N)
      fun m hm ↦ (QuotientGroup.eq_one_iff m).mpr (hMN.le hm)
    have hψ_surj : Function.Surjective ψ := fun x ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact ⟨πM g, rfl⟩
    have hψ_ker : ψ.ker = V := by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
      change (QuotientGroup.mk' N) g = 1 ↔ (QuotientGroup.mk' M) g ∈ V
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨fun hgN ↦ ⟨g, hgN, rfl⟩, ?_⟩
      rintro ⟨n, hn, hgn⟩
      have hdiff : n⁻¹ * g ∈ M := QuotientGroup.eq.mp hgn
      simpa using N.mul_mem hn (hMN.le hdiff)
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      ((QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).trans eGN)⟩
  obtain ⟨eQV⟩ := heQV
  -- V is commutative of prime exponent p
  have hV_comm : ∀ x y : Q, x ∈ V → y ∈ V → x * y = y * x := by
    have : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).mpr hV_ne_bot
    have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial V
    let W : Subgroup Q := (commutator V).map V.subtype
    have hW_norm : W.Normal := by
      have htop_map : (⊤ : Subgroup V).map V.subtype = V := by ext x; simp
      have hW_eq : W = ⁅V, V⁆ := by
        dsimp only [W, commutator]
        rw [Subgroup.map_commutator, htop_map]
      rw [hW_eq]
      infer_instance
    have hWV : W ≤ V := by rintro _ ⟨v, _, rfl⟩; exact v.2
    have hW_ne_V : W ≠ V := fun heq ↦ hlt.ne <| eq_top_iff.mpr fun v _ ↦ by
      have hvW : v.1 ∈ W := by rw [heq]; exact v.2
      obtain ⟨u, hu, huv⟩ := hvW
      exact Subtype.ext huv ▸ hu
    have hW_bot : W = ⊥ := (hV_min W hW_norm hWV).resolve_right hW_ne_V
    intro x y hx hy
    have hmem : (⁅(⟨x, hx⟩ : V), ⟨y, hy⟩⁆ : V).1 ∈ W :=
      ⟨_, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    rw [hW_bot, Subgroup.mem_bot] at hmem
    exact commutatorElement_eq_one_iff_mul_comm.mp hmem
  have hV_gt1 : 1 < Nat.card V := by
    have : Nontrivial V := (Subgroup.nontrivial_iff_ne_bot V).mpr hV_ne_bot
    exact Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card V ≠ 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_odd : Odd p := Odd.of_dvd_nat hV_odd hp_dvd
  have hp_ge3 : 3 ≤ p := by
    have hp2 := hp_prime.two_le
    obtain ⟨r, hr⟩ := hp_odd
    omega
  let Vp : Subgroup Q :=
    { carrier := {x : Q | x ∈ V ∧ x ^ p = 1}
      one_mem' := ⟨one_mem V, one_pow p⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨V.mul_mem hx.1 hy.1, by
        have hc : Commute x y := hV_comm x y hx.1 hy.1
        rw [hc.mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun {x} hx ↦ ⟨V.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hVp_norm : Vp.Normal :=
    ⟨fun x hx q ↦ ⟨hV_norm.conj_mem x hx.1 q, by
      have hmap := map_pow (MulAut.conj q) x p
      simp only [MulAut.conj_apply] at hmap
      rw [← hmap, hx.2, mul_one, mul_inv_cancel]⟩⟩
  obtain ⟨v_init, hv_init_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
  have hv_init_Vp : v_init.1 ∈ Vp := ⟨v_init.2, by
    have ho : orderOf v_init.1 = p := by rw [Subgroup.orderOf_coe, hv_init_ord]
    rw [← ho, pow_orderOf_eq_one]⟩
  have hVp_ne_bot : Vp ≠ ⊥ := fun hbot ↦ by
    have h1 : v_init.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ hv_init_Vp)
    have ho : orderOf v_init.1 = p := by rw [Subgroup.orderOf_coe, hv_init_ord]
    rw [h1, orderOf_one] at ho
    exact hp_prime.ne_one ho.symm
  have hVp_eq : Vp = V := (hV_min Vp hVp_norm (fun _ hx ↦ hx.1)).resolve_left hVp_ne_bot
  have hV_exp : ∀ x ∈ V, x ^ p = 1 := fun x hx ↦ (hVp_eq ▸ hx : x ∈ Vp).2
  have hV_sq_ne1 : ∀ x ∈ V, x ≠ 1 → x ^ 2 ≠ 1 := fun x hx hne hsq ↦ hne <| by
    obtain ⟨r, hr⟩ := hp_odd
    have hxp : x ^ p = 1 := hV_exp x hx
    rw [hr, pow_add, pow_one, pow_mul, hsq, one_pow, one_mul] at hxp
    exact hxp
  -- Simultaneous eigenvector for the two Klein-4 involutions
  let πV := QuotientGroup.mk' V
  obtain ⟨s₁, hs₁⟩ := QuotientGroup.mk'_surjective V (eQV.symm (Multiplicative.ofAdd (1, 0)))
  obtain ⟨s₂, hs₂⟩ := QuotientGroup.mk'_surjective V (eQV.symm (Multiplicative.ofAdd (0, 1)))
  have hs₁_sq : s₁ ^ 2 ∈ V := (QuotientGroup.eq_one_iff (s₁ ^ 2)).mp <| by
    change πV (s₁ ^ 2) = 1
    rw [map_pow, hs₁, ← map_pow]
    apply eQV.injective
    simp only [map_pow, MulEquiv.apply_symm_apply, map_one]
    decide
  have hs₂_sq : s₂ ^ 2 ∈ V := (QuotientGroup.eq_one_iff (s₂ ^ 2)).mp <| by
    change πV (s₂ ^ 2) = 1
    rw [map_pow, hs₂, ← map_pow]
    apply eQV.injective
    simp only [map_pow, MulEquiv.apply_symm_apply, map_one]
    decide
  have hs12_comm : (s₁ * s₂) * (s₂ * s₁)⁻¹ ∈ V := (QuotientGroup.eq_one_iff _).mp <| by
    change πV ((s₁ * s₂) * (s₂ * s₁)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, hs₁, hs₂]
    apply eQV.injective
    simp only [mul_inv_rev, map_mul, MulEquiv.apply_symm_apply, map_inv, map_one]
    decide
  let τ₁ : Q → Q := fun x ↦ s₁ * x * s₁⁻¹
  let τ₂ : Q → Q := fun x ↦ s₂ * x * s₂⁻¹
  have hτ₁_mem : ∀ x ∈ V, τ₁ x ∈ V := fun x hx ↦ hV_norm.conj_mem x hx s₁
  have hτ₂_mem : ∀ x ∈ V, τ₂ x ∈ V := fun x hx ↦ hV_norm.conj_mem x hx s₂
  have hτ₁_inv : ∀ x ∈ V, τ₁ (τ₁ x) = x := fun x hx ↦ by
    dsimp [τ₁]
    have hc := hV_comm (s₁ ^ 2) x hs₁_sq hx
    calc s₁ * (s₁ * x * s₁⁻¹) * s₁⁻¹ = s₁ ^ 2 * x * (s₁ ^ 2)⁻¹ := by simp [sq, mul_assoc]
      _ = x * s₁ ^ 2 * (s₁ ^ 2)⁻¹ := by rw [hc]
      _ = x := by simp
  have hτ₂_inv : ∀ x ∈ V, τ₂ (τ₂ x) = x := fun x hx ↦ by
    dsimp [τ₂]
    have hc := hV_comm (s₂ ^ 2) x hs₂_sq hx
    calc s₂ * (s₂ * x * s₂⁻¹) * s₂⁻¹ = s₂ ^ 2 * x * (s₂ ^ 2)⁻¹ := by simp [sq, mul_assoc]
      _ = x * s₂ ^ 2 * (s₂ ^ 2)⁻¹ := by rw [hc]
      _ = x := by simp
  have hτ12 : ∀ x ∈ V, τ₁ (τ₂ x) = τ₂ (τ₁ x) := fun x hx ↦ by
    dsimp [τ₁, τ₂]
    let w := (s₁ * s₂) * (s₂ * s₁)⁻¹
    have hwV : w ∈ V := hs12_comm
    have hc := hV_comm w (s₂ * s₁ * x * (s₂ * s₁)⁻¹) hwV
      (hV_norm.conj_mem x hx (s₂ * s₁))
    calc s₁ * (s₂ * x * s₂⁻¹) * s₁⁻¹
        = w * (s₂ * s₁ * x * (s₂ * s₁)⁻¹) * w⁻¹ := by dsimp [w]; group
      _ = (s₂ * s₁ * x * (s₂ * s₁)⁻¹) * w * w⁻¹ := by rw [hc]
      _ = s₂ * (s₁ * x * s₁⁻¹) * s₂⁻¹ := by group
  have hv₀_ne1 : v_init.1 ≠ 1 := fun h1 ↦ by
    have ho : orderOf v_init.1 = p := by rw [Subgroup.orderOf_coe, hv_init_ord]
    rw [h1, orderOf_one] at ho
    exact hp_prime.ne_one ho.symm
  have hex_u : ∃ u ∈ V, u ≠ 1 ∧ (τ₁ u = u ∨ τ₁ u = u⁻¹) := by
    let v₀ := v_init.1
    have hv₀V : v₀ ∈ V := v_init.2
    by_cases hu_pos : v₀ * τ₁ v₀ ≠ 1
    · refine ⟨v₀ * τ₁ v₀, V.mul_mem hv₀V (hτ₁_mem v₀ hv₀V), hu_pos, Or.inl ?_⟩
      have hmul : τ₁ (v₀ * τ₁ v₀) = τ₁ v₀ * τ₁ (τ₁ v₀) := by dsimp [τ₁]; group
      rw [hmul, hτ₁_inv v₀ hv₀V, hV_comm (τ₁ v₀) v₀ (hτ₁_mem v₀ hv₀V) hv₀V]
    · push Not at hu_pos
      have hu_neg : v₀ * (τ₁ v₀)⁻¹ ≠ 1 := fun hneg ↦ by
        have hsq : v₀ ^ 2 = 1 := by
          calc v₀ ^ 2 = v₀ * v₀ := sq v₀
            _ = (v₀ * τ₁ v₀) * (v₀ * (τ₁ v₀)⁻¹) := by
              have hc := hV_comm (τ₁ v₀) v₀ (hτ₁_mem v₀ hv₀V) hv₀V
              calc v₀ * v₀ = v₀ * (v₀ * τ₁ v₀) * (τ₁ v₀)⁻¹ := by group
                _ = v₀ * (τ₁ v₀ * v₀) * (τ₁ v₀)⁻¹ := by rw [hc]
                _ = (v₀ * τ₁ v₀) * (v₀ * (τ₁ v₀)⁻¹) := by group
            _ = 1 * 1 := by rw [hu_pos, hneg]
            _ = 1 := mul_one 1
        exact hV_sq_ne1 v₀ hv₀V hv₀_ne1 hsq
      refine ⟨v₀ * (τ₁ v₀)⁻¹, V.mul_mem hv₀V (V.inv_mem (hτ₁_mem v₀ hv₀V)), hu_neg, Or.inr ?_⟩
      have hmul : τ₁ (v₀ * (τ₁ v₀)⁻¹) = τ₁ v₀ * (τ₁ (τ₁ v₀))⁻¹ := by dsimp [τ₁]; group
      rw [hmul, hτ₁_inv v₀ hv₀V, mul_inv_rev, inv_inv]
  obtain ⟨u, huV, hu_ne1, hτ₁u⟩ := hex_u
  have hex_v : ∃ v ∈ V, v ≠ 1 ∧ (τ₁ v = v ∨ τ₁ v = v⁻¹) ∧ (τ₂ v = v ∨ τ₂ v = v⁻¹) := by
    by_cases hv_pos : u * τ₂ u ≠ 1
    · refine ⟨u * τ₂ u, V.mul_mem huV (hτ₂_mem u huV), hv_pos, ?_, Or.inl ?_⟩
      · have hmul : τ₁ (u * τ₂ u) = τ₁ u * τ₁ (τ₂ u) := by dsimp [τ₁]; group
        rw [hmul, hτ12 u huV]
        rcases hτ₁u with h1 | h1
        · left; rw [h1]
        · right
          have h2 : τ₂ (u⁻¹) = (τ₂ u)⁻¹ := by dsimp [τ₂]; group
          rw [h1, h2, show (u * τ₂ u)⁻¹ = (τ₂ u)⁻¹ * u⁻¹ from mul_inv_rev u (τ₂ u),
            hV_comm u⁻¹ (τ₂ u)⁻¹ (V.inv_mem huV) (V.inv_mem (hτ₂_mem u huV))]
      · have hmul : τ₂ (u * τ₂ u) = τ₂ u * τ₂ (τ₂ u) := by dsimp [τ₂]; group
        rw [hmul, hτ₂_inv u huV, hV_comm (τ₂ u) u (hτ₂_mem u huV) huV]
    · push Not at hv_pos
      have hv_neg : u * (τ₂ u)⁻¹ ≠ 1 := fun hneg ↦ by
        have hsq : u ^ 2 = 1 := by
          have hc := hV_comm (τ₂ u) u (hτ₂_mem u huV) huV
          calc u ^ 2 = u * (u * τ₂ u) * (τ₂ u)⁻¹ := by rw [sq]; group
            _ = u * (τ₂ u * u) * (τ₂ u)⁻¹ := by rw [hc]
            _ = (u * τ₂ u) * (u * (τ₂ u)⁻¹) := by group
            _ = 1 := by rw [hv_pos, hneg, mul_one]
        exact hV_sq_ne1 u huV hu_ne1 hsq
      refine ⟨u * (τ₂ u)⁻¹, V.mul_mem huV (V.inv_mem (hτ₂_mem u huV)), hv_neg, ?_, Or.inr ?_⟩
      · have hmul : τ₁ (u * (τ₂ u)⁻¹) = τ₁ u * (τ₁ (τ₂ u))⁻¹ := by dsimp [τ₁]; group
        rw [hmul, hτ12 u huV]
        rcases hτ₁u with h1 | h1
        · left; rw [h1]
        · right
          have h2 : τ₂ (u⁻¹) = (τ₂ u)⁻¹ := by dsimp [τ₂]; group
          rw [h1, h2, inv_inv, show (u * (τ₂ u)⁻¹)⁻¹ = τ₂ u * u⁻¹ by group,
            hV_comm u⁻¹ (τ₂ u) (V.inv_mem huV) (hτ₂_mem u huV)]
      · have hmul : τ₂ (u * (τ₂ u)⁻¹) = τ₂ u * (τ₂ (τ₂ u))⁻¹ := by dsimp [τ₂]; group
        rw [hmul, hτ₂_inv u huV, mul_inv_rev, inv_inv]
  obtain ⟨v, hvV, hv_ne1, hτ₁v, hτ₂v⟩ := hex_v
  let Zv : Subgroup Q := Subgroup.zpowers v
  have hZv_le : Zv ≤ V := Subgroup.zpowers_le.mpr hvV
  have hQ_gen : Subgroup.closure ((V : Set Q) ∪ {s₁, s₂}) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    have hc_cases : ∀ w : ZMod 2 × ZMod 2, w = (0, 0) ∨ w = (1, 0) ∨ w = (0, 1) ∨ w = (1, 1) := by
      decide
    have hV_sub : V ≤ Subgroup.closure ((V : Set Q) ∪ {s₁, s₂}) := fun x hx ↦
      Subgroup.subset_closure (Set.mem_union_left _ hx)
    have hs₁_mem : s₁ ∈ Subgroup.closure ((V : Set Q) ∪ {s₁, s₂}) :=
      Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_insert s₁ _))
    have hs₂_mem : s₂ ∈ Subgroup.closure ((V : Set Q) ∪ {s₁, s₂}) :=
      Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem s₁ (by simp)))
    rcases hc_cases (Multiplicative.toAdd (eQV (πV q))) with hc0 | hc1 | hc2 | hc3
    · have hqV : q ∈ V := (QuotientGroup.eq_one_iff q).mp <| eQV.injective <| by
        change eQV (πV q) = eQV 1
        rw [map_one]; exact Multiplicative.toAdd.injective hc0
      exact hV_sub hqV
    · have hqV : s₁⁻¹ * q ∈ V := (QuotientGroup.eq_one_iff _).mp <| eQV.injective <| by
        change eQV (πV (s₁⁻¹ * q)) = eQV 1
        rw [map_mul, map_inv, map_mul, map_inv, show πV s₁ = _ from hs₁,
          eQV.apply_symm_apply, map_one]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, hc1, toAdd_one]
        decide
      have hq_eq : q = s₁ * (s₁⁻¹ * q) := by group
      rw [hq_eq]
      exact Subgroup.mul_mem _ hs₁_mem (hV_sub hqV)
    · have hqV : s₂⁻¹ * q ∈ V := (QuotientGroup.eq_one_iff _).mp <| eQV.injective <| by
        change eQV (πV (s₂⁻¹ * q)) = eQV 1
        rw [map_mul, map_inv, map_mul, map_inv, show πV s₂ = _ from hs₂,
          eQV.apply_symm_apply, map_one]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, hc2, toAdd_one]
        decide
      have hq_eq : q = s₂ * (s₂⁻¹ * q) := by group
      rw [hq_eq]
      exact Subgroup.mul_mem _ hs₂_mem (hV_sub hqV)
    · have hqV : (s₁ * s₂)⁻¹ * q ∈ V := (QuotientGroup.eq_one_iff _).mp <| eQV.injective <| by
        change eQV (πV ((s₁ * s₂)⁻¹ * q)) = eQV 1
        rw [map_mul, map_inv, map_mul, map_mul, map_inv, map_mul,
          show πV s₁ = _ from hs₁, show πV s₂ = _ from hs₂,
          eQV.apply_symm_apply, eQV.apply_symm_apply, map_one]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_inv, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, hc3, toAdd_one]
        decide
      have hq_eq : q = (s₁ * s₂) * ((s₁ * s₂)⁻¹ * q) := by group
      rw [hq_eq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hs₁_mem hs₂_mem) (hV_sub hqV)
  have hZv_norm : Zv.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hQ_gen, Subgroup.closure_le]
    rintro g (hgV | rfl | rfl)
    · change g ∈ Subgroup.normalizer (Zv : Set Q)
      rw [Subgroup.mem_normalizer_iff]
      intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hc := hV_comm g z hgV (hZv_le hz)
        rwa [hc, mul_inv_cancel_right]
      · have hz_eq : z = g⁻¹ * (g * z * g⁻¹) * g := by group
        have hc' := hV_comm g⁻¹ (g * z * g⁻¹) (V.inv_mem hgV) (hZv_le hz)
        rw [hz_eq, hc', inv_mul_cancel_right]
        exact hz
    · change g ∈ Subgroup.normalizer (Zv : Set Q)
      rw [Subgroup.mem_normalizer_iff]
      have hs₁_v : τ₁ v ∈ Zv := by
        rcases hτ₁v with h1 | h1
        · rw [h1]; exact Subgroup.mem_zpowers v
        · rw [h1]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers v)
      have hs₁_inv_v : g⁻¹ * v * g ∈ Zv := by
        have hv2 := hτ₁_inv v hvV
        dsimp [τ₁] at hv2
        have h : g⁻¹ * v * g = τ₁ v := by
          calc g⁻¹ * v * g = g⁻¹ * (g * (g * v * g⁻¹) * g⁻¹) * g := by rw [hv2]
            _ = g * v * g⁻¹ := by group
        rw [h]; exact hs₁_v
      intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hm := map_zpow (MulAut.conj g) v k
        simp only [MulAut.conj_apply] at hm
        rw [hm]
        exact zpow_mem hs₁_v k
      · obtain ⟨k, hkz⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hrev : z = g⁻¹ * (g * z * g⁻¹) * g := by group
        rw [hrev, ← hkz]
        have hm2 := map_zpow (MulAut.conj g⁻¹) v k
        simp only [MulAut.conj_apply, inv_inv] at hm2
        rw [hm2]
        exact zpow_mem hs₁_inv_v k
    · change g ∈ Subgroup.normalizer (Zv : Set Q)
      rw [Subgroup.mem_normalizer_iff]
      have hs₂_v : τ₂ v ∈ Zv := by
        rcases hτ₂v with h1 | h1
        · rw [h1]; exact Subgroup.mem_zpowers v
        · rw [h1]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers v)
      have hs₂_inv_v : g⁻¹ * v * g ∈ Zv := by
        have hv2 := hτ₂_inv v hvV
        dsimp [τ₂] at hv2
        have h : g⁻¹ * v * g = τ₂ v := by
          calc g⁻¹ * v * g = g⁻¹ * (g * (g * v * g⁻¹) * g⁻¹) * g := by rw [hv2]
            _ = g * v * g⁻¹ := by group
        rw [h]; exact hs₂_v
      intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hm := map_zpow (MulAut.conj g) v k
        simp only [MulAut.conj_apply] at hm
        rw [hm]
        exact zpow_mem hs₂_v k
      · obtain ⟨k, hkz⟩ := Subgroup.mem_zpowers_iff.mp hz
        have hrev : z = g⁻¹ * (g * z * g⁻¹) * g := by group
        rw [hrev, ← hkz]
        have hm2 := map_zpow (MulAut.conj g⁻¹) v k
        simp only [MulAut.conj_apply, inv_inv] at hm2
        rw [hm2]
        exact zpow_mem hs₂_inv_v k
  have hZv_ne_bot : Zv ≠ ⊥ := fun hbot ↦
    hv_ne1 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers v))
  have hZv_eq : Zv = V := (hV_min Zv hZv_norm hZv_le).resolve_left hZv_ne_bot
  have hv_ord : orderOf v = p := by
    have hdvd := orderOf_dvd_of_pow_eq_one (hV_exp v hvV)
    rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp
    · exact absurd (orderOf_eq_one_iff.mp h1) hv_ne1
    · exact hp
  have hV_card : Nat.card V = p := by rw [← hZv_eq, Nat.card_zpowers, hv_ord]
  have hV_idx : V.index = 4 := by
    rw [Subgroup.index_eq_card, Nat.card_congr eQV.toEquiv, Nat.card_eq_fintype_card]
    decide
  have hQ_card : Nat.card Q = 4 * p := by
    have hmul := V.card_mul_index
    rw [hV_card, hV_idx] at hmul
    linarith
  have hcop_VK : (Nat.card V).Coprime V.index := by
    rw [hV_card, hV_idx, show (4 : ℕ) = 2 ^ 2 by decide]
    exact (Nat.coprime_two_right.mpr hp_odd).pow_right 2
  obtain ⟨K, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_VK
  have hVK_disj : V ⊓ K = ⊥ := hcomp.disjoint.eq_bot
  let πVK : K →* Q ⧸ V := πV.comp K.subtype
  have hπVK_inj : Function.Injective πVK := (injective_iff_map_eq_one πVK).mpr fun k hk ↦ by
    have hkV : k.1 ∈ V := (QuotientGroup.eq_one_iff k.1).mp hk
    have hk_bot : k.1 ∈ V ⊓ K := ⟨hkV, k.2⟩
    rw [hVK_disj, Subgroup.mem_bot] at hk_bot
    exact Subtype.ext hk_bot
  have hK_card : Nat.card K = 4 := by
    have hmul := hcomp.card_mul_card
    rw [hV_card, hQ_card] at hmul
    have hp0 : 0 < p := hp_prime.pos
    nlinarith
  have hπVK_bij : Function.Bijective πVK := by
    have : Fintype K := Fintype.ofFinite K
    have : Fintype (Q ⧸ V) := Fintype.ofFinite (Q ⧸ V)
    refine (Fintype.bijective_iff_injective_and_card πVK).mpr ⟨hπVK_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hK_card,
      ← Subgroup.index_eq_card, hV_idx]
  let eK : K ≃* Multiplicative (ZMod 2 × ZMod 2) :=
    (MulEquiv.ofBijective πVK hπVK_bij).trans eQV
  have hK_comm : ∀ x y : K, x * y = y * x := fun x y ↦
    eK.injective (by rw [map_mul, map_mul, mul_comm])
  have hK_sq : ∀ x : K, (x : Q) ^ 2 = 1 := fun x ↦ by
    have hx2 : x ^ 2 = 1 := eK.injective <| by
      rw [map_pow, map_one]
      revert x; intro x
      exact (by decide : ∀ w : Multiplicative (ZMod 2 × ZMod 2), w ^ 2 = 1) (eK x)
    exact congrArg Subtype.val hx2
  have hK_act : ∀ k : K, (k : Q) * v * (k : Q)⁻¹ = v ∨ (k : Q) * v * (k : Q)⁻¹ = v⁻¹ := fun k ↦ by
    obtain ⟨c, hc_lt, hc_eq⟩ := exists_lt_pow_eq_of_mem_zpowers hv_ord hp_prime.pos
      (hZv_eq.symm ▸ hV_norm.conj_mem v hvV k.1)
    have hcc : v ^ (c * c) = v ^ 1 := by
      have hm := map_pow (MulAut.conj k.1) v c
      simp only [MulAut.conj_apply, ← hc_eq, ← pow_mul] at hm
      calc v ^ (c * c) = k.1 * (k.1 * v * k.1⁻¹) * k.1⁻¹ := by rw [← hm, hc_eq]
        _ = (k.1 ^ 2) * v * (k.1 ^ 2)⁻¹ := by simp [sq, mul_assoc]
        _ = v ^ 1 := by rw [hK_sq k]; simp
    rcases eq_or_ne c 0 with rfl | hc_ne0
    · exfalso
      rw [pow_zero] at hc_eq
      have hv1 : v = 1 := (MulAut.conj k.1).injective (hc_eq.symm.trans (map_one _).symm)
      rw [hv1, orderOf_one] at hv_ord
      omega
    · let d : ℕ := c - 1
      have hcd : c = d + 1 := by omega
      have hsq_eq : d * (d + 2) + 1 = c * c := by rw [hcd]; ring
      have hd_pow : v ^ (d * (d + 2)) = 1 := by
        apply mul_right_cancel (b := v)
        rw [← pow_succ, hsq_eq, hcc, pow_one, one_mul]
      have hdvd : p ∣ d * (d + 2) := hv_ord ▸ orderOf_dvd_of_pow_eq_one hd_pow
      rcases hp_prime.dvd_mul.mp hdvd with hdvd1 | hdvd2
      · left
        have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd1 (by omega)
        rw [← hc_eq, hcd, hd0, zero_add, pow_one]
      · right
        have hle : p ≤ d + 2 := Nat.le_of_dvd (by omega) hdvd2
        have hcp : c + 1 = p := by omega
        rw [← hc_eq]
        apply mul_eq_one_iff_eq_inv.mp
        rw [← pow_succ, hcp, ← hv_ord, pow_orderOf_eq_one]
  -- Define cyclic isomorphism ZMod p -> V
  let vHom : Multiplicative (ZMod p) →* Q :=
    { toFun := fun i ↦ v ^ (Multiplicative.toAdd i).val
      map_one' := by simp
      map_mul' := fun i j ↦ by
        change v ^ (Multiplicative.toAdd i + Multiplicative.toAdd j).val =
          v ^ (Multiplicative.toAdd i).val * v ^ (Multiplicative.toAdd j).val
        rw [ZMod.val_add]
        calc v ^ (((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val) % p)
            = v ^ (((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val) % orderOf v) := by
              rw [hv_ord]
          _ = v ^ ((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val) :=
              pow_mod_orderOf _ _
          _ = v ^ (Multiplicative.toAdd i).val * v ^ (Multiplicative.toAdd j).val :=
              pow_add _ _ _ }
  by_cases hcent : ∀ k : K, (k : Q) * v * (k : Q)⁻¹ = v
  · -- Abelian case: Q ≃* Multiplicative (ZMod 2 × ZMod (2 * p))
    have hv_cent_K : ∀ (i : Multiplicative (ZMod p)) (k : K),
        Commute (vHom i) (k : Q) := fun i k ↦ by
      have hvk : Commute v (k : Q) := (mul_inv_eq_iff_eq_mul.mp (hcent k)).symm
      exact hvk.pow_left _
    let φ : Multiplicative (ZMod p) × K →* Q :=
      { toFun := fun ⟨i, k⟩ ↦ vHom i * k.1
        map_one' := by simp
        map_mul' := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ ↦ by
          dsimp only
          rw [map_mul, Subgroup.coe_mul]
          calc vHom i₁ * vHom i₂ * (k₁.1 * k₂.1)
              = vHom i₁ * (vHom i₂ * k₁.1) * k₂.1 := by group
            _ = vHom i₁ * (k₁.1 * vHom i₂) * k₂.1 := by rw [(hv_cent_K i₂ k₁).eq]
            _ = (vHom i₁ * k₁.1) * (vHom i₂ * k₂.1) := by group }
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ⟨i, k⟩ h1 ↦ by
      have hkV : k.1 ∈ V := by
        have hvi : vHom i ∈ V := pow_mem hvV _
        have hkeq : k.1 = (vHom i)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [hkeq]; exact V.inv_mem hvi
      have hk1 : k = 1 := Subtype.ext <| Subgroup.mem_bot.mp (hVK_disj ▸ ⟨hkV, k.2⟩)
      subst hk1
      change v ^ (Multiplicative.toAdd i).val * (1 : K).1 = 1 at h1
      rw [OneMemClass.coe_one, mul_one] at h1
      have hdvd : orderOf v ∣ (Multiplicative.toAdd i).val := orderOf_dvd_of_pow_eq_one h1
      rw [hv_ord] at hdvd
      have hi0 : (Multiplicative.toAdd i).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd i).val_lt
      have hi_eq : i = 1 := Multiplicative.toAdd.injective <| by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd i), hi0, Nat.cast_zero, toAdd_one]
      exact Prod.ext hi_eq rfl
    have hφ_bij : Function.Bijective φ := by
      have : Fintype (Multiplicative (ZMod p) × K) := Fintype.ofFinite _
      have : Fintype Q := Fintype.ofFinite Q
      refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
        Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, hK_card, hQ_card]
      ring
    let eCRT : ZMod (2 * p) ≃+ ZMod 2 × ZMod p :=
      (ZMod.chineseRemainder (Nat.coprime_two_left.mpr hp_odd)).toAddEquiv
    let eAdd : ZMod 2 × ZMod (2 * p) ≃+ ZMod p × (ZMod 2 × ZMod 2) :=
      { toFun := fun ⟨b, x⟩ ↦ ( (eCRT x).2, (b, (eCRT x).1) )
        invFun := fun ⟨y, ⟨b, c⟩⟩ ↦ ( b, eCRT.symm (c, y) )
        left_inv := fun ⟨b, x⟩ ↦ by simp
        right_inv := fun ⟨y, ⟨b, c⟩⟩ ↦ by simp
        map_add' := fun ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ ↦ by ext <;> simp [map_add] }
    let eMul : Multiplicative (ZMod 2 × ZMod (2 * p)) ≃* Q :=
      eAdd.toMultiplicative.trans <|
        (MulEquiv.prodCongr (MulEquiv.refl _) eK.symm).trans (MulEquiv.ofBijective φ hφ_bij)
    exact (MulEquiv.isTerraced_iff eMul).mp
      ((isTerraced_multiplicative_iff _).mpr
        (isAddTerraced_zmod_two_prod_two_mul_odd hp_odd hp_ge3))
  · -- Dihedral case: Q ≃* DihedralGroup p × Multiplicative (ZMod 2)
    push Not at hcent
    obtain ⟨s₀, hs₀_not⟩ := hcent
    have hs₀_inv : (s₀ : Q) * v * (s₀ : Q)⁻¹ = v⁻¹ := (hK_act s₀).resolve_left hs₀_not
    have hs₀_ne1 : s₀ ≠ 1 := fun h1 ↦ hs₀_not (by rw [h1]; simp)
    -- Pick a non-identity element of K different from s₀
    have hex_t₀ : ∃ t₀ : K, t₀ ≠ 1 ∧ t₀ ≠ s₀ := by
      let a₁ := eK.symm (Multiplicative.ofAdd (1, 0))
      let a₂ := eK.symm (Multiplicative.ofAdd (0, 1))
      have ha₁_1 : a₁ ≠ 1 := fun h ↦ by have := congrArg eK h; simp [a₁] at this
      have ha₂_1 : a₂ ≠ 1 := fun h ↦ by have := congrArg eK h; simp [a₂] at this
      have ha12 : a₁ ≠ a₂ := fun h ↦ by have := congrArg eK h; simp [a₁, a₂] at this
      by_cases hs1 : s₀ = a₁
      · exact ⟨a₂, ha₂_1, hs1 ▸ ha12.symm⟩
      · exact ⟨a₁, ha₁_1, Ne.symm hs1⟩
    obtain ⟨t₀, ht₀_ne1, ht₀_nes⟩ := hex_t₀
    have hex_z₀ : ∃ z₀ : K, z₀ ≠ 1 ∧ z₀ ≠ s₀ ∧ (z₀ : Q) * v * (z₀ : Q)⁻¹ = v := by
      rcases hK_act t₀ with ht_pos | ht_neg
      · exact ⟨t₀, ht₀_ne1, ht₀_nes, ht_pos⟩
      · refine ⟨s₀ * t₀, ?_, ?_, ?_⟩
        · intro h1
          have hsq : s₀ * s₀ = 1 := Subtype.ext (by rw [Subgroup.coe_mul, ← sq, hK_sq]; rfl)
          exact ht₀_nes (by calc t₀ = 1 * t₀ := (one_mul t₀).symm
            _ = (s₀ * s₀) * t₀ := by rw [hsq]
            _ = s₀ * (s₀ * t₀) := mul_assoc _ _ _
            _ = s₀ := by rw [h1, mul_one])
        · intro hs
          exact ht₀_ne1 (mul_left_cancel (hs.trans (mul_one s₀).symm))
        · calc ((s₀ * t₀ : K) : Q) * v * ((s₀ * t₀ : K) : Q)⁻¹
              = s₀.1 * (t₀.1 * v * t₀.1⁻¹) * s₀.1⁻¹ := by simp [mul_assoc]
            _ = s₀.1 * v⁻¹ * s₀.1⁻¹ := by rw [ht_neg]
            _ = (s₀.1 * v * s₀.1⁻¹)⁻¹ := by group
            _ = v := by rw [hs₀_inv, inv_inv]
    obtain ⟨z₀, hz₀_ne1, hz₀_nes, hz₀_cent⟩ := hex_z₀
    let s : Q := s₀.1
    let z : Q := z₀.1
    have hs_sq : s ^ 2 = 1 := hK_sq s₀
    have hz_sq : z ^ 2 = 1 := hK_sq z₀
    have hsz_comm : z * s = s * z := congrArg Subtype.val (hK_comm z₀ s₀)
    have hzv_comm : z * v = v * z := mul_inv_eq_iff_eq_mul.mp hz₀_cent
    have hv_cast : ∀ i : ZMod p, v ^ (ZMod.cast i : ℤ) = v ^ i.val := fun i ↦ by
      have hp_dvd_diff : (p : ℤ) ∣ (ZMod.cast i : ℤ) - (i.val : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_zmod_cast,
          Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hv_ord]
      exact (Int.modEq_iff_dvd.mpr hp_dvd_diff).symm
    let dFun : DihedralGroup p → Q
      | .r i => v ^ (ZMod.cast i : ℤ)
      | .sr i => s * v ^ (ZMod.cast i : ℤ)
    let hd_hom : DihedralGroup p →* Q :=
      { toFun := dFun
        map_one' := by
          change v ^ (ZMod.cast (0 : ZMod p) : ℤ) = 1
          rw [hv_cast, ZMod.val_zero, pow_zero]
        map_mul' := by
          let pv : {f : ℤ →+ Additive Q // f (p : ℤ) = 0} :=
            ⟨zmultiplesHom (Additive Q) (Additive.ofMul v), Additive.toMul.injective <| by
              rw [zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, zpow_natCast,
                ← hv_ord, pow_orderOf_eq_one, toMul_zero]⟩
          let fv := (ZMod.lift p pv).toMultiplicativeLeft
          have hfv_int (t : ℤ) : fv (Multiplicative.ofAdd (t : ZMod p)) = v ^ t := by
            have h := ZMod.lift_coe p pv t
            simpa only [fv, pv, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
              toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
              congrArg Additive.toMul h
          have hfv (i : ZMod p) : fv (Multiplicative.ofAdd i) = v ^ (ZMod.cast i : ℤ) := by
            simpa only [ZMod.intCast_zmod_cast] using hfv_int (ZMod.cast i : ℤ)
          have hadd (i j : ZMod p) :
              v ^ (ZMod.cast (i + j) : ℤ) = v ^ (ZMod.cast i : ℤ) * v ^ (ZMod.cast j : ℤ) := by
            simpa only [← ofAdd_add, hfv] using
              fv.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j)
          have hneg (i : ZMod p) :
              v ^ (ZMod.cast (-i) : ℤ) = (v ^ (ZMod.cast i : ℤ))⁻¹ := by
            simpa only [← ofAdd_neg, hfv] using fv.map_inv (Multiplicative.ofAdd i)
          have hss : s * s = 1 := by rwa [← sq]
          have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
          have hmove (i : ZMod p) :
              v ^ (ZMod.cast i : ℤ) * s = s * v ^ (ZMod.cast (-i) : ℤ) := by
            rw [hneg]
            have hcz : s * v ^ (ZMod.cast i : ℤ) * s⁻¹ = (s * v * s⁻¹) ^ (ZMod.cast i : ℤ) :=
              map_zpow (MulAut.conj s) v (ZMod.cast i : ℤ)
            rw [hs₀_inv, inv_zpow, hs_inv] at hcz
            calc v ^ (ZMod.cast i : ℤ) * s
                = (s * s) * v ^ (ZMod.cast i : ℤ) * s := by rw [hss, one_mul]
              _ = s * (s * v ^ (ZMod.cast i : ℤ) * s) := by group
              _ = s * (v ^ (ZMod.cast i : ℤ))⁻¹ := by rw [hcz]
          rintro (i | i) (j | j)
          · simp only [DihedralGroup.r_mul_r, dFun, hadd]
          · simp only [DihedralGroup.r_mul_sr, dFun]
            rw [← mul_assoc, hmove, mul_assoc, ← hadd, neg_add_eq_sub]
          · simp only [DihedralGroup.sr_mul_r, dFun, hadd, mul_assoc]
          · simp only [DihedralGroup.sr_mul_sr, dFun]
            calc v ^ (ZMod.cast (j - i) : ℤ)
                = v ^ (ZMod.cast (-i) : ℤ) * v ^ (ZMod.cast j : ℤ) := by
                  rw [show j - i = -i + j by ring, hadd]
              _ = v ^ (ZMod.cast (-i) : ℤ) * (s * s) * v ^ (ZMod.cast j : ℤ) := by
                  rw [hss, mul_one]
              _ = (v ^ (ZMod.cast (-i) : ℤ) * s) * (s * v ^ (ZMod.cast j : ℤ)) := by group
              _ = (s * v ^ (ZMod.cast (- -i) : ℤ)) * (s * v ^ (ZMod.cast j : ℤ)) := by rw [hmove]
              _ = s * v ^ (ZMod.cast i : ℤ) * (s * v ^ (ZMod.cast j : ℤ)) := by rw [neg_neg] }
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    let zHom : Multiplicative (ZMod 2) →* Q :=
      { toFun := fun b ↦ z ^ (Multiplicative.toAdd b).val
        map_one' := by simp
        map_mul' := fun b₁ b₂ ↦ by
          have hb : ∀ a c : ZMod 2, z ^ (a + c).val = z ^ a.val * z ^ c.val := by
            intro a c
            rcases hz2 a with rfl | rfl <;> rcases hz2 c with rfl | rfl
            · simp
            · simp
            · simp
            · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
              rw [h11, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, ← sq, hz_sq]
          exact hb _ _ }
    have hdz_comm : ∀ (d : DihedralGroup p) (b : Multiplicative (ZMod 2)),
        Commute (hd_hom d) (zHom b) := by
      intro d b
      have hzv_c : Commute v z := hzv_comm.symm
      have hsz_c : Commute s z := hsz_comm.symm
      have hdz : Commute (hd_hom d) z := by
        rcases d with i | i
        · change Commute (v ^ (ZMod.cast i : ℤ)) z
          rw [hv_cast]
          exact hzv_c.pow_left i.val
        · change Commute (s * v ^ (ZMod.cast i : ℤ)) z
          rw [hv_cast]
          exact hsz_c.mul_left (hzv_c.pow_left i.val)
      exact hdz.pow_right _
    let ψ : DihedralGroup p × Multiplicative (ZMod 2) →* Q :=
      { toFun := fun ⟨d, b⟩ ↦ hd_hom d * zHom b
        map_one' := by simp
        map_mul' := fun ⟨d₁, b₁⟩ ⟨d₂, b₂⟩ ↦ by
          dsimp only
          rw [map_mul, map_mul]
          calc hd_hom d₁ * hd_hom d₂ * (zHom b₁ * zHom b₂)
              = hd_hom d₁ * (hd_hom d₂ * zHom b₁) * zHom b₂ := by group
            _ = hd_hom d₁ * (zHom b₁ * hd_hom d₂) * zHom b₂ := by rw [(hdz_comm d₂ b₁).eq]
            _ = (hd_hom d₁ * zHom b₁) * (hd_hom d₂ * zHom b₂) := by group }
    have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun ⟨d, b⟩ h1 ↦ by
      rcases d with i | i
      · change v ^ (ZMod.cast i : ℤ) * z ^ (Multiplicative.toAdd b).val = 1 at h1
        rw [hv_cast] at h1
        have hz_in_V : z ^ (Multiplicative.toAdd b).val ∈ V ⊓ K :=
          ⟨by rw [eq_inv_of_mul_eq_one_right h1]; exact V.inv_mem (pow_mem hvV _),
           pow_mem z₀.2 _⟩
        rw [hVK_disj, Subgroup.mem_bot] at hz_in_V
        have hb0 : Multiplicative.toAdd b = 0 := by
          rcases hz2 (Multiplicative.toAdd b) with hb0 | hb1
          · exact hb0
          · exfalso
            rw [hb1, ZMod.val_one, pow_one] at hz_in_V
            exact hz₀_ne1 (Subtype.ext hz_in_V)
        have hb1 : b = 1 := Multiplicative.toAdd.injective hb0
        rw [hb0, ZMod.val_zero, pow_zero, mul_one] at h1
        have hdvd : orderOf v ∣ i.val := orderOf_dvd_of_pow_eq_one h1
        rw [hv_ord] at hdvd
        have hi0 : i = 0 := by
          rw [← ZMod.natCast_zmod_val i,
            Nat.eq_zero_of_dvd_of_lt hdvd i.val_lt, Nat.cast_zero]
        exact Prod.ext (congrArg DihedralGroup.r hi0) hb1
      · exfalso
        change s * v ^ (ZMod.cast i : ℤ) * z ^ (Multiplicative.toAdd b).val = 1 at h1
        rw [hv_cast] at h1
        have hsv : s * v ^ i.val = (v ^ i.val)⁻¹ * s := by
          have hm : s * v ^ i.val * s⁻¹ = (s * v * s⁻¹) ^ i.val :=
            map_pow (MulAut.conj s) v i.val
          have hs_act : s * v * s⁻¹ = v⁻¹ := hs₀_inv
          rw [hs_act, inv_pow] at hm
          calc s * v ^ i.val = (s * v ^ i.val * s⁻¹) * s := by simp
            _ = (v ^ i.val)⁻¹ * s := by rw [hm]
        rw [hsv, mul_assoc] at h1
        have hsz_in_V : s * z ^ (Multiplicative.toAdd b).val ∈ V ⊓ K :=
          ⟨by
            have heq : s * z ^ (Multiplicative.toAdd b).val = v ^ i.val := by
              have := eq_inv_of_mul_eq_one_right h1
              rwa [inv_inv] at this
            rw [heq]; exact pow_mem hvV _,
           K.mul_mem s₀.2 (pow_mem z₀.2 _)⟩
        rw [hVK_disj, Subgroup.mem_bot] at hsz_in_V
        rcases hz2 (Multiplicative.toAdd b) with hb0 | hb1
        · rw [hb0, ZMod.val_zero, pow_zero, mul_one] at hsz_in_V
          exact hs₀_ne1 (Subtype.ext hsz_in_V)
        · rw [hb1, ZMod.val_one, pow_one] at hsz_in_V
          have hzeq : z = s := by
            calc z = 1 * z := (one_mul z).symm
              _ = (s * s) * z := by rw [← sq, hs_sq]
              _ = s * (s * z) := mul_assoc _ _ _
              _ = s := by rw [hsz_in_V, mul_one]
          exact hz₀_nes (Subtype.ext hzeq)
    have hψ_bij : Function.Bijective ψ := by
      have : Fintype (DihedralGroup p × Multiplicative (ZMod 2)) := Fintype.ofFinite _
      have : Fintype Q := Fintype.ofFinite Q
      refine (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
        Nat.card_eq_fintype_card, DihedralGroup.card, Nat.card_eq_fintype_card,
        Fintype.card_multiplicative, ZMod.card, hQ_card]
      ring
    exact (MulEquiv.isTerraced_iff (MulEquiv.ofBijective ψ hψ_bij)).mp
      (isTerraced_dihedralGroup_odd_prod_zmod_two hp_odd hp_ge3)

private noncomputable def cyclicMulEquivZMod {G : Type*} [Group G] [Finite G] (hcyc : IsCyclic G) :
    G ≃* Multiplicative (ZMod (Nat.card G)) := by
  let n := Nat.card G
  have hn_pos : 0 < n := Nat.card_pos
  have : NeZero n := ⟨by omega⟩
  have hex : ∃ g : G, orderOf g = n := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  let g : G := hex.choose
  have hg_ord : orderOf g = n := hex.choose_spec
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun i ↦ g ^ (Multiplicative.toAdd i).val
      map_one' := by simp
      map_mul' := fun i j ↦ by
        change g ^ (Multiplicative.toAdd i + Multiplicative.toAdd j).val =
          g ^ (Multiplicative.toAdd i).val * g ^ (Multiplicative.toAdd j).val
        have hmod : ((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val) % n =
            ((Multiplicative.toAdd i).val + (Multiplicative.toAdd j).val) % orderOf g := by
          rw [hg_ord]
        rw [ZMod.val_add, hmod, pow_mod_orderOf, pow_add] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun i hi ↦ by
    change g ^ (Multiplicative.toAdd i).val = 1 at hi
    have hdvd : orderOf g ∣ (Multiplicative.toAdd i).val := orderOf_dvd_of_pow_eq_one hi
    rw [hg_ord] at hdvd
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (Multiplicative.toAdd i).val_lt
    exact Multiplicative.toAdd.injective <| by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd i), h0, Nat.cast_zero, toAdd_one]
  have hφ_bij : Function.Bijective φ := by
    have : Fintype G := Fintype.ofFinite G
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card]
  exact (MulEquiv.ofBijective φ hφ_bij).symm

private def mulAutCongr {A B : Type*} [Mul A] [Mul B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun α := e.symm.trans (α.trans e)
  invFun β := e.trans (β.trans e.symm)
  left_inv α := by ext x; simp
  right_inv β := by ext y; simp
  map_mul' α₁ α₂ := by ext y; simp [MulAut.mul_def]

private lemma exists_mul_of_mem_sup_normal {G : Type*} [Group G] (A B : Subgroup G)
    [hA : A.Normal] {g : G} (hg : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let S : Subgroup G :=
    { carrier := {x : G | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
      one_mem' := ⟨1, one_mem A, 1, one_mem B, mul_one 1⟩
      mul_mem' := fun {x y} ⟨a₁, ha₁, b₁, hb₁, hxy₁⟩ ⟨a₂, ha₂, b₂, hb₂, hxy₂⟩ ↦
        ⟨a₁ * (b₁ * a₂ * b₁⁻¹), A.mul_mem ha₁ (hA.conj_mem a₂ ha₂ b₁),
          b₁ * b₂, B.mul_mem hb₁ hb₂, by subst hxy₁; subst hxy₂; group⟩
      inv_mem' := fun {x} ⟨a, ha, b, hb, hxy⟩ ↦
        ⟨b⁻¹ * a⁻¹ * b, by
          have h := hA.conj_mem a⁻¹ (A.inv_mem ha) b⁻¹
          rwa [inv_inv] at h,
          b⁻¹, B.inv_mem hb, by subst hxy; group⟩ }
  have hAS : A ≤ S := fun a ha ↦ ⟨a, ha, 1, one_mem B, mul_one a⟩
  have hBS : B ≤ S := fun b hb ↦ ⟨1, one_mem A, b, hb, one_mul b⟩
  exact (sup_le hAS hBS) hg

/-- For every finite solvable binary group `G` not isomorphic to `QuaternionGroup 2`, the central
quotient `G ⧸ binaryInvolutionSubgroup hbin` is terraced. -/
theorem isTerraced_quotient_of_isSolvable_of_isBinaryGroup {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hbin : IsBinaryGroup G)
    (hnotQ8 : ¬ Nonempty (G ≃* QuaternionGroup 2)) :
    IsTerraced (G ⧸ binaryInvolutionSubgroup hbin) := by
  let Z := binaryInvolutionSubgroup hbin
  let N := oddCore G
  have hZ_norm : Z.Normal := normal_binaryInvolutionSubgroup hbin
  have hN_norm : N.Normal := normal_oddCore G
  let Gbar := G ⧸ Z
  let H := G ⧸ N
  let πZ := QuotientGroup.mk' Z
  let πN := QuotientGroup.mk' N
  let Nbar : Subgroup Gbar := N.map πZ
  have hNbar_norm : Nbar.Normal :=
    ⟨by
      rintro _ ⟨n, hn, rfl⟩ q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      exact ⟨g * n * g⁻¹, hN_norm.conj_mem n hn g,
        by dsimp only [πZ]; rw [map_mul, map_mul, map_inv]⟩⟩
  have hN_solv : Group.IsSolvable N := inferInstance
  have hNbar_solv : Group.IsSolvable Nbar := by
    let φ : N →* Nbar :=
      { toFun := fun n ↦ ⟨πZ n.1, ⟨n.1, n.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hφ_surj : Function.Surjective φ := by rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
    exact Group.isSolvable_of_surjective hφ_surj
  have hN_odd : Odd (Nat.card N) := odd_natCard_oddCore G
  have hNbar_odd : Odd (Nat.card Nbar) := by
    let φ : N →* Nbar :=
      { toFun := fun n ↦ ⟨πZ n.1, ⟨n.1, n.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
    have hφ_surj : Function.Surjective φ := by rintro ⟨_, n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have hQ : Nat.card (N ⧸ φ.ker) = Nat.card Nbar :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [hQ] at hmul
    exact Odd.of_dvd_nat hN_odd ⟨Nat.card φ.ker, hmul⟩
  have hbinH : IsBinaryGroup H := isBinaryGroup_quotient_of_odd_natCard hbin N hN_odd
  let ZH := binaryInvolutionSubgroup hbinH
  have hZH_norm : ZH.Normal := normal_binaryInvolutionSubgroup hbinH
  have hZH_eq : ZH = Z.map πN := by
    have hz_ord : orderOf (πN (binaryInvolution hbin)) = 2 := by
      rw [orderOf_eq_two_iff_ne_one_and_sq_eq_one _]
      refine ⟨fun h1 ↦ ?_, by rw [← map_pow, binaryInvolution_sq, map_one]⟩
      have hzN : binaryInvolution hbin ∈ N := (QuotientGroup.eq_one_iff _).mp h1
      let zN : N := ⟨binaryInvolution hbin, hzN⟩
      have ho : orderOf zN = 2 := by rw [← Subgroup.orderOf_coe, orderOf_binaryInvolution]
      have hdvd : 2 ∣ Nat.card N := ho ▸ orderOf_dvd_natCard zN
      obtain ⟨r, hr⟩ := hN_odd
      omega
    have hz_eq := eq_binaryInvolution_of_orderOf_eq_two hbinH hz_ord
    ext q
    constructor
    · intro hq
      rcases (mem_binaryInvolutionSubgroup_iff hbinH).mp hq with rfl | rfl
      · exact one_mem _
      · exact ⟨binaryInvolution hbin,
          (mem_binaryInvolutionSubgroup_iff hbin).mpr (Or.inr rfl), hz_eq⟩
    · rintro ⟨x, hx, rfl⟩
      rcases (mem_binaryInvolutionSubgroup_iff hbin).mp hx with rfl | rfl
      · rw [map_one]; exact one_mem _
      · rw [hz_eq]; exact (mem_binaryInvolutionSubgroup_iff hbinH).mpr (Or.inr rfl)
  -- Establish Gbar ⧸ Nbar ≃* H ⧸ ZH via G ⧸ (N ⊔ Z)
  have heQuot : Nonempty (Gbar ⧸ Nbar ≃* H ⧸ ZH) := by
    let NZ : Subgroup G := N ⊔ Z
    have hNZ_norm : NZ.Normal := Subgroup.sup_normal N Z
    let f₁ : Gbar →* G ⧸ NZ := QuotientGroup.lift Z (QuotientGroup.mk' NZ)
      fun z hz ↦ (QuotientGroup.eq_one_iff z).mpr ((le_sup_right : Z ≤ NZ) hz)
    have hf₁_surj : Function.Surjective f₁ := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective NZ q
      exact ⟨πZ g, rfl⟩
    have hf₁_ker : f₁.ker = Nbar := by
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      change QuotientGroup.mk' NZ g = 1 ↔ QuotientGroup.mk' Z g ∈ Nbar
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨fun hg ↦ ?_, ?_⟩
      · rcases exists_mul_of_mem_sup_normal N Z hg with ⟨n, hn, z, hz, rfl⟩
        refine ⟨n, hn, ?_⟩
        change πZ n = πZ (n * z)
        have hz1 : πZ z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        rw [map_mul, hz1, mul_one]
      · rintro ⟨n, hn, hgn⟩
        have hdiff : n⁻¹ * g ∈ Z := QuotientGroup.eq.mp hgn
        have hg' : g = n * (n⁻¹ * g) := by group
        rw [hg']
        exact NZ.mul_mem ((le_sup_left : N ≤ NZ) hn) ((le_sup_right : Z ≤ NZ) hdiff)
    let f₂ : H →* G ⧸ NZ := QuotientGroup.lift N (QuotientGroup.mk' NZ)
      fun n hn ↦ (QuotientGroup.eq_one_iff n).mpr ((le_sup_left : N ≤ NZ) hn)
    have hf₂_surj : Function.Surjective f₂ := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective NZ q
      exact ⟨πN g, rfl⟩
    have hf₂_ker : f₂.ker = ZH := by
      rw [hZH_eq]
      ext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      change QuotientGroup.mk' NZ g = 1 ↔ QuotientGroup.mk' N g ∈ Z.map πN
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      refine ⟨fun hg ↦ ?_, ?_⟩
      · rcases exists_mul_of_mem_sup_normal N Z hg with ⟨n, hn, z, hz, rfl⟩
        refine ⟨z, hz, ?_⟩
        change πN z = πN (n * z)
        have hn1 : πN n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
        rw [map_mul, hn1, one_mul]
      · rintro ⟨z, hz, hgz⟩
        have hdiff : z⁻¹ * g ∈ N := QuotientGroup.eq.mp hgz
        have hg' : g = z * (z⁻¹ * g) := by group
        rw [hg']
        exact NZ.mul_mem ((le_sup_right : Z ≤ NZ) hz) ((le_sup_left : N ≤ NZ) hdiff)
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hf₁_ker.symm).trans <|
      (QuotientGroup.quotientKerEquivOfSurjective f₁ hf₁_surj).trans <|
      (QuotientGroup.quotientKerEquivOfSurjective f₂ hf₂_surj).symm.trans <|
      QuotientGroup.quotientMulEquivOfEq hf₂_ker⟩
  obtain ⟨eQuot⟩ := heQuot
  have hodd0 : oddCore H = ⊥ := oddCore_quotient_oddCore_eq_bot G
  let P₀ := twoCore H
  have hP₀_norm : P₀.Normal := normal_twoCore H
  have hZH_P₀ : ZH ≤ P₀ := le_twoCore_iff_of_normal.mpr
    (IsPGroup.of_card (n := 1) (by rw [natCard_binaryInvolutionSubgroup, pow_one]))
  have hbinP₀ : IsBinaryGroup P₀ :=
    isBinaryGroup_subgroup hbinH P₀ (hZH_P₀ (Subgroup.mem_zpowers _))
  rcases isCyclic_or_quaternionGroup_of_isPGroup_two_of_isBinaryGroup
      (isPGroup_two_twoCore H) hbinP₀ with hP₀_cyc | ⟨m, hm3, ⟨eP₀⟩⟩
  · -- Case 1: P₀ is cyclic
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (isPGroup_two_twoCore H)
    let eCyc : P₀ ≃* Multiplicative (ZMod (2 ^ r)) :=
      (cyclicMulEquivZMod hP₀_cyc).trans (by rw [hr])
    have haut2 : IsPGroup 2 (MulAut P₀) := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_two_mulAut_zmod_two_pow r)
      exact IsPGroup.of_card (by rw [Nat.card_congr (mulAutCongr eCyc).toEquiv, hk])
    have hP₀_top : P₀ = ⊤ := eq_twoCore_of_isPGroup_two_mulAut hodd0 haut2
    have hH_cyc : IsCyclic H :=
      isCyclic_of_surjective P₀.subtype (fun x ↦ ⟨⟨x, hP₀_top ▸ Subgroup.mem_top x⟩, rfl⟩)
    have hHZ_cyc : IsCyclic (H ⧸ ZH) :=
      isCyclic_of_surjective (QuotientGroup.mk' ZH) (QuotientGroup.mk'_surjective ZH)
    have : NeZero (Nat.card (H ⧸ ZH)) := ⟨Nat.pos_iff_ne_zero.mp Nat.card_pos⟩
    have hterr_HZ : IsTerraced (H ⧸ ZH) :=
      (MulEquiv.isTerraced_iff (cyclicMulEquivZMod hHZ_cyc)).mpr (isTerraced_zmod _)
    exact @isTerraced_of_odd_isSolvable_normal Gbar _ _ Nbar hNbar_norm hNbar_solv hNbar_odd
      ((MulEquiv.isTerraced_iff eQuot).mpr hterr_HZ)
  · -- Case 2: P₀ ≃* QuaternionGroup (2 ^ (m - 2)) with 3 ≤ m
    by_cases hm4 : 4 ≤ m
    · -- Subcase 2a: m ≥ 4 (s = m - 2 ≥ 2), so Aut(P₀) is a 2-group and H = P₀
      have hs2 : 2 ≤ m - 2 := by omega
      have haut2 : IsPGroup 2 (MulAut P₀) := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_two_mulAut_quaternionGroup_two_pow hs2)
        exact IsPGroup.of_card (by rw [Nat.card_congr (mulAutCongr eP₀).toEquiv, hk])
      have hP₀_top : P₀ = ⊤ := eq_twoCore_of_isPGroup_two_mulAut hodd0 haut2
      let eH : H ≃* QuaternionGroup (2 ^ (m - 2)) :=
        (Subgroup.topEquiv (G := H)).symm.trans
          ((MulEquiv.subgroupCongr hP₀_top.symm).trans eP₀)
      have h2pow : 2 ≤ 2 ^ (m - 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hZH_map : ZH.map eH.toMonoidHom = Subgroup.center (QuaternionGroup (2 ^ (m - 2))) := by
        refine Subgroup.eq_of_le_of_card_ge ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
          obtain ⟨x, rfl⟩ := eH.surjective y
          change eH x * eH z = eH z * eH x
          rw [← map_mul, ← map_mul]
          congr 1
          have hle : ZH ≤ Subgroup.center H :=
            Subgroup.zpowers_le.mpr (mem_center_binaryInvolution hbinH)
          exact Subgroup.mem_center_iff.mp (hle hz) x
        · rw [quaternionGroup_natCard_center h2pow,
            ← Nat.card_congr (Subgroup.equivMapOfInjective ZH eH.toMonoidHom eH.injective).toEquiv,
            natCard_binaryInvolutionSubgroup]
      let eHZ : H ⧸ ZH ≃* DihedralGroup (2 ^ (m - 2)) :=
        (QuotientGroup.congr ZH (Subgroup.center (QuaternionGroup (2 ^ (m - 2)))) eH hZH_map).trans
          (quaternionQuotientCenterEquiv h2pow)
      have hterr_HZ : IsTerraced (H ⧸ ZH) :=
        (MulEquiv.isTerraced_iff eHZ).mpr (isTerraced_dihedralGroup_two_pow hs2)
      exact @isTerraced_of_odd_isSolvable_normal Gbar _ _ Nbar hNbar_norm hNbar_solv hNbar_odd
        ((MulEquiv.isTerraced_iff eQuot).mpr hterr_HZ)
    · -- Subcase 2b: m = 3, P₀ ≃* QuaternionGroup 2
      have hm_eq3 : m = 3 := by omega
      subst hm_eq3
      let eP₀2 : P₀ ≃* QuaternionGroup 2 := eP₀
      let Φ : H →* MulAut P₀ := MulAut.conjNormal
      have hker_eq : Φ.ker = ZH := by
        apply Subgroup.eq_of_le_of_card_ge
        · have hle_P₀ : Φ.ker ≤ P₀ := by
            refine le_trans (fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun p hp ↦ ?_)
              (centralizer_twoCore_le_of_oddCore_eq_bot hodd0)
            have h1 : Φ g ⟨p, hp⟩ = ⟨p, hp⟩ := by rw [MonoidHom.mem_ker.mp hg]; rfl
            have h1' : g * p * g⁻¹ = p := congrArg Subtype.val h1
            exact (mul_inv_eq_iff_eq_mul.mp h1').symm
          intro g hg
          let p : P₀ := ⟨g, hle_P₀ hg⟩
          have hp_cent : p ∈ Subgroup.center P₀ := Subgroup.mem_center_iff.mpr fun q ↦ by
            have h1 : Φ g q = q := by rw [MonoidHom.mem_ker.mp hg]; rfl
            have h1' : g * q.1 * g⁻¹ = q.1 := congrArg Subtype.val h1
            exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp h1').symm
          have hcent_card : Nat.card (Subgroup.center P₀) = 2 := by
            have hcongr : Nat.card (Subgroup.center P₀) =
                Nat.card (Subgroup.center (QuaternionGroup 2)) :=
              Nat.card_congr
                { toFun := fun z ↦ ⟨eP₀2 z.1, Subgroup.mem_center_iff.mpr fun y ↦ by
                    obtain ⟨x, rfl⟩ := eP₀2.surjective y
                    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 x]⟩
                  invFun := fun w ↦ ⟨eP₀2.symm w.1, Subgroup.mem_center_iff.mpr fun x ↦ by
                    apply eP₀2.injective
                    rw [map_mul, map_mul, eP₀2.apply_symm_apply,
                      Subgroup.mem_center_iff.mp w.2 (eP₀2 x)]⟩
                  left_inv := fun z ↦ Subtype.ext (eP₀2.symm_apply_apply z.1)
                  right_inv := fun w ↦ Subtype.ext (eP₀2.apply_symm_apply w.1) }
            rw [hcongr, quaternionGroup_natCard_center (by decide)]
          have hzP₀ : (⟨binaryInvolution hbinH, hZH_P₀ (Subgroup.mem_zpowers _)⟩ : P₀) ∈
              Subgroup.center P₀ := Subgroup.mem_center_iff.mpr fun q ↦ Subtype.ext <|
            Subgroup.mem_center_iff.mp (mem_center_binaryInvolution hbinH) q.1
          have hsub_eq : Subgroup.zpowers
              (⟨binaryInvolution hbinH, hZH_P₀ (Subgroup.mem_zpowers _)⟩ : P₀) =
              Subgroup.center P₀ := by
            refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzP₀) ?_
            rw [hcent_card, Nat.card_zpowers, ← Subgroup.orderOf_coe, orderOf_binaryInvolution]
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hsub_eq.symm ▸ hp_cent)
          exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
        · rw [natCard_binaryInvolutionSubgroup]
          have hZH_ker : ZH ≤ Φ.ker := by
            intro x hx
            rcases (mem_binaryInvolutionSubgroup_iff hbinH).mp hx with rfl | rfl
            · exact one_mem _
            · rw [MonoidHom.mem_ker]
              ext q
              change binaryInvolution hbinH * q.1 * (binaryInvolution hbinH)⁻¹ = q.1
              have hc := (Subgroup.mem_center_iff.mp (mem_center_binaryInvolution hbinH) q.1).symm
              rw [hc, mul_inv_cancel_right]
          have hdvd := Subgroup.card_dvd_of_le hZH_ker
          rw [natCard_binaryInvolutionSubgroup] at hdvd
          exact Nat.le_of_dvd Nat.card_pos hdvd
      obtain ⟨eS4⟩ := nonempty_mulAut_quaternionGroup_two_mulEquiv_perm_fin_four
      let eAut : MulAut P₀ ≃* Equiv.Perm (Fin 4) := (mulAutCongr eP₀2).trans eS4
      let emb : H ⧸ ZH →* Equiv.Perm (Fin 4) :=
        eAut.toMonoidHom.comp (Subgroup.subtype Φ.range |>.comp
          (QuotientGroup.quotientKerEquivRange Φ).toMonoidHom |>.comp
          (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).toMonoidHom)
      have hemb_inj : Function.Injective emb :=
        eAut.injective.comp (Subtype.val_injective.comp
          ((QuotientGroup.quotientKerEquivRange Φ).injective.comp
            (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).injective) )
      by_cases h8 : 8 ≤ Nat.card (H ⧸ ZH)
      · have hterr_HZ : IsTerraced (H ⧸ ZH) :=
          isTerraced_of_subgroup_perm_fin_four_of_eight_le emb hemb_inj h8
        exact @isTerraced_of_odd_isSolvable_normal Gbar _ _ Nbar hNbar_norm hNbar_solv hNbar_odd
          ((MulEquiv.isTerraced_iff eQuot).mpr hterr_HZ)
      · -- |H ⧸ ZH| = 4, so H = P₀ ≃* Q_8, Nbar ≠ ⊥, and Gbar ⧸ Nbar ≃* ZMod 2 × ZMod 2
        have hP₀_card : Nat.card P₀ = 8 := by
          rw [Nat.card_congr eP₀2.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
        have hH_card_dvd : 8 ∣ Nat.card H := hP₀_card ▸ Subgroup.card_subgroup_dvd_card P₀
        have hH_mul : Nat.card H = Nat.card (H ⧸ ZH) * 2 := by
          have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup ZH
          rwa [natCard_binaryInvolutionSubgroup] at hm
        have hHZ_card4 : Nat.card (H ⧸ ZH) = 4 := by
          rw [hH_mul] at hH_card_dvd
          obtain ⟨q, hq⟩ := hH_card_dvd
          have hpos : 0 < Nat.card (H ⧸ ZH) := Nat.card_pos
          omega
        have hP₀_top : P₀ = ⊤ := Subgroup.eq_top_of_card_eq P₀ (by rw [hP₀_card, hH_mul, hHZ_card4])
        let eH : H ≃* QuaternionGroup 2 :=
          (Subgroup.topEquiv (G := H)).symm.trans
            ((MulEquiv.subgroupCongr hP₀_top.symm).trans eP₀2)
        have hN_ne_bot : N ≠ ⊥ := fun hN_bot ↦ hnotQ8 <| by
          let eGH : G ≃* H :=
            (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hN_bot.symm)
          exact ⟨eGH.trans eH⟩
        have hNbar_ne_bot : Nbar ≠ ⊥ := fun hbot ↦ hN_ne_bot <| eq_bot_iff.mpr fun n hn ↦ by
          have h1 : πZ n = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨n, hn, rfl⟩)
          have hnZ : n ∈ Z := (QuotientGroup.eq_one_iff n).mp h1
          rcases (mem_binaryInvolutionSubgroup_iff hbin).mp hnZ with rfl | hzn
          · exact one_mem _
          · exfalso
            let zN : N := ⟨n, hn⟩
            have ho : orderOf zN = 2 := by
              rw [← Subgroup.orderOf_coe]
              change orderOf n = 2
              rw [hzn, orderOf_binaryInvolution]
            have hdvd : 2 ∣ Nat.card N := ho ▸ orderOf_dvd_natCard zN
            obtain ⟨r, hr⟩ := hN_odd
            omega
        have hZH_map : ZH.map eH.toMonoidHom = Subgroup.center (QuaternionGroup 2) := by
          refine Subgroup.eq_of_le_of_card_ge ?_ ?_
          · rintro _ ⟨z, hz, rfl⟩
            refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
            obtain ⟨x, rfl⟩ := eH.surjective y
            change eH x * eH z = eH z * eH x
            rw [← map_mul, ← map_mul]
            congr 1
            have hle : ZH ≤ Subgroup.center H :=
              Subgroup.zpowers_le.mpr (mem_center_binaryInvolution hbinH)
            exact Subgroup.mem_center_iff.mp (hle hz) x
          · have hmap_card : Nat.card ↥(ZH.map eH.toMonoidHom) = Nat.card ZH :=
              (Nat.card_congr
                (Subgroup.equivMapOfInjective ZH eH.toMonoidHom eH.injective).toEquiv).symm
            rw [quaternionGroup_natCard_center (by decide), hmap_card,
              natCard_binaryInvolutionSubgroup]
        let d2ToKlein : DihedralGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) :=
          { toFun
              | .r i => Multiplicative.ofAdd (i, 0)
              | .sr i => Multiplicative.ofAdd (i, 1)
            map_one' := by rw [DihedralGroup.one_def]; rfl
            map_mul' := by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide }
        have hd2_bij : Function.Bijective d2ToKlein := by
          refine (Fintype.bijective_iff_injective_and_card d2ToKlein).mpr ⟨by decide, by decide⟩
        let eHZ_klein : H ⧸ ZH ≃* Multiplicative (ZMod 2 × ZMod 2) :=
          (QuotientGroup.congr ZH (Subgroup.center (QuaternionGroup 2)) eH hZH_map).trans <|
            (quaternionQuotientCenterEquiv (by decide : 2 ≤ 2)).trans
              (MulEquiv.ofBijective d2ToKlein hd2_bij)
        exact @isTerraced_of_quotient_kleinFour_of_odd_nontrivial Gbar _ _ Nbar hNbar_norm
          hNbar_solv hNbar_odd hNbar_ne_bot ⟨eQuot.trans eHZ_klein⟩

/-- **Anderson–Ihrig Solvable Binary Group Sequencing Theorem**: every finite solvable binary group
not isomorphic to `QuaternionGroup 2` is sequenceable. -/
theorem isSequenceable_of_isSolvable_of_isBinaryGroup {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hbin : IsBinaryGroup G)
    (hnotQ8 : ¬ Nonempty (G ≃* QuaternionGroup 2)) : IsSequenceable G :=
  isSequenceable_of_isBinaryGroup_of_isTerraced_quotient hbin
    (isTerraced_quotient_of_isSolvable_of_isBinaryGroup hbin hnotQ8)

end Assembly

end PaperLib.AndersonIhrig
