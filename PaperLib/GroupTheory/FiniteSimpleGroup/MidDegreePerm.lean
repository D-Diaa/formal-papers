module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DegreeElevenTwelve

import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.GroupTheory.Perm.Jordan

/-!
# Mid-Degree Cases ($13 \le n \le 15$) of the LPS Alternating Factorization Theorem

Proves the $n = 13, 14, 15$ cases of `Equiv.Perm.lps_alternating_factorization`,
showing that every factorization $G = H K$ of $A_n \le G \le S_n$ ($n \in \{13, 14, 15\}$)
with $A_n \not\le K$ and $H$ solvable satisfies `Equiv.Perm.HasHomogeneousSubfactorPair n H K`.

## Main declarations

- `Equiv.Perm.lps_alternating_deg_thirteen`: the `n = 13` case of the Liebeck–Praeger–Saxl
  alternating factorization theorem.
- `Equiv.Perm.lps_alternating_deg_fourteen`: the `n = 14` case of the Liebeck–Praeger–Saxl
  alternating factorization theorem.
- `Equiv.Perm.lps_alternating_deg_fifteen`: the `n = 15` case of the Liebeck–Praeger–Saxl
  alternating factorization theorem.
-/

@[expose] public section

namespace Equiv.Perm

section MidDegreePerm

private lemma card_alternatingGroup_coe {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = m) (hm : 2 ≤ m) :
    Nat.card (alternatingGroup α) = m.factorial / 2 := by
  let e : α ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let eA : alternatingGroup α ≃ alternatingGroup (Fin m) :=
    { toFun := fun σ ↦ ⟨Equiv.permCongr e σ.1, by
        rw [mem_alternatingGroup, Perm.sign_permCongr]; exact mem_alternatingGroup.mp σ.2⟩
      invFun := fun σ ↦ ⟨Equiv.permCongr e.symm σ.1, by
        rw [mem_alternatingGroup, Perm.sign_permCongr]; exact mem_alternatingGroup.mp σ.2⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp)
      right_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by simp) }
  rw [Nat.card_congr eA, card_alternatingGroup_fin hm]

private lemma card_lt_of_not_isPretransitive {α : Type*} [Fintype α]
    {K : Subgroup (Perm α)} (hntr : ¬ MulAction.IsPretransitive K α)
    {Δ : Finset α} (hΔstab : ∀ g ∈ K, ∀ x, x ∈ Δ ↔ g x ∈ Δ)
    (hΔtr : MulAction.IsPretransitive (restrictStabHom Δ K hΔstab).range Δ) :
    Δ.card < Fintype.card α := by
  by_contra hge
  have heq : Δ = Finset.univ := Finset.eq_univ_of_card Δ (by
    have := Finset.card_le_univ Δ; omega)
  apply hntr; constructor; intro x y
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := hΔtr.exists_smul_eq
    ⟨x, heq ▸ Finset.mem_univ x⟩ ⟨y, heq ▸ Finset.mem_univ y⟩
  exact ⟨g, congrArg Subtype.val hg⟩

private lemma compl_card_solvable_bounds {n : ℕ} (hn : 6 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hSolv : Group.IsSolvable H) {Δ : Finset (Fin n)}
    (hΔstab : ∀ g ∈ K, ∀ x, x ∈ Δ ↔ g x ∈ Δ) (h2Sc : 2 * Δᶜ.card ≤ n) :
    Δᶜ.card ≤ 3 ∧
      (2 ≤ Δᶜ.card → ∃ q m : ℕ, q.Prime ∧ 1 ≤ m ∧ n = q ^ m) ∧
      (Δᶜ.card = 3 → ∃ m : ℕ, 3 ≤ m ∧ m ≠ 4 ∧ n = 2 ^ m) := by
  have hHhom : ∀ s t : Finset (Fin n), s.card = Δᶜ.card → t.card = Δᶜ.card →
      ∃ σ ∈ H, s.image σ = t :=
    isKHomogeneous_of_stabilizes_of_factorization (by omega) hAG hFact rfl fun σ hσ ↦
      image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
        (fun x ↦ by simp [hΔstab σ hσ x]))
  simpa [Fintype.card_fin] using
    k_le_of_isSolvable_isKHomogeneous hSolv (by rw [Fintype.card_fin]; exact h2Sc) hHhom

/-- Subcase `|Δ| = 8` for `n = 13` with `7 ∣ |H|`, `5 ∣ |H|`, `K` primitive. -/
private theorem not_deg_thirteen_seven_eight
    {G H K : Subgroup (Perm (Fin 13))} (hAG : alternatingGroup (Fin 13) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 13) ≤ K) (hKprim : MulAction.IsPreprimitive K (Fin 13))
    (hSolv : Group.IsSolvable H) (h5H : 5 ∣ Nat.card H)
    {Δ : Finset (Fin 13)} (hΔstab : ∀ g ∈ H, ∀ x, x ∈ Δ ↔ g x ∈ Δ)
    (hΔ8 : Δ.card = 8) (hΔprim : MulAction.IsPreprimitive (restrictStabHom Δ H hΔstab).range Δ)
    (h7HΔ : 7 ∣ Nat.card (restrictStabHom Δ H hΔstab).range) : False := by
  classical
  have hSolvΔ : Group.IsSolvable (restrictStabHom Δ H hΔstab).range :=
    Group.isSolvable_of_surjective (restrictStabHom Δ H hΔstab).rangeRestrict_surjective
  obtain ⟨hHΔ168, hHΔ_leA⟩ := card_dvd_168_and_le_alt_of_primitive_solvable_eight_seven
    (by rw [Fintype.card_coe, hΔ8]) hΔprim hSolvΔ h7HΔ
  let S : Finset (Fin 13) := Δᶜ
  have hS5 : S.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, hΔ8]
  have hSc8 : Sᶜ.card = 8 := by rw [Finset.card_compl, Fintype.card_fin, hS5]
  have hHstabS : ∀ g ∈ H, ∀ x, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by simp [S, hΔstab g hg x]
  have hHstabSc : ∀ g ∈ H, ∀ x, x ∈ Sᶜ ↔ g x ∈ Sᶜ := fun g hg x ↦ by simp [hHstabS g hg x]
  have hHSc_props : Nat.card (restrictStabHom Sᶜ H hHstabSc).range ∣ 168 ∧
      (restrictStabHom Sᶜ H hHstabSc).range ≤ alternatingGroup ↥(Sᶜ) ∧
      MulAction.IsPretransitive (restrictStabHom Sᶜ H hHstabSc).range ↥(Sᶜ) := by
    have htr : ∀ (T : Finset (Fin 13)) (hT : T = Δ) (h1 : ∀ g ∈ H, ∀ x, x ∈ T ↔ g x ∈ T),
        Nat.card (restrictStabHom T H h1).range ∣ 168 ∧
        (restrictStabHom T H h1).range ≤ alternatingGroup T ∧
        MulAction.IsPretransitive (restrictStabHom T H h1).range T := by
      rintro _ rfl _; exact ⟨hHΔ168, hHΔ_leA, hΔprim.toIsPretransitive⟩
    exact htr Sᶜ (compl_compl Δ) hHstabSc
  obtain ⟨hHSc168, hHSc_leA, hHSc_tr⟩ := hHSc_props
  have h5HS : 5 ∣ Nat.card (restrictStabHom S H hHstabS).range := by
    have hd := h5H.trans (card_dvd_card_restrict_mul_compl hHstabS)
    have hcop : Nat.Coprime 5 (Nat.card (restrictStabHom Sᶜ H hHstabSc).range) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr fun h5 ↦
        absurd (h5.trans hHSc168) (by decide)
    exact hcop.dvd_of_dvd_mul_right hd
  have hHS20 : Nat.card (restrictStabHom S H hHstabS).range ∣ 20 := by
    obtain ⟨σ5, hσ5, hσ5cyc, hσ5card⟩ := exists_isCycle_of_prime_dvd_card_gt_half
      (by decide : Nat.Prime 5) (by rw [Fintype.card_coe, hS5]; decide) h5HS
    have htrS : MulAction.IsPretransitive (restrictStabHom S H hHstabS).range S :=
      isPretransitive_of_isCycle_support_card_eq hσ5 hσ5cyc
        (by rw [Fintype.card_coe, hS5]; exact hσ5card)
    have hSolvS : Group.IsSolvable (restrictStabHom S H hHstabS).range :=
      Group.isSolvable_of_surjective (restrictStabHom S H hHstabS).rangeRestrict_surjective
    simpa using card_dvd_prime_mul_pred_of_isPretransitive_of_isSolvable htrS hSolvS
      (by decide : Nat.Prime 5) (by rw [Fintype.card_coe, hS5])
  have hH3360 : Nat.card H ∣ 3360 :=
    (card_dvd_card_restrict_mul_compl hHstabS).trans (Nat.mul_dvd_mul hHS20 hHSc168)
  -- Dedekind restriction to `Sᶜ` (`|Sᶜ| = 8`) and `lps_alternating_deg_eight`
  let GS : Subgroup (Perm (Fin 13)) := G ⊓ finsetStab S
  let KS : Subgroup (Perm (Fin 13)) := K ⊓ finsetStab S
  have hFactS : (H.subgroupOf GS).IsFactorization (KS.subgroupOf GS) :=
    dedekind_finsetStab_factorization hFact (fun g hg ↦ hHstabS g hg)
  let e : ↥(Sᶜ) ≃ Fin 8 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc8])
  let ψ : Perm ↥(Sᶜ) ≃* Perm (Fin 8) := permCongrMulEquivMid e
  let φG := restrictStabHom Sᶜ GS (fun _ hg x ↦ by simp [hg.2 x])
  let φH := restrictStabHom Sᶜ H hHstabSc
  let φK := restrictStabHom Sᶜ KS (fun _ hg x ↦ by simp [hg.2 x])
  let G' : Subgroup (Perm (Fin 8)) := φG.range.map ψ.toMonoidHom
  let H' : Subgroup (Perm (Fin 8)) := φH.range.map ψ.toMonoidHom
  let K' : Subgroup (Perm (Fin 8)) := φK.range.map ψ.toMonoidHom
  have hA8_G' : alternatingGroup (Fin 8) ≤ G' := by
    intro τ hτ
    let σ : Perm ↥(Sᶜ) := ψ.symm τ
    have hσA : σ ∈ alternatingGroup ↥(Sᶜ) := by
      rw [mem_alternatingGroup] at hτ ⊢
      change Perm.sign (Equiv.permCongr e.symm τ) = 1
      rwa [Perm.sign_permCongr]
    have hGSc : G ⊓ finsetStab Sᶜ = GS := by
      ext g; simp only [GS, Subgroup.mem_inf, mem_finsetStab_iff, Finset.mem_compl]
      exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ not_iff_not
    obtain ⟨⟨g, hgG, hgSc⟩, hgσ⟩ :=
      alternatingGroup_le_range_restrictStabHom_finsetStab hAG Sᶜ hσA
    exact ⟨σ, ⟨⟨g, hGSc ▸ ⟨hgG, hgSc⟩⟩, hgσ⟩, ψ.apply_symm_apply τ⟩
  have hH'_le : H' ≤ G' := Subgroup.map_mono (by
    rintro _ ⟨h, rfl⟩; exact ⟨⟨h.1, hHG h.2, hHstabS h.1 h.2⟩, rfl⟩)
  have hK'_le : K' ≤ G' := Subgroup.map_mono (by
    rintro _ ⟨k, rfl⟩; exact ⟨⟨k.1, hKG k.2.1, k.2.2⟩, rfl⟩)
  have hFact' : (H'.subgroupOf G').IsFactorization (K'.subgroupOf G') := by
    rw [Subgroup.isFactorization_iff_exists_mul_eq]
    rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩
    obtain ⟨h, hhH, k, hkKS, hmul⟩ := hFactS.exists_mul_eq g
    refine ⟨⟨ψ (φG h), ⟨φG h, ⟨h, rfl⟩, rfl⟩⟩, ⟨φH ⟨h.1, hhH⟩, ⟨⟨h.1, hhH⟩, rfl⟩, rfl⟩,
      ⟨ψ (φG k), ⟨φG k, ⟨k, rfl⟩, rfl⟩⟩, ⟨φK ⟨k.1, hkKS⟩, ⟨⟨k.1, hkKS⟩, rfl⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    change ψ (φG h) * ψ (φG k) = ψ (φG g)
    rw [← map_mul, ← map_mul, hmul]
  have hH'_card : Nat.card H' = Nat.card φH.range :=
    Nat.card_congr (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).symm.toEquiv
  have hH'168 : Nat.card H' ∣ 168 := hH'_card ▸ hHSc168
  have hH'_leA : H' ≤ alternatingGroup (Fin 8) := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [mem_alternatingGroup]
    change Perm.sign (Equiv.permCongr e σ) = 1
    rw [Perm.sign_permCongr]
    exact (mem_alternatingGroup.mp (hHSc_leA hσ))
  have hH'tr : MulAction.IsPretransitive H' (Fin 8) := by
    constructor; intro x y
    obtain ⟨⟨σ, hσ⟩, hσxy⟩ := hHSc_tr.exists_smul_eq (e.symm x) (e.symm y)
    refine ⟨⟨ψ σ, ⟨σ, hσ, rfl⟩⟩, ?_⟩
    change e (σ (e.symm x)) = y
    have : σ (e.symm x) = e.symm y := hσxy
    rw [this, e.apply_symm_apply]
  have hnoA8_H' : ¬ alternatingGroup (Fin 8) ≤ H' := fun hA ↦ by
    have hd := (Subgroup.card_dvd_of_le hA).trans hH'168
    rw [card_alternatingGroup_fin (by decide)] at hd
    exact absurd hd (by decide)
  have hnoA8_K' : ¬ alternatingGroup (Fin 8) ≤ K' := fun hA ↦ by
    have h7K' : 7 ∣ Nat.card K' := by
      have hd := Subgroup.card_dvd_of_le hA
      rw [card_alternatingGroup_fin (by decide)] at hd
      exact (by decide : 7 ∣ (8 : ℕ).factorial / 2).trans hd
    have hK'_eq : Nat.card K' = Nat.card φK.range :=
      Nat.card_congr (Subgroup.equivMapOfInjective φK.range ψ.toMonoidHom ψ.injective).symm.toEquiv
    have h7K : 7 ∣ Nat.card K :=
      ((hK'_eq ▸ h7K').trans (Subgroup.card_range_dvd φK)).trans
        (Subgroup.card_dvd_of_le inf_le_left)
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
      (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
  have hSolvH' : Group.IsSolvable H' := by
    have hSolvφH : Group.IsSolvable φH.range :=
      Group.isSolvable_of_surjective φH.rangeRestrict_surjective
    exact Group.isSolvable_of_surjective
      (f := (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).toMonoidHom)
      (Subgroup.equivMapOfInjective φH.range ψ.toMonoidHom ψ.injective).surjective
  have hdeg8 := lps_alternating_deg_eight hA8_G' hH'_le hK'_le hFact' hnoA8_H' hnoA8_K' hSolvH'
  have hpair8 : HasHomogeneousSubfactorPair 8 H' K' :=
    hdeg8.resolve_right fun ⟨h15, _⟩ ↦ absurd (h15.trans hH'168) (by decide)
  obtain ⟨k, π, hk1, hk5, hpair⟩ := hpair8
  have hT_ex : ∃ (T : Finset (Fin 8))
      (hK'stabT : ∀ g ∈ K', ∀ i : Fin 8, i ∈ T ↔ g i ∈ T),
      5 ≤ T.card ∧ alternatingGroup T ≤ (restrictStabHom T K' hK'stabT).range := by
    rcases hpair with ⟨hH'hom, hK'fix, hK'stab⟩ | ⟨_, _, hH'stab⟩
    · let T₀ : Finset (Fin 8) := Finset.univ.filter fun i : Fin 8 ↦ (π i).val < k
      have hT₀_card : T₀.card = k := by
        have himg : T₀.image π = Finset.univ.filter fun j : Fin 8 ↦ j.val < k := by
          ext j; simp only [T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ hi, fun hj ↦ ⟨π⁻¹ j, by simpa using hj, by simp⟩⟩
        rw [← Finset.card_image_of_injective T₀ π.injective, himg]
        let f : Fin k ↪ Fin 8 :=
          ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 8)) h)⟩
        have heq : (Finset.univ.filter fun j : Fin 8 ↦ j.val < k) = Finset.univ.map f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨i, hij⟩ ↦ hij ▸ i.2⟩
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hK'stabT₀ : ∀ g ∈ K', ∀ i : Fin 8, i ∈ T₀ ↔ g i ∈ T₀ := fun g hg i ↦ by
        simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : π * g * π⁻¹ ∈ K'.map (MulAut.conj π).toMonoidHom := ⟨g, hg, rfl⟩
        have hiff := hK'stab (π * g * π⁻¹) hmem (π i)
        simpa [Perm.mul_apply] using hiff
      have hch : Nat.choose 8 k ∣ 168 :=
        (choose_dvd_card_of_isKHomogeneous (by rw [Fintype.card_fin]; omega) hH'hom).trans hH'168
      have hcompl_lift : 5 ≤ T₀ᶜ.card →
          ∃ (T : Finset (Fin 8)) (hK'stabT : ∀ g ∈ K', ∀ i : Fin 8, i ∈ T ↔ g i ∈ T),
            5 ≤ T.card ∧ alternatingGroup T ≤ (restrictStabHom T K' hK'stabT).range := fun h5 ↦ by
        refine ⟨T₀ᶜ, fun g hg i ↦ by simp [hK'stabT₀ g hg i], h5, fun σ hσA ↦ ?_⟩
        let τ : Perm (Fin 8) := Perm.ofSubtype σ
        have hτA : τ ∈ alternatingGroup (Fin 8) := by
          rw [mem_alternatingGroup] at hσA ⊢; simpa [τ] using hσA
        have hτK' : τ ∈ K' := by
          have hconj : π * τ * π⁻¹ ∈ K'.map (MulAut.conj π).toMonoidHom := by
            refine hK'fix (π * τ * π⁻¹) (by
              rw [mem_alternatingGroup] at hτA ⊢; simp [map_mul, hτA]) fun i hi ↦ ?_
            have hnot : π⁻¹ i ∉ T₀ᶜ := by
              simp only [Finset.mem_compl, not_not, T₀, Finset.mem_filter, Finset.mem_univ,
                true_and]
              simpa using hi
            change π (τ (π⁻¹ i)) = i
            rw [Perm.ofSubtype_apply_of_not_mem σ hnot]; simp
          obtain ⟨g, hgK', hg_eq⟩ := hconj
          have : g = τ := mul_left_cancel (mul_right_cancel hg_eq)
          exact this ▸ hgK'
        refine ⟨⟨τ, hτK'⟩, ?_⟩
        apply Equiv.ext; intro x; apply Subtype.ext
        exact Perm.ofSubtype_apply_of_mem σ x.2
      interval_cases k
      · exact hcompl_lift (by rw [Finset.card_compl, Fintype.card_fin, hT₀_card]; decide)
      · exact hcompl_lift (by rw [Finset.card_compl, Fintype.card_fin, hT₀_card]; decide)
      · exact hcompl_lift (by rw [Finset.card_compl, Fintype.card_fin, hT₀_card])
      · exact absurd hch (by decide)
      · -- `k = 5`: `H' ≤ A_8` gives `120 ∣ |K' ⊓ A_8|`, while `¬ A_{T₀} ≤` gives `|K' ⊓ A_8| ∣ 60`
        let K'A : Subgroup (Perm (Fin 8)) := K' ⊓ alternatingGroup (Fin 8)
        have hFactA : (H'.subgroupOf (alternatingGroup (Fin 8))).IsFactorization
            (K'A.subgroupOf (alternatingGroup (Fin 8))) := by
          rw [Subgroup.isFactorization_iff_exists_mul_eq]
          rintro ⟨a, haA⟩
          obtain ⟨⟨h, _⟩, hhH', ⟨x, _⟩, hxK', hmul⟩ := hFact'.exists_mul_eq ⟨a, hA8_G' haA⟩
          have h1 : h * x = a := congrArg Subtype.val hmul
          have hxA : x ∈ alternatingGroup (Fin 8) := by
            have hx_eq : x = h⁻¹ * a := by rw [← h1, inv_mul_cancel_left]
            rw [hx_eq]
            exact (alternatingGroup (Fin 8)).mul_mem ((alternatingGroup (Fin 8)).inv_mem
              (hH'_leA hhH')) haA
          exact ⟨⟨h, hH'_leA hhH'⟩, hhH', ⟨x, hxA⟩, ⟨hxK', hxA⟩, Subtype.ext h1⟩
        have h120_K'A : 120 ∣ Nat.card K'A := by
          have h20160 : 20160 ∣ Nat.card H' * Nat.card K'A := by
            have h := card_dvd_mul_card_of_factorization hH'_leA inf_le_right hFactA
            rw [card_alternatingGroup_fin (by decide),
              show (8 : ℕ).factorial / 2 = 20160 by decide] at h
            exact h
          obtain ⟨c, hc⟩ := hH'168
          obtain ⟨d, hd⟩ := h20160
          have h2 : 168 * Nat.card K'A = 20160 * (c * d) := by
            calc 168 * Nat.card K'A = Nat.card H' * c * Nat.card K'A := by rw [hc]
              _ = Nat.card H' * Nat.card K'A * c := by ring
              _ = 20160 * d * c := by rw [hd]
              _ = 20160 * (c * d) := by ring
          exact ⟨c * d, by omega⟩
        have hK'A_stabT₀ : ∀ g ∈ K'A, ∀ i : Fin 8, i ∈ T₀ ↔ g i ∈ T₀ :=
          fun g hg i ↦ hK'stabT₀ g hg.1 i
        let φ₀ := restrictStabHom T₀ K'A hK'A_stabT₀
        have hT₀c3 : T₀ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hT₀_card]
        have hAT₀_le : alternatingGroup T₀ ≤ φ₀.range := by
          by_contra hnoA
          have h5_ran : 5 ∣ Nat.card φ₀.range := by
            have hd := h120_K'A.trans (card_dvd_card_restrict_mul_factorial_compl hK'A_stabT₀)
            rw [hT₀c3] at hd
            exact (show Nat.Coprime 5 6 by decide).dvd_of_dvd_mul_right
              ((by decide : 5 ∣ 120).trans (by simpa [Nat.factorial] using hd))
          have hno3_ran : ¬ 3 ∣ Nat.card φ₀.range := fun h3 ↦
            hnoA (alternatingGroup_le_of_fifteen_dvd_card_five
              (by rw [Fintype.card_coe, hT₀_card]) h5_ran h3)
          have hran20 : Nat.card φ₀.range ∣ 20 :=
            (card_inf_alt_dvd_ten_of_not_three_dvd_five (by rw [Fintype.card_coe, hT₀_card])
              h5_ran hno3_ran).2
          -- `φ₀.ker` embeds into `alternatingGroup ↥(T₀ᶜ)` of order `3`
          let φc := restrictStabHom T₀ᶜ K'A (fun g hg i ↦ by simp [hK'A_stabT₀ g hg i])
          let χ : φ₀.ker →* alternatingGroup ↥(T₀ᶜ) :=
            { toFun := fun g ↦ ⟨φc g.1, by
                have hof : Perm.ofSubtype (φc g.1) = g.1.1 := by
                  apply Equiv.ext; intro i
                  by_cases hi : i ∈ T₀ᶜ
                  · rw [Perm.ofSubtype_apply_of_mem _ hi]; rfl
                  · have hi0 : i ∈ T₀ := by simpa using hi
                    rw [Perm.ofSubtype_apply_of_not_mem _ hi]
                    exact (congrArg Subtype.val
                      (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp g.2) ⟨i, hi0⟩)).symm
                rw [mem_alternatingGroup]
                have hsg : Perm.sign g.1.1 = 1 := mem_alternatingGroup.mp g.1.2.2
                rw [← hof, Perm.sign_ofSubtype] at hsg
                exact hsg⟩
              map_one' := Subtype.ext (map_one φc)
              map_mul' := fun a b ↦ Subtype.ext (map_mul φc a.1 b.1) }
          have hχ_inj : Function.Injective χ := fun a b hab ↦ by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro i
            by_cases hi : i ∈ T₀ᶜ
            · exact congrArg Subtype.val
                (Equiv.Perm.congr_fun (congrArg Subtype.val hab) ⟨i, hi⟩)
            · have hi0 : i ∈ T₀ := by simpa using hi
              have ha := congrArg Subtype.val
                (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp a.2) ⟨i, hi0⟩)
              have hb := congrArg Subtype.val
                (Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp b.2) ⟨i, hi0⟩)
              exact ha.trans hb.symm
          have hker3 : Nat.card φ₀.ker ∣ 3 := by
            have hd := Subgroup.card_dvd_of_injective χ hχ_inj
            have hc3 : Nat.card (alternatingGroup ↥(T₀ᶜ)) = 3 := by
              rw [card_alternatingGroup_coe (by rw [Fintype.card_coe, hT₀c3]) (by decide)]
              decide
            rwa [hc3] at hd
          have hK'A_eq : Nat.card K'A = Nat.card φ₀.ker * Nat.card φ₀.range := by
            have hmul := Subgroup.card_mul_index φ₀.ker
            rw [Subgroup.index_eq_card,
              Nat.card_congr (QuotientGroup.quotientKerEquivRange φ₀).toEquiv] at hmul
            exact hmul.symm
          have hK'A60 : Nat.card K'A ∣ 60 := hK'A_eq ▸ Nat.mul_dvd_mul hker3 hran20
          exact absurd (h120_K'A.trans hK'A60) (by decide)
        refine ⟨T₀, hK'stabT₀, by omega, hAT₀_le.trans ?_⟩
        rintro _ ⟨g, rfl⟩; exact ⟨⟨g.1, g.2.1⟩, rfl⟩
    · -- `Or.inr` impossible since `H'` is transitive on `Fin 8`
      exfalso
      have h0lt : (0 : Fin 8).val < k := by simp; omega
      have h7ge : ¬ ((7 : Fin 8).val < k) := by simp; omega
      obtain ⟨⟨h, hhH'⟩, hh07⟩ := hH'tr.exists_smul_eq (π⁻¹ 0) (π⁻¹ 7)
      have hmem : π * h * π⁻¹ ∈ H'.map (MulAut.conj π).toMonoidHom := ⟨h, hhH', rfl⟩
      have hiff := hH'stab (π * h * π⁻¹) hmem 0
      have happ : (π * h * π⁻¹) 0 = 7 := by
        change π (h (π⁻¹ 0)) = 7
        have : h (π⁻¹ 0) = π⁻¹ 7 := hh07
        rw [this]; simp
      rw [happ] at hiff
      exact h7ge (hiff.mp h0lt)
  obtain ⟨T, hK'stabT, hT5, hAT⟩ := hT_ex
  obtain ⟨Ω, hKS_stabΩ, hdisj, hΩcard, hAΩ⟩ := lift_alt_suborbit_from_equiv e hK'stabT hAT
  have hRc3 : (S ∪ Ω)ᶜ.card ≤ 3 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hS5, hΩcard]
    omega
  have hKS120 : Nat.card KS ∣ 120 :=
    card_finsetStab_dvd_120_of_alt_suborbit (by decide) hKprim hnoK hS5
      (by omega) hRc3 hKS_stabΩ hAΩ
  have hlow : (5 : ℕ).factorial * (8 : ℕ).factorial ≤ 2 * Nat.card GS := by
    have h := two_mul_card_inf_finsetStab_ge hAG S
    rwa [hS5, hSc8] at h
  have hGS_le : Nat.card GS ≤ Nat.card H * Nat.card KS :=
    Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
      (card_dvd_mul_card_of_factorization (fun g hg ↦ ⟨hHG hg, hHstabS g hg⟩)
        (fun g hg ↦ ⟨hKG hg.1, hg.2⟩) hFactS)
  have hH_le : Nat.card H ≤ 3360 := Nat.le_of_dvd (by decide) hH3360
  have hKS_le : Nat.card KS ≤ 120 := Nat.le_of_dvd (by decide) hKS120
  have hfac : (5 : ℕ).factorial * (8 : ℕ).factorial = 4838400 := by decide
  nlinarith

/-- Subcase `|Δ| = 7` for `n = 13` with `7 ∣ |H|`, `5 ∣ |H|`, `K` primitive. -/
private theorem not_deg_thirteen_seven_seven
    {G H K : Subgroup (Perm (Fin 13))} (hAG : alternatingGroup (Fin 13) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 13) ≤ K) (hKprim : MulAction.IsPreprimitive K (Fin 13))
    (hSolv : Group.IsSolvable H) (h5H : 5 ∣ Nat.card H)
    {Δ : Finset (Fin 13)} (hΔstab : ∀ g ∈ H, ∀ x, x ∈ Δ ↔ g x ∈ Δ)
    (hΔ7 : Δ.card = 7) (hran42 : Nat.card (restrictStabHom Δ H hΔstab).range ∣ 42) : False := by
  classical
  have hΔc6 : Δᶜ.card = 6 := by rw [Finset.card_compl, Fintype.card_fin, hΔ7]
  have hHstabC : ∀ g ∈ H, ∀ x, x ∈ Δᶜ ↔ g x ∈ Δᶜ := fun g hg x ↦ by simp [hΔstab g hg x]
  let φC := restrictStabHom Δᶜ H hHstabC
  have h5C : 5 ∣ Nat.card φC.range := by
    have hd := h5H.trans (card_dvd_card_restrict_mul_compl hΔstab)
    have hcop : Nat.Coprime 5 (Nat.card (restrictStabHom Δ H hΔstab).range) :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr fun h5 ↦
        absurd (h5.trans hran42) (by decide)
    exact hcop.dvd_of_dvd_mul_left hd
  have hSolvC : Group.IsSolvable φC.range :=
    Group.isSolvable_of_surjective φC.rangeRestrict_surjective
  obtain ⟨S₀, hS₀stab, _, _, hS₀cases⟩ :=
    solvable_orbit_of_prime_gt_half hSolvC (by decide : Nat.Prime 5) (by decide)
      (by rw [Fintype.card_coe, hΔc6]; decide) h5C
  obtain ⟨hS₀5, hS₀20⟩ :
      S₀.card = 5 ∧ Nat.card (restrictStabHom S₀ φC.range hS₀stab).range ∣ 20 := by
    rcases hS₀cases with ⟨h5, h20⟩ | ⟨m, _, _, h2m6, _⟩
    · exact ⟨h5, by simpa using h20⟩
    · exact absurd ⟨m, h2m6.symm⟩
        (not_eq_two_pow_of_odd_prime_dvd (by decide : Nat.Prime 3) (by decide) (by decide))
  let S : Finset (Fin 13) := S₀.image Subtype.val
  have hS5 : S.card = 5 := by
    rw [Finset.card_image_of_injective S₀ Subtype.val_injective, hS₀5]
  have hSc8 : Sᶜ.card = 8 := by rw [Finset.card_compl, Fintype.card_fin, hS5]
  have hS_sub_C : S ⊆ Δᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
  have hHstabS : ∀ g ∈ H, ∀ x : Fin 13, x ∈ S ↔ g x ∈ S := fun g hg x ↦ by
    by_cases hxC : x ∈ Δᶜ
    · have hgxC : g x ∈ Δᶜ := (hHstabC g hg x).mp hxC
      have h1 : x ∈ S ↔ (⟨x, hxC⟩ : ↥(Δᶜ)) ∈ S₀ := by
        simp only [S, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : y = ⟨x, hxC⟩ := Subtype.ext hyx; exact this ▸ hy, fun h ↦ ⟨⟨x, hxC⟩, h, rfl⟩⟩
      have h2 : g x ∈ S ↔ (φC ⟨g, hg⟩ ⟨x, hxC⟩) ∈ S₀ := by
        simp only [S, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : y = φC ⟨g, hg⟩ ⟨x, hxC⟩ := Subtype.ext hyx; exact this ▸ hy,
          fun h ↦ ⟨φC ⟨g, hg⟩ ⟨x, hxC⟩, h, rfl⟩⟩
      exact h1.trans ((hS₀stab (φC ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩ ⟨x, hxC⟩).trans h2.symm)
    · have hgxC : g x ∉ Δᶜ := fun h ↦ hxC ((hHstabC g hg x).mpr h)
      exact ⟨fun h ↦ (hxC (hS_sub_C h)).elim, fun h ↦ (hgxC (hS_sub_C h)).elim⟩
  have hHstabSc : ∀ g ∈ H, ∀ x, x ∈ Sᶜ ↔ g x ∈ Sᶜ := fun g hg x ↦ by simp [hHstabS g hg x]
  have hHS20 : Nat.card (restrictStabHom S H hHstabS).range ∣ 20 := by
    let eS : S₀ ≃ S :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, hS_sub_C x.2⟩, by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.2
          have : y = ⟨x.1, hS_sub_C x.2⟩ := Subtype.ext hyx; exact this ▸ hy⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let ψS : Perm S₀ ≃* Perm S := permCongrMulEquivMid eS
    have hle : (restrictStabHom S H hHstabS).range ≤
        (restrictStabHom S₀ φC.range hS₀stab).range.map ψS.toMonoidHom := by
      rintro _ ⟨h, rfl⟩
      refine ⟨restrictStabHom S₀ φC.range hS₀stab ⟨φC h, ⟨h, rfl⟩⟩,
        ⟨⟨φC h, ⟨h, rfl⟩⟩, rfl⟩, ?_⟩
      apply Equiv.ext; intro x; apply Subtype.ext; rfl
    have heq : Nat.card ↥((restrictStabHom S₀ φC.range hS₀stab).range.map ψS.toMonoidHom) =
        Nat.card (restrictStabHom S₀ φC.range hS₀stab).range :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ ψS.toMonoidHom ψS.injective).symm.toEquiv
    exact (Subgroup.card_dvd_of_le hle).trans (heq ▸ hS₀20)
  have hHSc42 : Nat.card (restrictStabHom Sᶜ H hHstabSc).range ∣ 42 := by
    have hΔ_sub_Sc : Δ ⊆ Sᶜ := fun x hx ↦ Finset.mem_compl.mpr fun hxS ↦
      Finset.mem_compl.mp (hS_sub_C hxS) hx
    let Δ' : Finset ↥(Sᶜ) := Finset.univ.filter fun x : ↥(Sᶜ) ↦ x.1 ∈ Δ
    have hΔ'_card : Δ'.card = 7 := by
      have himg : Δ'.image Subtype.val = Δ := by
        ext x; simp only [Δ', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hΔ_sub_Sc hx⟩, hx, rfl⟩⟩
      rw [← Finset.card_image_of_injective Δ' Subtype.val_injective, himg, hΔ7]
    have hΔ'c1 : Δ'ᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_coe, hSc8, hΔ'_card]
    have hstabΔ' : ∀ g ∈ (restrictStabHom Sᶜ H hHstabSc).range,
        ∀ x : ↥(Sᶜ), x ∈ Δ' ↔ g x ∈ Δ' := by
      rintro _ ⟨h, rfl⟩ x
      simp only [Δ', Finset.mem_filter, Finset.mem_univ, true_and]
      exact hΔstab h.1 h.2 x.1
    have hd1 := card_dvd_card_restrict_mul_factorial_compl hstabΔ'
    rw [hΔ'c1, show (1 : ℕ).factorial = 1 by decide, mul_one] at hd1
    let eΔ : Δ' ≃ Δ :=
      { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨⟨x.1, hΔ_sub_Sc x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let ψΔ : Perm Δ' ≃* Perm Δ := permCongrMulEquivMid eΔ
    have hle : (restrictStabHom Δ' (restrictStabHom Sᶜ H hHstabSc).range hstabΔ').range.map
        ψΔ.toMonoidHom ≤ (restrictStabHom Δ H hΔstab).range := by
      rintro _ ⟨_, ⟨⟨_, ⟨h, rfl⟩⟩, rfl⟩, rfl⟩
      refine ⟨h, ?_⟩
      apply Equiv.ext; intro x; apply Subtype.ext; rfl
    have heq : Nat.card ↥((restrictStabHom Δ' (restrictStabHom Sᶜ H hHstabSc).range
        hstabΔ').range.map ψΔ.toMonoidHom) =
        Nat.card (restrictStabHom Δ' (restrictStabHom Sᶜ H hHstabSc).range hstabΔ').range :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ ψΔ.toMonoidHom ψΔ.injective).symm.toEquiv
    exact hd1.trans (heq ▸ (Subgroup.card_dvd_of_le hle).trans hran42)
  have hH840 : Nat.card H ∣ 840 :=
    (card_dvd_card_restrict_mul_compl hHstabS).trans (Nat.mul_dvd_mul hHS20 hHSc42)
  -- Dedekind restriction to `Sᶜ` (`|Sᶜ| = 8`): `480 ∣ |K_S|_{Sᶜ}|`
  let GS : Subgroup (Perm (Fin 13)) := G ⊓ finsetStab S
  let KS : Subgroup (Perm (Fin 13)) := K ⊓ finsetStab S
  have hFactS : (H.subgroupOf GS).IsFactorization (KS.subgroupOf GS) :=
    dedekind_finsetStab_factorization hFact (fun g hg ↦ hHstabS g hg)
  let φG := restrictStabHom Sᶜ GS (fun _ hg x ↦ by simp [hg.2 x])
  let φH := restrictStabHom Sᶜ H hHstabSc
  let φK := restrictStabHom Sᶜ KS (fun _ hg x ↦ by simp [hg.2 x])
  have hA_le_G : alternatingGroup ↥(Sᶜ) ≤ φG.range := by
    have hGSc : G ⊓ finsetStab Sᶜ = GS := by
      ext g; simp only [GS, Subgroup.mem_inf, mem_finsetStab_iff, Finset.mem_compl]
      exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ not_iff_not
    intro σ hσ
    obtain ⟨⟨g, hgG, hgSc⟩, hgσ⟩ :=
      alternatingGroup_le_range_restrictStabHom_finsetStab hAG Sᶜ hσ
    exact ⟨⟨g, hGSc ▸ ⟨hgG, hgSc⟩⟩, hgσ⟩
  have hH_le_G : φH.range ≤ φG.range := by
    rintro _ ⟨h, rfl⟩; exact ⟨⟨h.1, hHG h.2, hHstabS h.1 h.2⟩, rfl⟩
  have hK_le_G : φK.range ≤ φG.range := by
    rintro _ ⟨k, rfl⟩; exact ⟨⟨k.1, hKG k.2.1, k.2.2⟩, rfl⟩
  have hFactC : (φH.range.subgroupOf φG.range).IsFactorization (φK.range.subgroupOf φG.range) := by
    rw [Subgroup.isFactorization_iff_exists_mul_eq]
    rintro ⟨_, g, rfl⟩
    obtain ⟨h, hhH, k, hkKS, hmul⟩ := hFactS.exists_mul_eq g
    refine ⟨⟨φG h, ⟨h, rfl⟩⟩, ⟨⟨h.1, hhH⟩, rfl⟩, ⟨φG k, ⟨k, rfl⟩⟩, ⟨⟨k.1, hkKS⟩, rfl⟩, ?_⟩
    apply Subtype.ext; change φG h * φG k = φG g; rw [← map_mul, hmul]
  have hcardA8 : Nat.card (alternatingGroup ↥(Sᶜ)) = 20160 := by
    rw [card_alternatingGroup_coe (by rw [Fintype.card_coe, hSc8]) (by decide)]; decide
  have h20160 : 20160 ∣ Nat.card φH.range * Nat.card φK.range := by
    rw [← hcardA8]
    exact (Subgroup.card_dvd_of_le hA_le_G).trans
      (card_dvd_mul_card_of_factorization hH_le_G hK_le_G hFactC)
  have h480_K : 480 ∣ Nat.card φK.range := by
    obtain ⟨c, hc⟩ := hHSc42
    obtain ⟨d, hd⟩ := h20160
    have h1 : 42 * Nat.card φK.range = 20160 * (c * d) := by
      calc 42 * Nat.card φK.range = Nat.card φH.range * c * Nat.card φK.range := by rw [hc]
        _ = Nat.card φH.range * Nat.card φK.range * c := by ring
        _ = 20160 * d * c := by rw [hd]
        _ = 20160 * (c * d) := by ring
    exact ⟨c * d, by omega⟩
  have hnoA_K : ¬ alternatingGroup ↥(Sᶜ) ≤ φK.range := fun hA ↦ by
    have h7K : 7 ∣ Nat.card K := by
      have hcardA : 7 ∣ Nat.card (alternatingGroup ↥(Sᶜ)) := by rw [hcardA8]; decide
      exact ((hcardA.trans (Subgroup.card_dvd_of_le hA)).trans
        (Subgroup.card_range_dvd φK)).trans (Subgroup.card_dvd_of_le inf_le_left)
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
      (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
  have h5_K : 5 ∣ Nat.card φK.range := (by decide : 5 ∣ 480).trans h480_K
  have hK_ntr : ¬ MulAction.IsPretransitive φK.range ↥(Sᶜ) := fun htr ↦
    not_five_dvd_of_isPretransitive_eight (by rw [Fintype.card_coe, hSc8]) htr hnoA_K h5_K
  obtain ⟨Ω₀, hΩ₀stab, hΩ₀5, hΩ₀prim, h5Ω₀⟩ :=
    exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 5)
      (by rw [Fintype.card_coe, hSc8]; decide) h5_K
  have hΩ₀lt : Ω₀.card < 8 := by
    have h := card_lt_of_not_isPretransitive hK_ntr hΩ₀stab hΩ₀prim.toIsPretransitive
    rwa [Fintype.card_coe, hSc8] at h
  have hAΩ₀ : alternatingGroup Ω₀ ≤ (restrictStabHom Ω₀ φK.range hΩ₀stab).range := by
    have hΩ₀cases : Ω₀.card = 5 ∨ Ω₀.card = 6 ∨ Ω₀.card = 7 := by omega
    rcases hΩ₀cases with h5 | h6 | h7
    · exfalso
      have hΩ₀c3 : Ω₀ᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_coe, hSc8, h5]
      have hd1 := h480_K.trans (card_dvd_card_restrict_mul_factorial_compl hΩ₀stab)
      rw [hΩ₀c3] at hd1
      have h80 : 80 ∣ Nat.card (restrictStabHom Ω₀ φK.range hΩ₀stab).range := by
        obtain ⟨c, hc⟩ := hd1
        have hfac6 : (3 : ℕ).factorial = 6 := by decide
        rw [hfac6] at hc
        exact ⟨c, by omega⟩
      have hd120 : Nat.card (restrictStabHom Ω₀ φK.range hΩ₀stab).range ∣ 120 := by
        have h := Subgroup.card_subgroup_dvd_card (restrictStabHom Ω₀ φK.range hΩ₀stab).range
        rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Ω₀), Fintype.card_coe, h5] at h
        simpa [Nat.factorial] using h
      exact absurd (h80.trans hd120) (by decide)
    · have hΩ₀c2 : Ω₀ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_coe, hSc8, h6]
      have hd1 := h480_K.trans (card_dvd_card_restrict_mul_factorial_compl hΩ₀stab)
      rw [hΩ₀c2] at hd1
      have h240 : 240 ∣ Nat.card (restrictStabHom Ω₀ φK.range hΩ₀stab).range := by
        obtain ⟨c, hc⟩ := hd1
        have hfac2 : (2 : ℕ).factorial = 2 := by decide
        rw [hfac2] at hc
        exact ⟨c, by omega⟩
      by_contra hnoA
      rcases deg_six_five_dvd_dichotomy (by rw [Fintype.card_coe, h6]) hnoA h5Ω₀ with
        ⟨x, hfix⟩ | ⟨_, _, h120⟩
      · have h1lt : 1 < (Finset.univ : Finset Ω₀).card := by
          rw [Finset.card_univ, Fintype.card_coe, h6]; decide
        obtain ⟨y, _, hyx⟩ := Finset.exists_mem_ne h1lt x
        obtain ⟨⟨g, hg⟩, hgx⟩ := hΩ₀prim.toIsPretransitive.exists_smul_eq x y
        exact hyx (hgx.symm.trans (hfix g hg))
      · exact absurd (h240.trans h120) (by decide)
    · have hΩ₀c1 : Ω₀ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_coe, hSc8, h7]
      have hd1 := h480_K.trans (card_dvd_card_restrict_mul_factorial_compl hΩ₀stab)
      rw [hΩ₀c1, show (1 : ℕ).factorial = 1 by decide, mul_one] at hd1
      by_contra hnoA
      rcases card_dvd_42_or_eq_168_of_transitive_seven (by rw [Fintype.card_coe, h7])
          hΩ₀prim.toIsPretransitive hnoA with ⟨h42, _⟩ | ⟨h168, _⟩
      · exact absurd (hd1.trans h42) (by decide)
      · rw [h168] at hd1; exact absurd hd1 (by decide)
  -- Push `Ω₀ ⊆ Sᶜ` forward to `Ω : Finset (Fin 13)`
  let Ω : Finset (Fin 13) := Ω₀.image Subtype.val
  have hΩ_sub_Sc : ∀ x ∈ Ω, x ∈ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
  have hdisj : _root_.Disjoint S Ω :=
    Finset.disjoint_left.mpr fun x hxS hxΩ ↦ Finset.mem_compl.mp (hΩ_sub_Sc x hxΩ) hxS
  have hΩ_card : Ω.card = Ω₀.card := Finset.card_image_of_injective Ω₀ Subtype.val_injective
  have hKS_stabΩ : ∀ g ∈ KS, ∀ x : Fin 13, x ∈ Ω ↔ g x ∈ Ω := fun g hg x ↦ by
    by_cases hxSc : x ∈ Sᶜ
    · have hgxSc : g x ∈ Sᶜ := by
        simp only [Finset.mem_compl] at hxSc ⊢; exact fun h ↦ hxSc ((hg.2 x).mpr h)
      have h1 : x ∈ Ω ↔ (⟨x, hxSc⟩ : ↥(Sᶜ)) ∈ Ω₀ := by
        simp only [Ω, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : y = ⟨x, hxSc⟩ := Subtype.ext hyx; exact this ▸ hy, fun h ↦ ⟨⟨x, hxSc⟩, h, rfl⟩⟩
      have h2 : g x ∈ Ω ↔ φK ⟨g, hg⟩ ⟨x, hxSc⟩ ∈ Ω₀ := by
        simp only [Ω, Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
          have : y = φK ⟨g, hg⟩ ⟨x, hxSc⟩ := Subtype.ext hyx; exact this ▸ hy,
          fun h ↦ ⟨φK ⟨g, hg⟩ ⟨x, hxSc⟩, h, rfl⟩⟩
      exact h1.trans ((hΩ₀stab (φK ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩ ⟨x, hxSc⟩).trans h2.symm)
    · have hgxSc : g x ∉ Sᶜ := fun h ↦ hxSc (by
        simp only [Finset.mem_compl] at h ⊢; exact fun hxS ↦ h ((hg.2 x).mp hxS))
      exact ⟨fun h ↦ (hxSc (hΩ_sub_Sc x h)).elim, fun h ↦ (hgxSc (hΩ_sub_Sc (g x) h)).elim⟩
  have hAΩ : alternatingGroup Ω ≤ (restrictStabHom Ω KS hKS_stabΩ).range := by
    let eΩ : Ω₀ ≃ Ω :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, hΩ_sub_Sc x.1 x.2⟩, by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.2
          have : y = ⟨x.1, hΩ_sub_Sc x.1 x.2⟩ := Subtype.ext hyx; exact this ▸ hy⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    intro σ hσA
    let τ : Perm Ω₀ := Equiv.permCongr eΩ.symm σ
    have hτA : τ ∈ alternatingGroup Ω₀ := by
      rw [mem_alternatingGroup] at hσA ⊢; rwa [Perm.sign_permCongr]
    obtain ⟨⟨_, k, rfl⟩, hkτ⟩ := hAΩ₀ hτA
    refine ⟨k, ?_⟩
    apply Equiv.ext; intro x; apply Subtype.ext
    have h1 := congrArg (fun p : Perm Ω₀ ↦ (p (eΩ.symm x)).1.1) hkτ
    change k.1 x.1 = (σ x).1
    exact h1.trans (by
      change (eΩ (eΩ.symm (σ (eΩ (eΩ.symm x))))).1 = (σ x).1
      rw [eΩ.apply_symm_apply, eΩ.apply_symm_apply])
  have hRc3 : (S ∪ Ω)ᶜ.card ≤ 3 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hS5, hΩ_card]
    omega
  have hKS120 : Nat.card KS ∣ 120 :=
    card_finsetStab_dvd_120_of_alt_suborbit (by decide) hKprim hnoK hS5
      (by omega) hRc3 hKS_stabΩ hAΩ
  have hlow : (5 : ℕ).factorial * (8 : ℕ).factorial ≤ 2 * Nat.card GS := by
    have h := two_mul_card_inf_finsetStab_ge hAG S
    rwa [hS5, hSc8] at h
  have hGS_le : Nat.card GS ≤ Nat.card H * Nat.card KS :=
    Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
      (card_dvd_mul_card_of_factorization (fun g hg ↦ ⟨hHG hg, hHstabS g hg⟩)
        (fun g hg ↦ ⟨hKG hg.1, hg.2⟩) hFactS)
  have hH_le : Nat.card H ≤ 840 := Nat.le_of_dvd (by decide) hH840
  have hKS_le : Nat.card KS ≤ 120 := Nat.le_of_dvd (by decide) hKS120
  have hfac : (5 : ℕ).factorial * (8 : ℕ).factorial = 4838400 := by decide
  nlinarith

/-- Degree-13 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_thirteen
    {G H K : Subgroup (Perm (Fin 13))} (hAG : alternatingGroup (Fin 13) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 13) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 13 H K := by
  classical
  have h3113510400 : 3113510400 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h7_or : 7 ∣ Nat.card H ∨ 7 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h7_or with h7H | h7K
  · -- Case 1: `7 ∣ |H|` → `13 ∣ |K|` (`K` primitive)
    exfalso
    have hno13H : ¬ 13 ∣ Nat.card H := fun h13H ↦
      not_dvd_two_primes_gt_half_of_isSolvable hSolv (by decide : Nat.Prime 7)
        (by decide : Nat.Prime 13) (by decide) (by decide) (by decide) ⟨h7H, h13H⟩
    have h13K : 13 ∣ Nat.card K :=
      (prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact
        (by decide) (by decide)).resolve_left hno13H
    obtain ⟨σ13, hσ13K, hσ13cyc, hσ13card⟩ :=
      exists_isCycle_of_prime_dvd_card_gt_half (by decide : Nat.Prime 13) (by decide) h13K
    have hKtr : MulAction.IsPretransitive K (Fin 13) :=
      isPretransitive_of_isCycle_support_card_eq hσ13K hσ13cyc (by simpa using hσ13card)
    have hKprim : MulAction.IsPreprimitive K (Fin 13) :=
      isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 13) (by decide) h13K
    by_cases h5H : 5 ∣ Nat.card H
    · obtain ⟨Δ, hΔstab, hΔprim, h7HΔ, hcases⟩ :=
        solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 7) (by decide) (by decide) h7H
      rcases hcases with ⟨hΔ7, hran42⟩ | ⟨_, _, hΔ2m, h2m8, _⟩
      · exact not_deg_thirteen_seven_seven hAG hHG hKG hFact hnoK hKprim hSolv h5H
          hΔstab hΔ7 hran42
      · exact not_deg_thirteen_seven_eight hAG hHG hKG hFact hnoK hKprim hSolv h5H
          hΔstab (by omega) hΔprim h7HΔ
    · have h25K : 5 * 5 ∣ Nat.card K := by
        have hcop : Nat.Coprime (5 * 5) (Nat.card H) :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5H).mul_left
            ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5H)
        exact hcop.dvd_of_dvd_mul_left ((by decide : 5 * 5 ∣ 3113510400).trans h3113510400)
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
        (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) h25K)
  · -- Case 2: `7 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 13)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin 13) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 7) (by decide) (by decide) h7K)
    · obtain ⟨Δ, hΔstab, hΔ7, hΔprim, h7Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 7) (by decide) h7K
      have hΔlt : Δ.card < 13 := by
        simpa [Fintype.card_fin] using
          card_lt_of_not_isPretransitive hKtr hΔstab hΔprim.toIsPretransitive
      have hSc_eq : Δᶜ.card = 13 - Δ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_pos : 1 ≤ Δᶜ.card := by omega
      have h2Sc : 2 * Δᶜ.card ≤ 13 := by omega
      obtain ⟨hSc_le3, hSc2_imp, hSc3_imp⟩ :=
        compl_card_solvable_bounds (by decide) hAG hFact hSolv hΔstab h2Sc
      have hSc_ne3 : Δᶜ.card ≠ 3 := fun h3 ↦ by
        obtain ⟨m, _, _, h13_2m⟩ := hSc3_imp h3
        exact not_eq_two_pow_of_odd_prime_dvd (by decide : Nat.Prime 13) (by decide) (dvd_refl 13)
          ⟨m, h13_2m⟩
      clear hSc2_imp hSc3_imp
      have hΔ11 : 11 ≤ Δ.card := by omega
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hΔprim
          (by decide : Nat.Prime 7) (by rw [Fintype.card_coe]; omega)
          (by rw [Fintype.card_coe]; omega) h7Δ
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
        hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ

/-- Degree-14 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_fourteen
    {G H K : Subgroup (Perm (Fin 14))} (hAG : alternatingGroup (Fin 14) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 14) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 14 H K := by
  classical
  have h43589145600 : 43589145600 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h11_or : 11 ∣ Nat.card H ∨ 11 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h11_or with h11H | h11K
  · -- Case 1: `11 ∣ |H|` → `|Δ| = 11`, `|H| ∣ 660`, `K` primitive with `49 ∣ |K|` → Jordan
    exfalso
    obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 11) (by decide) (by decide) h11H
    obtain ⟨hΔ11, hran110⟩ : Δ.card = 11 ∧ Nat.card (restrictStabHom Δ H hΔstab).range ∣ 110 := by
      rcases hcases with ⟨h11, h110⟩ | ⟨m, _, _, h2m12, _⟩
      · exact ⟨h11, by simpa using h110⟩
      · exact absurd ⟨m, h2m12.symm⟩
          (not_eq_two_pow_of_odd_prime_dvd (by decide : Nat.Prime 3) (by decide) (by decide))
    have hSc3 : Δᶜ.card = 3 := by rw [Finset.card_compl, Fintype.card_fin, hΔ11]
    have hH660 : Nat.card H ∣ 660 := by
      have hd := (card_dvd_card_restrict_mul_factorial_compl hΔstab).trans
        (Nat.mul_dvd_mul_right hran110 _)
      rw [hSc3] at hd; simpa [Nat.factorial] using hd
    have hno7H : ¬ 7 ∣ Nat.card H := fun h7 ↦ absurd (h7.trans hH660) (by decide)
    have hKhom3 : ∀ s t : Finset (Fin 14), s.card = 3 → t.card = 3 → ∃ σ ∈ K, s.image σ = t :=
      isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG
        (Subgroup.isFactorization_comm.mp hFact) hSc3 fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
    have hKprim : MulAction.IsPreprimitive K (Fin 14) :=
      isPreprimitive_of_isTwoHomogeneous (by decide)
        (isKHomogeneous_of_le (by decide : 2 ≤ 3) (by decide) hKhom3)
    have h49K : 7 * 7 ∣ Nat.card K := by
      have hcop : Nat.Coprime (7 * 7) (Nat.card H) :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hno7H).mul_left
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hno7H)
      exact hcop.dvd_of_dvd_mul_left ((by decide : 7 * 7 ∣ 43589145600).trans h43589145600)
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
      (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) h49K)
  · -- Case 2: `11 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 14)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin 14) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 11) (by decide) (by decide) h11K)
    · obtain ⟨Δ, hΔstab, hΔ11, hΔprim, _⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
      have hΔlt : Δ.card < 14 := by
        simpa [Fintype.card_fin] using
          card_lt_of_not_isPretransitive hKtr hΔstab hΔprim.toIsPretransitive
      have hSc_eq : Δᶜ.card = 14 - Δ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_pos : 1 ≤ Δᶜ.card := by omega
      have h2Sc : 2 * Δᶜ.card ≤ 14 := by omega
      obtain ⟨hSc_le3, hSc2_imp, hSc3_imp⟩ :=
        compl_card_solvable_bounds (by decide) hAG hFact hSolv hΔstab h2Sc
      have hSc1 : Δᶜ.card = 1 := by
        by_contra hne
        obtain ⟨q, m, hq, hm, h14_qm⟩ := hSc2_imp (Nat.succ_le_of_lt
          (lt_of_le_of_ne hSc_pos (Ne.symm hne)))
        exact not_prime_pow_of_two_primes Nat.prime_two (by decide : Nat.Prime 7) (by decide)
          (by decide) (by decide) ⟨q, m, hq, hm, h14_qm⟩
      clear hSc_le3 hSc2_imp hSc3_imp
      have hΔ13 : Δ.card = 13 := by omega
      have hHtr : MulAction.IsPretransitive H (Fin 14) :=
        isPretransitive_of_stabilizes_of_factorization (by decide) hAG hFact
          (by omega) hΔlt hΔstab
      have hno5H : ¬ 5 ∣ Nat.card H := by
        rcases card_dvd_of_isPretransitive_solvable_two_mul_prime (p := 7) (by decide) (by decide)
            (by decide) hHtr hSolv with h1 | h2
        · exact fun h5 ↦ absurd (h5.trans h1) (by decide)
        · exact fun h5 ↦ absurd (h5.trans h2) (by decide)
      have h25K : 5 * 5 ∣ Nat.card K := by
        have hcop : Nat.Coprime (5 * 5) (Nat.card H) :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hno5H).mul_left
            ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hno5H)
        exact hcop.dvd_of_dvd_mul_left ((by decide : 5 * 5 ∣ 43589145600).trans h43589145600)
      have h25Δ : 5 * 5 ∣ Nat.card (restrictStabHom Δ K hΔstab).range := by
        have hd := h25K.trans (card_dvd_card_restrict_mul_factorial_compl hΔstab)
        rw [hSc1] at hd; simpa [Nat.factorial] using hd
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hΔprim
          (by decide : Nat.Prime 5) (by decide) (by rw [Fintype.card_coe, hΔ13]; decide)
          (by rw [Fintype.card_coe, hΔ13]; decide) h25Δ
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
        hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ

/-- Degree-15 case of the Liebeck–Praeger–Saxl alternating factorization theorem. -/
theorem lps_alternating_deg_fifteen
    {G H K : Subgroup (Perm (Fin 15))} (hAG : alternatingGroup (Fin 15) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    (hnoK : ¬ alternatingGroup (Fin 15) ≤ K)
    (hSolv : Group.IsSolvable H) :
    HasHomogeneousSubfactorPair 15 H K := by
  classical
  have h653837184000 : 653837184000 ∣ Nat.card H * Nat.card K := by
    have h := half_factorial_dvd_mul_card_of_factorization (by decide) hAG hHG hKG hFact
    simpa [Nat.factorial] using h
  have h11_or : 11 ∣ Nat.card H ∨ 11 ∣ Nat.card K :=
    prime_dvd_card_or_of_factorization (by decide) hAG hHG hKG hFact (by decide) (by decide)
  rcases h11_or with h11H | h11K
  · -- Case 1: `11 ∣ |H|` → `|Δ| = 11`, `|H| ∣ 2640`, `K` primitive with `49 ∣ |K|` → Jordan
    exfalso
    obtain ⟨Δ, hΔstab, _, _, hcases⟩ :=
      solvable_orbit_of_prime_gt_half hSolv (by decide : Nat.Prime 11) (by decide) (by decide) h11H
    obtain ⟨hΔ11, hran110⟩ : Δ.card = 11 ∧ Nat.card (restrictStabHom Δ H hΔstab).range ∣ 110 := by
      rcases hcases with ⟨h11, h110⟩ | ⟨m, _, _, h2m12, _⟩
      · exact ⟨h11, by simpa using h110⟩
      · exact absurd ⟨m, h2m12.symm⟩
          (not_eq_two_pow_of_odd_prime_dvd (by decide : Nat.Prime 3) (by decide) (by decide))
    have hSc4 : Δᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hΔ11]
    have hH2640 : Nat.card H ∣ 2640 := by
      have hd := (card_dvd_card_restrict_mul_factorial_compl hΔstab).trans
        (Nat.mul_dvd_mul_right hran110 _)
      rw [hSc4] at hd; simpa [Nat.factorial] using hd
    have hno7H : ¬ 7 ∣ Nat.card H := fun h7 ↦ absurd (h7.trans hH2640) (by decide)
    have hKhom4 : ∀ s t : Finset (Fin 15), s.card = 4 → t.card = 4 → ∃ σ ∈ K, s.image σ = t :=
      isKHomogeneous_of_stabilizes_of_factorization (by decide) hAG
        (Subgroup.isFactorization_comm.mp hFact) hSc4 fun σ hσ ↦
          image_eq_self_of_mem_finsetStab ((mem_finsetStab_iff Δᶜ σ).mpr
            (fun x ↦ by simp [hΔstab σ hσ x]))
    have hKprim : MulAction.IsPreprimitive K (Fin 15) :=
      isPreprimitive_of_isTwoHomogeneous (by decide)
        (isKHomogeneous_of_le (by decide : 2 ≤ 4) (by decide) hKhom4)
    have h49K : 7 * 7 ∣ Nat.card K := by
      have hcop : Nat.Coprime (7 * 7) (Nat.card H) :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hno7H).mul_left
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr hno7H)
      exact hcop.dvd_of_dvd_mul_left ((by decide : 7 * 7 ∣ 653837184000).trans h653837184000)
    exact hnoK (alternatingGroup_le_of_isPreprimitive_of_sq_prime_le_sub_three hKprim
      (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) h49K)
  · -- Case 2: `11 ∣ |K|`
    by_cases hKtr : MulAction.IsPretransitive K (Fin 15)
    · exfalso
      have hKprim : MulAction.IsPreprimitive K (Fin 15) :=
        isPreprimitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
      exact hnoK (alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hKprim
        (by decide : Nat.Prime 11) (by decide) (by decide) h11K)
    · obtain ⟨Δ, hΔstab, hΔ11, hΔprim, h11Δ⟩ :=
        exists_orbit_primitive_of_prime_dvd_card_gt_half (by decide : Nat.Prime 11) (by decide) h11K
      have hΔlt : Δ.card < 15 := by
        simpa [Fintype.card_fin] using
          card_lt_of_not_isPretransitive hKtr hΔstab hΔprim.toIsPretransitive
      have hSc_eq : Δᶜ.card = 15 - Δ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_pos : 1 ≤ Δᶜ.card := by omega
      have h2Sc : 2 * Δᶜ.card ≤ 15 := by omega
      obtain ⟨hSc_le3, hSc2_imp, hSc3_imp⟩ :=
        compl_card_solvable_bounds (by decide) hAG hFact hSolv hΔstab h2Sc
      have hSc1 : Δᶜ.card = 1 := by
        by_contra hne
        obtain ⟨q, m, hq, hm, h15_qm⟩ := hSc2_imp (Nat.succ_le_of_lt
          (lt_of_le_of_ne hSc_pos (Ne.symm hne)))
        exact not_prime_pow_of_two_primes (by decide : Nat.Prime 3) (by decide : Nat.Prime 5)
          (by decide) (by decide) (by decide) ⟨q, m, hq, hm, h15_qm⟩
      clear hSc_le3 hSc2_imp hSc3_imp
      have hΔ14 : Δ.card = 14 := by omega
      have hAΔ : alternatingGroup Δ ≤ (restrictStabHom Δ K hΔstab).range :=
        alternatingGroup_le_of_isPreprimitive_of_prime_gt_half_le_sub_three hΔprim
          (by decide : Nat.Prime 11) (by rw [Fintype.card_coe, hΔ14]; decide)
          (by rw [Fintype.card_coe, hΔ14]) h11Δ
      exact hasHomogeneousSubfactorPair_of_orbit_restrict_ge_right (by decide) hAG hFact
        hΔstab (by omega) (by omega) (by omega) (by omega) hAΔ

end MidDegreePerm

end Equiv.Perm
