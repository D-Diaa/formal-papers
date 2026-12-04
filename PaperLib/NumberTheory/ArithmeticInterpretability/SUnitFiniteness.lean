/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import PaperLib.NumberTheory.ArithmeticInterpretability.SUnitPade

/-!
# Unconditional Two-Term `S`-Unit Equation Finiteness and Divisor Corollaries

Building on `finite_fifth_power_sunit_eq` in `SUnitPade.lean`, this module establishes:

1. `finite_two_term_sunit_eq`: for any number field `K`, finitely generated subgroup `Γ ≤ Kˣ`, and
   nonzero `α, β ∈ K`, the equation `α u + β v = 1` has only finitely many solutions in `Γ × Γ`.
2. `finite_sub_one_dvd_sinteger`: for any finite set `S` of finite places and nonzero `M ∈ K`,
   only finitely many `S`-units `t` satisfy `(t - 1) ∣ M` in `S.integer K`.
3. `finite_add_one_and_add_two_dvd`: for any nonzero `M ∈ 𝓞 K`, only finitely many `x ∈ 𝓞 K`
   satisfy both `(1 + x) ∣ M` and `(1 + 2 * x) ∣ M`.
-/

public section
noncomputable section

open Finset Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Every element of a finitely generated subgroup `Γ` of a commutative group can be written as a
product of integer powers of its finite generating set. -/
private lemma exists_prod_zpow_of_closure_eq_top {G : Type*} [CommGroup G]
    (T : Finset G) (hT : Subgroup.closure (T : Set G) = ⊤) (g : G) :
    ∃ e : ↥T → ℤ, g = ∏ t : ↥T, (t : G) ^ e t := by
  classical
  have hg : g ∈ Subgroup.closure (T : Set G) := by rw [hT]; trivial
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ e : ↥T → ℤ, x = ∏ t : ↥T, (t : G) ^ e t)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    refine ⟨Pi.single ⟨x, hx⟩ 1, ?_⟩
    rw [Finset.prod_eq_single ⟨x, hx⟩]
    · simp only [Pi.single_eq_same, zpow_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zpow_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨ex, rfl⟩ ⟨ey, rfl⟩
    exact ⟨ex + ey, by simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]⟩
  · rintro x _ ⟨ex, rfl⟩
    exact ⟨-ex, by simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]⟩

/-- **Unconditional finiteness of two-term unit equations in finitely generated subgroups** of `Kˣ`:
for any number field `K`, any finitely generated subgroup `Γ ≤ Kˣ`, and nonzero `α, β ∈ K`, the
equation `α u + β v = 1` has only finitely many solutions `(u, v) ∈ Γ × Γ`. -/
theorem finite_two_term_sunit_eq (Γ : Subgroup Kˣ) [Group.FG Γ]
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    {p : K × K | ∃ u v : Kˣ, u ∈ Γ ∧ v ∈ Γ ∧
      p = ((u : K), (v : K)) ∧ α * (u : K) + β * (v : K) = 1}.Finite := by
  classical
  obtain ⟨Tset, hT_cl, hT_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  let T : Finset Γ := hT_fin.toFinset
  have hT : Subgroup.closure (T : Set Γ) = ⊤ := by
    simpa only [T, Set.Finite.coe_toFinset] using hT_cl
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    T.biUnion fun t ↦ (hasFiniteMulSupport_adicAbv (Units.ne_zero (t : Kˣ))).toFinset
  have hΓ_le_S : Γ ≤ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    intro u hu
    obtain ⟨e, he⟩ := exists_prod_zpow_of_closure_eq_top T hT ⟨u, hu⟩
    have hu_eq : u = ∏ t : ↥T, ((t.1 : Γ) : Kˣ) ^ e t := by
      have := congrArg Γ.subtype he
      simpa only [Subgroup.coe_subtype, map_prod, map_zpow] using this
    rw [hu_eq]
    refine Subgroup.prod_mem _ fun t _ ↦ Subgroup.zpow_mem _ ?_ _
    intro v hvS
    have hv_not : v ∉ (hasFiniteMulSupport_adicAbv (Units.ne_zero (t.1 : Kˣ))).toFinset :=
      fun h ↦ hvS (by
        simp only [Finset.mem_coe, S, Finset.mem_biUnion]
        exact ⟨t.1, t.2, h⟩)
    have hv_abv : HeightOneSpectrum.adicAbv K v ((t.1 : Kˣ) : K) = 1 := by
      by_contra hne
      exact hv_not ((Set.Finite.mem_toFinset _).mpr hne)
    exact (FinitePlace.mk_apply_eq_one_iff v ((t.1 : Kˣ) : K)).mp (by
      simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using hv_abv)
  let rep : (↥T → Fin 5) → Kˣ := fun r ↦ ∏ t : ↥T, ((t.1 : Γ) : Kˣ) ^ (r t : ℤ)
  have hdecomp : ∀ u ∈ Γ, ∃ r : ↥T → Fin 5, ∃ x : Kˣ,
      x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ u = rep r * x ^ 5 := by
    intro u hu
    obtain ⟨e, he⟩ := exists_prod_zpow_of_closure_eq_top T hT ⟨u, hu⟩
    let r : ↥T → Fin 5 := fun t ↦ ⟨(e t % 5).toNat, by
      have h0 : 0 ≤ e t % 5 := Int.emod_nonneg (e t) (by norm_num)
      have h5 : e t % 5 < 5 := Int.emod_lt_of_pos (e t) (by norm_num)
      omega⟩
    let x_sub : Γ := ∏ t : ↥T, (t : Γ) ^ (e t / 5)
    refine ⟨r, (x_sub : Kˣ), hΓ_le_S x_sub.2, ?_⟩
    have hu_eq : u = ∏ t : ↥T, ((t.1 : Γ) : Kˣ) ^ e t := by
      have := congrArg Γ.subtype he
      simpa only [Subgroup.coe_subtype, map_prod, map_zpow] using this
    have hx_eq : (x_sub : Kˣ) = ∏ t : ↥T, ((t.1 : Γ) : Kˣ) ^ (e t / 5) := by
      change Γ.subtype x_sub = _
      simp only [x_sub, map_prod, map_zpow, Subgroup.coe_subtype]
    rw [hu_eq, hx_eq]
    dsimp only [rep]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    have h0 : 0 ≤ e t % 5 := Int.emod_nonneg (e t) (by norm_num)
    have hcast : ((r t : ℕ) : ℤ) = e t % 5 := Int.toNat_of_nonneg h0
    rw [hcast]
    have hdiv := Int.emod_add_mul_ediv (e t) 5
    rw [Nat.cast_ofNat]
    linarith
  let pairSet : (↥T → Fin 5) × (↥T → Fin 5) → Set (K × K) := fun rpair ↦
    (fun xy : K × K ↦ ((rep rpair.1 : K) * xy.1 ^ 5, (rep rpair.2 : K) * xy.2 ^ 5)) ''
      {p : K × K | ∃ x y : Kˣ,
        x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        y ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        p = ((x : K), (y : K)) ∧
        (α * (rep rpair.1 : K)) * (x : K) ^ 5 - (-β * (rep rpair.2 : K)) * (y : K) ^ 5 = 1}
  have hfin_union : (⋃ rpair : (↥T → Fin 5) × (↥T → Fin 5), pairSet rpair).Finite := by
    refine Set.finite_iUnion fun rpair ↦ Set.Finite.image _ ?_
    exact finite_fifth_power_sunit_eq S
      (mul_ne_zero hα (Units.ne_zero (rep rpair.1)))
      (mul_ne_zero (neg_ne_zero.mpr hβ) (Units.ne_zero (rep rpair.2)))
      one_ne_zero
  refine hfin_union.subset ?_
  rintro p ⟨u, v, hu, hv, rfl, heq⟩
  obtain ⟨r1, x, hxS, rfl⟩ := hdecomp u hu
  obtain ⟨r2, y, hyS, rfl⟩ := hdecomp v hv
  refine Set.mem_iUnion.mpr ⟨(r1, r2), ((x : K), (y : K)), ?_, ?_⟩
  · refine ⟨x, y, hxS, hyS, rfl, ?_⟩
    push_cast at heq
    linear_combination heq
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val]

/-- **Divisor finiteness in `S`-integers** (used for Case 2A module sections): for a finite set `S`
of finite places of a number field `K` and any nonzero `M ∈ K`, only finitely many `S`-units `t`
satisfy `(t - 1) ∣ M` in `S.integer K`. -/
theorem finite_sub_one_dvd_sinteger (S : Finset (HeightOneSpectrum (𝓞 K)))
    {M : K} (hM : M ≠ 0) :
    {t : Kˣ | t ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      ∃ q ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K,
        ((t : K) - 1) * q = M}.Finite := by
  classical
  let S' : Finset (HeightOneSpectrum (𝓞 K)) :=
    S ∪ (hasFiniteMulSupport_adicAbv hM).toFinset
  have hSS' : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ (S' : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    simp only [Finset.mem_coe, S', Finset.mem_union]
    exact Or.inl (Finset.mem_coe.mp hv)
  have hfin_eq := finite_two_term_sunit_eq ((S' : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (α := (1 : K)) (β := (1 : K)) one_ne_zero one_ne_zero
  let embed : Kˣ → K × K := fun t ↦ ((t : K), 1 - (t : K))
  have hembed_inj : Function.Injective embed := fun t₁ t₂ h ↦
    Units.ext (congrArg Prod.fst h)
  refine (hfin_eq.preimage hembed_inj.injOn).subset ?_
  intro t ⟨htS, q, hqS, hmul⟩
  have h1t_ne : 1 - (t : K) ≠ 0 := by
    intro h0
    have ht1 : (t : K) - 1 = 0 := by linear_combination -h0
    rw [ht1, zero_mul] at hmul
    exact hM hmul.symm
  let w : Kˣ := Units.mk0 (1 - (t : K)) h1t_ne
  have htS' : t ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K := Set.unit_mono K hSS' htS
  have hwS' : w ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    intro v hvS'
    have hvS : v ∉ (S : Set (HeightOneSpectrum (𝓞 K))) := fun h ↦ hvS' (hSS' h)
    have hvM_abv : HeightOneSpectrum.adicAbv K v M = 1 := by
      by_contra hne
      exact hvS' (Finset.mem_coe.mpr (Finset.mem_union_right S
        ((Set.Finite.mem_toFinset _).mpr hne)))
    have hvM : v.valuation K M = 1 := (FinitePlace.mk_apply_eq_one_iff v M).mp (by
      simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using hvM_abv)
    have hvt : v.valuation K (t : K) = 1 := htS v hvS
    have hvq : v.valuation K q ≤ 1 := hqS v hvS
    have hle1 : v.valuation K (1 - (t : K)) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (Valuation.map_add (v.valuation K) 1 (-(t : K))).trans ?_
      rw [map_one, Valuation.map_neg, hvt, max_self]
    have hge1 : 1 ≤ v.valuation K (1 - (t : K)) := by
      have heq : v.valuation K ((t : K) - 1) * v.valuation K q = 1 := by
        rw [← map_mul, hmul, hvM]
      have hneg : v.valuation K ((t : K) - 1) = v.valuation K (1 - (t : K)) := by
        rw [show (t : K) - 1 = -(1 - (t : K)) by ring, Valuation.map_neg]
      rw [hneg] at heq
      calc
        (1 : WithZero (Multiplicative ℤ))
            = v.valuation K (1 - (t : K)) * v.valuation K q := heq.symm
        _ ≤ v.valuation K (1 - (t : K)) * 1 := mul_le_mul_right hvq _
        _ = v.valuation K (1 - (t : K)) := mul_one _
    exact le_antisymm hle1 hge1
  exact ⟨t, w, htS', hwS', rfl, by simp [w]⟩

/-- **Double-divisor finiteness in rings of integers** (used for Pillar A / `NumberOrderInt.lean`):
for any number field `K` and nonzero `M ∈ 𝓞 K`, only finitely many `x ∈ 𝓞 K` satisfy both
`(1 + x) ∣ M` and `(1 + 2 * x) ∣ M`. -/
theorem finite_add_one_and_add_two_dvd {M : 𝓞 K} (hM : M ≠ 0) :
    {x : 𝓞 K | (1 + x) ∣ M ∧ (1 + 2 * x) ∣ M}.Finite := by
  classical
  let MK : K := algebraMap (𝓞 K) K M
  have hMK : MK ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr hM
  let S' : Finset (HeightOneSpectrum (𝓞 K)) := (hasFiniteMulSupport_adicAbv hMK).toFinset
  have hfin_eq := finite_two_term_sunit_eq ((S' : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (α := (2 : K)) (β := (-1 : K)) (by norm_num) (by norm_num)
  let embed : 𝓞 K → K × K := fun x ↦
    (algebraMap (𝓞 K) K (1 + x), algebraMap (𝓞 K) K (1 + 2 * x))
  have hembed_inj : Function.Injective embed := fun x₁ x₂ h ↦ by
    have h1 := IsFractionRing.injective (𝓞 K) K (congrArg Prod.fst h)
    exact add_left_cancel h1
  refine (hfin_eq.preimage hembed_inj.injOn).subset ?_
  intro x ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
  have hdiv_mem (a q : 𝓞 K) (haq : M = a * q) :
      ∃ u : Kˣ, u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (u : K) = algebraMap (𝓞 K) K a := by
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at haq
      exact hM haq
    have haK_ne : algebraMap (𝓞 K) K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr ha_ne
    refine ⟨Units.mk0 (algebraMap (𝓞 K) K a) haK_ne, ?_, rfl⟩
    intro v hvS'
    have hvM_abv : HeightOneSpectrum.adicAbv K v MK = 1 := by
      by_contra hne
      exact hvS' (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hne))
    have hvM : v.valuation K MK = 1 := (FinitePlace.mk_apply_eq_one_iff v MK).mp (by
      simpa only [FinitePlace.mk_apply, FinitePlace.norm_embedding] using hvM_abv)
    have hva_le : v.valuation K (algebraMap (𝓞 K) K a) ≤ 1 := v.valuation_le_one a
    have hvq_le : v.valuation K (algebraMap (𝓞 K) K q) ≤ 1 := v.valuation_le_one q
    have hprod : v.valuation K (algebraMap (𝓞 K) K a) *
        v.valuation K (algebraMap (𝓞 K) K q) = 1 := by
      rw [← map_mul, ← map_mul, ← haq]
      exact hvM
    have hva_ge : 1 ≤ v.valuation K (algebraMap (𝓞 K) K a) := by
      calc
        (1 : WithZero (Multiplicative ℤ))
            = v.valuation K (algebraMap (𝓞 K) K a) * v.valuation K (algebraMap (𝓞 K) K q) :=
          hprod.symm
        _ ≤ v.valuation K (algebraMap (𝓞 K) K a) * 1 := mul_le_mul_right hvq_le _
        _ = v.valuation K (algebraMap (𝓞 K) K a) := mul_one _
    exact le_antisymm hva_le hva_ge
  obtain ⟨u, huS', hu_eq⟩ := hdiv_mem (1 + x) q₁ hq₁
  obtain ⟨v, hvS', hv_eq⟩ := hdiv_mem (1 + 2 * x) q₂ hq₂
  refine ⟨u, v, huS', hvS', ?_, ?_⟩
  · ext <;> simp [embed, hu_eq, hv_eq]
  · rw [hu_eq, hv_eq]
    simp only [map_add, map_one, map_mul, map_ofNat]
    ring

end NumberField
