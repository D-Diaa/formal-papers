module

public import
  PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CentralCoverHelpers

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Global Central `C₂`-Covers over `A₄` and `S₄` with Real-Infinity Twists

This module proves the central `C₂`-cover realization theorems over totally real `A₄`- and
`S₄`-extensions of `ℚ` required in J. Sonn's proof of rational Brauer admissibility:

1. **Real-infinity quadratic twist** (`twist_central_two_solution_totallyReal`):
   combining `twist_central_two_solution` with an auxiliary imaginary quadratic twist by
   `ℚ(√(-r))` (`r ≡ 3 (mod 4)` large) clears ramification at a finite set `B` of odd primes,
   preserves local inertia at a disjoint finite set `S_keep`, and guarantees that the resulting
   central `C₂`-cover over a totally real base `K / ℚ` is itself totally real.
2. **Sign invariant `ε ∈ {3, 7}` for central `C₂`-covers of `S₄`**
   (`exists_epsilon_of_central_two_cover_perm_fin_four`):
   for a central `C₂`-cover `α : Q →* Equiv.Perm (Fin 4)` with `α⁻¹(V₄) ≃* QuaternionGroup 2`,
   there exists `ε ∈ {3, 7}` (`3` if transposition lifts square to `1`, `7` if they square to the
   central involution) such that every dihedral Sylow `2`-subgroup generator pair `(x, y)` of `S₄`
   lifts to a pair `(x', y')` in `Q` satisfying the tame Iwasawa relation
   `y' * x' * y'⁻¹ = x' ^ p` for every `p ≡ ε (mod 8)` and generating the order-`16` preimage.
3. **Global central `C₂`-cover realization over `A₄`** (`exists_central_two_cover_over_a4`):
   realizes any Frattini central `C₂`-cover `E →* alternatingGroup (Fin 4)` with Sylow `2`-subgroup
   `QuaternionGroup 2` as a totally real Galois extension `L / ℚ` extending a suitable totally real
   `A₄`-extension `K₄ / ℚ`, unramified at `B` and satisfying `HasDoubleSylowPlace L 2`.
4. **Global central `C₂`-cover realization over `S₄`** (`exists_central_two_cover_over_s4`):
   realizes any Frattini central `C₂`-cover `Q →* Equiv.Perm (Fin 4)` with
   `α⁻¹(V₄) ≃* QuaternionGroup 2` as a totally real Galois extension `L / ℚ` extending a suitable
   totally real `S₄`-extension `K₄ / ℚ`, unramified at `B` and satisfying `HasDoubleSylowPlace L 2`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.twist_central_two_solution_totallyReal`
- `TauCeti.Algebra.SchacherSonnProof.exists_epsilon_of_central_two_cover_perm_fin_four`
- `TauCeti.Algebra.SchacherSonnProof.exists_central_two_cover_over_a4`
- `TauCeti.Algebra.SchacherSonnProof.exists_central_two_cover_over_s4`
-/

public section

noncomputable section

open IsDedekindDomain IntermediateField NumberField
open scoped NumberField Pointwise ValuativeRel AdicCompletionExtension

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti TauCeti.ClassFieldTheory

/-- **Totally real quadratic twist for central `C₂` embedding solutions over `ℚ`.**
Given a global lift `β : AbsoluteGaloisGroup ℚ →* E` over a totally real finite Galois extension
`K ⊆ SeparableClosure ℚ` along a central `C₂` Frattini extension `α : E →* Q`, a finite set `B`
of odd primes unramified in `K`, and a disjoint finite set `S_keep`, there exists a surjective
central quadratic twist `β' : AbsoluteGaloisGroup ℚ →* E` such that:
1. `α (β' g) = eQ (g.restrictNormal K)` for all `g`;
2. `(β g)⁻¹ * β' g ∈ α.ker` for all `g`;
3. the cut-out field `L' := classField ℚ ⟨⟨β'.ker, hβ'_open⟩, _⟩` is totally real
   (`IsTotallyReal L'`);
4. every `p ∈ B` is unramified in `L'`;
5. `β'` agrees identically with `β` on the local inertia subgroup at every prime `q ∈ S_keep`. -/
theorem twist_central_two_solution_totallyReal
    {E Q : Type} [Group E] [Group Q]
    (α : E →* Q)
    (hcent : ∀ z ∈ α.ker, ∀ e : E, z * e = e * z)
    (hcard : Nat.card α.ker = 2)
    (hfrat : ∀ H : Subgroup E, H.map α = ⊤ → H = ⊤)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K)
    (eQ : (K ≃ₐ[ℚ] K) ≃* Q)
    (β : AbsoluteGaloisGroup ℚ →* E)
    (hβ_open : IsOpen (β.ker : Set (AbsoluteGaloisGroup ℚ)))
    (hβ_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β g) = eQ (g.restrictNormal K))
    (B S_keep : Finset ℕ)
    (hB_prime : ∀ p ∈ B, p.Prime)
    (hB_odd : ∀ p ∈ B, p ≠ 2)
    (hB_unr_K : ∀ p ∈ B, IsUnramifiedAtPrime K p)
    (hdisj : Disjoint B S_keep) :
    ∃ (β' : AbsoluteGaloisGroup ℚ →* E)
      (hβ'_open : IsOpen (β'.ker : Set (AbsoluteGaloisGroup ℚ))),
      Function.Surjective β' ∧
      (∀ g : AbsoluteGaloisGroup ℚ, α (β' g) = eQ (g.restrictNormal K)) ∧
      (∀ g : AbsoluteGaloisGroup ℚ, (β g)⁻¹ * β' g ∈ α.ker) ∧
      IsTotallyReal (classField ℚ ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩) ∧
      (∀ p ∈ B, IsUnramifiedAtPrime
        (classField ℚ ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩) p) ∧
      (∀ q ∈ S_keep, ∀ (hq : q.Prime)
        (τ : SeparableClosure ℚ →ₐ[ℚ]
          SeparableClosure ((ratPrimePlace q hq).adicCompletion ℚ))
        (σ : Field.absoluteGaloisGroup ((ratPrimePlace q hq).adicCompletion ℚ)),
        σ ∈ inertiaSubgroup ((ratPrimePlace q hq).adicCompletion ℚ) →
        β' (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ)) =
        β (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ))) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have hsurj_of_comp : ∀ γ : AbsoluteGaloisGroup ℚ →* E,
      (∀ g, α (γ g) = eQ (g.restrictNormal K)) → Function.Surjective γ := by
    intro γ hγ
    have hmap : γ.range.map α = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨σ, rfl⟩ := eQ.surjective q
      obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ)
        (E := SeparableClosure ℚ) (K₁ := K) σ
      exact ⟨γ g, ⟨g, rfl⟩, hγ g⟩
    exact MonoidHom.range_eq_top.mp (hfrat γ.range hmap)
  obtain ⟨β₁, hβ₁_open, hβ₁_comp, hβ₁_diff, hβ₁_unrB, hβ₁_keep⟩ :=
    twist_central_two_solution α hcent hcard K eQ β hβ_open hβ_comp B S_keep hB_prime hB_odd
      (fun p hp ↦ (isUnramifiedAtPrime_iff K p).mp (hB_unr_K p hp)) hdisj
  let V₁ : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
    ⟨⟨β₁.ker, hβ₁_open⟩, MonoidHom.normal_ker β₁⟩
  let L₁ : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ V₁
  by_cases hL₁_real : IsTotallyReal L₁
  · exact ⟨β₁, hβ₁_open, hsurj_of_comp β₁ hβ₁_comp, hβ₁_comp, hβ₁_diff, hL₁_real,
      fun p hp ↦ (isUnramifiedAtPrime_iff L₁ p).mpr (hβ₁_unrB p hp), hβ₁_keep⟩
  · have hcop34 : Nat.Coprime 3 4 := by decide
    obtain ⟨r, hr_gt, hr_prime, hr_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max (B.sup id) (S_keep.sup id) + 3)
        (by norm_num : 4 ≠ 0) hcop34
    have hr4 : r % 4 = 3 := hr_mod
    have hr_not_B : r ∉ B := fun h ↦ by
      have h1 : r ≤ B.sup id := Finset.le_sup (f := id) h
      have h2 : B.sup id ≤ max (B.sup id) (S_keep.sup id) := le_max_left _ _
      omega
    have hr_not_S : r ∉ S_keep := fun h ↦ by
      have h1 : r ≤ S_keep.sup id := Finset.le_sup (f := id) h
      have h2 : S_keep.sup id ≤ max (B.sup id) (S_keep.sup id) := le_max_right _ _
      omega
    obtain ⟨F, hF_fin, hF_gal, χ, hχ_mem, hχ_ker, hF_complex, hF_unr⟩ :=
      exists_imag_quadratic_character_prime α hcard hr_prime hr4
    have := hF_fin; have := hF_gal
    let β₂ : AbsoluteGaloisGroup ℚ →* E :=
      { toFun := fun g ↦ β₁ g * χ g
        map_one' := by simp only [map_one, mul_one]
        map_mul' := fun g h ↦ by
          have hc : χ g * β₁ h = β₁ h * χ g := hcent _ (hχ_mem g) _
          calc
            β₁ (g * h) * χ (g * h) = β₁ g * β₁ h * (χ g * χ h) := by rw [map_mul, map_mul]
            _ = β₁ g * (β₁ h * χ g) * χ h := by group
            _ = β₁ g * (χ g * β₁ h) * χ h := by rw [hc]
            _ = (β₁ g * χ g) * (β₁ h * χ h) := by group }
    have hinf_le_ker : β₁.ker ⊓ F.fixingSubgroup ≤ β₂.ker := by
      rintro g ⟨hg₁, hgF⟩
      have h1 : β₁ g = 1 := hg₁
      have h2 : χ g = 1 := by
        have : g ∈ χ.ker := by rwa [hχ_ker]
        exact this
      change β₁ g * χ g = 1
      rw [h1, h2, mul_one]
    have hβ₂_open : IsOpen (β₂.ker : Set (AbsoluteGaloisGroup ℚ)) :=
      Subgroup.isOpen_mono hinf_le_ker (hβ₁_open.inter F.fixingSubgroup_isOpen)
    have hβ₂_comp : ∀ g : AbsoluteGaloisGroup ℚ, α (β₂ g) = eQ (g.restrictNormal K) := fun g ↦ by
      change α (β₁ g * χ g) = eQ (g.restrictNormal K)
      rw [map_mul, MonoidHom.mem_ker.mp (hχ_mem g), mul_one, hβ₁_comp]
    have hβ₂_diff : ∀ g : AbsoluteGaloisGroup ℚ, (β g)⁻¹ * β₂ g ∈ α.ker := fun g ↦ by
      change (β g)⁻¹ * (β₁ g * χ g) ∈ α.ker
      rw [← mul_assoc]
      exact α.ker.mul_mem (hβ₁_diff g) (hχ_mem g)
    let V₂ : OpenNormalSubgroup (AbsoluteGaloisGroup ℚ) :=
      ⟨⟨β₂.ker, hβ₂_open⟩, MonoidHom.normal_ker β₂⟩
    let L₂ : IntermediateField ℚ (SeparableClosure ℚ) := classField ℚ V₂
    have _ : IsGalois ℚ L₁ := isGalois_classField V₁
    have _ : IsGalois ℚ L₂ := isGalois_classField V₂
    have hKL₁ : K ≤ L₁ := by
      have hle_fix : V₁.toSubgroup ≤ K.fixingSubgroup := by
        intro g hg
        have h1 : eQ (g.restrictNormal K) = 1 := by
          rw [← hβ₁_comp g, MonoidHom.mem_ker.mp hg, map_one]
        have hres : g.restrictNormal K = 1 := eQ.injective (h1.trans (map_one eQ).symm)
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro x hx
        have hcomm := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
        rw [hres, AlgEquiv.one_apply] at hcomm
        exact hcomm.symm
      rw [← InfiniteGalois.fixedField_fixingSubgroup K,
        ← InfiniteGalois.fixedField_fixingSubgroup L₁, fixingSubgroup_classField V₁]
      exact fun x hx ⟨g, hg⟩ ↦ hx ⟨g, hle_fix hg⟩
    have hL₂_le : L₂ ≤ L₁ ⊔ F := by
      have hsup_fix : (L₁ ⊔ F).fixingSubgroup ≤ L₂.fixingSubgroup := by
        rw [fixingSubgroup_classField V₂]
        intro g hg
        apply hinf_le_ker
        refine ⟨?_, ?_⟩
        · have : g ∈ L₁.fixingSubgroup := fun ⟨x, hx⟩ ↦
            hg ⟨x, (le_sup_left : L₁ ≤ L₁ ⊔ F) hx⟩
          rwa [fixingSubgroup_classField V₁] at this
        · exact fun ⟨x, hx⟩ ↦ hg ⟨x, (le_sup_right : F ≤ L₁ ⊔ F) hx⟩
      rw [← InfiniteGalois.fixedField_fixingSubgroup L₂,
        ← InfiniteGalois.fixedField_fixingSubgroup (L₁ ⊔ F)]
      exact fun x hx ⟨g, hg⟩ ↦ hx ⟨g, hsup_fix hg⟩
    have hL₂_real : IsTotallyReal L₂ :=
      isTotallyReal_of_imag_twist α hcard K L₁ F L₂ hKL₁ hL₂_le eQ β₁ χ β₂ hβ₁_comp hχ_mem
        (fun _ ↦ rfl) (fixingSubgroup_classField V₁) hχ_ker.symm (fixingSubgroup_classField V₂)
        hK_real hL₁_real hF_complex
    have hL₂_unrB : ∀ p ∈ B, IsUnramifiedAtPrime L₂ p := fun p hpB ↦ by
      have hpr : p ≠ r := fun h ↦ hr_not_B (h ▸ hpB)
      have hunr_L₁ : IsUnramifiedAtPrime L₁ p := (isUnramifiedAtPrime_iff L₁ p).mpr (hβ₁_unrB p hpB)
      have hunr_F : IsUnramifiedAtPrime F p := hF_unr p (hB_prime p hpB) hpr
      exact isUnramifiedAtPrime_of_le hL₂_le (isUnramifiedAtPrime_sup hunr_L₁ hunr_F)
    have hL₂_keep : ∀ q ∈ S_keep, ∀ (hq : q.Prime)
        (τ : SeparableClosure ℚ →ₐ[ℚ]
          SeparableClosure ((ratPrimePlace q hq).adicCompletion ℚ))
        (σ : Field.absoluteGaloisGroup ((ratPrimePlace q hq).adicCompletion ℚ)),
        σ ∈ inertiaSubgroup ((ratPrimePlace q hq).adicCompletion ℚ) →
        β₂ (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ)) =
        β (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ)) := by
      intro q hqS hq τ σ hσ
      have hqr : q ≠ r := fun h ↦ hr_not_S (h ▸ hqS)
      have hfix := local_inertia_le_fixingSubgroup_of_isUnramifiedAtPrime F hq
        (hF_unr q hq hqr) τ σ hσ
      have hχ1 : χ (absoluteGaloisGroupMap τ
          (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ)) = 1 := by
        have hmem : absoluteGaloisGroupMap τ
            (absoluteGaloisGroupRestrictEquiv ((ratPrimePlace q hq).adicCompletion ℚ) σ) ∈
            χ.ker := by
          rwa [hχ_ker]
        exact hmem
      change β₁ _ * χ _ = β _
      rw [hχ1, mul_one]
      exact hβ₁_keep q hqS hq τ σ hσ
    exact ⟨β₂, hβ₂_open, hsurj_of_comp β₂ hβ₂_comp, hβ₂_comp, hβ₂_diff, hL₂_real, hL₂_unrB,
      hL₂_keep⟩

/-- **Sign invariant `ε ∈ {3, 7}` for central `C₂`-covers of `S₄`.**
Let `α : Q →* Equiv.Perm (Fin 4)` be a surjective central `C₂`-extension of `S₄` whose preimage of
the Klein four-subgroup `V₄ = TauCeti.symmetricGroupFourMatchingHom.ker` is isomorphic to
`QuaternionGroup 2`. Then there exists `ε ∈ {3, 7}` (`ε = 3` when transposition lifts have square
`1`, `ε = 7` when they have square equal to the central involution) such that for every order-`8`
subgroup `D ≤ S₄`, every `x, y ∈ D` with `orderOf x = 4` and `y ∉ Subgroup.zpowers x`, and every
`p : ℕ` with `p % 8 = ε`, there exist lifts `x', y' : Q` of `x, y` satisfying
`y' * x' * y'⁻¹ = x' ^ p` and `Nat.card (Subgroup.closure {x', y'}) = 16`. -/
theorem exists_epsilon_of_central_two_cover_perm_fin_four
    {Q : Type*} [Group Q]
    (α : Q →* Equiv.Perm (Fin 4))
    (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2)
    (hcent : α.ker ≤ Subgroup.center Q)
    (hq8 : Nonempty ((TauCeti.symmetricGroupFourMatchingHom.ker.comap α) ≃* QuaternionGroup 2)) :
    ∃ ε : ℕ, (ε = 3 ∨ ε = 7) ∧
      ∀ (D : Subgroup (Equiv.Perm (Fin 4))), Nat.card D = 8 →
        ∀ (x y : Equiv.Perm (Fin 4)), x ∈ D → y ∈ D →
          orderOf x = 4 → y ∉ Subgroup.zpowers x →
          ∀ p : ℕ, p % 8 = ε →
            ∃ x' y' : Q,
              α x' = x ∧ α y' = y ∧ y' * x' * y'⁻¹ = x' ^ p ∧
              Nat.card (Subgroup.closure ({x', y'} : Set Q)) = 16 := by
  classical
  obtain ⟨eQ8⟩ := hq8
  have hker_le_q8 : α.ker ≤ TauCeti.symmetricGroupFourMatchingHom.ker.comap α := fun z hz ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]
    exact Subgroup.one_mem _
  obtain ⟨z₀, hz₀_ker, hz₀_ne, hz₀_sq, hz₀_all, hq8_sq, _⟩ :=
    sq_eq_of_mulEquiv_q8 hker_le_q8 hcard eQ8
  obtain ⟨t₀, ht₀⟩ := hα (Equiv.swap 0 1)
  have ht₀_sq_ker : t₀ ^ 2 ∈ α.ker := by
    rw [MonoidHom.mem_ker, map_pow, ht₀, sq, Equiv.swap_mul_self]
  let ε : ℕ := if t₀ ^ 2 = 1 then 3 else 7
  have hε_cases : ε = 3 ∨ ε = 7 := by
    dsimp only [ε]
    split_ifs <;> simp
  refine ⟨ε, hε_cases, fun D hD x y hx hy hox hyx p hp_mod ↦ ?_⟩
  have hx4 : x ^ 4 = 1 := by
    calc x ^ 4 = x ^ orderOf x := by rw [hox]
      _ = 1 := pow_orderOf_eq_one x
  have hx2_ne : x ^ 2 ≠ 1 := fun h2 ↦ by
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨hx_sign, hx2_v4, hx2_ne', hx_cent, hx_sq_eq⟩ :=
    perm_fin_four_four_cycle_props x hx4 hx2_ne
  have hzp_le_D : Subgroup.zpowers x ≤ D := Subgroup.zpowers_le.mpr hx
  have hzp_card : Nat.card (Subgroup.zpowers x) = 4 := (Nat.card_zpowers x).trans hox
  let Hsub : Subgroup D := (Subgroup.zpowers x).subgroupOf D
  have hHsub_card : Nat.card Hsub = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzp_le_D).toEquiv, hzp_card]
  have hHsub_idx : Hsub.index = 2 := by
    have hmul := Subgroup.card_mul_index Hsub
    rw [hHsub_card, hD] at hmul
    omega
  have hHsub_norm : Hsub.Normal := Subgroup.normal_of_index_eq_two hHsub_idx
  have hyxy_mem : y * x * y⁻¹ ∈ Subgroup.zpowers x :=
    hHsub_norm.conj_mem ⟨x, hx⟩ (Subgroup.mem_zpowers x) ⟨y, hy⟩
  have hy_not_comm : y * x ≠ x * y := by
    intro hcomm
    rcases hx_cent y hcomm with hy_eq | hy_eq | hy_eq | hy_eq
    · exact hyx (hy_eq ▸ Subgroup.one_mem _)
    · exact hyx (hy_eq ▸ Subgroup.mem_zpowers x)
    · exact hyx (hy_eq ▸ ⟨2, by simp⟩)
    · exact hyx (hy_eq ▸ ⟨3, by simp⟩)
  have hyxy_eq : y * x * y⁻¹ = x⁻¹ := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyxy_mem
    have hmod : x ^ k = x ^ (k % (4 : ℤ)).toNat := by
      have hk' : k = (4 : ℤ) * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
      conv_lhs => rw [hk', zpow_add, zpow_mul, show x ^ (4 : ℤ) = 1 from by exact_mod_cast hx4,
        one_zpow, one_mul]
      have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hlt : (k % (4 : ℤ)).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
      omega
    have hord_conj : orderOf (y * x * y⁻¹) = 4 := by
      have hconj_ord : orderOf ((MulAut.conj y) x) = orderOf x :=
        orderOf_injective (MulAut.conj y).toMonoidHom (MulAut.conj y).injective x
      exact hconj_ord.trans hox
    rw [← hk, hmod] at hord_conj
    have hk_eq : (k % (4 : ℤ)).toNat = 3 := by
      interval_cases m : (k % (4 : ℤ)).toNat
      · simp at hord_conj
      · exfalso
        apply hy_not_comm
        have h1 : y * x * y⁻¹ = x := by rw [← hk, hmod, pow_one]
        calc y * x = (y * x * y⁻¹) * y := by group
          _ = x * y := by rw [h1]
      · exfalso
        have hsq1 : (x ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hx4
        have hdvd : orderOf (x ^ 2) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq1
        have hle2 : orderOf (x ^ 2) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      · rfl
    have h3 : x ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hx4])
    rw [← hk, hmod, hk_eq, h3]
  have hy2_comm : y ^ 2 * x = x * y ^ 2 := by
    have hinv : y * x⁻¹ * y⁻¹ = x := by
      calc y * x⁻¹ * y⁻¹ = (y * x * y⁻¹)⁻¹ := by group
        _ = (x⁻¹)⁻¹ := by rw [hyxy_eq]
        _ = x := inv_inv x
    calc y ^ 2 * x = y * (y * x * y⁻¹) * y := by rw [sq]; group
      _ = y * x⁻¹ * y := by rw [hyxy_eq]
      _ = (y * x⁻¹ * y⁻¹) * y ^ 2 := by rw [sq]; group
      _ = x * y ^ 2 := by rw [hinv]
  have hy2_eq_one : y ^ 2 = 1 := by
    rcases hx_cent (y ^ 2) hy2_comm with h1 | h2 | h3 | h4
    · exact h1
    · exfalso
      have hcomm : y * x = x * y := by rw [← h2, sq]; group
      exact hy_not_comm hcomm
    · exfalso
      rcases hx_sq_eq y h3 with hy1 | hy3
      · exact hyx (hy1 ▸ Subgroup.mem_zpowers x)
      · exact hyx (hy3 ▸ ⟨3, by simp⟩)
    · exfalso
      have hcomm_x3 : y * x ^ 3 = x ^ 3 * y := by rw [← h4, sq]; group
      have hx3_inv : x ^ 3 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hx4])
      rw [hx3_inv] at hcomm_x3
      apply hy_not_comm
      calc y * x = x * (x⁻¹ * y * x) := by group
        _ = x * ((y * x⁻¹) * x) := by rw [← hcomm_x3]
        _ = x * y := by group
  obtain ⟨x', hx'⟩ := hα x
  obtain ⟨y', hy'⟩ := hα y
  have hx'2_mem : x' ^ 2 ∈ TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
    rw [Subgroup.mem_comap, map_pow, hx']
    exact hx2_v4
  have hx'2_not_ker : x' ^ 2 ∉ α.ker := by
    rw [MonoidHom.mem_ker, map_pow, hx']
    exact hx2_ne'
  have hx'4 : x' ^ 4 = z₀ := by
    have hsq := (hq8_sq (x' ^ 2) hx'2_mem hx'2_not_ker).1
    simpa [← pow_mul] using hsq
  have hx'8 : x' ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hx'4, hz₀_sq]
  have hsign_y : Equiv.Perm.sign y = 1 ∨ Equiv.Perm.sign y = -1 := Int.units_eq_one_or _
  have hconj_s : ∀ (s : Equiv.Perm (Fin 4)) (s' : Q), α s' = s →
      s ^ 2 = 1 → Equiv.Perm.sign s = -1 → s * x * s⁻¹ = x⁻¹ →
      s' * x' * s'⁻¹ = x' ^ ε := by
    intro s s' hs' hs2 hs_sign hsxs
    have hxs_sq : (x * s) ^ 2 = 1 := by
      have h1 : s * x = x⁻¹ * s := by
        calc s * x = (s * x * s⁻¹) * s := by group
          _ = x⁻¹ * s := by rw [hsxs]
      calc (x * s) ^ 2 = x * (s * x) * s := by rw [sq]; group
        _ = x * (x⁻¹ * s) * s := by rw [h1]
        _ = s ^ 2 := by rw [sq]; group
        _ = 1 := hs2
    have hxs_sign : Equiv.Perm.sign (x * s) = 1 := by
      rw [map_mul, hx_sign, hs_sign]; decide
    have hxs_v4 : x * s ∈ TauCeti.symmetricGroupFourMatchingHom.ker :=
      (perm_fin_four_involution_props (x * s) hxs_sq).2 hxs_sign
    have hxs_ne1 : x * s ≠ 1 := by
      intro h1
      have hs_eq : s = x⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hcomm : s * x * s⁻¹ = x := by rw [hs_eq]; group
      have hxx : x = x⁻¹ := hcomm.symm.trans hsxs
      apply hx2_ne
      calc x ^ 2 = x * x := sq x
        _ = x * x⁻¹ := by conv_rhs => rw [← hxx]
        _ = 1 := mul_inv_cancel x
    have hx's'_mem : x' * s' ∈ TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
      rw [Subgroup.mem_comap, map_mul, hx', hs']
      exact hxs_v4
    have hx's'_not_ker : x' * s' ∉ α.ker := by
      rw [MonoidHom.mem_ker, map_mul, hx', hs']
      exact hxs_ne1
    have hx's'_sq : (x' * s') ^ 2 = z₀ := (hq8_sq (x' * s') hx's'_mem hx's'_not_ker).1
    obtain ⟨g, hg⟩ := (perm_fin_four_involution_props s hs2).1 hs_sign
    obtain ⟨g', hg'⟩ := hα g
    have hs'_diff : (g' * t₀ * g'⁻¹)⁻¹ * s' ∈ α.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, hg', ht₀, hs', ← hg,
        inv_mul_cancel]
    have hs'_sq : s' ^ 2 = t₀ ^ 2 := by
      have hs'_eq : s' = (g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s') := by group
      have hz_cent : ((g' * t₀ * g'⁻¹)⁻¹ * s') * (g' * t₀ * g'⁻¹) =
          (g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s') :=
        (Subgroup.mem_center_iff.mp (hcent hs'_diff) _).symm
      have hz_sq : ((g' * t₀ * g'⁻¹)⁻¹ * s') ^ 2 = 1 := by
        rcases hz₀_all _ hs'_diff with hz1 | hzz
        · rw [hz1, one_pow]
        · rw [hzz, hz₀_sq]
      have ht0_sq_cent : t₀ ^ 2 * g'⁻¹ = g'⁻¹ * t₀ ^ 2 :=
        (Subgroup.mem_center_iff.mp (hcent ht₀_sq_ker) _).symm
      calc s' ^ 2 = ((g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s')) *
              ((g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s')) := by
            conv_lhs => rw [sq, hs'_eq]
        _ = (g' * t₀ * g'⁻¹) * (((g' * t₀ * g'⁻¹)⁻¹ * s') * (g' * t₀ * g'⁻¹)) *
              ((g' * t₀ * g'⁻¹)⁻¹ * s') := by group
        _ = (g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s')) *
              ((g' * t₀ * g'⁻¹)⁻¹ * s') := by rw [hz_cent]
        _ = (g' * t₀ ^ 2 * g'⁻¹) * ((g' * t₀ * g'⁻¹)⁻¹ * s') ^ 2 := by rw [sq, sq]; group
        _ = g' * (t₀ ^ 2 * g'⁻¹) := by rw [hz_sq, mul_one]; group
        _ = g' * (g'⁻¹ * t₀ ^ 2) := by rw [ht0_sq_cent]
        _ = t₀ ^ 2 := by group
    have hkey : x' * (s' * x' * s'⁻¹) * t₀ ^ 2 = z₀ := by
      rw [← hs'_sq]
      calc x' * (s' * x' * s'⁻¹) * s' ^ 2 = (x' * s') * (x' * s') := by rw [sq]; group
        _ = (x' * s') ^ 2 := by rw [sq]
        _ = z₀ := hx's'_sq
    have hx'7 : x' ^ 7 = x'⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hx'8])
    rcases hz₀_all (t₀ ^ 2) ht₀_sq_ker with ht1 | htz
    · have hε3 : ε = 3 := by simp [ε, ht1]
      rw [ht1, mul_one] at hkey
      rw [hε3]
      calc s' * x' * s'⁻¹ = x'⁻¹ * (x' * (s' * x' * s'⁻¹)) := by group
        _ = x'⁻¹ * z₀ := by rw [hkey]
        _ = x' ^ 7 * x' ^ 4 := by rw [hx'7, hx'4]
        _ = x' ^ 8 * x' ^ 3 := by rw [← pow_add, ← pow_add]
        _ = x' ^ 3 := by rw [hx'8, one_mul]
    · have hε7 : ε = 7 := by simp [ε, htz, hz₀_ne]
      rw [htz] at hkey
      rw [hε7]
      have hmul : x' * (s' * x' * s'⁻¹) = 1 := by
        have hzz : z₀ * z₀ = 1 := by rw [← sq, hz₀_sq]
        calc x' * (s' * x' * s'⁻¹)
            = (x' * (s' * x' * s'⁻¹)) * (z₀ * z₀) := by rw [hzz, mul_one]
          _ = (x' * (s' * x' * s'⁻¹) * z₀) * z₀ := by group
          _ = z₀ * z₀ := by rw [hkey]
          _ = 1 := hzz
      calc s' * x' * s'⁻¹ = x'⁻¹ * (x' * (s' * x' * s'⁻¹)) := by group
        _ = x'⁻¹ := by rw [hmul, mul_one]
        _ = x' ^ 7 := hx'7.symm
  have hy'_conj : y' * x' * y'⁻¹ = x' ^ ε := by
    rcases hsign_y with hy_pos | hy_neg
    · have hxy_sq : (x * y) ^ 2 = 1 := by
        have h1 : y * x = x⁻¹ * y := by
          calc y * x = (y * x * y⁻¹) * y := by group
            _ = x⁻¹ * y := by rw [hyxy_eq]
        calc (x * y) ^ 2 = x * (y * x) * y := by rw [sq]; group
          _ = x * (x⁻¹ * y) * y := by rw [h1]
          _ = y ^ 2 := by rw [sq]; group
          _ = 1 := hy2_eq_one
      have hxy_sign : Equiv.Perm.sign (x * y) = -1 := by
        rw [map_mul, hx_sign, hy_pos]; decide
      have hxy_conj : (x * y) * x * (x * y)⁻¹ = x⁻¹ := by
        calc (x * y) * x * (x * y)⁻¹ = x * (y * x * y⁻¹) * x⁻¹ := by group
          _ = x * x⁻¹ * x⁻¹ := by rw [hyxy_eq]
          _ = x⁻¹ := by group
      have h1 := hconj_s (x * y) (x' * y') (by rw [map_mul, hx', hy']) hxy_sq hxy_sign hxy_conj
      calc y' * x' * y'⁻¹ = x'⁻¹ * ((x' * y') * x' * (x' * y')⁻¹) * x' := by group
        _ = x'⁻¹ * x' ^ ε * x' := by rw [h1]
        _ = x'⁻¹ * (x' * x' ^ ε) := by rw [mul_assoc, pow_mul_comm']
        _ = x' ^ ε := by group
    · exact hconj_s y y' hy' hy2_eq_one hy_neg hyxy_eq
  have hx'p : x' ^ p = x' ^ ε := by
    conv_lhs => rw [← Nat.div_add_mod p 8, pow_add, pow_mul, hx'8, one_pow, one_mul, hp_mod]
  let H : Subgroup Q := Subgroup.closure ({x', y'} : Set Q)
  have hmap_H : H.map α = D := by
    have hle : H.map α ≤ D := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro q (rfl | rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, hx']; exact hx
      · rw [SetLike.mem_coe, Subgroup.mem_comap, hy']; exact hy
    have hzp_le : Subgroup.zpowers x ≤ H.map α :=
      Subgroup.zpowers_le.mpr ⟨x', Subgroup.subset_closure (by simp), hx'⟩
    have hy_in : y ∈ H.map α := ⟨y', Subgroup.subset_closure (by simp), hy'⟩
    have hgt : 4 < Nat.card (H.map α) := by
      have hlt : Subgroup.zpowers x < H.map α := lt_of_le_of_ne hzp_le fun heq ↦ hyx (heq ▸ hy_in)
      have hdvd : Nat.card (Subgroup.zpowers x) ∣ Nat.card (H.map α) :=
        Subgroup.card_dvd_of_le hzp_le
      have hne : Nat.card (Subgroup.zpowers x) ≠ Nat.card (H.map α) := fun heq ↦
        hlt.ne (Subgroup.eq_of_le_of_card_ge hzp_le heq.ge)
      have hpos : 0 < Nat.card (H.map α) := Nat.card_pos
      have hle' : Nat.card (Subgroup.zpowers x) ≤ Nat.card (H.map α) := Nat.le_of_dvd hpos hdvd
      omega
    have hdvd_D : Nat.card (H.map α) ∣ 8 := hD ▸ Subgroup.card_dvd_of_le hle
    have hcard_eq : Nat.card (H.map α) = 8 := by
      have hle8 : Nat.card (H.map α) ≤ 8 := Nat.le_of_dvd (by decide) hdvd_D
      have h4_dvd : 4 ∣ Nat.card (H.map α) := by
        have hd : Nat.card (Subgroup.zpowers x) ∣ Nat.card (H.map α) :=
          Subgroup.card_dvd_of_le hzp_le
        rwa [hzp_card] at hd
      omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hD, hcard_eq])
  have hker_le_H : α.ker ≤ H := by
    intro z hz
    rcases hz₀_all z hz with rfl | rfl
    · exact H.one_mem
    · rw [← hx'4]
      exact H.pow_mem (Subgroup.subset_closure (by simp)) 4
  have hcard_H : Nat.card H = 16 := by
    let φ : H →* H.map α := α.subgroupMap H
    have hφ_surj : Function.Surjective φ := α.subgroupMap_surjective H
    have hker_eq : φ.ker = α.ker.subgroupOf H := by
      ext ⟨q, hq⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      rfl
    have hcard_ker : Nat.card φ.ker = 2 := by
      rw [hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le_H).toEquiv, hcard]
    have hcard_quot : Nat.card (H ⧸ φ.ker) = 8 := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
        hmap_H, hD]
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hcard_quot, hcard_ker]
  exact ⟨x', y', hx', hy', hy'_conj.trans hx'p.symm, hcard_H⟩

/-- Assembles a global totally real Galois cover `L / ℚ` extending `K / ℚ` along a surjective
central Frattini `C₂`-extension `α : E →* G` from local lifts outside one auxiliary finite place,
transferring `IsTotallyReal` and `IsUnramifiedAtPrime` via subfield monotonicity. -/
private theorem exists_totallyReal_galois_cover_of_local_lifts
    {E G : Type} [Group E] [Finite E] [Group G] [Finite G]
    (α : E →* G) (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2) (hcent : α.ker ≤ Subgroup.center E)
    (hfrat : ∀ H : Subgroup E, H.map α = ⊤ → H = ⊤)
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (v_aux : HeightOneSpectrum (𝓞 ℚ))
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K) (eG : (K ≃ₐ[ℚ] K) ≃* G)
    (hK_unrB : ∀ p ∈ B, IsUnramifiedAtPrime K p)
    (h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
        (β_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* E),
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
        ∀ g, α (β_v g) = eG ((absoluteGaloisGroupMap τ g).restrictNormal K)) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (eE : (L ≃ₐ[ℚ] L) ≃* E),
      IsTotallyReal L ∧
      (∀ σ : L ≃ₐ[ℚ] L, α (eE σ) = eG ((IntermediateField.inclusion hKL).restrictNormalHom σ)) ∧
      (∀ p ∈ B, IsUnramifiedAtPrime L p) := by
  have hcent' : ∀ z ∈ α.ker, ∀ e : E, z * e = e * z :=
    fun z hz e ↦ (Subgroup.mem_center_iff.mp (hcent hz) e).symm
  let resK : AbsoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  let π_glob : AbsoluteGaloisGroup ℚ →* G := eG.toMonoidHom.comp resK
  have hπ_open : IsOpen (π_glob.ker : Set (AbsoluteGaloisGroup ℚ)) := by
    have hker : π_glob.ker = K.fixingSubgroup := by
      ext g
      rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
      change eG (g.restrictNormal K) = 1 ↔ ∀ x ∈ K, g x = x
      rw [map_eq_one_iff _ eG.injective]
      refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
      · have hc := AlgEquiv.restrictNormal_commutes g K ⟨x, hx⟩
        rw [h, AlgEquiv.one_apply] at hc; exact hc.symm
      · apply AlgEquiv.ext; intro x; apply Subtype.ext; rw [AlgEquiv.one_apply]
        exact (AlgEquiv.restrictNormal_commutes g K x).trans (h x.1 x.2)
    rw [hker]
    exact K.fixingSubgroup_isOpen
  obtain ⟨β, hβ_open, hβ_comp⟩ := exists_central_two_solution_of_forall_ne_one_place
    α hα hcent' hcard π_glob hπ_open
    (eG.surjective.comp (AlgEquiv.restrictNormalHom_surjective (SeparableClosure ℚ))) v_aux
    (fun w ↦ exists_archimedean_local_lift_of_isTotallyReal α K hK_real eG w) h_fin
  obtain ⟨β', hβ'_open, hβ'_surj, hβ'_comp, -, hL'_real, hL'_unrB, -⟩ :=
    twist_central_two_solution_totallyReal α hcent' hcard hfrat K hK_real eG β hβ_open
      (fun g ↦ DFunLike.congr_fun hβ_comp g) B ∅ hB_prime hB_odd hK_unrB
      (Finset.disjoint_empty_right B)
  obtain ⟨L, hL_fin, hL_gal, eE, hKL, heE_β, heE_comp⟩ :=
    exists_isGalois_extension_of_surjective_solution α K eG β' hβ'_open hβ'_surj hβ'_comp
  have := hL_fin; have := hL_gal
  have hL_eq : L = classField ℚ ⟨⟨β'.ker, hβ'_open⟩, MonoidHom.normal_ker β'⟩ :=
    eq_classField_of_forall_restrictNormal L eE β' hβ'_open heE_β
  have hL_real : IsTotallyReal L := isTotallyReal_of_le (le_of_eq hL_eq) hL'_real
  have hL_unrB : ∀ p ∈ B, IsUnramifiedAtPrime L p :=
    fun p hp ↦ isUnramifiedAtPrime_of_le (le_of_eq hL_eq) (hL'_unrB p hp)
  have hcompat : ∀ σ : L ≃ₐ[ℚ] L,
      α (eE σ) = eG ((IntermediateField.inclusion hKL).restrictNormalHom σ) := by
    intro σ
    apply eG.symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    obtain ⟨hx, hval⟩ := heE_comp σ x
    have hcomm := (IntermediateField.inclusion hKL).restrictNormalHom_commutes σ x
    exact hval.trans (congrArg Subtype.val hcomm).symm
  exact ⟨L, hKL, hL_fin, hL_gal, eE, hL_real, hcompat, hL_unrB⟩

/-- Witnesses `HasDoubleSylowPlace L 2` from two distinct rational primes `ℓ₁ ≠ ℓ₂` where `2 ^ k`
divides every local completion degree. -/
private theorem hasDoubleSylowPlace_two_of_primes
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L]
    {ℓ₁ ℓ₂ k : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (hfac : (Module.finrank ℚ L).factorization 2 = k)
    (hdvd : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      ∀ (wL : HeightOneSpectrum (𝓞 L)) [wL.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        2 ^ k ∣ Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (wL.adicCompletion L)) :
    HasDoubleSylowPlace L 2 := by
  rw [hasDoubleSylowPlace_iff]
  refine ⟨ratPrimePlace ℓ₁ hℓ₁, ratPrimePlace ℓ₂ hℓ₂, ?_, fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
  · intro heq
    exact hℓ_ne ((natGenerator_ratPrimePlace ℓ₁ hℓ₁).symm.trans
      ((congrArg Rat.HeightOneSpectrum.natGenerator heq).trans
        (natGenerator_ratPrimePlace ℓ₂ hℓ₂)))
  · rw [hfac]
    exact hdvd ℓ₁ (by simp) hℓ₁ w₁
  · rw [hfac]
    exact hdvd ℓ₂ (by simp) hℓ₂ w₂

/-- Local lifting along a central `C₂`-extension at a prime where every local completion degree of
`K` is `3`. -/
private theorem exists_local_lift_of_local_finrank_three
    {E G : Type} [Group E] [Group G] [Finite G]
    (α : E →* G) (hα : Function.Surjective α) (hcard : Nat.card α.ker = 2)
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (eG : (K ≃ₐ[ℚ] K) ≃* G) {p : ℕ} (hp : p.Prime)
    (hdeg3 : let _ : NumberField K := NumberField.of_module_finite ℚ K
      ∀ (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K) = 3) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ((ratPrimePlace p hp).adicCompletion ℚ))
      (β_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* E),
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ))) ∧
      ∀ g, α (β_v g) = eG ((absoluteGaloisGroupMap τ g).restrictNormal K) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨w, hw_over, τ, hπ_open, hcard_range, -⟩ :=
    exists_local_embedding_tame_bridge K eG hp (exists_heightOneSpectrum_liesOver _)
  let _ := hw_over
  let π_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* G :=
    (eG.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  have hodd : Odd (Nat.card π_v.range) := by
    rw [hcard_range, hdeg3 w]
    exact ⟨1, by norm_num⟩
  obtain ⟨β_v, hβ_open, hβ_comp⟩ := exists_local_lift_of_odd_card_range α hα hcard π_v hπ_open hodd
  exact ⟨τ, β_v, hβ_open, fun g ↦ DFunLike.congr_fun hβ_comp g⟩

/-- Local lifting at `p > 3`, `p ≡ 3 (mod 4)` for a `Q₈`-Sylow central `C₂`-cover of `A₄` when
`K₄` has local ramification index `2` and local degree `4` at `p`. -/
private theorem exists_local_lift_at_ell_a4
    {E : Type} [Group E] [Finite E]
    (α : E →* alternatingGroup (Fin 4)) (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2)
    (hpre_q8 : ∀ D : Subgroup (alternatingGroup (Fin 4)), Nat.card D = 4 →
      Nonempty ((D.comap α) ≃* QuaternionGroup 2))
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hfin_K₄ : Module.finrank ℚ K₄ = 12) (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4))
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hram_deg : let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ((ratPrimePlace p hp).adicCompletion ℚ))
      (β_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* E),
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ))) ∧
      ∀ g, α (β_v g) = e₄ ((absoluteGaloisGroupMap τ g).restrictNormal K₄) := by
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  have hnot_dvd : ¬ p ∣ Module.finrank ℚ K₄ := by
    rw [hfin_K₄]
    intro hdvd
    have hfac : p ∣ 2 ∨ p ∣ 3 := by
      have : p ∣ 2 * 2 * 3 := hdvd
      rcases hp.dvd_mul.mp this with h1 | h2
      · rcases hp.dvd_mul.mp h1 with h3 | h3 <;> exact Or.inl h3
      · exact Or.inr h2
    rcases hfac with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega
  let v := ratPrimePlace p hp
  let K_v := v.adicCompletion ℚ
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨w, hw_over, τ, hπ_open, hcard_range, htame⟩ :=
    exists_local_embedding_tame_bridge K₄ e₄ hp (exists_heightOneSpectrum_liesOver v)
  let _ := hw_over
  obtain ⟨hcard_res, hwild, hgen⟩ := htame hnot_dvd
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobeniusLift K_v
  obtain ⟨τ₀, hτ₀⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K_v
  obtain ⟨hclos, hord_t, -⟩ := hgen hσ₀ τ₀ hτ₀
  obtain ⟨hram2, hdeg4⟩ := hram_deg w
  let π_v : AbsoluteGaloisGroup K_v →* alternatingGroup (Fin 4) :=
    (e₄.toMonoidHom.comp (AlgEquiv.restrictNormalHom K₄)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  set f := π_v (absoluteGaloisGroupRestrictEquiv K_v σ₀)
  set t := π_v (absoluteGaloisGroupRestrictEquiv K_v τ₀.1)
  have hD4 : Nat.card π_v.range = 4 := hcard_range.trans hdeg4
  obtain ⟨eQ8⟩ := hpre_q8 π_v.range hD4
  have hker_le : α.ker ≤ π_v.range.comap α := fun z hz ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]
    exact Subgroup.one_mem _
  obtain ⟨-, -, -, -, -, -, hq8_anti⟩ := sq_eq_of_mulEquiv_q8 hker_le hcard eQ8
  obtain ⟨t', ht'⟩ := hα t
  obtain ⟨f', hf'⟩ := hα f
  have ht'_mem : t' ∈ π_v.range.comap α := by rw [Subgroup.mem_comap, ht']; exact ⟨_, rfl⟩
  have hf'_mem : f' ∈ π_v.range.comap α := by rw [Subgroup.mem_comap, hf']; exact ⟨_, rfl⟩
  have ht_ord : orderOf t = 2 := hord_t.trans hram2
  have ht_ne1 : t ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ht_ord; omega
  have hf_not_zpow : f ∉ Subgroup.zpowers t := by
    intro hf_in
    have hle : π_v.range ≤ Subgroup.zpowers t := by
      rw [← hclos, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_zpowers t
      · exact hf_in
    have hcard_le := Nat.le_of_dvd (by rw [Nat.card_zpowers, ht_ord]; norm_num)
      (Subgroup.card_dvd_of_le hle)
    rw [hD4, Nat.card_zpowers, ht_ord] at hcard_le
    omega
  have ht'_not_ker : t' ∉ α.ker := by rw [MonoidHom.mem_ker, ht']; exact ht_ne1
  have hf'_not_ker : f' ∉ α.ker := by
    rw [MonoidHom.mem_ker, hf']
    exact fun h1 ↦ hf_not_zpow (h1.symm ▸ Subgroup.one_mem _)
  have hft'_not_ker : f' * t'⁻¹ ∉ α.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hf', ht']
    intro h1
    have hfeq : f = t := mul_inv_eq_one.mp h1
    exact hf_not_zpow (hfeq.symm ▸ Subgroup.mem_zpowers t)
  obtain ⟨hanti, ht'4⟩ := hq8_anti t' ht'_mem f' hf'_mem ht'_not_ker hf'_not_ker hft'_not_ker
  have hrel_p : f' * t' * f'⁻¹ = t' ^ Nat.card 𝓀[K_v] := by
    rw [hcard_res, hanti]
    conv_rhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul, ht'4, one_pow, one_mul, hp4]
  obtain ⟨β_v, hβ_open, hβ_comp, -⟩ :=
    (exists_local_lift_of_tame_pair α π_v hπ_open hwild hσ₀ τ₀ hτ₀).mpr ⟨f', t', hf', ht', hrel_p⟩
  exact ⟨τ, β_v, hβ_open, fun g ↦ DFunLike.congr_fun hβ_comp g⟩

/-- Every subgroup of `E` surjecting onto an order-`4` subgroup of `A₄` has order `8`, so `2 ^ 3`
divides `[L_{wL} : ℚ_p]` whenever `[K_{4, w} : ℚ_p] = 4`. -/
private theorem dvd_local_finrank_at_ell_a4
    {E : Type} [Group E]
    (α : E →* alternatingGroup (Fin 4)) (hcard : Nat.card α.ker = 2)
    (hpre_q8 : ∀ D : Subgroup (alternatingGroup (Fin 4)), Nat.card D = 4 →
      Nonempty ((D.comap α) ≃* QuaternionGroup 2))
    {K₄ L : IntermediateField ℚ (SeparableClosure ℚ)}
    [IsGalois ℚ K₄] [IsGalois ℚ L]
    (hKL : K₄ ≤ L) (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4)) (eE : (L ≃ₐ[ℚ] L) ≃* E)
    (hcompat : ∀ σ : L ≃ₐ[ℚ] L,
      α (eE σ) = e₄ ((IntermediateField.inclusion hKL).restrictNormalHom σ))
    {p : ℕ} (hp : p.Prime) [NumberField K₄] [NumberField L]
    (hdeg4 : ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
      Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4)
    (wL : HeightOneSpectrum (𝓞 L)) [wL.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal] :
    2 ^ 3 ∣ Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (wL.adicCompletion L) := by
  obtain ⟨wK, hwK, hDL_card, hDK_fin, hDL_map⟩ :=
    exists_under_and_stabilizer_map_eq α hKL e₄ eE hcompat hp wL
  let _ := hwK
  let D_L : Subgroup E := (MulAction.stabilizer (L ≃ₐ[ℚ] L) wL.asIdeal).map eE.toMonoidHom
  let D_K : Subgroup (alternatingGroup (Fin 4)) :=
    (MulAction.stabilizer (K₄ ≃ₐ[ℚ] K₄) wK.asIdeal).map e₄.toMonoidHom
  have hDK_card : Nat.card D_K = 4 := hDK_fin.trans (hdeg4 wK)
  obtain ⟨eQ8⟩ := hpre_q8 D_K hDK_card
  have hDL_le : D_L ≤ D_K.comap α := by
    rw [← Subgroup.map_le_iff_le_comap, hDL_map]
  have hker_le : α.ker ≤ D_K.comap α := fun z hz ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]; exact D_K.one_mem
  have hDK_ne_bot : D_K ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hDK_card; omega
  obtain ⟨y, hyDK, hy1⟩ := (Subgroup.bot_or_exists_ne_one D_K).resolve_left hDK_ne_bot
  have hy_map : y ∈ D_L.map α := by rw [hDL_map]; exact hyDK
  obtain ⟨x, hxDL, hαx⟩ := Subgroup.mem_map.mp hy_map
  have hcard8 : Nat.card D_L = 8 := by
    rw [card_eq_two_mul_map_of_mem_q8 α hcard hker_le eQ8 ⟨x, hxDL, hDL_le hxDL, hαx.symm ▸ hy1⟩,
      hDL_map, hDK_card]
  rw [← hDL_card, hcard8]
  norm_num

/-- **Global central `C₂`-cover realization over `A₄`.**
Let `α : E →* alternatingGroup (Fin 4)` be a surjective central Frattini `C₂`-cover whose Sylow
`2`-subgroups are isomorphic to `QuaternionGroup 2`. Given a totally real `A₄`-extension `K₄ / ℚ`
unramified at `2`, `3`, and a finite set `B` of odd primes, having local degree `3` at all ramified
primes outside `{ℓ₁, ℓ₂, q_aux}`, and having `e = 2`, local degree `4` at two distinct primes
`ℓ₁, ℓ₂ > 3` congruent to `3 (mod 4)`, there exists a totally real Galois extension `L / ℚ`
extending `K₄` with `(L ≃ₐ[ℚ] L) ≃* E` compatible with `α`, unramified at `B`, and satisfying
`HasDoubleSylowPlace L 2`. -/
theorem exists_central_two_cover_over_a4
    {E : Type} [Group E] [Finite E]
    (α : E →* alternatingGroup (Fin 4))
    (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2)
    (hcent : α.ker ≤ Subgroup.center E)
    (hfrat : ∀ H : Subgroup E, H.map α = ⊤ → H = ⊤)
    (hq8 : ∀ P₂ : Sylow 2 E, Nonempty (P₂ ≃* QuaternionGroup 2))
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (ℓ₁ ℓ₂ q_aux : ℕ)
    (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (hℓ₁_gt : 3 < ℓ₁) (hℓ₂_gt : 3 < ℓ₂)
    (hℓ₁_mod : ℓ₁ % 4 = 3) (hℓ₂_mod : ℓ₂ % 4 = 3)
    (hq_aux : q_aux.Prime)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hK₄_real : IsTotallyReal K₄)
    (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* alternatingGroup (Fin 4))
    (hK₄_unr2 : IsUnramifiedAtPrime K₄ 2)
    (hK₄_unr3 : IsUnramifiedAtPrime K₄ 3)
    (hK₄_unrB : ∀ p ∈ B, IsUnramifiedAtPrime K₄ p)
    (hK₄_other : ∀ (p : ℕ) (hp : p.Prime),
      p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
        IsUnramifiedAtPrime K₄ p ∨
        (let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
         ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
           Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 3))
    (hK₄_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 4) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K₄ ≤ L)
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (eE : (L ≃ₐ[ℚ] L) ≃* E),
      IsTotallyReal L ∧
      (∀ σ : L ≃ₐ[ℚ] L, α (eE σ) = e₄ ((IntermediateField.inclusion hKL).restrictNormalHom σ)) ∧
      (∀ p ∈ B, IsUnramifiedAtPrime L p) ∧
      HasDoubleSylowPlace L 2 := by
  have hcard_A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have h := (alternatingGroup (Fin 4)).index_mul_card
    have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm]; norm_num
    rw [alternatingGroup.index_eq_two (α := Fin 4), h24] at h
    omega
  have hcard_E : Nat.card E = 24 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv, hcard_A4, hcard]
  have hfin_K₄ : Module.finrank ℚ K₄ = 12 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K₄, Nat.card_congr e₄.toEquiv, hcard_A4]
  have hfac24 : (24 : ℕ).factorization 2 = 3 := by
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [h24, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hpre_q8 : ∀ D : Subgroup (alternatingGroup (Fin 4)), Nat.card D = 4 →
      Nonempty ((D.comap α) ≃* QuaternionGroup 2) := by
    intro D hD
    let H := D.comap α
    have hcardH : Nat.card H = 8 := by
      let φ : H →* D := α.subgroupComap D
      have hker_le : α.ker ≤ H := fun z hz ↦ by
        rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]; exact D.one_mem
      have hker_eq : φ.ker = α.ker.subgroupOf H := by
        ext ⟨q, hq⟩; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]; rfl
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
        Nat.card_congr
          (QuotientGroup.quotientKerEquivOfSurjective φ (α.subgroupComap_surjective D hα)).toEquiv,
        hD, hker_eq, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv, hcard]
    have h2grp : IsPGroup 2 H := IsPGroup.of_card (by rw [hcardH]; norm_num : Nat.card H = 2 ^ 3)
    obtain ⟨P₂, hHP⟩ := h2grp.exists_le_sylow
    have hcardP₂ : Nat.card P₂ = 8 := by
      have h := P₂.card_eq_multiplicity; rw [hcard_E, hfac24] at h; simpa using h
    have hEq : H = P₂.toSubgroup := Subgroup.eq_of_le_of_card_ge hHP (by rw [hcardH, hcardP₂])
    obtain ⟨eP⟩ := hq8 P₂
    exact ⟨(MulEquiv.subgroupCongr hEq).trans eP⟩
  let v_aux := ratPrimePlace q_aux hq_aux
  have h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
        (β_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* E),
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
        ∀ g, α (β_v g) = e₄ ((absoluteGaloisGroupMap τ g).restrictNormal K₄) := by
    intro v hv_ne
    let p := Rat.HeightOneSpectrum.natGenerator v
    have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
    have hv_eq : ratPrimePlace p hp = v :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v
    rw [← hv_eq]
    have hp_qaux : p ≠ q_aux := fun h ↦ hv_ne (by rw [← hv_eq]; simp [v_aux, h])
    by_cases hp2 : p = 2
    · exact exists_unramified_local_lift α hα K₄ e₄ hp (hp2 ▸ hK₄_unr2)
    · by_cases hp3 : p = 3
      · exact exists_unramified_local_lift α hα K₄ e₄ hp (hp3 ▸ hK₄_unr3)
      · by_cases hp1 : p = ℓ₁
        · exact exists_local_lift_at_ell_a4 α hα hcard hpre_q8 K₄ hfin_K₄ e₄ hp
            (hp1 ▸ hℓ₁_gt) (hp1 ▸ hℓ₁_mod) (hK₄_ell p (by simp [hp1]) hp)
        · by_cases hp2' : p = ℓ₂
          · exact exists_local_lift_at_ell_a4 α hα hcard hpre_q8 K₄ hfin_K₄ e₄ hp
              (hp2' ▸ hℓ₂_gt) (hp2' ▸ hℓ₂_mod) (hK₄_ell p (by simp [hp2']) hp)
          · rcases hK₄_other p hp hp2 hp3 hp1 hp2' hp_qaux with hunr | hdeg3
            · exact exists_unramified_local_lift α hα K₄ e₄ hp hunr
            · exact exists_local_lift_of_local_finrank_three α hα hcard K₄ e₄ hp hdeg3
  obtain ⟨L, hKL, hL_fin, hL_gal, eE, hL_real, hcompat, hL_unrB⟩ :=
    exists_totallyReal_galois_cover_of_local_lifts α hα hcard hcent hfrat B hB_prime hB_odd
      v_aux K₄ hK₄_real e₄ hK₄_unrB h_fin
  have := hL_fin; have := hL_gal
  have hfac2 : (Module.finrank ℚ L).factorization 2 = 3 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eE.toEquiv, hcard_E, hfac24]
  have hdouble : HasDoubleSylowPlace L 2 :=
    hasDoubleSylowPlace_two_of_primes L hℓ₁ hℓ₂ hℓ_ne hfac2 fun p hp_mem hp ↦ by
      dsimp only
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      intro wL _
      exact dvd_local_finrank_at_ell_a4 α hcard hpre_q8 hKL e₄ eE hcompat hp
        (fun w _ ↦ (hK₄_ell p hp_mem hp w).2) wL
  exact ⟨L, hKL, hL_fin, hL_gal, eE, hL_real, hcompat, hL_unrB, hdouble⟩

/-- Local lifting at `p > 3`, `p ≡ ε (mod 8)` for a central `C₂`-cover of `S₄` when `K₄` has local
ramification index `4` and local degree `8` at `p`. -/
private theorem exists_local_lift_at_ell_s4
    {Q : Type} [Group Q] [Finite Q]
    (α : Q →* Equiv.Perm (Fin 4)) {ε : ℕ}
    (hε : ∀ (D : Subgroup (Equiv.Perm (Fin 4))), Nat.card D = 8 →
      ∀ (x y : Equiv.Perm (Fin 4)), x ∈ D → y ∈ D →
        orderOf x = 4 → y ∉ Subgroup.zpowers x →
        ∀ p : ℕ, p % 8 = ε →
          ∃ x' y' : Q, α x' = x ∧ α y' = y ∧ y' * x' * y'⁻¹ = x' ^ p)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4))
    {p : ℕ} (hp : p.Prime) (hnot_dvd : ¬ p ∣ Module.finrank ℚ K₄) (hp8 : p % 8 = ε)
    (hram_deg : let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 4 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8) :
    ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ((ratPrimePlace p hp).adicCompletion ℚ))
      (β_v : AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ) →* Q),
      IsOpen (β_v.ker : Set (AbsoluteGaloisGroup ((ratPrimePlace p hp).adicCompletion ℚ))) ∧
      ∀ g, α (β_v g) = e₄ ((absoluteGaloisGroupMap τ g).restrictNormal K₄) := by
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  let v := ratPrimePlace p hp
  let K_v := v.adicCompletion ℚ
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨w, hw_over, τ, hπ_open, hcard_range, htame⟩ :=
    exists_local_embedding_tame_bridge K₄ e₄ hp (exists_heightOneSpectrum_liesOver v)
  let _ := hw_over
  obtain ⟨hcard_res, hwild, hgen⟩ := htame hnot_dvd
  obtain ⟨σ₀, hσ₀⟩ := exists_isArithFrobeniusLift K_v
  obtain ⟨τ₀, hτ₀⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K_v
  obtain ⟨hclos, hord_t, -⟩ := hgen hσ₀ τ₀ hτ₀
  obtain ⟨hram4, hdeg8⟩ := hram_deg w
  let π_v : AbsoluteGaloisGroup K_v →* Equiv.Perm (Fin 4) :=
    (e₄.toMonoidHom.comp (AlgEquiv.restrictNormalHom K₄)).comp
      (absoluteGaloisGroupMap τ).toMonoidHom
  set f := π_v (absoluteGaloisGroupRestrictEquiv K_v σ₀)
  set t := π_v (absoluteGaloisGroupRestrictEquiv K_v τ₀.1)
  have hD8 : Nat.card π_v.range = 8 := hcard_range.trans hdeg8
  have ht_ord : orderOf t = 4 := hord_t.trans hram4
  have hf_not_zpow : f ∉ Subgroup.zpowers t := by
    intro hf_in
    have hle : π_v.range ≤ Subgroup.zpowers t := by
      rw [← hclos, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_zpowers t
      · exact hf_in
    have hcard_le := Nat.le_of_dvd (by rw [Nat.card_zpowers, ht_ord]; norm_num)
      (Subgroup.card_dvd_of_le hle)
    rw [hD8, Nat.card_zpowers, ht_ord] at hcard_le
    omega
  obtain ⟨t', f', ht', hf', hrel⟩ :=
    hε π_v.range hD8 t f ⟨_, rfl⟩ ⟨_, rfl⟩ ht_ord hf_not_zpow p hp8
  rw [← hcard_res] at hrel
  obtain ⟨β_v, hβ_open, hβ_comp, -⟩ :=
    (exists_local_lift_of_tame_pair α π_v hπ_open hwild hσ₀ τ₀ hτ₀).mpr ⟨f', t', hf', ht', hrel⟩
  exact ⟨τ, β_v, hβ_open, fun g ↦ DFunLike.congr_fun hβ_comp g⟩

/-- Every subgroup of `Q` surjecting onto an order-`8` subgroup of `S₄` contains `α.ker` (since
`V₄ ≤ D_K` and `α⁻¹(V₄) ≃ Q₈`), hence has order `16`, so `2 ^ 4` divides `[L_{wL} : ℚ_p]`. -/
private theorem dvd_local_finrank_at_ell_s4
    {Q : Type} [Group Q]
    (α : Q →* Equiv.Perm (Fin 4)) (hcard : Nat.card α.ker = 2)
    (eQ8 : (TauCeti.symmetricGroupFourMatchingHom.ker.comap α) ≃* QuaternionGroup 2)
    (hcard_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24)
    (hV4_card : Nat.card TauCeti.symmetricGroupFourMatchingHom.ker = 4)
    (h24_fac2 : (24 : ℕ).factorization 2 = 3)
    {K₄ L : IntermediateField ℚ (SeparableClosure ℚ)}
    [IsGalois ℚ K₄] [IsGalois ℚ L]
    (hKL : K₄ ≤ L) (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4)) (eQ : (L ≃ₐ[ℚ] L) ≃* Q)
    (hcompat : ∀ σ : L ≃ₐ[ℚ] L,
      α (eQ σ) = e₄ ((IntermediateField.inclusion hKL).restrictNormalHom σ))
    {p : ℕ} (hp : p.Prime) [NumberField K₄] [NumberField L]
    (hdeg8 : ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
      Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8)
    (wL : HeightOneSpectrum (𝓞 L)) [wL.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal] :
    2 ^ 4 ∣ Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (wL.adicCompletion L) := by
  obtain ⟨wK, hwK, hDL_card, hDK_fin, hDL_map⟩ :=
    exists_under_and_stabilizer_map_eq α hKL e₄ eQ hcompat hp wL
  let _ := hwK
  let D_L : Subgroup Q := (MulAction.stabilizer (L ≃ₐ[ℚ] L) wL.asIdeal).map eQ.toMonoidHom
  let D_K : Subgroup (Equiv.Perm (Fin 4)) :=
    (MulAction.stabilizer (K₄ ≃ₐ[ℚ] K₄) wK.asIdeal).map e₄.toMonoidHom
  have hDK_card : Nat.card D_K = 8 := hDK_fin.trans (hdeg8 wK)
  have hV4_le_DK : TauCeti.symmetricGroupFourMatchingHom.ker ≤ D_K := by
    have hDK_2 : IsPGroup 2 D_K :=
      IsPGroup.of_card (by rw [hDK_card]; norm_num : Nat.card D_K = 2 ^ 3)
    obtain ⟨P₂, hP₂⟩ := hDK_2.exists_le_sylow
    have hP₂_card : Nat.card P₂ = 8 := by
      have h := P₂.card_eq_multiplicity; rw [hcard_S4, h24_fac2] at h; simpa using h
    have hEq : D_K = P₂.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hP₂ (by rw [hDK_card, hP₂_card])
    rw [hEq]
    exact (IsPGroup.of_card (by rw [hV4_card]; norm_num :
      Nat.card TauCeti.symmetricGroupFourMatchingHom.ker = 2 ^ 2)).le_sylow_of_normal P₂
  have hV4_ne_bot : TauCeti.symmetricGroupFourMatchingHom.ker ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hV4_card; omega
  obtain ⟨y, hyV4, hy1⟩ :=
    (Subgroup.bot_or_exists_ne_one TauCeti.symmetricGroupFourMatchingHom.ker).resolve_left
      hV4_ne_bot
  have hy_map : y ∈ D_L.map α := by rw [hDL_map]; exact hV4_le_DK hyV4
  obtain ⟨x, hxDL, hαx⟩ := Subgroup.mem_map.mp hy_map
  have hx_q8 : x ∈ TauCeti.symmetricGroupFourMatchingHom.ker.comap α := by
    rw [Subgroup.mem_comap, hαx]; exact hyV4
  have hker_le : α.ker ≤ TauCeti.symmetricGroupFourMatchingHom.ker.comap α := fun z hz ↦ by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hz]; exact Subgroup.one_mem _
  have hcard16 : Nat.card D_L = 16 := by
    rw [card_eq_two_mul_map_of_mem_q8 α hcard hker_le eQ8 ⟨x, hxDL, hx_q8, hαx.symm ▸ hy1⟩,
      hDL_map, hDK_card]
  rw [← hDL_card, hcard16]
  norm_num

/-- **Global central `C₂`-cover realization over `S₄`.**
Let `α : Q →* Equiv.Perm (Fin 4)` be a surjective central Frattini `C₂`-cover with
`α⁻¹(V₄) ≃* QuaternionGroup 2`, and let `ε` satisfy the dihedral lifting property of
`exists_epsilon_of_central_two_cover_perm_fin_four`. Given a totally real `S₄`-extension `K₄ / ℚ`
unramified at `2`, `3`, and a finite set `B` of odd primes, having `ramificationIdx = 3` at all
ramified primes outside `{ℓ₁, ℓ₂, q_aux}`, and having `e = 4`, local degree `8` at two distinct
primes `ℓ₁, ℓ₂` congruent to `ε (mod 8)`, there exists a totally real Galois extension `L / ℚ`
extending `K₄` with `(L ≃ₐ[ℚ] L) ≃* Q` compatible with `α`, unramified at `B`, and satisfying
`HasDoubleSylowPlace L 2`. -/
theorem exists_central_two_cover_over_s4
    {Q : Type} [Group Q] [Finite Q]
    (α : Q →* Equiv.Perm (Fin 4))
    (hα : Function.Surjective α)
    (hcard : Nat.card α.ker = 2)
    (hcent : α.ker ≤ Subgroup.center Q)
    (hfrat : ∀ H : Subgroup Q, H.map α = ⊤ → H = ⊤)
    (hq8 : Nonempty ((TauCeti.symmetricGroupFourMatchingHom.ker.comap α) ≃* QuaternionGroup 2))
    (ε : ℕ)
    (hε : ∀ (D : Subgroup (Equiv.Perm (Fin 4))), Nat.card D = 8 →
      ∀ (x y : Equiv.Perm (Fin 4)), x ∈ D → y ∈ D →
        orderOf x = 4 → y ∉ Subgroup.zpowers x →
        ∀ p : ℕ, p % 8 = ε →
          ∃ x' y' : Q, α x' = x ∧ α y' = y ∧ y' * x' * y'⁻¹ = x' ^ p)
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (ℓ₁ ℓ₂ q_aux : ℕ)
    (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (hℓ₁_mod : ℓ₁ % 8 = ε) (hℓ₂_mod : ℓ₂ % 8 = ε)
    (hq_aux : q_aux.Prime)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hK₄_real : IsTotallyReal K₄)
    (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4))
    (hK₄_unr2 : IsUnramifiedAtPrime K₄ 2)
    (hK₄_unr3 : IsUnramifiedAtPrime K₄ 3)
    (hK₄_unrB : ∀ p ∈ B, IsUnramifiedAtPrime K₄ p)
    (hK₄_other : ∀ (p : ℕ) (hp : p.Prime),
      p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
        IsUnramifiedAtPrime K₄ p ∨
        (let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
         ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
           w.asIdeal.ramificationIdx ℤ = 3))
    (hK₄_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 4 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K₄ ≤ L)
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L) (eQ : (L ≃ₐ[ℚ] L) ≃* Q),
      IsTotallyReal L ∧
      (∀ σ : L ≃ₐ[ℚ] L, α (eQ σ) = e₄ ((IntermediateField.inclusion hKL).restrictNormalHom σ)) ∧
      (∀ p ∈ B, IsUnramifiedAtPrime L p) ∧
      HasDoubleSylowPlace L 2 := by
  obtain ⟨eQ8⟩ := hq8
  have hcard_S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm]; norm_num
  have hcard_Q : Nat.card Q = 48 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup α.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv, hcard_S4, hcard]
  have hfin_K₄ : Module.finrank ℚ K₄ = 24 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K₄, Nat.card_congr e₄.toEquiv, hcard_S4]
  have hnot_dvd_24 : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ≠ 3 → ¬ p ∣ Module.finrank ℚ K₄ := by
    intro p hp hp2 hp3 hdvd
    rw [hfin_K₄] at hdvd
    have hfac : p ∣ 2 ∨ p ∣ 3 := by
      have : p ∣ 2 * 2 * 2 * 3 := hdvd
      rcases hp.dvd_mul.mp this with h1 | h3
      · rcases hp.dvd_mul.mp h1 with h2 | h2
        · rcases hp.dvd_mul.mp h2 with h4 | h4 <;> exact Or.inl h4
        · exact Or.inl h2
      · exact Or.inr h3
    rcases hfac with h2 | h3
    · exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h2).symm
    · exact hp3 ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp h3).symm
  let v_aux := ratPrimePlace q_aux hq_aux
  have h_fin : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ≠ v_aux →
      ∃ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
        (β_v : AbsoluteGaloisGroup (v.adicCompletion ℚ) →* Q),
        IsOpen (β_v.ker : Set (AbsoluteGaloisGroup (v.adicCompletion ℚ))) ∧
        ∀ g, α (β_v g) = e₄ ((absoluteGaloisGroupMap τ g).restrictNormal K₄) := by
    intro v hv_ne
    let p := Rat.HeightOneSpectrum.natGenerator v
    have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
    have hv_eq : ratPrimePlace p hp = v :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply v
    rw [← hv_eq]
    have hp_qaux : p ≠ q_aux := fun h ↦ hv_ne (by rw [← hv_eq]; simp [v_aux, h])
    by_cases hp2 : p = 2
    · exact exists_unramified_local_lift α hα K₄ e₄ hp (hp2 ▸ hK₄_unr2)
    · by_cases hp3 : p = 3
      · exact exists_unramified_local_lift α hα K₄ e₄ hp (hp3 ▸ hK₄_unr3)
      · by_cases hp1 : p = ℓ₁
        · exact exists_local_lift_at_ell_s4 α hε K₄ e₄ hp
            (hnot_dvd_24 hp hp2 hp3) (hp1 ▸ hℓ₁_mod) (hK₄_ell p (by simp [hp1]) hp)
        · by_cases hp2' : p = ℓ₂
          · exact exists_local_lift_at_ell_s4 α hε K₄ e₄ hp
              (hnot_dvd_24 hp hp2 hp3) (hp2' ▸ hℓ₂_mod) (hK₄_ell p (by simp [hp2']) hp)
          · rcases hK₄_other p hp hp2 hp3 hp1 hp2' hp_qaux with hunr | hram3
            · exact exists_unramified_local_lift α hα K₄ e₄ hp hunr
            · exact exists_local_lift_of_ramificationIdx_three α hα hcent hcard K₄ e₄ hp
                (hnot_dvd_24 hp hp2 hp3) hram3
  obtain ⟨L, hKL, hL_fin, hL_gal, eQ, hL_real, hcompat, hL_unrB⟩ :=
    exists_totallyReal_galois_cover_of_local_lifts α hα hcard hcent hfrat B hB_prime hB_odd
      v_aux K₄ hK₄_real e₄ hK₄_unrB h_fin
  have := hL_fin; have := hL_gal
  have hfac2 : (Module.finrank ℚ L).factorization 2 = 4 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eQ.toEquiv, hcard_Q]
    have h48 : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
    rw [h48, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hV4_card : Nat.card TauCeti.symmetricGroupFourMatchingHom.ker = 4 := by
    have hmul := Subgroup.card_mul_index TauCeti.symmetricGroupFourMatchingHom.ker
    rw [Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr TauCeti.symmetricGroupFourMatchingHom_surjective,
      Subgroup.card_top, hcard_S4] at hmul
    have hS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm]; norm_num
    rw [hS3] at hmul; omega
  have h24_fac2 : (24 : ℕ).factorization 2 = 3 := by
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [h24, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hdouble : HasDoubleSylowPlace L 2 :=
    hasDoubleSylowPlace_two_of_primes L hℓ₁ hℓ₂ hℓ_ne hfac2 fun p hp_mem hp ↦ by
      dsimp only
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
      intro wL _
      exact dvd_local_finrank_at_ell_s4 α hcard eQ8 hcard_S4 hV4_card h24_fac2 hKL e₄ eQ hcompat hp
        (fun w _ ↦ (hK₄_ell p hp_mem hp w).2) wL
  exact ⟨L, hKL, hL_fin, hL_gal, eQ, hL_real, hcompat, hL_unrB, hdouble⟩

end TauCeti.Algebra.SchacherSonnProof
