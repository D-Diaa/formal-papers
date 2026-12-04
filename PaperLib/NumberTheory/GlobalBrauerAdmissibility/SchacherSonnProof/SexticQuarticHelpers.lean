module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.QuarticKummerHelpers

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Group Alignment and Local Dihedral Helpers for $S_3 \to S_4$ Kummer Realization

This module provides the group-theoretic $S_3 \to S_4$ alignment lemmas, the cubic fixed-field
prime-decomposition lemmas over $F_3 = K_6^{\langle \tau_0 \rangle}$, and the local nonsquare
residue and dihedral degree-$8$ ($e = 4, f = 2$) verification lemmas used by
`SexticQuarticKummer.exists_quartic_kummer_over_s3` in J. Sonn's proof of rational Brauer
admissibility (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983),
411–419).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.s3CyclePerm`
- `TauCeti.Algebra.SchacherSonnProof.s3SwapPerm`
- `TauCeti.Algebra.SchacherSonnProof.s3_perm_relations`
- `TauCeti.Algebra.SchacherSonnProof.s3_perm_six_elts`
- `TauCeti.Algebra.SchacherSonnProof.s3_kummer_align_s4`
- `TauCeti.Algebra.SchacherSonnProof.s3_f3_subfield_setup`
- `TauCeti.Algebra.SchacherSonnProof.s3_prime_f3_decomposition`
- `TauCeti.Algebra.SchacherSonnProof.s3_intValuation_prod_primes_single`
- `TauCeti.Algebra.SchacherSonnProof.s3_biquadratic_local_d8_from_f3_val`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdicCompletionExtension Pointwise ValuativeRel nonZeroDivisors

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Finite-Group Helpers for `S₃` and `S₄` Alignment -/

/-- Canonical `3`-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def s3CyclePerm : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm

/-- Canonical transposition `(1 2)` in `Equiv.Perm (Fin 3)`. -/
def s3SwapPerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Defining dihedral presentation relations for `s3CyclePerm` and `s3SwapPerm` in `S₃`. -/
theorem s3_perm_relations :
    s3CyclePerm ^ 3 = 1 ∧ s3CyclePerm ≠ 1 ∧ s3CyclePerm ^ 2 ≠ 1 ∧
      s3SwapPerm ^ 2 = 1 ∧ s3SwapPerm ≠ 1 ∧
      s3SwapPerm * s3CyclePerm = s3CyclePerm ^ 2 * s3SwapPerm ∧
      s3SwapPerm * s3CyclePerm ^ 2 = s3CyclePerm * s3SwapPerm ∧
      s3CyclePerm ≠ s3SwapPerm ∧ s3CyclePerm ^ 2 ≠ s3SwapPerm :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

/-- Every permutation in `Equiv.Perm (Fin 3)` belongs to `{1, σ, σ², τ₀, στ₀, σ²τ₀}`. -/
theorem s3_perm_six_elts (x : Equiv.Perm (Fin 3)) :
    x = 1 ∨ x = s3CyclePerm ∨ x = s3CyclePerm ^ 2 ∨
      x = s3SwapPerm ∨ x = s3CyclePerm * s3SwapPerm ∨ x = s3CyclePerm ^ 2 * s3SwapPerm := by
  revert x; decide

private lemma s3_perm_involution_conj (x : Equiv.Perm (Fin 3)) (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    ∃ g : Equiv.Perm (Fin 3), g * x * g⁻¹ = s3SwapPerm := by
  have hfin : ∀ y : Equiv.Perm (Fin 3), y ^ 2 = 1 → y ≠ 1 →
      ∃ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))), g * y * g⁻¹ = s3SwapPerm := by decide
  obtain ⟨g, -, hg⟩ := hfin x hx2 hx1; exact ⟨g, hg⟩

private lemma s3_perm_normal_contains_cycle (x : Equiv.Perm (Fin 3)) (hx1 : x ≠ 1) :
    ∃ a b : Equiv.Perm (Fin 3),
      (a * x * a⁻¹) * (b * x * b⁻¹) = s3CyclePerm ∨ a * x * a⁻¹ = s3CyclePerm := by
  have hfin : ∀ y : Equiv.Perm (Fin 3), y ≠ 1 →
      ∃ a ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      ∃ b ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
        (a * y * a⁻¹) * (b * y * b⁻¹) = s3CyclePerm ∨ a * y * a⁻¹ = s3CyclePerm := by decide
  obtain ⟨a, -, b, -, hab⟩ := hfin x hx1; exact ⟨a, b, hab⟩

private lemma s3_biquadratic_not_comm_of_restrict_eq
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    (a₀ a₁ : K₆) (ha₀ : a₀ ≠ 0) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (a₀ : SeparableClosure ℚ)) (hr₁ : r₁ ^ 2 = (a₁ : SeparableClosure ℚ))
    (σ : K₆ ≃ₐ[ℚ] K₆) (hσ_0 : σ a₀ = a₁)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hK₆K₄ : K₆ ≤ K₄) (hK₄_eq : K₄ = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁)
    (hK₆K₄_deg : let _ : _root_.Algebra K₆ K₄ := (IntermediateField.inclusion hK₆K₄).toAlgebra
      Module.finrank K₆ K₄ = 4)
    {g₀ : K₄ ≃ₐ[ℚ] K₄} (hg₀ : (IntermediateField.inclusion hK₆K₄).restrictNormalHom g₀ = σ) :
    ∃ n ∈ (IntermediateField.inclusion hK₆K₄).restrictNormalHom.ker, g₀⁻¹ * n * g₀ ≠ n := by
  let r₀_L : K₄ := ⟨r₀, (hK₄_eq ▸ (le_sup_left : quarticQuadExt K₆ r₀ ≤ _))
    (IntermediateField.mem_adjoin_simple_self K₆ r₀)⟩
  let r₁_L : K₄ := ⟨r₁, (hK₄_eq ▸ (le_sup_right : quarticQuadExt K₆ r₁ ≤ _))
    (IntermediateField.mem_adjoin_simple_self K₆ r₁)⟩
  obtain ⟨n₀, hn₀_res, hn₀_r₀, hn₀_r₁⟩ :=
    quarticBiquadraticKerInvolution K₆ a₀ a₁ hr₀ hr₁ K₄ hK₄_eq hK₆K₄ hK₆K₄_deg r₀_L r₁_L rfl rfl
  have hg₀_r₀ : g₀ r₀_L = r₁_L ∨ g₀ r₀_L = -r₁_L := by
    have hsq : (g₀ r₀_L) ^ 2 = r₁_L ^ 2 := by
      rw [← map_pow, show r₀_L ^ 2 = IntermediateField.inclusion hK₆K₄ a₀ from Subtype.ext hr₀,
        show r₁_L ^ 2 = IntermediateField.inclusion hK₆K₄ a₁ from Subtype.ext hr₁]
      have hcomm := congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ φ a₀) hg₀
      have hcomm2 := AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hK₆K₄) g₀ a₀
      rw [← hcomm2, hcomm, hσ_0]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  refine ⟨n₀, MonoidHom.mem_ker.mpr hn₀_res, fun hcomm ↦ ?_⟩
  have hval := AlgEquiv.ext_iff.mp hcomm r₀_L
  change g₀⁻¹ (n₀ (g₀ r₀_L)) = n₀ r₀_L at hval
  rw [hn₀_r₀] at hval
  have hneg_r₀ : g₀⁻¹ (n₀ (g₀ r₀_L)) = -r₀_L := by
    rcases hg₀_r₀ with h | h
    · rw [h, hn₀_r₁, map_neg, ← h]; exact neg_inj.mpr (g₀.symm_apply_apply r₀_L)
    · rw [h, map_neg, hn₀_r₁, neg_neg, ← neg_eq_iff_eq_neg.mpr h, map_neg]
      exact neg_inj.mpr (g₀.symm_apply_apply r₀_L)
  rw [hneg_r₀] at hval
  have hr₀_zero : r₀_L = 0 :=
    (mul_eq_zero.mp (show (2 : K₄) * r₀_L = 0 by linear_combination -hval)).resolve_left
      (by norm_num)
  exact ha₀ (Subtype.ext (by
    rw [← hr₀, show r₀ = 0 from congrArg Subtype.val hr₀_zero, zero_pow (by decide)]; rfl))

/-- **Identification of `Gal(K₄/ℚ)` with `S₄` compatible with `symmetricGroupFourMatchingHom`**:
given a Galois `S₃`-extension `K₆ / ℚ` and a Galois biquadratic extension `K₄ = K₆(√a₀, √a₁)` of
relative degree `4` over `K₆` in which the `3`-cycle sends `a₀ ↦ a₁`, `Gal(K₄/ℚ)` admits an
isomorphism `e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4)` intertwining restriction to `K₆` with
`TauCeti.symmetricGroupFourMatchingHom`. -/
theorem s3_kummer_align_s4
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    (a₀ a₁ : K₆) (ha₀ : a₀ ≠ 0) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = (a₀ : SeparableClosure ℚ)) (hr₁ : r₁ ^ 2 = (a₁ : SeparableClosure ℚ))
    (hσ_0 : (e₆.symm s3CyclePerm) a₀ = a₁)
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄]
    (hK₆K₄ : K₆ ≤ K₄) (hK₄_eq : K₄ = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁)
    (hK₆K₄_deg : let _ : _root_.Algebra K₆ K₄ := (IntermediateField.inclusion hK₆K₄).toAlgebra
      Module.finrank K₆ K₄ = 4) :
    ∃ e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4),
      ∀ g : K₄ ≃ₐ[ℚ] K₄,
        TauCeti.symmetricGroupFourMatchingHom (e₄ g) =
          e₆ ((IntermediateField.inclusion hK₆K₄).restrictNormalHom g) := by
  let _ : _root_.Algebra K₆ K₄ := (IntermediateField.inclusion hK₆K₄).toAlgebra
  have hGalK₆_card : Nat.card (K₆ ≃ₐ[ℚ] K₆) = 6 := by
    rw [Nat.card_congr e₆.toEquiv, Nat.card_perm]; norm_num
  have hK₄_deg : Module.finrank ℚ K₄ = 24 := by
    have _ : IsScalarTower ℚ K₆ K₄ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Module.Free K₆ K₄ := Module.Free.of_divisionRing K₆ K₄
    have _ : Module.Finite K₆ K₄ := FiniteDimensional.right ℚ K₆ K₄
    rw [← @Module.finrank_mul_finrank ℚ K₆ K₄ _ _ _ _ _ _ _ _ _,
      (IsGalois.card_aut_eq_finrank ℚ K₆).symm.trans hGalK₆_card, hK₆K₄_deg]
  have hK₄_card : Nat.card (K₄ ≃ₐ[ℚ] K₄) = 24 := (IsGalois.card_aut_eq_finrank ℚ K₄).trans hK₄_deg
  let res₆ : (K₄ ≃ₐ[ℚ] K₄) →* (K₆ ≃ₐ[ℚ] K₆) := (IntermediateField.inclusion hK₆K₄).restrictNormalHom
  have hres₆_surj : Function.Surjective res₆ :=
    AlgHom.restrictNormalHom_surjective (IntermediateField.inclusion hK₆K₄)
  let N₄ : Subgroup (K₄ ≃ₐ[ℚ] K₄) := res₆.ker
  have _ : N₄.Normal := res₆.normal_ker
  have hN₄_card : Nat.card N₄ = 4 := by
    have hidx : N₄.index = 6 := by
      have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective res₆ hres₆_surj).toEquiv
      rw [← Subgroup.index_eq_card] at h1; exact h1.trans hGalK₆_card
    have hm := N₄.card_mul_index; rw [hidx, hK₄_card] at hm; omega
  have hN₄_ab : IsMulCommutative N₄ :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hN₄_card]; decide)
  have hcent : Subgroup.centralizer (N₄ : Set (K₄ ≃ₐ[ℚ] K₄)) = N₄ := by
    apply le_antisymm
    · intro g hg; by_contra hgN
      let φ : (K₄ ≃ₐ[ℚ] K₄) →* Equiv.Perm (Fin 3) := e₆.toMonoidHom.comp res₆
      have hφ_surj : Function.Surjective φ := e₆.surjective.comp hres₆_surj
      have hφg_ne1 : φ g ≠ 1 := fun h1 ↦ hgN (MonoidHom.mem_ker.mpr
        (e₆.injective (h1.trans (map_one e₆).symm)))
      have hC_norm : ∀ (c h : K₄ ≃ₐ[ℚ] K₄),
          c ∈ Subgroup.centralizer (N₄ : Set (K₄ ≃ₐ[ℚ] K₄)) →
          h * c * h⁻¹ ∈ Subgroup.centralizer (N₄ : Set (K₄ ≃ₐ[ℚ] K₄)) := fun c h hc n hn ↦ by
        have hnh : h⁻¹ * n * h ∈ N₄ := by simpa using ‹N₄.Normal›.conj_mem n hn h⁻¹
        have hcomm := hc (h⁻¹ * n * h) hnh
        calc n * (h * c * h⁻¹) = h * ((h⁻¹ * n * h) * c) * h⁻¹ := by group
          _ = h * (c * (h⁻¹ * n * h)) * h⁻¹ := by rw [hcomm]
          _ = (h * c * h⁻¹) * n := by group
      obtain ⟨a, b, hab⟩ := s3_perm_normal_contains_cycle (φ g) hφg_ne1
      obtain ⟨ga, hga⟩ := hφ_surj a; obtain ⟨gb, hgb⟩ := hφ_surj b
      have hex_lift : ∃ gσ ∈ Subgroup.centralizer (N₄ : Set (K₄ ≃ₐ[ℚ] K₄)),
          res₆ gσ = e₆.symm s3CyclePerm := by
        rcases hab with hprod | hsingle
        · refine ⟨(ga * g * ga⁻¹) * (gb * g * gb⁻¹),
            Subgroup.mul_mem _ (hC_norm g ga hg) (hC_norm g gb hg), e₆.injective ?_⟩
          change φ ((ga * g * ga⁻¹) * (gb * g * gb⁻¹)) = e₆ (e₆.symm s3CyclePerm)
          rw [e₆.apply_symm_apply, map_mul, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
            hga, hgb, hprod]
        · refine ⟨ga * g * ga⁻¹, hC_norm g ga hg, e₆.injective ?_⟩
          change φ (ga * g * ga⁻¹) = e₆ (e₆.symm s3CyclePerm)
          rw [e₆.apply_symm_apply, map_mul, map_mul, map_inv, hga, hsingle]
      obtain ⟨gσ, hgσ_C, hgσ_res⟩ := hex_lift
      obtain ⟨n, hnN, hne⟩ := s3_biquadratic_not_comm_of_restrict_eq K₆ a₀ a₁ ha₀ hr₀ hr₁
        (e₆.symm s3CyclePerm) hσ_0 K₄ hK₆K₄ hK₄_eq hK₆K₄_deg hgσ_res
      have hcomm := hgσ_C n hnN
      exact hne (by calc gσ⁻¹ * n * gσ = gσ⁻¹ * (n * gσ) := by group
        _ = gσ⁻¹ * (gσ * n) := by rw [hcomm]
        _ = n := by group)
    · intro a ha b hb
      exact (congrArg Subtype.val (hN₄_ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)).symm
  obtain ⟨e₄₀⟩ := mulEquiv_perm_finFour_of_card_twentyFour hK₄_card N₄ hN₄_card hcent
  have _ : (N₄.map e₄₀.toMonoidHom).Normal :=
    Subgroup.Normal.map ‹N₄.Normal› e₄₀.toMonoidHom e₄₀.surjective
  have hker_map : N₄.map e₄₀.toMonoidHom = TauCeti.symmetricGroupFourMatchingHom.ker :=
    quarticPermFinFourUniqueNormalCardFour _
      (by rw [Subgroup.card_map_of_injective e₄₀.injective, hN₄_card])
  exact quarticAlignPermFinFourEquiv e₄₀ res₆ hres₆_surj e₆ hker_map

/-! ### 2. Cubic Fixed Field `F₃` and Prime Structure above `ℓ₁, ℓ₂` -/

private lemma zpowers_involution_cases {G : Type*} [Group G] (τ : G) (hτ : τ ^ 2 = 1)
    {g : G} (hg : g ∈ Subgroup.zpowers τ) : g = 1 ∨ g = τ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hk : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hpow : τ ^ k = τ ^ (k % 2) := by
    calc τ ^ k = τ ^ (2 * (k / 2) + k % 2) := by rw [← hk]
      _ = (τ ^ (2 : ℤ)) ^ (k / 2) * τ ^ (k % 2) := by rw [zpow_add, zpow_mul]
      _ = (τ ^ (2 : ℕ)) ^ (k / 2) * τ ^ (k % 2) := by rw [zpow_ofNat]
      _ = τ ^ (k % 2) := by rw [hτ, one_zpow, one_mul]
  rw [hpow]
  rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h0 | h1
  · left; rw [h0, zpow_zero]
  · right; rw [h1, zpow_one]

/-- Construction of the cubic fixed field `F₃ = K₆^⟨τ₀⟩` inside `SeparableClosure ℚ` together with
integral invariance/descent and `Gal(K₆/F₃)` enumeration. -/
theorem s3_f3_subfield_setup
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆]
    [NumberField K₆] (τ₀ : K₆ ≃ₐ[ℚ] K₆) (hτ₀_sq : τ₀ ^ 2 = 1) :
    ∃ (F₃ : IntermediateField ℚ (SeparableClosure ℚ)) (hF₃K₆ : F₃ ≤ K₆)
      (hfinF₃ : FiniteDimensional ℚ F₃),
      let _ : NumberField F₃ := @NumberField.of_module_finite ℚ F₃ _ _ _ _ hfinF₃
      let _ : _root_.Algebra F₃ K₆ := (IntermediateField.inclusion hF₃K₆).toAlgebra
      (∀ x : F₃, τ₀ (algebraMap F₃ K₆ x) = algebraMap F₃ K₆ x) ∧
      (∀ x : 𝓞 F₃, τ₀ • algebraMap (𝓞 F₃) (𝓞 K₆) x = algebraMap (𝓞 F₃) (𝓞 K₆) x) ∧
      (∀ s : 𝓞 K₆, τ₀ • s = s → ∃ s₀ : 𝓞 F₃, algebraMap (𝓞 F₃) (𝓞 K₆) s₀ = s) ∧
      (∀ g : K₆ ≃ₐ[F₃] K₆, g.restrictScalars ℚ = 1 ∨ g.restrictScalars ℚ = τ₀) := by
  let H := Subgroup.zpowers τ₀
  let F₃_sub : IntermediateField ℚ K₆ := IntermediateField.fixedField H
  let F₃ : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.lift F₃_sub
  let hF₃K₆ : F₃ ≤ K₆ := IntermediateField.lift_le F₃_sub
  let eqF₃ : F₃_sub ≃ₐ[ℚ] F₃ := IntermediateField.liftAlgEquiv F₃_sub
  have hfinF₃ : FiniteDimensional ℚ F₃ := eqF₃.toLinearEquiv.finiteDimensional
  let _ : NumberField F₃ := NumberField.of_module_finite ℚ F₃
  let _ : _root_.Algebra F₃ K₆ := (IntermediateField.inclusion hF₃K₆).toAlgebra
  have _ : IsScalarTower ℚ F₃ K₆ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hinc_eq : ∀ x : F₃, algebraMap F₃ K₆ x = F₃_sub.val (eqF₃.symm x) := fun x ↦ by
    apply Subtype.ext
    change (x : SeparableClosure ℚ) = ((eqF₃.symm x : F₃_sub) : SeparableClosure ℚ)
    exact (congrArg Subtype.val (eqF₃.apply_symm_apply x)).symm
  have hF₃_fix : ∀ x : F₃, τ₀ (algebraMap F₃ K₆ x) = algebraMap F₃ K₆ x := fun x ↦ by
    rw [hinc_eq x]; exact (eqF₃.symm x).2 ⟨τ₀, Subgroup.mem_zpowers τ₀⟩
  refine ⟨F₃, hF₃K₆, hfinF₃, hF₃_fix,
    fun x ↦ NumberField.RingOfIntegers.ext (hF₃_fix (x : F₃)), ?_, ?_⟩
  · intro s hs
    have hs_mem : (s : K₆) ∈ F₃_sub := fun ⟨g, hg⟩ ↦ by
      rcases zpowers_involution_cases τ₀ hτ₀_sq hg with rfl | rfl
      · rfl
      · exact congrArg Subtype.val hs
    let s₀_f : F₃ := eqF₃ ⟨(s : K₆), hs_mem⟩
    have hs₀_eq : algebraMap F₃ K₆ s₀_f = (s : K₆) := by
      rw [hinc_eq s₀_f, eqF₃.symm_apply_apply]; rfl
    have hs₀_int : IsIntegral ℤ s₀_f := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F₃ K₆) (algebraMap F₃ K₆).injective]
      change IsIntegral ℤ (algebraMap F₃ K₆ s₀_f)
      rw [hs₀_eq]; exact NumberField.RingOfIntegers.isIntegral_coe s
    exact ⟨⟨s₀_f, hs₀_int⟩, NumberField.RingOfIntegers.ext hs₀_eq⟩
  · intro g
    have hg_fix : g.restrictScalars ℚ ∈ F₃_sub.fixingSubgroup := fun ⟨y, hy⟩ ↦ by
      have hy' := g.commutes (eqF₃ ⟨y, hy⟩)
      have heq : algebraMap F₃ K₆ (eqF₃ ⟨y, hy⟩) = y := by rw [hinc_eq, eqF₃.symm_apply_apply]; rfl
      change g y = y; rwa [← heq]
    rw [IntermediateField.fixingSubgroup_fixedField H] at hg_fix
    exact zpowers_involution_cases τ₀ hτ₀_sq hg_fix

private lemma s3_f3_ramification_above_prime
    {F₃ K₆ : Type*} [Field F₃] [NumberField F₃] [Field K₆] [NumberField K₆]
    [_root_.Algebra ℚ F₃] [_root_.Algebra ℚ K₆] [IsGalois ℚ K₆]
    [_root_.Algebra F₃ K₆] [IsScalarTower ℚ F₃ K₆] [IsScalarTower ℤ (𝓞 F₃) (𝓞 K₆)]
    (τ₀ : K₆ ≃ₐ[ℚ] K₆) (hτ₀_sq : τ₀ ^ 2 = 1) (hτ₀_ne1 : τ₀ ≠ 1)
    (hF₃_fix : ∀ x : F₃, τ₀ (algebraMap F₃ K₆ x) = algebraMap F₃ K₆ x)
    (hgal_F₃_elts : ∀ g : K₆ ≃ₐ[F₃] K₆, g.restrictScalars ℚ = 1 ∨ g.restrictScalars ℚ = τ₀)
    {p : ℕ} (𝔭 w₁ w₂ : HeightOneSpectrum (𝓞 K₆))
    (h𝔭_over : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hw₁_over : w₁.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hw₂_over : w₂.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hf𝔭 : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hfw₁ : w₁.asIdeal.inertiaDeg ℤ = 1) (hfw₂ : w₂.asIdeal.inertiaDeg ℤ = 1)
    (hτ₀_𝔭 : τ₀ • 𝔭.asIdeal = 𝔭.asIdeal)
    (hne₁ : w₁ ≠ 𝔭) (hne₁₂ : w₁ ≠ w₂)
    (hswap₁₂ : τ₀ • w₁.asIdeal = w₂.asIdeal) (hswap₂₁ : τ₀ • w₂.asIdeal = w₁.asIdeal) :
    𝔭.under (𝓞 F₃) ≠ w₁.under (𝓞 F₃) ∧
      w₂.under (𝓞 F₃) = w₁.under (𝓞 F₃) ∧
      𝔭.asIdeal.ramificationIdx (𝓞 F₃) = 2 ∧
      w₁.asIdeal.ramificationIdx (𝓞 F₃) = 1 ∧
      w₂.asIdeal.ramificationIdx (𝓞 F₃) = 1 := by
  classical
  have hτ₀_fix_int : ∀ x : 𝓞 F₃,
      τ₀ • algebraMap (𝓞 F₃) (𝓞 K₆) x = algebraMap (𝓞 F₃) (𝓞 K₆) x := fun x ↦
    NumberField.RingOfIntegers.ext (hF₃_fix (x : F₃))
  have hunder_eq : w₂.under (𝓞 F₃) = w₁.under (𝓞 F₃) := by
    apply HeightOneSpectrum.ext
    change (w₂.asIdeal).under (𝓞 F₃) = (w₁.asIdeal).under (𝓞 F₃)
    rw [← hswap₁₂]; ext x
    rw [Ideal.mem_under, Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      show τ₀⁻¹ = τ₀ from inv_eq_of_mul_eq_one_right (by simpa [sq] using hτ₀_sq), hτ₀_fix_int x]
  have hsmul_eq : ∀ (h : K₆ ≃ₐ[F₃] K₆) (I : Ideal (𝓞 K₆)), h • I = h.restrictScalars ℚ • I := by
    intro h I; ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl
  have _ : IsGalois F₃ K₆ := IsGalois.tower_top_of_isGalois ℚ F₃ K₆
  have hunder_ne : 𝔭.under (𝓞 F₃) ≠ w₁.under (𝓞 F₃) := by
    intro heq; let 𝔓 := 𝔭.under (𝓞 F₃)
    have _ : 𝔭.asIdeal.LiesOver 𝔓.asIdeal := ⟨rfl⟩
    have _ : w₁.asIdeal.LiesOver 𝔓.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal heq⟩
    obtain ⟨h, hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup 𝔓.asIdeal 𝔭.asIdeal
      w₁.asIdeal (K₆ ≃ₐ[F₃] K₆)
    rw [hsmul_eq] at hh
    rcases hgal_F₃_elts h with hr1 | hr2
    · rw [hr1, one_smul] at hh; exact hne₁ (HeightOneSpectrum.ext hh.symm)
    · rw [hr2, hτ₀_𝔭] at hh; exact hne₁ (HeightOneSpectrum.ext hh.symm)
  have hcard_galF₃ : Nat.card (K₆ ≃ₐ[F₃] K₆) = 2 := by
    let tF : K₆ ≃ₐ[F₃] K₆ := { τ₀ with commutes' := hF₃_fix }
    have htF_ne1 : tF ≠ 1 := fun h ↦ hτ₀_ne1 (by
      have hres : tF.restrictScalars ℚ = (1 : K₆ ≃ₐ[F₃] K₆).restrictScalars ℚ := by rw [h]
      exact hres)
    have _ : Fintype (K₆ ≃ₐ[F₃] K₆) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have huniv : (Finset.univ : Finset (K₆ ≃ₐ[F₃] K₆)) = {1, tF} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hgal_F₃_elts x with h1 | h2
      · left; exact AlgEquiv.ext fun y ↦ congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ φ y) h1
      · right; exact AlgEquiv.ext fun y ↦ congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ φ y) h2
    rw [huniv, Finset.card_pair htF_ne1.symm]
  have he_from_stab : ∀ (w : HeightOneSpectrum (𝓞 K₆)),
      w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) → w.asIdeal.inertiaDeg ℤ = 1 →
      w.asIdeal.ramificationIdx (𝓞 F₃) =
        Nat.card (MulAction.stabilizer (K₆ ≃ₐ[F₃] K₆) w.asIdeal) := by
    intro w hw_over hfw
    have _ : w.asIdeal.LiesOver (w.under (𝓞 F₃)).asIdeal := ⟨rfl⟩
    have _ : (w.under (𝓞 F₃)).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
      change Ideal.span {(p : ℤ)} = (w.asIdeal.under (𝓞 F₃)).under ℤ
      rw [Ideal.under_under]; exact hw_over.over⟩
    have hfw_F₃ : w.asIdeal.inertiaDeg (𝓞 F₃) = 1 := by
      have ht := Ideal.inertiaDeg_tower (R := ℤ) (w.under (𝓞 F₃)).asIdeal w.asIdeal
      rw [hfw] at ht; exact Nat.eq_one_of_mul_eq_one_left ht.symm
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 F₃) w.asIdeal,
      hfw_F₃, mul_one]
  have he𝔭_F₃ : 𝔭.asIdeal.ramificationIdx (𝓞 F₃) = 2 := by
    rw [he_from_stab 𝔭 h𝔭_over hf𝔭]
    have htop : MulAction.stabilizer (K₆ ≃ₐ[F₃] K₆) 𝔭.asIdeal = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [MulAction.mem_stabilizer_iff, hsmul_eq]
      rcases hgal_F₃_elts x with h1 | h2
      · rw [h1, one_smul]
      · rw [h2, hτ₀_𝔭]
    rw [htop, Subgroup.card_top, hcard_galF₃]
  have he_bot : ∀ (w : HeightOneSpectrum (𝓞 K₆)),
      w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) → w.asIdeal.inertiaDeg ℤ = 1 →
      τ₀ • w.asIdeal ≠ w.asIdeal → w.asIdeal.ramificationIdx (𝓞 F₃) = 1 := by
    intro w hw_sp hfw hne; rw [he_from_stab w hw_sp hfw]
    have hbot : MulAction.stabilizer (K₆ ≃ₐ[F₃] K₆) w.asIdeal = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [MulAction.mem_stabilizer_iff, hsmul_eq] at hx
      rcases hgal_F₃_elts x with h1 | h2
      · exact Subgroup.mem_bot.mpr (AlgEquiv.ext fun y ↦ congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ φ y) h1)
      · exact absurd (h2 ▸ hx) hne
    rw [hbot, Subgroup.card_bot]
  exact ⟨hunder_ne, hunder_eq, he𝔭_F₃,
    he_bot w₁ hw₁_over hfw₁ (fun h ↦ hne₁₂ (HeightOneSpectrum.ext (h.symm.trans hswap₁₂))),
    he_bot w₂ hw₂_over hfw₂ (fun h ↦ hne₁₂ (HeightOneSpectrum.ext (hswap₂₁.symm.trans h)))⟩

private lemma s3_exists_stabilized_prime
    (E₂ K₆ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    [NumberField E₂] [NumberField K₆]
    (hE₂K₆ : E₂ ≤ K₆) (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    {p : ℕ} (hp : p.Prime)
    (hE₂_p : ∀ (w : HeightOneSpectrum (𝓞 E₂)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
      w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1)
    (hK₆_p : let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1) :
    let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
    let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K₆),
      𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal ∧
      𝔭.asIdeal.ramificationIdx ℤ = 2 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1 ∧
      τ₀ • 𝔭.asIdeal = 𝔭.asIdeal ∧
      quarticSmulSpec σ 𝔭 ≠ 𝔭 ∧
      quarticSmulSpec σ 𝔭 ≠ quarticSmulSpec (σ ^ 2) 𝔭 := by
  classical
  let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
  let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
  have hrel := s3_perm_relations
  have hτ₀_sq : τ₀ ^ 2 = 1 := e₆.injective (by
    rw [map_pow, map_one, e₆.apply_symm_apply]; exact hrel.2.2.2.1)
  have hτ₀_ne1 : τ₀ ≠ 1 := fun h ↦ hrel.2.2.2.2.1 (by
    have := congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ e₆ φ) h
    rwa [e₆.apply_symm_apply, map_one] at this)
  have hσ_ne1 : σ ≠ 1 := fun h ↦ hrel.2.1 (by
    have := congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ e₆ φ) h
    rwa [e₆.apply_symm_apply, map_one] at this)
  have hσ_ne_τ₀ : σ ≠ τ₀ := fun h ↦ hrel.2.2.2.2.2.2.2.1 (by
    have := congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ e₆ φ) h
    rwa [e₆.apply_symm_apply, e₆.apply_symm_apply] at this)
  let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
  have _ : IsScalarTower ℚ E₂ K₆ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower ℤ (𝓞 E₂) (𝓞 K₆) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  obtain ⟨w₀, hw₀⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K₆) (ratPrimePlace p hp)
  have hw₀_over : w₀.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal :=
    ⟨congrArg HeightOneSpectrum.asIdeal hw₀.symm⟩
  let u₀ := w₀.under (𝓞 E₂)
  have _ : w₀.asIdeal.LiesOver u₀.asIdeal := ⟨rfl⟩
  have hu₀_over : u₀.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := ⟨by
    change (ratPrimePlace p hp).asIdeal = (w₀.asIdeal.under (𝓞 E₂)).under (𝓞 ℚ)
    rw [Ideal.under_under]; exact hw₀_over.over⟩
  have _ : u₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp u₀.asIdeal).mpr hu₀_over
  have _ : w₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp w₀.asIdeal).mpr hw₀_over
  obtain ⟨heu₀, hfu₀⟩ := hE₂_p u₀; obtain ⟨hew₀E, hfw₀E⟩ := hK₆_p w₀
  have hew₀ : w₀.asIdeal.ramificationIdx ℤ = 2 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) u₀.asIdeal w₀.asIdeal, heu₀, hew₀E, mul_one]
  have hfw₀ : w₀.asIdeal.inertiaDeg ℤ = 1 := by
    rw [Ideal.inertiaDeg_tower (R := ℤ) u₀.asIdeal w₀.asIdeal, hfu₀, hfw₀E, mul_one]
  have hcard_stab0 : Nat.card (MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) w₀.asIdeal) = 2 := by
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w₀.asIdeal,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, hew₀, hfw₀, mul_one]
  have _ : Finite (MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) w₀.asIdeal) :=
    Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) w₀.asIdeal) := Fintype.ofFinite _
  obtain ⟨t_sub, ht_ne1⟩ : ∃ t : MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) w₀.asIdeal, t ≠ 1 := by
    have hpos :
        0 < (Finset.univ.erase (1 : MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) w₀.asIdeal)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard_stab0]; decide
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos; exact ⟨t, (Finset.mem_erase.mp ht).1⟩
  let t : K₆ ≃ₐ[ℚ] K₆ := t_sub.1
  have ht_sq : t ^ 2 = 1 := by
    have hd := orderOf_dvd_natCard t_sub; rw [hcard_stab0] at hd
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hd)
  obtain ⟨gp, hgp⟩ := s3_perm_involution_conj (e₆ t)
    (by rw [← map_pow, ht_sq, map_one])
    (fun h ↦ ht_ne1 (Subtype.ext (e₆.injective (h.trans (map_one e₆).symm))))
  let g : K₆ ≃ₐ[ℚ] K₆ := e₆.symm gp
  have hgtg : g * t * g⁻¹ = τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_inv, e₆.apply_symm_apply, e₆.apply_symm_apply]; exact hgp)
  set 𝔭 : HeightOneSpectrum (𝓞 K₆) := quarticSmulSpec g w₀ with h𝔭_def
  have h𝔭_over : 𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal :=
    quarticSmulSpec_liesOver g w₀ hp hw₀_over
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp 𝔭.asIdeal).mpr h𝔭_over
  have he𝔭 : 𝔭.asIdeal.ramificationIdx ℤ = 2 := by
    rw [h𝔭_def, quarticSmulSpec_asIdeal, Ideal.ramificationIdx_smul, hew₀]
  have hf𝔭 : 𝔭.asIdeal.inertiaDeg ℤ = 1 := by
    rw [h𝔭_def, quarticSmulSpec_asIdeal, Ideal.inertiaDeg_smul, hfw₀]
  have hτ₀_𝔭 : τ₀ • 𝔭.asIdeal = 𝔭.asIdeal := by
    rw [h𝔭_def, quarticSmulSpec_asIdeal, ← hgtg, mul_smul, mul_smul, inv_smul_smul,
      MulAction.mem_stabilizer_iff.mp t_sub.2]
  have hcard_stab_p : Nat.card (MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) 𝔭.asIdeal) = 2 := by
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) 𝔭.asIdeal,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, he𝔭, hf𝔭, mul_one]
  have hstab_eq : MulAction.stabilizer (K₆ ≃ₐ[ℚ] K₆) 𝔭.asIdeal = Subgroup.zpowers τ₀ :=
    (Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hτ₀_𝔭))
      (by rw [Nat.card_zpowers, orderOf_eq_prime hτ₀_sq hτ₀_ne1, hcard_stab_p])).symm
  have hne_σ : quarticSmulSpec σ 𝔭 ≠ 𝔭 := fun h ↦ by
    rcases zpowers_involution_cases τ₀ hτ₀_sq
        (hstab_eq ▸ MulAction.mem_stabilizer_iff.mpr (congrArg HeightOneSpectrum.asIdeal h)) with
      h1 | h2
    · exact hσ_ne1 h1
    · exact hσ_ne_τ₀ h2
  have hne_12 : quarticSmulSpec σ 𝔭 ≠ quarticSmulSpec (σ ^ 2) 𝔭 := fun h ↦ hne_σ (by
    apply HeightOneSpectrum.ext
    have hid := congrArg (σ⁻¹ • ·) (congrArg HeightOneSpectrum.asIdeal h)
    change σ⁻¹ • (σ • 𝔭.asIdeal) = σ⁻¹ • ((σ ^ 2) • 𝔭.asIdeal) at hid
    rw [inv_smul_smul, ← mul_smul, show σ⁻¹ * σ ^ 2 = σ by group] at hid
    exact hid.symm)
  exact ⟨𝔭, h𝔭_over, he𝔭, hf𝔭, hτ₀_𝔭, hne_σ, hne_12⟩

/-- Combined prime decomposition above `p` in `K₆` and in its cubic subfield `F₃ = K₆^⟨τ₀⟩`:
produces the `τ₀`-stabilized prime `𝔭` above `p` and records that `𝔭` ramifies over `F₃` (`e = 2`)
while `σ • 𝔭` and `σ² • 𝔭` split over a distinct prime `𝔓'` of `F₃` (`e = 1`). -/
theorem s3_prime_f3_decomposition
    (E₂ K₆ F₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    [NumberField E₂] [NumberField K₆] [NumberField F₃]
    [_root_.Algebra F₃ K₆] [IsScalarTower ℚ F₃ K₆] [IsScalarTower ℤ (𝓞 F₃) (𝓞 K₆)]
    (hE₂K₆ : E₂ ≤ K₆) (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    (hF₃_fix : ∀ x : F₃,
      (e₆.symm s3SwapPerm) (algebraMap F₃ K₆ x) = algebraMap F₃ K₆ x)
    (hgal_F₃_elts : ∀ g : K₆ ≃ₐ[F₃] K₆,
      g.restrictScalars ℚ = 1 ∨ g.restrictScalars ℚ = e₆.symm s3SwapPerm)
    {p : ℕ} (hp : p.Prime)
    (hE₂_p : ∀ (w : HeightOneSpectrum (𝓞 E₂)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
      w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1)
    (hK₆_p : let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1) :
    let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
    let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K₆),
      𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal ∧
      (𝔭.under (𝓞 F₃)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal ∧
      ((quarticSmulSpec σ 𝔭).under (𝓞 F₃)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal ∧
      𝔭.asIdeal.ramificationIdx ℤ = 2 ∧ 𝔭.asIdeal.inertiaDeg ℤ = 1 ∧
      τ₀ • 𝔭.asIdeal = 𝔭.asIdeal ∧
      𝔭.under (𝓞 F₃) ≠ (quarticSmulSpec σ 𝔭).under (𝓞 F₃) ∧
      (quarticSmulSpec (σ ^ 2) 𝔭).under (𝓞 F₃) = (quarticSmulSpec σ 𝔭).under (𝓞 F₃) ∧
      𝔭.asIdeal.ramificationIdx (𝓞 F₃) = 2 ∧
      (quarticSmulSpec σ 𝔭).asIdeal.ramificationIdx (𝓞 F₃) = 1 ∧
      (quarticSmulSpec (σ ^ 2) 𝔭).asIdeal.ramificationIdx (𝓞 F₃) = 1 := by
  let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
  let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
  have hrel := s3_perm_relations
  have hτ₀_sq : τ₀ ^ 2 = 1 :=
    e₆.injective (by rw [map_pow, map_one, e₆.apply_symm_apply]; exact hrel.2.2.2.1)
  have hτ₀_ne1 : τ₀ ≠ 1 := fun h ↦ hrel.2.2.2.2.1 (by
    have := congrArg (fun φ : K₆ ≃ₐ[ℚ] K₆ ↦ e₆ φ) h; rwa [e₆.apply_symm_apply, map_one] at this)
  have hτ₀σ : τ₀ * σ = σ ^ 2 * τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply]
    exact hrel.2.2.2.2.2.1)
  have hτ₀σ2 : τ₀ * σ ^ 2 = σ * τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply]
    exact hrel.2.2.2.2.2.2.1)
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 F₃) (𝓞 K₆) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      NumberField.RingOfIntegers.ext (IsScalarTower.algebraMap_apply ℚ F₃ K₆ (x : ℚ))
  obtain ⟨𝔭, h𝔭_over, he𝔭, hf𝔭, hτ₀_𝔭, hne_σ, hne_12⟩ :=
    s3_exists_stabilized_prime E₂ K₆ hE₂K₆ e₆ hp hE₂_p hK₆_p
  obtain ⟨hunder_ne, hunder_eq, heF, heσF, heσ2F⟩ :=
    s3_f3_ramification_above_prime τ₀ hτ₀_sq hτ₀_ne1 hF₃_fix hgal_F₃_elts
      𝔭 (quarticSmulSpec σ 𝔭) (quarticSmulSpec (σ ^ 2) 𝔭)
      ((liesOver_span_iff_liesOver_ratPrimePlace hp _).mpr h𝔭_over)
      ((liesOver_span_iff_liesOver_ratPrimePlace hp _).mpr
        (quarticSmulSpec_liesOver σ 𝔭 hp h𝔭_over))
      ((liesOver_span_iff_liesOver_ratPrimePlace hp _).mpr
        (quarticSmulSpec_liesOver (σ ^ 2) 𝔭 hp h𝔭_over))
      hf𝔭
      (by change (σ • 𝔭.asIdeal).inertiaDeg ℤ = 1; rw [Ideal.inertiaDeg_smul, hf𝔭])
      (by change ((σ ^ 2) • 𝔭.asIdeal).inertiaDeg ℤ = 1; rw [Ideal.inertiaDeg_smul, hf𝔭])
      hτ₀_𝔭 hne_σ hne_12
      (by change τ₀ • (σ • 𝔭.asIdeal) = (σ ^ 2) • 𝔭.asIdeal
          rw [← mul_smul, hτ₀σ, mul_smul, hτ₀_𝔭])
      (by change τ₀ • ((σ ^ 2) • 𝔭.asIdeal) = σ • 𝔭.asIdeal
          rw [← mul_smul, hτ₀σ2, mul_smul, hτ₀_𝔭])
  have h𝔓_over : (𝔭.under (𝓞 F₃)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := ⟨by
    change (ratPrimePlace p hp).asIdeal = (𝔭.asIdeal.under (𝓞 F₃)).under (𝓞 ℚ)
    rw [Ideal.under_under]; exact h𝔭_over.over⟩
  have h𝔓'_over :
      ((quarticSmulSpec σ 𝔭).under (𝓞 F₃)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := ⟨by
    change (ratPrimePlace p hp).asIdeal = ((quarticSmulSpec σ 𝔭).asIdeal.under (𝓞 F₃)).under (𝓞 ℚ)
    rw [Ideal.under_under]; exact (quarticSmulSpec_liesOver σ 𝔭 hp h𝔭_over).over⟩
  exact ⟨𝔭, h𝔭_over, h𝔓_over, h𝔓'_over, he𝔭, hf𝔭, hτ₀_𝔭, hunder_ne, hunder_eq, heF, heσF, heσ2F⟩

/-! ### 3. Local Valuation, Residue Nonsquare, and Dihedral Local Degree Helpers -/

/-- If `(x) = v₁ · v₂ · v₃` is a product of distinct height-one primes, then
`v₁.intValuation x = exp (-1)`. -/
theorem s3_intValuation_prod_primes_single
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {x : R} (hx : x ≠ 0) (v₁ v₂ v₃ : HeightOneSpectrum R) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (hspan : Ideal.span {x} = v₁.asIdeal * v₂.asIdeal * v₃.asIdeal) :
    v₁.intValuation x = WithZero.exp (-1 : ℤ) := by
  have hdvd : v₁.asIdeal ∣ Ideal.span {x} := ⟨v₂.asIdeal * v₃.asIdeal, by rw [hspan, mul_assoc]⟩
  have hnotsq : ¬ v₁.asIdeal ^ 2 ∣ Ideal.span {x} := by
    rintro ⟨I, hI⟩
    have heq : v₁.asIdeal * (v₂.asIdeal * v₃.asIdeal) = v₁.asIdeal * (v₁.asIdeal * I) := by
      calc v₁.asIdeal * (v₂.asIdeal * v₃.asIdeal) = Ideal.span {x} := by rw [hspan, mul_assoc]
        _ = v₁.asIdeal ^ 2 * I := hI
        _ = v₁.asIdeal * (v₁.asIdeal * I) := by ring
    have hle : v₂.asIdeal * v₃.asIdeal ≤ v₁.asIdeal := by
      rw [mul_left_cancel₀ v₁.ne_bot heq]; exact Ideal.mul_le_left
    rcases v₁.isPrime.mul_le.mp hle with h2 | h3
    · exact h12 (HeightOneSpectrum.ext (v₂.isMaximal.eq_of_le v₁.isPrime.ne_top h2).symm)
    · exact h13 (HeightOneSpectrum.ext (v₃.isMaximal.eq_of_le v₁.isPrime.ne_top h3).symm)
  have hlt1 : v₁.intValuation x < 1 := (v₁.intValuation_lt_one_iff_dvd x).mpr hdvd
  have hnot_le2 : ¬ v₁.intValuation x ≤ WithZero.exp (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, v₁.intValuation_le_pow_iff_dvd]; exact hnotsq
  have hv_ne : v₁.intValuation x ≠ 0 := v₁.intValuation_ne_zero x hx
  let m : ℤ := Multiplicative.toAdd (WithZero.unzero hv_ne)
  have hm : v₁.intValuation x = WithZero.exp m := (WithZero.coe_unzero hv_ne).symm
  rw [hm] at hlt1 hnot_le2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt1
  rw [WithZero.exp_le_exp, not_le] at hnot_le2
  exact congrArg WithZero.exp (by omega)

private lemma s3_nonsquare_neg_one_quotient
    {K : Type*} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (𝔭 : HeightOneSpectrum (𝓞 K)) [𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hf1 : 𝔭.asIdeal.inertiaDeg ℤ = 1) :
    ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal (-1 : 𝓞 K)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let Fp := ℤ ⧸ Ideal.span {(p : ℤ)}; let kP := 𝓞 K ⧸ 𝔭.asIdeal
  let _ : Field Fp := Ideal.Quotient.field _; let _ : Field kP := Ideal.Quotient.field _
  have hf_inj : Function.Injective (algebraMap Fp kP) := RingHom.injective _
  have hfin : Module.finrank Fp kP = 1 := by
    have heq := Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) 𝔭.asIdeal
    rw [hf1] at heq; exact heq.symm
  have htop : LinearMap.range (_root_.Algebra.linearMap Fp kP) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [LinearMap.finrank_range_of_inj hf_inj, hfin, Module.finrank_self])
  intro ⟨y, hy⟩
  obtain ⟨c, hc⟩ := htop ▸ (Submodule.mem_top : y ∈ ⊤)
  have hsq_Fp : c * c = -1 := hf_inj (by
    rw [map_mul, show algebraMap Fp kP c = y from hc, ← hy, map_neg, map_one, map_neg, map_one])
  let eZ : Fp ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  exact (ZMod.exists_sq_eq_neg_one_iff.mp
    ⟨eZ c, by rw [← map_mul, hsq_Fp, map_neg, map_one]⟩) hp4

private lemma s3_local_nonsquare_unit_at_ramified_prime
    {F₃ K₆ : Type*} [Field F₃] [NumberField F₃] [Field K₆] [NumberField K₆] [_root_.Algebra F₃ K₆]
    (τ₀ : K₆ ≃ₐ[ℚ] K₆) (hτ₀_sq : τ₀ ^ 2 = 1)
    (hdesc : ∀ s : 𝓞 K₆, τ₀ • s = s → ∃ s₀ : 𝓞 F₃, algebraMap (𝓞 F₃) (𝓞 K₆) s₀ = s)
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (𝔭 : HeightOneSpectrum (𝓞 K₆)) [𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hf1 : 𝔭.asIdeal.inertiaDeg ℤ = 1) (heF₃ : 𝔭.asIdeal.ramificationIdx (𝓞 F₃) = 2)
    (hτ₀_p : τ₀ • 𝔭.asIdeal = 𝔭.asIdeal) {π α₀ : 𝓞 K₆} (hα₀ : α₀ = π * (τ₀ • π))
    (hval_π : 𝔭.intValuation π = WithZero.exp (-1 : ℤ)) :
    ∃ δ u_int : 𝓞 K₆,
      δ ^ 2 * α₀ = π ^ 2 * u_int ∧ ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal u_int) := by
  have hπ_mem : π ∈ 𝔭.asIdeal := by
    rw [← Ideal.dvd_span_singleton, ← 𝔭.intValuation_lt_one_iff_dvd, hval_π, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]; decide
  have hτπ_mem : τ₀ • π ∈ 𝔭.asIdeal := hτ₀_p ▸ Ideal.smul_mem_pointwise_smul_iff.mpr hπ_mem
  have hsum_val : 𝔭.intValuation (π + τ₀ • π) ≤ WithZero.exp (-2 : ℤ) := by
    have hfix : τ₀ • (π + τ₀ • π) = π + τ₀ • π := by
      rw [smul_add, ← mul_smul, ← sq, hτ₀_sq, one_smul, add_comm]
    obtain ⟨s₀, hs₀⟩ := hdesc (π + τ₀ • π) hfix
    let 𝔓 := 𝔭.under (𝓞 F₃); have _ : 𝔭.asIdeal.LiesOver 𝔓.asIdeal := ⟨rfl⟩
    have hs₀_mem : s₀ ∈ 𝔓.asIdeal := by
      change algebraMap (𝓞 F₃) (𝓞 K₆) s₀ ∈ 𝔭.asIdeal
      rw [hs₀]; exact 𝔭.asIdeal.add_mem hπ_mem hτπ_mem
    have hs₀_le : 𝔓.intValuation s₀ ≤ WithZero.exp (-1 : ℤ) := by
      rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl, 𝔓.intValuation_le_pow_iff_dvd, pow_one,
        Ideal.dvd_span_singleton]; exact hs₀_mem
    have hlift := intValuation_liesOver 𝔓 𝔭 s₀
    rw [hs₀, heF₃] at hlift; rw [← hlift]
    calc 𝔓.intValuation s₀ ^ 2 ≤ WithZero.exp (-1 : ℤ) ^ 2 := pow_le_pow_left' hs₀_le 2
      _ = WithZero.exp (-2 : ℤ) := by rw [← WithZero.exp_nsmul]; rfl
  obtain ⟨J, hJ⟩ : 𝔭.asIdeal ∣ Ideal.span {π} := Ideal.dvd_span_singleton.mpr hπ_mem
  have hJ_not_le : ¬ J ≤ 𝔭.asIdeal := fun hle ↦ by
    have hsq : 𝔭.asIdeal ^ 2 ∣ Ideal.span {π} := by
      rw [Ideal.dvd_iff_le, hJ, sq]; exact Ideal.mul_mono le_rfl hle
    have hle2 : 𝔭.intValuation π ≤ WithZero.exp (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, 𝔭.intValuation_le_pow_iff_dvd]; exact hsq
    rw [hval_π, WithZero.exp_le_exp] at hle2; omega
  obtain ⟨δ, hδJ, hδ_not_p⟩ := IsConcreteLE.not_le_iff_exists.mp hJ_not_le
  have hprod_le : Ideal.span {δ * (τ₀ • π)} ≤ Ideal.span {π} := by
    rw [hJ, mul_comm δ (τ₀ • π), ← Ideal.span_singleton_mul_span_singleton]
    exact Ideal.mul_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hτπ_mem))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hδJ))
  obtain ⟨q_int, hq_eq⟩ := Ideal.mem_span_singleton.mp (hprod_le (Ideal.mem_span_singleton_self _))
  let u_int : 𝓞 K₆ := δ * q_int
  have hsq_eq : δ ^ 2 * α₀ = π ^ 2 * u_int := by
    rw [hα₀]
    calc δ ^ 2 * (π * (τ₀ • π)) = π * δ * (δ * (τ₀ • π)) := by ring
      _ = π * δ * (π * q_int) := by rw [hq_eq]
      _ = π ^ 2 * u_int := by dsimp [u_int]; ring
  have hq_plus_δ_mem : q_int + δ ∈ 𝔭.asIdeal := by
    have hval_δ : 𝔭.intValuation δ = 1 := 𝔭.intValuation_eq_one_iff.mpr hδ_not_p
    have hmul_eq : π * (q_int + δ) = δ * (π + τ₀ • π) := by linear_combination hq_eq.symm
    have hval_le : 𝔭.intValuation π * 𝔭.intValuation (q_int + δ) ≤
        WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, hmul_eq, map_mul, hval_δ, one_mul, ← WithZero.exp_add]; exact hsum_val
    rw [hval_π] at hval_le
    have hq_le : 𝔭.intValuation (q_int + δ) ≤ WithZero.exp (-1 : ℤ) :=
      le_of_mul_le_mul_left hval_le (WithZero.zero_lt_coe _)
    rw [← Ideal.dvd_span_singleton, ← 𝔭.intValuation_lt_one_iff_dvd]
    exact lt_of_le_of_lt hq_le (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; decide)
  refine ⟨δ, u_int, hsq_eq, fun ⟨z, hz⟩ ↦ ?_⟩
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let _ : Field (𝓞 K₆ ⧸ 𝔭.asIdeal) := Ideal.Quotient.field _
  have hq_bar : Ideal.Quotient.mk 𝔭.asIdeal q_int = -(Ideal.Quotient.mk 𝔭.asIdeal δ) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, Ideal.Quotient.eq_zero_iff_mem]; exact hq_plus_δ_mem
  have hd_ne : Ideal.Quotient.mk 𝔭.asIdeal δ ≠ 0 :=
    fun h ↦ hδ_not_p (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hu_bar : Ideal.Quotient.mk 𝔭.asIdeal u_int =
      -(Ideal.Quotient.mk 𝔭.asIdeal δ * Ideal.Quotient.mk 𝔭.asIdeal δ) := by
    dsimp [u_int]; rw [map_mul, hq_bar, mul_neg]
  apply s3_nonsquare_neg_one_quotient hp hp4 𝔭 hf1
  refine ⟨z / Ideal.Quotient.mk 𝔭.asIdeal δ, ?_⟩
  have hdiv : z / Ideal.Quotient.mk 𝔭.asIdeal δ * (z / Ideal.Quotient.mk 𝔭.asIdeal δ) =
      (z * z) / (Ideal.Quotient.mk 𝔭.asIdeal δ * Ideal.Quotient.mk 𝔭.asIdeal δ) := by ring
  rw [hdiv, ← hz, hu_bar, neg_div, div_self (mul_ne_zero hd_ne hd_ne), map_neg, map_one]

private lemma biquadratic_finrank_le_four_helper
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) (α₁ : 𝓞 K₆) {r₀ r₁ : SeparableClosure ℚ}
    (hr₁ : r₁ ^ 2 = ((α₁ : K₆) : SeparableClosure ℚ))
    (M₀ L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ M₀]
    (hM₀ : M₀ = quarticQuadExt K₆ r₀)
    (hL_eq_sup : L = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁)
    (hKM₀ : K₆ ≤ M₀) (hM₀L : M₀ ≤ L) (hKL : K₆ ≤ L)
    (hdegM₀_eq2 : let _ : _root_.Algebra K₆ M₀ := (IntermediateField.inclusion hKM₀).toAlgebra
      Module.finrank K₆ M₀ = 2) :
    let _ : _root_.Algebra K₆ L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K₆ L ≤ 4 := by
  intro _
  let _ : _root_.Algebra K₆ M₀ := (IntermediateField.inclusion hKM₀).toAlgebra
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  have _ : IsScalarTower K₆ M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hL_eq : L = quarticQuadExt M₀ r₁ := by
    rw [hL_eq_sup, hM₀]; exact sup_quarticQuadExt_eq_second K₆ r₀ r₁
  let α₁_M₀ : M₀ := algebraMap K₆ M₀ (α₁ : K₆)
  have hr₁_M₀ : r₁ ^ 2 = (α₁_M₀ : SeparableClosure ℚ) := hr₁
  obtain ⟨_, hdeg_step, _, _⟩ := quarticQuadStepProps M₀ hr₁_M₀
  let L' := quarticQuadExt M₀ r₁
  let _ : _root_.Algebra M₀ L' := (IntermediateField.inclusion (le_quarticQuadExt M₀ r₁)).toAlgebra
  let eLL' : L' ≃ₐ[M₀] L :=
    { toFun := fun x ↦ ⟨x.1, hL_eq.symm.le x.2⟩, invFun := fun x ↦ ⟨x.1, hL_eq.le x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hdegM₀L : Module.finrank M₀ L ≤ 2 :=
    (LinearEquiv.finrank_eq eLL'.toLinearEquiv).symm ▸ hdeg_step
  have _ : Module.Free K₆ M₀ := Module.Free.of_divisionRing K₆ M₀
  have _ : Module.Free M₀ L := Module.Free.of_divisionRing M₀ L
  rw [← @Module.finrank_mul_finrank K₆ M₀ L _ _ _ _ _ _ _ _ _, hdegM₀_eq2]
  exact Nat.mul_le_mul_left 2 hdegM₀L

private lemma s3_biquadratic_local_d8_at_ell
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [NumberField K₆]
    (α₀ α₁ : 𝓞 K₆) {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K₆) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K₆) : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [NumberField L] (hKL : K₆ ≤ L)
    (hL_eq_sup : L = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁)
    {p : ℕ} (hp : p.Prime)
    (𝔭 : HeightOneSpectrum (𝓞 K₆)) [h𝔭_over : 𝔭.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal]
    (he_K : 𝔭.asIdeal.ramificationIdx ℤ = 2) (hf_K : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    {π δ u_int : 𝓞 K₆} (hπ_ne : (π : K₆) ≠ 0) (hsq_u : δ ^ 2 * α₀ = π ^ 2 * u_int)
    (hnsq_u : ¬ IsSquare (Ideal.Quotient.mk 𝔭.asIdeal u_int))
    (hval₁ : 𝔭.intValuation α₁ = WithZero.exp (-1 : ℤ)) :
    let _ : _root_.Algebra K₆ L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K₆ L = 4 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 4 ∧
        Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion L) = 8 := by
  intro _
  let M₀ := quarticQuadExt K₆ r₀; let M₁ := quarticQuadExt K₆ r₁
  have hM₀L : M₀ ≤ L := hL_eq_sup ▸ le_sup_left; have hM₁L : M₁ ≤ L := hL_eq_sup ▸ le_sup_right
  have _ : FiniteDimensional ℚ M₀ := (quarticQuadStepProps K₆ hr₀).1
  have _ : FiniteDimensional ℚ M₁ := (quarticQuadStepProps K₆ hr₁).1
  have _ : NumberField M₀ := NumberField.of_module_finite ℚ M₀
  have _ : NumberField M₁ := NumberField.of_module_finite ℚ M₁
  let _ : _root_.Algebra K₆ M₀ := (IntermediateField.inclusion (le_quarticQuadExt K₆ r₀)).toAlgebra
  let _ : _root_.Algebra K₆ M₁ := (IntermediateField.inclusion (le_quarticQuadExt K₆ r₁)).toAlgebra
  let _ : _root_.Algebra M₀ L := (IntermediateField.inclusion hM₀L).toAlgebra
  let _ : _root_.Algebra M₁ L := (IntermediateField.inclusion hM₁L).toAlgebra
  have _ : IsScalarTower K₆ M₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₆ M₁ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K₆) (𝓞 M₀) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  have _ : IsScalarTower (𝓞 K₆) (𝓞 M₁) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
  obtain ⟨W₀, hW₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K₆) (𝓞 L) 𝔭
  have _ : W₀.asIdeal.LiesOver 𝔭.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hW₀.symm⟩
  let Q₀ : HeightOneSpectrum (𝓞 M₀) := W₀.under (𝓞 M₀)
  let Q₁ : HeightOneSpectrum (𝓞 M₁) := W₀.under (𝓞 M₁)
  have _ : W₀.asIdeal.LiesOver Q₀.asIdeal := ⟨rfl⟩
  have _ : W₀.asIdeal.LiesOver Q₁.asIdeal := ⟨rfl⟩
  have _ : Q₀.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    change 𝔭.asIdeal = (W₀.asIdeal.under (𝓞 M₀)).under (𝓞 K₆)
    rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := W₀.asIdeal) (p := 𝔭.asIdeal)⟩
  have _ : Q₁.asIdeal.LiesOver 𝔭.asIdeal := ⟨by
    change 𝔭.asIdeal = (W₀.asIdeal.under (𝓞 M₁)).under (𝓞 K₆)
    rw [Ideal.under_under]; exact Ideal.LiesOver.over (P := W₀.asIdeal) (p := 𝔭.asIdeal)⟩
  obtain ⟨_, hdeg₀, hr₀M₀, _⟩ := quarticQuadStepProps K₆ hr₀
  obtain ⟨_, hdeg₁, hr₁M₁, _⟩ := quarticQuadStepProps K₆ hr₁
  let r₀_M₀ : M₀ := ⟨r₀, IntermediateField.mem_adjoin_simple_self K₆ r₀⟩
  let y_M₀ : M₀ := algebraMap K₆ M₀ (δ : K₆) * r₀_M₀ / algebraMap K₆ M₀ (π : K₆)
  have hy_sq : y_M₀ ^ 2 = algebraMap K₆ M₀ (u_int : K₆) := by
    have hπM₀_ne : algebraMap K₆ M₀ (π : K₆) ≠ 0 :=
      fun h ↦ hπ_ne ((algebraMap K₆ M₀).injective (h.trans (map_zero _).symm))
    have hsq_K : (δ : K₆) ^ 2 * (α₀ : K₆) = (π : K₆) ^ 2 * (u_int : K₆) := by
      have hcoe := congrArg (fun x : 𝓞 K₆ ↦ (x : K₆)) hsq_u; simpa using hcoe
    dsimp [y_M₀]
    rw [div_pow, mul_pow, show r₀_M₀ ^ 2 = algebraMap K₆ M₀ (α₀ : K₆) from hr₀M₀,
      ← map_pow, ← map_mul, hsq_K, map_mul, map_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hπM₀_ne)]
  let y_int : 𝓞 M₀ := ⟨y_M₀, IsIntegral.of_pow two_pos (by
    rw [hy_sq]
    exact (NumberField.RingOfIntegers.isIntegral_coe u_int).map
      (IsScalarTower.toAlgHom ℤ K₆ M₀))⟩
  have hy_sq_int : y_int ^ 2 = algebraMap (𝓞 K₆) (𝓞 M₀) u_int :=
    NumberField.RingOfIntegers.ext hy_sq
  obtain ⟨hdegM₀_eq2, -, hfQ₀⟩ :=
    inertiaDeg_eq_two_of_sqrt_nonsquare_residue hdeg₀ hy_sq_int hnsq_u Q₀.asIdeal
  obtain ⟨-, heQ₁, -⟩ :=
    ramificationIdx_eq_two_of_sqrt_odd_valuation hdeg₁ hr₁M₁ 𝔭 0 (by simpa using hval₁) Q₁
  have heW₀_K : 2 ∣ W₀.asIdeal.ramificationIdx (𝓞 K₆) := by
    rw [Ideal.ramificationIdx_tower (R := 𝓞 K₆) Q₁.asIdeal W₀.asIdeal, heQ₁]
    exact dvd_mul_right 2 _
  have hfW₀_K : 2 ∣ W₀.asIdeal.inertiaDeg (𝓞 K₆) := by
    rw [Ideal.inertiaDeg_tower (R := 𝓞 K₆) Q₀.asIdeal W₀.asIdeal, hfQ₀]
    exact dvd_mul_right 2 _
  have hKL_le4 : Module.finrank K₆ L ≤ 4 :=
    biquadratic_finrank_le_four_helper K₆ α₁ hr₁ M₀ L rfl hL_eq_sup (le_quarticQuadExt K₆ r₀)
      hM₀L hKL hdegM₀_eq2
  have he_ge : 2 ≤ W₀.asIdeal.ramificationIdx (𝓞 K₆) :=
    Nat.le_of_dvd (W₀.asIdeal.ramificationIdx_pos (𝓞 K₆)) heW₀_K
  have hf_ge : 2 ≤ W₀.asIdeal.inertiaDeg (𝓞 K₆) :=
    Nat.le_of_dvd (W₀.asIdeal.inertiaDeg_pos (𝓞 K₆)) hfW₀_K
  have hef_le : W₀.asIdeal.ramificationIdx (𝓞 K₆) * W₀.asIdeal.inertiaDeg (𝓞 K₆) ≤
      Module.finrank K₆ L := by
    rw [IsFractionRing.finrank_eq (𝓞 K₆) K₆ (𝓞 L)]
    exact TauCeti.RamificationInertia.ramificationIdx_mul_inertiaDeg_le_finrank (𝓞 K₆) W₀.asIdeal
  have hKL_eq4 : Module.finrank K₆ L = 4 :=
    le_antisymm hKL_le4 ((Nat.mul_le_mul he_ge hf_ge).trans hef_le)
  have hef_le4 : W₀.asIdeal.ramificationIdx (𝓞 K₆) * W₀.asIdeal.inertiaDeg (𝓞 K₆) ≤ 4 :=
    hKL_eq4 ▸ hef_le
  have heW₀_eq2 : W₀.asIdeal.ramificationIdx (𝓞 K₆) = 2 := by
    rcases Nat.lt_or_eq_of_le he_ge with hlt | heq
    · have : 3 * 2 ≤ W₀.asIdeal.ramificationIdx (𝓞 K₆) * W₀.asIdeal.inertiaDeg (𝓞 K₆) :=
        Nat.mul_le_mul hlt hf_ge
      omega
    · exact heq.symm
  have hfW₀_eq2 : W₀.asIdeal.inertiaDeg (𝓞 K₆) = 2 := by
    have h2f : 2 * W₀.asIdeal.inertiaDeg (𝓞 K₆) ≤ 4 := by rw [← heW₀_eq2]; exact hef_le4
    omega
  have _ : W₀.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal :=
    Ideal.LiesOver.trans W₀.asIdeal 𝔭.asIdeal (ratPrimePlace p hp).asIdeal
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp 𝔭.asIdeal).mpr h𝔭_over
  have _ : W₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans W₀.asIdeal 𝔭.asIdeal (Ideal.span {(p : ℤ)})
  have heW₀_Z : W₀.asIdeal.ramificationIdx ℤ = 4 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) 𝔭.asIdeal W₀.asIdeal, he_K, heW₀_eq2]
  have hfW₀_Z : W₀.asIdeal.inertiaDeg ℤ = 2 := by
    rw [Ideal.inertiaDeg_tower (R := ℤ) 𝔭.asIdeal W₀.asIdeal, hf_K, hfW₀_eq2, one_mul]
  refine ⟨hKL_eq4, fun w hw_over ↦ ?_⟩
  have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hp w.asIdeal).mpr hw_over
  obtain ⟨τ, hτ_eq⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
    W₀.asIdeal w.asIdeal (L ≃ₐ[ℚ] L)
  have he_w : w.asIdeal.ramificationIdx ℤ = 4 := by rw [← hτ_eq, Ideal.ramificationIdx_smul, heW₀_Z]
  have hf_w : w.asIdeal.inertiaDeg ℤ = 2 := by rw [← hτ_eq, Ideal.inertiaDeg_smul, hfW₀_Z]
  have hfin_w :
      Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion L) = 8 := by
    rw [← (ratPrimePlace p hp).card_stabilizer_eq_finrank_adicCompletion w,
      Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int, he_w, hf_w]
  exact ⟨he_w, hfin_w⟩

/-- **Combined local degree-`8` verification at `ℓ ≡ 3 (mod 4)` from `F₃`-valuations of `γ₀`**:
given the `τ₀`-stabilized prime `𝔭` of `K₆` above `ℓ` and an element `γ₀ ∈ 𝓞 F₃` with unit
valuation at `𝔭 ∩ 𝓞 F₃` and uniformizer valuation at `(σ • 𝔭) ∩ 𝓞 F₃`, the biquadratic Kummer
extension `L = K₆(√α₀, √α₁)` (`α₀ = (σ•γ)(σ²•γ)`, `α₁ = (σ²•γ)γ`, `γ = algebraMap γ₀`) has
`[L : K₆] = 4` and satisfies `e = 4` and `[L_w : ℚ_ℓ] = 8` at every prime `w` of `L` above `ℓ`. -/
theorem s3_biquadratic_local_d8_from_f3_val
    (K₆ F₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₆]
    [NumberField K₆] [NumberField F₃]
    [_root_.Algebra F₃ K₆]
    (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    (hτ₀_fix_int : ∀ x : 𝓞 F₃,
      (e₆.symm s3SwapPerm) • algebraMap (𝓞 F₃) (𝓞 K₆) x = algebraMap (𝓞 F₃) (𝓞 K₆) x)
    (hτ₀_desc : ∀ s : 𝓞 K₆,
      (e₆.symm s3SwapPerm) • s = s → ∃ s₀ : 𝓞 F₃, algebraMap (𝓞 F₃) (𝓞 K₆) s₀ = s)
    (γ₀ : 𝓞 F₃) (α₀ α₁ : 𝓞 K₆)
    (hα₀_def : α₀ = ((e₆.symm s3CyclePerm) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀) *
      (((e₆.symm s3CyclePerm) ^ 2) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀))
    (hα₁_def : α₁ = (((e₆.symm s3CyclePerm) ^ 2) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀) *
      algebraMap (𝓞 F₃) (𝓞 K₆) γ₀)
    (hπ_ne : (((e₆.symm s3CyclePerm) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀ : 𝓞 K₆) : K₆) ≠ 0)
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K₆) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K₆) : SeparableClosure ℚ))
    (L : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    [NumberField L] (hKL : K₆ ≤ L)
    (hL_eq_sup : L = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ4 : ℓ % 4 = 3)
    (𝔭 : HeightOneSpectrum (𝓞 K₆))
    (h𝔭_over : 𝔭.asIdeal.LiesOver (ratPrimePlace ℓ hℓ).asIdeal)
    (he_𝔭 : 𝔭.asIdeal.ramificationIdx ℤ = 2) (hf_𝔭 : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hτ₀_𝔭 : (e₆.symm s3SwapPerm) • 𝔭.asIdeal = 𝔭.asIdeal)
    (hunder_eq : (quarticSmulSpec ((e₆.symm s3CyclePerm) ^ 2) 𝔭).under (𝓞 F₃) =
      (quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭).under (𝓞 F₃))
    (heF : 𝔭.asIdeal.ramificationIdx (𝓞 F₃) = 2)
    (heσF : (quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭).asIdeal.ramificationIdx (𝓞 F₃) = 1)
    (heσ2F : (quarticSmulSpec ((e₆.symm s3CyclePerm) ^ 2) 𝔭).asIdeal.ramificationIdx (𝓞 F₃) = 1)
    (hval_P : (𝔭.under (𝓞 F₃)).intValuation γ₀ = 1)
    (hval_P' : ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭).under (𝓞 F₃)).intValuation γ₀ =
      WithZero.exp (-1 : ℤ)) :
    let _ : _root_.Algebra K₆ L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank K₆ L = 4 ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver (ratPrimePlace ℓ hℓ).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 4 ∧
        Module.finrank ((ratPrimePlace ℓ hℓ).adicCompletion ℚ) (w.adicCompletion L) = 8 := by
  let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
  let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
  let γ : 𝓞 K₆ := algebraMap (𝓞 F₃) (𝓞 K₆) γ₀
  have hrel := s3_perm_relations
  have hσ_cube : σ ^ 3 = 1 :=
    e₆.injective (by rw [map_pow, map_one, e₆.apply_symm_apply]; exact hrel.1)
  have hτ₀_sq : τ₀ ^ 2 = 1 :=
    e₆.injective (by rw [map_pow, map_one, e₆.apply_symm_apply]; exact hrel.2.2.2.1)
  have hτ₀σ : τ₀ * σ = σ ^ 2 * τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply]
    exact hrel.2.2.2.2.2.1)
  have hval_from_under : ∀ w : HeightOneSpectrum (𝓞 K₆),
      w.intValuation γ = (w.under (𝓞 F₃)).intValuation γ₀ ^ w.asIdeal.ramificationIdx (𝓞 F₃) :=
    fun w ↦ by
      let _ : w.asIdeal.LiesOver (w.under (𝓞 F₃)).asIdeal := ⟨rfl⟩
      exact (intValuation_liesOver (w.under (𝓞 F₃)) w γ₀).symm
  have hv_γ_p : 𝔭.intValuation γ = 1 := by
    rw [hval_from_under 𝔭, hval_P, one_pow]
  have hv_γ_σp : (quarticSmulSpec σ 𝔭).intValuation γ = WithZero.exp (-1 : ℤ) := by
    rw [hval_from_under (quarticSmulSpec σ 𝔭), hval_P', heσF, pow_one]
  have hv_γ_σ2p : (quarticSmulSpec (σ ^ 2) 𝔭).intValuation γ = WithZero.exp (-1 : ℤ) := by
    rw [hval_from_under (quarticSmulSpec (σ ^ 2) 𝔭), hunder_eq, hval_P', heσ2F, pow_one]
  have _ : 𝔭.asIdeal.LiesOver (ratPrimePlace ℓ hℓ).asIdeal := h𝔭_over
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hℓ 𝔭.asIdeal).mpr h𝔭_over
  have hv_π : 𝔭.intValuation (σ • γ) = WithZero.exp (-1 : ℤ) := by
    have hsp : quarticSmulSpec σ (quarticSmulSpec (σ ^ 2) 𝔭) = 𝔭 := by
      rw [← quarticSmulSpec_mul, ← pow_succ', hσ_cube, quarticSmulSpec_one]
    rw [← hsp, quarticSmulSpec_intValuation, hv_γ_σ2p]
  have hv_σ2γ : 𝔭.intValuation ((σ ^ 2) • γ) = WithZero.exp (-1 : ℤ) := by
    have hsp : quarticSmulSpec (σ ^ 2) (quarticSmulSpec σ 𝔭) = 𝔭 := by
      rw [← quarticSmulSpec_mul, ← pow_succ, hσ_cube, quarticSmulSpec_one]
    rw [← hsp, quarticSmulSpec_intValuation, hv_γ_σp]
  have hv_α₁ : 𝔭.intValuation α₁ = WithZero.exp (-1 : ℤ) := by
    rw [hα₁_def, map_mul, hv_σ2γ, hv_γ_p, mul_one]
  have hα₀_eq_π : α₀ = (σ • γ) * (τ₀ • (σ • γ)) := by
    rw [hα₀_def, ← mul_smul, hτ₀σ, mul_smul, hτ₀_fix_int γ₀]
  obtain ⟨δ, u_int, hsq_u, hnsq_u⟩ :=
    s3_local_nonsquare_unit_at_ramified_prime τ₀ hτ₀_sq hτ₀_desc hℓ hℓ4 𝔭 hf_𝔭 heF hτ₀_𝔭
      hα₀_eq_π hv_π
  exact s3_biquadratic_local_d8_at_ell K₆ α₀ α₁ hr₀ hr₁ L hKL hL_eq_sup hℓ 𝔭 he_𝔭 hf_𝔭
    hπ_ne hsq_u hnsq_u hv_α₁

end TauCeti.Algebra.SchacherSonnProof
