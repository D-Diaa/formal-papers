module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.QuarticKummerHelpers

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.SexticQuarticHelpers
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Sextic-to-Quartic Kummer Realization ($S_3 \to S_4$) for Sonn's Theorem

This module constructs totally real Galois biquadratic Kummer extensions lifting a totally real
$S_3$-extension $K_6 / \mathbb{Q}$ (containing a quadratic subfield $E_2 / \mathbb{Q}$ ramified at
two primes $\ell_1, \ell_2 \equiv 3 \pmod 4$ that split completely in $K_6 / E_2$) to an
$S_4$-extension $K_4 / \mathbb{Q}$, with local invariants $e = 4$ and local degree $8$ above
$\ell_1, \ell_2$, unramifiedness at $2$, $3$, and a finite set $B$ of odd primes, and ramification
index $3$ at all other ramified primes outside $q_{\mathrm{aux}}$.
This supplies the $S_3 \to S_4$ step in J. Sonn's proof of rational Brauer admissibility
(*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84** (1983), 411–419).

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_quartic_kummer_over_s3`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdicCompletionExtension Pointwise

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Generator in `F₃`, Unramifiedness/Splitting, and Galois Biquadratic Construction -/

private lemma exists_f3_generator_for_s3
    (B : Finset ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (hℓ₁_gt3 : 3 < ℓ₁) (hℓ₂_gt3 : 3 < ℓ₂)
    (K₆ F₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [NumberField K₆] [NumberField F₃]
    (𝔓'₁ 𝔓'₂ : HeightOneSpectrum (𝓞 F₃))
    (h𝔓'₁_over : 𝔓'₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal)
    (h𝔓'₂_over : 𝔓'₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal) :
    ∃ (P_ram q_aux : ℕ) (hq_aux : q_aux.Prime) (𝔔 : HeightOneSpectrum (𝓞 F₃)) (γ₀ : 𝓞 F₃),
      P_ram = ∏ p ∈
        ((NumberField.finite_ramifiedPrimes (K := K₆)).toFinset).filter (fun p ↦ p ≠ ℓ₁ ∧ p ≠ ℓ₂),
          p ∧
      q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∧
      𝔔.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal ∧
      γ₀ ≠ 0 ∧ NumberField.IsTotallyPositive (γ₀ : F₃) ∧
      Ideal.span {γ₀} = 𝔓'₁.asIdeal * 𝔓'₂.asIdeal * 𝔔.asIdeal ∧
      γ₀ - 1 ∈ Ideal.span {((8 * P_ram : ℕ) : 𝓞 F₃)} := by
  classical
  let S_ram_other : Finset ℕ :=
    ((NumberField.finite_ramifiedPrimes (K := K₆)).toFinset).filter (fun p ↦ p ≠ ℓ₁ ∧ p ≠ ℓ₂)
  have hS_ram_prime : ∀ p ∈ S_ram_other, p.Prime ∧ p ≠ ℓ₁ ∧ p ≠ ℓ₂ := fun p hp ↦ by
    obtain ⟨hram, hne⟩ := Finset.mem_filter.mp hp
    rw [Set.Finite.mem_toFinset, NumberField.mem_ramifiedPrimes_iff] at hram
    exact ⟨hram.1, hne.1, hne.2⟩
  let P_ram : ℕ := ∏ p ∈ S_ram_other, p
  have hP_ram_pos : 0 < P_ram := Finset.prod_pos fun p hp ↦ (hS_ram_prime p hp).1.pos
  let m_mod : ℕ := 8 * P_ram
  let J_mod : Ideal (𝓞 F₃) := Ideal.span {(m_mod : 𝓞 F₃)}
  have hJ_mod_ne : J_mod ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h𝔓'_ne : 𝔓'₁ ≠ 𝔓'₂ := fun heq ↦ by
    have h1 := h𝔓'₁_over.over; rw [heq, ← h𝔓'₂_over.over] at h1
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator (HeightOneSpectrum.ext h1)
    rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen; exact hℓ_ne hgen
  let v2 : Fin 2 → HeightOneSpectrum (𝓞 F₃) | 0 => 𝔓'₁ | 1 => 𝔓'₂
  have hv2_inj : Function.Injective v2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (h𝔓'_ne hij)
    · exact False.elim (h𝔓'_ne hij.symm)
    · rfl
  have hnot_dvd_m : ∀ idx : Fin 2, (m_mod : 𝓞 F₃) ∉ (v2 idx).asIdeal := by
    have hchk : ∀ {ℓ : ℕ} (hℓ : ℓ.Prime) (hgt : 3 < ℓ) (hnot : ℓ ∉ S_ram_other)
        (u : HeightOneSpectrum (𝓞 F₃)), u.asIdeal.LiesOver (ratPrimePlace ℓ hℓ).asIdeal →
        (m_mod : 𝓞 F₃) ∉ u.asIdeal := by
      intro ℓ hℓ hgt hnot u hu hm
      have _ : u.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
        (liesOver_span_iff_liesOver_ratPrimePlace hℓ u.asIdeal).mpr hu
      have hmz : (m_mod : ℤ) ∈ Ideal.span {(ℓ : ℤ)} :=
        (Ideal.mem_of_liesOver u.asIdeal (Ideal.span {(ℓ : ℤ)}) (m_mod : ℤ)).mpr (by simpa using hm)
      have hdvd : ℓ ∣ 8 * P_ram := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hmz)
      rcases hℓ.dvd_mul.mp hdvd with h8 | hP
      · have h2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 from h8)
        have : ℓ = 2 := (Nat.prime_two.eq_one_or_self_of_dvd _ h2).resolve_left hℓ.ne_one
        omega
      · obtain ⟨r, hr_mem, hr_dvd⟩ := Prime.exists_mem_finset_dvd hℓ.prime hP
        have hr_prime := (hS_ram_prime r hr_mem).1
        exact hnot (((hr_prime.eq_one_or_self_of_dvd _ hr_dvd).resolve_left hℓ.ne_one) ▸ hr_mem)
    intro idx; fin_cases idx
    · exact hchk hℓ₁ hℓ₁_gt3 (fun h ↦ (hS_ram_prime ℓ₁ h).2.1 rfl) 𝔓'₁ h𝔓'₁_over
    · exact hchk hℓ₂ hℓ₂_gt3 (fun h ↦ (hS_ram_prime ℓ₂ h).2.2 rfl) 𝔓'₂ h𝔓'₂_over
  let J_crt : Fin 3 → Ideal (𝓞 F₃) | 0 => 𝔓'₁.asIdeal | 1 => 𝔓'₂.asIdeal | 2 => J_mod
  have hJ_ne : ∀ idx : Fin 3, J_crt idx ≠ ⊥ := fun idx ↦ by
    fin_cases idx
    · exact 𝔓'₁.ne_bot
    · exact 𝔓'₂.ne_bot
    · exact hJ_mod_ne
  have hJ_cop : Pairwise (Function.onFun IsCoprime J_crt) := by
    have hsnoc := quarticPairwiseIsCoprimeSnocSpan v2 hv2_inj hnot_dvd_m
    have heq : ∀ idx : Fin 3,
        J_crt idx = Fin.snoc (α := fun _ ↦ Ideal (𝓞 F₃)) (fun k ↦ (v2 k).asIdeal) J_mod idx :=
      fun idx ↦ by
        fin_cases idx
        · exact (Fin.snoc_castSucc (α := fun _ ↦ Ideal (𝓞 F₃)) J_mod
            (fun k ↦ (v2 k).asIdeal) 0).symm
        · exact (Fin.snoc_castSucc (α := fun _ ↦ Ideal (𝓞 F₃)) J_mod
            (fun k ↦ (v2 k).asIdeal) 1).symm
        · exact (Fin.snoc_last (α := fun _ ↦ Ideal (𝓞 F₃)) J_mod
            (fun k ↦ (v2 k).asIdeal)).symm
    intro i j hij; change IsCoprime (J_crt i) (J_crt j); rw [heq i, heq j]; exact hsnoc hij
  let r_crt : Fin 3 → 𝓞 F₃ | 0 => 0 | 1 => 0 | 2 => 1
  obtain ⟨c₀, hc₀_ne, hc₀_pos, hc₀_crt⟩ := exists_isTotallyPositive_crt J_crt hJ_ne hJ_cop r_crt
  have hc₀_0 : c₀ ∈ 𝔓'₁.asIdeal := by simpa [J_crt, r_crt] using hc₀_crt 0
  have hc₀_1 : c₀ ∈ 𝔓'₂.asIdeal := by simpa [J_crt, r_crt] using hc₀_crt 1
  have hc₀_2 : c₀ - 1 ∈ J_mod := hc₀_crt 2
  let I₀ : Ideal (𝓞 F₃) := 𝔓'₁.asIdeal * 𝔓'₂.asIdeal
  have hI₀_ne : I₀ ≠ ⊥ := mul_ne_zero 𝔓'₁.ne_bot 𝔓'₂.ne_bot
  have hcop_12 : IsCoprime 𝔓'₁.asIdeal 𝔓'₂.asIdeal := Ideal.isCoprime_iff_sup_eq.mpr (by
    by_contra hnt
    exact h𝔓'_ne (HeightOneSpectrum.ext
      ((𝔓'₁.isMaximal.eq_of_le hnt le_sup_left).trans
        (𝔓'₂.isMaximal.eq_of_le hnt le_sup_right).symm)))
  have hI₀_dvd : I₀ ∣ Ideal.span {c₀} := IsCoprime.mul_dvd hcop_12
    (Ideal.dvd_span_singleton.mpr hc₀_0) (Ideal.dvd_span_singleton.mpr hc₀_1)
  have hcop_J : Ideal.span {c₀} ⊔ J_mod = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_iff_exists.mpr
      ⟨c₀, Ideal.mem_span_singleton_self c₀, 1 - c₀,
        by simpa [neg_sub] using J_mod.neg_mem hc₀_2, by ring⟩)
  let S_bad : Finset ℕ := ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∪ S_ram_other
  obtain ⟨γ₀, 𝔔, hγ₀_ne, hγ₀_pos, hγ₀_congr, -, -, h𝔔_not_bad, hγ₀_span⟩ :=
    exists_totallyPositive_generator_mul_prime hc₀_ne hc₀_pos hJ_mod_ne hI₀_ne hI₀_dvd hcop_J S_bad
  let v_q : HeightOneSpectrum (𝓞 ℚ) := 𝔔.under (𝓞 ℚ)
  let q_aux : ℕ := Rat.HeightOneSpectrum.natGenerator v_q
  have hq_aux : q_aux.Prime := Rat.HeightOneSpectrum.prime_natGenerator v_q
  have hvp_eq_vq : ratPrimePlace q_aux hq_aux = v_q :=
    Rat.HeightOneSpectrum.primesEquiv.injective (by rw [primesEquiv_ratPrimePlace]; rfl)
  have h𝔔_over : 𝔔.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal :=
    ⟨by rw [hvp_eq_vq]; rfl⟩
  have h𝔔_span := (liesOver_span_iff_liesOver_ratPrimePlace hq_aux 𝔔.asIdeal).mpr h𝔔_over
  have hq_avoid : q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B := fun hmem ↦
    h𝔔_not_bad q_aux (Finset.mem_union_left _ hmem) h𝔔_span
  have hγ₀_mod : γ₀ - 1 ∈ J_mod := by
    rw [show γ₀ - 1 = (γ₀ - c₀) + (c₀ - 1) by ring]; exact J_mod.add_mem hγ₀_congr hc₀_2
  exact ⟨P_ram, q_aux, hq_aux, 𝔔, γ₀, rfl, hq_avoid, h𝔔_over, hγ₀_ne, hγ₀_pos, hγ₀_span,
    hγ₀_mod⟩

private lemma s3_kummer_unramified_and_other_ram
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    {ℓ₁ ℓ₂ q_aux : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux : q_aux.Prime)
    (hℓ₁_gt3 : 3 < ℓ₁) (hℓ₂_gt3 : 3 < ℓ₂) (hℓ₁_B : ℓ₁ ∉ B) (hℓ₂_B : ℓ₂ ∉ B)
    (hq_avoid : q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B)
    (K₆ F₃ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    [NumberField K₆] [NumberField F₃] [_root_.Algebra F₃ K₆] [IsScalarTower ℤ (𝓞 F₃) (𝓞 K₆)]
    (hK₆_2 : IsUnramifiedAtPrime K₆ 2) (hK₆_3 : IsUnramifiedAtPrime K₆ 3)
    (hK₆_B : ∀ p ∈ B, IsUnramifiedAtPrime K₆ p)
    (hK₆_other : ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ →
      IsUnramifiedAtPrime K₆ p ∨
        (∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 3))
    (σ : K₆ ≃ₐ[ℚ] K₆) (𝔓'₁ 𝔓'₂ 𝔔 : HeightOneSpectrum (𝓞 F₃))
    (h𝔓'₁_over : 𝔓'₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal)
    (h𝔓'₂_over : 𝔓'₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal)
    (h𝔔_over : 𝔔.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal)
    (P_ram : ℕ)
    (hP_ram_def : P_ram = ∏ p ∈
      ((NumberField.finite_ramifiedPrimes (K := K₆)).toFinset).filter (fun p ↦ p ≠ ℓ₁ ∧ p ≠ ℓ₂), p)
    (γ₀ : 𝓞 F₃) (hγ₀_span : Ideal.span {γ₀} = 𝔓'₁.asIdeal * 𝔓'₂.asIdeal * 𝔔.asIdeal)
    (hγ₀_mod : γ₀ - 1 ∈ Ideal.span {((8 * P_ram : ℕ) : 𝓞 F₃)})
    (α₀ α₁ : 𝓞 K₆)
    (hα₀_def : α₀ = (σ • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀) * ((σ ^ 2) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀))
    (hα₁_def : α₁ = ((σ ^ 2) • algebraMap (𝓞 F₃) (𝓞 K₆) γ₀) * algebraMap (𝓞 F₃) (𝓞 K₆) γ₀)
    {r₀ r₁ : SeparableClosure ℚ}
    (hr₀ : r₀ ^ 2 = ((α₀ : K₆) : SeparableClosure ℚ))
    (hr₁ : r₁ ^ 2 = ((α₁ : K₆) : SeparableClosure ℚ))
    (K₄ : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K₄] [IsGalois ℚ K₄] [NumberField K₄]
    (hK₄_eq : K₄ = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁) (hK₆K₄ : K₆ ≤ K₄) :
    (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
      (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
    (∀ (p : ℕ) (hp : p.Prime), p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
      IsUnramifiedAtPrime K₄ p ∨
        (∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 3)) := by
  classical
  let γ : 𝓞 K₆ := algebraMap (𝓞 F₃) (𝓞 K₆) γ₀
  let J_mod : Ideal (𝓞 K₆) := Ideal.span {((8 * P_ram : ℕ) : 𝓞 K₆)}
  have hγ_mod : γ - 1 ∈ J_mod := by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hγ₀_mod
    refine Ideal.mem_span_singleton.mpr ⟨algebraMap (𝓞 F₃) (𝓞 K₆) k, ?_⟩
    have hmap := congrArg (algebraMap (𝓞 F₃) (𝓞 K₆)) hk
    rw [map_sub, map_one, map_mul, map_natCast] at hmap; exact hmap
  have hJ_mod_inv : ∀ g : K₆ ≃ₐ[ℚ] K₆, g • J_mod = J_mod := fun g ↦ by
    have hP_fix : ∀ τ : K₆ ≃ₐ[ℚ] K₆,
        τ • (((8 * P_ram : ℕ) : 𝓞 K₆)) = (((8 * P_ram : ℕ) : 𝓞 K₆)) := fun τ ↦ by
      apply NumberField.RingOfIntegers.ext
      change τ (((8 * P_ram : ℕ) : K₆)) = (((8 * P_ram : ℕ) : K₆))
      exact map_natCast τ (8 * P_ram)
    ext z; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simp only [J_mod, Ideal.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨g • a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨g⁻¹ • a, ?_⟩⟩
    · have h1 := congrArg (g • ·) ha; rw [smul_inv_smul, smul_mul', hP_fix g] at h1; exact h1
    · have h1 := congrArg (g⁻¹ • ·) ha; rw [smul_mul', hP_fix g⁻¹] at h1; exact h1
  have hα₀_mod : α₀ - 1 ∈ J_mod := by
    have h1 : σ • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ).mpr hγ_mod
      rwa [hJ_mod_inv σ, smul_sub, smul_one] at hm
    have h2 : (σ ^ 2) • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ ^ 2).mpr hγ_mod
      rwa [hJ_mod_inv (σ ^ 2), smul_sub, smul_one] at hm
    rw [hα₀_def, show (σ • γ) * ((σ ^ 2) • γ) - 1 =
      (σ • γ - 1) * ((σ ^ 2) • γ) + ((σ ^ 2) • γ - 1) by ring]
    exact J_mod.add_mem (J_mod.mul_mem_right _ h1) h2
  have hα₁_mod : α₁ - 1 ∈ J_mod := by
    have h2 : (σ ^ 2) • γ - 1 ∈ J_mod := by
      have hm := Ideal.smul_mem_pointwise_smul_iff (a := σ ^ 2).mpr hγ_mod
      rwa [hJ_mod_inv (σ ^ 2), smul_sub, smul_one] at hm
    rw [hα₁_def, show ((σ ^ 2) • γ) * γ - 1 = ((σ ^ 2) • γ - 1) * γ + (γ - 1) by ring]
    exact J_mod.add_mem (J_mod.mul_mem_right _ h2) hγ_mod
  have h8_le : J_mod ≤ Ideal.span {(8 : 𝓞 K₆)} :=
    Ideal.span_singleton_le_span_singleton.mpr ⟨(P_ram : 𝓞 K₆), by simp [Nat.cast_mul]⟩
  have hK₄_unr2 : IsUnramifiedAtPrime K₄ 2 :=
    hK₄_eq ▸ quarticBiquadraticUnramifiedAtTwo K₆ hK₆_2 α₀ α₁
      (h8_le hα₀_mod) (h8_le hα₁_mod) hr₀ hr₁
  have hγ_unit : ∀ {p : ℕ} (hp : p.Prime), p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
      ∀ (𝔭 : Ideal (𝓞 K₆)), 𝔭.IsPrime → 𝔭.LiesOver (Ideal.span {(p : ℤ)}) →
        ∀ g : K₆ ≃ₐ[ℚ] K₆, g • γ ∉ 𝔭 := by
    intro p hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 h𝔭_over g hmem
    have _ : 𝔭.IsPrime := h𝔭; have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := h𝔭_over
    have hg_mem : γ ∈ g⁻¹ • 𝔭 := by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; exact hmem
    let Q_F₃ : Ideal (𝓞 F₃) := (g⁻¹ • 𝔭).under (𝓞 F₃)
    have hQ_prime : Q_F₃.IsPrime := Ideal.IsPrime.under (𝓞 F₃) (g⁻¹ • 𝔭)
    have hQ_over : Q_F₃.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
      change Ideal.span {(p : ℤ)} = ((g⁻¹ • 𝔭).under (𝓞 F₃)).under ℤ
      rw [Ideal.under_under]
      exact (inferInstance : (g⁻¹ • 𝔭).LiesOver (Ideal.span {(p : ℤ)})).over⟩
    have hQ_vp := (liesOver_span_iff_liesOver_ratPrimePlace hp Q_F₃).mp hQ_over
    have hspan_le : 𝔓'₁.asIdeal * 𝔓'₂.asIdeal * 𝔔.asIdeal ≤ Q_F₃ := by
      rw [← hγ₀_span, Ideal.span_singleton_le_iff_mem]; exact hg_mem
    have hnot_over : ∀ {r : ℕ} (hr : r.Prime) (u : HeightOneSpectrum (𝓞 F₃)),
        u.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal → u.asIdeal ≤ Q_F₃ → p = r := by
      intro r hr u hu hle
      have heq_u := u.isMaximal.eq_of_le hQ_prime.ne_top hle
      have hover_eq : (ratPrimePlace p hp).asIdeal = (ratPrimePlace r hr).asIdeal := by
        rw [hQ_vp.over, ← heq_u, ← hu.over]
      have hgen := congrArg Rat.HeightOneSpectrum.natGenerator (HeightOneSpectrum.ext hover_eq)
      rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    rcases hQ_prime.mul_le.mp hspan_le with h12 | hq
    · rcases hQ_prime.mul_le.mp h12 with h1 | h2
      · exact hpℓ₁ (hnot_over hℓ₁ 𝔓'₁ h𝔓'₁_over h1)
      · exact hpℓ₂ (hnot_over hℓ₂ 𝔓'₂ h𝔓'₂_over h2)
    · exact hpq (hnot_over hq_aux 𝔔 h𝔔_over hq)
  have hK₄_unr_odd : ∀ {p : ℕ} (hp : p.Prime),
      p ≠ 2 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux → IsUnramifiedAtPrime K₆ p →
      IsUnramifiedAtPrime K₄ p := fun hp hp2 hpℓ₁ hpℓ₂ hpq hK₆p ↦
    hK₄_eq ▸ quarticBiquadraticUnramifiedAtOddUnit K₆ hp hp2 hK₆p α₀ α₁
      (fun 𝔭 h𝔭 hover ↦ by
        rw [hα₀_def]; exact h𝔭.mul_notMem
          (hγ_unit hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover σ) (hγ_unit hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover (σ ^ 2)))
      (fun 𝔭 h𝔭 hover ↦ by
        rw [hα₁_def]; exact h𝔭.mul_notMem
          (hγ_unit hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover (σ ^ 2))
          (by simpa using hγ_unit hp hpℓ₁ hpℓ₂ hpq 𝔭 h𝔭 hover 1))
      hr₀ hr₁
  have hK₄_unr3 : IsUnramifiedAtPrime K₄ 3 :=
    hK₄_unr_odd Nat.prime_three (by decide) (by omega) (by omega)
      (fun h ↦ hq_avoid (by simp [h])) hK₆_3
  have hK₄_unrB : ∀ p ∈ B, IsUnramifiedAtPrime K₄ p := fun p hpB ↦
    hK₄_unr_odd (hB_prime p hpB) (hB_odd p hpB)
      (fun h ↦ hℓ₁_B (h ▸ hpB)) (fun h ↦ hℓ₂_B (h ▸ hpB))
      (fun h ↦ hq_avoid (Finset.mem_union_right _ (h ▸ hpB))) (hK₆_B p hpB)
  refine ⟨⟨hK₄_unr2, hK₄_unr3, hK₄_unrB⟩, fun p hp hp2 hp3 hpℓ₁ hpℓ₂ hpq ↦ ?_⟩
  rcases hK₆_other p hp hp2 hp3 hpℓ₁ hpℓ₂ with hK₆p | hK₆_e3
  · exact Or.inl (hK₄_unr_odd hp hp2 hpℓ₁ hpℓ₂ hpq hK₆p)
  · by_cases hK₆p : IsUnramifiedAtPrime K₆ p
    · exact Or.inl (hK₄_unr_odd hp hp2 hpℓ₁ hpℓ₂ hpq hK₆p)
    · right
      let _ : _root_.Algebra K₆ K₄ := (IntermediateField.inclusion hK₆K₄).toAlgebra
      have _ : IsScalarTower ℤ (𝓞 K₆) (𝓞 K₄) :=
        IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
      have hp_ram : p ∈ ((NumberField.finite_ramifiedPrimes (K := K₆)).toFinset).filter
          (fun r ↦ r ≠ ℓ₁ ∧ r ≠ ℓ₂) := Finset.mem_filter.mpr ⟨by
        rw [Set.Finite.mem_toFinset, NumberField.mem_ramifiedPrimes_iff, ← isUnramifiedAtPrime_iff]
        exact ⟨hp, hK₆p⟩, hpℓ₁, hpℓ₂⟩
      intro w hw_over
      have hJmod_le : ∀ u : HeightOneSpectrum (𝓞 K₆),
          u.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal →
          α₀ - 1 ∈ u.asIdeal ∧ α₁ - 1 ∈ u.asIdeal := by
        intro u hu
        have _ : u.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
          (liesOver_span_iff_liesOver_ratPrimePlace hp u.asIdeal).mpr hu
        have hle : J_mod ≤ u.asIdeal := by
          rw [Ideal.span_singleton_le_iff_mem]
          obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem id hp_ram
          have hp_mem : (p : 𝓞 K₆) ∈ u.asIdeal := by
            simpa using (Ideal.mem_of_liesOver u.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
              (Ideal.subset_span (Set.mem_singleton _))
          have hdecomp : ((8 * P_ram : ℕ) : 𝓞 K₆) = (p : 𝓞 K₆) * (8 * (k : 𝓞 K₆)) := by
            have hprod : ∏ r ∈ ((NumberField.finite_ramifiedPrimes (K := K₆)).toFinset).filter
                (fun r ↦ r ≠ ℓ₁ ∧ r ≠ ℓ₂), r = p * k := hk
            rw [hP_ram_def, hprod]
            simp [Nat.cast_mul, mul_left_comm]
          change ((8 * P_ram : ℕ) : 𝓞 K₆) ∈ u.asIdeal
          rw [hdecomp]; exact u.asIdeal.mul_mem_right _ hp_mem
        exact ⟨hle hα₀_mod, hle hα₁_mod⟩
      obtain ⟨hu_vp, he_wK, -, -⟩ :=
        quarticBiquadraticSplitsAbovePrime K₆ α₀ α₁ hr₀ hr₁ K₄ hK₆K₄ hK₄_eq hp hp2 hJmod_le w
      have _ : w.asIdeal.LiesOver (w.under (𝓞 K₆)).asIdeal := ⟨rfl⟩
      have _ : (w.under (𝓞 K₆)).asIdeal.LiesOver (ratPrimePlace p hp).asIdeal := hu_vp
      have _ : (w.under (𝓞 K₆)).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        (liesOver_span_iff_liesOver_ratPrimePlace hp _).mpr hu_vp
      have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        (liesOver_span_iff_liesOver_ratPrimePlace hp _).mpr hw_over
      rw [Ideal.ramificationIdx_tower (R := ℤ) (w.under (𝓞 K₆)).asIdeal w.asIdeal,
        hK₆_e3 (w.under (𝓞 K₆)), he_wK, mul_one]

private lemma isTotallyPositive_algHom_image
    {E K : Type*} [Field E] [Field K]
    (f : E →+* K) {x : E} (hx : NumberField.IsTotallyPositive x) :
    NumberField.IsTotallyPositive (f x) := by
  rw [NumberField.isTotallyPositive_iff]; intro w hw
  let φ : E →+* ℂ := w.embedding.comp f
  let wE : NumberField.InfinitePlace E := NumberField.InfinitePlace.mk φ
  have hreal_φ : NumberField.ComplexEmbedding.IsReal φ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]; ext y
    exact RingHom.congr_fun
      (NumberField.ComplexEmbedding.isReal_iff.mp (NumberField.InfinitePlace.isReal_iff.mp hw))
      (f y)
  have hwE : wE.IsReal := NumberField.InfinitePlace.isReal_mk_iff.mpr hreal_φ
  have heq : NumberField.InfinitePlace.embedding_of_isReal hw (f x) =
      NumberField.InfinitePlace.embedding_of_isReal hwE x := by
    apply Complex.ofReal_injective
    rw [NumberField.InfinitePlace.embedding_of_isReal_apply,
      NumberField.InfinitePlace.embedding_of_isReal_apply,
      NumberField.InfinitePlace.embedding_mk_eq_of_isReal hreal_φ]
    rfl
  rw [heq]; exact NumberField.isTotallyPositive_iff.mp hx wE hwE

private lemma s3_build_biquadratic_galois
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    [NumberField K₆] (hK₆_real : IsTotallyReal K₆)
    (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    (γ : 𝓞 K₆) (hγ_pos : NumberField.IsTotallyPositive (γ : K₆))
    (hτ₀_γ : (e₆.symm s3SwapPerm) • γ = γ) :
    ∃ (α₀ α₁ : 𝓞 K₆) (r₀ r₁ : SeparableClosure ℚ)
      (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (_ : K₆ ≤ K₄)
      (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄),
      α₀ = ((e₆.symm s3CyclePerm) • γ) * (((e₆.symm s3CyclePerm) ^ 2) • γ) ∧
      α₁ = (((e₆.symm s3CyclePerm) ^ 2) • γ) * γ ∧
      K₄ = quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁ ∧
      r₀ ^ 2 = ((α₀ : K₆) : SeparableClosure ℚ) ∧
      r₁ ^ 2 = ((α₁ : K₆) : SeparableClosure ℚ) ∧
      (α₀ : K₆) ≠ 0 ∧ (((e₆.symm s3CyclePerm) • γ : 𝓞 K₆) : K₆) ≠ 0 ∧
      (e₆.symm s3CyclePerm) (α₀ : K₆) = (α₁ : K₆) ∧
      IsTotallyReal K₄ := by
  let σ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3CyclePerm
  let τ₀ : K₆ ≃ₐ[ℚ] K₆ := e₆.symm s3SwapPerm
  have hrel := s3_perm_relations
  have hσ_cube : σ ^ 3 = 1 := e₆.injective (by
    rw [map_pow, map_one, e₆.apply_symm_apply]; exact hrel.1)
  have hτ₀σ : τ₀ * σ = σ ^ 2 * τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply]
    exact hrel.2.2.2.2.2.1)
  have hτ₀σ2 : τ₀ * σ ^ 2 = σ * τ₀ := e₆.injective (by
    rw [map_mul, map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply]
    exact hrel.2.2.2.2.2.2.1)
  have hS₃_elts : ∀ g : K₆ ≃ₐ[ℚ] K₆,
      g = 1 ∨ g = σ ∨ g = σ ^ 2 ∨ g = τ₀ ∨ g = σ * τ₀ ∨ g = σ ^ 2 * τ₀ := fun g ↦ by
    rcases s3_perm_six_elts (e₆ g) with h | h | h | h | h | h
    · exact Or.inl (e₆.injective (h.trans (map_one e₆).symm))
    · exact Or.inr (Or.inl (e₆.injective (h.trans (e₆.apply_symm_apply _).symm)))
    · exact Or.inr (Or.inr (Or.inl (e₆.injective
        (h.trans (by rw [map_pow, e₆.apply_symm_apply])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (e₆.injective (h.trans (e₆.apply_symm_apply _).symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (e₆.injective
        (h.trans (by rw [map_mul, e₆.apply_symm_apply, e₆.apply_symm_apply])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e₆.injective
        (h.trans (by rw [map_mul, map_pow, e₆.apply_symm_apply, e₆.apply_symm_apply])))))))
  have hg_pos : ∀ g : K₆ ≃ₐ[ℚ] K₆, NumberField.IsTotallyPositive ((g • γ : 𝓞 K₆) : K₆) :=
    fun g ↦ isTotallyPositive_algHom_image g.toRingHom hγ_pos
  let α₀ : 𝓞 K₆ := (σ • γ) * ((σ ^ 2) • γ)
  let α₁ : 𝓞 K₆ := ((σ ^ 2) • γ) * γ
  let α₂ : 𝓞 K₆ := γ * (σ • γ)
  have hα₀_pos : NumberField.IsTotallyPositive (α₀ : K₆) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hc : (α₀ : K₆) = ((σ • γ : 𝓞 K₆) : K₆) * (((σ ^ 2) • γ : 𝓞 K₆) : K₆) := rfl
    rw [hc, map_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (hg_pos σ) w hw)
      (NumberField.isTotallyPositive_iff.mp (hg_pos (σ ^ 2)) w hw)
  have hα₁_pos : NumberField.IsTotallyPositive (α₁ : K₆) := by
    rw [NumberField.isTotallyPositive_iff]; intro w hw
    have hc : (α₁ : K₆) = (((σ ^ 2) • γ : 𝓞 K₆) : K₆) * (γ : K₆) := rfl
    rw [hc, map_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp (hg_pos (σ ^ 2)) w hw)
      (NumberField.isTotallyPositive_iff.mp hγ_pos w hw)
  have hpos_nz : ∀ {z : K₆}, NumberField.IsTotallyPositive z → z ≠ 0 := fun hz h0 ↦ by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K₆))
    have hlt := NumberField.isTotallyPositive_iff.mp hz w ((isTotallyReal_iff K₆).mp hK₆_real w)
    rw [h0, map_zero] at hlt; exact lt_irrefl 0 hlt
  have hα₀_ne : (α₀ : K₆) ≠ 0 := hpos_nz hα₀_pos
  have hα₁_ne : (α₁ : K₆) ≠ 0 := hpos_nz hα₁_pos
  have hπ_ne : ((σ • γ : 𝓞 K₆) : K₆) ≠ 0 := hpos_nz (hg_pos σ)
  obtain ⟨r₀, hr₀⟩ := quarticExistsSqrtSepClosure K₆ hα₀_ne
  obtain ⟨r₁, hr₁⟩ := quarticExistsSqrtSepClosure K₆ hα₁_ne
  have _ : FiniteDimensional ℚ (quarticQuadExt K₆ r₀) := (quarticQuadStepProps K₆ hr₀).1
  have _ : FiniteDimensional ℚ (quarticQuadExt K₆ r₁) := (quarticQuadStepProps K₆ hr₁).1
  let K₄ : IntermediateField ℚ (SeparableClosure ℚ) :=
    quarticQuadExt K₆ r₀ ⊔ quarticQuadExt K₆ r₁
  have _ : FiniteDimensional ℚ K₄ :=
    finiteDimensional_sup (quarticQuadExt K₆ r₀) (quarticQuadExt K₆ r₁)
  have hK₆K₄ : K₆ ≤ K₄ :=
    (le_quarticQuadExt K₆ r₀).trans (le_sup_left : quarticQuadExt K₆ r₀ ≤ K₄)
  have hK₄_real : IsTotallyReal K₄ :=
    isTotallyReal_sup (isTotallyReal_adjoin_sqrt K₆ hK₆_real hα₀_pos hr₀)
      (isTotallyReal_adjoin_sqrt K₆ hK₆_real hα₁_pos hr₁)
  let s_norm : K₆ := (γ : K₆) * σ (γ : K₆) * (σ ^ 2) (γ : K₆)
  have hα₀_coe : (α₀ : K₆) = σ (γ : K₆) * (σ ^ 2) (γ : K₆) := rfl
  have hα₁_coe : (α₁ : K₆) = (σ ^ 2) (γ : K₆) * (γ : K₆) := rfl
  have hα₂_coe : (α₂ : K₆) = (γ : K₆) * σ (γ : K₆) := rfl
  have hprod_sq : (α₀ : K₆) * (α₁ : K₆) * (α₂ : K₆) = s_norm ^ 2 := by
    rw [hα₀_coe, hα₁_coe, hα₂_coe]; dsimp [s_norm]; ring
  have hσ3_γ : σ ((σ ^ 2) (γ : K₆)) = (γ : K₆) := by
    change (σ * σ ^ 2) (γ : K₆) = _; rw [← pow_succ', hσ_cube, AlgEquiv.one_apply]
  have hσ_0 : σ (α₀ : K₆) = (α₁ : K₆) := by rw [hα₀_coe, hα₁_coe, map_mul, hσ3_γ]; rfl
  have hσ_1 : σ (α₁ : K₆) = (α₂ : K₆) := by rw [hα₁_coe, hα₂_coe, map_mul, hσ3_γ]
  have hσ_2 : σ (α₂ : K₆) = (α₀ : K₆) := by rw [hα₂_coe, hα₀_coe, map_mul]; rfl
  have hτ₀_γK : τ₀ (γ : K₆) = (γ : K₆) := congrArg Subtype.val hτ₀_γ
  have hτ₀_σγ : τ₀ (σ (γ : K₆)) = (σ ^ 2) (γ : K₆) := by
    change (τ₀ * σ) (γ : K₆) = _; rw [hτ₀σ]; change (σ ^ 2) (τ₀ (γ : K₆)) = _; rw [hτ₀_γK]
  have hτ₀_σ2γ : τ₀ ((σ ^ 2) (γ : K₆)) = σ (γ : K₆) := by
    change (τ₀ * σ ^ 2) (γ : K₆) = _; rw [hτ₀σ2]; change σ (τ₀ (γ : K₆)) = _; rw [hτ₀_γK]
  have hτ₀_0 : τ₀ (α₀ : K₆) = (α₀ : K₆) := by
    rw [hα₀_coe, map_mul, hτ₀_σγ, hτ₀_σ2γ, mul_comm]
  have hτ₀_1 : τ₀ (α₁ : K₆) = (α₂ : K₆) := by
    rw [hα₁_coe, hα₂_coe, map_mul, hτ₀_σ2γ, hτ₀_γK, mul_comm]
  have hτ₀_2 : τ₀ (α₂ : K₆) = (α₁ : K₆) := by
    rw [hα₂_coe, hα₁_coe, map_mul, hτ₀_γK, hτ₀_σγ, mul_comm]
  have horb_K₆ : ∀ (g : K₆ ≃ₐ[ℚ] K₆) (a : K₆),
      (a = (α₀ : K₆) ∨ a = (α₁ : K₆) ∨ a = (α₂ : K₆)) →
      (g a = (α₀ : K₆) ∨ g a = (α₁ : K₆) ∨ g a = (α₂ : K₆)) := by
    have horb_σ : ∀ a : K₆, (a = (α₀ : K₆) ∨ a = (α₁ : K₆) ∨ a = (α₂ : K₆)) →
        (σ a = (α₀ : K₆) ∨ σ a = (α₁ : K₆) ∨ σ a = (α₂ : K₆)) := by
      rintro a (rfl | rfl | rfl)
      · exact Or.inr (Or.inl hσ_0)
      · exact Or.inr (Or.inr hσ_1)
      · exact Or.inl hσ_2
    have horb_τ₀ : ∀ a : K₆, (a = (α₀ : K₆) ∨ a = (α₁ : K₆) ∨ a = (α₂ : K₆)) →
        (τ₀ a = (α₀ : K₆) ∨ τ₀ a = (α₁ : K₆) ∨ τ₀ a = (α₂ : K₆)) := by
      rintro a (rfl | rfl | rfl)
      · exact Or.inl hτ₀_0
      · exact Or.inr (Or.inr hτ₀_1)
      · exact Or.inr (Or.inl hτ₀_2)
    intro g a ha
    rcases hS₃_elts g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact horb_σ a ha
    · exact horb_σ (σ a) (horb_σ a ha)
    · exact horb_τ₀ a ha
    · exact horb_σ (τ₀ a) (horb_τ₀ a ha)
    · exact horb_σ (σ (τ₀ a)) (horb_σ (τ₀ a) (horb_τ₀ a ha))
  have hgal : IsGalois ℚ K₄ :=
    quarticBiquadraticIsGalois K₆ (α₀ : K₆) (α₁ : K₆) (α₂ : K₆) s_norm
      hα₀_ne hα₁_ne hprod_sq horb_K₆ hr₀ hr₁
  exact ⟨α₀, α₁, r₀, r₁, K₄, hK₆K₄, inferInstance, hgal, rfl, rfl, rfl, hr₀, hr₁,
    hα₀_ne, hπ_ne, hσ_0, hK₄_real⟩

/-! ### 2. Pair Valuation Evaluation in `F₃` and Main Theorem -/

private lemma s3_f3_valuations_at_ell_pair
    {F₃ : Type*} [Field F₃] [NumberField F₃]
    {ℓ₁ ℓ₂ q_aux : ℕ} (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hq_aux : q_aux.Prime)
    (hℓ_ne : ℓ₁ ≠ ℓ₂) (hℓ₁_ne_q : ℓ₁ ≠ q_aux) (hℓ₂_ne_q : ℓ₂ ≠ q_aux)
    (𝔓₁ 𝔓'₁ 𝔓₂ 𝔓'₂ 𝔔 : HeightOneSpectrum (𝓞 F₃))
    (h𝔓₁_over : 𝔓₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal)
    (h𝔓'₁_over : 𝔓'₁.asIdeal.LiesOver (ratPrimePlace ℓ₁ hℓ₁).asIdeal)
    (h𝔓₂_over : 𝔓₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal)
    (h𝔓'₂_over : 𝔓'₂.asIdeal.LiesOver (ratPrimePlace ℓ₂ hℓ₂).asIdeal)
    (h𝔔_over : 𝔔.asIdeal.LiesOver (ratPrimePlace q_aux hq_aux).asIdeal)
    (h𝔓₁_ne : 𝔓₁ ≠ 𝔓'₁) (h𝔓₂_ne : 𝔓₂ ≠ 𝔓'₂)
    {γ₀ : 𝓞 F₃} (hγ₀_ne : γ₀ ≠ 0)
    (hγ₀_span : Ideal.span {γ₀} = 𝔓'₁.asIdeal * 𝔓'₂.asIdeal * 𝔔.asIdeal) :
    𝔓₁.intValuation γ₀ = 1 ∧ 𝔓'₁.intValuation γ₀ = WithZero.exp (-1 : ℤ) ∧
      𝔓₂.intValuation γ₀ = 1 ∧ 𝔓'₂.intValuation γ₀ = WithZero.exp (-1 : ℤ) := by
  have hne_of_rat : ∀ {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime), p₁ ≠ p₂ →
      ∀ (u₁ u₂ : HeightOneSpectrum (𝓞 F₃)),
        u₁.asIdeal.LiesOver (ratPrimePlace p₁ hp₁).asIdeal →
        u₂.asIdeal.LiesOver (ratPrimePlace p₂ hp₂).asIdeal → u₁ ≠ u₂ :=
    fun hp₁ hp₂ hne u₁ u₂ hu₁ hu₂ heq ↦ by
      have h1 := hu₁.over; rw [heq, ← hu₂.over] at h1
      have hgen := congrArg Rat.HeightOneSpectrum.natGenerator (HeightOneSpectrum.ext h1)
      rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen; exact hne hgen
  have hval_unit : ∀ (u : HeightOneSpectrum (𝓞 F₃)),
      u ≠ 𝔓'₁ → u ≠ 𝔓'₂ → u ≠ 𝔔 → u.intValuation γ₀ = 1 := fun u hu1 hu2 huq ↦ by
    rw [u.intValuation_eq_one_iff]; intro hmem
    have hle : 𝔓'₁.asIdeal * 𝔓'₂.asIdeal * 𝔔.asIdeal ≤ u.asIdeal := by
      rw [← hγ₀_span, Ideal.span_singleton_le_iff_mem]; exact hmem
    rcases u.isPrime.mul_le.mp hle with h12 | hq
    · rcases u.isPrime.mul_le.mp h12 with h1 | h2
      · exact hu1 (HeightOneSpectrum.ext (𝔓'₁.isMaximal.eq_of_le u.isPrime.ne_top h1).symm)
      · exact hu2 (HeightOneSpectrum.ext (𝔓'₂.isMaximal.eq_of_le u.isPrime.ne_top h2).symm)
    · exact huq (HeightOneSpectrum.ext (𝔔.isMaximal.eq_of_le u.isPrime.ne_top hq).symm)
  refine ⟨
    hval_unit 𝔓₁ h𝔓₁_ne (hne_of_rat hℓ₁ hℓ₂ hℓ_ne 𝔓₁ 𝔓'₂ h𝔓₁_over h𝔓'₂_over)
      (hne_of_rat hℓ₁ hq_aux hℓ₁_ne_q 𝔓₁ 𝔔 h𝔓₁_over h𝔔_over),
    s3_intValuation_prod_primes_single hγ₀_ne 𝔓'₁ 𝔓'₂ 𝔔
      (hne_of_rat hℓ₁ hℓ₂ hℓ_ne 𝔓'₁ 𝔓'₂ h𝔓'₁_over h𝔓'₂_over)
      (hne_of_rat hℓ₁ hq_aux hℓ₁_ne_q 𝔓'₁ 𝔔 h𝔓'₁_over h𝔔_over) hγ₀_span,
    hval_unit 𝔓₂ (hne_of_rat hℓ₂ hℓ₁ hℓ_ne.symm 𝔓₂ 𝔓'₁ h𝔓₂_over h𝔓'₁_over) h𝔓₂_ne
      (hne_of_rat hℓ₂ hq_aux hℓ₂_ne_q 𝔓₂ 𝔔 h𝔓₂_over h𝔔_over),
    s3_intValuation_prod_primes_single hγ₀_ne 𝔓'₂ 𝔓'₁ 𝔔
      (hne_of_rat hℓ₂ hℓ₁ hℓ_ne.symm 𝔓'₂ 𝔓'₁ h𝔓'₂_over h𝔓'₁_over)
      (hne_of_rat hℓ₂ hq_aux hℓ₂_ne_q 𝔓'₂ 𝔔 h𝔓'₂_over h𝔔_over)
      (by rw [hγ₀_span, mul_comm 𝔓'₁.asIdeal 𝔓'₂.asIdeal])⟩

/-- **Quartic Kummer realization over `S₃`** (`S₃ → S₄` over `ℚ`): given a finite set `B` of odd
primes, two distinct primes `ℓ₁, ℓ₂ > 3` outside `B` with `ℓᵢ % 4 = 3`, a quadratic Galois
extension `E₂ / ℚ` in which `ℓ₁, ℓ₂` ramify with `(e, f) = (2, 1)`, and a totally real Galois
`S₃`-extension `K₆ / ℚ` containing `E₂` that is unramified at `2`, `3`, and `B`, splits completely
over `E₂` above `ℓ₁, ℓ₂`, and has ramification index `3` at every other ramified prime, there exist
an auxiliary prime `q_aux ∉ {2, 3, ℓ₁, ℓ₂} ∪ B` and a totally real Galois `S₄`-extension
`K₄ / ℚ` containing `K₆` (compatible with `TauCeti.symmetricGroupFourMatchingHom`), unramified at
`2`, `3`, and `B`, having ramification index `3` at any ramified prime outside
`{2, 3, ℓ₁, ℓ₂, q_aux}`, and having `e = 4` and local degree `8` above both `ℓ₁` and `ℓ₂`. -/
theorem exists_quartic_kummer_over_s3
    (B : Finset ℕ) (hB_prime : ∀ p ∈ B, p.Prime) (hB_odd : ∀ p ∈ B, p ≠ 2)
    (ℓ₁ ℓ₂ : ℕ) (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime) (hℓ_ne : ℓ₁ ≠ ℓ₂)
    (hℓ₁_gt3 : 3 < ℓ₁) (hℓ₂_gt3 : 3 < ℓ₂)
    (hℓ₁_B : ℓ₁ ∉ B) (hℓ₂_B : ℓ₂ ∉ B)
    (hℓ₁_mod4 : ℓ₁ % 4 = 3) (hℓ₂_mod4 : ℓ₂ % 4 = 3)
    (E₂ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E₂]
    (_hE₂_deg : Module.finrank ℚ E₂ = 2)
    (hE₂_ell : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
      ∀ (w : HeightOneSpectrum (𝓞 E₂)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx ℤ = 2 ∧ w.asIdeal.inertiaDeg ℤ = 1)
    (K₆ : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K₆] [IsGalois ℚ K₆]
    (hE₂K₆ : E₂ ≤ K₆) (hK₆_real : IsTotallyReal K₆)
    (e₆ : (K₆ ≃ₐ[ℚ] K₆) ≃* Equiv.Perm (Fin 3))
    (hK₆_2 : IsUnramifiedAtPrime K₆ 2) (hK₆_3 : IsUnramifiedAtPrime K₆ 3)
    (hK₆_B : ∀ p ∈ B, IsUnramifiedAtPrime K₆ p)
    (hK₆_ell_split : ∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
      let _ : _root_.Algebra E₂ K₆ := (IntermediateField.inclusion hE₂K₆).toAlgebra
      let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
      let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
      ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
        w.asIdeal.ramificationIdx (𝓞 E₂) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 E₂) = 1)
    (hK₆_other_ram : ∀ (p : ℕ) (hp : p.Prime),
      p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ →
        IsUnramifiedAtPrime K₆ p ∨
        (let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
         ∀ (w : HeightOneSpectrum (𝓞 K₆)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
           w.asIdeal.ramificationIdx ℤ = 3)) :
    ∃ (q_aux : ℕ) (_ : q_aux.Prime)
      (K₄ : IntermediateField ℚ (SeparableClosure ℚ)) (hK₆K₄ : K₆ ≤ K₄)
      (_ : FiniteDimensional ℚ K₄) (_ : IsGalois ℚ K₄)
      (e₄ : (K₄ ≃ₐ[ℚ] K₄) ≃* Equiv.Perm (Fin 4)),
      q_aux ∉ ({2, 3, ℓ₁, ℓ₂} : Finset ℕ) ∪ B ∧
      IsTotallyReal K₄ ∧
      (∀ σ : K₄ ≃ₐ[ℚ] K₄,
        TauCeti.symmetricGroupFourMatchingHom (e₄ σ) =
          e₆ ((IntermediateField.inclusion hK₆K₄).restrictNormalHom σ)) ∧
      (IsUnramifiedAtPrime K₄ 2 ∧ IsUnramifiedAtPrime K₄ 3 ∧
        (∀ p ∈ B, IsUnramifiedAtPrime K₄ p)) ∧
      (∀ (p : ℕ) (hp : p.Prime),
        p ≠ 2 → p ≠ 3 → p ≠ ℓ₁ → p ≠ ℓ₂ → p ≠ q_aux →
          IsUnramifiedAtPrime K₄ p ∨
          (let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
           ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
             w.asIdeal.ramificationIdx ℤ = 3)) ∧
      (∀ p ∈ ({ℓ₁, ℓ₂} : Finset ℕ), ∀ (hp : p.Prime),
        let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
        ∀ (w : HeightOneSpectrum (𝓞 K₄)) [w.asIdeal.LiesOver (ratPrimePlace p hp).asIdeal],
          w.asIdeal.ramificationIdx ℤ = 4 ∧
          Module.finrank ((ratPrimePlace p hp).adicCompletion ℚ) (w.adicCompletion K₄) = 8) := by
  let _ : NumberField E₂ := NumberField.of_module_finite ℚ E₂
  let _ : NumberField K₆ := NumberField.of_module_finite ℚ K₆
  have hτ₀_sq : (e₆.symm s3SwapPerm) ^ 2 = 1 :=
    e₆.injective (by rw [map_pow, map_one, e₆.apply_symm_apply]; exact s3_perm_relations.2.2.2.1)
  obtain ⟨F₃, hF₃K₆, hfinF₃, hF₃_fix, hτ₀_fix_int, hτ₀_desc, hgal_F₃_elts⟩ :=
    s3_f3_subfield_setup K₆ (e₆.symm s3SwapPerm) hτ₀_sq
  have _ : FiniteDimensional ℚ F₃ := hfinF₃
  let _ : _root_.Algebra F₃ K₆ := (IntermediateField.inclusion hF₃K₆).toAlgebra
  have _ : IsScalarTower ℚ F₃ K₆ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : NumberField F₃ := NumberField.of_module_finite ℚ F₃
  have _ : IsScalarTower ℤ (𝓞 F₃) (𝓞 K₆) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  obtain ⟨𝔭₁, h𝔭₁_over, h𝔓₁_over, h𝔓'₁_over, he_𝔭₁, hf_𝔭₁, hτ₀_𝔭₁,
      h𝔓₁_ne, h𝔓'₁_eq, he_𝔭₁F, he_σ𝔭₁F, he_σ2𝔭₁F⟩ :=
    s3_prime_f3_decomposition E₂ K₆ F₃ hE₂K₆ e₆ hF₃_fix hgal_F₃_elts hℓ₁
      (hE₂_ell ℓ₁ (Finset.mem_insert_self _ _) hℓ₁)
      (hK₆_ell_split ℓ₁ (Finset.mem_insert_self _ _) hℓ₁)
  obtain ⟨𝔭₂, h𝔭₂_over, h𝔓₂_over, h𝔓'₂_over, he_𝔭₂, hf_𝔭₂, hτ₀_𝔭₂,
      h𝔓₂_ne, h𝔓'₂_eq, he_𝔭₂F, he_σ𝔭₂F, he_σ2𝔭₂F⟩ :=
    s3_prime_f3_decomposition E₂ K₆ F₃ hE₂K₆ e₆ hF₃_fix hgal_F₃_elts hℓ₂
      (hE₂_ell ℓ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hℓ₂)
      (hK₆_ell_split ℓ₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hℓ₂)
  obtain ⟨P_ram, q_aux, hq_aux, 𝔔, γ₀, hP_ram_def, hq_avoid, h𝔔_over,
      hγ₀_ne, hγ₀_pos, hγ₀_span, hγ₀_mod⟩ :=
    exists_f3_generator_for_s3 B hℓ₁ hℓ₂ hℓ_ne hℓ₁_gt3 hℓ₂_gt3 K₆ F₃
      ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₁).under (𝓞 F₃))
      ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₂).under (𝓞 F₃))
      h𝔓'₁_over h𝔓'₂_over
  obtain ⟨α₀, α₁, r₀, r₁, K₄, hK₆K₄, hfdK₄, hgalK₄, hα₀_def, hα₁_def, hK₄_eq,
      hr₀, hr₁, hα₀_ne, hπ_ne, hσ_0, hK₄_real⟩ :=
    s3_build_biquadratic_galois K₆ hK₆_real e₆ (algebraMap (𝓞 F₃) (𝓞 K₆) γ₀)
      (isTotallyPositive_algHom_image (algebraMap F₃ K₆) hγ₀_pos) (hτ₀_fix_int γ₀)
  have _ : FiniteDimensional ℚ K₄ := hfdK₄
  have _ : IsGalois ℚ K₄ := hgalK₄
  let _ : NumberField K₄ := NumberField.of_module_finite ℚ K₄
  have hℓ₁_ne_q : ℓ₁ ≠ q_aux := fun h ↦
    hq_avoid (Finset.mem_union_left B
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _))))
  have hℓ₂_ne_q : ℓ₂ ≠ q_aux := fun h ↦
    hq_avoid (Finset.mem_union_left B (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ Finset.mem_singleton_self _)))))
  obtain ⟨hv_P₁, hv_P'₁, hv_P₂, hv_P'₂⟩ :=
    s3_f3_valuations_at_ell_pair hℓ₁ hℓ₂ hq_aux hℓ_ne hℓ₁_ne_q hℓ₂_ne_q
      (𝔭₁.under (𝓞 F₃)) ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₁).under (𝓞 F₃))
      (𝔭₂.under (𝓞 F₃)) ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₂).under (𝓞 F₃)) 𝔔
      h𝔓₁_over h𝔓'₁_over h𝔓₂_over h𝔓'₂_over h𝔔_over h𝔓₁_ne h𝔓₂_ne hγ₀_ne hγ₀_span
  obtain ⟨hK₆K₄_deg, hloc_ℓ₁⟩ :=
    s3_biquadratic_local_d8_from_f3_val K₆ F₃ e₆ hτ₀_fix_int hτ₀_desc γ₀ α₀ α₁
      hα₀_def hα₁_def hπ_ne hr₀ hr₁ K₄ hK₆K₄ hK₄_eq hℓ₁ hℓ₁_mod4
      𝔭₁ h𝔭₁_over he_𝔭₁ hf_𝔭₁ hτ₀_𝔭₁ h𝔓'₁_eq he_𝔭₁F he_σ𝔭₁F he_σ2𝔭₁F hv_P₁ hv_P'₁
  obtain ⟨-, hloc_ℓ₂⟩ :=
    s3_biquadratic_local_d8_from_f3_val K₆ F₃ e₆ hτ₀_fix_int hτ₀_desc γ₀ α₀ α₁
      hα₀_def hα₁_def hπ_ne hr₀ hr₁ K₄ hK₆K₄ hK₄_eq hℓ₂ hℓ₂_mod4
      𝔭₂ h𝔭₂_over he_𝔭₂ hf_𝔭₂ hτ₀_𝔭₂ h𝔓'₂_eq he_𝔭₂F he_σ𝔭₂F he_σ2𝔭₂F hv_P₂ hv_P'₂
  obtain ⟨e₄, he₄_compat⟩ :=
    s3_kummer_align_s4 K₆ e₆ (α₀ : K₆) (α₁ : K₆) hα₀_ne hr₀ hr₁ hσ_0 K₄ hK₆K₄ hK₄_eq hK₆K₄_deg
  obtain ⟨hK₄_unr_set, hK₄_other⟩ :=
    s3_kummer_unramified_and_other_ram B hB_prime hB_odd hℓ₁ hℓ₂ hq_aux hℓ₁_gt3 hℓ₂_gt3
      hℓ₁_B hℓ₂_B hq_avoid K₆ F₃ hK₆_2 hK₆_3 hK₆_B hK₆_other_ram (e₆.symm s3CyclePerm)
      ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₁).under (𝓞 F₃))
      ((quarticSmulSpec (e₆.symm s3CyclePerm) 𝔭₂).under (𝓞 F₃)) 𝔔
      h𝔓'₁_over h𝔓'₂_over h𝔔_over P_ram hP_ram_def γ₀ hγ₀_span hγ₀_mod α₀ α₁
      hα₀_def hα₁_def hr₀ hr₁ K₄ hK₄_eq hK₆K₄
  refine ⟨q_aux, hq_aux, K₄, hK₆K₄, hfdK₄, hgalK₄, e₄,
    hq_avoid, hK₄_real, he₄_compat, hK₄_unr_set, hK₄_other, fun p hp_mem hp ↦ ?_⟩
  rcases Finset.mem_insert.mp hp_mem with rfl | hp_mem2
  · exact fun w _ ↦ hloc_ℓ₁ w
  · obtain rfl := Finset.mem_singleton.mp hp_mem2; exact fun w _ ↦ hloc_ℓ₂ w

end TauCeti.Algebra.SchacherSonnProof
