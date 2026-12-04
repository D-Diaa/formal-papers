/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SmoothExplicit
public import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
public import TauCeti.NumberTheory.NumberField.ResidueDegree

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Relative

/-!
# Artin–Hecke L-function factorization, conductor dominance, and prime-power bounds

This module bridges the analytic Hecke L-function infrastructure in `Chebotarev` with global
class field theory (`DedekindZeta`, `ArtinLFunction`, `ArtinCharacter`) for finite abelian
extensions `L / E` of number fields:

1. **Takagi–Artin factorization & zero multiplicity additivity**:
   `heckeL (1 : PrimitiveRayClassCharacter L) s = ∏ χ, heckeL (primitiveArtinCharacter E L χ) s`
   on `ℂ \ {0, 1}`, and `heckeZeroMult 1 ρ = ∑ χ, heckeZeroMult (primitiveArtinCharacter E L χ) ρ`
   for all `ρ : ℂ`.
2. **Conductor and conductor-height dominance**:
   `analyticConductor (primitiveArtinCharacter E L χ) ≤ analyticConductor 1` and
   `logConductorHeight (primitiveArtinCharacter E L χ) T ≤ logConductorHeight 1 T`.
3. **Minkowski bounds**:
   for `1 < [L : ℚ]`, `1 < log |d_L|`, `[L : ℚ] ≤ 4 * log |d_L|`, and
   `logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤ 7 * log |d_L|`.
4. **Finite-support prime-power decomposition & non-degree-1 prime-power bound**:
   the smoothed explicit formula prime sum reduces to a finite sum over `normBox`, evaluates on
   unramified degree-1 primes to `χ(Frob_𝔓) log N(𝔓)`, and the total non-degree-1 prime-power
   contribution is bounded by `30 * [E : ℚ] * (X / ω₁) * exp (-X / 4)`.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField Set Topology
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace TauCeti.LFunctions

/-! ### 1. Takagi–Artin factorization and zero multiplicity additivity -/

section ArtinFactorization

/-- For any number field `F`, primitive ray class character `ψ`, and `0 < ρ.re < 1`, the analytic
order of `heckeL ψ` at `ρ` equals `heckeZeroMult ψ ρ`. -/
theorem analyticOrderAt_heckeL_eq_heckeZeroMult {F : Type*} [Field F] [NumberField F]
    (ψ : PrimitiveRayClassCharacter F) {ρ : ℂ} (hre : 0 < ρ.re) (hre1 : ρ.re < 1) :
    analyticOrderAt (heckeL ψ) ρ = (heckeZeroMult ψ ρ : ℕ∞) := by
  classical
  have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hre
  have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre1
  have hD_ne : (analyticConductor ψ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (analyticConductor_pos ψ).ne'
  let u : ℂ → ℂ := fun s ↦
    (@ite ℂ (ψ = 1) (Classical.propDecidable _) (s * (s - 1)) 1) *
      (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s
  have hu_an : AnalyticAt ℂ u ρ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ u {z : ℂ | 0 < z.re} := by
      intro z hz
      have h1 : DifferentiableAt ℂ
          (fun s : ℂ ↦ @ite ℂ (ψ = 1) (Classical.propDecidable _) (s * (s - 1)) 1) z := by
        split_ifs
        · exact differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))
        · exact differentiableAt_const 1
      have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (analyticConductor ψ : ℂ) ^ (s / 2)) z :=
        (differentiableAt_id.div_const 2).const_cpow (Or.inl hD_ne)
      have h3 : DifferentiableAt ℂ (heckeGammaFactor ψ) z :=
        differentiableAt_heckeGammaFactor_of_re_pos ψ hz
      exact ((h1.mul h2).mul h3).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) ρ hre
  have hu_ne : u ρ ≠ 0 := by
    dsimp only [u]
    have h1 : (@ite ℂ (ψ = 1) (Classical.propDecidable _) (ρ * (ρ - 1)) 1) ≠ 0 := by
      split_ifs
      · exact mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)
      · exact one_ne_zero
    have h2 : (analyticConductor ψ : ℂ) ^ (ρ / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hD_ne h.1
    exact mul_ne_zero (mul_ne_zero h1 h2) (heckeGammaFactor_ne_zero_of_re_pos ψ hre)
  have hL_an : AnalyticAt ℂ (heckeL ψ) ρ := by
    have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
    have hdiff : DifferentiableOn ℂ (heckeL ψ) ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := by
      intro z ⟨hz0, hz1⟩
      by_cases h1 : ψ = 1
      · subst h1; exact (differentiableAt_heckeL_one hz0 hz1).differentiableWithinAt
      · exact (differentiable_heckeL_of_ne_one h1 z).differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) ρ ⟨hρ0, hρ1⟩
  have hev : entireHeckeL ψ =ᶠ[𝓝 ρ] fun s ↦ heckeL ψ s * u s := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1})) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne.inter isOpen_ne)
    filter_upwards [hopen.mem_nhds ⟨hre, hρ0, hρ1⟩] with s ⟨hsre, hs0, hs1⟩
    have hΓ : heckeGammaFactor ψ s ≠ 0 := heckeGammaFactor_ne_zero_of_re_pos ψ hsre
    have hcp : (analyticConductor ψ : ℂ) ^ (-(s / 2)) *
        (analyticConductor ψ : ℂ) ^ (s / 2) = 1 := by
      rw [← Complex.cpow_add _ _ hD_ne, neg_add_cancel, Complex.cpow_zero]
    rw [heckeL_def]
    dsimp only [u]
    by_cases h1 : ψ = 1
    · subst h1
      simp only [↓reduceIte]
      rw [entireHeckeL_one_eq_mul_completedHeckeL hs0 hs1]
      calc s * (s - 1) * completedHeckeL (1 : PrimitiveRayClassCharacter F) s
          = completedHeckeL (1 : PrimitiveRayClassCharacter F) s *
              ((analyticConductor (1 : PrimitiveRayClassCharacter F) : ℂ) ^ (-(s / 2)) *
                (analyticConductor (1 : PrimitiveRayClassCharacter F) : ℂ) ^ (s / 2)) *
              ((heckeGammaFactor (1 : PrimitiveRayClassCharacter F) s)⁻¹ *
                heckeGammaFactor (1 : PrimitiveRayClassCharacter F) s) * (s * (s - 1)) := by
            rw [hcp, inv_mul_cancel₀ hΓ]; ring
        _ = completedHeckeL (1 : PrimitiveRayClassCharacter F) s *
              (analyticConductor (1 : PrimitiveRayClassCharacter F) : ℂ) ^ (-(s / 2)) *
              (heckeGammaFactor (1 : PrimitiveRayClassCharacter F) s)⁻¹ *
              (s * (s - 1) * (analyticConductor (1 : PrimitiveRayClassCharacter F) : ℂ) ^ (s / 2) *
                heckeGammaFactor (1 : PrimitiveRayClassCharacter F) s) := by ring
    · simp only [h1, ↓reduceIte]
      rw [entireHeckeL_of_ne_one h1]
      calc completedHeckeL ψ s
          = completedHeckeL ψ s *
              ((analyticConductor ψ : ℂ) ^ (-(s / 2)) * (analyticConductor ψ : ℂ) ^ (s / 2)) *
              ((heckeGammaFactor ψ s)⁻¹ * heckeGammaFactor ψ s) := by
            rw [hcp, inv_mul_cancel₀ hΓ]; ring
        _ = completedHeckeL ψ s * (analyticConductor ψ : ℂ) ^ (-(s / 2)) *
              (heckeGammaFactor ψ s)⁻¹ *
              (1 * (analyticConductor ψ : ℂ) ^ (s / 2) * heckeGammaFactor ψ s) := by ring
  have hord_eq : analyticOrderAt (entireHeckeL ψ) ρ = analyticOrderAt (heckeL ψ) ρ := by
    have hev' : entireHeckeL ψ =ᶠ[𝓝 ρ] heckeL ψ * u := hev
    rw [analyticOrderAt_congr hev', analyticOrderAt_mul hL_an hu_an,
      hu_an.analyticOrderAt_eq_zero.mpr hu_ne, add_zero]
  have hne_top : analyticOrderAt (entireHeckeL ψ) ρ ≠ ⊤ := by
    have han : AnalyticOnNhd ℂ (entireHeckeL ψ) univ :=
      fun w _ ↦ (differentiable_entireHeckeL ψ).analyticAt w
    have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨0, mem_univ 0, entireHeckeL_zero_ne_zero ψ⟩ (mem_univ ρ)
    rw [((differentiable_entireHeckeL ψ).analyticAt ρ).meromorphicOrderAt_eq] at hm
    intro h; exact hm (by simp [h])
  rw [← hord_eq, heckeZeroMult_def]
  dsimp only [analyticOrderNatAt]
  exact (ENat.natCast_toNat hne_top).symm

/-- **Takagi–Artin factorization for `heckeL`**: for a finite abelian extension `L / E` of number
fields and every `s ∈ ℂ \ {0, 1}`,
`heckeL (1 : PrimitiveRayClassCharacter L) s = ∏ χ, heckeL (primitiveArtinCharacter E L χ) s`. -/
theorem heckeL_one_eq_prod_primitiveArtinCharacter {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    heckeL (1 : PrimitiveRayClassCharacter L) s =
      ∏ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeL (primitiveArtinCharacter E L χ) s := by
  let U : Set ℂ := ({(0 : ℂ), (1 : ℂ)} : Set ℂ)ᶜ
  have hU_open : IsOpen U := (Set.Finite.isClosed (Set.toFinite _)).isOpen_compl
  have hU_conn : IsPreconnected U := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    exact (Set.Countable.isConnected_compl_of_one_lt_rank hrank
      (Set.to_countable {(0 : ℂ), (1 : ℂ)})).isPreconnected
  have hF_an : AnalyticOnNhd ℂ (heckeL (1 : PrimitiveRayClassCharacter L)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    exact (differentiableAt_heckeL_one hz0 hz1).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ
      (fun z ↦ ∏ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeL (primitiveArtinCharacter E L χ) z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hz0 : z ≠ 0 := fun h ↦ hz (by simp [h])
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    refine (DifferentiableAt.fun_finsetProd fun χ _ ↦ ?_).differentiableWithinAt
    by_cases hχ : χ = 1
    · subst hχ; rw [primitiveArtinCharacter_one]; exact differentiableAt_heckeL_one hz0 hz1
    · exact differentiable_heckeL_of_ne_one
        (mt (primitiveArtinCharacter_eq_one_iff (K := E) (L := L)).mp hχ) z
  have h2U : (2 : ℂ) ∈ U := by
    intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> norm_num at h
  have hev : heckeL (1 : PrimitiveRayClassCharacter L) =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ ∏ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeL (primitiveArtinCharacter E L χ) z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    rw [heckeL_eq_heckeLSeries _ hz, heckeLSeries_one,
      dedekindZeta_eq_prod_LSeries_primitiveArtinCharacter E L hz]
    refine Finset.prod_congr rfl fun χ _ ↦ ?_
    rw [heckeL_eq_heckeLSeries _ hz, heckeLSeries_def]
  have hsU : s ∈ U := by
    intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hs0 rfl
    · exact hs1 rfl
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conn h2U hev hsU

private theorem analyticOrderAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a s ha ih =>
    have hprod_eq : (fun z ↦ ∏ i ∈ insert a s, f i z) =
        f a * fun z ↦ ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    have hfa : AnalyticAt ℂ (f a) z₀ := hf a (Finset.mem_insert_self a s)
    have hfs : AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) z₀ :=
      Finset.analyticAt_fun_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hprod_eq, analyticOrderAt_mul hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Additivity of zero multiplicities under Takagi–Artin factorization**: for any finite abelian
extension `L / E` of number fields and every `ρ : ℂ`,
`heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ =
  ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeZeroMult (primitiveArtinCharacter E L χ) ρ`. -/
theorem heckeZeroMult_one_eq_sum_primitiveArtinCharacter {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (ρ : ℂ) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ =
      ∑ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeZeroMult (primitiveArtinCharacter E L χ) ρ := by
  by_cases hstrip : 0 < ρ.re ∧ ρ.re < 1
  · have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hstrip
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hstrip
    have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
    have hev : heckeL (1 : PrimitiveRayClassCharacter L) =ᶠ[𝓝 ρ]
        fun z ↦ ∏ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeL (primitiveArtinCharacter E L χ) z := by
      filter_upwards [hopen.mem_nhds ⟨hρ0, hρ1⟩] with z ⟨hz0, hz1⟩
      exact heckeL_one_eq_prod_primitiveArtinCharacter hz0 hz1
    have han : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ,
        AnalyticAt ℂ (heckeL (primitiveArtinCharacter E L χ)) ρ := by
      intro χ
      have hdiff : DifferentiableOn ℂ (heckeL (primitiveArtinCharacter E L χ))
          ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := by
        intro z ⟨hz0, hz1⟩
        by_cases hχ : χ = 1
        · subst hχ; rw [primitiveArtinCharacter_one]
          exact (differentiableAt_heckeL_one hz0 hz1).differentiableWithinAt
        · exact (differentiable_heckeL_of_ne_one
            (mt (primitiveArtinCharacter_eq_one_iff (K := E) (L := L)).mp hχ)
            z).differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) ρ ⟨hρ0, hρ1⟩
    have hENat : (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℕ∞) =
        ((∑ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeZeroMult (primitiveArtinCharacter E L χ) ρ : ℕ) : ℕ∞) := by
      rw [← analyticOrderAt_heckeL_eq_heckeZeroMult _ hstrip.1 hstrip.2,
        analyticOrderAt_congr hev,
        analyticOrderAt_finset_prod Finset.univ _ fun χ _ ↦ han χ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun χ _ ↦
        analyticOrderAt_heckeL_eq_heckeZeroMult _ hstrip.1 hstrip.2
    exact Nat.cast_injective hENat
  · have hL0 : heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 0 := by
      by_contra h; exact hstrip (re_mem_Ioo_of_heckeZeroMult_ne_zero _ h)
    have hE0 : ∀ χ : (L ≃ₐ[E] L) →* ℂˣ, heckeZeroMult (primitiveArtinCharacter E L χ) ρ = 0 := by
      intro χ; by_contra h; exact hstrip (re_mem_Ioo_of_heckeZeroMult_ne_zero _ h)
    rw [hL0]
    simp only [hE0, Finset.sum_const_zero]

end ArtinFactorization

/-! ### 2. Discriminant tower and conductor dominance -/

section ConductorDominance

attribute [local instance] FractionRing.liftAlgebra in
/-- Absolute discriminant tower identity: `|d_L| = |d_K|^{[L : K]} * N(relDiscr (𝓞 K) (𝓞 L))`. -/
theorem natAbs_discr_eq_pow_mul_absNorm_relDiscr {K L : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    (NumberField.discr L).natAbs =
      (NumberField.discr K).natAbs ^ Module.finrank K L *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 K) (𝓞 L)) := by
  have htower := TauCeti.relDiscr_tower (A := ℤ) (B := 𝓞 K) (C := 𝓞 L)
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers L,
    TauCeti.NumberField.relDiscr_int_ringOfIntegers K,
    ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Ideal.relNorm_int] at htower
  have habs := congrArg Ideal.absNorm htower
  simpa only [map_mul, map_pow, Ideal.absNorm_span_singleton, Algebra.norm_self,
    MonoidHom.id_apply, Int.natAbs_natCast] using habs

/-- For any finite abelian extension `L / E` of number fields and character `χ : Gal(L/E) →* ℂˣ`,
the analytic conductor of `primitiveArtinCharacter E L χ` is bounded by `|d_L|`. -/
theorem analyticConductor_primitiveArtinCharacter_le {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (χ : (L ≃ₐ[E] L) →* ℂˣ) :
    analyticConductor (primitiveArtinCharacter E L χ) ≤
      analyticConductor (1 : PrimitiveRayClassCharacter L) := by
  classical
  rw [analyticConductor_def, analyticConductor_one,
    natAbs_discr_eq_pow_mul_absNorm_relDiscr (K := E) (L := L)]
  have hrel := relDiscr_eq_prod_finiteConductor_artinHeckeCharacter (K := E) (L := L)
  have hnorm_rel : Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) =
      ∏ η : (L ≃ₐ[E] L) →* ℂˣ, Ideal.absNorm (artinHeckeCharacter E L η).finiteConductor := by
    rw [hrel, map_prod]
  have hfc_eq : (primitiveArtinCharacter E L χ).conductor.finitePart =
      (artinHeckeCharacter E L χ).finiteConductor := by
    rw [conductor_primitiveArtinCharacter, finiteConductor_artinHeckeCharacter]
  have hfc_le : Ideal.absNorm (primitiveArtinCharacter E L χ).conductor.finitePart ≤
      Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) := by
    rw [hfc_eq, hnorm_rel]
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun η : (L ≃ₐ[E] L) →* ℂˣ ↦ Ideal.absNorm (artinHeckeCharacter E L η).finiteConductor)
      (Finset.mem_univ χ)
    rw [← hsplit]
    refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun η _ ↦ ?_)
    have hne : (artinHeckeCharacter E L η).finiteConductor ≠ ⊥ := by
      rw [finiteConductor_artinHeckeCharacter]
      exact (abelianConductor E (IntermediateField.fixedField η.ker)).finitePart_ne_bot
    exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  have hd_le : (NumberField.discr E).natAbs ≤
      (NumberField.discr E).natAbs ^ Module.finrank E L :=
    Nat.le_self_pow (Module.finrank_pos (R := E) (M := L)).ne' _
  calc Ideal.absNorm (primitiveArtinCharacter E L χ).conductor.finitePart *
        (NumberField.discr E).natAbs
      ≤ Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) *
          (NumberField.discr E).natAbs ^ Module.finrank E L := Nat.mul_le_mul hfc_le hd_le
    _ = (NumberField.discr E).natAbs ^ Module.finrank E L *
          Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 L)) := Nat.mul_comm _ _

/-- Conductor-height dominance: for any finite abelian extension `L / E` and `χ : Gal(L/E) →* ℂˣ`,
`logConductorHeight (primitiveArtinCharacter E L χ) T ≤ logConductorHeight 1 T`. -/
theorem logConductorHeight_primitiveArtinCharacter_le {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (χ : (L ≃ₐ[E] L) →* ℂˣ) (T : ℝ) :
    logConductorHeight (primitiveArtinCharacter E L χ) T ≤
      logConductorHeight (1 : PrimitiveRayClassCharacter L) T := by
  rw [logConductorHeight_def, logConductorHeight_def]
  have hD : Real.log (analyticConductor (primitiveArtinCharacter E L χ)) ≤
      Real.log (analyticConductor (1 : PrimitiveRayClassCharacter L)) :=
    Real.log_le_log (Nat.cast_pos.mpr (analyticConductor_pos _))
      (Nat.cast_le.mpr (analyticConductor_primitiveArtinCharacter_le χ))
  have hdeg : (Module.finrank ℚ E : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    have hpos : 1 ≤ Module.finrank E L := Module.finrank_pos
    exact_mod_cast (show Module.finrank ℚ E ≤ Module.finrank ℚ L by nlinarith)
  have hlog : 0 ≤ Real.log (|T| + 4) :=
    Real.log_nonneg (by linarith [abs_nonneg T])
  have hterm : (Module.finrank ℚ E : ℝ) * Real.log (|T| + 4) ≤
      (Module.finrank ℚ L : ℝ) * Real.log (|T| + 4) :=
    mul_le_mul_of_nonneg_right hdeg hlog
  linarith

end ConductorDominance

/-! ### 3. Minkowski lower bounds on `|d_L|` and upper bound on `L₀` -/

section MinkowskiBounds

/-- For any number field `L` with `[L : ℚ] > 1`, `1 < log |d_L|`. -/
theorem one_lt_log_natAbs_discr_of_one_lt_finrank {L : Type*} [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    1 < Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hgt : 2 < |NumberField.discr L| := NumberField.abs_discr_gt_two h
  have h3 : (3 : ℤ) ≤ |NumberField.discr L| := by omega
  have h3nat : (3 : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by
    have hcast : ((NumberField.discr L).natAbs : ℤ) = |NumberField.discr L| :=
      Int.natCast_natAbs _
    exact_mod_cast (hcast.symm ▸ h3)
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp1 h3nat)

/-- Minkowski degree bound: for `[L : ℚ] > 1`, `[L : ℚ] ≤ 4 * log |d_L|`. -/
theorem finrank_le_four_mul_log_natAbs_discr {L : Type*} [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    (Module.finrank ℚ L : ℝ) ≤ 4 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  set n : ℕ := Module.finrank ℚ L
  have hn2 : 2 ≤ n := h
  have hmink := NumberField.abs_discr_ge h
  have hcast : ((|NumberField.discr L| : ℤ) : ℝ) = ((NumberField.discr L).natAbs : ℝ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast] at hmink
  have hpi : (9 / 4 : ℝ) ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
  have hpow : (9 / 4 : ℝ) ^ (n - 1) ≤ ((NumberField.discr L).natAbs : ℝ) := by
    have h1 : (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n = (9 / 4 : ℝ) ^ (n - 1) := by
      have hne : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hne, pow_succ']
      ring
    have h2 : (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hpi n) (by norm_num)
    linarith
  have hlog_pow : ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) ≤
      Real.log ((NumberField.discr L).natAbs : ℝ) := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hlog94 : (1 / 2 : ℝ) ≤ Real.log (9 / 4 : ℝ) := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hexp1 : Real.exp 1 < (9 / 4 : ℝ) ^ 2 := by
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hmul : (n : ℝ) / 4 ≤ ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) := by
    calc (n : ℝ) / 4 = ((n : ℝ) / 2) * (1 / 2) := by ring
      _ ≤ ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) :=
        mul_le_mul hn_half hlog94 (by norm_num) (Nat.cast_nonneg _)
  linarith

/-- For `[L : ℚ] > 1`, `logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤ 7 * log |d_L|`. -/
theorem logConductorHeight_one_zero_le_seven_mul_log_discr {L : Type*} [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤
      7 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  rw [logConductorHeight_def, analyticConductor_one, abs_zero, zero_add]
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hdeg := finrank_le_four_mul_log_natAbs_discr h
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    lt_trans zero_lt_one (one_lt_log_natAbs_discr_of_one_lt_finrank h)
  have hmul : (Module.finrank ℚ L : ℝ) * Real.log 4 ≤
      (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) * (3 / 2) :=
    mul_le_mul hdeg hlog4 (Real.log_nonneg (by norm_num)) (by linarith)
  linarith

end MinkowskiBounds

/-! ### 4. Finite-support prime-power decomposition and non-degree-1 bound -/

section PrimePowerBounds

/-- The finite set of nonzero integral ideals of `𝓞 E` with absolute norm at most `M`. -/
def normBox (E : Type*) [Field E] [NumberField E] (M : ℕ) : Finset (Ideal (𝓞 E))⁰ :=
  (Finset.range (M + 1)).biUnion (normFiber E)

@[simp]
theorem mem_normBox {E : Type*} [Field E] [NumberField E] {M : ℕ} {A : (Ideal (𝓞 E))⁰} :
    A ∈ normBox E M ↔ Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M := by
  simp only [normBox, Finset.mem_biUnion, Finset.mem_range, mem_normFiber, Nat.lt_succ_iff]
  exact ⟨fun ⟨n, hn, hA⟩ ↦ hA ▸ hn, fun h ↦ ⟨Ideal.absNorm (A : Ideal (𝓞 E)), h, rfl⟩⟩

/-- The finite set of degree-1 prime ideals in `normBox E M`. -/
def degOneBox (E : Type*) [Field E] [NumberField E] (M : ℕ) : Finset (Ideal (𝓞 E))⁰ := by
  classical
  exact (normBox E M).filter
    (fun A : (Ideal (𝓞 E))⁰ ↦ (A : Ideal (𝓞 E)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 E))).Prime)

/-- The finite set of non-degree-1 ideals in `normBox E M`. -/
def nonDegOneBox (E : Type*) [Field E] [NumberField E] (M : ℕ) : Finset (Ideal (𝓞 E))⁰ := by
  classical
  exact (normBox E M).filter
    (fun A : (Ideal (𝓞 E))⁰ ↦
      ¬ ((A : Ideal (𝓞 E)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 E))).Prime))

@[simp]
theorem mem_degOneBox {E : Type*} [Field E] [NumberField E] {M : ℕ} {A : (Ideal (𝓞 E))⁰} :
    A ∈ degOneBox E M ↔
      Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M ∧
        (A : Ideal (𝓞 E)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 E))).Prime := by
  classical
  simp [degOneBox]

@[simp]
theorem mem_nonDegOneBox {E : Type*} [Field E] [NumberField E] {M : ℕ} {A : (Ideal (𝓞 E))⁰} :
    A ∈ nonDegOneBox E M ↔
      Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M ∧
        ¬ ((A : Ideal (𝓞 E)).IsPrime ∧ (Ideal.absNorm (A : Ideal (𝓞 E))).Prime) := by
  classical
  simp [nonDegOneBox]

theorem sum_normBox_eq_degOne_add_nonDegOne {E : Type*} [Field E] [NumberField E] {M : ℕ}
    {β : Type*} [AddCommMonoid β] (f : (Ideal (𝓞 E))⁰ → β) :
    ∑ A ∈ normBox E M, f A = (∑ A ∈ degOneBox E M, f A) + ∑ A ∈ nonDegOneBox E M, f A := by
  classical
  unfold degOneBox nonDegOneBox
  exact (Finset.sum_filter_add_sum_filter_not (normBox E M) _ f).symm

/-- Every term of the smoothed prime sum outside `normBox E ⌊exp(2X)⌋` vanishes, so the `tsum`
equals a finite sum over `normBox`. -/
theorem tsum_heckeVonMangoldt_mul_pairWeight_eq_sum_normBox {E : Type*} [Field E] [NumberField E]
    (ψ : PrimitiveRayClassCharacter E) {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    (∑' A : (Ideal (𝓞 E))⁰,
      heckeVonMangoldt ψ A *
        (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) =
    ∑ A ∈ normBox E (Nat.floor (Real.exp (2 * X))),
      heckeVonMangoldt ψ A *
        (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ) := by
  intro X
  refine tsum_eq_sum fun A hA ↦ ?_
  have hgt : Nat.floor (Real.exp (2 * X)) < Ideal.absNorm (A : Ideal (𝓞 E)) :=
    not_le.mp (mt mem_normBox.mpr hA)
  have hexp_lt : Real.exp (2 * X) < (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
  have hlog_gt : 2 * X < Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) := by
    rw [← Real.log_exp (2 * X)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hnot_mem : Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) ∉
      Icc ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) (2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
    intro hm
    have hXeq : 2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4 = 2 * X := by
      dsimp only [X]; push_cast; ring
    rw [hXeq] at hm
    linarith [hm.2]
  rw [pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot_mem,
    Complex.ofReal_zero, mul_zero]

/-- Pointwise upper bound on `‖heckeVonMangoldt ψ A‖`. -/
theorem norm_heckeVonMangoldt_le {E : Type*} [Field E] [NumberField E]
    (ψ : PrimitiveRayClassCharacter E) (A : (Ideal (𝓞 E))⁰) :
    ‖heckeVonMangoldt ψ A‖ ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) := by
  rw [heckeVonMangoldt_def]
  set fn := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  by_cases h0 : fn.vonMangoldtTransform A = 0
  · rw [h0, norm_zero]
    exact Real.log_nonneg (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A))
  · have hpp : IsPrimePow (A : Ideal (𝓞 E)) :=
      ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp h0).1
    obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ := hpp
    have hI_ne : I ≠ ⊥ := hI_prime.ne_zero
    set P0 : (Ideal (𝓞 E))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩
    have hA_eq : A = P0 ^ k := Subtype.ext (by simp [P0, hIk])
    rw [hA_eq, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow fn hI_prime hk_pos,
      norm_mul]
    have hfn_le : ‖fn (P0 ^ k)‖ ≤ 1 := by
      dsimp only [fn]; rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      exact ψ.character.toUnitaryIdealWeight.norm_le_one _
    have hI_pos : 0 < Ideal.absNorm I := Ideal.absNorm_pos_of_nonZeroDivisors P0
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm I) :=
      Real.log_nonneg (Nat.one_le_cast.mpr hI_pos)
    have hnorm_log : ‖(Real.log (Ideal.absNorm I) : ℂ)‖ = Real.log (Ideal.absNorm I) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn]
    rw [hnorm_log]
    have hI_le : Ideal.absNorm I ≤ Ideal.absNorm ((P0 ^ k : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E)) := by
      have : ((P0 ^ k : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E)) = I ^ k := by simp [P0]
      rw [this, map_pow]
      exact Nat.le_self_pow hk_pos.ne' _
    have hlog_le : Real.log (Ideal.absNorm I) ≤
        Real.log (Ideal.absNorm ((P0 ^ k : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) :=
      Real.log_le_log (Nat.cast_pos.mpr hI_pos) (Nat.cast_le.mpr hI_le)
    calc ‖fn (P0 ^ k)‖ * Real.log (Ideal.absNorm I)
        ≤ 1 * Real.log (Ideal.absNorm I) := mul_le_mul_of_nonneg_right hfn_le hlog_nn
      _ = Real.log (Ideal.absNorm I) := one_mul _
      _ ≤ Real.log (Ideal.absNorm ((P0 ^ k : (Ideal (𝓞 E))⁰) : Ideal (𝓞 E))) := hlog_le

/-- Evaluation of `heckeVonMangoldt (primitiveArtinCharacter E L χ)` at an unramified prime. -/
theorem heckeVonMangoldt_primitiveArtinCharacter_of_unramified {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (χ : (L ≃ₐ[E] L) →* ℂˣ) (𝔓 : HeightOneSpectrum (𝓞 E))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 E) Q) :
    heckeVonMangoldt (primitiveArtinCharacter E L χ)
        ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩ =
      (χ (NumberField.artinSymbol (L := L) 𝔓.asIdeal hur).out : ℂ) *
        (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
  have hP_prime : Prime 𝔓.asIdeal := Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime
  have hmax : 𝔓.asIdeal.IsMaximal := 𝔓.isPrime.isMaximal 𝔓.ne_bot
  set P0 : (Ideal (𝓞 E))⁰ := ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩
  have h1 : P0 = P0 ^ 1 := (pow_one P0).symm
  rw [heckeVonMangoldt_def, h1,
    IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow _ hP_prime one_pos,
    pow_one, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight]
  have hval := @primitiveArtinCharacter_weight_apply_of_unramified E L _ _ _ _ _ _ χ 𝔓.asIdeal
    hmax hur
  rw [show (P0 : Ideal (𝓞 E)) = 𝔓.asIdeal from rfl, hval]

private theorem sum_Icc_rpow_neg_three_halves_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 - 2 / Real.sqrt (max M 1 : ℕ) := by
  induction M with
  | zero => simp; norm_num
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; norm_num
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hmaxN : (max N 1 : ℕ) = N := Nat.max_eq_left hN
      have hmaxS : (max (N + 1) 1 : ℕ) = N + 1 := Nat.max_eq_left (by omega)
      rw [hmaxN] at ih
      rw [hmaxS]
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hS_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hsS : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hS_pos
      have hrpow : ((N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 / (((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hS_pos.le, one_div]
        congr 1
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hS_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hstep : ((N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        rw [hrpow]
        have hdiff : 2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) =
            2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) /
              (Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
          field_simp [hsN.ne', hsS.ne']
        have hconj : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
          have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) :=
            Real.sq_sqrt hS_pos.le
          have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
          push_cast at h1 ⊢
          nlinarith
        have hsum_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by linarith
        have hdiff2 : 2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((N + 1 : ℕ) : ℝ) =
            2 / (Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) *
              (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ))) := by
          rw [hdiff, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination 2 * (Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) * hconj
        rw [hdiff2, div_le_div_iff₀ (by positivity) (by positivity)]
        have hle_sqrt : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        have hsqS : Real.sqrt ((N + 1 : ℕ) : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) =
            ((N + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hS_pos.le
        have hprod_le : Real.sqrt (N : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          nlinarith
        have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
        have hinner : Real.sqrt (N : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) ≤
            2 * ((N + 1 : ℕ) : ℝ) := by nlinarith
        nlinarith
      linarith

private theorem sum_rpow_neg_three_quarters_geom {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 (K + 1), ((p : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ)) ≤
      4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ))
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr_le : r ≤ 3 / 4 := by
    have h1 : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by norm_num)
    have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
      have hpow4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (3 / 4 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : -(3 / 4 : ℝ) * (4 : ℕ) = -3 := by norm_num
        rw [h3, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow4
    exact h1.trans h2
  have hterm : ∀ k : ℕ, ((p : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ)) = r ^ (k + 1) := fun k ↦ by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le, mul_comm]
  simp_rw [hterm]
  have hshift : ∑ k ∈ Finset.Ico 1 (K + 1), r ^ (k + 1) =
      r ^ 2 * ∑ j ∈ Finset.range K, r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hj; omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [← pow_add]; congr 1; omega
  rw [hshift]
  have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 4 := by
    have hsum := summable_geometric_of_lt_one hr_nn (by linarith)
    have hts := tsum_geometric_of_lt_one hr_nn (by linarith)
    have hle := hsum.sum_le_tsum (Finset.range K) (fun _ _ ↦ pow_nonneg hr_nn _)
    rw [hts] at hle
    have hinv : (1 - r)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact hle.trans hinv
  have hr2 : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  rw [hr2]
  have hp32_nn : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hp_pos.le _
  nlinarith

/-- **Non-degree-1 prime-power bound**: for any number field `E`, primitive ray class character `ψ`,
`0 < ω₁`, `1 ≤ m₂`, with `X = 4 * ω₁ + 4 * m₂`, the sum of `‖heckeVonMangoldt ψ A‖ * pairWeight`
over all ideals in `normBox E ⌊exp(2X)⌋` that are NOT degree-1 primes (i.e. not prime ideals of
prime absolute norm) is bounded by `30 * [E : ℚ] * (X / ω₁) * exp (-X / 4)`. -/
theorem sum_nonDegOne_norm_heckeVonMangoldt_mul_pairWeight_le {E : Type*} [Field E] [NumberField E]
    (ψ : PrimitiveRayClassCharacter E) {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    let M : ℕ := Nat.floor (Real.exp (2 * X))
    ∑ A ∈ nonDegOneBox E M,
      ‖heckeVonMangoldt ψ A‖ *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      30 * (Module.finrank ℚ E : ℝ) * (X / ω₁) * Real.exp (-X / 4) := by
  classical
  intro X M
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  set I_rest := nonDegOneBox E M
  set I_nz := I_rest.filter (fun A : (Ideal (𝓞 E))⁰ ↦ IsPrimePow (A : Ideal (𝓞 E)) ∧
    X ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 E))))
  have hdrop : ∑ A ∈ I_rest, ‖heckeVonMangoldt ψ A‖ *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) =
      ∑ A ∈ I_nz, ‖heckeVonMangoldt ψ A‖ *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot ↦ ?_
    have hcond : ¬ IsPrimePow (A : Ideal (𝓞 E)) ∨
        ¬ X ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) := by
      by_contra hc; push Not at hc; exact hnot (Finset.mem_filter.mpr ⟨hA, hc⟩)
    rcases hcond with hnot_pp | hlt_X
    · have h0 : heckeVonMangoldt ψ A = 0 := by
        rw [heckeVonMangoldt_def]
        by_contra hne
        exact hnot_pp ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1
      rw [h0, norm_zero, zero_mul]
    · have hnot_mem : Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) ∉
          Icc ((4 : ℕ) * ω₁ + (m₂ : ℝ) * 4) (2 * (4 : ℕ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
        intro hm
        have hXeq : (4 : ℕ) * ω₁ + (m₂ : ℝ) * 4 = X := by dsimp only [X]; push_cast; ring
        rw [hXeq] at hm
        exact hlt_X hm.1
      rw [pairWeight_eq_zero_of_notMem hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot_mem, mul_zero]
  rw [hdrop]
  -- Pointwise bound on each `A ∈ I_nz`.
  have hpt : ∀ A ∈ I_nz, ‖heckeVonMangoldt ψ A‖ *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      (2 * X / ω₁) * Real.exp (-X / 4) *
        ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) := fun A hA ↦ by
    obtain ⟨hA_rest, _, hX_le⟩ := Finset.mem_filter.mp hA
    have hA_M : Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M := (mem_nonDegOneBox.mp hA_rest).1
    have hNA_pos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
    have hlog_le : Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) ≤ 2 * X := by
      have hM_le : (M : ℝ) ≤ Real.exp (2 * X) := Nat.floor_le (Real.exp_pos _).le
      have hle : (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ≤ Real.exp (2 * X) :=
        (Nat.cast_le.mpr hA_M).trans hM_le
      rw [← Real.log_exp (2 * X)]
      exact Real.log_le_log hNA_pos hle
    have hvM : ‖heckeVonMangoldt ψ A‖ ≤ 2 * X := (norm_heckeVonMangoldt_le ψ A).trans hlog_le
    have hpw : pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
        ω₁⁻¹ * (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ)⁻¹ := by
      have h := pairWeight_le hω₁ (by norm_num : (0 : ℝ) < 4) (m₁ := 4) (m₂ := m₂)
        (by decide) hm₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E))))
      rwa [Real.exp_neg, Real.exp_log hNA_pos] at h
    have hinv_split : (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ)⁻¹ ≤
        Real.exp (-X / 4) * ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have hq : Real.exp X ≤ (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) := by
        rw [← Real.exp_log hNA_pos]; exact Real.exp_le_exp.mpr hX_le
      have h14 : ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(1 / 4 : ℝ))) ≤
          Real.exp (-X / 4) := by
        calc ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(1 / 4 : ℝ)))
            ≤ (Real.exp X) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hq (by norm_num)
          _ = Real.exp (-X / 4) := by rw [← Real.exp_mul]; congr 1; ring
      have heq : (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ)⁻¹ =
          ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(1 / 4 : ℝ))) *
            ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) := by
        rw [← Real.rpow_add hNA_pos, show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      rw [heq]
      exact mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hNA_pos.le _)
    have hpw_nn := pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂
      (Real.log (Ideal.absNorm (A : Ideal (𝓞 E))))
    calc ‖heckeVonMangoldt ψ A‖ *
          pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E))))
        ≤ (2 * X) * (ω₁⁻¹ * (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ)⁻¹) :=
          mul_le_mul hvM hpw hpw_nn (by linarith)
      _ ≤ (2 * X) * (ω₁⁻¹ * (Real.exp (-X / 4) *
            ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))))) := by gcongr
      _ = (2 * X / ω₁) * Real.exp (-X / 4) *
            ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
  -- Embed `I_nz` into pairs `(𝔓, k)` with `𝔓 ∈ P_fin` and `k ∈ range (M + 1)`.
  set primeBox : Finset (Ideal (𝓞 E))⁰ :=
    (normBox E M).filter (fun A : (Ideal (𝓞 E))⁰ ↦ (A : Ideal (𝓞 E)).IsPrime)
  set P_fin : Finset (HeightOneSpectrum (𝓞 E)) :=
    primeBox.attach.image fun A ↦
      ⟨A.1.1, ((Finset.mem_filter (p := fun B : (Ideal (𝓞 E))⁰ ↦
        (B : Ideal (𝓞 E)).IsPrime)).mp A.2).2, nonZeroDivisors.coe_ne_zero A.1⟩
  set S_pairs : Finset (HeightOneSpectrum (𝓞 E) × ℕ) :=
    (P_fin ×ˢ Finset.range (M + 1)).filter
      (fun pk ↦ ¬ (pk.2 = 0 ∧ (Ideal.absNorm pk.1.asIdeal).Prime))
  have hsum_A_le : ∑ A ∈ I_nz, ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      ∑ pk ∈ S_pairs, ((Ideal.absNorm pk.1.asIdeal : ℝ) ^ (pk.2 + 1)) ^ (-(3 / 4 : ℝ)) := by
    have hinj : ∀ A ∈ I_nz, ∃ pk ∈ S_pairs,
        (A : Ideal (𝓞 E)) = pk.1.asIdeal ^ (pk.2 + 1) := fun A hA ↦ by
      obtain ⟨hA_rest, hpp, _⟩ := Finset.mem_filter.mp hA
      obtain ⟨hA_M, hnot_deg1⟩ := mem_nonDegOneBox.mp hA_rest
      obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ := hpp
      have hI_ne : I ≠ ⊥ := hI_prime.ne_zero
      have hI_isPrime : I.IsPrime := Ideal.isPrime_of_prime hI_prime
      let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨I, hI_isPrime, hI_ne⟩
      have hI_M : Ideal.absNorm I ≤ M := by
        have h1 : Ideal.absNorm I ≤ Ideal.absNorm (I ^ k) := by
          rw [map_pow]; exact Nat.le_self_pow hk_pos.ne' _
        exact (hIk ▸ h1).trans hA_M
      have hP_mem : 𝔓 ∈ P_fin := by
        have hmem_filt : (⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩ : (Ideal (𝓞 E))⁰) ∈
            primeBox :=
          Finset.mem_filter.mpr ⟨mem_normBox.mpr hI_M, hI_isPrime⟩
        refine Finset.mem_image.mpr ⟨⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩, hmem_filt⟩,
          Finset.mem_attach _ _, rfl⟩
      have hk_M : k - 1 < M + 1 := by
        have h2 : 2 ≤ Ideal.absNorm I := by
          have hle := TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔓) (n := 1)
            (Ideal.inertiaDeg_pos 𝔓.asIdeal ℤ)
          rw [pow_one] at hle
          exact (TauCeti.prime_rationalPrimeBelow 𝔓).two_le.trans hle
        have hpow_le : k ≤ Ideal.absNorm (I ^ k) := by
          rw [map_pow]
          exact le_trans (Nat.lt_two_pow_self (n := k)).le (Nat.pow_le_pow_left h2 k)
        have : k ≤ M := (hIk ▸ hpow_le).trans hA_M
        omega
      refine ⟨(𝔓, k - 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hP_mem, Finset.mem_range.mpr hk_M⟩, ?_⟩, ?_⟩
      · rintro ⟨hk0, hNp⟩
        have hk1 : k = 1 := by omega
        have hAeq : (A : Ideal (𝓞 E)) = I := by rw [← hIk, hk1, pow_one]
        exact hnot_deg1 ⟨hAeq ▸ hI_isPrime, hAeq ▸ hNp⟩
      · rw [← hIk, Nat.sub_add_cancel hk_pos]
    choose f hf_mem hf_eq using hinj
    have hmap : ∑ A ∈ I_nz, ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) =
        ∑ pk ∈ I_nz.attach.image (fun A ↦ f A.1 A.2),
          ((Ideal.absNorm pk.1.asIdeal : ℝ) ^ (pk.2 + 1)) ^ (-(3 / 4 : ℝ)) := by
      rw [← Finset.sum_attach I_nz]
      refine Finset.sum_nbij (fun A ↦ f A.1 A.2)
        (fun A _ ↦ Finset.mem_image_of_mem _ (Finset.mem_attach _ A)) ?_ ?_ ?_
      · intro A₁ _ A₂ _ hfeq
        dsimp only at hfeq
        have heq1 := hf_eq A₁.1 A₁.2
        have heq2 := hf_eq A₂.1 A₂.2
        rw [hfeq] at heq1
        exact Subtype.ext (Subtype.ext (heq1.trans heq2.symm))
      · intro pk hpk
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hpk
        exact ⟨A, Finset.mem_attach _ _, rfl⟩
      · intro A _
        rw [hf_eq A.1 A.2, map_pow, Nat.cast_pow]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun pk hpk ↦ ?_) (fun _ _ _ ↦ by positivity)
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hpk
    exact hf_mem A.1 A.2
  -- Bound the sum over `S_pairs` by summing over `k` for each `𝔓 ∈ P_fin`.
  have hS_le : ∑ pk ∈ S_pairs, ((Ideal.absNorm pk.1.asIdeal : ℝ) ^ (pk.2 + 1)) ^ (-(3 / 4 : ℝ)) ≤
      ∑ 𝔓 ∈ P_fin, 5 * (TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hsplit : ∑ pk ∈ S_pairs, ((Ideal.absNorm pk.1.asIdeal : ℝ) ^ (pk.2 + 1)) ^ (-(3 / 4 : ℝ)) =
        ∑ 𝔓 ∈ P_fin, ∑ k ∈ (Finset.range (M + 1)).filter
            (fun k ↦ ¬ (k = 0 ∧ (Ideal.absNorm 𝔓.asIdeal).Prime)),
          ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun pk _ ↦ (⟨pk.1, pk.2⟩ : Σ _ : HeightOneSpectrum (𝓞 E), ℕ))
        ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro pk hpk
        obtain ⟨hmem, hcond⟩ := Finset.mem_filter.mp hpk
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_filter.mpr ⟨h2, hcond⟩⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        injection h with h1 h2; exact Prod.ext h1 h2
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb1⟩, hb2⟩, rfl⟩
    rw [hsplit]
    refine Finset.sum_le_sum fun 𝔓 _ ↦ ?_
    set p : ℕ := TauCeti.rationalPrimeBelow 𝔓
    have hp_prime : p.Prime := TauCeti.prime_rationalPrimeBelow 𝔓
    have hp_le_N : p ≤ Ideal.absNorm 𝔓.asIdeal := by
      simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔓) (n := 1)
        (Ideal.inertiaDeg_pos _ _)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have htail : ∑ k ∈ Finset.Ico 1 (M + 1),
          ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ)) ≤
        4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ∑ k ∈ Finset.Ico 1 (M + 1),
            ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ))
          ≤ ∑ k ∈ Finset.Ico 1 (M + 1), ((p : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦
              Real.rpow_le_rpow_of_nonpos (pow_pos hp_pos _)
                (pow_le_pow_left₀ hp_pos.le (Nat.cast_le.mpr hp_le_N) _) (by norm_num)
        _ ≤ 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := sum_rpow_neg_three_quarters_geom hp_prime.two_le M
    by_cases hNp : (Ideal.absNorm 𝔓.asIdeal).Prime
    · have hsub : (Finset.range (M + 1)).filter
          (fun k ↦ ¬ (k = 0 ∧ (Ideal.absNorm 𝔓.asIdeal).Prime)) ⊆ Finset.Ico 1 (M + 1) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        have hlt := Finset.mem_range.mp hk1
        have hne0 : k ≠ 0 := fun h0 ↦ hk2 ⟨h0, hNp⟩
        exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ))) hsub
        fun _ _ _ ↦ by positivity
      have hp32_nn : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hp_pos.le _
      linarith
    · have hdeg2 : 2 ≤ Ideal.inertiaDeg 𝔓.asIdeal ℤ := by
        have hgt := (TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm (𝔭 := 𝔓)).mpr hNp
        exact (TauCeti.mem_higherDegreePrimes.mp hgt)
      have hp2_le : p ^ 2 ≤ Ideal.absNorm 𝔓.asIdeal :=
        TauCeti.rationalPrimeBelow_pow_le_absNorm hdeg2
      have hsub : (Finset.range (M + 1)).filter
          (fun k ↦ ¬ (k = 0 ∧ (Ideal.absNorm 𝔓.asIdeal).Prime)) ⊆
          insert 0 (Finset.Ico 1 (M + 1)) := by
        intro k hk
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨hkpos, hlt⟩)
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 (M + 1) := by simp
      have h0le : ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (0 + 1)) ^ (-(3 / 4 : ℝ)) ≤
          (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [zero_add, pow_one]
        calc (Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (-(3 / 4 : ℝ))
            ≤ ((p : ℝ) ^ (2 : ℕ)) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hp_pos 2)
                (by exact_mod_cast hp2_le) (by norm_num)
          _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ ((Ideal.absNorm 𝔓.asIdeal : ℝ) ^ (k + 1)) ^ (-(3 / 4 : ℝ))) hsub
        fun _ _ _ ↦ by positivity
      rw [Finset.sum_insert h0not] at hle
      linarith
  -- Fiber `P_fin` over `rationalPrimeBelow ∈ Finset.Icc 1 M`.
  have hP_le : ∑ 𝔓 ∈ P_fin, 5 * (TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      15 * (Module.finrank ℚ E : ℝ) := by
    have hmaps : ∀ 𝔓 ∈ P_fin, TauCeti.rationalPrimeBelow 𝔓 ∈ Finset.Icc 1 M := fun 𝔓 h𝔓 ↦ by
      obtain ⟨⟨A, hA_filt⟩, _, hA_eq⟩ := Finset.mem_image.mp h𝔓
      have hA_M : Ideal.absNorm (A : Ideal (𝓞 E)) ≤ M :=
        mem_normBox.mp (Finset.mem_filter.mp hA_filt).1
      have hP_M : Ideal.absNorm 𝔓.asIdeal ≤ M := by rw [← hA_eq]; exact hA_M
      have hp_le : TauCeti.rationalPrimeBelow 𝔓 ≤ Ideal.absNorm 𝔓.asIdeal := by
        simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := 𝔓) (n := 1)
          (Ideal.inertiaDeg_pos _ _)
      exact Finset.mem_Icc.mpr ⟨(TauCeti.prime_rationalPrimeBelow 𝔓).pos, hp_le.trans hP_M⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.Icc 1 M,
        ∑ 𝔓 ∈ P_fin.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = m),
          5 * (TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (Module.finrank ℚ E : ℝ) * (5 * (m : ℝ) ^ (-(3 / 2 : ℝ))) := fun m _ ↦ by
      have hcongr : ∑ 𝔓 ∈ P_fin.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = m),
            5 * (TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (-(3 / 2 : ℝ)) =
          ((P_fin.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = m)).card : ℝ) *
            (5 * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [Finset.sum_congr rfl fun 𝔓 h𝔓 ↦ by rw [(Finset.mem_filter.mp h𝔓).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hcard := TauCeti.card_filter_rationalPrimeBelow_le_finrank P_fin m
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    have hIcc_le : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
      have h := sum_Icc_rpow_neg_three_halves_le M
      have hsq : 0 ≤ 2 / Real.sqrt (max M 1 : ℕ) := by positivity
      linarith
    calc ∑ m ∈ Finset.Icc 1 M,
          ∑ 𝔓 ∈ P_fin.filter (fun 𝔓 ↦ TauCeti.rationalPrimeBelow 𝔓 = m),
            5 * (TauCeti.rationalPrimeBelow 𝔓 : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 M, (Module.finrank ℚ E : ℝ) * (5 * (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum hfib
      _ = 5 * (Module.finrank ℚ E : ℝ) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 5 * (Module.finrank ℚ E : ℝ) * 3 := by gcongr
      _ = 15 * (Module.finrank ℚ E : ℝ) := by ring
  calc ∑ A ∈ I_nz, ‖heckeVonMangoldt ψ A‖ *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E))))
      ≤ ∑ A ∈ I_nz, (2 * X / ω₁) * Real.exp (-X / 4) *
          ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) := Finset.sum_le_sum hpt
    _ = (2 * X / ω₁) * Real.exp (-X / 4) *
          ∑ A ∈ I_nz, ((Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) ^ (-(3 / 4 : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * X / ω₁) * Real.exp (-X / 4) * (15 * (Module.finrank ℚ E : ℝ)) := by
        gcongr
        exact hsum_A_le.trans (hS_le.trans hP_le)
    _ = 30 * (Module.finrank ℚ E : ℝ) * (X / ω₁) * Real.exp (-X / 4) := by ring

end PrimePowerBounds

end TauCeti.LFunctions

end
