/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_1_2.SchauderBasis
public import TauCeti.Analysis.LocallyConvex.FinalTopology
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.OperatorIdeal.Nuclear.Comparison

/-!
# The Dynin–Mityagin Theorem and Köthe Sequence Space Isomorphism

Operator-ideal singular-value bounds for compositions of three nuclear operators between Hilbert
spaces, the Dynin–Mityagin theorem establishing that every equicontinuous Schauder basis in a
nuclear polynormable space is absolute, its consequences for barrelled, Fréchet, and inductive
(strict LF) nuclear spaces, and the canonical Köthe sequence space isomorphism
`E ≃L[𝕜] KotheSeqSpace 𝕜 A 1` for nuclear Fréchet spaces with a Schauder basis.

## Main declarations

- `LocallyConvex.singularValue_le_div_of_summable`,
  `LocallyConvex.singularValue_comp_three_nuclear_le`,
  `LocallyConvex.biorthogonal_min_le_mul_singularValue`,
  `LocallyConvex.summable_biorthogonal_of_comp_three_nuclear`: approximation-number decay `O(k⁻³)`
  for a three-fold nuclear composition between Hilbert spaces and summability of biorthogonal
  diagonal coefficients.
- `LocallyConvex.SchauderBasis.IsEquicontinuous.isAbsolute_of_isNuclearSpace`: **Theorem 4.1.2.6
  (1)** (Dynin–Mityagin theorem): every equicontinuous Schauder basis in a nuclear polynormable
  space over `[RCLike 𝕜]` is absolute.
- `BarrelledSpace.of_real`,
  `LocallyConvex.SchauderBasis.isAbsolute_of_isNuclearSpace_of_barrelledSpace`,
  `LocallyConvex.SchauderBasis.isAbsolute_of_isNuclearSpace_of_isFrechetSpace`,
  `LocallyConvex.SchauderBasis.isAbsolute_of_isNuclearSpace_of_finalLocallyConvexTopology`,
  `LocallyConvex.SchauderBasis.isAbsolute_of_isNuclearSpace_of_finalLocallyConvexTopology_frechet`:
  **Theorem 4.1.2.6 (2) & (3)**: every Schauder basis in a barrelled, Fréchet, or locally convex
  inductive limit (in particular strict LF) nuclear space is equicontinuous and absolute.
- `LocallyConvex.SchauderBasis.isKotheMatrix_of_monotone`,
  `LocallyConvex.SchauderBasis.kotheSeqSpaceEquiv`,
  `LocallyConvex.SchauderBasis.exists_kotheSeqSpace_equiv_of_isNuclearSpace_of_isFrechetSpace`:
  explicit `ContinuousLinearEquiv` between a Fréchet space with an absolute Schauder basis (and
  hence any nuclear Fréchet space with a Schauder basis) and the Köthe sequence space
  `KotheSeqSpace 𝕜 A 1`.

## Source correspondence

- Manuscript Subsection `4.1.2.1` (`Theorem 4.1.2.6` and Köthe sequence space consequence), citing
  Jarchow, *Locally Convex Spaces*, Part III, Ch. 21 (§21.10, Thm. 21.10.1 / Dynin–Mityagin
  theorem) and Meise–Vogt, *Introduction to Functional Analysis*, Ch. 28 (§28.12).
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped BigOperators NNReal

/-! ### Real-to-`RCLike` barrelledness transfer -/

/-- A real barrelled space equipped with a compatible module structure over `[RCLike 𝕜]` is
barrelled over `𝕜`. -/
theorem BarrelledSpace.of_real {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [BarrelledSpace ℝ E] :
    BarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous p hp := by
    let pℝ : Seminorm ℝ E :=
      { toFun := p
        map_zero' := map_zero p
        add_le' := map_add_le_add p
        neg' := map_neg_eq_map p
        smul' := fun r x ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
            Real.norm_eq_abs] }
    exact Seminorm.continuous_of_lowerSemicontinuous pℝ hp

namespace LocallyConvex

/-! ### Operator-ideal singular-value lemmas for the Dynin–Mityagin proof -/

section OperatorIdealLemmas

/-- For any antitone summable sequence `a : ℕ → ℝ≥0`, `((n : ℝ) + 1) * a n ≤ ∑' k, a k`. -/
theorem singularValue_le_div_of_summable {a : ℕ → ℝ≥0} (ha_anti : Antitone a)
    (ha_sum : Summable a) (n : ℕ) :
    ((n : ℝ) + 1) * (a n : ℝ) ≤ ∑' k : ℕ, (a k : ℝ) := by
  have hsum : ((n : ℝ) + 1) * (a n : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (a k : ℝ) := by
    calc ((n : ℝ) + 1) * (a n : ℝ)
        = ∑ _k ∈ Finset.range (n + 1), (a n : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (n + 1), (a k : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ by
            exact_mod_cast ha_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact hsum.trans
    ((NNReal.summable_coe.mpr ha_sum).sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ (a k).coe_nonneg)

/-- The approximation numbers of a composition of three nuclear operators between Hilbert spaces
decay at rate `O((k + 1)⁻³)`. -/
theorem singularValue_comp_three_nuclear_le {𝕜 H₀ H₁ H₂ H₃ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]
    {J₁ : H₁ →L[𝕜] H₀} {J₂ : H₂ →L[𝕜] H₁} {J₃ : H₃ →L[𝕜] H₂}
    (hJ₁ : J₁ ∈ TauCeti.nuclearOperators 𝕜 H₁ H₀)
    (hJ₂ : J₂ ∈ TauCeti.nuclearOperators 𝕜 H₂ H₁)
    (hJ₃ : J₃ ∈ TauCeti.nuclearOperators 𝕜 H₃ H₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ((J₁.comp (J₂.comp J₃)).singularValue k : ℝ) ≤ C / ((k : ℝ) + 1) ^ 3 := by
  have hs₁ : Summable J₁.singularValue :=
    ContinuousLinearMap.summable_singularValue_of_mem_nuclearOperators hJ₁
  have hs₂ : Summable J₂.singularValue :=
    ContinuousLinearMap.summable_singularValue_of_mem_nuclearOperators hJ₂
  have hs₃ : Summable J₃.singularValue :=
    ContinuousLinearMap.summable_singularValue_of_mem_nuclearOperators hJ₃
  let S₁ : ℝ := ∑' n : ℕ, (J₁.singularValue n : ℝ)
  let S₂ : ℝ := ∑' n : ℕ, (J₂.singularValue n : ℝ)
  let S₃ : ℝ := ∑' n : ℕ, (J₃.singularValue n : ℝ)
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun n ↦ (J₁.singularValue n).coe_nonneg
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun n ↦ (J₂.singularValue n).coe_nonneg
  have hS₃ : 0 ≤ S₃ := tsum_nonneg fun n ↦ (J₃.singularValue n).coe_nonneg
  refine ⟨27 * S₁ * S₂ * S₃, by positivity, fun k ↦ ?_⟩
  let n : ℕ := k / 3
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle_k : n + (n + n) ≤ k := by omega
  have hanti : (J₁.comp (J₂.comp J₃)).singularValue k ≤
      (J₁.comp (J₂.comp J₃)).singularValue (n + (n + n)) :=
    (J₁.comp (J₂.comp J₃)).antitone_singularValue hle_k
  have hprod : (J₁.comp (J₂.comp J₃)).singularValue (n + (n + n)) ≤
      J₁.singularValue n * (J₂.singularValue n * J₃.singularValue n) :=
    (J₁.singularValue_comp_add_le_mul (J₂.comp J₃) n (n + n)).trans
      (mul_le_mul_right (J₂.singularValue_comp_add_le_mul J₃ n n) _)
  have h1 : (J₁.singularValue n : ℝ) ≤ S₁ / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact singularValue_le_div_of_summable J₁.antitone_singularValue hs₁ n
  have h2 : (J₂.singularValue n : ℝ) ≤ S₂ / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact singularValue_le_div_of_summable J₂.antitone_singularValue hs₂ n
  have h3 : (J₃.singularValue n : ℝ) ≤ S₃ / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact singularValue_le_div_of_summable J₃.antitone_singularValue hs₃ n
  have hstep : ((J₁.comp (J₂.comp J₃)).singularValue k : ℝ) ≤
      (S₁ * S₂ * S₃) / ((n : ℝ) + 1) ^ 3 := by
    calc ((J₁.comp (J₂.comp J₃)).singularValue k : ℝ)
        ≤ (J₁.singularValue n : ℝ) * ((J₂.singularValue n : ℝ) * (J₃.singularValue n : ℝ)) := by
          exact_mod_cast hanti.trans hprod
      _ ≤ (S₁ / ((n : ℝ) + 1)) * ((S₂ / ((n : ℝ) + 1)) * (S₃ / ((n : ℝ) + 1))) := by
          gcongr
      _ = (S₁ * S₂ * S₃) / ((n : ℝ) + 1) ^ 3 := by field_simp [hn_pos.ne']
  have hk_le_3n : (k : ℝ) + 1 ≤ 3 * ((n : ℝ) + 1) := by
    have hnat : k + 1 ≤ 3 * (n + 1) := by omega
    exact_mod_cast hnat
  have hcube : ((k : ℝ) + 1) ^ 3 ≤ 27 * ((n : ℝ) + 1) ^ 3 := by
    calc ((k : ℝ) + 1) ^ 3
        ≤ (3 * ((n : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le_3n 3
      _ = 27 * ((n : ℝ) + 1) ^ 3 := by ring
  refine hstep.trans ?_
  rw [div_le_div_iff₀ (pow_pos hn_pos 3) (pow_pos hk_pos 3)]
  have hS0 : 0 ≤ S₁ * S₂ * S₃ := by positivity
  calc S₁ * S₂ * S₃ * ((k : ℝ) + 1) ^ 3
      ≤ S₁ * S₂ * S₃ * (27 * ((n : ℝ) + 1) ^ 3) := mul_le_mul_of_nonneg_left hcube hS0
    _ = 27 * S₁ * S₂ * S₃ * ((n : ℝ) + 1) ^ 3 := by ring

/-- Lower bound for the `k`-th approximation number from a `(k + 1)`-element biorthogonal system
in the unit balls of `H₃` and `StrongDual 𝕜 H₀`: if `g i (J (v j)) = δ_{ij} d_i` with `δ ≤ d_i`,
then `δ ≤ (k + 1) * a_k(J)`. -/
theorem biorthogonal_min_le_mul_singularValue {𝕜 H₃ H₀ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₃] [NormedSpace 𝕜 H₃]
    [NormedAddCommGroup H₀] [NormedSpace 𝕜 H₀]
    (J : H₃ →L[𝕜] H₀) (k : ℕ)
    (v : Fin (k + 1) → H₃) (hv : ∀ i, ‖v i‖ ≤ 1)
    (g : Fin (k + 1) → StrongDual 𝕜 H₀) (hg : ∀ i, ‖g i‖ ≤ 1)
    (d : Fin (k + 1) → ℝ) (hd : ∀ i, 0 ≤ d i)
    (δ : ℝ) (hδ : ∀ i, δ ≤ d i)
    (hortho : ∀ i j, g i (J (v j)) = if i = j then (d i : 𝕜) else 0) :
    δ ≤ ((k : ℝ) + 1) * (J.singularValue k : ℝ) := by
  by_cases hδ_nonpos : δ ≤ 0
  · exact hδ_nonpos.trans (by positivity)
  push Not at hδ_nonpos
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let c₀ : ℝ≥0 := ⟨δ / ((k : ℝ) + 1), by positivity⟩
  suffices hc₀ : c₀ ≤ J.singularValue k by
    have hcoe : δ / ((k : ℝ) + 1) ≤ (J.singularValue k : ℝ) := hc₀
    rwa [div_le_iff₀ hk_pos, mul_comm] at hcoe
  rw [ContinuousLinearMap.le_singularValue_iff]
  intro R hR
  change δ / ((k : ℝ) + 1) ≤ ‖J - R‖
  rw [div_le_iff₀ hk_pos]
  let V : (Fin (k + 1) → 𝕜) →ₗ[𝕜] H₃ :=
    { toFun := fun c ↦ ∑ j : Fin (k + 1), c j • v j
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun a c ↦ by simp [Finset.smul_sum, smul_smul] }
  let L : (Fin (k + 1) → 𝕜) →ₗ[𝕜] H₀ := (R : H₃ →ₗ[𝕜] H₀).comp V
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hker
    have hL_inj : Function.Injective L := LinearMap.ker_eq_bot.mp hker
    let e : (Fin (k + 1) → 𝕜) ≃ₗ[𝕜] LinearMap.range L := LinearEquiv.ofInjective L hL_inj
    have hfin_dom : FiniteDimensional 𝕜 (LinearMap.range L) := Module.Finite.equiv e
    have hfinrank : Module.finrank 𝕜 (LinearMap.range L) = k + 1 := by
      rw [← e.finrank_eq, Module.finrank_fin_fun]
    have hrank_le : Module.rank 𝕜 (LinearMap.range L) ≤ (k : Cardinal) :=
      (Submodule.rank_mono (LinearMap.range_comp_le_range V (R : H₃ →ₗ[𝕜] H₀))).trans hR
    rw [← Module.finrank_eq_rank, hfinrank] at hrank_le
    have hnat : k + 1 ≤ k := Nat.cast_le.mp hrank_le
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hRVc : R (V c) = 0 := hc_ker
  obtain ⟨i₀, -, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) (fun i ↦ ‖c i‖)
      Finset.univ_nonempty
  have hci₀_pos : 0 < ‖c i₀‖ := by
    have hex : ∃ j, c j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hc_ne (funext h0)
    obtain ⟨j, hj⟩ := hex
    exact (norm_pos_iff.mpr hj).trans_le (hi₀_max j (Finset.mem_univ j))
  have hVc_norm : ‖V c‖ ≤ ((k : ℝ) + 1) * ‖c i₀‖ := by
    calc ‖V c‖ = ‖∑ j : Fin (k + 1), c j • v j‖ := rfl
      _ ≤ ∑ j : Fin (k + 1), ‖c j • v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin (k + 1), ‖c j‖ * ‖v j‖ :=
          Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ _j : Fin (k + 1), ‖c i₀‖ * 1 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hi₀_max j (Finset.mem_univ j)) (hv j) (norm_nonneg _) hci₀_pos.le
      _ = ((k : ℝ) + 1) * ‖c i₀‖ := by simp
  have hgi₀ : g i₀ (J (V c)) = c i₀ * (d i₀ : 𝕜) := by
    simp only [V, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, hortho]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))),
        c j * (if i₀ = j then (d i₀ : 𝕜) else 0) = if j = i₀ then c i₀ * (d i₀ : 𝕜) else 0 :=
      fun j _ ↦ by
        by_cases hji : j = i₀
        · subst hji; simp
        · simp [Ne.symm hji, hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hnorm_lhs : ‖g i₀ (J (V c))‖ = d i₀ * ‖c i₀‖ := by
    rw [hgi₀, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hd i₀), mul_comm]
  have hnorm_rhs : ‖g i₀ (J (V c))‖ ≤ ‖J - R‖ * (((k : ℝ) + 1) * ‖c i₀‖) := by
    have hsub : J (V c) = (J - R) (V c) := by simp [hRVc]
    rw [hsub]
    calc ‖g i₀ ((J - R) (V c))‖
        ≤ ‖g i₀‖ * ‖(J - R) (V c)‖ := (g i₀).le_opNorm _
      _ ≤ 1 * (‖J - R‖ * ‖V c‖) := by
          gcongr
          · exact hg i₀
          · exact (J - R).le_opNorm _
      _ = ‖J - R‖ * ‖V c‖ := one_mul _
      _ ≤ ‖J - R‖ * (((k : ℝ) + 1) * ‖c i₀‖) :=
          mul_le_mul_of_nonneg_left hVc_norm (norm_nonneg _)
  have hmul : δ * ‖c i₀‖ ≤ (‖J - R‖ * ((k : ℝ) + 1)) * ‖c i₀‖ := by
    calc δ * ‖c i₀‖
        ≤ d i₀ * ‖c i₀‖ := mul_le_mul_of_nonneg_right (hδ i₀) hci₀_pos.le
      _ = ‖g i₀ (J (V c))‖ := hnorm_lhs.symm
      _ ≤ ‖J - R‖ * (((k : ℝ) + 1) * ‖c i₀‖) := hnorm_rhs
      _ = (‖J - R‖ * ((k : ℝ) + 1)) * ‖c i₀‖ := by ring
  exact le_of_mul_le_mul_right hmul hci₀_pos

/-- **Biorthogonal summability for three-fold nuclear compositions**: if `J = J₁ ∘ J₂ ∘ J₃` is a
composition of three nuclear operators between Hilbert spaces and `(v_m, g_m)` is a unit-ball
biorthogonal system with nonnegative diagonal entries `g_i (J (v_j)) = δ_{ij} d_i`, then
`Summable d`. -/
theorem summable_biorthogonal_of_comp_three_nuclear {𝕜 H₀ H₁ H₂ H₃ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃] [CompleteSpace H₃]
    {J₁ : H₁ →L[𝕜] H₀} {J₂ : H₂ →L[𝕜] H₁} {J₃ : H₃ →L[𝕜] H₂}
    (hJ₁ : J₁ ∈ TauCeti.nuclearOperators 𝕜 H₁ H₀)
    (hJ₂ : J₂ ∈ TauCeti.nuclearOperators 𝕜 H₂ H₁)
    (hJ₃ : J₃ ∈ TauCeti.nuclearOperators 𝕜 H₃ H₂)
    (v : ℕ → H₃) (hv : ∀ m, ‖v m‖ ≤ 1)
    (g : ℕ → StrongDual 𝕜 H₀) (hg : ∀ m, ‖g m‖ ≤ 1)
    (d : ℕ → ℝ) (hd : ∀ m, 0 ≤ d m)
    (hortho : ∀ i j, g i ((J₁.comp (J₂.comp J₃)) (v j)) = if i = j then (d i : 𝕜) else 0) :
    Summable d := by
  let J : H₃ →L[𝕜] H₀ := J₁.comp (J₂.comp J₃)
  obtain ⟨C, hC0, hC⟩ := singularValue_comp_three_nuclear_le hJ₁ hJ₂ hJ₃
  have hsum_inv : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr h2
    refine hshift.congr fun n ↦ ?_
    simp [one_div]
  refine summable_of_sum_le (c := C * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) hd fun s ↦ ?_
  let e₀ : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → ℝ := fun i ↦ d (e₀ i)
  let σ : Equiv.Perm (Fin s.card) := Tuple.sortDesc f
  let e : Fin s.card ≃ s := σ.trans e₀
  have he_anti : Antitone (fun r : Fin s.card ↦ d (e r)) := Tuple.antitone_sortDesc f
  have hbound : ∀ r : Fin s.card, d (e r) ≤ C * ((1 : ℝ) / ((r.1 : ℝ) + 1) ^ 2) := fun r ↦ by
    let idx : Fin (r.1 + 1) → ℕ := fun i ↦ (e ⟨i.1, by omega⟩ : ℕ)
    have hidx_inj : Function.Injective idx := fun i j hij ↦ by
      have hsub : e ⟨i.1, by omega⟩ = e ⟨j.1, by omega⟩ := Subtype.ext hij
      have hfin : (⟨i.1, by omega⟩ : Fin s.card) = ⟨j.1, by omega⟩ := e.injective hsub
      exact Fin.ext (congrArg (fun x : Fin s.card ↦ x.1) hfin)
    have hmin : d (e r) ≤ ((r.1 : ℝ) + 1) * (J.singularValue r.1 : ℝ) :=
      biorthogonal_min_le_mul_singularValue J r.1
        (fun i ↦ v (idx i)) (fun i ↦ hv (idx i))
        (fun i ↦ g (idx i)) (fun i ↦ hg (idx i))
        (fun i ↦ d (idx i)) (fun i ↦ hd (idx i))
        (d (e r))
        (fun i ↦ he_anti (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.2)))
        (fun i j ↦ by
          have h : g (idx i) (J (v (idx j))) =
              if idx i = idx j then (d (idx i) : 𝕜) else 0 := hortho (idx i) (idx j)
          by_cases hij : i = j
          · subst hij; simpa using h
          · have hne : idx i ≠ idx j := fun h' ↦ hij (hidx_inj h')
            simpa [hij, hne] using h)
    have hr_pos : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
    calc d (e r)
        ≤ ((r.1 : ℝ) + 1) * (J.singularValue r.1 : ℝ) := hmin
      _ ≤ ((r.1 : ℝ) + 1) * (C / ((r.1 : ℝ) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left (hC r.1) hr_pos.le
      _ = C * ((1 : ℝ) / ((r.1 : ℝ) + 1) ^ 2) := by
          field_simp [hr_pos.ne']
  have hsum_eq : ∑ m ∈ s, d m = ∑ r : Fin s.card, d (e r) := by
    rw [← Finset.sum_attach s d]
    exact (Fintype.sum_equiv e (fun r ↦ d (e r)) (fun x ↦ d x.1) fun _ ↦ rfl).symm
  calc ∑ m ∈ s, d m
      = ∑ r : Fin s.card, d (e r) := hsum_eq
    _ ≤ ∑ r : Fin s.card, C * ((1 : ℝ) / ((r.1 : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun r _ ↦ hbound r
    _ = C * ∑ n ∈ Finset.range s.card, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) s.card]
    _ ≤ C * ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (hsum_inv.sum_le_tsum (Finset.range s.card) fun _ _ ↦ by positivity) hC0

end OperatorIdealLemmas

/-! ### Theorem 4.1.2.6 (1): The Dynin–Mityagin Theorem -/

namespace SchauderBasis

section DyninMityagin

/-- Helper step in a nuclear space over `[RCLike 𝕜]`: every continuous Hilbert seminorm `h` is
dominated by a continuous Hilbert seminorm `h'` whose local linking map is nuclear. -/
private theorem exists_hilbert_nuclear_step {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [IsNuclearSpace 𝕜 E] {h : Seminorm 𝕜 E} (hh : Continuous h) :
    ∃ (h' : Seminorm 𝕜 E) (_ : Continuous h') (_ : h'.IsHilbert) (hle : h ≤ h'),
      Seminorm.localLinkingOfLe hle ∈
        TauCeti.nuclearOperators 𝕜 h'.LocalCompletion h.LocalCompletion := by
  obtain ⟨q, hq_cont, hle_q, hnuc⟩ :=
    (‹IsNuclearSpace 𝕜 E›).exists_le_mem_nuclearOperators h hh
  obtain ⟨h', hh'_cont, hh'_hilb, hq_le⟩ := IsNuclearSpace.exists_isHilbert_between hq_cont
  refine ⟨h', hh'_cont, hh'_hilb, hle_q.trans hq_le, ?_⟩
  rw [← Seminorm.localLinkingOfLe_comp hle_q hq_le]
  exact TauCeti.comp_right_mem_nuclearOperators hnuc _

/-- **Theorem 4.1.2.6 (1) (Dynin–Mityagin Theorem)**: in any nuclear polynormable space over
`[RCLike 𝕜]`, every equicontinuous Schauder basis is absolute. -/
theorem IsEquicontinuous.isAbsolute_of_isNuclearSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    {b : SchauderBasis 𝕜 E} (hb : b.IsEquicontinuous) : b.IsAbsolute := by
  rw [isAbsolute_iff_norm_mul]
  intro p hp
  obtain ⟨q, hq_cont, hq_bound⟩ := hb.exists_seminorm_bound_term hp
  obtain ⟨h₀, hh₀_cont, hh₀_hilb, hq_le_h₀⟩ := IsNuclearSpace.exists_isHilbert_between hq_cont
  obtain ⟨h₁, hh₁_cont, hh₁_hilb, h₀₁, hJ₁⟩ := exists_hilbert_nuclear_step hh₀_cont
  obtain ⟨h₂, hh₂_cont, hh₂_hilb, h₁₂, hJ₂⟩ := exists_hilbert_nuclear_step hh₁_cont
  obtain ⟨h₃, hh₃_cont, hh₃_hilb, h₂₃, hJ₃⟩ := exists_hilbert_nuclear_step hh₂_cont
  let _ : InnerProductSpace 𝕜 h₀.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₀_hilb
  let _ : InnerProductSpace 𝕜 h₁.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₁_hilb
  let _ : InnerProductSpace 𝕜 h₂.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₂_hilb
  let _ : InnerProductSpace 𝕜 h₃.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hh₃_hilb
  have h₀₃ : h₀ ≤ h₃ := h₀₁.trans (h₁₂.trans h₂₃)
  have hp_le_h₃ : ∀ m : ℕ, p (b m) ≤ h₃ (b m) := fun m ↦ by
    have hpq : p (b m) ≤ q (b m) := by simpa using hq_bound m (b m)
    exact hpq.trans ((hq_le_h₀ (b m)).trans (h₀₃ (b m)))
  have hcomp_eq : (Seminorm.localLinkingOfLe h₀₁).comp
      ((Seminorm.localLinkingOfLe h₁₂).comp (Seminorm.localLinkingOfLe h₂₃)) =
      Seminorm.localLinkingOfLe h₀₃ := by
    rw [Seminorm.localLinkingOfLe_comp h₁₂ h₂₃, Seminorm.localLinkingOfLe_comp h₀₁ (h₁₂.trans h₂₃)]
  let d : ℕ → ℝ := fun m ↦ if p (b m) = 0 then 0 else p (b m) / h₃ (b m)
  have hd_nonneg : ∀ m : ℕ, 0 ≤ d m := fun m ↦ by
    dsimp only [d]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (apply_nonneg p _) (apply_nonneg h₃ _)
  let v : ℕ → h₃.LocalCompletion := fun m ↦
    if p (b m) = 0 then 0 else ((h₃ (b m))⁻¹ : 𝕜) • h₃.toLocalCompletion (b m)
  have hv_norm : ∀ m : ℕ, ‖v m‖ ≤ 1 := fun m ↦ by
    dsimp only [v]
    split_ifs with hp0
    · simp
    · have hp_pos : 0 < p (b m) := lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hp0)
      have hh₃_pos : 0 < h₃ (b m) := hp_pos.trans_le (hp_le_h₃ m)
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hh₃_pos,
        Seminorm.norm_toLocalCompletion, inv_mul_cancel₀ hh₃_pos.ne']
  let g : ℕ → StrongDual 𝕜 h₀.LocalCompletion := fun m ↦
    if p (b m) = 0 then 0
    else h₀.localCompletionLift ((p (b m) : 𝕜) • (b.coord m).toLinearMap) 1 fun u ↦ by
      simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p _), one_mul, mul_comm (p (b m))]
      exact (hq_bound m u).trans (hq_le_h₀ u)
  have hg_norm : ∀ m : ℕ, ‖g m‖ ≤ 1 := fun m ↦ by
    dsimp only [g]
    split_ifs
    · simp
    · exact h₀.norm_localCompletionLift_le _ 1 zero_le_one _
  have hortho : ∀ i j : ℕ,
      g i (((Seminorm.localLinkingOfLe h₀₁).comp
        ((Seminorm.localLinkingOfLe h₁₂).comp (Seminorm.localLinkingOfLe h₂₃))) (v j)) =
      if i = j then (d i : 𝕜) else 0 := fun i j ↦ by
    rw [hcomp_eq]
    by_cases hpi : p (b i) = 0
    · simp [g, d, hpi]
    · by_cases hpj : p (b j) = 0
      · have hij : i ≠ j := fun h ↦ hpi (h ▸ hpj)
        simp [v, hpj, hij]
      · have hpi_pos : 0 < p (b i) := lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hpi)
        have hh₃j_pos : 0 < h₃ (b j) :=
          (lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hpj)).trans_le (hp_le_h₃ j)
        simp only [v, g, d, hpi, hpj, ↓reduceIte, map_smul,
          Seminorm.localLinkingOfLe_apply_toLocalCompletion,
          Seminorm.localCompletionLift_apply_toLocalCompletion,
          LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, b.coord_basis_self, mul_one]
          rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, inv_mul_eq_div]
        · simp [b.coord_basis_of_ne hij, hij]
  have hd_sum : Summable d :=
    summable_biorthogonal_of_comp_three_nuclear hJ₁ hJ₂ hJ₃ v hv_norm g hg_norm d hd_nonneg hortho
  obtain ⟨r, hr_cont, hr_bound⟩ := hb.exists_seminorm_bound_term hh₃_cont
  let D : ℝ≥0 := ⟨∑' m : ℕ, d m, tsum_nonneg hd_nonneg⟩
  refine ⟨D • r, hr_cont.const_smul (D : ℝ), fun u ↦ ?_⟩
  have hterm_le : ∀ m : ℕ, ‖b.coord m u‖ * p (b m) ≤ d m * r u := fun m ↦ by
    dsimp only [d]
    split_ifs with hp0
    · rw [hp0, mul_zero, zero_mul]
    · have hp_pos : 0 < p (b m) := lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hp0)
      have hh₃_pos : 0 < h₃ (b m) := hp_pos.trans_le (hp_le_h₃ m)
      calc ‖b.coord m u‖ * p (b m)
          = (‖b.coord m u‖ * h₃ (b m)) * (p (b m) / h₃ (b m)) := by field_simp [hh₃_pos.ne']
        _ ≤ r u * (p (b m) / h₃ (b m)) :=
            mul_le_mul_of_nonneg_right (hr_bound m u) (div_nonneg hp_pos.le hh₃_pos.le)
        _ = (p (b m) / h₃ (b m)) * r u := mul_comm _ _
  have hsum_u : Summable (fun m : ℕ ↦ ‖b.coord m u‖ * p (b m)) :=
    (hd_sum.mul_right (r u)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _)) hterm_le
  refine ⟨hsum_u, ?_⟩
  calc ∑' m : ℕ, ‖b.coord m u‖ * p (b m)
      ≤ ∑' m : ℕ, d m * r u := hsum_u.tsum_le_tsum hterm_le (hd_sum.mul_right (r u))
    _ = (∑' m : ℕ, d m) * r u := tsum_mul_right
    _ = (D • r) u := rfl

end DyninMityagin

/-! ### Theorem 4.1.2.6 (2) & (3): Barrelled, Fréchet, and strict LF nuclear spaces -/

section BarrelledFrechetLF

/-- Every Schauder basis in a barrelled nuclear polynormable space over `[RCLike 𝕜]` is absolute.
-/
theorem isAbsolute_of_isNuclearSpace_of_barrelledSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [PolynormableSpace 𝕜 E] [BarrelledSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) : b.IsAbsolute :=
  b.isEquicontinuous_of_barrelledSpace.isAbsolute_of_isNuclearSpace

/-- Every Schauder basis in a Fréchet space is equicontinuous. -/
theorem isEquicontinuous_of_isFrechetSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [hF : IsFrechetSpace 𝕜 E] (b : SchauderBasis 𝕜 E) : b.IsEquicontinuous := by
  have _ : BarrelledSpace 𝕜 E := hF.barrelledSpace
  exact b.isEquicontinuous_of_barrelledSpace

/-- **Theorem 4.1.2.6 (2)**: every Schauder basis in a nuclear Fréchet space over `[RCLike 𝕜]` is
absolute (and hence equicontinuous and unconditional). -/
theorem isAbsolute_of_isNuclearSpace_of_isFrechetSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) : b.IsAbsolute := by
  have _ : IsUniformAddGroup E := hF.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  exact b.isEquicontinuous_of_isFrechetSpace.isAbsolute_of_isNuclearSpace

/-- Every Schauder basis in a locally convex inductive limit (`TauCeti.finalLocallyConvexTopology`)
of barrelled spaces over `[RCLike 𝕜]` is equicontinuous. -/
theorem isEquicontinuous_of_finalLocallyConvexTopology {𝕜 ι E : Type*} {F : ι → Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, IsTopologicalAddGroup (F i)] [∀ i, ContinuousSMul 𝕜 (F i)]
    [∀ i, BarrelledSpace ℝ (F i)]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    (f : ∀ i, F i →ₗ[𝕜] E)
    (htop : tE = TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ)
    (b : SchauderBasis 𝕜 E) : b.IsEquicontinuous := by
  subst htop
  let _ : TopologicalSpace E := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have _ : PolynormableSpace 𝕜 E := TauCeti.FinalLocallyConvexTopology.polynormableSpace f
  have _ : BarrelledSpace ℝ E :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace fun i ↦ (f i).restrictScalars ℝ
  have _ : BarrelledSpace 𝕜 E := BarrelledSpace.of_real
  exact b.isEquicontinuous_of_barrelledSpace

/-- **Theorem 4.1.2.6 (3)**: every Schauder basis in a nuclear locally convex inductive limit
(`TauCeti.finalLocallyConvexTopology`) of barrelled spaces over `[RCLike 𝕜]` is absolute. -/
theorem isAbsolute_of_isNuclearSpace_of_finalLocallyConvexTopology
    {𝕜 ι E : Type*} {F : ι → Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, IsTopologicalAddGroup (F i)] [∀ i, ContinuousSMul 𝕜 (F i)]
    [∀ i, BarrelledSpace ℝ (F i)]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] (f : ∀ i, F i →ₗ[𝕜] E)
    (htop : tE = TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ)
    [IsNuclearSpace 𝕜 E] (b : SchauderBasis 𝕜 E) : b.IsAbsolute := by
  subst htop
  let _ : TopologicalSpace E := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have _ : ContinuousSMul 𝕜 E := TauCeti.FinalLocallyConvexTopology.continuousSMul f
  have _ : PolynormableSpace 𝕜 E := TauCeti.FinalLocallyConvexTopology.polynormableSpace f
  have _ : IsTopologicalAddGroup E := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have _ : BarrelledSpace ℝ E :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace fun i ↦ (f i).restrictScalars ℝ
  have _ : BarrelledSpace 𝕜 E := BarrelledSpace.of_real
  exact b.isAbsolute_of_isNuclearSpace_of_barrelledSpace

/-- **Theorem 4.1.2.6 (3) (LF-space specialization)**: every Schauder basis in a nuclear locally
convex inductive limit of Fréchet spaces (in particular, any strict nuclear LF-space) over
`[RCLike 𝕜]` is absolute. -/
theorem isAbsolute_of_isNuclearSpace_of_finalLocallyConvexTopology_frechet
    {𝕜 ι E : Type*} {F : ι → Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, Module ℝ (F i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F i)] [∀ i, UniformSpace (F i)]
    [hF : ∀ i, IsFrechetSpace 𝕜 (F i)]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] (f : ∀ i, F i →ₗ[𝕜] E)
    (htop : tE = TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ)
    [IsNuclearSpace 𝕜 E] (b : SchauderBasis 𝕜 E) : b.IsAbsolute := by
  have _ : ∀ i, IsUniformAddGroup (F i) := fun i ↦ (hF i).isUniformAddGroup
  have _ : ∀ i, ContinuousSMul 𝕜 (F i) := fun i ↦
    (PolynormableSpace.withSeminorms 𝕜 (F i)).continuousSMul
  have _ : ∀ i, ContinuousSMul ℝ (F i) := fun i ↦ IsScalarTower.continuousSMul 𝕜
  have _ : ∀ i, BaireSpace (F i) := fun i ↦ (hF i).baireSpace
  have _ : ∀ i, BarrelledSpace ℝ (F i) := fun i ↦ inferInstance
  exact b.isAbsolute_of_isNuclearSpace_of_finalLocallyConvexTopology f htop

end BarrelledFrechetLF

/-! ### Köthe sequence space isomorphism for absolute bases and nuclear Fréchet spaces -/

section KotheIsomorphism

/-- Given a monotone generating sequence of seminorms `p` on a Hausdorff space `E` with a Schauder
basis `b`, the matrix `A m k = p k (b m)` is a Köthe matrix. -/
theorem isKotheMatrix_of_monotone {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    (b : SchauderBasis 𝕜 E) {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hp_mono : Monotone p) :
    KotheSeqSpace.IsKotheMatrix (fun m k ↦ p k (b m)) := by
  have _ : IsTopologicalAddGroup E := hp.isTopologicalAddGroup
  refine ⟨fun m k ↦ apply_nonneg (p k) (b m), fun m k₁ k₂ h ↦ hp_mono h (b m), fun m ↦ ?_⟩
  by_contra! hzero
  have h0 : ∀ k : ℕ, p k (b m) = 0 := fun k ↦ le_antisymm (hzero k) (apply_nonneg (p k) (b m))
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds
      (by simp [Ne.symm (b.basis_ne_zero m)] : (0 : E) ∈ ({b m}ᶜ : Set E)))
  refine hsub ?_ rfl
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hr fun k _ ↦ by simpa [h0 k] using hr

/-- `KotheSeqSpace.ValidParams` witness for the matrix `A m k = p k (b m)` at exponent `1`. -/
theorem validParams_of_monotone {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    (b : SchauderBasis 𝕜 E) {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hp_mono : Monotone p) :
    KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1 :=
  ⟨b.isKotheMatrix_of_monotone hp hp_mono, Or.inr le_rfl⟩

/-- In a Fréchet space with monotone generating seminorms `p`, every sequence
`a ∈ KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1` defines an unconditionally summable series
`∑' m, a m • b m` in `E`. -/
theorem summable_smul_basis_of_kotheSeqSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hp_mono : Monotone p)
    (a : KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1) :
    Summable (fun m : ℕ ↦ a m • b m) := by
  have _ : IsUniformAddGroup E := hF.isUniformAddGroup
  have _ : CompleteSpace E := hF.completeSpace
  rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_sum_vanishing]
  intro V hV
  obtain ⟨⟨s₀, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hV
  let k : ℕ := s₀.sup id
  have hsup_le : s₀.sup p ≤ p k :=
    Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)
  have hsum_k : Summable (fun m : ℕ ↦ ‖a m‖ * p k (b m)) := by
    simpa only [Real.rpow_one] using
      (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem k
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsum_k r hr
  refine ⟨s, fun t ht ↦ hsub ?_⟩
  rw [Seminorm.mem_ball_zero]
  calc (s₀.sup p) (∑ m ∈ t, a m • b m)
      ≤ p k (∑ m ∈ t, a m • b m) := hsup_le _
    _ ≤ ∑ m ∈ t, p k (a m • b m) :=
        Finset.le_sum_of_subadditive (p k) (map_zero (p k)).le (map_add_le_add (p k)) t _
    _ = ∑ m ∈ t, ‖a m‖ * p k (b m) :=
        Finset.sum_congr rfl fun m _ ↦ map_smul_eq_mul (p k) (a m) (b m)
    _ ≤ ‖∑ m ∈ t, ‖a m‖ * p k (b m)‖ := Real.le_norm_self _
    _ < r := hs t ht

/-- **Köthe sequence space isomorphism**: every Fréchet space `E` over `[RCLike 𝕜]` equipped with
an absolute Schauder basis `b` and monotone generating seminorm sequence `p` is linearly and
topologically isomorphic to `KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1` via the coefficient map
`u ↦ (b.coord m u)_m`. -/
noncomputable def kotheSeqSpaceEquiv {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute) {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) (hp_mono : Monotone p)
    [KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1] :
    E ≃L[𝕜] KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1 := by
  have _ : IsUniformAddGroup E := hF.isUniformAddGroup
  have _ : T2Space E := hF.t2Space
  have _ : CompleteSpace E := hF.completeSpace
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let A : ℕ → ℕ → ℝ := fun m k ↦ p k (b m)
  have hmem_coord : ∀ u : E, KotheSeqSpace.IsKotheSeq 𝕜 A 1 (fun m ↦ b.coord m u) := fun u ↦ by
    rw [KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl]
    intro k
    obtain ⟨_, _, hsum⟩ := isAbsolute_iff_norm_mul.mp hb (p k) (hp.continuous_seminorm k)
    simpa only [Real.rpow_one] using (hsum u).1
  let toFun : E →ₗ[𝕜] KotheSeqSpace 𝕜 A 1 :=
    { toFun := fun u ↦ ⟨fun m ↦ b.coord m u, hmem_coord u⟩
      map_add' := fun u v ↦ KotheSeqSpace.ext_of_forall fun m ↦ map_add (b.coord m) u v
      map_smul' := fun c u ↦ KotheSeqSpace.ext_of_forall fun m ↦ map_smul (b.coord m) c u }
  have hsum_inv : ∀ a : KotheSeqSpace 𝕜 A 1, Summable (fun m : ℕ ↦ a m • b m) :=
    b.summable_smul_basis_of_kotheSeqSpace hp hp_mono
  let invFun : KotheSeqSpace 𝕜 A 1 →ₗ[𝕜] E :=
    { toFun := fun a ↦ ∑' m : ℕ, a m • b m
      map_add' := fun a₁ a₂ ↦ by
        simp only [KotheSeqSpace.coe_add, add_smul]
        exact (hsum_inv a₁).tsum_add (hsum_inv a₂)
      map_smul' := fun c a ↦ by
        simp only [KotheSeqSpace.coe_smul, smul_eq_mul, RingHom.id_apply]
        have h1 : HasSum (fun m : ℕ ↦ c • (a m • b m)) (c • ∑' m : ℕ, a m • b m) :=
          (hsum_inv a).hasSum.const_smul c
        have h2 : (fun m : ℕ ↦ (c * a m) • b m) = fun m : ℕ ↦ c • (a m • b m) :=
          funext fun m ↦ mul_smul c (a m) (b m)
        rw [h2, h1.tsum_eq] }
  have hleft : invFun.comp toFun = LinearMap.id := by
    ext u
    exact (hb.isUnconditional.hasSum u).tsum_eq
  have hright : toFun.comp invFun = LinearMap.id := by
    ext a m
    exact b.coord_eq_of_tendsto_sum (hsum_inv a).hasSum.tendsto_sum_nat m
  have hcont_to : Continuous toFun := by
    refine hp.continuous_of_isBounded (KotheSeqSpace.withSeminorms 𝕜 A 1) toFun fun k ↦ ?_
    obtain ⟨q, hq_cont, hq_le⟩ := isAbsolute_iff_norm_mul.mp hb (p k) (hp.continuous_seminorm k)
    obtain ⟨s, C, -, hqs⟩ := Seminorm.bound_of_continuous hp q hq_cont
    refine ⟨s, C, fun u ↦ ?_⟩
    change KotheSeqSpace.seminorm 𝕜 A 1 k (toFun u) ≤ (C • s.sup p) u
    rw [KotheSeqSpace.seminorm_eq_tsum le_rfl k (toFun u)]
    simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, KotheSeqSpace.coe_mk, Real.rpow_one,
      div_one]
    exact (hq_le u).2.trans (hqs u)
  have hcont_inv : Continuous invFun := by
    refine (KotheSeqSpace.withSeminorms 𝕜 A 1).continuous_of_isBounded hp invFun fun k ↦ ?_
    refine ⟨{k}, 1, fun a ↦ ?_⟩
    simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
    have hlim : Tendsto (fun N : ℕ ↦ p k (∑ m ∈ Finset.range N, a m • b m)) atTop
        (𝓝 (p k (invFun a))) :=
      ((hp.continuous_seminorm k).tendsto (invFun a)).comp (hsum_inv a).hasSum.tendsto_sum_nat
    have hsum_k : Summable (fun m : ℕ ↦ ‖a m‖ * p k (b m)) := by
      simpa only [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl 1)).mp a.mem k
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    calc p k (∑ m ∈ Finset.range N, a m • b m)
        ≤ ∑ m ∈ Finset.range N, p k (a m • b m) :=
          Finset.le_sum_of_subadditive (p k) (map_zero (p k)).le (map_add_le_add (p k)) _ _
      _ = ∑ m ∈ Finset.range N, ‖a m‖ * p k (b m) :=
          Finset.sum_congr rfl fun m _ ↦ map_smul_eq_mul (p k) (a m) (b m)
      _ ≤ ∑' m : ℕ, ‖a m‖ * p k (b m) :=
          hsum_k.sum_le_tsum (Finset.range N) fun m _ ↦
            mul_nonneg (norm_nonneg _) (apply_nonneg (p k) _)
      _ = KotheSeqSpace.seminorm 𝕜 A 1 k a := by
          rw [KotheSeqSpace.seminorm_eq_tsum le_rfl k a]
          simp only [Real.rpow_one, div_one, A]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap toFun invFun hright hleft
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

@[simp, grind =]
theorem kotheSeqSpaceEquiv_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute) {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) (hp_mono : Monotone p)
    [KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1] (u : E) (m : ℕ) :
    b.kotheSeqSpaceEquiv hb hp hp_mono u m = b.coord m u := rfl

@[simp, grind =]
theorem kotheSeqSpaceEquiv_basis {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute) {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) (hp_mono : Monotone p)
    [KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1] (m : ℕ) :
    b.kotheSeqSpaceEquiv hb hp hp_mono (b m) = KotheSeqSpace.single m 1 := by
  refine KotheSeqSpace.ext_of_forall fun i ↦ ?_
  rw [kotheSeqSpaceEquiv_apply, b.ortho i m, KotheSeqSpace.single_apply]

@[simp, grind =]
theorem kotheSeqSpaceEquiv_symm_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) (hb : b.IsAbsolute) {p : ℕ → Seminorm 𝕜 E}
    (hp : WithSeminorms p) (hp_mono : Monotone p)
    [KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1]
    (a : KotheSeqSpace 𝕜 (fun m k ↦ p k (b m)) 1) :
    (b.kotheSeqSpaceEquiv hb hp hp_mono).symm a = ∑' m : ℕ, a m • b m := rfl

/-- **Köthe sequence space representation of nuclear Fréchet spaces with a Schauder basis**: every
nuclear Fréchet space `E` over `[RCLike 𝕜]` admitting a Schauder basis `b` is linearly and
topologically isomorphic to `KotheSeqSpace 𝕜 A 1` for a Köthe matrix `A : ℕ → ℕ → ℝ`, via an
isomorphism sending each vector to its basis coefficient sequence and each basis vector `b m` to
`KotheSeqSpace.single m 1`. -/
theorem exists_kotheSeqSpace_equiv_of_isNuclearSpace_of_isFrechetSpace
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [hF : IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] (b : SchauderBasis 𝕜 E) :
    ∃ (A : ℕ → ℕ → ℝ) (hA : KotheSeqSpace.IsKotheMatrix A),
      have _ : KotheSeqSpace.ValidParams A 1 := ⟨hA, Or.inr le_rfl⟩
      ∃ e : E ≃L[𝕜] KotheSeqSpace 𝕜 A 1,
        (∀ u m, e u m = b.coord m u) ∧
        (∀ m, e (b m) = KotheSeqSpace.single m 1) := by
  have _ : T2Space E := hF.t2Space
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  have hb : b.IsAbsolute := b.isAbsolute_of_isNuclearSpace_of_isFrechetSpace
  have hA : KotheSeqSpace.IsKotheMatrix (fun m k ↦ p k (b m)) :=
    b.isKotheMatrix_of_monotone hp hp_mono
  have _ : KotheSeqSpace.ValidParams (fun m k ↦ p k (b m)) 1 := ⟨hA, Or.inr le_rfl⟩
  exact ⟨fun m k ↦ p k (b m), hA, b.kotheSeqSpaceEquiv hb hp hp_mono,
    fun u m ↦ rfl, fun m ↦ b.kotheSeqSpaceEquiv_basis hb hp hp_mono m⟩

end KotheIsomorphism

end SchauderBasis

end LocallyConvex
