/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Basic

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.NumberTheory.GeometryOfNumbers.SupNormMinima
import TauCeti.NumberTheory.Height.Arakelov.Comparison
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Ideal
import TauCeti.RingTheory.DedekindDomain.PseudoBasis

/-!
# Bombieri–Vaaler Siegel's Lemma over Arbitrary Number Fields

We prove the Bombieri–Vaaler version of Siegel's lemma for an arbitrary number field `K`:
every nonzero subspace `V ≤ K^ι` of dimension `k` contains a nonzero integral point
`x ∈ V ∩ (𝓞 K)^ι` whose absolute multiplicative height satisfies

  `H(x) ≤ siegelConst K * H_2(V) ^ (1 / k)`,

where `siegelConst K = √2 * (√|discr K|) ^ (1 / [K : ℚ])` depends only on `K` (and NOT on
`#ι` or `k`), and `H_2(V) = Submodule.subspaceHeight V` is the absolute Euclidean Arakelov height
of `V`. As a corollary, any homogeneous linear system `A *ᵥ x = 0` over `K` with `M < N` rows and
columns admits a nonzero integral solution `x ∈ (𝓞 K)^N` satisfying

  `h(x) ≤ log (siegelConst K) + (M * (log N / 2) + ∑ i, h(A i)) / (N - M)`,

where `h(y) = Height.logHeight y / [K : ℚ]` is the absolute logarithmic height.

## Main declarations

- `NumberField.siegelConst`: the field-dependent constant `√2 * (√|discr K|) ^ (1 / [K : ℚ])`.
- `NumberField.exists_ne_zero_mem_mulHeight_rpow_le_subspaceHeight`: subspace Siegel's lemma.
- `NumberField.exists_ne_zero_mulVec_eq_zero_mulHeight_rpow_le`: matrix-kernel Siegel's lemma
  (multiplicative form, no full-rank assumption).
- `NumberField.exists_ne_zero_mulVec_eq_zero_logHeight_le`: matrix-kernel Siegel's lemma
  (logarithmic form, no full-rank assumption).
-/

public noncomputable section

open scoped BigOperators Matrix nonZeroDivisors
open Module Submodule NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

namespace NumberField

/-- Positive field-dependent constant `√2 * (√|discr K|) ^ (1 / [K : ℚ])` in the
Bombieri–Vaaler Siegel lemma over a number field `K`. -/
def siegelConst (K : Type*) [Field K] [NumberField K] : ℝ :=
  √2 * (√|(NumberField.discr K : ℝ)|) ^ (Module.finrank ℚ K : ℝ)⁻¹

theorem siegelConst_def (K : Type*) [Field K] [NumberField K] :
    siegelConst K =
      √2 * (√|(NumberField.discr K : ℝ)|) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  rfl

theorem one_le_siegelConst (K : Type*) [Field K] [NumberField K] : 1 ≤ siegelConst K := by
  rw [siegelConst_def]
  have hdiscr_ne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdiscr_ne
  have h2 : (1 : ℝ) ≤ √|(NumberField.discr K : ℝ)| := Real.one_le_sqrt.mpr h1
  have h3 : (1 : ℝ) ≤ (√|(NumberField.discr K : ℝ)|) ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
    Real.one_le_rpow h2 (by positivity)
  have h4 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith

theorem siegelConst_pos (K : Type*) [Field K] [NumberField K] : 0 < siegelConst K :=
  lt_of_lt_of_le zero_lt_one (one_le_siegelConst K)

/-! ### Auxiliary lemmas for Bombieri–Vaaler over `K` -/

private theorem exists_le_rpow_inv_of_prod_le {m : ℕ} (hm : 0 < m) {f : Fin m → ℝ}
    {B : ℝ} (hB : 0 < B) (hle : ∏ i, f i ≤ B) : ∃ i, f i ≤ B ^ (m : ℝ)⁻¹ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra! h
  have hprod := Finset.prod_lt_prod_of_nonempty₀
    (fun _ _ ↦ Real.rpow_pos_of_pos hB _) (fun i _ ↦ h i) Finset.univ_nonempty
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.rpow_inv_natCast_pow hB.le hm.ne'] at hprod
  exact hprod.not_ge hle

/-- If `I ≠ ⊥` is a maximal ideal of `𝓞 K` corresponding to `v : FinitePlace K`, there exists
`α ∈ (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹` with `1 < v α`. -/
private theorem exists_mem_inv_prime_one_lt {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) :
    ∃ α : K, α ∈ (v.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ∧
      1 < v α := by
  set 𝔭 : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
  set P : FractionalIdeal (𝓞 K)⁰ K := (𝔭 : FractionalIdeal (𝓞 K)⁰ K)
  have hP0 : P ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr v.maximalIdeal.ne_bot
  have hne : P⁻¹ ≠ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    intro h1
    have hP1 : P = 1 := by
      have hm := mul_inv_cancel₀ hP0
      rwa [h1, mul_one] at hm
    have htop : 𝔭 = ⊤ := by
      have hsub := congrArg
        (fun J : FractionalIdeal (𝓞 K)⁰ K ↦ (J : Submodule (𝓞 K) K)) hP1
      ext a
      simp only [Submodule.mem_top, iff_true]
      have ha : algebraMap (𝓞 K) K a ∈ (P : Submodule (𝓞 K) K) := by
        rw [hsub, FractionalIdeal.coeToSubmodule_one]
        exact Submodule.mem_one.mpr ⟨a, rfl⟩
      rw [FractionalIdeal.coeToSubmodule_coeIdeal] at ha
      obtain ⟨b, hb, hab⟩ := (IsLocalization.mem_coeSubmodule _ _).mp ha
      exact ((IsFractionRing.injective (𝓞 K) K) hab) ▸ hb
    exact v.maximalIdeal.isMaximal.ne_top htop
  have hle1 : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ P⁻¹ := by
    have hPle : P ≤ 1 := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
      exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨a, rfl⟩
    calc (1 : FractionalIdeal (𝓞 K)⁰ K) = P⁻¹ * P := (inv_mul_cancel₀ hP0).symm
      _ ≤ P⁻¹ * 1 := mul_le_mul_right hPle P⁻¹
      _ = P⁻¹ := mul_one _
  have hnotle : ¬(P⁻¹ ≤ (1 : FractionalIdeal (𝓞 K)⁰ K)) :=
    fun h ↦ hne (le_antisymm h hle1)
  obtain ⟨α, hαP, hα1⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  refine ⟨α, hαP, ?_⟩
  by_contra hle
  push Not at hle
  -- Every `r ∈ 𝔭` satisfies `α * r ∈ 𝔭`, so `span {α} * P ≤ P`, forcing `α ∈ 1`.
  have hmul_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ α * P ≤ P := by
    rw [FractionalIdeal.spanSingleton_mul_le_iff]
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    have hmem1 : α * algebraMap (𝓞 K) K r ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have hm : P⁻¹ * P = 1 := inv_mul_cancel₀ hP0
      rw [← hm]
      exact FractionalIdeal.mul_mem_mul hαP hx
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem1
    have hvr : v (algebraMap (𝓞 K) K r) < 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact (FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal r).mpr hr
    have hvt : v (algebraMap (𝓞 K) K t) < 1 := by
      rw [ht, map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg v _) hle).trans_lt hvr
    have ht_mem : t ∈ 𝔭 := by
      rw [← FinitePlace.norm_lt_one_iff_mem K v.maximalIdeal]
      rwa [FinitePlace.norm_embedding_eq]
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht_mem, ht⟩
  have hα_in : α ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hspan_le : FractionalIdeal.spanSingleton (𝓞 K)⁰ α ≤ 1 := by
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ α
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ α * (P * P⁻¹) := by
            rw [mul_inv_cancel₀ hP0, mul_one]
        _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ α * P) * P⁻¹ := (mul_assoc _ _ _).symm
        _ ≤ P * P⁻¹ := mul_le_mul_left hmul_le P⁻¹
        _ = 1 := mul_inv_cancel₀ hP0
    exact hspan_le (FractionalIdeal.mem_spanSingleton_self _ α)
  exact hα1 hα_in

/-- Saturated finite-place Plücker lower bound: if `(b, J)` is a pseudo-basis of the saturated
lattice `V ∩ (𝓞 K)^ι`, then at every finite place `v` with prime `𝔭`,
`∏ i, N(𝔭) ^ m_i ≤ ⨆ s, v (plucker b s)`. -/
private theorem prod_absNorm_pow_multiplicity_le_iSup_plucker
    {K ι : Type*} [Field K] [NumberField K] [Finite ι] [LinearOrder ι]
    {V : Submodule K (ι → K)} {k : ℕ} (b : Basis (Fin k) K V)
    {J : Fin k → Ideal (𝓞 K)} (hJ : ∀ i, J i ≠ ⊥)
    (hΛ : ∀ x : V, (∀ j, (x : ι → K) j ∈ Set.range (algebraMap (𝓞 K) K)) ↔
      ∀ i, b.repr x i ∈ IsLocalization.coeSubmodule K (J i))
    (v : FinitePlace K) :
    ∏ i : Fin k,
      (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity v.maximalIdeal.asIdeal (J i) ≤
      ⨆ s, v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s) := by
  classical
  let _ := Fintype.ofFinite ι
  set 𝔭 : Ideal (𝓞 K) := v.maximalIdeal.asIdeal
  have : 𝔭.IsMaximal := v.maximalIdeal.isMaximal
  -- Choose `a i ∈ J i` achieving the exact `v`-adic norm `N(𝔭) ^ (-m_i)`.
  choose a ha hav using fun i ↦ v.exists_mem_apply_mul_absNorm_pow_eq_one (hJ i)
  -- Each vector `(a i : K) • b i` lies in `V ∩ (𝓞 K)^ι`.
  have hu_int (i : Fin k) (j : ι) :
      ((a i : K) • (b i : ι → K)) j ∈ Set.range (algebraMap (𝓞 K) K) := by
    have hmem : ∀ r, b.repr ((a i : K) • b i) r ∈ IsLocalization.coeSubmodule K (J r) := by
      intro r
      rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact (IsLocalization.mem_coeSubmodule _ _).mpr ⟨a i, ha i, rfl⟩
      · exact zero_mem _
    exact (hΛ ((a i : K) • b i)).mpr hmem j
  choose u hu using hu_int
  -- Reduce `u` modulo `𝔭` into the residue field `𝓞 K ⧸ 𝔭`.
  let π : 𝓞 K →+* 𝓞 K ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
  let ubar : Fin k → ι → 𝓞 K ⧸ 𝔭 := fun i j ↦ π (u i j)
  have hli_ubar : LinearIndependent (𝓞 K ⧸ 𝔭) ubar := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i₀
    by_contra hg0
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (g i)
    have hc0 : c i₀ ∉ 𝔭 := by
      intro hm
      apply hg0
      rw [← hc i₀]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    let y : ι → 𝓞 K := ∑ i, c i • u i
    have hy_mem (j : ι) : y j ∈ 𝔭 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have h1 : π (y j) = (∑ i, g i • ubar i) j := by
        simp [y, ubar, π, map_sum, map_mul, hc]
      rw [h1, hg, Pi.zero_apply]
    obtain ⟨α, hαP, hα_gt⟩ := exists_mem_inv_prime_one_lt v
    -- Show `α • (y : ι → K)` lies in `V ∩ (𝓞 K)^ι`.
    let zV : V := ∑ i, (α * (c i : K) * (a i : K)) • b i
    have hz_val (j : ι) : (zV : ι → K) j = α * algebraMap (𝓞 K) K (y j) := by
      have hy_val :
          algebraMap (𝓞 K) K (y j) = ∑ i, (c i : K) * ((a i : K) * (b i : ι → K) j) := by
        simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu i j, Pi.smul_apply, smul_eq_mul]
      simp only [zV, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hy_val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hz_int (j : ι) : (zV : ι → K) j ∈ Set.range (algebraMap (𝓞 K) K) := by
      rw [hz_val j]
      have hmem1 : α * algebraMap (𝓞 K) K (y j) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        have hm : (𝔭 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
            (𝔭 : FractionalIdeal (𝓞 K)⁰ K) = 1 :=
          inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.maximalIdeal.ne_bot)
        rw [← hm]
        exact FractionalIdeal.mul_mem_mul hαP
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y j, hy_mem j, rfl⟩)
      exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem1
    have hrepr : b.repr zV i₀ ∈ IsLocalization.coeSubmodule K (J i₀) :=
      (hΛ zV).mp hz_int i₀
    have hcoord : b.repr zV i₀ = α * (c i₀ : K) * (a i₀ : K) := by
      have h1 : b.repr zV i₀ = ∑ i, b.repr ((α * (c i : K) * (a i : K)) • b i) i₀ := by
        simp [zV, map_sum]
      rw [h1]
      simp [map_smul, Finsupp.single_apply]
    rw [hcoord] at hrepr
    obtain ⟨t, htJ, ht_eq⟩ := (IsLocalization.mem_coeSubmodule _ _).mp hrepr
    have hvt := v.apply_mul_absNorm_pow_le_one htJ
    have hvc : v (algebraMap (𝓞 K) K (c i₀)) = 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal (c i₀)).mpr hc0
    have hval : v (algebraMap (𝓞 K) K t) *
        (𝔭.absNorm : ℝ) ^ multiplicity 𝔭 (J i₀) = v α := by
      rw [ht_eq, map_mul, map_mul]
      change v α * v (algebraMap (𝓞 K) K (c i₀)) * v (a i₀ : K) *
        (𝔭.absNorm : ℝ) ^ multiplicity 𝔭 (J i₀) = v α
      rw [hvc, mul_one, mul_assoc, hav i₀, mul_one]
    have hle1 : v α ≤ 1 := hval ▸ hvt
    exact hα_gt.not_ge hle1
  -- Some Plücker coordinate of `ubar` is nonzero, so the corresponding Plücker coordinate of `u`
  -- lies outside `𝔭` and has `v`-adic norm `1`.
  have hpl_ne : TauCeti.plucker ubar ≠ 0 := (TauCeti.plucker_ne_zero_iff ubar).mpr hli_ubar
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hpl_ne
  have hpl_notMem : TauCeti.plucker u s ∉ 𝔭 := by
    intro hm
    apply hs
    have hmap : TauCeti.plucker ubar s = π (TauCeti.plucker u s) :=
      TauCeti.plucker_map π u s
    rw [hmap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hv_one : v (algebraMap (𝓞 K) K (TauCeti.plucker u s)) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem K v.maximalIdeal _).mpr hpl_notMem
  have hpl_eq : algebraMap (𝓞 K) K (TauCeti.plucker u s) =
      (∏ i : Fin k, (a i : K)) * TauCeti.plucker (fun i ↦ (b i : ι → K)) s := by
    have h1 : algebraMap (𝓞 K) K (TauCeti.plucker u s) =
        TauCeti.plucker (fun i j ↦ (a i : K) * (b i : ι → K) j) s := by
      rw [← TauCeti.plucker_map (algebraMap (𝓞 K) K) u s]
      congr 1
      ext i j
      rw [hu i j, Pi.smul_apply, smul_eq_mul]
    rw [h1, TauCeti.plucker_apply, TauCeti.plucker_apply]
    exact Matrix.det_mul_column (fun i ↦ (a i : K)) _
  have hv_prod : (∏ i : Fin k, v (a i : K)) *
      v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s) = 1 := by
    rw [← map_prod, ← map_mul, ← hpl_eq, hv_one]
  have hprod_eq : ∏ i : Fin k,
      (𝔭.absNorm : ℝ) ^ multiplicity 𝔭 (J i) =
      v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s) := by
    have hpa : (∏ i : Fin k, v (a i : K)) *
        (∏ i : Fin k, (𝔭.absNorm : ℝ) ^ multiplicity 𝔭 (J i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ hav i
    have hpos : ∏ i : Fin k, v (a i : K) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpa
      exact zero_ne_one hpa
    exact mul_left_cancel₀ hpos (hpa.trans hv_prod.symm)
  rw [hprod_eq]
  exact le_ciSup (f := fun s' ↦ v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s'))
    (Set.finite_range _).bddAbove s

/-- Global product of coefficient-ideal norms bounded by the finite-place Plücker product. -/
private theorem prod_absNorm_le_finprod_plucker
    {K ι : Type*} [Field K] [NumberField K] [Finite ι] [LinearOrder ι]
    {V : Submodule K (ι → K)} {k : ℕ} (b : Basis (Fin k) K V)
    {J : Fin k → Ideal (𝓞 K)} (hJ : ∀ i, J i ≠ ⊥)
    (hΛ : ∀ x : V, (∀ j, (x : ι → K) j ∈ Set.range (algebraMap (𝓞 K) K)) ↔
      ∀ i, b.repr x i ∈ IsLocalization.coeSubmodule K (J i)) :
    ∏ i : Fin k, (Ideal.absNorm (J i) : ℝ) ≤
      ∏ᶠ v : FinitePlace K, ⨆ s, v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s) := by
  have hsupp (i : Fin k) : Function.HasFiniteMulSupport fun v : FinitePlace K ↦
      (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity v.maximalIdeal.asIdeal (J i) :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity (J i) fun I ↦ (Ideal.absNorm I : ℝ)
  have hnorm (i : Fin k) : ∏ᶠ v : FinitePlace K,
      (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity v.maximalIdeal.asIdeal (J i) =
      (Ideal.absNorm (J i) : ℝ) := by
    conv_rhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity (hJ i)]
    rw [map_finprod _ (FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity (J i) (·)),
      Nat.cast_finprod']
    simp
  have hp_ne : TauCeti.plucker (fun i ↦ (b i : ι → K)) ≠ 0 :=
    (TauCeti.plucker_ne_zero_iff _).mpr b.linearIndependent_coe_basis
  have hlhs : ∏ i : Fin k, (Ideal.absNorm (J i) : ℝ) =
      ∏ᶠ v : FinitePlace K, ∏ i : Fin k,
        (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ multiplicity v.maximalIdeal.asIdeal (J i) := by
    simp_rw [← hnorm]
    exact prod_finprod_comm Finset.univ _ fun i _ ↦ hsupp i
  rw [hlhs]
  exact finprod_le_finprod₀ (.prod hsupp _)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    (FinitePlace.hasFiniteMulSupport_iSup hp_ne)
    (fun v ↦ prod_absNorm_pow_multiplicity_le_iSup_plucker b hJ hΛ v)

/-- Absolute value of the change-of-basis determinant from `stdBasis K` to a reindexed
`fractionalIdealLatticeBasis K U`. -/
private theorem abs_det_stdBasis_fractionalIdeal {K : Type*} [Field K] [NumberField K]
    [Fintype (index K)] [DecidableEq (index K)]
    (U : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (e : index K ≃ Module.Free.ChooseBasisIndex ℤ U) :
    |(stdBasis K).det ((fractionalIdealLatticeBasis K U).reindex e.symm)| =
      (FractionalIdeal.absNorm U.1 : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K *
        √|(NumberField.discr K : ℝ)| := by
  classical
  have h1 : MeasureTheory.volume
      (ZSpan.fundamentalDomain ((fractionalIdealLatticeBasis K U).reindex e.symm)) =
      ENNReal.ofReal |(stdBasis K).det ((fractionalIdealLatticeBasis K U).reindex e.symm)| := by
    rw [ZSpan.measure_fundamentalDomain _ _ (stdBasis K), volume_fundamentalDomain_stdBasis K,
      mul_one]
  have h2 : MeasureTheory.volume
      (ZSpan.fundamentalDomain ((fractionalIdealLatticeBasis K U).reindex e.symm)) =
      ENNReal.ofReal (FractionalIdeal.absNorm U.1) *
        ((2 : ENNReal)⁻¹ ^ nrComplexPlaces K * NNReal.sqrt ‖NumberField.discr K‖₊) := by
    rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis]
  have heq := congrArg ENNReal.toReal (h1.symm.trans h2)
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg U.1)),
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal,
    Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs, ← mul_assoc] at heq
  exact heq

/-- Realification determinant of `A * Aᴴ` for a `k × ι` complex matrix equals the square of the
sum of squared moduli of its Plücker coordinates. -/
private theorem det_realify_mul_conjTranspose_eq_sq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k : ℕ} (A : Matrix (Fin k) ι ℂ) :
    (A * Aᴴ).realify.det = (∑ s, ‖TauCeti.plucker (fun i j ↦ A i j) s‖ ^ 2) ^ 2 := by
  have hdet :
      (A * Aᴴ).det = ((∑ s, ‖TauCeti.plucker (fun i j ↦ A i j) s‖ ^ 2 : ℝ) : ℂ) := by
    change (Matrix.of (fun i j ↦ A i j) * (Matrix.of (fun i j ↦ A i j))ᴴ).det = _
    rw [TauCeti.det_mul_conjTranspose_eq_sum_plucker_mul_star]
    push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.det_realify, hdet, RCLike.normSq_apply, RCLike.re_to_complex, RCLike.im_to_complex,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, sq]

/-- Coordinatewise mixed embedding into `EuclideanSpace ℝ (index K × ι)`. -/
private def mixedEuclidean {K ι : Type*} [Field K] [NumberField K]
    (x : ι → K) : EuclideanSpace ℝ (index K × ι) :=
  WithLp.toLp 2 fun q ↦ (stdBasis K).repr (mixedEmbedding K (x q.2)) q.1

/-- `mixedEuclidean` preserves finite `ℤ`-linear combinations. -/
private theorem mixedEuclidean_sum_intCast {K ι α : Type*} [Field K] [NumberField K]
    [Fintype α] (c : α → ℤ) (v : α → ι → K) :
    mixedEuclidean (∑ p : α, (c p : K) • v p) =
      ∑ p : α, (c p : ℝ) • mixedEuclidean (v p) := by
  ext ⟨r, j⟩
  change (stdBasis K).repr (mixedEmbedding K ((∑ p, (c p : K) • v p) j)) r =
    (∑ p, (c p : ℝ) • mixedEuclidean (v p)).ofLp (r, j)
  have h1 : (∑ p, (c p : K) • v p) j = ∑ p, c p • v p j := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
  rw [h1, map_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  change (Finsupp.applyAddHom r)
      (∑ x, (stdBasis K).repr (mixedEmbedding K (c x • v x j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.applyAddHom_apply, map_zsmul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
  rfl

/-- For a real infinite place `w`, the `Sum.inl w` coordinate of `mixedEmbedding K x` equals the
real part of `w.embedding x` and its absolute value is `w x`. -/
private theorem mixedEmbedding_real_eq {K : Type*} [Field K] [NumberField K]
    (w : {w : InfinitePlace K // IsReal w}) (x : K) :
    ((stdBasis K).repr (mixedEmbedding K x) (Sum.inl w) : ℂ) = w.1.embedding x := by
  rw [stdBasis_apply_isReal, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]

/-- A nonzero integral vector in `K^ι` whose mixed Euclidean sup norm is at most `R` has
relative multiplicative height at most `(√2 * R) ^ [K : ℚ]`. -/
private theorem mulHeight_le_of_mixedEuclidean_norm_le {K ι : Type*} [Field K] [NumberField K]
    [Fintype (index K)] [Fintype ι] {x : ι → K} (hx : x ≠ 0)
    (hxint : ∀ j, IsIntegral ℤ (x j))
    {R : ℝ} (hR : 0 ≤ R) (hle : ‖WithLp.ofLp (mixedEuclidean x)‖ ≤ R) :
    Height.mulHeight x ≤ (√2 * R) ^ Module.finrank ℚ K := by
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ j, v (x j) ≤ 1 := by
    let y : ι → 𝓞 K := fun j ↦ ⟨x j, hxint j⟩
    exact NumberField.finprod_iSup_finitePlace_le_one y
  have hcoord (r : index K) (j : ι) :
      |(stdBasis K).repr (mixedEmbedding K (x j)) r| ≤ R := by
    have h := norm_le_pi_norm (WithLp.ofLp (mixedEuclidean x)) (r, j)
    simpa [mixedEuclidean, Real.norm_eq_abs] using h.trans hle
  have hinf (w : InfinitePlace K) (j : ι) : w (x j) ≤ √2 * R := by
    by_cases hw : w.IsReal
    · have h1 : w (x j) = |(stdBasis K).repr (mixedEmbedding K (x j)) (Sum.inl ⟨w, hw⟩)| := by
        rw [← InfinitePlace.norm_embedding_eq, ← mixedEmbedding_real_eq ⟨w, hw⟩,
          Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      have hsqrt : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith [hcoord (Sum.inl ⟨w, hw⟩) j]
    · have hwc : w.IsComplex := not_isReal_iff_isComplex.mp hw
      rw [← InfinitePlace.norm_embedding_eq]
      have hre : |(w.embedding (x j)).re| ≤ R := by
        simpa [stdBasis_apply_isComplex_fst, mixedEmbedding_apply_isComplex] using
          hcoord (Sum.inr (⟨w, hwc⟩, 0)) j
      have him : |(w.embedding (x j)).im| ≤ R := by
        simpa [stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex] using
          hcoord (Sum.inr (⟨w, hwc⟩, 1)) j
      exact (Complex.norm_le_sqrt_two_mul_max (w.embedding (x j))).trans
        (mul_le_mul_of_nonneg_left (max_le hre him) (Real.sqrt_nonneg 2))
  have hsup (w : InfinitePlace K) : ⨆ j, w (x j) ≤ √2 * R := by
    have : Nonempty ι := by
      obtain ⟨j, _⟩ := Function.ne_iff.mp hx
      exact ⟨j⟩
    exact ciSup_le (hinf w)
  rw [NumberField.mulHeight_eq hx]
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun w _ ↦
    pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w _) _) hfin).trans ?_
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀
    (fun w _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass w _) _)
    (fun w _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass w _) (hsup w) _)

/-! ### Determinant of the Mixed-Embedding Basis Matrix -/

/-- Block-diagonal real matrix representing multiplication by basis vectors `b : Fin k → ι → K`
in the `stdBasis K` coordinates of `mixedSpace K`. -/
private def mixedBasisMatrix {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)] {k : ℕ} (b : Fin k → ι → K) :
    Matrix (index K × Fin k) (index K × ι) ℝ :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | Sum.inl w, Sum.inl w' =>
        if w = w' then (stdBasis K).repr (mixedEmbedding K (b p.2 q.2)) (Sum.inl w) else 0
    | Sum.inr (w, j₁), Sum.inr (w', j₂) =>
        if w = w' then
          match j₁, j₂ with
          | 0, 0 => (w.1.embedding (b p.2 q.2)).re
          | 0, 1 => (w.1.embedding (b p.2 q.2)).im
          | 1, 0 => -(w.1.embedding (b p.2 q.2)).im
          | 1, 1 => (w.1.embedding (b p.2 q.2)).re
        else 0
    | _, _ => 0

/-- Left-multiplying `mixedBasisMatrix b` by the block-diagonal coordinate matrix of `ω` yields
the mixed Euclidean embeddings of `ω p.2 p.1 • b p.2`. -/
private theorem mul_mixedBasisMatrix_eq_mixedEuclidean {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)]
    [DecidablePred (IsReal : InfinitePlace K → Prop)]
    [Fintype {w : InfinitePlace K // IsComplex w}] {k : ℕ}
    (Mblock : Fin k → Matrix (index K) (index K) ℝ) (ω : Fin k → index K → K)
    (b : Fin k → ι → K)
    (hMblock : ∀ i r s, Mblock i r s = (stdBasis K).repr (mixedEmbedding K (ω i r)) s)
    (p : index K × Fin k) (q : index K × ι) :
    (Matrix.blockDiagonal Mblock * mixedBasisMatrix b) p q =
      mixedEuclidean (ω p.2 p.1 • b p.2) q := by
  rcases p with ⟨r, i⟩
  rcases q with ⟨s, j⟩
  rw [Matrix.mul_apply]
  have hsum : ∑ x : index K × Fin k,
      Matrix.blockDiagonal Mblock (r, i) x * mixedBasisMatrix b x (s, j) =
      ∑ r' : index K, Mblock i r r' * mixedBasisMatrix b (r', i) (s, j) := by
    rw [Fintype.sum_prod_type_right]
    have hsingle : ∀ i' : Fin k,
        (∑ r' : index K, Matrix.blockDiagonal Mblock (r, i) (r', i') *
          mixedBasisMatrix b (r', i') (s, j)) =
        if i = i' then ∑ r' : index K, Mblock i r r' * mixedBasisMatrix b (r', i) (s, j)
        else 0 := by
      intro i'
      split_ifs with h
      · subst h
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        simp [Matrix.blockDiagonal_apply]
      · refine Finset.sum_eq_zero fun r' _ ↦ ?_
        simp [Matrix.blockDiagonal_apply, h]
    simp_rw [hsingle]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  cases s with
  | inl w =>
    have hterm (r' : index K) :
        Mblock i r r' * mixedBasisMatrix b (r', i) (Sum.inl w, j) =
          if r' = Sum.inl w then
            Mblock i r (Sum.inl w) * (stdBasis K).repr (mixedEmbedding K (b i j)) (Sum.inl w)
          else 0 := by
      cases r' with
      | inl w' =>
        by_cases hw : w' = w
        · subst hw; simp [mixedBasisMatrix]
        · simp [mixedBasisMatrix, hw]
      | inr _ => simp [mixedBasisMatrix]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hMblock]
    change (stdBasis K).repr (mixedEmbedding K (ω i r)) (Sum.inl w) *
        (stdBasis K).repr (mixedEmbedding K (b i j)) (Sum.inl w) =
      (stdBasis K).repr (mixedEmbedding K (ω i r * b i j)) (Sum.inl w)
    simp [stdBasis_apply_isReal, map_mul]
  | inr wj =>
    rcases wj with ⟨w, t⟩
    have hsplit : ∑ r' : index K, Mblock i r r' * mixedBasisMatrix b (r', i) (Sum.inr (w, t), j) =
        Mblock i r (Sum.inr (w, 0)) * mixedBasisMatrix b (Sum.inr (w, 0), i) (Sum.inr (w, t), j) +
        Mblock i r (Sum.inr (w, 1)) *
          mixedBasisMatrix b (Sum.inr (w, 1), i) (Sum.inr (w, t), j) := by
      rw [Fintype.sum_sum_type]
      have hzero : ∑ w' : {w : InfinitePlace K // IsReal w},
          Mblock i r (Sum.inl w') * mixedBasisMatrix b (Sum.inl w', i) (Sum.inr (w, t), j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [mixedBasisMatrix]
      rw [hzero, zero_add, Fintype.sum_prod_type]
      have hsingle (w' : {w : InfinitePlace K // IsComplex w}) :
          (∑ t' : Fin 2, Mblock i r (Sum.inr (w', t')) *
            mixedBasisMatrix b (Sum.inr (w', t'), i) (Sum.inr (w, t), j)) =
          if w' = w then
            Mblock i r (Sum.inr (w, 0)) *
              mixedBasisMatrix b (Sum.inr (w, 0), i) (Sum.inr (w, t), j) +
            Mblock i r (Sum.inr (w, 1)) *
              mixedBasisMatrix b (Sum.inr (w, 1), i) (Sum.inr (w, t), j)
          else 0 := by
        split_ifs with h
        · subst h; rw [Fin.sum_univ_two]
        · refine Finset.sum_eq_zero fun t' _ ↦ ?_
          simp [mixedBasisMatrix, h]
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, hMblock, hMblock]
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl
    · change (stdBasis K).repr (mixedEmbedding K (ω i r)) (Sum.inr (w, 0)) *
          mixedBasisMatrix b (Sum.inr (w, 0), i) (Sum.inr (w, 0), j) +
        (stdBasis K).repr (mixedEmbedding K (ω i r)) (Sum.inr (w, 1)) *
          mixedBasisMatrix b (Sum.inr (w, 1), i) (Sum.inr (w, 0), j) =
        (stdBasis K).repr (mixedEmbedding K (ω i r * b i j)) (Sum.inr (w, 0))
      simp only [mixedBasisMatrix, Matrix.of_apply, ↓reduceIte, stdBasis_apply_isComplex_fst,
        stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex]
      rw [map_mul, Complex.mul_re]
      ring
    · change (stdBasis K).repr (mixedEmbedding K (ω i r)) (Sum.inr (w, 0)) *
          mixedBasisMatrix b (Sum.inr (w, 0), i) (Sum.inr (w, 1), j) +
        (stdBasis K).repr (mixedEmbedding K (ω i r)) (Sum.inr (w, 1)) *
          mixedBasisMatrix b (Sum.inr (w, 1), i) (Sum.inr (w, 1), j) =
        (stdBasis K).repr (mixedEmbedding K (ω i r * b i j)) (Sum.inr (w, 1))
      simp only [mixedBasisMatrix, Matrix.of_apply, ↓reduceIte, stdBasis_apply_isComplex_fst,
        stdBasis_apply_isComplex_snd, mixedEmbedding_apply_isComplex]
      rw [map_mul, Complex.mul_im]

/-- Determinant of `B * Bᵀ` for `B = mixedBasisMatrix b` equals the product over infinite places
of the Euclidean Plücker norms raised to the place multiplicities. -/
private theorem det_mixedBasisMatrix_mul_transpose {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq (InfinitePlace K)]
    [DecidablePred (IsReal : InfinitePlace K → Prop)]
    [Fintype {w : InfinitePlace K // IsComplex w}]
    [Fintype ι] [LinearOrder ι] {k : ℕ}
    (b : Fin k → ι → K) :
    (mixedBasisMatrix b * (mixedBasisMatrix b)ᵀ).det =
      ∏ w : InfinitePlace K,
        (∑ s, ‖w.embedding (TauCeti.plucker b s)‖ ^ 2) ^ w.mult := by
  let B := mixedBasisMatrix b
  let eIdx : (Fin k × {w : InfinitePlace K // IsReal w}) ⊕
      ((Fin k ⊕ Fin k) × {w : InfinitePlace K // IsComplex w}) ≃ index K × Fin k :=
    { toFun := fun
        | Sum.inl (i, w) => (Sum.inl w, i)
        | Sum.inr (Sum.inl i, w) => (Sum.inr (w, 0), i)
        | Sum.inr (Sum.inr i, w) => (Sum.inr (w, 1), i)
      invFun := fun
        | (Sum.inl w, i) => Sum.inl (i, w)
        | (Sum.inr (w, t), i) =>
            if t = 0 then Sum.inr (Sum.inl i, w) else Sum.inr (Sum.inr i, w)
      left_inv := by
        rintro (⟨i, w⟩ | ⟨i | i, w⟩) <;> simp
      right_inv := by
        rintro ⟨w | ⟨w, t⟩, i⟩
        · simp
        · fin_cases t <;> simp }
  let Rblock (w : {w : InfinitePlace K // IsReal w}) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.gram ℝ fun i ↦ WithLp.toLp 2 fun j ↦
      (stdBasis K).repr (mixedEmbedding K (b i j)) (Sum.inl w)
  let Cmat (w : {w : InfinitePlace K // IsComplex w}) : Matrix (Fin k) ι ℂ :=
    Matrix.of fun i j ↦ starRingEnd ℂ (w.1.embedding (b i j))
  let Cblock (w : {w : InfinitePlace K // IsComplex w}) :
      Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    (Cmat w * (Cmat w)ᴴ).realify
  have hBBt_reindex : (B * Bᵀ).submatrix eIdx eIdx =
      Matrix.fromBlocks (Matrix.blockDiagonal Rblock) 0 0 (Matrix.blockDiagonal Cblock) := by
    ext x y
    rcases x with ⟨i₁, w₁⟩ | ⟨i₁ | i₁, w₁⟩ <;>
      rcases y with ⟨i₂, w₂⟩ | ⟨i₂ | i₂, w₂⟩
    · -- Real × Real
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hzero : ∑ x : {w : InfinitePlace K // IsComplex w} × Fin 2,
          ∑ j : ι, B (Sum.inl w₁, i₁) (Sum.inr x, j) *
            B (Sum.inl w₂, i₂) (Sum.inr x, j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix]
      rw [hzero, add_zero]
      by_cases hw : w₁ = w₂
      · subst hw
        have hsingle (w' : {w : InfinitePlace K // IsReal w}) :
            (∑ j : ι, B (Sum.inl w₁, i₁) (Sum.inl w', j) *
              B (Sum.inl w₁, i₂) (Sum.inl w', j)) =
            if w₁ = w' then
              ∑ j : ι, (stdBasis K).repr (mixedEmbedding K (b i₁ j)) (Sum.inl w₁) *
                (stdBasis K).repr (mixedEmbedding K (b i₂ j)) (Sum.inl w₁)
            else 0 := by
          split_ifs with h
          · subst h; simp [B, mixedBasisMatrix]
          · exact Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix, h]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Rblock,
          Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : w₁ = w'
        · subst h1; simp [B, mixedBasisMatrix, Ne.symm hw]
        · simp [B, mixedBasisMatrix, h1]
    · -- Real × Complex(0)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases q with ⟨w' | ⟨w', t'⟩, j⟩ <;> simp [B, mixedBasisMatrix]
    · -- Real × Complex(1)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases q with ⟨w' | ⟨w', t'⟩, j⟩ <;> simp [B, mixedBasisMatrix]
    · -- Complex(0) × Real
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases q with ⟨w' | ⟨w', t'⟩, j⟩ <;> simp [B, mixedBasisMatrix]
    · -- Complex(0) × Complex(0)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
        Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hzero : ∑ w' : {w : InfinitePlace K // IsReal w},
          ∑ j : ι, B (Sum.inr (w₁, 0), i₁) (Sum.inl w', j) *
            B (Sum.inr (w₂, 0), i₂) (Sum.inl w', j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix]
      rw [hzero, zero_add, Fintype.sum_prod_type]
      by_cases hw : w₁ = w₂
      · subst hw
        have hsingle (w' : {w : InfinitePlace K // IsComplex w}) :
            (∑ t : Fin 2, ∑ j : ι, B (Sum.inr (w₁, 0), i₁) (Sum.inr (w', t), j) *
              B (Sum.inr (w₁, 0), i₂) (Sum.inr (w', t), j)) =
            if w₁ = w' then
              ∑ j : ι,
                ((w₁.1.embedding (b i₁ j)).re * (w₁.1.embedding (b i₂ j)).re +
                 (w₁.1.embedding (b i₁ j)).im * (w₁.1.embedding (b i₂ j)).im)
            else 0 := by
          split_ifs with h
          · subst h
            rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
            simp [B, mixedBasisMatrix]
          · exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              fin_cases t <;> simp [B, mixedBasisMatrix, h]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Cblock,
          Matrix.realify_apply_inl_inl, RCLike.re_to_complex, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Cmat, Matrix.of_apply, map_sum, Complex.mul_re]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun t _ ↦
          Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : w₁ = w'
        · subst h1; fin_cases t <;> simp [B, mixedBasisMatrix, Ne.symm hw]
        · fin_cases t <;> simp [B, mixedBasisMatrix, h1]
    · -- Complex(0) × Complex(1)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
        Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hzero : ∑ w' : {w : InfinitePlace K // IsReal w},
          ∑ j : ι, B (Sum.inr (w₁, 0), i₁) (Sum.inl w', j) *
            B (Sum.inr (w₂, 1), i₂) (Sum.inl w', j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix]
      rw [hzero, zero_add, Fintype.sum_prod_type]
      by_cases hw : w₁ = w₂
      · subst hw
        have hsingle (w' : {w : InfinitePlace K // IsComplex w}) :
            (∑ t : Fin 2, ∑ j : ι, B (Sum.inr (w₁, 0), i₁) (Sum.inr (w', t), j) *
              B (Sum.inr (w₁, 1), i₂) (Sum.inr (w', t), j)) =
            if w₁ = w' then
              ∑ j : ι,
                ((w₁.1.embedding (b i₁ j)).re * (-(w₁.1.embedding (b i₂ j)).im) +
                 (w₁.1.embedding (b i₁ j)).im * (w₁.1.embedding (b i₂ j)).re)
            else 0 := by
          split_ifs with h
          · subst h
            rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
            simp [B, mixedBasisMatrix]
          · exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              fin_cases t <;> simp [B, mixedBasisMatrix, h]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Cblock,
          Matrix.realify_apply_inl_inr, RCLike.im_to_complex, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Cmat, Matrix.of_apply, map_sum, Complex.mul_im,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, starRingEnd_self_apply, Complex.conj_re, Complex.conj_im]
        ring
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun t _ ↦
          Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : w₁ = w'
        · subst h1; fin_cases t <;> simp [B, mixedBasisMatrix, Ne.symm hw]
        · fin_cases t <;> simp [B, mixedBasisMatrix, h1]
    · -- Complex(1) × Real
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rcases q with ⟨w' | ⟨w', t'⟩, j⟩ <;> simp [B, mixedBasisMatrix]
    · -- Complex(1) × Complex(0)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
        Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hzero : ∑ w' : {w : InfinitePlace K // IsReal w},
          ∑ j : ι, B (Sum.inr (w₁, 1), i₁) (Sum.inl w', j) *
            B (Sum.inr (w₂, 0), i₂) (Sum.inl w', j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix]
      rw [hzero, zero_add, Fintype.sum_prod_type]
      by_cases hw : w₁ = w₂
      · subst hw
        have hsingle (w' : {w : InfinitePlace K // IsComplex w}) :
            (∑ t : Fin 2, ∑ j : ι, B (Sum.inr (w₁, 1), i₁) (Sum.inr (w', t), j) *
              B (Sum.inr (w₁, 0), i₂) (Sum.inr (w', t), j)) =
            if w₁ = w' then
              ∑ j : ι,
                ((-(w₁.1.embedding (b i₁ j)).im) * (w₁.1.embedding (b i₂ j)).re +
                 (w₁.1.embedding (b i₁ j)).re * (w₁.1.embedding (b i₂ j)).im)
            else 0 := by
          split_ifs with h
          · subst h
            rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
            simp [B, mixedBasisMatrix]
          · exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              fin_cases t <;> simp [B, mixedBasisMatrix, h]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Cblock,
          Matrix.realify_apply_inr_inl, RCLike.im_to_complex, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Cmat, Matrix.of_apply, map_sum, Complex.mul_im]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, starRingEnd_self_apply, Complex.conj_re, Complex.conj_im]
        ring
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun t _ ↦
          Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : w₁ = w'
        · subst h1; fin_cases t <;> simp [B, mixedBasisMatrix, Ne.symm hw]
        · fin_cases t <;> simp [B, mixedBasisMatrix, h1]
    · -- Complex(1) × Complex(1)
      simp only [Matrix.submatrix_apply, eIdx, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂,
        Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hzero : ∑ w' : {w : InfinitePlace K // IsReal w},
          ∑ j : ι, B (Sum.inr (w₁, 1), i₁) (Sum.inl w', j) *
            B (Sum.inr (w₂, 1), i₂) (Sum.inl w', j) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [B, mixedBasisMatrix]
      rw [hzero, zero_add, Fintype.sum_prod_type]
      by_cases hw : w₁ = w₂
      · subst hw
        have hsingle (w' : {w : InfinitePlace K // IsComplex w}) :
            (∑ t : Fin 2, ∑ j : ι, B (Sum.inr (w₁, 1), i₁) (Sum.inr (w', t), j) *
              B (Sum.inr (w₁, 1), i₂) (Sum.inr (w', t), j)) =
            if w₁ = w' then
              ∑ j : ι,
                ((-(w₁.1.embedding (b i₁ j)).im) * (-(w₁.1.embedding (b i₂ j)).im) +
                 (w₁.1.embedding (b i₁ j)).re * (w₁.1.embedding (b i₂ j)).re)
            else 0 := by
          split_ifs with h
          · subst h
            rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
            simp [B, mixedBasisMatrix]
          · exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
              fin_cases t <;> simp [B, mixedBasisMatrix, h]
        simp_rw [hsingle]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Cblock,
          Matrix.realify_apply_inr_inr, RCLike.re_to_complex, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Cmat, Matrix.of_apply, map_sum, Complex.mul_re]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.star_def, starRingEnd_self_apply, Complex.conj_re, Complex.conj_im]
        ring
      · simp only [hw, ↓reduceIte]
        refine Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun t _ ↦
          Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases h1 : w₁ = w'
        · subst h1; fin_cases t <;> simp [B, mixedBasisMatrix, Ne.symm hw]
        · fin_cases t <;> simp [B, mixedBasisMatrix, h1]
  have hdet_R (w : {w : InfinitePlace K // IsReal w}) :
      (Rblock w).det = ∑ s, ‖w.1.embedding (TauCeti.plucker b s)‖ ^ 2 := by
    have h1 := TauCeti.sum_norm_plucker_sq_eq_re_det_gram (𝕜 := ℝ)
      (fun i j ↦ (stdBasis K).repr (mixedEmbedding K (b i j)) (Sum.inl w))
    rw [RCLike.re_to_real] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmap : ((TauCeti.plucker (fun i j ↦
        (stdBasis K).repr (mixedEmbedding K (b i j)) (Sum.inl w)) s : ℝ) : ℂ) =
        w.1.embedding (TauCeti.plucker b s) := by
      change Complex.ofRealHom (TauCeti.plucker _ s) = w.1.embedding (TauCeti.plucker b s)
      rw [← TauCeti.plucker_map Complex.ofRealHom, ← TauCeti.plucker_map w.1.embedding]
      congr 1
      ext i j
      exact mixedEmbedding_real_eq w (b i j)
    rw [← hmap, Complex.norm_real]
  have hdet_C (w : {w : InfinitePlace K // IsComplex w}) :
      (Cblock w).det = (∑ s, ‖w.1.embedding (TauCeti.plucker b s)‖ ^ 2) ^ 2 := by
    rw [det_realify_mul_conjTranspose_eq_sq]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmap : TauCeti.plucker (fun i j ↦ Cmat w i j) s =
        starRingEnd ℂ (w.1.embedding (TauCeti.plucker b s)) := by
      have h1 : (fun i j ↦ Cmat w i j) =
          fun i j ↦ ((starRingEnd ℂ).comp w.1.embedding) (b i j) := rfl
      rw [h1, TauCeti.plucker_map ((starRingEnd ℂ).comp w.1.embedding)]
      rfl
    rw [hmap, RCLike.norm_conj]
  have h1 : (B * Bᵀ).det = ((B * Bᵀ).submatrix eIdx eIdx).det :=
    (Matrix.det_submatrix_equiv_self eIdx (B * Bᵀ)).symm
  rw [h1, hBBt_reindex, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal,
    Matrix.det_blockDiagonal]
  have hR_prod : (∏ w : {w : InfinitePlace K // IsReal w}, (Rblock w).det) =
      ∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ w.IsReal),
        (∑ s, ‖w.embedding (TauCeti.plucker b s)‖ ^ 2) ^ w.mult := by
    refine Finset.prod_bij (fun w _ ↦ w.1) (fun w _ ↦ by simp [w.2])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
      fun w _ ↦ ?_
    rw [hdet_R w, InfinitePlace.mult]
    split_ifs with h
    · rw [pow_one]
    · exact absurd w.2 h
  have hC_prod : (∏ w : {w : InfinitePlace K // IsComplex w}, (Cblock w).det) =
      ∏ w ∈ Finset.univ.filter (fun w : InfinitePlace K ↦ ¬ w.IsReal),
        (∑ s, ‖w.embedding (TauCeti.plucker b s)‖ ^ 2) ^ w.mult := by
    refine Finset.prod_bij (fun w _ ↦ w.1)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_isReal_iff_isComplex.mpr w.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, not_isReal_iff_isComplex.mp (Finset.mem_filter.mp hw).2⟩,
        Finset.mem_univ _, rfl⟩)
      fun w _ ↦ ?_
    rw [hdet_C w, InfinitePlace.mult]
    split_ifs with h
    · exact absurd h (not_isReal_iff_isComplex.mpr w.2)
    · rfl
  rw [hR_prod, hC_prod, Finset.prod_filter_mul_prod_filter_not]

/-- Elementary real-power rearrangement: if `0 < cov ≤ D ^ k * H ^ d` with `d, k > 0`, then
`cov ^ (1 / (d * k)) ≤ D ^ (1 / d) * H ^ (1 / k)`. -/
private theorem rpow_mul_inv_le_of_le {cov D H : ℝ} {d k : ℕ}
    (hcov : 0 < cov) (hD : 0 ≤ D) (hH : 0 ≤ H) (hd : 0 < d) (hk : 0 < k)
    (hle : cov ≤ D ^ k * H ^ d) :
    cov ^ (((d * k : ℕ) : ℝ)⁻¹) ≤ D ^ (d : ℝ)⁻¹ * H ^ (k : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hmul : ((d * k : ℕ) : ℝ)⁻¹ = ((d : ℝ) * (k : ℝ))⁻¹ := by rw [Nat.cast_mul]
  rw [hmul]
  calc cov ^ (((d : ℝ) * (k : ℝ))⁻¹)
      ≤ (D ^ k * H ^ d) ^ (((d : ℝ) * (k : ℝ))⁻¹) :=
        Real.rpow_le_rpow hcov.le hle (by positivity)
    _ = (D ^ k) ^ (((d : ℝ) * (k : ℝ))⁻¹) * (H ^ d) ^ (((d : ℝ) * (k : ℝ))⁻¹) :=
        Real.mul_rpow (pow_nonneg hD k) (pow_nonneg hH d)
    _ = D ^ (d : ℝ)⁻¹ * H ^ (k : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast D k, ← Real.rpow_mul hD,
          ← Real.rpow_natCast H d, ← Real.rpow_mul hH]
        congr 1
        · congr 1; field_simp
        · congr 1; field_simp

/-! ### Bombieri–Vaaler Siegel's Lemma for a Subspace -/

/-- **Bombieri–Vaaler Siegel's lemma for a subspace over an arbitrary number field `K`.**
Every nonzero subspace `V ≤ K^ι` of dimension `k` contains a nonzero integral vector `x ∈ V`
with `H(x) ≤ siegelConst K * H_2(V) ^ (1 / k)`, where `H(x) = Height.mulHeight x ^ [K : ℚ]⁻¹`
is the absolute projective sup height and `H_2(V) = V.subspaceHeight` is the absolute Euclidean
Arakelov height of `V`. -/
theorem exists_ne_zero_mem_mulHeight_rpow_le_subspaceHeight
    {K ι : Type*} [Field K] [NumberField K] [Finite ι] [LinearOrder ι]
    {V : Submodule K (ι → K)} (hV : V ≠ ⊥) :
    ∃ x ∈ V, x ≠ 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
        siegelConst K * V.subspaceHeight ^ (Module.finrank K V : ℝ)⁻¹ := by
  classical
  let _ := Fintype.ofFinite ι
  set d := Module.finrank ℚ K
  set k := Module.finrank K V
  have hd : 0 < d := Module.finrank_pos
  have hk : 0 < k := by
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
    exact Module.finrank_pos
  -- Step 1: Saturated `𝓞 K`-lattice `Λ_V = V ∩ (𝓞 K)^ι` inside `V`.
  let eO : (ι → 𝓞 K) →ₗ[𝓞 K] (ι → K) :=
    LinearMap.piMap fun _ ↦ Algebra.linearMap (𝓞 K) K
  let Λ : Submodule (𝓞 K) (ι → K) := (V.restrictScalars (𝓞 K)) ⊓ LinearMap.range eO
  let ΛV : Submodule (𝓞 K) V := Λ.comap (V.subtype.restrictScalars (𝓞 K))
  have hmem_ΛV (x : V) :
      x ∈ ΛV ↔ ∀ j, (x : ι → K) j ∈ Set.range (algebraMap (𝓞 K) K) := by
    constructor
    · intro hx j
      obtain ⟨y, hy⟩ := hx.2
      exact ⟨y j, congrFun hy j⟩
    · intro hx
      refine ⟨x.2, ?_⟩
      choose y hy using hx
      exact ⟨y, funext hy⟩
  have hΛV_fg : ΛV.FG := by
    have heO_fg : (LinearMap.range eO).FG := by
      rw [LinearMap.range_eq_map]
      exact (Module.Finite.fg_top (R := 𝓞 K) (M := ι → 𝓞 K)).map eO
    have : IsNoetherian (𝓞 K) (LinearMap.range eO) := isNoetherian_of_fg_of_noetherian _ heO_fg
    have hΛ_fg : Λ.FG := Submodule.FG.of_le_of_isNoetherian inf_le_right
    obtain ⟨s, hs⟩ := hΛ_fg
    have hsubV : ∀ z ∈ s, z ∈ V := fun z hz ↦ (hs ▸ Submodule.subset_span hz).1
    let s' : Finset V := s.attach.image fun z ↦ ⟨z.1, hsubV z.1 z.2⟩
    refine ⟨s', le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
      change (z.1 : ι → K) ∈ Λ
      rw [← hs]
      exact Submodule.subset_span z.2
    · have hgen : ∀ z ∈ Submodule.span (𝓞 K) (s : Set (ι → K)),
          ∃ w : V, (w : ι → K) = z ∧ w ∈ Submodule.span (𝓞 K) (s' : Set V) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          exact ⟨⟨z, hsubV z hz⟩, rfl, Submodule.subset_span
            (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)⟩
        | zero => exact ⟨0, rfl, zero_mem _⟩
        | add _ _ _ _ ih₁ ih₂ =>
          obtain ⟨w₁, rfl, hw₁⟩ := ih₁
          obtain ⟨w₂, rfl, hw₂⟩ := ih₂
          exact ⟨w₁ + w₂, rfl, add_mem hw₁ hw₂⟩
        | smul r _ _ ih =>
          obtain ⟨w, rfl, hw⟩ := ih
          exact ⟨r • w, rfl, Submodule.smul_mem _ r hw⟩
      intro w hw
      obtain ⟨w', hw'eq, hw'mem⟩ := hgen (w : ι → K) (hs.symm ▸ hw)
      have : w' = w := Subtype.ext hw'eq
      exact this ▸ hw'mem
  have hΛV_span : Submodule.span K (ΛV : Set V) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨m, hm0, hm⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image (x : ι → K))
    have hmx : (m : K) • x ∈ ΛV := by
      rw [hmem_ΛV]
      intro j
      have hint : IsIntegral ℤ ((m : K) * (x : ι → K) j) := by
        simpa [zsmul_eq_mul] using hm _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact ⟨⟨(m : K) * (x : ι → K) j, hint⟩, rfl⟩
    have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hxeq : x = (m : K)⁻¹ • ((m : K) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hmK, one_smul]
    rw [hxeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmx)
  -- Step 2: Pseudo-basis `(b, J)` of `ΛV`.
  obtain ⟨b, J, hJ, hΛ_pb⟩ :=
    Submodule.exists_pseudoBasis (R := 𝓞 K) (K := K) (ι := Fin k) ΛV hΛV_fg hΛV_span
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  have hΛ_iff (x : V) :
      (∀ j, (x : ι → K) j ∈ Set.range (algebraMap (𝓞 K) K)) ↔
        ∀ i, b.repr x i ∈ IsLocalization.coeSubmodule K (J i) :=
    (hmem_ΛV x).symm.trans (hΛ_pb x)
  -- Step 3: Build the `ℤ`-basis `e` of `mixedEuclidean '' Λ` indexed by `index K × Fin k`.
  let U (i : Fin k) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (J i : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr (hJ i))
  have hcard_idx : Fintype.card (index K) = d := by
    dsimp only [d]
    rw [← mixedEmbedding.finrank K, Module.finrank_eq_card_basis (stdBasis K)]
  have hcard_U (i : Fin k) :
      Fintype.card (index K) = Fintype.card (Free.ChooseBasisIndex ℤ (U i)) := by
    rw [hcard_idx, ← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank,
      NumberField.RingOfIntegers.rank]
  let eU (i : Fin k) : index K ≃ Free.ChooseBasisIndex ℤ (U i) :=
    Fintype.equivOfCardEq (hcard_U i)
  let ω (i : Fin k) (r : index K) : K := basisOfFractionalIdeal K (U i) (eU i r)
  have hω_mem (i : Fin k) (r : index K) : ω i r ∈ IsLocalization.coeSubmodule K (J i) := by
    have h1 : ω i r ∈ ((U i : FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
      dsimp only [ω]
      rw [NumberField.basisOfFractionalIdeal_apply]
      exact (NumberField.fractionalIdealBasis K (U i).1 (eU i r)).2
    simpa [U] using h1
  let vK (p : index K × Fin k) : V := ω p.2 p.1 • b p.2
  have hvK_mem (p : index K × Fin k) : vK p ∈ ΛV := by
    rw [hΛ_pb]
    intro i
    simp only [vK, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hω_mem p.2 p.1
    · exact zero_mem _
  let eVec (p : index K × Fin k) : EuclideanSpace ℝ (index K × ι) :=
    mixedEuclidean (vK p : ι → K)
  -- Step 4: Factor the coordinate matrix `E` as `M * B` and compute `det (Matrix.gram ℝ eVec)`.
  let Mblock (i : Fin k) : Matrix (index K) (index K) ℝ :=
    ((stdBasis K).toMatrix ((fractionalIdealLatticeBasis K (U i)).reindex (eU i).symm))ᵀ
  let M : Matrix (index K × Fin k) (index K × Fin k) ℝ := Matrix.blockDiagonal Mblock
  let B : Matrix (index K × Fin k) (index K × ι) ℝ :=
    mixedBasisMatrix (fun i ↦ (b i : ι → K))
  have hMblock_apply (i : Fin k) (r s : index K) :
      Mblock i r s = (stdBasis K).repr (mixedEmbedding K (ω i r)) s := by
    simp [Mblock, Basis.toMatrix_apply, ω, fractionalIdealLatticeBasis_apply]
  have hE_eq (p : index K × Fin k) (q : index K × ι) :
      (M * B) p q = eVec p q :=
    mul_mixedBasisMatrix_eq_mixedEuclidean Mblock ω (fun i ↦ (b i : ι → K)) hMblock_apply p q
  have hgram_eq : Matrix.gram ℝ eVec = M * (B * Bᵀ) * Mᵀ := by
    have hMB : M * (B * Bᵀ) * Mᵀ = (M * B) * (M * B)ᵀ := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hMB]
    ext p q
    simp only [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, hE_eq]
    refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  have hdet_BBt : (B * Bᵀ).det =
      ∏ w : InfinitePlace K,
        (∑ s, ‖w.embedding (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)‖ ^ 2) ^ w.mult :=
    det_mixedBasisMatrix_mul_transpose (fun i ↦ (b i : ι → K))
  -- Step 5: Compute `|M.det|` and combine to get `det (Matrix.gram ℝ eVec)`.
  have hdet_M : |M.det| =
      ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k *
        ∏ i : Fin k, (Ideal.absNorm (J i) : ℝ) := by
    rw [Matrix.det_blockDiagonal, Finset.abs_prod]
    have hMi (i : Fin k) : |((Mblock i).det)| =
        (Ideal.absNorm (J i) : ℝ) *
          ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) := by
      dsimp only [Mblock]
      rw [Matrix.det_transpose, ← Basis.det_apply, abs_det_stdBasis_fractionalIdeal (U i) (eU i)]
      simp [U, FractionalIdeal.coeIdeal_absNorm, mul_assoc]
    simp_rw [hMi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  set Pinf : ℝ := ∏ w : InfinitePlace K,
    (∑ s, ‖w.embedding (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)‖ ^ 2) ^
      ((w.mult : ℝ) / 2)
  have hinf_sq : Pinf ^ 2 = ∏ w : InfinitePlace K,
      (∑ s, ‖w.embedding (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)‖ ^ 2) ^ w.mult := by
    dsimp only [Pinf]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hdet_gram : (Matrix.gram ℝ eVec).det =
      (((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k *
        (∏ i : Fin k, (Ideal.absNorm (J i) : ℝ)) * Pinf) ^ 2 := by
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_BBt, ← hinf_sq,
      mul_pow, ← hdet_M]
    have hsq : M.det * M.det = |M.det| ^ 2 := by rw [sq_abs, sq]
    calc M.det * Pinf ^ 2 * M.det = (M.det * M.det) * Pinf ^ 2 := by ring
      _ = |M.det| ^ 2 * Pinf ^ 2 := by rw [hsq]
  -- Step 7: Show `eVec` is `ℝ`-linearly independent, form the lattice `L` in `W = span ℝ eVec`,
  -- and bound `ZLattice.covolume L`.
  have hp_ne : TauCeti.plucker (fun i ↦ (b i : ι → K)) ≠ 0 :=
    (TauCeti.plucker_ne_zero_iff _).mpr b.linearIndependent_coe_basis
  have hgram_pos : 0 < (Matrix.gram ℝ eVec).det := by
    rw [hdet_gram]
    apply sq_pos_of_pos
    apply mul_pos
    · apply mul_pos
      · refine pow_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr ?_)) _
        exact abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
      · refine Finset.prod_pos fun i _ ↦ ?_
        exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hJ i))
    · refine Finset.prod_pos fun w _ ↦ Real.rpow_pos_of_pos ?_ _
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hp_ne
      have hpos_s : 0 < ‖w.embedding (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (map_ne_zero_iff _ w.embedding.injective |>.mpr hs))
      let f : Set.powersetCard ι k → ℝ :=
        fun s' ↦ ‖w.embedding (TauCeti.plucker (fun i ↦ (b i : ι → K)) s')‖ ^ 2
      exact lt_of_lt_of_le hpos_s (Finset.single_le_sum (f := f) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ s))
  have hli_eVec : LinearIndependent ℝ eVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmv : Matrix.gram ℝ eVec *ᵥ g = 0 := by
      ext p
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hinner : inner ℝ (eVec p) (∑ q, g q • eVec q) = 0 := by rw [hg, inner_zero_right]
      rw [inner_sum] at hinner
      have hsum :
          ∑ q, Matrix.gram ℝ eVec p q * g q = ∑ q, inner ℝ (eVec p) (g q • eVec q) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [inner_smul_right, Matrix.gram_apply, mul_comm]
      exact hsum.trans hinner
    have hg0 : g = 0 := by
      by_contra hne
      exact hgram_pos.ne' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, hne, hmv⟩)
    intro p; exact congrFun hg0 p
  let W : Submodule ℝ (EuclideanSpace ℝ (index K × ι)) := Submodule.span ℝ (Set.range eVec)
  let bW : Basis (index K × Fin k) ℝ W := Basis.span hli_eVec
  let L : Submodule ℤ W := Submodule.span ℤ (Set.range bW)
  have hgram_bW : Matrix.gram ℝ bW = Matrix.gram ℝ eVec := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change inner ℝ (bW p : EuclideanSpace ℝ (index K × ι))
        (bW q : EuclideanSpace ℝ (index K × ι)) = inner ℝ (eVec p) (eVec q)
    rw [Basis.coe_span_apply, Basis.coe_span_apply]
  have hcov_sq : ZLattice.covolume L ^ 2 = (Matrix.gram ℝ eVec).det := by
    rw [ZLattice.covolume_span_sq_eq_det_gram bW, hgram_bW]
  have hcov_eq : ZLattice.covolume L =
      ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k *
        (∏ i : Fin k, (Ideal.absNorm (J i) : ℝ)) * Pinf := by
    have hnonneg :
        0 ≤ ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k *
          (∏ i : Fin k, (Ideal.absNorm (J i) : ℝ)) * Pinf := by
      refine mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    have hsq : ZLattice.covolume L ^ 2 = _ ^ 2 := hcov_sq.trans hdet_gram
    nlinarith [sq_eq_sq₀ (ZLattice.covolume_pos L MeasureTheory.volume).le hnonneg |>.mp hsq]
  -- Step 8: Upper bound `ZLattice.covolume L` by
  -- `(√|discr K|) ^ k * V.relativeSubspaceArakelovHeight`.
  have hrel_eq : V.relativeSubspaceArakelovHeight =
      Pinf *
        ∏ᶠ v : FinitePlace K, ⨆ s, v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s) := by
    rw [V.relativeSubspaceArakelovHeight_eq_arakelovMulHeight_plucker b,
      TauCeti.arakelovMulHeight_eq hp_ne,
      Subsingleton.elim (Fintype.ofFinite (Set.powersetCard ι k))
        (Set.powersetCard.instFintypeElemFinset ι k)]
  have hcov_le : ZLattice.covolume L ≤
      (√|(NumberField.discr K : ℝ)|) ^ k * V.relativeSubspaceArakelovHeight := by
    have hhalf : (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)| ≤
        √|(NumberField.discr K : ℝ)| := by
      refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hpow : ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k ≤
        (√|(NumberField.discr K : ℝ)|) ^ k :=
      pow_le_pow_left₀ (by positivity) hhalf k
    have hfin := prod_absNorm_le_finprod_plucker b hJ hΛ_iff
    have hinf_nn : 0 ≤ Pinf :=
      Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    rw [hcov_eq, hrel_eq]
    calc ((2⁻¹ : ℝ) ^ nrComplexPlaces K * √|(NumberField.discr K : ℝ)|) ^ k *
          (∏ i : Fin k, (Ideal.absNorm (J i) : ℝ)) * Pinf
        ≤ (√|(NumberField.discr K : ℝ)|) ^ k *
          (∏ᶠ v : FinitePlace K,
            ⨆ s, v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)) * Pinf := by
            refine mul_le_mul_of_nonneg_right ?_ hinf_nn
            exact mul_le_mul hpow hfin (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = (√|(NumberField.discr K : ℝ)|) ^ k *
          (Pinf * ∏ᶠ v : FinitePlace K,
            ⨆ s, v (TauCeti.plucker (fun i ↦ (b i : ι → K)) s)) := by ring
  -- Step 9: Apply Vaaler + Minkowski's second theorem to `L` in `W`.
  have hfinW : Module.finrank ℝ W = d * k := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_prod, hcard_idx, Fintype.card_fin]
  obtain ⟨a, ha_li, haL, _, ha_prod⟩ :=
    ZLattice.exists_linearIndependent_prod_norm_ofLp_le_covolume L
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L MeasureTheory.volume
  have hfinW_pos : 0 < Module.finrank ℝ W := by rw [hfinW]; exact Nat.mul_pos hd hk
  obtain ⟨l₀, hl₀⟩ := exists_le_rpow_inv_of_prod_le hfinW_pos hcov_pos ha_prod
  -- Step 10: Pull back `a l₀ ∈ L` to a nonzero integral vector `x ∈ V`.
  have ha_mem : a l₀ ∈ Submodule.span ℤ (Set.range bW) := haL l₀
  have hrepr_int (p : index K × Fin k) : ∃ c : ℤ, bW.repr (a l₀) p = (c : ℝ) := by
    have h := (bW.mem_span_iff_repr_mem ℤ (a l₀)).mp ha_mem p
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.symm⟩
  choose c hc using hrepr_int
  let xV : V := ∑ p : index K × Fin k, (c p : K) • vK p
  have hxV_mem : xV ∈ ΛV := by
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    have hsm : (c p : K) • vK p = (c p : 𝓞 K) • vK p := by
      apply Subtype.ext
      ext j
      change (c p : K) * (vK p : ι → K) j =
        algebraMap (𝓞 K) K (c p : 𝓞 K) * (vK p : ι → K) j
      rw [map_intCast]
    rw [hsm]
    exact ΛV.smul_mem (c p : 𝓞 K) (hvK_mem p)
  have hx_eq : mixedEuclidean (xV : ι → K) = (a l₀ : EuclideanSpace ℝ (index K × ι)) := by
    have hsum : (a l₀ : EuclideanSpace ℝ (index K × ι)) = ∑ p, (c p : ℝ) • eVec p := by
      have h := congrArg Subtype.val (bW.sum_repr (a l₀)).symm
      rw [Submodule.coe_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [SetLike.val_smul, hc p]
      congr 1
      exact Basis.coe_span_apply hli_eVec p
    have hx_val : (xV : ι → K) = ∑ p, (c p : K) • (vK p : ι → K) := by
      simp [xV, SetLike.val_smul]
    rw [hsum, hx_val]
    exact mixedEuclidean_sum_intCast c (fun p ↦ (vK p : ι → K))
  have hx_ne : (xV : ι → K) ≠ 0 := by
    intro h0
    apply ha_li.ne_zero l₀
    apply Subtype.ext
    rw [← hx_eq, h0]
    ext ⟨r, j⟩
    simp [mixedEuclidean]
  have hx_int (j : ι) : IsIntegral ℤ ((xV : ι → K) j) := by
    obtain ⟨y, hy⟩ := (hmem_ΛV xV).mp hxV_mem j
    rw [← hy]
    exact y.isIntegral_coe
  -- Step 11: Convert the sup-norm bound into the absolute height bound.
  set R := (ZLattice.covolume L) ^ ((Module.finrank ℝ W : ℝ)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hcov_pos _
  have hmulH := mulHeight_le_of_mixedEuclidean_norm_le hx_ne hx_int hR_pos.le (hx_eq.symm ▸ hl₀)
  refine ⟨(xV : ι → K), xV.2, hx_ne, hx_int, ?_⟩
  have hrpow_le : Height.mulHeight (xV : ι → K) ^ (d : ℝ)⁻¹ ≤ √2 * R := by
    calc Height.mulHeight (xV : ι → K) ^ (d : ℝ)⁻¹
        ≤ ((√2 * R) ^ d) ^ (d : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Height.mulHeight_pos _).le hmulH (by positivity)
      _ = √2 * R := Real.pow_rpow_inv_natCast (by positivity) hd.ne'
  have hR_le : R ≤
      (√|(NumberField.discr K : ℝ)|) ^ (d : ℝ)⁻¹ * V.subspaceHeight ^ (k : ℝ)⁻¹ := by
    have hle' : ZLattice.covolume L ≤
        (√|(NumberField.discr K : ℝ)|) ^ k * V.subspaceHeight ^ d := by
      rwa [V.subspaceHeight_pow_finrank]
    dsimp only [R]
    rw [hfinW]
    exact rpow_mul_inv_le_of_le hcov_pos (Real.sqrt_nonneg _) V.subspaceHeight_pos.le hd hk hle'
  calc Height.mulHeight (xV : ι → K) ^ (d : ℝ)⁻¹
      ≤ √2 * R := hrpow_le
    _ ≤ √2 * ((√|(NumberField.discr K : ℝ)|) ^ (d : ℝ)⁻¹ *
          V.subspaceHeight ^ (k : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg 2)
    _ = siegelConst K * V.subspaceHeight ^ (k : ℝ)⁻¹ := by rw [siegelConst_def]; ring

/-! ### Matrix-Kernel Siegel's Lemma (No Full-Rank Assumption) -/

/-- **Bombieri–Vaaler Siegel's lemma for a linear system `A *ᵥ x = 0` over an arbitrary number
field `K` (multiplicative form).** No linear independence assumption on the rows of `A` is
needed. -/
theorem exists_ne_zero_mulVec_eq_zero_mulHeight_rpow_le
    {K μ ν : Type*} [Field K] [NumberField K] [Fintype μ] [Fintype ν]
    (A : Matrix μ ν K) (hcard : Fintype.card μ < Fintype.card ν) :
    ∃ x : ν → K, x ≠ 0 ∧ A *ᵥ x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹ ≤
        siegelConst K *
          ((√(Fintype.card ν : ℝ)) ^ Fintype.card μ *
            ∏ i : μ, Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹) ^
            ((Fintype.card ν - Fintype.card μ : ℕ) : ℝ)⁻¹ := by
  classical
  let _ : LinearOrder ν :=
    LinearOrder.lift' (Fintype.equivFin ν) (Fintype.equivFin ν).injective
  let rows : μ → ν → K := fun i ↦ A i
  set V : Submodule K (ν → K) := LinearMap.ker A.mulVecLin
  set U : Submodule K (ν → K) := Submodule.span K (Set.range rows)
  have hV_eq : V = U.euclideanDual := by
    ext x
    rw [Submodule.mem_euclideanDual]
    constructor
    · intro hx y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact congrFun hx i
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
      | smul c y _ h => rw [smul_dotProduct, h, smul_zero]
    · intro hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      exact hx (rows i) (Submodule.subset_span (Set.mem_range_self i))
  have hU_le : Module.finrank K U ≤ Fintype.card μ := by
    have hrg : Set.range rows =
        ((Finset.univ.image rows : Finset (ν → K)) : Set (ν → K)) := by
      simp [Finset.coe_image]
    have h1 : Module.finrank K U ≤ (Finset.univ.image rows).card := by
      have hU_eq : U = Submodule.span K
          ((Finset.univ.image rows : Finset (ν → K)) : Set (ν → K)) := by rw [← hrg]
      rw [hU_eq]
      exact finrank_span_finset_le_card (Finset.univ.image rows)
    exact h1.trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have hfin_sum : Module.finrank K U + Module.finrank K V = Fintype.card ν := by
    rw [hV_eq]
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_add_finrank_euclideanDual U
  have hV_ge : Fintype.card ν - Fintype.card μ ≤ Module.finrank K V := by omega
  have hsub_pos : 0 < Fintype.card ν - Fintype.card μ := Nat.sub_pos_of_lt hcard
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hV_ge
    omega
  -- Extract a linearly independent subset of the rows of `A` spanning `U`.
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range rows)
  have hs_fin : s.Finite := (Set.finite_range rows).subset hs_sub
  let sFin := hs_fin.toFinset
  let r := sFin.card
  let eS : Fin r ≃ sFin := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm
  have hrow_ex (t : Fin r) : ∃ i : μ, rows i = (eS t : ν → K) :=
    hs_sub (hs_fin.mem_toFinset.mp (eS t).2)
  choose idx hidx using hrow_ex
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ heq
    have h1 : (eS t₁ : ν → K) = (eS t₂ : ν → K) := by
      rw [← hidx t₁, ← hidx t₂, heq]
    exact eS.injective (Subtype.ext h1)
  have hli_idx : LinearIndependent K (fun t : Fin r ↦ A (idx t)) := by
    let g : Fin r → s := fun t ↦ ⟨(eS t : ν → K), hs_fin.mem_toFinset.mp (eS t).2⟩
    have hfun : (fun t : Fin r ↦ A (idx t)) = Subtype.val ∘ g := by
      funext t; exact hidx t
    rw [hfun]
    refine hs_li.comp g fun t₁ t₂ h ↦ eS.injective (Subtype.ext ?_)
    exact congrArg (fun z : s ↦ (z : ν → K)) h
  have hspan_idx : Submodule.span K (Set.range fun t : Fin r ↦ A (idx t)) = U := by
    have hrg : Set.range (fun t : Fin r ↦ A (idx t)) = s := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        dsimp only
        rw [show A (idx t) = rows (idx t) from rfl, hidx t]
        exact hs_fin.mem_toFinset.mp (eS t).2
      · intro hy
        refine ⟨eS.symm ⟨y, hs_fin.mem_toFinset.mpr hy⟩, ?_⟩
        dsimp only
        rw [show A _ = rows _ from rfl, hidx, Equiv.apply_symm_apply]
    rw [hrg, hs_span]
  -- Bound `V.subspaceHeight = U.subspaceHeight` by the product over all rows of `A`.
  have hH_le : V.subspaceHeight ≤
      (√(Fintype.card ν : ℝ)) ^ Fintype.card μ *
        ∏ i : μ, Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    have h1 : V.subspaceHeight = U.subspaceHeight := by
      rw [hV_eq, Submodule.subspaceHeight_euclideanDual]
    have h2 : U.subspaceHeight ≤ ∏ t : Fin r, TauCeti.height2 (A (idx t)) := by
      rw [← hspan_idx]
      exact Submodule.subspaceHeight_le_prod hli_idx
    have hfac (i : μ) : TauCeti.height2 (A i) ≤
        √(Fintype.card ν : ℝ) *
          Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
      have h := TauCeti.height2_le_sqrt_natCard_mul_absoluteProjectiveTupleHeight (A i)
      rwa [Nat.card_eq_fintype_card, TauCeti.absoluteProjectiveTupleHeight_eq] at h
    have hfac_ge_one (i : μ) :
        1 ≤ √(Fintype.card ν : ℝ) *
          Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
      have hν1 : (1 : ℝ) ≤ √(Fintype.card ν : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.zero_le _).trans_lt hcard)
      have hH1 : (1 : ℝ) ≤ Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
        Real.one_le_rpow (Height.one_le_mulHeight (A i)) (by positivity)
      nlinarith
    have hprod_sub :
        (∏ t : Fin r, √(Fintype.card ν : ℝ) *
          Height.mulHeight (A (idx t)) ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
        ∏ i : μ, √(Fintype.card ν : ℝ) *
          Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
      let f : μ → ℝ := fun i ↦
        √(Fintype.card ν : ℝ) * Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹
      change ∏ t : Fin r, f (idx t) ≤ ∏ i ∈ Finset.univ, f i
      rw [← Finset.prod_image (f := f) (g := idx) (fun _ _ _ _ h ↦ hidx_inj h),
        ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image idx))]
      refine le_mul_of_one_le_left
        (Finset.prod_nonneg fun i _ ↦ (zero_le_one.trans (hfac_ge_one i))) ?_
      exact Finset.prod_induction f (fun x ↦ 1 ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun i _ ↦ hfac_ge_one i)
    calc V.subspaceHeight = U.subspaceHeight := h1
      _ ≤ ∏ t : Fin r, TauCeti.height2 (A (idx t)) := h2
      _ ≤ ∏ t : Fin r, √(Fintype.card ν : ℝ) *
            Height.mulHeight (A (idx t)) ^ (Module.finrank ℚ K : ℝ)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ TauCeti.height2_nonneg _) fun t _ ↦ hfac (idx t)
      _ ≤ ∏ i : μ, √(Fintype.card ν : ℝ) *
            Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := hprod_sub
      _ = (√(Fintype.card ν : ℝ)) ^ Fintype.card μ *
            ∏ i : μ, Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  obtain ⟨x, hxV, hx0, hxint, hxH⟩ := exists_ne_zero_mem_mulHeight_rpow_le_subspaceHeight hV_ne
  refine ⟨x, hx0, hxV, hxint, ?_⟩
  have hexp_le :
      (Module.finrank K V : ℝ)⁻¹ ≤ ((Fintype.card ν - Fintype.card μ : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast hsub_pos) (by exact_mod_cast hV_ge)
  calc Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹
      ≤ siegelConst K * V.subspaceHeight ^ (Module.finrank K V : ℝ)⁻¹ := hxH
    _ ≤ siegelConst K *
          V.subspaceHeight ^ ((Fintype.card ν - Fintype.card μ : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (V.one_le_subspaceHeight) hexp_le)
          (siegelConst_pos K).le
    _ ≤ siegelConst K *
          ((√(Fintype.card ν : ℝ)) ^ Fintype.card μ *
            ∏ i : μ, Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹) ^
            ((Fintype.card ν - Fintype.card μ : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (V.subspaceHeight_pos).le hH_le (by positivity))
          (siegelConst_pos K).le

/-- **Bombieri–Vaaler Siegel's lemma for a linear system `A *ᵥ x = 0` over an arbitrary number
field `K` (logarithmic form).** The field-dependent constant `log (siegelConst K)` is completely
independent of the dimensions `#μ, #ν` and of the matrix `A`. -/
theorem exists_ne_zero_mulVec_eq_zero_logHeight_le
    {K μ ν : Type*} [Field K] [NumberField K] [Fintype μ] [Fintype ν]
    (A : Matrix μ ν K) (hcard : Fintype.card μ < Fintype.card ν) :
    ∃ x : ν → K, x ≠ 0 ∧ A *ᵥ x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      Height.logHeight x / Module.finrank ℚ K ≤
        Real.log (siegelConst K) +
          ((Fintype.card μ : ℝ) * (Real.log (Fintype.card ν) / 2) +
            ∑ i : μ, Height.logHeight (A i) / Module.finrank ℚ K) /
          ((Fintype.card ν : ℝ) - Fintype.card μ) := by
  obtain ⟨x, hx0, hAx, hxint, hxH⟩ := exists_ne_zero_mulVec_eq_zero_mulHeight_rpow_le A hcard
  refine ⟨x, hx0, hAx, hxint, ?_⟩
  let f : μ → ℝ := fun i ↦ Height.mulHeight (A i) ^ (Module.finrank ℚ K : ℝ)⁻¹
  have hf_pos (i : μ) : 0 < f i := Real.rpow_pos_of_pos (Height.mulHeight_pos _) _
  have hν_pos : (0 : ℝ) < Fintype.card ν := by exact_mod_cast (Nat.zero_le _).trans_lt hcard
  have hsqrt_pos : 0 < √(Fintype.card ν : ℝ) := Real.sqrt_pos.mpr hν_pos
  have hprod_pos : 0 < ∏ i : μ, f i := Finset.prod_pos fun i _ ↦ hf_pos i
  have hB_pos : 0 < (√(Fintype.card ν : ℝ)) ^ Fintype.card μ * ∏ i : μ, f i :=
    mul_pos (pow_pos hsqrt_pos _) hprod_pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (Height.mulHeight_pos x) _) hxH
  have hlog_prod :
      Real.log (∏ i : μ, f i) = ∑ i : μ, Height.logHeight (A i) / Module.finrank ℚ K := by
    rw [Real.log_prod fun i _ ↦ (hf_pos i).ne']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    rw [Real.log_rpow (Height.mulHeight_pos _), ← Height.logHeight_eq_log_mulHeight,
      inv_mul_eq_div]
  change Real.log (Height.mulHeight x ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
    Real.log (siegelConst K * ((√(Fintype.card ν : ℝ)) ^ Fintype.card μ * ∏ i : μ, f i) ^
      ((Fintype.card ν - Fintype.card μ : ℕ) : ℝ)⁻¹) at hlog
  rw [Real.log_rpow (Height.mulHeight_pos x), ← Height.logHeight_eq_log_mulHeight, inv_mul_eq_div,
    Real.log_mul (siegelConst_pos K).ne' (Real.rpow_pos_of_pos hB_pos _).ne',
    Real.log_rpow hB_pos, Real.log_mul (pow_pos hsqrt_pos _).ne' hprod_pos.ne',
    Real.log_pow, Real.log_sqrt hν_pos.le, hlog_prod, Nat.cast_sub hcard.le,
    inv_mul_eq_div] at hlog
  exact hlog

end NumberField

end
