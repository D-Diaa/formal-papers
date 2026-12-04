/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.PeelingRecurrence
public import PaperLib.Combinatorics.SymmetricFunction.DualCauchy

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Young.Kostka

/-!
# Hall–Littlewood Orthogonality, Plethystic Scaling Bridge, and Cauchy Identity

Combines dominance unitriangularity of $Q_\mu(t)$ in $(q_\xi(t))$ with monomial triangularity of
$P_\nu(t)$ and the duality $\langle q_\xi(t), m_\nu \rangle_t = \delta_{\xi,\nu}$ to prove:

- `HallLittlewood.stableHallLittlewoodP_repr_stableMsymm_eq_zero_of_not_dominates`,
  `HallLittlewood.stableHallLittlewoodP_repr_stableMsymm_self`: monomial triangularity of
  $P_\mu(t)$.
- `HallLittlewood.stableHallInnerDeformed_stableHallLittlewoodQ_stableHallLittlewoodP`:
  deformed Hall orthogonality $\langle Q_\mu(t), P_\nu(t) \rangle_t = \delta_{\mu,\nu}$.
- `HallLittlewood.stableHallLittlewoodQ_eq_plethysticScale_stableTransformedHL`,
  `HallLittlewood.of_stableHallLittlewoodQ_eq_plethysticScaleAlgHom_of_stableTransformedHL`:
  the plethystic scaling bridge $Q_\mu(t) = \varphi_t(H_\mu(t))$ over arbitrary commutative rings.
- `HallLittlewood.sum_aeval_qGenPartHL_mul_aeval_msymm`,
  `HallLittlewood.sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP`,
  `HallLittlewood.mk_sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP`: Macdonald's Hall–Littlewood
  Cauchy identity over any commutative ring.

## Main declarations

- `HallLittlewood.stableHallLittlewoodP_repr_stableMsymm_eq_zero_of_not_dominates`
- `HallLittlewood.stableHallLittlewoodP_repr_stableMsymm_self`
- `HallLittlewood.stableHallLittlewoodQ_eq_sum_qGenPartDeg_ring`
- `HallLittlewood.hlB_ofPartition_ne_zero_of_one_sub_pow_ne_zero`
- `HallLittlewood.stableHallInnerDeformed_stableHallLittlewoodQ_stableHallLittlewoodP`
- `HallLittlewood.stableHallLittlewoodQ_eq_plethysticScale_stableTransformedHL`
- `HallLittlewood.of_stableHallLittlewoodQ_eq_plethysticScaleAlgHom_of_stableTransformedHL`
- `HallLittlewood.sum_aeval_qGenPartHL_mul_aeval_msymm`
- `HallLittlewood.sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP`
- `HallLittlewood.mk_sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP`
-/

public section

namespace HallLittlewood

open TauCeti DirectSum Finset MvPolynomial Equiv
open scoped Polynomial
open YoungDiagram (ofPartition card_ofPartition)

section OrthogonalityAndBridge

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private theorem map_hsymmPart_poly {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (ν : n.Partition) :
    MvPolynomial.map f (hsymmPart σ R ν) = hsymmPart σ S ν := by
  simp only [hsymmPart, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.map_hsymm]

private theorem map_msymm_poly {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (ν : n.Partition) :
    MvPolynomial.map f (msymm σ R ν) = msymm σ S ν := by
  ext d
  rw [MvPolynomial.coeff_map]
  by_cases hd : d.degree = n
  · rw [coeff_msymm R ν hd, coeff_msymm S ν hd]
    split_ifs <;> simp
  · rw [coeff_msymm_eq_zero_of_degree_ne R ν hd,
      coeff_msymm_eq_zero_of_degree_ne S ν hd, map_zero]

private theorem map_psumPart_poly {σ R S : Type*} [Fintype σ]
    [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (ρ : n.Partition) :
    MvPolynomial.map f (psumPart σ R ρ) = psumPart σ S ρ := by
  rw [psumPart, psumPart, map_multiset_prod, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ ?_)
  simp [psum]

private theorem stableSymmetricProj_stableHallLittlewoodP_eq {R : Type*} [CommRing R] {d : ℕ}
    (μ : d.Partition) (t : R) :
    stableSymmetricProj R d d (stableHallLittlewoodP R μ t) =
      ⟨hallLittlewoodP R d (ofPartition (partitionEquivSchurIndex (Fin d) d (by simp) μ).1) t,
        hallLittlewoodP_mem_symmetricHomogeneousSubmodule
          (partitionEquivSchurIndex (Fin d) d (by simp) μ).1 t⟩ :=
  Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableHallLittlewoodP, partitionEquivSchurIndex_apply]

/-- Monomial triangularity of `stableHallLittlewoodP`: $[m_\nu]\, P_\mu(t) = 0$ unless
$\mu \trianglerighteq \nu$. -/
theorem stableHallLittlewoodP_repr_stableMsymm_eq_zero_of_not_dominates
    {R : Type*} [CommRing R] {d : ℕ} {μ ν : d.Partition} (t : R) (hnd : ¬ μ.Dominates ν) :
    (stableMsymmBasis R d).repr (stableHallLittlewoodP R μ t) ν = 0 := by
  conv_lhs => rw [← (stableSchurBasis R d).sum_repr (stableHallLittlewoodP R μ t)]
  rw [map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_eq_zero fun lam _ ↦ ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    stableSchurBasis_repr_apply (le_rfl : d ≤ d),
    stableSymmetricProj_stableHallLittlewoodP_eq, stableSchurBasis_apply]
  by_cases hml : μ.Dominates lam
  · have hln : ¬ lam.Dominates ν := fun h ↦ hnd (hml.trans h)
    rw [stableMsymmBasis_repr_stableSchur, kostkaNumber_eq_zero_of_not_dominates hln,
      Nat.cast_zero, mul_zero]
  · have hnd' : ¬ (partitionEquivSchurIndex (Fin d) d (by simp) μ).1.Dominates
        (partitionEquivSchurIndex (Fin d) d (by simp) lam).1 := by
      simpa only [partitionEquivSchurIndex_apply] using hml
    rw [schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates _ _ t hnd', zero_mul]

/-- Leading monomial coefficient of `stableHallLittlewoodP`: $[m_\mu]\, P_\mu(t) = 1$. -/
theorem stableHallLittlewoodP_repr_stableMsymm_self
    {R : Type*} [CommRing R] {d : ℕ} (μ : d.Partition) (t : R) :
    (stableMsymmBasis R d).repr (stableHallLittlewoodP R μ t) μ = 1 := by
  conv_lhs => rw [← (stableSchurBasis R d).sum_repr (stableHallLittlewoodP R μ t)]
  rw [map_sum, finsupp_finset_sum_apply]
  refine (Finset.sum_eq_single μ (fun lam _ hlam ↦ ?_) (fun h ↦ absurd (mem_univ μ) h)).trans ?_
  · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      stableSchurBasis_repr_apply (le_rfl : d ≤ d),
      stableSymmetricProj_stableHallLittlewoodP_eq, stableSchurBasis_apply]
    by_cases hml : μ.Dominates lam
    · have hlm : ¬ lam.Dominates μ := fun h ↦ hlam (hml.antisymm h).symm
      rw [stableMsymmBasis_repr_stableSchur, kostkaNumber_eq_zero_of_not_dominates hlm,
        Nat.cast_zero, mul_zero]
    · have hnd' : ¬ (partitionEquivSchurIndex (Fin d) d (by simp) μ).1.Dominates
          (partitionEquivSchurIndex (Fin d) d (by simp) lam).1 := by
        simpa only [partitionEquivSchurIndex_apply] using hml
      rw [schurPolyBasis_repr_hallLittlewoodP_eq_zero_of_not_dominates _ _ t hnd', zero_mul]
  · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      stableSchurBasis_repr_apply (le_rfl : d ≤ d),
      stableSymmetricProj_stableHallLittlewoodP_eq, stableSchurBasis_apply,
      schurPolyBasis_repr_hallLittlewoodP_self,
      stableMsymmBasis_repr_stableSchur, kostkaNumber_self, Nat.cast_one, mul_one]

/-- Specialization of dominance triangularity for $Q_\mu(t)$ in $(q_\xi(t))_{\xi \vdash d}$
to any commutative ring `R` and parameter `t : R`. -/
theorem stableHallLittlewoodQ_eq_sum_qGenPartDeg_ring
    (R : Type*) [CommRing R] {d : ℕ} (μ : d.Partition) (t : R) :
    ∃ c : d.Partition → R,
      (∀ ξ : d.Partition, ¬ ξ.Dominates μ → c ξ = 0) ∧
      c μ = 1 ∧
      stableHallLittlewoodQ R μ t =
        ∑ ξ : d.Partition, c ξ • stableQGenPartDeg R ξ t := by
  obtain ⟨c₀, hc₀_dom, hc₀_self, hc₀_eq⟩ := stableHallLittlewoodQ_eq_sum_qGenPartDeg μ
  let f : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hfx : f Polynomial.X = t := by simp [f]
  refine ⟨fun ξ ↦ f (c₀ ξ), fun ξ hnd ↦ by dsimp only; rw [hc₀_dom ξ hnd, map_zero],
    by dsimp only; rw [hc₀_self, map_one], ?_⟩
  refine stableSymmetricProj_injective_of_le (le_rfl : d ≤ d) (Subtype.ext ?_)
  have hproj := congrArg
    (fun z ↦ MvPolynomial.map f (stableSymmetricProj ℤ[X] d d z : MvPolynomial (Fin d) ℤ[X]))
    hc₀_eq
  rw [coe_stableSymmetricProj_stableHallLittlewoodQ, map_hallLittlewoodQ, hfx, map_sum,
    Submodule.coe_sum, map_sum] at hproj
  simp only [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableQGenPartDeg,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, map_C, map_qGenPartHL, hfx] at hproj
  simpa only [coe_stableSymmetricProj_stableHallLittlewoodQ, map_sum, Submodule.coe_sum,
    map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableQGenPartDeg,
    Algebra.smul_def, MvPolynomial.algebraMap_eq] using hproj

/-- Nonvanishing of $b_\mu(t)$ whenever $1 - t^k \ne 0$ for all $1 \le k \le d$. -/
theorem hlB_ofPartition_ne_zero_of_one_sub_pow_ne_zero {F : Type*} [Field F] {d : ℕ}
    (μ : d.Partition) {t : F} (ht : ∀ k ∈ Finset.Icc 1 d, 1 - t ^ k ≠ 0) :
    hlB (ofPartition μ) t ≠ 0 := by
  rw [hlB_eq_prod_Icc, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_sub : k ≤ (ofPartition μ).colLen (i - 1) - (ofPartition μ).colLen i :=
    (Finset.mem_Icc.mp hk).2
  have hk_col : k ≤ (ofPartition μ).colLen 0 :=
    hk_sub.trans ((Nat.sub_le _ _).trans ((ofPartition μ).colLen_anti 0 (i - 1) (Nat.zero_le _)))
  have hkd : k ≤ d :=
    hk_col.trans (by rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.card_parts_le)
  exact ht k (Finset.mem_Icc.mpr ⟨hk1, hkd⟩)

private theorem stableHallInnerDeformed_Q_P_of_not_dom_or_eq
    {F : Type*} [Field F] [CharZero F] {d : ℕ} (μ ν : d.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 d, 1 - t ^ k ≠ 0) (hcond : ¬ ν.Dominates μ ∨ μ = ν) :
    stableHallInnerDeformed F d t (stableHallLittlewoodQ F μ t)
        (stableHallLittlewoodP F ν t) =
      if μ = ν then 1 else 0 := by
  obtain ⟨c, hc_dom, hc_self, hc_eq⟩ := stableHallLittlewoodQ_eq_sum_qGenPartDeg_ring F μ t
  let r : d.Partition → F := fun η ↦ (stableMsymmBasis F d).repr (stableHallLittlewoodP F ν t) η
  have hP : stableHallLittlewoodP F ν t = ∑ η : d.Partition, r η • stableMsymm F η := by
    conv_lhs => rw [← (stableMsymmBasis F d).sum_repr (stableHallLittlewoodP F ν t)]
    refine Finset.sum_congr rfl fun η _ ↦ by rw [stableMsymmBasis_apply]
  rw [hc_eq, hP, LinearMap.map_sum₂]
  simp_rw [LinearMap.map_smul₂, smul_eq_mul, map_sum, map_smul, smul_eq_mul,
    stableHallInnerDeformed_stableQGenPartDeg_stableMsymm _ _ ht]
  have hcollapse :
      (∑ ξ : d.Partition, c ξ * ∑ η : d.Partition, r η * if ξ = η then 1 else 0) =
        ∑ ξ : d.Partition, c ξ * r ξ := by
    refine Finset.sum_congr rfl fun ξ _ ↦ congrArg (c ξ * ·) ?_
    refine (Finset.sum_eq_single ξ (fun η _ hη ↦ ?_) (fun h ↦ absurd (mem_univ ξ) h)).trans ?_
    · rw [ite_eq_right hη.symm, mul_zero]
    · rw [ite_eq_left rfl, mul_one]
  rw [hcollapse]
  rcases hcond with hnot | rfl
  · rw [ite_eq_right (fun h : μ = ν ↦ hnot (h ▸ Nat.Partition.dominates_refl μ))]
    refine Finset.sum_eq_zero fun ξ _ ↦ ?_
    by_cases hξμ : ξ.Dominates μ
    · have hνξ : ¬ ν.Dominates ξ := fun h ↦ hnot (h.trans hξμ)
      rw [show r ξ = 0 from stableHallLittlewoodP_repr_stableMsymm_eq_zero_of_not_dominates t hνξ,
        mul_zero]
    · rw [hc_dom ξ hξμ, zero_mul]
  · rw [ite_eq_left rfl]
    refine (Finset.sum_eq_single μ (fun ξ _ hξ ↦ ?_) (fun h ↦ absurd (mem_univ μ) h)).trans ?_
    · by_cases hξμ : ξ.Dominates μ
      · have hμξ : ¬ μ.Dominates ξ := fun h ↦ hξ (hξμ.antisymm h)
        rw [show r ξ = 0 from
          stableHallLittlewoodP_repr_stableMsymm_eq_zero_of_not_dominates t hμξ, mul_zero]
      · rw [hc_dom ξ hξμ, zero_mul]
    · rw [hc_self, show r μ = 1 from stableHallLittlewoodP_repr_stableMsymm_self μ t, mul_one]

/-- **Deformed Hall orthogonality**: over a characteristic-zero field `F`, when $1 - t^k \ne 0$
for all $1 \le k \le d$, $\langle Q_\mu(t), P_\nu(t) \rangle_t = \delta_{\mu,\nu}$. -/
theorem stableHallInnerDeformed_stableHallLittlewoodQ_stableHallLittlewoodP
    {F : Type*} [Field F] [CharZero F] {d : ℕ} (μ ν : d.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 d, 1 - t ^ k ≠ 0) :
    stableHallInnerDeformed F d t (stableHallLittlewoodQ F μ t)
        (stableHallLittlewoodP F ν t) =
      if μ = ν then 1 else 0 := by
  by_cases hμν : μ = ν
  · exact stableHallInnerDeformed_Q_P_of_not_dom_or_eq μ ν ht (Or.inr hμν)
  · by_cases hdom : ν.Dominates μ
    · rw [ite_eq_right hμν]
      have hnot : ¬ μ.Dominates ν := fun h ↦ hμν (h.antisymm hdom)
      have hflip := stableHallInnerDeformed_Q_P_of_not_dom_or_eq ν μ ht (Or.inl hnot)
      rw [ite_eq_right (Ne.symm hμν), stableHallLittlewoodQ_def, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at hflip
      have hbν : hlB (ofPartition ν) t ≠ 0 := hlB_ofPartition_ne_zero_of_one_sub_pow_ne_zero ν ht
      have hP0 : stableHallInnerDeformed F d t (stableHallLittlewoodP F ν t)
          (stableHallLittlewoodP F μ t) = 0 :=
        (mul_eq_zero.mp hflip).resolve_left hbν
      rw [stableHallInnerDeformed_comm] at hP0
      rw [stableHallLittlewoodQ_def, map_smul, LinearMap.smul_apply, smul_eq_mul, hP0, mul_zero]
    · exact stableHallInnerDeformed_Q_P_of_not_dom_or_eq μ ν ht (Or.inl hdom)

/-- **Plethystic scaling bridge (field form)**: over a characteristic-zero field `F`, when
$1 - t^k \ne 0$ for all $1 \le k \le d$, $Q_\mu(t) = \varphi_t(H_\mu(t))$ in $\Lambda_F^d$. -/
theorem stableHallLittlewoodQ_eq_plethysticScale_stableTransformedHL
    {F : Type*} [Field F] [CharZero F] {d : ℕ} (μ : d.Partition) {t : F}
    (ht : ∀ k ∈ Finset.Icc 1 d, 1 - t ^ k ≠ 0) :
    stableHallLittlewoodQ F μ t = plethysticScale F d t (stableTransformedHL F μ t) := by
  let diff : stableSymmetricSubmodule F d :=
    stableHallLittlewoodQ F μ t - plethysticScale F d t (stableTransformedHL F μ t)
  have hP (lam : d.Partition) :
      stableHallInnerDeformed F d t diff (stableHallLittlewoodP F lam t) = 0 := by
    have hsub := (stableHallInnerDeformed F d t).map_sub
      (stableHallLittlewoodQ F μ t) (plethysticScale F d t (stableTransformedHL F μ t))
    change (stableHallInnerDeformed F d t (stableHallLittlewoodQ F μ t -
      plethysticScale F d t (stableTransformedHL F μ t))) (stableHallLittlewoodP F lam t) = 0
    rw [hsub, LinearMap.sub_apply,
      stableHallInnerDeformed_stableHallLittlewoodQ_stableHallLittlewoodP μ lam ht,
      stableHallInnerDeformed_plethysticTransformedHL_stableHallLittlewoodP μ lam ht, sub_self]
  have hp (ρ : d.Partition) :
      stableHallInnerDeformed F d t diff (stablePsumPartBases F ρ) = 0 := by
    rw [stablePsumPart_eq_sum_greenPoly_smul_stableHallLittlewoodP (R := F) ρ t, map_sum]
    exact Finset.sum_eq_zero fun lam _ ↦ by rw [map_smul, hP lam, smul_zero]
  have hrepr (ρ : d.Partition) : (stablePsumBasis F d).repr diff ρ = 0 := by
    have h0 := hp ρ
    conv_lhs at h0 => rw [← (stablePsumBasis F d).sum_repr diff]
    rw [LinearMap.map_sum₂] at h0
    simp_rw [LinearMap.map_smul₂, smul_eq_mul, stablePsumBasis_apply,
      stableHallInnerDeformed_stablePsumPart] at h0
    have hsingle : (∑ ξ : d.Partition,
        (stablePsumBasis F d).repr diff ξ * if ξ = ρ then zPartDeformed ξ t else 0) =
        (stablePsumBasis F d).repr diff ρ * zPartDeformed ρ t :=
      (Finset.sum_eq_single ρ (fun ξ _ hξ ↦ by rw [ite_eq_right hξ, mul_zero])
        (fun h ↦ absurd (mem_univ ρ) h)).trans (by rw [ite_eq_left rfl])
    rw [hsingle] at h0
    have hz : zPartDeformed ρ t ≠ 0 := zPartDeformed_ne_zero ρ fun k hk ↦
      ht k (Finset.mem_Icc.mpr ⟨ρ.parts_pos hk, ρ.parts_sum ▸ Multiset.le_sum_of_mem hk⟩)
    exact (mul_eq_zero.mp h0).resolve_right hz
  have hdiff : diff = 0 := (stablePsumBasis F d).repr.injective (by ext ρ; simpa using hrepr ρ)
  exact sub_eq_zero.mp hdiff

private theorem stableSchur_int_expansion (S : Type*) [CommRing S] {d : ℕ} (lam : d.Partition) :
    stableSchur S lam = ∑ ν : d.Partition,
      (((stableHsymmBasis ℤ d).repr (stableSchur ℤ lam) ν : ℤ) : S) • stableHsymmPart S ν := by
  have hschur_int : stableSchur ℤ lam = ∑ ν : d.Partition,
      (stableHsymmBasis ℤ d).repr (stableSchur ℤ lam) ν • stableHsymmPart ℤ ν := by
    conv_lhs => rw [← (stableHsymmBasis ℤ d).sum_repr (stableSchur ℤ lam)]
    refine Finset.sum_congr rfl fun ν _ ↦ by rw [stableHsymmBasis_apply]
  refine stableSymmetricProj_injective_of_le (le_rfl : d ≤ d) (Subtype.ext ?_)
  have h0 := congrArg (fun z ↦ MvPolynomial.map (Int.castRingHom S)
      (stableSymmetricProj ℤ d d z : MvPolynomial (Fin d) ℤ)) hschur_int
  rw [coe_stableSymmetricProj_stableSchur, map_schurPoly, map_sum, Submodule.coe_sum,
    map_sum] at h0
  simp only [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableHsymmPart,
    zsmul_eq_mul, map_mul, map_intCast, map_hsymmPart_poly] at h0
  simpa only [coe_stableSymmetricProj_stableSchur, map_sum, Submodule.coe_sum,
    map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableHsymmPart,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast] using h0

private noncomputable def transformedHLExpansion (S : Type*) [CommRing S] {d : ℕ}
    (μ : d.Partition) (s : S) : stableSymmetricSubmodule S d :=
  ∑ lam : d.Partition, ∑ ν : d.Partition,
    (Polynomial.eval₂ (Int.castRingHom S) s (kostkaFoulkes lam μ) *
      ((stableHsymmBasis ℤ d).repr (stableSchur ℤ lam) ν : S)) •
      stableQGenPartDeg S ν s

private theorem plethysticScaleAlgHom_transformedHL_eq (S : Type*) [CommRing S] {d : ℕ}
    (μ : d.Partition) (s : S) :
    plethysticScaleAlgHom S s (DirectSum.of _ d (stableTransformedHL S μ s)) =
      DirectSum.of _ d (transformedHLExpansion S μ s) := by
  rw [stableTransformedHL_def]
  simp_rw [stableSchur_int_expansion S, Finset.smul_sum, smul_smul, map_sum, DirectSum.of_smul,
    map_smul, plethysticScaleAlgHom_of_stableHsymmPart, ← of_stableQGenPartDeg,
    ← DirectSum.of_smul, ← map_sum]
  rfl

private theorem map_transformedHLExpansion (S' : Type*) [CommRing S'] {d : ℕ}
    (μ : d.Partition) (s' : S') :
    MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom S') s')
        (stableSymmetricProj ℤ[X] d d (transformedHLExpansion ℤ[X] μ Polynomial.X) :
          MvPolynomial (Fin d) ℤ[X]) =
      (stableSymmetricProj S' d d (transformedHLExpansion S' μ s') :
        MvPolynomial (Fin d) S') := by
  simp only [transformedHLExpansion, map_sum, Submodule.coe_sum, map_smul, Submodule.coe_smul,
    coe_stableSymmetricProj_stableQGenPartDeg, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_mul, map_C, map_qGenPartHL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  have hk : Polynomial.eval₂ (Int.castRingHom ℤ[X]) Polynomial.X (kostkaFoulkes lam μ) =
      kostkaFoulkes lam μ := by
    rw [RingHom.ext_int (Int.castRingHom ℤ[X]) Polynomial.C, Polynomial.eval₂_C_X]
  have hc : Polynomial.eval₂ (Int.castRingHom S') s'
      (((stableHsymmBasis ℤ d).repr (stableSchur ℤ lam) ν : ℤ) : ℤ[X]) =
      (((stableHsymmBasis ℤ d).repr (stableSchur ℤ lam) ν : ℤ) : S') := by
    rw [← Polynomial.coe_eval₂RingHom, map_intCast]
  rw [hk, hc, map_intCast]

/-- **Plethystic scaling bridge (universal ring form)**: for any commutative ring `R`, $d \in \N$,
$\mu \vdash d$, and $t \in R$, $Q_\mu(t) = \varphi_t(H_\mu(t))$ in $\Lambda_R$. -/
theorem of_stableHallLittlewoodQ_eq_plethysticScaleAlgHom_of_stableTransformedHL
    (R : Type*) [CommRing R] {d : ℕ} (μ : d.Partition) (t : R) :
    (DirectSum.of _ d (stableHallLittlewoodQ R μ t) : SymmetricFunction R) =
      plethysticScaleAlgHom R t (DirectSum.of _ d (stableTransformedHL R μ t)) := by
  rw [plethysticScaleAlgHom_transformedHL_eq]
  refine congrArg (DirectSum.of _ d) ?_
  refine stableSymmetricProj_injective_of_le (le_rfl : d ≤ d) (Subtype.ext ?_)
  let lhsPoly : MvPolynomial (Fin d) ℤ[X] :=
    (stableSymmetricProj ℤ[X] d d (stableHallLittlewoodQ ℤ[X] μ Polynomial.X) :
      MvPolynomial (Fin d) ℤ[X])
  let rhsPoly : MvPolynomial (Fin d) ℤ[X] :=
    (stableSymmetricProj ℤ[X] d d (transformedHLExpansion ℤ[X] μ Polynomial.X) :
      MvPolynomial (Fin d) ℤ[X])
  have hpoly_eq : lhsPoly = rhsPoly := by
    refine MvPolynomial.ext _ _ fun m ↦ ?_
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    set p : ℤ[X] := (lhsPoly - rhsPoly).coeff m
    let pQ : ℚ[X] := Polynomial.map (Int.castRingHom ℚ) p
    have hinf : Set.Infinite { q : ℚ | pQ.eval q = 0 } := by
      refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (1 : ℚ) / (k + 2 : ℚ))
        fun a b hab ↦ ?_).mono fun q hq ↦ ?_
      · have hpos1 : (a + 2 : ℚ) ≠ 0 := by positivity
        have hpos2 : (b + 2 : ℚ) ≠ 0 := by positivity
        have hab' : (a + 2 : ℚ) = (b + 2 : ℚ) := by field_simp at hab; exact hab.symm
        exact Nat.cast_injective (add_right_cancel hab')
      · obtain ⟨k, rfl⟩ := hq
        set qk : ℚ := (1 : ℚ) / (k + 2 : ℚ)
        have hqk_pos : 0 < qk := by positivity
        have hqk_lt : qk < 1 := by
          dsimp only [qk]; rw [div_lt_one (by positivity)]; linarith
        have hqk_pow (r : ℕ) (hr : r ∈ Finset.Icc 1 d) : 1 - qk ^ r ≠ 0 := by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          exact sub_ne_zero.mpr (pow_lt_one₀ hqk_pos.le hqk_lt (by omega)).ne'
        have hbridge : stableHallLittlewoodQ ℚ μ qk = transformedHLExpansion ℚ μ qk := by
          have h1 := congrArg (fun z : SymmetricFunction ℚ ↦ z d)
            (plethysticScaleAlgHom_transformedHL_eq ℚ μ qk)
          rw [plethysticScaleAlgHom_of, DirectSum.of_eq_same, DirectSum.of_eq_same,
            ← stableHallLittlewoodQ_eq_plethysticScale_stableTransformedHL μ hqk_pow] at h1
          exact h1
        have hmap_lhs : MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) qk)
            lhsPoly = (stableSymmetricProj ℚ d d (stableHallLittlewoodQ ℚ μ qk) :
              MvPolynomial (Fin d) ℚ) := by
          simp only [lhsPoly, coe_stableSymmetricProj_stableHallLittlewoodQ, map_hallLittlewoodQ,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have hmap_eq : MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) qk)
            (lhsPoly - rhsPoly) = 0 := by
          rw [map_sub, hmap_lhs, map_transformedHLExpansion ℚ μ qk, hbridge, sub_self]
        have hcm := congrArg (fun f : MvPolynomial (Fin d) ℚ ↦ f.coeff m) hmap_eq
        rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at hcm
        change pQ.eval qk = 0
        rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
        exact hcm
    have hpQ0 : pQ = 0 := Polynomial.eq_of_infinite_eval_eq pQ 0 (by simpa using hinf)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    have hn := congrArg (fun f : ℚ[X] ↦ f.coeff n) hpQ0
    simpa only [pQ, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
      Int.cast_eq_zero] using hn
  have hspec := congrArg
    (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t)) hpoly_eq
  rw [map_transformedHLExpansion R μ t] at hspec
  simpa only [lhsPoly, coe_stableSymmetricProj_stableHallLittlewoodQ, map_hallLittlewoodQ,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hspec

end OrthogonalityAndBridge

section CauchyIdentity

private theorem map_hpoly_int {σ S : Type*} [Fintype σ] [DecidableEq σ] [CommRing S]
    (f : ℤ →+* S) (n : ℕ) : MvPolynomial.map f (hsymm σ ℤ n) = hsymm σ S n := by
  simp only [MvPolynomial.map_hsymm]

private theorem trace_hsymm_msymm {S : Type*} [CommRing S] [Algebra ℚ S] (d : ℕ)
    (L₁ L₂ : stableSymmetricSubmodule ℚ d →ₗ[ℚ] S) :
    ∑ μ : d.Partition, L₁ (stableHsymmPart ℚ μ) * L₂ (stableMsymm ℚ μ) =
      ∑ ρ : d.Partition, (zPart ρ : ℚ)⁻¹ •
        (L₁ (stablePsumPartBases ℚ ρ) * L₂ (stablePsumPartBases ℚ ρ)) := by
  have hp_msymm (ρ : d.Partition) :
      stablePsumPartBases ℚ ρ = ∑ μ : d.Partition,
        stableHallInner ℚ d (stableHsymmPart ℚ μ) (stablePsumPartBases ℚ ρ) • stableMsymm ℚ μ := by
    conv_lhs => rw [← (stableMsymmBasis ℚ d).sum_repr (stablePsumPartBases ℚ ρ)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [stableMsymmBasis_apply, stableHallInner_stableHsymmPart_left]
  have hh_psum (μ : d.Partition) :
      stableHsymmPart ℚ μ = ∑ ρ : d.Partition,
        ((zPart ρ : ℚ)⁻¹ * stableHallInner ℚ d (stableHsymmPart ℚ μ) (stablePsumPartBases ℚ ρ)) •
          stablePsumPartBases ℚ ρ := by
    conv_lhs => rw [← (stablePsumBasis ℚ d).sum_repr (stableHsymmPart ℚ μ)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [stablePsumBasis_apply]
    congr 1
    have hpair := stableHallInner_stableHsymmPart_left (R := ℚ) μ (stablePsumPartBases ℚ ρ)
    have hinner : stableHallInner ℚ d (stableHsymmPart ℚ μ) (stablePsumPartBases ℚ ρ) =
        (stablePsumBasis ℚ d).repr (stableHsymmPart ℚ μ) ρ * (zPart ρ : ℚ) := by
      conv_lhs => rw [← (stablePsumBasis ℚ d).sum_repr (stableHsymmPart ℚ μ)]
      rw [LinearMap.map_sum₂]
      simp_rw [LinearMap.map_smul₂, smul_eq_mul, stablePsumBasis_apply,
        stableHallInner_stablePsumPart]
      refine (Finset.sum_eq_single ρ (fun ξ _ hξ ↦ by rw [ite_eq_right hξ, mul_zero])
        (fun h ↦ absurd (mem_univ ρ) h)).trans (by rw [ite_eq_left rfl])
    have hz : (zPart ρ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
    rw [hinner, mul_comm _ (zPart ρ : ℚ), ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  calc ∑ μ : d.Partition, L₁ (stableHsymmPart ℚ μ) * L₂ (stableMsymm ℚ μ)
      = ∑ μ : d.Partition, (∑ ρ : d.Partition,
          ((zPart ρ : ℚ)⁻¹ * stableHallInner ℚ d (stableHsymmPart ℚ μ) (stablePsumPartBases ℚ ρ)) •
            L₁ (stablePsumPartBases ℚ ρ)) * L₂ (stableMsymm ℚ μ) := by
        refine Finset.sum_congr rfl fun μ _ ↦ congrArg (· * _) ?_
        conv_lhs => rw [hh_psum μ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul]
    _ = ∑ μ : d.Partition, ∑ ρ : d.Partition,
          (zPart ρ : ℚ)⁻¹ • (L₁ (stablePsumPartBases ℚ ρ) *
            (stableHallInner ℚ d (stableHsymmPart ℚ μ) (stablePsumPartBases ℚ ρ) •
              L₂ (stableMsymm ℚ μ))) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        simp only [Algebra.smul_def, map_mul]
        ring
    _ = ∑ ρ : d.Partition, (zPart ρ : ℚ)⁻¹ •
          (L₁ (stablePsumPartBases ℚ ρ) * L₂ (stablePsumPartBases ℚ ρ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [← Finset.smul_sum, ← Finset.mul_sum]
        simp_rw [← map_smul]
        rw [← map_sum, ← hp_msymm ρ]

private theorem aeval_aeval_eq {σ₁ σ₂ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : σ₂ → A) (g : σ₁ → MvPolynomial σ₂ R) (p : MvPolynomial σ₁ R) :
    aeval f (aeval g p) = aeval (fun i ↦ aeval f (g i)) p := by
  change ((aeval f).comp (aeval g)) p = aeval (fun i ↦ aeval f (g i)) p
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp) p

private theorem aeval_qGenHL_univ {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {m n : ℕ} (u : Fin m → S) (v : Fin n → S) (d : ℕ) (t : R) :
    aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (qGenHL (Fin m × Fin n) R d t) =
      aeval (Sum.elim u v) (aeval (fun p : Fin m × Fin n ↦
        (X (Sum.inl p.1) : MvPolynomial (Fin m ⊕ Fin n) R) * X (Sum.inr p.2))
          (qGenHL (Fin m × Fin n) R d t)) := by
  rw [aeval_aeval_eq]
  refine congrArg (fun f ↦ aeval f (qGenHL (Fin m × Fin n) R d t)) (funext fun p ↦ ?_)
  simp [map_mul, aeval_X]

private theorem stableHsymm_eq_sum_zPart_inv_stablePsumPart (d : ℕ) :
    stableHsymm ℚ d = ∑ ρ : d.Partition, (zPart ρ : ℚ)⁻¹ • stablePsumPartBases ℚ ρ := by
  refine stableSymmetricProj_injective_of_le (le_rfl : d ≤ d) (Subtype.ext ?_)
  rw [coe_stableSymmetricProj_stableHsymm, map_sum, Submodule.coe_sum]
  simp_rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stablePsumPart_bases]
  have hdual := sum_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart (σ := Fin d) (τ := Fin 1)
    (R := ℚ) (S := MvPolynomial (Fin d) ℚ) (X : Fin d → MvPolynomial (Fin d) ℚ)
    (fun _ ↦ 1) d
  have h1 (ρ : d.Partition) : aeval (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin d) ℚ))
      (psumPart (Fin 1) ℚ ρ) = 1 := by
    simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
    simp [psum]
  have h2 : aeval (fun p : Fin d × Fin 1 ↦ (X p.1 : MvPolynomial (Fin d) ℚ) * 1)
      (hsymm (Fin d × Fin 1) ℚ d) = hsymm (Fin d) ℚ d := by
    let e : Fin d × Fin 1 ≃ Fin d := ⟨Prod.fst, fun i ↦ (i, 0),
      fun ⟨i, j⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 j), fun _ ↦ rfl⟩
    have hcomp : (fun p : Fin d × Fin 1 ↦ (X p.1 : MvPolynomial (Fin d) ℚ) * 1) =
        (X : Fin d → MvPolynomial (Fin d) ℚ) ∘ e := funext fun p ↦ mul_one _
    rw [hcomp, ← aeval_rename, rename_hsymm, aeval_X_left, AlgHom.id_apply]
  simp only [mul_one] at hdual h2
  simp_rw [h1, mul_one, eq_ratCast, Rat.cast_id] at hdual
  rw [h2] at hdual
  refine hdual.symm.trans (Finset.sum_congr rfl fun ρ _ ↦ ?_)
  rw [aeval_X_left, AlgHom.id_apply]

private theorem aeval_qGenHL_prod_eq_sum_psumPart {S : Type*} [CommRing S] [Algebra ℚ S]
    {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) (t : ℚ) :
    aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (qGenHL (Fin m × Fin n) ℚ d t) =
      ∑ ρ : d.Partition, ((zPart ρ : ℚ)⁻¹ * zPartDeformedFactor ρ t) •
        (aeval u (psumPart (Fin m) ℚ ρ) * aeval v (psumPart (Fin n) ℚ ρ)) := by
  let N := Fintype.card (Fin m × Fin n)
  let e : Fin N ≃ Fin m × Fin n := (Fintype.equivFin (Fin m × Fin n)).symm
  let Ψ : SymmetricFunction ℚ →ₐ[ℚ] S :=
    (aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2)).comp
      ((rename (R := ℚ) e).comp (SymmetricFunction.specialization ℚ N))
  have hspecQ : SymmetricFunction.specialization ℚ N (stableQGen ℚ d t) =
      qGenHL (Fin N) ℚ d t := by
    rw [stableQGen_def, qGenHL_def, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_mul, SymmetricFunction.specialization_of,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableEsymm,
      coe_stableSymmetricProj_stableHsymm]
  have hrenQ : rename (R := ℚ) e (qGenHL (Fin N) ℚ d t) = qGenHL (Fin m × Fin n) ℚ d t := by
    simp only [qGenHL_def, map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      rename_C, rename_esymm, rename_hsymm]
  have hΨQ : Ψ (stableQGen ℚ d t) =
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (qGenHL (Fin m × Fin n) ℚ d t) := by
    dsimp only [Ψ]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hspecQ, hrenQ]
  have hΨp (ρ : d.Partition) :
      Ψ (DirectSum.of _ d (stablePsumPartBases ℚ ρ)) =
        aeval u (psumPart (Fin m) ℚ ρ) * aeval v (psumPart (Fin n) ℚ ρ) := by
    have hsp : SymmetricFunction.specialization ℚ N (DirectSum.of _ d (stablePsumPartBases ℚ ρ)) =
        psumPart (Fin N) ℚ ρ := by
      rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stablePsumPart_bases]
    have hren : rename (R := ℚ) e (psumPart (Fin N) ℚ ρ) = psumPart (Fin m × Fin n) ℚ ρ := by
      simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def, psum, map_sum,
        map_pow, rename_X]
      congr 1
      refine Multiset.map_congr rfl fun k _ ↦ e.sum_comp (fun x ↦ X x ^ k)
    dsimp only [Ψ]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hsp, hren]
    change aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (psumPart (Fin m × Fin n) ℚ ρ) = _
    simp only [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def,
      ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ ?_)
    rw [psum, psum, psum, map_sum, map_sum, map_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, mul_pow]
  have hid := congrArg (fun z ↦ Ψ (plethysticScaleAlgHom ℚ t (DirectSum.of _ d z)))
    (stableHsymm_eq_sum_zPart_inv_stablePsumPart d)
  rw [plethysticScaleAlgHom_of_stableHsymm, hΨQ, map_sum, map_sum, map_sum] at hid
  rw [hid]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [DirectSum.of_smul, map_smul, map_smul, plethysticScaleAlgHom_of_stablePsumPart,
    map_smul, hΨp ρ, smul_smul, mul_comm]

private theorem map_aeval_poly {σ₁ σ₂ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : σ₁ → MvPolynomial σ₂ R) (p : MvPolynomial σ₁ R) :
    MvPolynomial.map φ (aeval g p) =
      aeval (fun i ↦ MvPolynomial.map φ (g i)) (MvPolynomial.map φ p) := by
  change ((MvPolynomial.map φ).comp (aeval g).toRingHom) p =
    ((aeval (fun i ↦ MvPolynomial.map φ (g i))).toRingHom.comp (MvPolynomial.map φ)) p
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)) p
  · simp
  · simp

private theorem map_sum_qGenPartHL_msymm {S' : Type*} [CommRing S'] {m n d : ℕ} (s' : S') :
    MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom S') s')
        (∑ μ : d.Partition,
          aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
              (qGenPartHL (Fin m) ℤ[X] μ Polynomial.X) *
            aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
              (msymm (Fin n) ℤ[X] μ)) =
      ∑ μ : d.Partition,
        aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) S'))
            (qGenPartHL (Fin m) S' μ s') *
          aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) S'))
            (msymm (Fin n) S' μ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, map_aeval_poly, map_aeval_poly, map_qGenPartHL, map_msymm_poly]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_X]

private theorem map_rhs_qGenHL {S' : Type*} [CommRing S'] {m n d : ℕ} (s' : S') :
    MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom S') s')
        (aeval (fun p : Fin m × Fin n ↦
            (X (Sum.inl p.1) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]) * X (Sum.inr p.2))
          (qGenHL (Fin m × Fin n) ℤ[X] d Polynomial.X)) =
      aeval (fun p : Fin m × Fin n ↦
          (X (Sum.inl p.1) : MvPolynomial (Fin m ⊕ Fin n) S') * X (Sum.inr p.2))
        (qGenHL (Fin m × Fin n) S' d s') := by
  rw [map_aeval_poly, map_qGenHL]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_mul, map_X]

/-- **Generating Cauchy identity for $(q_\mu(x; t), m_\mu(y))$**: for any commutative ring `R`,
commutative `R`-algebra `S`, $t \in R$, and alphabets $u : \mathrm{Fin}\, m \to S$,
$v : \mathrm{Fin}\, n \to S$,
$$\sum_{\mu \vdash d} q_\mu(u; t)\, m_\mu(v) = q_d(u v; t).$$ -/
theorem sum_aeval_qGenPartHL_mul_aeval_msymm {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) (t : R) :
    ∑ μ : d.Partition, aeval u (qGenPartHL (Fin m) R μ t) * aeval v (msymm (Fin n) R μ) =
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (qGenHL (Fin m × Fin n) R d t) := by
  let lhsU : MvPolynomial (Fin m ⊕ Fin n) ℤ[X] := ∑ μ : d.Partition,
    aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
        (qGenPartHL (Fin m) ℤ[X] μ Polynomial.X) *
      aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
        (msymm (Fin n) ℤ[X] μ)
  let rhsU : MvPolynomial (Fin m ⊕ Fin n) ℤ[X] :=
    aeval (fun p : Fin m × Fin n ↦
        (X (Sum.inl p.1) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]) * X (Sum.inr p.2))
      (qGenHL (Fin m × Fin n) ℤ[X] d Polynomial.X)
  have hrat (k : ℕ) :
      MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (k : ℚ)) lhsU =
        MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (k : ℚ)) rhsU := by
    rw [map_sum_qGenPartHL_msymm (m := m) (n := n) (d := d) (k : ℚ),
      map_rhs_qGenHL (m := m) (n := n) (d := d) (k : ℚ)]
    let uQ : Fin m → MvPolynomial (Fin m ⊕ Fin n) ℚ := fun i ↦ X (Sum.inl i)
    let vQ : Fin n → MvPolynomial (Fin m ⊕ Fin n) ℚ := fun j ↦ X (Sum.inr j)
    let L₁ : stableSymmetricSubmodule ℚ d →ₗ[ℚ] MvPolynomial (Fin m ⊕ Fin n) ℚ :=
      ((aeval uQ).toLinearMap.comp (Submodule.subtype _)).comp
        ((stableSymmetricProj ℚ d m).comp (plethysticScale ℚ d (k : ℚ)))
    let L₂ : stableSymmetricSubmodule ℚ d →ₗ[ℚ] MvPolynomial (Fin m ⊕ Fin n) ℚ :=
      ((aeval vQ).toLinearMap.comp (Submodule.subtype _)).comp (stableSymmetricProj ℚ d n)
    have htr := trace_hsymm_msymm d L₁ L₂
    have hL1h (μ : d.Partition) :
        L₁ (stableHsymmPart ℚ μ) = aeval uQ (qGenPartHL (Fin m) ℚ μ (k : ℚ)) := by
      simp only [L₁, LinearMap.comp_apply, Submodule.coe_subtype, plethysticScale_stableHsymmPart,
        coe_stableSymmetricProj_stableQGenPartDeg, AlgHom.toLinearMap_apply]
    have hL2m (μ : d.Partition) : L₂ (stableMsymm ℚ μ) = aeval vQ (msymm (Fin n) ℚ μ) := by
      simp only [L₂, LinearMap.comp_apply, Submodule.coe_subtype,
        coe_stableSymmetricProj_stableMsymm, AlgHom.toLinearMap_apply]
    have hL1p (ρ : d.Partition) : L₁ (stablePsumPartBases ℚ ρ) =
        zPartDeformedFactor ρ (k : ℚ) • aeval uQ (psumPart (Fin m) ℚ ρ) := by
      simp only [L₁, LinearMap.comp_apply, plethysticScale_stablePsumPart, map_smul,
        Submodule.coe_subtype, coe_stableSymmetricProj_stablePsumPart_bases,
        AlgHom.toLinearMap_apply]
    have hL2p (ρ : d.Partition) :
        L₂ (stablePsumPartBases ℚ ρ) = aeval vQ (psumPart (Fin n) ℚ ρ) := by
      simp only [L₂, LinearMap.comp_apply, Submodule.coe_subtype,
        coe_stableSymmetricProj_stablePsumPart_bases, AlgHom.toLinearMap_apply]
    simp_rw [hL1h, hL2m, hL1p, hL2p, smul_mul_assoc, smul_smul] at htr
    exact htr.trans (aeval_qGenHL_prod_eq_sum_psumPart uQ vQ (k : ℚ)).symm
  have huniv : lhsU = rhsU := by
    refine MvPolynomial.ext _ _ fun mon ↦ ?_
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    set p : ℤ[X] := (lhsU - rhsU).coeff mon
    let pQ : ℚ[X] := Polynomial.map (Int.castRingHom ℚ) p
    have hinf : Set.Infinite { q : ℚ | pQ.eval q = 0 } :=
      (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (k : ℚ))
        fun a b hab ↦ Nat.cast_injective hab).mono fun q hq ↦ by
        obtain ⟨k, rfl⟩ := hq
        have hcm := congrArg (fun f : MvPolynomial (Fin m ⊕ Fin n) ℚ ↦ f.coeff mon) (hrat k)
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, ← sub_eq_zero, ← map_sub,
          ← MvPolynomial.coeff_sub] at hcm
        change pQ.eval (k : ℚ) = 0
        rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
        exact hcm
    have hpQ0 : pQ = 0 := Polynomial.eq_of_infinite_eval_eq pQ 0 (by simpa using hinf)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun deg ↦ ?_)
    have hd := congrArg (fun f : ℚ[X] ↦ f.coeff deg) hpQ0
    simpa only [pQ, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
      Int.cast_eq_zero] using hd
  have hspec := congrArg (fun z ↦ aeval (Sum.elim u v)
      (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t) z)) huniv
  rw [map_sum_qGenPartHL_msymm (m := m) (n := n) (d := d) t,
    map_rhs_qGenHL (m := m) (n := n) (d := d) t, map_sum] at hspec
  simp only [map_mul, aeval_aeval_eq, aeval_X, Sum.elim_inl, Sum.elim_inr] at hspec
  exact hspec

private theorem map_sum_hlQP {S' : Type*} [CommRing S'] {m n d : ℕ} (s' : S') :
    MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom S') s')
        (∑ μ : d.Partition,
          aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
              (hallLittlewoodQ ℤ[X] m (ofPartition μ) Polynomial.X) *
            aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
              (hallLittlewoodP ℤ[X] n (ofPartition μ) Polynomial.X)) =
      ∑ μ : d.Partition,
        aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) S'))
            (hallLittlewoodQ S' m (ofPartition μ) s') *
          aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) S'))
            (hallLittlewoodP S' n (ofPartition μ) s') := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_mul, map_aeval_poly, map_aeval_poly, map_hallLittlewoodQ, map_hallLittlewoodP]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_X]

/-- **Hall–Littlewood Cauchy identity (degree-`d` form)**: for any commutative ring `R`,
commutative `R`-algebra `S`, $t \in R$, and alphabets $u : \mathrm{Fin}\, m \to S$,
$v : \mathrm{Fin}\, n \to S$,
$$\sum_{\mu \vdash d} Q_\mu(u; t)\, P_\mu(v; t) = q_d(u v; t).$$ -/
theorem sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n d : ℕ} (u : Fin m → S) (v : Fin n → S) (t : R) :
    ∑ μ : d.Partition, aeval u (hallLittlewoodQ R m (ofPartition μ) t) *
        aeval v (hallLittlewoodP R n (ofPartition μ) t) =
      aeval (fun p : Fin m × Fin n ↦ u p.1 * v p.2) (qGenHL (Fin m × Fin n) R d t) := by
  let lhsU : MvPolynomial (Fin m ⊕ Fin n) ℤ[X] := ∑ μ : d.Partition,
    aeval (fun i ↦ (X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
        (hallLittlewoodQ ℤ[X] m (ofPartition μ) Polynomial.X) *
      aeval (fun j ↦ (X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]))
        (hallLittlewoodP ℤ[X] n (ofPartition μ) Polynomial.X)
  let rhsU : MvPolynomial (Fin m ⊕ Fin n) ℤ[X] :=
    aeval (fun p : Fin m × Fin n ↦
        (X (Sum.inl p.1) : MvPolynomial (Fin m ⊕ Fin n) ℤ[X]) * X (Sum.inr p.2))
      (qGenHL (Fin m × Fin n) ℤ[X] d Polynomial.X)
  have hrat_q (q : ℚ) (hq : ∀ r ∈ Finset.Icc 1 d, 1 - q ^ r ≠ 0) :
      MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) q) lhsU =
        MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) q) rhsU := by
    rw [map_sum_hlQP (m := m) (n := n) (d := d) q, map_rhs_qGenHL (m := m) (n := n) (d := d) q]
    let uQ : Fin m → MvPolynomial (Fin m ⊕ Fin n) ℚ := fun i ↦ X (Sum.inl i)
    let vQ : Fin n → MvPolynomial (Fin m ⊕ Fin n) ℚ := fun j ↦ X (Sum.inr j)
    have hQ (μ : d.Partition) :
        aeval uQ (hallLittlewoodQ ℚ m (ofPartition μ) q) =
          ∑ ρ : d.Partition,
            (Polynomial.eval₂ (Int.castRingHom ℚ) q (greenPoly μ ρ) / (zPart ρ : ℚ) *
              zPartDeformedFactor ρ q) • aeval uQ (psumPart (Fin m) ℚ ρ) := by
      have h1 := congrArg (fun f : stableSymmetricSubmodule ℚ d ↦
          aeval uQ (stableSymmetricProj ℚ d m f : MvPolynomial (Fin m) ℚ))
        (stableHallLittlewoodQ_eq_plethysticScale_stableTransformedHL μ hq)
      rw [coe_stableSymmetricProj_stableHallLittlewoodQ,
        plethysticTransformedHL_eq_sum_greenPoly_smul_stablePsumPart μ hq, map_sum,
        Submodule.coe_sum, map_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stablePsumPart_bases, map_smul,
        zPartDeformed_def, Algebra.smul_def, Algebra.smul_def]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      congr 1
      congr 1
      ring
    have hp (ρ : d.Partition) :
        ∑ μ : d.Partition, Polynomial.eval₂ (Int.castRingHom ℚ) q (greenPoly μ ρ) •
            aeval vQ (hallLittlewoodP ℚ n (ofPartition μ) q) =
          aeval vQ (psumPart (Fin n) ℚ ρ) := by
      have h1 := congrArg (fun f : stableSymmetricSubmodule ℚ d ↦
          aeval vQ (stableSymmetricProj ℚ d n f : MvPolynomial (Fin n) ℚ))
        (stablePsumPart_eq_sum_greenPoly_smul_stableHallLittlewoodP (R := ℚ) ρ q)
      rw [coe_stableSymmetricProj_stablePsumPart_bases, map_sum, Submodule.coe_sum, map_sum] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableHallLittlewoodP, map_smul]
    calc ∑ μ : d.Partition, aeval uQ (hallLittlewoodQ ℚ m (ofPartition μ) q) *
            aeval vQ (hallLittlewoodP ℚ n (ofPartition μ) q)
        = ∑ μ : d.Partition, (∑ ρ : d.Partition,
            (Polynomial.eval₂ (Int.castRingHom ℚ) q (greenPoly μ ρ) / (zPart ρ : ℚ) *
              zPartDeformedFactor ρ q) • aeval uQ (psumPart (Fin m) ℚ ρ)) *
            aeval vQ (hallLittlewoodP ℚ n (ofPartition μ) q) :=
          Finset.sum_congr rfl fun μ _ ↦ congrArg (· * _) (hQ μ)
      _ = ∑ μ : d.Partition, ∑ ρ : d.Partition,
            ((zPart ρ : ℚ)⁻¹ * zPartDeformedFactor ρ q) •
              (aeval uQ (psumPart (Fin m) ℚ ρ) *
                (Polynomial.eval₂ (Int.castRingHom ℚ) q (greenPoly μ ρ) •
                  aeval vQ (hallLittlewoodP ℚ n (ofPartition μ) q))) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          simp only [Algebra.smul_def, map_mul, div_eq_inv_mul]
          ring
      _ = ∑ ρ : d.Partition, ((zPart ρ : ℚ)⁻¹ * zPartDeformedFactor ρ q) •
            (aeval uQ (psumPart (Fin m) ℚ ρ) * aeval vQ (psumPart (Fin n) ℚ ρ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [← Finset.smul_sum, ← Finset.mul_sum, hp ρ]
      _ = aeval (fun p : Fin m × Fin n ↦ uQ p.1 * vQ p.2) (qGenHL (Fin m × Fin n) ℚ d q) :=
          (aeval_qGenHL_prod_eq_sum_psumPart uQ vQ q).symm
  have huniv : lhsU = rhsU := by
    refine MvPolynomial.ext _ _ fun mon ↦ ?_
    rw [← sub_eq_zero, ← MvPolynomial.coeff_sub]
    set p : ℤ[X] := (lhsU - rhsU).coeff mon
    let pQ : ℚ[X] := Polynomial.map (Int.castRingHom ℚ) p
    have hinf : Set.Infinite { q : ℚ | pQ.eval q = 0 } :=
      (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (1 : ℚ) / (k + 2 : ℚ))
        fun a b hab ↦ by
          have hpos1 : (a + 2 : ℚ) ≠ 0 := by positivity
          have hpos2 : (b + 2 : ℚ) ≠ 0 := by positivity
          have hab' : (a + 2 : ℚ) = (b + 2 : ℚ) := by field_simp at hab; exact hab.symm
          exact Nat.cast_injective (add_right_cancel hab')).mono fun q hq ↦ by
        obtain ⟨k, rfl⟩ := hq
        set qk : ℚ := (1 : ℚ) / (k + 2 : ℚ)
        have hqk_pos : 0 < qk := by positivity
        have hqk_lt : qk < 1 := by dsimp only [qk]; rw [div_lt_one (by positivity)]; linarith
        have hqk_pow (r : ℕ) (hr : r ∈ Finset.Icc 1 d) : 1 - qk ^ r ≠ 0 := by
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          exact sub_ne_zero.mpr (pow_lt_one₀ hqk_pos.le hqk_lt (by omega)).ne'
        have hcm := congrArg (fun f : MvPolynomial (Fin m ⊕ Fin n) ℚ ↦ f.coeff mon)
          (hrat_q qk hqk_pow)
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, ← sub_eq_zero, ← map_sub,
          ← MvPolynomial.coeff_sub] at hcm
        change pQ.eval qk = 0
        rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
        exact hcm
    have hpQ0 : pQ = 0 := Polynomial.eq_of_infinite_eval_eq pQ 0 (by simpa using hinf)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun deg ↦ ?_)
    have hd := congrArg (fun f : ℚ[X] ↦ f.coeff deg) hpQ0
    simpa only [pQ, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
      Int.cast_eq_zero] using hd
  have hspec := congrArg (fun z ↦ aeval (Sum.elim u v)
      (MvPolynomial.map (Polynomial.eval₂RingHom (Int.castRingHom R) t) z)) huniv
  rw [map_sum_hlQP (m := m) (n := n) (d := d) t,
    map_rhs_qGenHL (m := m) (n := n) (d := d) t, map_sum] at hspec
  simp only [map_mul, aeval_aeval_eq, aeval_X, Sum.elim_inl, Sum.elim_inr] at hspec
  exact hspec

private theorem mk_aeval_qGenHL' {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] [CommRing S] [Algebra R S] (y : σ → S) (t : R) :
    PowerSeries.mk (fun d ↦ aeval y (qGenHL σ R d t)) =
      (∏ j : σ, (1 - PowerSeries.C (algebraMap R S t * y j) * PowerSeries.X)) *
        (∏ j : σ, PowerSeries.mk fun b ↦ y j ^ b) := by
  set t' : S := algebraMap R S t
  have hes : (∏ j : σ, (1 - PowerSeries.C (t' * y j) * PowerSeries.X)) =
      PowerSeries.mk fun a ↦ (-t') ^ a * aeval y (esymm σ R a) := by
    have hmap := congrArg
      (PowerSeries.map (aeval (fun j ↦ t' * y j) : MvPolynomial σ S →ₐ[S] S).toRingHom)
      (mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := σ) S)
    ext a
    have ha := congrArg (PowerSeries.coeff a) hmap
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_mul, map_pow, map_neg, map_one,
      map_prod, map_sub, PowerSeries.map_C, PowerSeries.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X] at ha
    simp_rw [← (PowerSeries.C (R := S)).map_mul] at ha
    have he : aeval (fun j ↦ t' * y j) (esymm σ S a) = t' ^ a * aeval y (esymm σ R a) := by
      simp only [esymm, map_sum, map_prod, aeval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]
    rw [he] at ha
    rw [ha.symm, PowerSeries.coeff_mk, neg_pow, neg_pow t' a]
    ring
  rw [hes, ← mk_aeval_hsymm_eq_prod_mk_pow (R := R) y]
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, qGenHL_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [PowerSeries.coeff_mk, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    map_mul, aeval_C, map_pow, map_neg]
  ring

/-- **Hall–Littlewood Cauchy identity (power-series form)**:
$$\sum_{d \ge 0} \Bigl(\sum_{\mu \vdash d} Q_\mu(u; t)\, P_\mu(v; t)\Bigr) X^d
= \prod_{i=1}^m \prod_{j=1}^n (1 - t u_i v_j X) \cdot
\prod_{i=1}^m \prod_{j=1}^n \Bigl(\sum_{b \ge 0} (u_i v_j)^b X^b\Bigr).$$ -/
theorem mk_sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {m n : ℕ} (u : Fin m → S) (v : Fin n → S) (t : R) :
    PowerSeries.mk (fun d ↦ ∑ μ : d.Partition,
        aeval u (hallLittlewoodQ R m (ofPartition μ) t) *
          aeval v (hallLittlewoodP R n (ofPartition μ) t)) =
      (∏ i : Fin m, ∏ j : Fin n,
          (1 - PowerSeries.C (algebraMap R S t * (u i * v j)) * PowerSeries.X)) *
        (∏ i : Fin m, ∏ j : Fin n, PowerSeries.mk fun b ↦ (u i * v j) ^ b) := by
  simp_rw [sum_aeval_hallLittlewoodQ_mul_hallLittlewoodP u v t, mk_aeval_qGenHL',
    Fintype.prod_prod_type]

end CauchyIdentity

end HallLittlewood
