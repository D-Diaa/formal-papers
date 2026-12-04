/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPrimitivityBase
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Multi-Eigenform Congruence-Ideal Transfer and $\mathbb{Z}_{11}$ Realizations for Siegel Forms

Builds on `SiegelPrimitivityBase` to prove unconditional multi-eigenform congruence-depth transfer
over finite free DVR extensions without rank-$1$ localization shortcuts or synthetic remainder
traces, together with closed $0$-hypothesis $\mathbb{Z}_{11}$ ground realizations (`e = 1, 2`,
cyclic and rank-$2$ multi-eigenform lattices) and a non-primitive sharpness counterexample,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional Multi-Eigenform Decomposition Transfer (`e ≤ ∑ i, m_i`)**:
   whenever a reduced cuspidal Hecke algebra `𝕋_cusp` embeds injectively into a finite product
   `∏_{i : Fin r} 𝒪_ext i` of finite free DVR extensions `𝒪_ext i / 𝒪` and admits a surjective
   congruence homomorphism `φ̄ : 𝕋_cusp →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})`, Cayley--Hamilton
   determinant colengths extract exact congruence exponents `k : Fin r → ℕ` and strictly finite
   `𝒪`-colength depths `m : Fin r → ℕ` (`Module.length 𝒪 (𝒪_ext i ⧸ 𝔪_i ^ k i) = m i < ⊤`)
   satisfying `e ≤ ∑ i : Fin r, m i`. Specializes directly to the split case `𝒪_ext i = 𝒪` and
   composes end-to-end with `siegelPrim_eisenstein_congruence_depth`.
2. **Concrete $\mathbb{Z}_{11}$ Ground Realizations (`e = 1, 2`) and Primitivity Sharpness**:
   exhibits closed $0$-hypothesis realizations on `ℤ_[11]` for `e = 1, 2` (both cyclic and rank-$2$
   multi-eigenform cuspidal lattices where `m_1 = 1 < 2`, `m_2 = 1 < 2`, and `2 ≤ 1 + 1` is sharp)
   plus sharpness showing non-primitive `E = ϖ • E₀` collapses the congruence (`f̄ = 0`,
   `m_1 = 0 < 1 = e`).

## Main definitions

* `siegelPrimCyclicCt`, `siegelPrimCyclicOp`: constant-term projection and integral Hecke
  operator on the rank-$2$ cyclic test lattice `𝒪 × 𝒪`.
* `siegelPrimRankTwoCt`, `siegelPrimRankTwoOp`: constant-term projection and integral Hecke
  operator on the rank-$3$ multi-eigenform test lattice `𝒪 × 𝒪 × 𝒪` with two distinct cuspidal
  eigenforms of individual depth `1` summing to `2`.
* `siegelPrimNonPrimOp`: integral Hecke operator witnessing congruence collapse without
  primitivity.

## Main results

* `siegelPrim_multiEigenform_depth_bound`, `siegelPrim_multiEigenform_split_depth_bound`:
  unconditional multi-eigenform decomposition transfer `e ≤ ∑ i, m_i` over finite free DVR
  extensions with strict `< ⊤` colength certification.
* `siegelPrim_eisenstein_to_multiEigenform_bound`: end-to-end composition from primitive
  Eisenstein eigenform `E ∈ M \ ϖ M` with `ct E ∈ (ϖ ^ e)` to multi-eigenform depth bound
  `e ≤ ∑ i, m_i`.
* `siegelPrim_ground_cyclic_z11`, `siegelPrim_ground_rank2_z11`,
  `siegelPrim_sharpness_nonPrimitive_collapse`,
  `siegelPrim_sharpness_nonPrimitive_collapse_z11`: concrete `ℤ_[11]` realizations for `e = 1, 2`
  and non-primitive sharpness counterexamples.

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. Éc. Norm. Supér.
  (4) **19** (1986), 231--273.
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525.
* J. Bellaïche and G. Chenevier, *Families of Galois Representations and Selmer Groups*,
  Astérisque **324**, Société Mathématique de France, Paris, 2009.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse Math. Grenzgeb.
  (3) **22**, Springer, Berlin, 1990.
-/

public section

noncomputable section

open IsDiscreteValuationRing
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Unconditional Multi-Eigenform Decomposition Transfer (`e ≤ ∑ i, m_i`) -/

section MultiEigenformTransfer

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]

private theorem dvr_extension_residue_length_lt_top {S : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra 𝒪 S] [Module.Finite 𝒪 S] [Module.Free 𝒪 S]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) < ⊤ ∧
      algebraMap 𝒪 S ϖ ≠ 0 := by
  set d := Module.finrank 𝒪 S
  let b : Module.Basis (Fin d) 𝒪 S := Module.finBasis 𝒪 S
  let pIdeal : Ideal 𝒪 := Ideal.span {ϖ}
  have hp_max : IsLocalRing.maximalIdeal 𝒪 = pIdeal :=
    (irreducible_iff_uniformizer ϖ).mp hϖ
  let toPi : S →ₗ[𝒪] (Fin d → (𝒪 ⧸ pIdeal)) :=
    { toFun := fun s j ↦ Ideal.Quotient.mk pIdeal (b.repr s j)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by
        ext j
        change Ideal.Quotient.mk pIdeal (b.repr (r • x) j) =
          Ideal.Quotient.mk pIdeal r * Ideal.Quotient.mk pIdeal (b.repr x j)
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul] }
  have htoPi_surj : Function.Surjective toPi := fun q ↦ by
    let v : Fin d → 𝒪 := fun j ↦ Quotient.out (q j)
    refine ⟨b.equivFun.symm v, ?_⟩
    ext j
    change Ideal.Quotient.mk pIdeal (b.repr (b.equivFun.symm v) j) = q j
    have hv_eq : b.repr (b.equivFun.symm v) j = v j := by
      change b.equivFun (b.equivFun.symm v) j = v j
      rw [LinearEquiv.apply_symm_apply]
    rw [hv_eq]
    exact Ideal.Quotient.mk_out (q j)
  have hker_toPi : LinearMap.ker toPi =
      (Ideal.span {algebraMap 𝒪 S ϖ}).restrictScalars 𝒪 := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · intro hx0
      have hcoord : ∀ j : Fin d, b.repr x j ∈ pIdeal := fun j ↦
        (Ideal.Quotient.eq_zero_iff_mem).mp (congrFun hx0 j)
      let w : Fin d → 𝒪 := fun j ↦ (Ideal.mem_span_singleton.mp (hcoord j)).choose
      have hw : ∀ j : Fin d, b.repr x j = ϖ * w j := fun j ↦
        (Ideal.mem_span_singleton.mp (hcoord j)).choose_spec
      refine ⟨b.equivFun.symm w, ?_⟩
      have hx_sum : x = ∑ j : Fin d, b.repr x j • b j := (b.sum_repr x).symm
      have hy_sum : b.equivFun.symm w = ∑ j : Fin d, w j • b j := by
        rw [Module.Basis.equivFun_symm_apply]
      rw [hx_sum, hy_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw j, mul_smul, Algebra.smul_def]
    · rintro ⟨y, rfl⟩
      ext j
      change Ideal.Quotient.mk pIdeal (b.repr (algebraMap 𝒪 S ϖ * y) j) = 0
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨b.repr y j, rfl⟩
  let mkO : S →ₗ[𝒪] (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) :=
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {algebraMap 𝒪 S ϖ})).toLinearMap
  have hker_mkO : LinearMap.ker mkO = (Ideal.span {algebraMap 𝒪 S ϖ}).restrictScalars 𝒪 := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  let eQuot : (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) ≃ₗ[𝒪] (Fin d → (𝒪 ⧸ pIdeal)) :=
    (LinearMap.quotKerEquivOfSurjective mkO Ideal.Quotient.mk_surjective).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hker_mkO.trans hker_toPi.symm)).trans
        (LinearMap.quotKerEquivOfSurjective toPi htoPi_surj))
  have hlen_p : Module.length 𝒪 (𝒪 ⧸ pIdeal) = 1 := by
    rw [← (Submodule.quotEquivOfEq _ _ hp_max).length_eq]
    exact dvr_length_quot_maximalIdeal 𝒪
  have hlen_span : Module.length 𝒪 (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) = (d : ℕ∞) := by
    rw [eQuot.length_eq, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hlen_p, nsmul_eq_mul, mul_one]
  have hd_pos : 0 < d := by
    by_contra hd0
    have h1 : (1 : S) = ∑ j : Fin d, b.repr 1 j • b j := (b.sum_repr 1).symm
    have hzero : (1 : S) = 0 := by
      rw [h1]
      exact Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
    exact one_ne_zero hzero
  have hnot_top : Ideal.span {algebraMap 𝒪 S ϖ} ≠ ⊤ := by
    intro htop
    have hsub : Subsingleton (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    have hlen0 : Module.length 𝒪 (S ⧸ Ideal.span {algebraMap 𝒪 S ϖ}) = 0 :=
      Module.length_eq_zero_iff.mpr hsub
    rw [hlen_span] at hlen0
    have : d = 0 := ENat.natCast_inj.mp hlen0
    omega
  have hle_max : Ideal.span {algebraMap 𝒪 S ϖ} ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra hnot
    have hu : IsUnit (algebraMap 𝒪 S ϖ) := IsLocalRing.notMem_maximalIdeal.mp hnot
    exact hnot_top (Ideal.span_singleton_eq_top.mpr hu)
  have hlen_lt : Module.length 𝒪 (S ⧸ IsLocalRing.maximalIdeal S) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENat.natCast_lt_top d)
    rw [← hlen_span]
    exact Module.length_le_of_surjective
      ((Submodule.factor hle_max).restrictScalars 𝒪)
      (Submodule.factor_surjective hle_max)
  have hϖS_ne : algebraMap 𝒪 S ϖ ≠ 0 := by
    intro h0
    have hsmul0 : ϖ • (1 : S) = 0 := by rwa [Algebra.smul_def, mul_one]
    have hrepr1 : b.repr 1 ≠ 0 := fun hr0 ↦
      one_ne_zero (b.repr.injective (hr0.trans (map_zero b.repr).symm))
    obtain ⟨j, hj⟩ : ∃ j : Fin d, b.repr 1 j ≠ 0 := by
      by_contra! hall
      exact hrepr1 (Finsupp.ext hall)
    have hmul0 : ϖ * b.repr 1 j = 0 := by
      have hc := congrArg (fun f ↦ f j) (congrArg b.repr hsmul0)
      simpa only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] using hc
    exact mul_ne_zero hϖ.ne_zero hj hmul0
  exact ⟨hlen_lt, hϖS_ne⟩

private theorem dvr_length_quot_span_prod_aux {ι : Type*} (s : Finset ι) (f : ι → 𝒪) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {∏ i ∈ s, f i}) =
      ∑ i ∈ s, Module.length 𝒪 (𝒪 ⧸ Ideal.span {f i}) := by
  classical
  have hmul : ∀ x y : 𝒪, Module.length 𝒪 (𝒪 ⧸ Ideal.span {x * y}) =
      Module.length 𝒪 (𝒪 ⧸ Ideal.span {x}) + Module.length 𝒪 (𝒪 ⧸ Ideal.span {y}) := by
    intro x y
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
    have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
      (irreducible_iff_uniformizer ϖ).mp hϖ
    have hbot : Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) = ⊤ := by
      by_contra hne
      let k : ℕ := (Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪))).toNat + 1
      have hle : Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ k) ≤
          Module.length 𝒪 (𝒪 ⧸ (⊥ : Ideal 𝒪)) :=
        Module.length_le_of_surjective (Submodule.factor bot_le)
          (Submodule.factor_surjective bot_le)
      rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 k, dvr_length_quot_maximalIdeal 𝒪, mul_one,
        ← ENat.natCast_toNat hne, ENat.natCast_le_natCast] at hle
      omega
    by_cases hx : x = 0
    · rw [hx, zero_mul, Ideal.span_singleton_eq_bot.mpr rfl, hbot, top_add]
    · by_cases hy : y = 0
      · rw [hy, mul_zero, Ideal.span_singleton_eq_bot.mpr rfl, hbot, add_top]
      · obtain ⟨a, ha⟩ := ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hx) hϖ
        obtain ⟨b, hb⟩ := ideal_eq_span_pow_irreducible (mt Ideal.span_singleton_eq_bot.mp hy) hϖ
        have hxy : Ideal.span {x * y} = IsLocalRing.maximalIdeal 𝒪 ^ (a + b) := by
          rw [← Ideal.span_singleton_mul_span_singleton, ha, hb,
            Ideal.span_singleton_mul_span_singleton, ← pow_add, hmax, Ideal.span_singleton_pow]
        have hx' : Ideal.span {x} = IsLocalRing.maximalIdeal 𝒪 ^ a := by
          rw [ha, hmax, Ideal.span_singleton_pow]
        have hy' : Ideal.span {y} = IsLocalRing.maximalIdeal 𝒪 ^ b := by
          rw [hb, hmax, Ideal.span_singleton_pow]
        rw [(Submodule.quotEquivOfEq _ _ hxy).length_eq,
          (Submodule.quotEquivOfEq _ _ hx').length_eq,
          (Submodule.quotEquivOfEq _ _ hy').length_eq,
          dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (a + b),
          dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 a,
          dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 b,
          dvr_length_quot_maximalIdeal 𝒪, mul_one, mul_one, mul_one, Nat.cast_add]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Ideal.span_singleton_one]
    exact Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, hmul, Finset.sum_insert ha, ih]

/-- **Unconditional Multi-Eigenform Decomposition Transfer over DVR Extensions**:
let `𝕋_cusp` be a commutative `𝒪`-algebra admitting:
- an injective `𝒪`-algebra homomorphism `ιCusp : 𝕋_cusp →ₐ[𝒪] (∀ i : Fin r, 𝒪_ext i)` into a
  finite product of finite free DVR extensions `𝒪_ext i` of `𝒪` (representing the splitting of
  `S_cusp ⊗ K` into finitely many Hecke eigenspaces `f_1, ..., f_r`), and
- an `𝒪`-algebra congruence homomorphism `φbar : 𝕋_cusp →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})`.
Then there exist exact congruence exponents `k : Fin r → ℕ` and strictly finite `𝒪`-colength
congruence depths `m : Fin r → ℕ` such that:
1. For every `i : Fin r`, the congruence ideal `Ideal.map (π_i ∘ ιCusp) (ker φbar)` equals
   `IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i`,
2. For every `i : Fin r`, `Module.length 𝒪 (𝒪_ext i ⧸ maximalIdeal (𝒪_ext i) ^ k i) = (m i : ℕ∞)`
   (strictly `< ⊤`),
3. For every `i : Fin r`, `t : 𝕋_cusp`, and `c : 𝒪` with `φbar t = Ideal.Quotient.mk _ c`,
   `ιCusp t i - algebraMap 𝒪 (𝒪_ext i) c ∈ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i`,
4. `e ≤ ∑ i : Fin r, m i`. -/
theorem siegelPrim_multiEigenform_depth_bound {𝕋_cusp : Type*} [CommRing 𝕋_cusp]
    [Algebra 𝒪 𝕋_cusp] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (e : ℕ)
    {r : ℕ} (𝒪_ext : Fin r → Type*)
    [∀ i, CommRing (𝒪_ext i)] [∀ i, IsDomain (𝒪_ext i)]
    [∀ i, IsDiscreteValuationRing (𝒪_ext i)] [∀ i, Algebra 𝒪 (𝒪_ext i)]
    [∀ i, Module.Finite 𝒪 (𝒪_ext i)] [∀ i, Module.Free 𝒪 (𝒪_ext i)]
    (ιCusp : 𝕋_cusp →ₐ[𝒪] (∀ i : Fin r, 𝒪_ext i)) (hι_inj : Function.Injective ιCusp)
    (φbar : 𝕋_cusp →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})) :
    ∃ (k m : Fin r → ℕ),
      (∀ i : Fin r,
        Ideal.map ((Pi.evalAlgHom 𝒪 𝒪_ext i).comp ιCusp).toRingHom (RingHom.ker φbar.toRingHom) =
          IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) ∧
      (∀ i : Fin r,
        Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) = (m i : ℕ∞)) ∧
      (∀ (i : Fin r) (t : 𝕋_cusp) (c : 𝒪),
        φbar t = Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) c →
        ιCusp t i - algebraMap 𝒪 (𝒪_ext i) c ∈ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) ∧
      e ≤ ∑ i : Fin r, m i := by
  classical
  let I_E : Ideal 𝕋_cusp := RingHom.ker φbar.toRingHom
  let π_i : (i : Fin r) → (𝕋_cusp →ₐ[𝒪] 𝒪_ext i) :=
    fun i ↦ (Pi.evalAlgHom 𝒪 𝒪_ext i).comp ιCusp
  let A : (i : Fin r) → Ideal (𝒪_ext i) := fun i ↦ Ideal.map (π_i i).toRingHom I_E
  have hpe_mem : algebraMap 𝒪 𝕋_cusp (ϖ ^ e) ∈ I_E := by
    change φbar (algebraMap 𝒪 𝕋_cusp (ϖ ^ e)) = 0
    rw [φbar.commutes]
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) (ϖ ^ e) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have hres_info : ∀ i : Fin r,
      Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i)) < ⊤ ∧
        algebraMap 𝒪 (𝒪_ext i) ϖ ≠ 0 :=
    fun i ↦ dvr_extension_residue_length_lt_top (𝒪 := 𝒪) (S := 𝒪_ext i) hϖ
  have hA_ne : ∀ i : Fin r, A i ≠ ⊥ := fun i hbot ↦ by
    have hmem : algebraMap 𝒪 (𝒪_ext i) (ϖ ^ e) ∈ A i := by
      have hcomm : π_i i (algebraMap 𝒪 𝕋_cusp (ϖ ^ e)) = algebraMap 𝒪 (𝒪_ext i) (ϖ ^ e) :=
        (π_i i).commutes (ϖ ^ e)
      exact hcomm ▸ Ideal.mem_map_of_mem (π_i i).toRingHom hpe_mem
    rw [hbot, Submodule.mem_bot, map_pow] at hmem
    exact pow_ne_zero e (hres_info i).2 hmem
  let ϖ_i : (i : Fin r) → 𝒪_ext i := fun i ↦ (exists_irreducible (𝒪_ext i)).choose
  have hϖ_i : ∀ i : Fin r, Irreducible (ϖ_i i) :=
    fun i ↦ (exists_irreducible (𝒪_ext i)).choose_spec
  have hmax_i : ∀ i : Fin r, IsLocalRing.maximalIdeal (𝒪_ext i) = Ideal.span {ϖ_i i} :=
    fun i ↦ (irreducible_iff_uniformizer (ϖ_i i)).mp (hϖ_i i)
  let k : Fin r → ℕ := fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ_i i)).choose
  have hk_span : ∀ i : Fin r, A i = Ideal.span {ϖ_i i ^ k i} :=
    fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ_i i)).choose_spec
  have hk_max : ∀ i : Fin r, A i = IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i := fun i ↦ by
    rw [hk_span i, hmax_i i, Ideal.span_singleton_pow]
  have hex_gen : ∀ i : Fin r, ∃ u ∈ I_E, Ideal.span {π_i i u} = Ideal.span {ϖ_i i ^ k i} := by
    intro i
    by_contra! hall_ne
    have hA_le : A i ≤ Ideal.span {ϖ_i i ^ (k i + 1)} := by
      rw [Ideal.map_le_iff_le_comap]
      intro u hu
      change π_i i u ∈ Ideal.span {ϖ_i i ^ (k i + 1)}
      by_cases h0 : π_i i u = 0
      · exact h0 ▸ Submodule.zero_mem _
      · obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible
          (mt Ideal.span_singleton_eq_bot.mp h0) (hϖ_i i)
        have hle_k : Ideal.span {ϖ_i i ^ n} ≤ Ideal.span {ϖ_i i ^ k i} := by
          rw [← hn, ← hk_span i, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem (π_i i).toRingHom hu
        have h1 : Ideal.span {ϖ_i i ^ n} = IsLocalRing.maximalIdeal (𝒪_ext i) ^ n := by
          rw [hmax_i i, Ideal.span_singleton_pow]
        have h2 : Ideal.span {ϖ_i i ^ k i} = IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i := by
          rw [hmax_i i, Ideal.span_singleton_pow]
        have hlen_le := dvr_ideal_le_iff_length_quot_ge.mp hle_k
        rw [(Submodule.quotEquivOfEq _ _ h1).length_eq,
          (Submodule.quotEquivOfEq _ _ h2).length_eq,
          dvr_length_quot_maximalIdeal_pow (𝒪_ext i) (𝒪_ext i) n,
          dvr_length_quot_maximalIdeal_pow (𝒪_ext i) (𝒪_ext i) (k i),
          dvr_length_quot_maximalIdeal (𝒪_ext i), mul_one, mul_one,
          ENat.natCast_le_natCast] at hlen_le
        have hne_nk : n ≠ k i := fun hnk ↦ hall_ne u hu (hnk ▸ hn)
        have hpow_le : Ideal.span {ϖ_i i ^ n} ≤ Ideal.span {ϖ_i i ^ (k i + 1)} :=
          Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ϖ_i i) (by omega))
        exact hpow_le (hn ▸ Ideal.mem_span_singleton_self _)
    rw [hk_span i] at hA_le
    have h1 : Ideal.span {ϖ_i i ^ k i} = IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i := by
      rw [hmax_i i, Ideal.span_singleton_pow]
    have h2 : Ideal.span {ϖ_i i ^ (k i + 1)} = IsLocalRing.maximalIdeal (𝒪_ext i) ^ (k i + 1) := by
      rw [hmax_i i, Ideal.span_singleton_pow]
    have hlen_bad := dvr_ideal_le_iff_length_quot_ge.mp hA_le
    rw [(Submodule.quotEquivOfEq _ _ h1).length_eq,
      (Submodule.quotEquivOfEq _ _ h2).length_eq,
      dvr_length_quot_maximalIdeal_pow (𝒪_ext i) (𝒪_ext i) (k i),
      dvr_length_quot_maximalIdeal_pow (𝒪_ext i) (𝒪_ext i) (k i + 1),
      dvr_length_quot_maximalIdeal (𝒪_ext i), mul_one, mul_one,
      ENat.natCast_le_natCast] at hlen_bad
    omega
  let u_i : Fin r → 𝕋_cusp := fun i ↦ (hex_gen i).choose
  have hu_I : ∀ i : Fin r, u_i i ∈ I_E := fun i ↦ (hex_gen i).choose_spec.1
  have hu_span : ∀ i : Fin r, Ideal.span {π_i i (u_i i)} = Ideal.span {ϖ_i i ^ k i} :=
    fun i ↦ (hex_gen i).choose_spec.2
  have hu_ne : ∀ i : Fin r, π_i i (u_i i) ≠ 0 := fun i h0 ↦ by
    have hsp := hu_span i
    rw [h0, Ideal.span_singleton_zero] at hsp
    have hmem : ϖ_i i ^ k i ∈ (⊥ : Ideal (𝒪_ext i)) := hsp ▸ Ideal.mem_span_singleton_self _
    exact pow_ne_zero (k i) (hϖ_i i).ne_zero hmem
  let b_i : (i : Fin r) → Module.Basis (Fin (Module.finrank 𝒪 (𝒪_ext i))) 𝒪 (𝒪_ext i) :=
    fun i ↦ Module.finBasis 𝒪 (𝒪_ext i)
  let M_i : (i : Fin r) →
      Matrix (Fin (Module.finrank 𝒪 (𝒪_ext i))) (Fin (Module.finrank 𝒪 (𝒪_ext i))) 𝒪 :=
    fun i ↦ Algebra.leftMulMatrix (b_i i) (π_i i (u_i i))
  let P_i : Fin r → Polynomial 𝒪 := fun i ↦ (M_i i).charpoly
  let t_i : Fin r → 𝕋_cusp := fun i ↦ Polynomial.aeval (u_i i) (P_i i)
  have hkill_i : ∀ i : Fin r, π_i i (t_i i) = 0 := fun i ↦ by
    dsimp only [t_i]
    rw [← Polynomial.aeval_algHom_apply (π_i i) (u_i i) (P_i i)]
    apply Algebra.leftMulMatrix_injective (b_i i)
    rw [map_zero, ← Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix (b_i i))]
    exact Matrix.aeval_self_charpoly (M_i i)
  have hφ_ti : ∀ i : Fin r, φbar (t_i i) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) ((P_i i).coeff 0) := fun i ↦ by
    dsimp only [t_i]
    have hu0 : φbar (u_i i) = 0 := hu_I i
    rw [← Polynomial.aeval_algHom_apply φbar (u_i i) (P_i i), hu0, Polynomial.aeval_def,
      Polynomial.eval₂_at_zero]
    rfl
  let z : 𝕋_cusp := ∏ i : Fin r, t_i i
  have hz0 : z = 0 := by
    apply hι_inj
    rw [map_zero]
    ext j
    change π_i j z = 0
    dsimp only [z]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hkill_i j)
  have hprod_mem : (∏ i : Fin r, (P_i i).coeff 0) ∈ Ideal.span {ϖ ^ e} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
    have h1 : φbar z = 0 := by rw [hz0, map_zero]
    dsimp only [z] at h1
    rw [map_prod] at h1
    simpa only [hφ_ti] using h1
  have hspan_coeff0 : ∀ i : Fin r, Ideal.span {(P_i i).coeff 0} = Ideal.span {(M_i i).det} := by
    intro i
    have hdet := Matrix.det_eq_sign_charpoly_coeff (M_i i)
    rw [Fintype.card_fin] at hdet
    have hsign_u : IsUnit ((-1 : 𝒪) ^ Module.finrank 𝒪 (𝒪_ext i)) := (isUnit_one.neg).pow _
    have hmul : (M_i i).det = (P_i i).coeff 0 * (-1 : 𝒪) ^ Module.finrank 𝒪 (𝒪_ext i) := by
      rw [hdet, mul_comm]
    rw [hmul]
    exact (Ideal.span_singleton_mul_right_unit hsign_u ((P_i i).coeff 0)).symm
  have hlen_i_lt : ∀ i : Fin r,
      Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) < ⊤ := fun i ↦ by
    rw [dvr_length_quot_maximalIdeal_pow 𝒪 (𝒪_ext i) (k i)]
    exact WithTop.mul_lt_top (ENat.natCast_lt_top (k i)) (hres_info i).1
  let m : Fin r → ℕ := fun i ↦
    (Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i)).toNat
  have hm_eq : ∀ i : Fin r,
      Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) = (m i : ℕ∞) :=
    fun i ↦ (ENat.natCast_toNat (hlen_i_lt i).ne).symm
  have hmaxO : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (irreducible_iff_uniformizer ϖ).mp hϖ
  have hlen_e : Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ e}) = (e : ℕ∞) := by
    have hpe : Ideal.span {ϖ ^ e} = IsLocalRing.maximalIdeal 𝒪 ^ e := by
      rw [hmaxO, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ hpe).length_eq,
      dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 e, dvr_length_quot_maximalIdeal 𝒪, mul_one]
  have he_le_enat : (e : ℕ∞) ≤ ∑ i : Fin r, (m i : ℕ∞) := by
    calc
      (e : ℕ∞) = Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ e}) := hlen_e.symm
      _ ≤ Module.length 𝒪 (𝒪 ⧸ Ideal.span {∏ i : Fin r, (P_i i).coeff 0}) :=
          dvr_ideal_le_iff_length_quot_ge.mp ((Ideal.span_singleton_le_iff_mem _).mpr hprod_mem)
      _ = ∑ i : Fin r, Module.length 𝒪 (𝒪 ⧸ Ideal.span {(P_i i).coeff 0}) :=
          dvr_length_quot_span_prod_aux Finset.univ (fun i ↦ (P_i i).coeff 0)
      _ = ∑ i : Fin r, Module.length 𝒪 (𝒪 ⧸ Ideal.span {(M_i i).det}) :=
          Finset.sum_congr rfl fun i _ ↦ (Submodule.quotEquivOfEq _ _ (hspan_coeff0 i)).length_eq
      _ = ∑ i : Fin r, Module.length 𝒪 (𝒪_ext i ⧸ Ideal.span {π_i i (u_i i)}) :=
          Finset.sum_congr rfl fun i _ ↦
            length_quot_span_det_leftMulMatrix_eq (b_i i) (hu_ne i)
      _ = ∑ i : Fin r, Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsp_eq : Ideal.span {π_i i (u_i i)} = IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i := by
            rw [hu_span i, hmax_i i, Ideal.span_singleton_pow]
          exact ((Submodule.quotEquivOfEq _ _ hsp_eq).restrictScalars 𝒪).length_eq
      _ = ∑ i : Fin r, (m i : ℕ∞) := Finset.sum_congr rfl fun i _ ↦ hm_eq i
  have he_le_nat : e ≤ ∑ i : Fin r, m i := by
    rw [← Nat.cast_sum, ENat.natCast_le_natCast] at he_le_enat
    exact he_le_enat
  refine ⟨k, m, hk_max, hm_eq, ?_, he_le_nat⟩
  intro i t c htc
  have hdiff_I : t - algebraMap 𝒪 𝕋_cusp c ∈ I_E := by
    change φbar (t - algebraMap 𝒪 𝕋_cusp c) = 0
    rw [map_sub, htc, φbar.commutes]
    exact sub_self _
  have hmap_mem : π_i i (t - algebraMap 𝒪 𝕋_cusp c) ∈ A i :=
    Ideal.mem_map_of_mem (π_i i).toRingHom hdiff_I
  rw [hk_max i, map_sub, (π_i i).commutes] at hmap_mem
  exact hmap_mem

/-- **Split Multi-Eigenform Decomposition Transfer (`𝒪_ext i = 𝒪`)**:
when all `r` cuspidal eigenforms have eigenvalues in `𝒪` itself (`a : Fin r → (𝕋_cusp →ₐ[𝒪] 𝒪)`
jointly injective), each congruence depth `m_i` equals the exact `ϖ`-adic exponent `k_i` and
`e ≤ ∑ i : Fin r, m_i`. -/
theorem siegelPrim_multiEigenform_split_depth_bound {𝕋_cusp : Type*} [CommRing 𝕋_cusp]
    [Algebra 𝒪 𝕋_cusp] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (e : ℕ)
    {r : ℕ} (a : Fin r → (𝕋_cusp →ₐ[𝒪] 𝒪))
    (hinj : ∀ t₁ t₂ : 𝕋_cusp, (∀ i : Fin r, a i t₁ = a i t₂) → t₁ = t₂)
    (φbar : 𝕋_cusp →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e})) :
    ∃ m : Fin r → ℕ,
      (∀ i : Fin r, Ideal.map (a i).toRingHom (RingHom.ker φbar.toRingHom) =
        Ideal.span {ϖ ^ m i}) ∧
      (∀ (i : Fin r) (t : 𝕋_cusp) (c : 𝒪),
        φbar t = Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) c →
        a i t - c ∈ Ideal.span {ϖ ^ m i}) ∧
      e ≤ ∑ i : Fin r, m i := by
  let ιCusp : 𝕋_cusp →ₐ[𝒪] (Fin r → 𝒪) := AlgHom.pi a
  have hι_inj : Function.Injective ιCusp := fun t₁ t₂ h ↦ hinj t₁ t₂ (fun i ↦ congrFun h i)
  obtain ⟨k, m, hk_id, hm_len, hcong, hsum⟩ :=
    siegelPrim_multiEigenform_depth_bound (𝒪 := 𝒪) hϖ e (fun _ : Fin r ↦ 𝒪) ιCusp hι_inj φbar
  have hmax : IsLocalRing.maximalIdeal 𝒪 = Ideal.span {ϖ} :=
    (irreducible_iff_uniformizer ϖ).mp hϖ
  have hkm : ∀ i : Fin r, m i = k i := fun i ↦ by
    have h1 := hm_len i
    rw [dvr_length_quot_maximalIdeal_pow 𝒪 𝒪 (k i), dvr_length_quot_maximalIdeal 𝒪, mul_one,
      ENat.natCast_inj] at h1
    exact h1.symm
  refine ⟨k, fun i ↦ ?_, fun i t c htc ↦ ?_, ?_⟩
  · have h1 := hk_id i
    rw [hmax, Ideal.span_singleton_pow] at h1
    exact h1
  · have h1 := hcong i t c htc
    rw [hmax, Ideal.span_singleton_pow] at h1
    exact h1
  · simpa only [hkm] using hsum

/-- **End-to-End Primitive Eisenstein $\to$ Multi-Eigenform Congruence-Depth Theorem**:
combines constant-term valuation, strict primitivity (`E ∉ ϖ • M`), cuspidal Hecke algebra
descent, and multi-eigenform DVR decomposition transfer into one self-contained theorem:
if `E ∈ M` is a primitive `𝕋`-eigenform (`E ∉ ϖ • M`, `∀ t, t • E = λ_E t • E`) with
`ct E ∈ Ideal.span {ϖ ^ e}` (`1 ≤ e`, `ct E_bdy = 1`), `S_cusp = ker ct` is free and `𝕋`-stable,
and `𝕋 ⧸ Ann_𝕋(S_cusp)` embeds injectively into `∏_{i : Fin r} 𝒪_ext i` over finite free DVR
extensions `𝒪_ext i`, then `f_cusp = E - ct E • E_bdy` is nonzero mod `ϖ ^ e S_cusp`,
`Module.length 𝒪 (M ⧸ (S_cusp ⊔ 𝒪·E)) ≥ e`, and there exist exact congruence depths
`k, m : Fin r → ℕ` with `∀ i t, ιCusp t i - algebraMap 𝒪 (𝒪_ext i) (λ_E t) ∈ 𝔪_i ^ k i` and
`e ≤ ∑ i : Fin r, m i`. -/
theorem siegelPrim_eisenstein_to_multiEigenform_bound {M 𝕋 : Type*}
    [AddCommGroup M] [Module 𝒪 M] [CommRing 𝕋] [Algebra 𝒪 𝕋] [Module 𝕋 M]
    [IsScalarTower 𝒪 𝕋 M]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (ct : M →ₗ[𝒪] 𝒪) (E_bdy E : M) (hE_bdy : ct E_bdy = 1)
    [Module.Free 𝒪 (LinearMap.ker ct)]
    {e : ℕ} (he : 1 ≤ e) (hct : ct E ∈ Ideal.span {ϖ ^ e})
    (hprim : E ∉ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 M))
    (hT_stab : ∀ (t : 𝕋) (s : M), s ∈ LinearMap.ker ct → t • s ∈ LinearMap.ker ct)
    (lamE : 𝕋 →ₐ[𝒪] 𝒪) (hEig : ∀ t : 𝕋, t • E = lamE t • E)
    {r : ℕ} (𝒪_ext : Fin r → Type*)
    [∀ i, CommRing (𝒪_ext i)] [∀ i, IsDomain (𝒪_ext i)]
    [∀ i, IsDiscreteValuationRing (𝒪_ext i)] [∀ i, Algebra 𝒪 (𝒪_ext i)]
    [∀ i, Module.Finite 𝒪 (𝒪_ext i)] [∀ i, Module.Free 𝒪 (𝒪_ext i)]
    (hmodCusp : ∀ (t : 𝕋) (s : LinearMap.ker ct), (t • s.1) ∈ LinearMap.ker ct)
    (ιCusp : (𝕋 ⧸ (Ideal.span (Set.range fun t : {t : 𝕋 // ∀ s : LinearMap.ker ct, t • s.1 = 0} ↦
      t.1))) →ₐ[𝒪] (∀ i : Fin r, 𝒪_ext i))
    (hι_inj : Function.Injective ιCusp) :
    let S_cusp := LinearMap.ker ct
    let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E hE_bdy
    (Submodule.Quotient.mk f_cusp :
        S_cusp ⧸ (Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp))) ≠ 0 ∧
      (e : ℕ∞) ≤ Module.length 𝒪 (M ⧸ (S_cusp ⊔ Submodule.span 𝒪 {E})) ∧
      ∃ (k m : Fin r → ℕ),
        (∀ i : Fin r,
          Module.length 𝒪 (𝒪_ext i ⧸ IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) = (m i : ℕ∞)) ∧
        (∀ (i : Fin r) (t : 𝕋),
          ιCusp (Ideal.Quotient.mk _ t) i - algebraMap 𝒪 (𝒪_ext i) (lamE t) ∈
            IsLocalRing.maximalIdeal (𝒪_ext i) ^ k i) ∧
        e ≤ ∑ i : Fin r, m i := by
  let S_cusp := LinearMap.ker ct
  let _ : Module 𝕋 S_cusp :=
    { smul := fun t s ↦ ⟨t • s.1, hmodCusp t s⟩
      one_smul := fun s ↦ Subtype.ext (one_smul 𝕋 s.1)
      mul_smul := fun t₁ t₂ s ↦ Subtype.ext (mul_smul t₁ t₂ s.1)
      smul_zero := fun t ↦ Subtype.ext (smul_zero t)
      smul_add := fun t s₁ s₂ ↦ Subtype.ext (smul_add t s₁.1 s₂.1)
      add_smul := fun t₁ t₂ s ↦ Subtype.ext (add_smul t₁ t₂ s.1)
      zero_smul := fun s ↦ Subtype.ext (zero_smul 𝕋 s.1) }
  let T_lin : 𝕋 → M →ₗ[𝒪] M := fun t ↦
    { toFun := fun x ↦ t • x
      map_add' := fun x y ↦ smul_add t x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        calc
          t • (c • x) = t • (algebraMap 𝒪 𝕋 c • x) := by rw [algebraMap_smul]
          _ = (t * algebraMap 𝒪 𝕋 c) • x := by rw [smul_smul]
          _ = (algebraMap 𝒪 𝕋 c * t) • x := by rw [mul_comm]
          _ = algebraMap 𝒪 𝕋 c • (t • x) := by rw [mul_smul]
          _ = c • (t • x) := by rw [algebraMap_smul] }
  have hdepth := siegelPrim_eisenstein_congruence_depth hϖ ct E_bdy E hE_bdy he hct hprim
    T_lin hT_stab (fun t ↦ lamE t) hEig
  have hcong_smul : ∀ t : 𝕋, t • siegelPrimCuspApprox ct E_bdy E hE_bdy -
      lamE t • siegelPrimCuspApprox ct E_bdy E hE_bdy ∈
        Ideal.span {ϖ ^ e} • (⊤ : Submodule 𝒪 S_cusp) := fun t ↦ hdepth.2.2.2.2.2 t
  obtain ⟨hann_le, -, -⟩ := siegelPrim_cuspidal_hecke_congruenceHom hϖ e lamE hdepth.1 hcong_smul
  let J : Ideal 𝕋 := Ideal.span (Set.range fun t : {t : 𝕋 // ∀ s : S_cusp, t • s.1 = 0} ↦ t.1)
  have hJ_le : J ≤ Module.annihilator 𝕋 S_cusp := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    exact Module.mem_annihilator.mpr fun s ↦ Subtype.ext (ht s)
  let qComp : 𝕋 →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e}) :=
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {ϖ ^ e})).comp lamE
  have hker_J : J ≤ RingHom.ker qComp.toRingHom := fun t ht ↦ by
    change Ideal.Quotient.mk (Ideal.span {ϖ ^ e}) (lamE t) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hann_le t (hJ_le ht))
  let φbar : (𝕋 ⧸ J) →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ e}) := Ideal.Quotient.liftₐ J qComp hker_J
  obtain ⟨k, m, -, hm_len, hcong_i, hsum⟩ :=
    siegelPrim_multiEigenform_depth_bound (𝒪 := 𝒪) hϖ e 𝒪_ext ιCusp hι_inj φbar
  refine ⟨hdepth.2.1, hdepth.2.2.2.1, k, m, hm_len, fun i t ↦ ?_, hsum⟩
  exact hcong_i i (Ideal.Quotient.mk J t) (lamE t) rfl

end MultiEigenformTransfer

/-! ### 2. Ground Realizations on `ℤ_[11]` (`e = 1, 2`, Cyclic & Rank-$2$) and Sharpness -/

section GroundRealizationsAndSharpness

/-- Constant-term projection `(a, b) ↦ a` on the rank-$2$ cyclic test lattice `𝒪 × 𝒪`. -/
@[expose]
def siegelPrimCyclicCt (𝒪 : Type*) [CommRing 𝒪] : (𝒪 × 𝒪) →ₗ[𝒪] 𝒪 :=
  LinearMap.fst 𝒪 𝒪 𝒪

/-- Evaluation formula for `siegelPrimCyclicCt`. -/
@[simp]
theorem siegelPrim_cyclicCt_apply {𝒪 : Type*} [CommRing 𝒪] (p : 𝒪 × 𝒪) :
    siegelPrimCyclicCt 𝒪 p = p.1 :=
  rfl

/-- Integral Hecke operator `T(a, b) = (λ_E a, -a + (λ_E + ϖ^e) b)` on `𝒪 × 𝒪`, preserving
`ker ct = {0} × 𝒪` with Eisenstein eigenform `(ϖ^e, 1)` of eigenvalue `λ_E` and cuspidal
eigenvalue `λ_E + ϖ^e`. -/
@[expose]
def siegelPrimCyclicOp {𝒪 : Type*} [CommRing 𝒪] (ϖ lamE : 𝒪) (e : ℕ) :
    (𝒪 × 𝒪) →ₗ[𝒪] (𝒪 × 𝒪) where
  toFun p := (lamE * p.1, -p.1 + (lamE + ϖ ^ e) * p.2)
  map_add' p q := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    refine Prod.ext ?_ ?_ <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- First-coordinate evaluation of `siegelPrimCyclicOp`. -/
@[simp]
theorem siegelPrim_cyclicOp_fst {𝒪 : Type*} [CommRing 𝒪] (ϖ lamE : 𝒪) (e : ℕ) (p : 𝒪 × 𝒪) :
    (siegelPrimCyclicOp ϖ lamE e p).1 = lamE * p.1 :=
  rfl

/-- **Ground Realization 1 (Cyclic `ℤ_[11]` Lattice at `e = 1` and `e = 2`)**:
zero-hypothesis realization over `ℤ_[11]` verifying exact DVR content extraction, strict
primitivity of `E = (11^e, 1)`, nonzero cuspidal reduction mod `11^e`, exact congruence-module
length `= e < ⊤`, and exact Hecke congruence mod `11^e` for both `e = 1` and `e = 2`. -/
theorem siegelPrim_ground_cyclic_z11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∀ e : ℕ, (e = 1 ∨ e = 2) →
      let ct := siegelPrimCyclicCt ℤ_[11]
      let S_cusp := LinearMap.ker ct
      let E_bdy : ℤ_[11] × ℤ_[11] := (1, 0)
      let E : ℤ_[11] × ℤ_[11] := ((11 : ℤ_[11]) ^ e, 1)
      let T : Unit → (ℤ_[11] × ℤ_[11]) →ₗ[ℤ_[11]] (ℤ_[11] × ℤ_[11]) :=
        fun _ ↦ siegelPrimCyclicOp (11 : ℤ_[11]) 5 e
      let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E rfl
      fourierPrimVal (PadicInt.irreducible_p (p := 11)) (ct E) = (e : ℕ∞) ∧
        (Submodule.Quotient.mk f_cusp :
          S_cusp ⧸ (Ideal.span {(11 : ℤ_[11]) ^ e} • (⊤ : Submodule ℤ_[11] S_cusp))) ≠ 0 ∧
        Module.length ℤ_[11] ((ℤ_[11] × ℤ_[11]) ⧸ (S_cusp ⊔ Submodule.span ℤ_[11] {E})) =
          (e : ℕ∞) ∧
        Module.length ℤ_[11] ((ℤ_[11] × ℤ_[11]) ⧸ (S_cusp ⊔ Submodule.span ℤ_[11] {E})) < ⊤ ∧
        siegelPrimCuspHeckeRestrict ct (T ()) (fun s hs ↦ by
            have hs1 : s.1 = 0 := hs
            change (5 : ℤ_[11]) * s.1 = 0
            rw [hs1, mul_zero]) f_cusp - (5 : ℤ_[11]) • f_cusp ∈
          Ideal.span {(11 : ℤ_[11]) ^ e} • (⊤ : Submodule ℤ_[11] S_cusp) := by
  dsimp only
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro e he
  have he1 : 1 ≤ e := by rcases he with rfl | rfl <;> omega
  have hϖ : Irreducible (11 : ℤ_[11]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p := 11)
  let ct := siegelPrimCyclicCt ℤ_[11]
  let S_cusp := LinearMap.ker ct
  let E_bdy : ℤ_[11] × ℤ_[11] := (1, 0)
  let E : ℤ_[11] × ℤ_[11] := ((11 : ℤ_[11]) ^ e, 1)
  let T : Unit → (ℤ_[11] × ℤ_[11]) →ₗ[ℤ_[11]] (ℤ_[11] × ℤ_[11]) :=
    fun _ ↦ siegelPrimCyclicOp (11 : ℤ_[11]) 5 e
  have hT_stab : ∀ q : Unit, ∀ s ∈ S_cusp, T q s ∈ S_cusp := fun _ s hs ↦ by
    have hs1 : s.1 = 0 := hs
    change (5 : ℤ_[11]) * s.1 = 0
    rw [hs1, mul_zero]
  have hEig : ∀ q : Unit, T q E = (5 : ℤ_[11]) • E := fun _ ↦ by
    refine Prod.ext ?_ ?_
    · change (5 : ℤ_[11]) * (11 : ℤ_[11]) ^ e = 5 * (11 : ℤ_[11]) ^ e; rfl
    · change -((11 : ℤ_[11]) ^ e) + (5 + (11 : ℤ_[11]) ^ e) * 1 = 5 * 1; ring
  have hprim : E ∉ Ideal.span {(11 : ℤ_[11])} • (⊤ : Submodule ℤ_[11] (ℤ_[11] × ℤ_[11])) :=
    siegelPrim_not_mem_smul_of_unit_coeff hϖ (LinearMap.snd ℤ_[11] ℤ_[11] ℤ_[11]) isUnit_one
  have hct_mem : ct E ∈ Ideal.span {(11 : ℤ_[11]) ^ e} := Ideal.mem_span_singleton_self _
  have hdepth := siegelPrim_eisenstein_congruence_depth hϖ ct E_bdy E rfl he1 hct_mem hprim
    T hT_stab (fun _ ↦ (5 : ℤ_[11])) hEig
  have hval : fourierPrimVal (PadicInt.irreducible_p (p := 11)) (ct E) = (e : ℕ∞) := by
    rw [fourierPrim_val_eq_coe_iff]
    exact ⟨1, by change (11 : ℤ_[11]) ^ e = ((11 : ℕ) : ℤ_[11]) ^ e * 1; norm_num⟩
  have hlen : Module.length ℤ_[11] ((ℤ_[11] × ℤ_[11]) ⧸ (S_cusp ⊔ Submodule.span ℤ_[11] {E})) =
      (e : ℕ∞) := by
    rw [(siegelPrimCongruenceQuotEquiv ct E_bdy E rfl).length_eq]
    have hmax : IsLocalRing.maximalIdeal ℤ_[11] = Ideal.span {(11 : ℤ_[11])} :=
      (irreducible_iff_uniformizer (11 : ℤ_[11])).mp hϖ
    have hpe : Ideal.span {ct E} = IsLocalRing.maximalIdeal ℤ_[11] ^ e := by
      change Ideal.span {(11 : ℤ_[11]) ^ e} = _
      rw [hmax, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ hpe).length_eq,
      dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] e,
      dvr_length_quot_maximalIdeal ℤ_[11], mul_one]
  exact ⟨hval, hdepth.2.1, hlen, hlen ▸ ENat.natCast_lt_top e, hdepth.2.2.2.2.2 ()⟩

/-- Constant-term projection `(a, x, y) ↦ a` on the rank-$3$ multi-eigenform test lattice. -/
@[expose]
def siegelPrimRankTwoCt (𝒪 : Type*) [CommRing 𝒪] : (𝒪 × 𝒪 × 𝒪) →ₗ[𝒪] 𝒪 :=
  LinearMap.fst 𝒪 𝒪 (𝒪 × 𝒪)

/-- Evaluation formula for `siegelPrimRankTwoCt`. -/
@[simp]
theorem siegelPrim_rankTwoCt_apply {𝒪 : Type*} [CommRing 𝒪] (p : 𝒪 × 𝒪 × 𝒪) :
    siegelPrimRankTwoCt 𝒪 p = p.1 :=
  rfl

/-- Integral Hecke operator on `𝒪 × 𝒪 × 𝒪` with Eisenstein eigenform `E = (ϖ^2, -3ϖ, 1)` of
eigenvalue `λ_E` and rank-$2$ cuspidal block having distinct eigenvalues `λ_E + ϖ` and
`λ_E + 2ϖ` (so individual depths are `m_1 = 1, m_2 = 1 < 2 = e`, with sharp sum `2 ≤ 1 + 1`). -/
@[expose]
def siegelPrimRankTwoOp {𝒪 : Type*} [CommRing 𝒪] (ϖ lamE : 𝒪) :
    (𝒪 × 𝒪 × 𝒪) →ₗ[𝒪] (𝒪 × 𝒪 × 𝒪) where
  toFun p :=
    (lamE * p.1,
      lamE * p.2.1 - 2 * ϖ ^ 2 * p.2.2 + 2 * p.1,
      p.2.1 + (lamE + 3 * ϖ) * p.2.2)
  map_add' p q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- First-coordinate evaluation of `siegelPrimRankTwoOp`. -/
@[simp]
theorem siegelPrim_rankTwoOp_fst {𝒪 : Type*} [CommRing 𝒪] (ϖ lamE : 𝒪) (p : 𝒪 × 𝒪 × 𝒪) :
    (siegelPrimRankTwoOp ϖ lamE p).1 = lamE * p.1 :=
  rfl

/-- **Ground Realization 2 (Rank-$2$ Multi-Eigenform `ℤ_[11]` Lattice at `e = 2`)**:
zero-hypothesis realization over `ℤ_[11]` where `E = (11^2, -33, 1)` is strictly primitive with
`ct E = 11^2`, `Module.length ℤ_[11] (M ⧸ (S_cusp ⊔ ℤ_[11]·E)) = 2 < ⊤`, `f_cusp = (0, -33, 1)`
reduces to a nonzero cuspidal congruence mod `11^2`, and the rank-$2$ cuspidal lattice splits
into two eigenforms `v_1 = (0, -22, 1)` (eigenvalue `λ_E + 11`, depth `m_1 = 1 < 2`) and
`v_2 = (0, -11, 1)` (eigenvalue `λ_E + 22`, depth `m_2 = 1 < 2`), achieving sharp multi-eigenform
transfer `e = 2 ≤ 1 + 1 = m_1 + m_2`. -/
theorem siegelPrim_ground_rank2_z11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let ct := siegelPrimRankTwoCt ℤ_[11]
    let S_cusp := LinearMap.ker ct
    let E_bdy : ℤ_[11] × ℤ_[11] × ℤ_[11] := (1, 0, 0)
    let E : ℤ_[11] × ℤ_[11] × ℤ_[11] := (121, -33, 1)
    let T := siegelPrimRankTwoOp (11 : ℤ_[11]) 5
    let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E rfl
    let v₁ : ℤ_[11] × ℤ_[11] × ℤ_[11] := (0, -22, 1)
    let v₂ : ℤ_[11] × ℤ_[11] × ℤ_[11] := (0, -11, 1)
    (Submodule.Quotient.mk f_cusp :
        S_cusp ⧸ (Ideal.span {(11 : ℤ_[11]) ^ 2} • (⊤ : Submodule ℤ_[11] S_cusp))) ≠ 0 ∧
      Module.length ℤ_[11]
        ((ℤ_[11] × ℤ_[11] × ℤ_[11]) ⧸ (S_cusp ⊔ Submodule.span ℤ_[11] {E})) = 2 ∧
      T v₁ = (16 : ℤ_[11]) • v₁ ∧
      T v₂ = (27 : ℤ_[11]) • v₂ ∧
      ((16 : ℤ_[11]) - 5 ∈ Ideal.span {(11 : ℤ_[11])} ∧
        (16 : ℤ_[11]) - 5 ∉ Ideal.span {(11 : ℤ_[11]) ^ 2}) ∧
      ((27 : ℤ_[11]) - 5 ∈ Ideal.span {(11 : ℤ_[11])} ∧
        (27 : ℤ_[11]) - 5 ∉ Ideal.span {(11 : ℤ_[11]) ^ 2}) ∧
      siegelPrimCuspHeckeRestrict ct T (fun s hs ↦ by
          have hs1 : s.1 = 0 := hs
          change (5 : ℤ_[11]) * s.1 = 0
          rw [hs1, mul_zero]) f_cusp - (5 : ℤ_[11]) • f_cusp ∈
        Ideal.span {(11 : ℤ_[11]) ^ 2} • (⊤ : Submodule ℤ_[11] S_cusp) := by
  dsimp only
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hϖ : Irreducible (11 : ℤ_[11]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p := 11)
  let ct := siegelPrimRankTwoCt ℤ_[11]
  let S_cusp := LinearMap.ker ct
  let E_bdy : ℤ_[11] × ℤ_[11] × ℤ_[11] := (1, 0, 0)
  let E : ℤ_[11] × ℤ_[11] × ℤ_[11] := (121, -33, 1)
  let T := siegelPrimRankTwoOp (11 : ℤ_[11]) 5
  have hT_stab : ∀ (_ : Unit), ∀ s ∈ S_cusp, T s ∈ S_cusp := fun _ s hs ↦ by
    have hs1 : s.1 = 0 := hs
    change (5 : ℤ_[11]) * s.1 = 0
    rw [hs1, mul_zero]
  have hEig : ∀ (_ : Unit), T E = (5 : ℤ_[11]) • E := fun _ ↦ by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (5 : ℤ_[11]) * 121 = 5 * 121; rfl
    · change (5 : ℤ_[11]) * (-33) - 2 * 11 ^ 2 * 1 + 2 * 121 = 5 * (-33); ring
    · change (-33 : ℤ_[11]) + (5 + 3 * 11) * 1 = 5 * 1; ring
  have hprim : E ∉ Ideal.span {(11 : ℤ_[11])} •
      (⊤ : Submodule ℤ_[11] (ℤ_[11] × ℤ_[11] × ℤ_[11])) := by
    let coord3 : (ℤ_[11] × ℤ_[11] × ℤ_[11]) →ₗ[ℤ_[11]] ℤ_[11] :=
      (LinearMap.snd ℤ_[11] ℤ_[11] ℤ_[11]).comp (LinearMap.snd ℤ_[11] ℤ_[11] (ℤ_[11] × ℤ_[11]))
    exact siegelPrim_not_mem_smul_of_unit_coeff hϖ coord3 isUnit_one
  have hct_eq : ct E = (11 : ℤ_[11]) ^ 2 := by
    change (121 : ℤ_[11]) = 11 ^ 2; norm_num
  have hct_mem : ct E ∈ Ideal.span {(11 : ℤ_[11]) ^ 2} := by
    rw [hct_eq]; exact Ideal.mem_span_singleton_self _
  have hdepth := siegelPrim_eisenstein_congruence_depth hϖ ct E_bdy E rfl (by norm_num : 1 ≤ 2)
    hct_mem hprim (fun _ : Unit ↦ T) hT_stab (fun _ ↦ (5 : ℤ_[11])) hEig
  have hlen : Module.length ℤ_[11]
      ((ℤ_[11] × ℤ_[11] × ℤ_[11]) ⧸ (S_cusp ⊔ Submodule.span ℤ_[11] {E})) = 2 := by
    rw [(siegelPrimCongruenceQuotEquiv ct E_bdy E rfl).length_eq, hct_eq]
    have hmax : IsLocalRing.maximalIdeal ℤ_[11] = Ideal.span {(11 : ℤ_[11])} :=
      (irreducible_iff_uniformizer (11 : ℤ_[11])).mp hϖ
    have hpe : Ideal.span {(11 : ℤ_[11]) ^ 2} = IsLocalRing.maximalIdeal ℤ_[11] ^ 2 := by
      rw [hmax, Ideal.span_singleton_pow]
    rw [(Submodule.quotEquivOfEq _ _ hpe).length_eq,
      dvr_length_quot_maximalIdeal_pow ℤ_[11] ℤ_[11] 2,
      dvr_length_quot_maximalIdeal ℤ_[11], mul_one]
    rfl
  have hv₁ : T (0, -22, 1) = (16 : ℤ_[11]) • (0, -22, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (5 : ℤ_[11]) * 0 = 16 * 0; ring
    · change (5 : ℤ_[11]) * (-22) - 2 * 11 ^ 2 * 1 + 2 * 0 = 16 * (-22); ring
    · change (-22 : ℤ_[11]) + (5 + 3 * 11) * 1 = 16 * 1; ring
  have hv₂ : T (0, -11, 1) = (27 : ℤ_[11]) • (0, -11, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (5 : ℤ_[11]) * 0 = 27 * 0; ring
    · change (5 : ℤ_[11]) * (-11) - 2 * 11 ^ 2 * 1 + 2 * 0 = 27 * (-11); ring
    · change (-11 : ℤ_[11]) + (5 + 3 * 11) * 1 = 27 * 1; ring
  have h11_not_sq : (11 : ℤ_[11]) ∉ Ideal.span {(11 : ℤ_[11]) ^ 2} := by
    intro hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have hmul : (11 : ℤ_[11]) * 1 = (11 : ℤ_[11]) * (11 * c) := by
      rw [mul_one, ← mul_assoc, ← sq]
      exact hc
    have h1 : (1 : ℤ_[11]) = 11 * c := mul_left_cancel₀ hϖ.ne_zero hmul
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, h1.symm⟩)
  have h2_unit : IsUnit (2 : ℤ_[11]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 11 2))
  have h22_not_sq : (22 : ℤ_[11]) ∉ Ideal.span {(11 : ℤ_[11]) ^ 2} := by
    intro hmem
    obtain ⟨u, hu⟩ := h2_unit
    have heq : ((u⁻¹ : ℤ_[11]ˣ) : ℤ_[11]) * 22 = (11 : ℤ_[11]) := by
      have h22 : (22 : ℤ_[11]) = (u : ℤ_[11]) * 11 := by
        rw [hu]; norm_num
      rw [h22, ← mul_assoc, Units.inv_mul, one_mul]
    let I2 : Ideal ℤ_[11] := Ideal.span {(11 : ℤ_[11]) ^ 2}
    have h11_mem : (11 : ℤ_[11]) ∈ I2 :=
      heq ▸ Ideal.mul_mem_left I2 ((u⁻¹ : ℤ_[11]ˣ) : ℤ_[11]) hmem
    exact h11_not_sq h11_mem
  have hd1 : (16 : ℤ_[11]) - 5 ∈ Ideal.span {(11 : ℤ_[11])} ∧
      (16 : ℤ_[11]) - 5 ∉ Ideal.span {(11 : ℤ_[11]) ^ 2} := by
    have hsub : (16 : ℤ_[11]) - 5 = 11 := by norm_num
    rw [hsub]
    exact ⟨Ideal.mem_span_singleton_self _, h11_not_sq⟩
  have hd2 : (27 : ℤ_[11]) - 5 ∈ Ideal.span {(11 : ℤ_[11])} ∧
      (27 : ℤ_[11]) - 5 ∉ Ideal.span {(11 : ℤ_[11]) ^ 2} := by
    have hsub : (27 : ℤ_[11]) - 5 = 22 := by norm_num
    rw [hsub]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩, h22_not_sq⟩
  exact ⟨hdepth.2.1, hlen, hv₁, hv₂, hd1, hd2, hdepth.2.2.2.2.2 ()⟩

/-- Integral Hecke operator `T(a, b) = (λ_E a, -a + (λ_E + 1) b)` on `𝒪 × 𝒪`, demonstrating that
dropping primitivity (`E = ϖ • (1, 1) ∈ ϖ • M`) collapses the cuspidal congruence completely. -/
@[expose]
def siegelPrimNonPrimOp {𝒪 : Type*} [CommRing 𝒪] (lamE : 𝒪) :
    (𝒪 × 𝒪) →ₗ[𝒪] (𝒪 × 𝒪) where
  toFun p := (lamE * p.1, -p.1 + (lamE + 1) * p.2)
  map_add' p q := by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    refine Prod.ext ?_ ?_ <;>
      simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- **Sharpness Counterexample (Primitivity Is Mathematically Indispensable)**:
over any DVR `𝒪` with uniformizer `ϖ` (and instantiated explicitly on `ℤ_[11]` at `e = 1`),
taking the non-primitive eigenform `E = ϖ • (1, 1) ∈ ϖ • M` gives `E ≠ 0`, `ct E = ϖ ∈ (ϖ ^ 1)`,
and `T E = λ_E • E`, YET:
1. the cuspidal approximation `f_cusp = (0, ϖ)` reduces to `0` in `S_cusp ⧸ (ϖ • S_cusp)`,
2. the unique cuspidal eigenvalue is `λ_E + 1`, whose difference `1 ∉ Ideal.span {ϖ}` has
   congruence depth `0 < 1 = e`. -/
theorem siegelPrim_sharpness_nonPrimitive_collapse {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (lamE : 𝒪) :
    let ct := siegelPrimCyclicCt 𝒪
    let S_cusp := LinearMap.ker ct
    let E_bdy : 𝒪 × 𝒪 := (1, 0)
    let E₀ : 𝒪 × 𝒪 := (1, 1)
    let E : 𝒪 × 𝒪 := ϖ • E₀
    let T := siegelPrimNonPrimOp lamE
    let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E rfl
    E ≠ 0 ∧
      E ∈ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 (𝒪 × 𝒪)) ∧
      ct E = ϖ ∧
      T E = lamE • E ∧
      (Submodule.Quotient.mk f_cusp :
        S_cusp ⧸ (Ideal.span {ϖ ^ 1} • (⊤ : Submodule 𝒪 S_cusp))) = 0 ∧
      (∀ s ∈ S_cusp, T s = (lamE + 1) • s) ∧
      (lamE + 1) - lamE ∉ Ideal.span {ϖ} := by
  let ct := siegelPrimCyclicCt 𝒪
  let S_cusp := LinearMap.ker ct
  let E_bdy : 𝒪 × 𝒪 := (1, 0)
  let E₀ : 𝒪 × 𝒪 := (1, 1)
  let E : 𝒪 × 𝒪 := ϖ • E₀
  let T := siegelPrimNonPrimOp lamE
  let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E rfl
  have hE_ne : E ≠ 0 := fun h0 ↦
    hϖ.ne_zero (by simpa [E, E₀] using congrArg Prod.fst h0)
  have hE_mem : E ∈ Ideal.span {ϖ} • (⊤ : Submodule 𝒪 (𝒪 × 𝒪)) := by
    rw [Submodule.ideal_span_singleton_smul]
    exact (Submodule.mem_smul_pointwise_iff_exists E ϖ ⊤).mpr ⟨E₀, trivial, rfl⟩
  have hct_E : ct E = ϖ := by
    change ϖ * 1 = ϖ; ring
  have hT_E : T E = lamE • E := by
    refine Prod.ext ?_ ?_
    · change lamE * (ϖ * 1) = lamE * (ϖ * 1); rfl
    · change -(ϖ * 1) + (lamE + 1) * (ϖ * 1) = lamE * (ϖ * 1); ring
  have hf_zero : (Submodule.Quotient.mk f_cusp :
      S_cusp ⧸ (Ideal.span {ϖ ^ 1} • (⊤ : Submodule 𝒪 S_cusp))) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero, pow_one, Submodule.ideal_span_singleton_smul]
    let g : S_cusp := ⟨(0, 1), rfl⟩
    refine (Submodule.mem_smul_pointwise_iff_exists f_cusp ϖ ⊤).mpr ⟨g, trivial, ?_⟩
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change ϖ * 0 = ϖ * 1 - (ϖ * 1) * 1; ring
    · change ϖ * 1 = ϖ * 1 - (ϖ * 1) * 0; ring
  have hT_cusp : ∀ s ∈ S_cusp, T s = (lamE + 1) • s := fun s hs ↦ by
    have hs1 : s.1 = 0 := hs
    refine Prod.ext ?_ ?_
    · change lamE * s.1 = (lamE + 1) * s.1; rw [hs1, mul_zero, mul_zero]
    · change -s.1 + (lamE + 1) * s.2 = (lamE + 1) * s.2; rw [hs1, neg_zero, zero_add]
  have hnot_mem : (lamE + 1) - lamE ∉ Ideal.span {ϖ} := by
    rw [show (lamE + 1) - lamE = (1 : 𝒪) by ring, ← (irreducible_iff_uniformizer ϖ).mp hϖ,
      IsLocalRing.notMem_maximalIdeal]
    exact isUnit_one
  exact ⟨hE_ne, hE_mem, hct_E, hT_E, hf_zero, hT_cusp, hnot_mem⟩

/-- Concrete `ℤ_[11]` specialization of `siegelPrim_sharpness_nonPrimitive_collapse`. -/
theorem siegelPrim_sharpness_nonPrimitive_collapse_z11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let ct := siegelPrimCyclicCt ℤ_[11]
    let S_cusp := LinearMap.ker ct
    let E_bdy : ℤ_[11] × ℤ_[11] := (1, 0)
    let E : ℤ_[11] × ℤ_[11] := (11 : ℤ_[11]) • (1, 1)
    let f_cusp : S_cusp := siegelPrimCuspApprox ct E_bdy E rfl
    E ≠ 0 ∧
      ct E = (11 : ℤ_[11]) ∧
      (Submodule.Quotient.mk f_cusp :
        S_cusp ⧸ (Ideal.span {(11 : ℤ_[11]) ^ 1} • (⊤ : Submodule ℤ_[11] S_cusp))) = 0 ∧
      (6 : ℤ_[11]) - 5 ∉ Ideal.span {(11 : ℤ_[11])} := by
  dsimp only
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hϖ : Irreducible (11 : ℤ_[11]) := by
    simpa only [Nat.cast_ofNat] using PadicInt.irreducible_p (p := 11)
  have h := siegelPrim_sharpness_nonPrimitive_collapse hϖ (5 : ℤ_[11])
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1,
    by simpa only [show (5 : ℤ_[11]) + 1 = 6 by norm_num] using h.2.2.2.2.2.2⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
