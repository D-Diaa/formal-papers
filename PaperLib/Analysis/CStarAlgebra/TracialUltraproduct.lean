/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarModelTheory.FreeGroupPowers
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.CStarModelTheory.WEP
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.Stinespring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Tracial Matrix Ultraproducts and Faithful State Norm Rigidity

This module develops faithful tracial state spectral norm rigidity for unital $C^*$-algebras,
constructs tracial ultraproducts of finite-dimensional complex matrix algebras with Kirchberg's
QWEP, establishes isometric embeddings and right-regular commutant conditional expectations for
reduced group $C^*$-algebras of residually finite groups, and proves relative weak injectivity
for injective group homomorphisms. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CStarAlgebra.IsFaithfulPositiveLinearMap`: faithfulness predicate for positive linear
  functionals on unital $C^*$-algebras.
- `PaperLib.CStarAlgebra.normMatrixTrace`: normalized trace on $M_k(\mathbb{C})$ ($k \ne 0$).
- `PaperLib.CStarAlgebra.lpMatrixUltralimitTrace`: ultralimit tracial state on
  $\prod^{\ell^\infty}_{i \in I} M_{d(i)}(\mathbb{C})$.
- `PaperLib.CStarAlgebra.TracialMatrixUltraproduct`: quotient of an $\ell^\infty$-product of complex
  matrix algebras by the GNS kernel of the ultralimit trace.
- `PaperLib.CStarAlgebra.reducedGroupToTracialMatrixUltraproduct`: isometric embedding of
  $C^*_r(\Gamma)$ into a tracial matrix ultraproduct for $\omega$-residually finite $\Gamma$.
- `PaperLib.CStarAlgebra.tracialMatrixUltraproductToL2Expectation`: u.c.p. conditional expectation
  from a tracial matrix ultraproduct into $\mathcal{B}(\ell^2(\Gamma))$ commuting with the right
  regular representation.
- `PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap` and
  `PaperLib.CStarAlgebra.reducedGroupCStarAlgebraRetract`: isometric embedding and u.c.p. retraction
  for injective group homomorphisms.

## Main results

- `PaperLib.CStarAlgebra.norm_le_iff_forall_pow_trace_le`: faithful state spectral norm rigidity.
- `PaperLib.CStarAlgebra.isometry_of_tracialState_eq`: isometric extension from dense
  $\mathbb{C}[\Gamma]$ to $C^*_r(\Gamma)$ preserving a faithful state.
- `PaperLib.CStarAlgebra.hasQWEP_tracialMatrixUltraproduct`: every tracial matrix ultraproduct has
  Kirchberg's QWEP.
- `PaperLib.CStarAlgebra.isFaithful_tracialMatrixUltraproductTrace`: the induced trace on a tracial
  matrix ultraproduct is a faithful tracial state.
- `PaperLib.CStarAlgebra.isRelativelyWeaklyInjective_reducedGroupCStarAlgebraMap`: every injective
  group homomorphism induces a relatively weakly injective embedding on reduced group
  $C^*$-algebras.

-:
  `\label{sec:tracial-ultraproduct}`.

## References

- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Chapters 11 and 13.
- E. Kirchberg, *On non-semisplit extensions, tensor products and exactness of group
  $C^*$-algebras*, Invent. Math. **112** (1993), 449–489.
-/

public section
noncomputable section

open CStarAlgebra Filter Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace Matrix

namespace PaperLib.CStarAlgebra

universe u v

/-- Local low-priority spectral partial order on any non-unital $C^*$-algebra `A`. -/
local instance (priority := 100) instSpectralPartialOrder
    (A : Type*) [NonUnitalCStarAlgebra A] : PartialOrder A := CStarAlgebra.spectralOrder A

/-- Local low-priority `StarOrderedRing` instance for the spectral partial order on `A`. -/
local instance (priority := 100) instSpectralStarOrderedRing
    (A : Type*) [NonUnitalCStarAlgebra A] : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A

private lemma partialOrder_eq_of_starOrderedRing {R : Type*} [NonUnitalRing R] [StarRing R]
    (o₁ o₂ : PartialOrder R) (h₁ : @StarOrderedRing R _ o₁ _) (h₂ : @StarOrderedRing R _ o₂ _) :
    o₁ = o₂ := PartialOrder.ext fun x y ↦ by
  rw [@StarOrderedRing.le_iff R _ o₁ _ h₁, @StarOrderedRing.le_iff R _ o₂ _ h₂]

private lemma denseRange_reducedGroup_ofGroupAlgebra (Γ : Type*) [Group Γ] :
    DenseRange fun f : GroupAlgebra Γ ↦
      canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f) :=
  (surjective_canonicalQuotient Γ).denseRange.comp GroupCStarAlgebra.denseRange_ofGroupAlgebra
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous (canonicalQuotient Γ))

/-! ### 1. Faithful State Spectral Norm Rigidity and Reduced Group Isometric Extension -/

section FaithfulRigidity

/-- A positive `ℂ`-linear functional `τ : A →ₚ[ℂ] ℂ` on a unital $C^*$-algebra `A` is faithful if
`τ (star a * a) = 0` implies `a = 0`. -/
def IsFaithfulPositiveLinearMap {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) : Prop := ∀ a : A, τ (star a * a) = 0 → a = 0

/-- Characterization of `IsFaithfulPositiveLinearMap`. -/
theorem isFaithfulPositiveLinearMap_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {τ : A →ₚ[ℂ] ℂ} :
    IsFaithfulPositiveLinearMap τ ↔ ∀ a : A, τ (star a * a) = 0 → a = 0 := Iff.rfl

private lemma pow_trace_re_le_of_norm_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1) {x : A} {M : ℝ}
    (hxM : ‖x‖ ≤ M) (k : ℕ) : (τ ((star x * x) ^ k)).re ≤ M ^ (2 * k) := by
  rcases k with _ | k
  · simp [hτ1]
  · set a : A := star x * x
    have hle1 : a ^ (k + 1) ≤ (‖a ^ (k + 1)‖ : ℝ) • (1 : A) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        ((star_mul_self_nonneg x).isSelfAdjoint.pow (k + 1)).le_algebraMap_norm_self
    have hmono := OrderHomClass.mono τ hle1
    rw [← Complex.coe_smul, map_smul, hτ1, smul_eq_mul, mul_one] at hmono
    have hnorm_a : ‖a‖ ≤ M ^ 2 := by
      rw [show a = star x * x from rfl, CStarRing.norm_star_mul_self, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg x) hxM 2
    calc (τ (a ^ (k + 1))).re ≤ ‖a ^ (k + 1)‖ := by simpa using (Complex.le_def.mp hmono).1
      _ ≤ ‖a‖ ^ (k + 1) := norm_pow_le' a (Nat.succ_pos k)
      _ ≤ (M ^ 2) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg a) hnorm_a (k + 1)
      _ = M ^ (2 * (k + 1)) := by ring

private lemma norm_le_of_forall_pow_trace_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ_faith : IsFaithfulPositiveLinearMap τ)
    {x : A} {M : ℝ} (hM : 0 ≤ M)
    (hpow : ∀ k : ℕ, (τ ((star x * x) ^ k)).re ≤ M ^ (2 * k)) : ‖x‖ ≤ M := by
  by_cases hM0 : M = 0
  · subst hM0; have h1 := hpow 1
    simp only [pow_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg x))
    rw [hτ_faith x (Complex.ext (le_antisymm h1 hre) him.symm), norm_zero]
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  set a : A := star x * x; have ha_nonneg : 0 ≤ a := star_mul_self_nonneg x
  have ha_sa : IsSelfAdjoint a := ha_nonneg.isSelfAdjoint
  set r : ℝ := M ^ 2; have hr_pos : 0 < r := sq_pos_of_pos hMpos
  have ha_le : ‖a‖ ≤ r := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let f : ℝ → ℝ := fun t ↦ max 0 (t - (r + δ))
    have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
    let b : A := cfc f a; have hb_sa : IsSelfAdjoint b := IsSelfAdjoint.cfc
    have hb_zero : b = 0 := by
      let q : ℝ := (1 + δ / r)⁻¹; have hq_nonneg : 0 ≤ q := by positivity
      have hq_lt : q < 1 := inv_lt_one_of_one_lt₀ (by linarith [div_pos hδ hr_pos])
      have hre_le : ∀ k : ℕ, (τ (star b * b)).re ≤ ‖a‖ ^ 2 * q ^ k := fun k ↦ by
        let C : ℝ := ‖a‖ ^ 2 * q ^ k / r ^ k; have hC_nonneg : 0 ≤ C := by positivity
        have hpt : ∀ t ∈ spectrum ℝ a, f t * f t ≤ C * t ^ k := fun t ht ↦ by
          have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nonneg ht
          have ht_le : t ≤ ‖a‖ := by
            have h := IsometricContinuousFunctionalCalculus.norm_spectrum_le a ht ha_sa
            rwa [Real.norm_of_nonneg ht0] at h
          by_cases htr : t ≤ r + δ
          · have hft : f t = 0 := max_eq_left (sub_nonpos.mpr htr)
            rw [hft, zero_mul]; exact mul_nonneg hC_nonneg (pow_nonneg ht0 k)
          · have hft : f t = t - (r + δ) := max_eq_right (sub_nonneg.mpr (not_le.mp htr).le)
            have hsq_le : f t * f t ≤ ‖a‖ ^ 2 := by
              rw [← sq]; exact pow_le_pow_left₀ (le_max_left 0 _) (by linarith) 2
            have hratio : 1 + δ / r ≤ t / r := by
              rw [le_div_iff₀ hr_pos, show (1 + δ / r) * r = r + δ by field_simp]; linarith
            have hmul_ge : 1 ≤ q ^ k * (t / r) ^ k := by
              have h1 : (q * (1 + δ / r)) ^ k = 1 := by
                simp [q, inv_mul_cancel₀ (by positivity : 1 + δ / r ≠ 0)]
              rw [mul_pow] at h1
              calc 1 = q ^ k * (1 + δ / r) ^ k := h1.symm
                _ ≤ q ^ k * (t / r) ^ k := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) hratio k) (pow_nonneg hq_nonneg k)
            calc f t * f t ≤ ‖a‖ ^ 2 * 1 := by simpa using hsq_le
              _ ≤ ‖a‖ ^ 2 * (q ^ k * (t / r) ^ k) :=
                  mul_le_mul_of_nonneg_left hmul_ge (sq_nonneg _)
              _ = C * t ^ k := by dsimp [C]; rw [div_pow]; ring
        have hcfc_le : star b * b ≤ C • (a ^ k) := by
          rw [show star b * b = cfc (fun t ↦ f t * f t) a from by
              rw [hb_sa.star_eq]; exact (cfc_mul f f a hf_cont.continuousOn
                hf_cont.continuousOn).symm,
            show C • (a ^ k) = cfc (fun t ↦ C * t ^ k) a from by
              rw [cfc_mul (fun _ ↦ C) (fun t ↦ t ^ k) a continuous_const.continuousOn
                (continuous_pow k).continuousOn, cfc_const C a ha_sa,
                cfc_pow (fun t : ℝ ↦ t) k a continuous_id.continuousOn ha_sa, cfc_id' ℝ a ha_sa,
                Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
          exact cfc_mono hpt
        have hτ_le := OrderHomClass.mono τ hcfc_le
        rw [← Complex.coe_smul, map_smul, smul_eq_mul] at hτ_le
        have hre := (Complex.le_def.mp hτ_le).1
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
        calc (τ (star b * b)).re ≤ C * (τ (a ^ k)).re := hre
          _ ≤ C * M ^ (2 * k) := mul_le_mul_of_nonneg_left (hpow k) hC_nonneg
          _ = ‖a‖ ^ 2 * q ^ k := by
              dsimp [C, r]; rw [show M ^ (2 * k) = (M ^ 2) ^ k by ring]; field_simp
      have htend : Tendsto (fun k : ℕ ↦ ‖a‖ ^ 2 * q ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul (‖a‖ ^ 2)
      obtain ⟨hre_b, him_b⟩ := Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg b))
      exact hτ_faith b (Complex.ext (le_antisymm
        (ge_of_tendsto htend (Eventually.of_forall hre_le)) hre_b) him_b.symm)
    have ha_le_sum : a ≤ (r + δ) • (1 : A) := by
      have h1 : a = cfc (fun t : ℝ ↦ t) a := (cfc_id' ℝ a ha_sa).symm
      have h2 : (r + δ) • (1 : A) + b = cfc (fun t ↦ (r + δ) + f t) a := by
        rw [cfc_add a (fun _ ↦ r + δ) f continuous_const.continuousOn hf_cont.continuousOn,
          cfc_const (r + δ) a ha_sa, Algebra.algebraMap_eq_smul_one]
      have hle : cfc (fun t : ℝ ↦ t) a ≤ cfc (fun t ↦ (r + δ) + f t) a :=
        cfc_mono (fun t _ ↦ by dsimp [f]; linarith [le_max_right (0 : ℝ) (t - (r + δ))])
      rwa [← h1, ← h2, hb_zero, add_zero] at hle
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg ha_le_sum ha_nonneg).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) norm_one_le_one
  exact (sq_le_sq₀ (norm_nonneg x) hM).mp (by rw [sq, ← CStarRing.norm_star_mul_self]; exact ha_le)

/-- **Faithful state spectral norm rigidity**: if `τ : A →ₚ[ℂ] ℂ` is a faithful unital positive
linear functional (`τ 1 = 1` and `τ (star a * a) = 0 → a = 0`) and `0 ≤ M`, then `‖x‖ ≤ M` if and
only if `(τ ((star x * x) ^ k)).re ≤ M ^ (2 * k)` for every `k : ℕ`. -/
theorem norm_le_iff_forall_pow_trace_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ1 : τ 1 = 1)
    (hτ_faith : IsFaithfulPositiveLinearMap τ) (x : A) {M : ℝ} (hM : 0 ≤ M) :
    ‖x‖ ≤ M ↔ ∀ k : ℕ, (τ ((star x * x) ^ k)).re ≤ M ^ (2 * k) :=
  ⟨pow_trace_re_le_of_norm_le hτ1, norm_le_of_forall_pow_trace_le hτ_faith hM⟩

private lemma rightRegularEquiv_single_one {Γ : Type*} [Group Γ] [DecidableEq Γ] (g : Γ) :
    rightRegularEquiv g⁻¹ (lp.single 2 (1 : Γ) (1 : ℂ)) = lp.single 2 g (1 : ℂ) := by
  ext h; simp only [rightRegularEquiv_apply, lp.single_apply, Pi.single_apply, mul_inv_eq_one,
    eq_comm]

/-- The canonical tracial state `canonicalReducedGroupTrace Γ` on `ReducedGroupCStarAlgebra Γ` is
faithful. -/
theorem isFaithfulPositiveLinearMap_canonicalReducedGroupTrace (Γ : Type*) [Group Γ] :
    IsFaithfulPositiveLinearMap (canonicalReducedGroupTrace Γ) := by
  classical
  intro a ha; let δ₁ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  have hsq : ‖ReducedGroupCStarAlgebra.subtype Γ a δ₁‖ ^ 2 = 0 := by
    have h1 := norm_toGNS_canonicalReducedGroupTrace a
    have h2 := norm_toGNS_sq_eq_re (canonicalReducedGroupTrace Γ) a
    rw [ha, Complex.zero_re] at h2; rwa [← h1]
  have hδ₁ : ReducedGroupCStarAlgebra.subtype Γ a δ₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hsingle : ∀ g : Γ, ReducedGroupCStarAlgebra.subtype Γ a (lp.single 2 g (1 : ℂ)) = 0 :=
    fun g ↦ by rw [← rightRegularEquiv_single_one g, commute_rightRegular_apply a g⁻¹ δ₁, hδ₁,
      map_zero]
  have hclm : ReducedGroupCStarAlgebra.subtype Γ a = 0 := ContinuousLinearMap.ext fun ξ ↦ by
    have hsum : HasSum (fun g : Γ ↦ ξ g • lp.single 2 g (1 : ℂ)) ξ := by
      refine (lp.hasSum_single (E := fun _ : Γ ↦ ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).congr_fun
        fun g ↦ ?_
      ext h; simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [zero_apply]
    exact (hsum.mapL (ReducedGroupCStarAlgebra.subtype Γ a)).unique (by
      simpa only [map_smul, hsingle, smul_zero] using hasSum_zero)
  exact ReducedGroupCStarAlgebra.subtype_injective (by simpa using hclm)

private def liftGroupAlgebraToGroupCStar {Γ B : Type*} [Group Γ] [CStarAlgebra B]
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) : GroupCStarAlgebra Γ →⋆ₐ[ℂ] B :=
  GroupCStarAlgebra.lift ((Unitary.map (StarMonoidHom.ofClass ψ)).toMonoidHom.comp
    (GroupAlgebra.ofGroup Γ))

private lemma liftGroupAlgebraToGroupCStar_ofGroupAlgebra {Γ B : Type*} [Group Γ]
    [CStarAlgebra B] (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (f : GroupAlgebra Γ) :
    liftGroupAlgebraToGroupCStar ψ (GroupCStarAlgebra.ofGroupAlgebra Γ f) = ψ f := by
  rw [liftGroupAlgebraToGroupCStar, GroupCStarAlgebra.lift_ofGroupAlgebra]
  exact DFunLike.congr_fun (GroupAlgebra.lift.apply_symm_apply ψ) f

private lemma norm_liftGroupAlgebraToGroupCStar_eq {Γ B : Type*} [Group Γ] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)))
    (x : GroupCStarAlgebra Γ) : ‖liftGroupAlgebraToGroupCStar ψ x‖ = ‖canonicalQuotient Γ x‖ := by
  have hτB1 : τB 1 = 1 := by
    have h1 := hψ 1; simpa only [map_one, canonicalReducedGroupTrace_one] using h1
  refine GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on x (isClosed_eq
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous _).norm
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous _).norm) fun f ↦ ?_
  rw [liftGroupAlgebraToGroupCStar_ofGroupAlgebra]
  set r : ReducedGroupCStarAlgebra Γ := canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)
  have hpow_eq : ∀ k : ℕ, τB ((star (ψ f) * ψ f) ^ k) =
      canonicalReducedGroupTrace Γ ((star r * r) ^ k) := fun k ↦ by
    rw [show (star (ψ f) * ψ f) ^ k =
      ψ ((star f * f) ^ k) by simp only [map_pow, map_mul, map_star],
      show (star r * r) ^ k = canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ
        ((star f * f) ^ k)) by simp only [r, map_pow, map_mul, map_star], hψ]
  refine le_antisymm ?_ ?_
  · rw [norm_le_iff_forall_pow_trace_le hτB1 hτB (ψ f) (norm_nonneg r)]
    intro k; rw [hpow_eq k]
    exact ((norm_le_iff_forall_pow_trace_le (canonicalReducedGroupTrace_one Γ)
      (isFaithfulPositiveLinearMap_canonicalReducedGroupTrace Γ) r (norm_nonneg r)).mp le_rfl) k
  · rw [norm_le_iff_forall_pow_trace_le (canonicalReducedGroupTrace_one Γ)
      (isFaithfulPositiveLinearMap_canonicalReducedGroupTrace Γ) r (norm_nonneg (ψ f))]
    intro k; rw [← hpow_eq k]
    exact ((norm_le_iff_forall_pow_trace_le hτB1 hτB (ψ f) (norm_nonneg (ψ f))).mp le_rfl) k

/-- Canonical isometric unital `*`-homomorphism `ReducedGroupCStarAlgebra Γ →⋆ₐ[ℂ] B` extending
a trace-preserving `*`-homomorphism `ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B` into a unital $C^*$-algebra `B`
with a faithful positive functional `τB`. -/
def extendOfTracialStateEq {Γ B : Type*} [Group Γ] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f))) :
    ReducedGroupCStarAlgebra Γ →⋆ₐ[ℂ] B :=
  let Ψ := liftGroupAlgebraToGroupCStar ψ
  let hwd : ∀ x y : GroupCStarAlgebra Γ, canonicalQuotient Γ x = canonicalQuotient Γ y →
      Ψ x = Ψ y := fun x y hxy ↦ by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero,
      norm_liftGroupAlgebraToGroupCStar_eq τB hτB ψ hψ (x - y), map_sub, hxy, sub_self, norm_zero]
  let hsurj := surjective_canonicalQuotient Γ; let invq := Function.surjInv hsurj
  { toFun := fun a ↦ Ψ (invq a)
    map_one' := hwd _ 1 (by rw [Function.surjInv_eq hsurj 1, map_one]) ▸ map_one Ψ
    map_mul' := fun a b ↦ by
      rw [hwd _ (invq a * invq b) (by
        rw [map_mul, Function.surjInv_eq hsurj (a * b), Function.surjInv_eq hsurj a,
          Function.surjInv_eq hsurj b]), map_mul]
    map_zero' := hwd _ 0 (by rw [Function.surjInv_eq hsurj 0, map_zero]) ▸ map_zero Ψ
    map_add' := fun a b ↦ by
      rw [hwd _ (invq a + invq b) (by
        rw [map_add, Function.surjInv_eq hsurj (a + b), Function.surjInv_eq hsurj a,
          Function.surjInv_eq hsurj b]), map_add]
    commutes' := fun c ↦ by
      rw [hwd _ (algebraMap ℂ _ c) (by
        rw [Function.surjInv_eq hsurj (algebraMap ℂ _ c)]
        exact ((canonicalQuotient Γ).commutes c).symm)]
      exact Ψ.commutes c
    map_star' := fun a ↦ by
      rw [hwd _ (star (invq a)) (by
        rw [map_star, Function.surjInv_eq hsurj (star a), Function.surjInv_eq hsurj a]), map_star] }

private lemma extendOfTracialStateEq_comp_canonicalQuotient {Γ B : Type*} [Group Γ]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ)
    (hτB : IsFaithfulPositiveLinearMap τB) (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B)
    (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)))
    (x : GroupCStarAlgebra Γ) :
    extendOfTracialStateEq τB hτB ψ hψ (canonicalQuotient Γ x) =
      liftGroupAlgebraToGroupCStar ψ x := by
  change liftGroupAlgebraToGroupCStar ψ
    (Function.surjInv (surjective_canonicalQuotient Γ) (canonicalQuotient Γ x)) = _
  have heq : canonicalQuotient Γ
      (Function.surjInv (surjective_canonicalQuotient Γ) (canonicalQuotient Γ x)) =
      canonicalQuotient Γ x := Function.surjInv_eq (surjective_canonicalQuotient Γ) _
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero,
    norm_liftGroupAlgebraToGroupCStar_eq τB hτB ψ hψ, map_sub, heq, sub_self, norm_zero]

@[simp] theorem extendOfTracialStateEq_ofGroupAlgebra {Γ B : Type*} [Group Γ] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)))
    (f : GroupAlgebra Γ) :
    extendOfTracialStateEq τB hτB ψ hψ
        (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)) = ψ f := by
  rw [extendOfTracialStateEq_comp_canonicalQuotient, liftGroupAlgebraToGroupCStar_ofGroupAlgebra]

@[simp] theorem extendOfTracialStateEq_ofGroup {Γ B : Type*} [Group Γ] [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)))
    (g : Γ) :
    extendOfTracialStateEq τB hτB ψ hψ (ReducedGroupCStarAlgebra.ofGroup Γ g) =
      ψ (GroupAlgebra.single g 1) := by
  rw [ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup]
  exact extendOfTracialStateEq_ofGroupAlgebra τB hτB ψ hψ (GroupAlgebra.single g 1)

theorem isometry_extendOfTracialStateEq {Γ B : Type*} [Group Γ] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f))) :
    Isometry (extendOfTracialStateEq τB hτB ψ hψ) := by
  refine AddMonoidHomClass.isometry_of_norm (extendOfTracialStateEq τB hτB ψ hψ) fun a ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_canonicalQuotient Γ a
  rw [extendOfTracialStateEq_comp_canonicalQuotient]
  exact norm_liftGroupAlgebraToGroupCStar_eq τB hτB ψ hψ x

theorem trace_extendOfTracialStateEq {Γ B : Type*} [Group Γ] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)))
    (a : ReducedGroupCStarAlgebra Γ) :
    τB (extendOfTracialStateEq τB hτB ψ hψ a) = canonicalReducedGroupTrace Γ a := by
  refine (denseRange_reducedGroup_ofGroupAlgebra Γ).induction_on a (isClosed_eq
    ((PositiveContinuousLinearMap.ofClass τB : B →L[ℂ] ℂ).continuous.comp
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous _))
    (PositiveContinuousLinearMap.ofClass (canonicalReducedGroupTrace Γ) :
      ReducedGroupCStarAlgebra Γ →L[ℂ] ℂ).continuous) fun f ↦ ?_
  rw [extendOfTracialStateEq_ofGroupAlgebra, hψ]

/-- **Isometric extension of trace-preserving group-algebra homomorphisms**: given a faithful
positive functional `τB : B →ₚ[ℂ] ℂ` and a unital `*`-homomorphism `ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B`
preserving the canonical reduced group trace, `ψ` extends uniquely to an isometric unital
`*`-homomorphism `Φ : ReducedGroupCStarAlgebra Γ →⋆ₐ[ℂ] B` preserving the trace. -/
theorem isometry_of_tracialState_eq {Γ B : Type*} [Group Γ] [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (τB : B →ₚ[ℂ] ℂ) (hτB : IsFaithfulPositiveLinearMap τB)
    (ψ : GroupAlgebra Γ →⋆ₐ[ℂ] B) (hψ : ∀ f : GroupAlgebra Γ, τB (ψ f) =
      canonicalReducedGroupTrace Γ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f))) :
    ∃ Φ : ReducedGroupCStarAlgebra Γ →⋆ₐ[ℂ] B, Isometry Φ ∧
      (∀ f : GroupAlgebra Γ,
        Φ (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)) = ψ f) ∧
      (∀ a : ReducedGroupCStarAlgebra Γ, τB (Φ a) = canonicalReducedGroupTrace Γ a) :=
  ⟨extendOfTracialStateEq τB hτB ψ hψ, isometry_extendOfTracialStateEq τB hτB ψ hψ,
    extendOfTracialStateEq_ofGroupAlgebra τB hτB ψ hψ, trace_extendOfTracialStateEq τB hτB ψ hψ⟩

end FaithfulRigidity

/-! ### 2. Tracial Matrix Ultraproducts and Kirchberg's QWEP -/

section TracialMatrixUltraproductSection

/-- The normalized matrix trace `(k : ℂ)⁻¹ * ∑ i : Fin k, X i i` on `CStarMatrix (Fin k) (Fin k) ℂ`
as a positive linear functional. -/
def normMatrixTrace (k : ℕ) : CStarMatrix (Fin k) (Fin k) ℂ →ₚ[ℂ] ℂ where
  toFun X := (k : ℂ)⁻¹ * ∑ i : Fin k, X i i
  map_add' _ _ := by simp only [CStarMatrix.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c X := by
    simp only [CStarMatrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring
  monotone' X Y hXY := by
    have hdiag : 0 ≤ (k : ℂ)⁻¹ * ∑ i : Fin k, (Y - X) i i :=
      mul_nonneg (inv_nonneg.mpr (Complex.nonneg_iff.mpr ⟨Nat.cast_nonneg k, by simp⟩))
        (Finset.sum_nonneg fun i _ ↦ cstarMatrix_diag_nonneg (sub_nonneg.mpr hXY) i)
    have heq : (k : ℂ)⁻¹ * ∑ i : Fin k, (Y - X) i i =
        ((k : ℂ)⁻¹ * ∑ i : Fin k, Y i i) - ((k : ℂ)⁻¹ * ∑ i : Fin k, X i i) := by
      simp only [CStarMatrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    exact sub_nonneg.mp (heq ▸ hdiag)

theorem normMatrixTrace_apply (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    normMatrixTrace k X = (k : ℂ)⁻¹ * ∑ i : Fin k, X i i := by rfl

@[simp] theorem normMatrixTrace_one (k : ℕ) [NeZero k] : normMatrixTrace k 1 = 1 := by
  rw [normMatrixTrace_apply]
  have hdiag : ∀ i : Fin k, (1 : CStarMatrix (Fin k) (Fin k) ℂ) i i = 1 := fun i ↦ by simp
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k))]

theorem isTracialState_normMatrixTrace (k : ℕ) [NeZero k] : (normMatrixTrace k).IsTracialState := by
  refine ⟨normMatrixTrace_one k, fun X Y ↦ ?_⟩
  simp only [normMatrixTrace_apply, CStarMatrix.mul_apply]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem norm_normMatrixTrace_le (k : ℕ) [NeZero k] (X : CStarMatrix (Fin k) (Fin k) ℂ) :
    ‖normMatrixTrace k X‖ ≤ ‖X‖ := by
  rw [normMatrixTrace_apply, norm_mul, norm_inv, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  calc (k : ℝ)⁻¹ * ‖∑ i : Fin k, X i i‖ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖X i i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
    _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, ‖X‖ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ CStarMatrix.norm_entry_le_norm) (inv_nonneg.mpr hk_pos.le)
    _ = ‖X‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]

section UltraproductDefs
variable {I : Type u} (ω : Ultrafilter I) (d : I → ℕ) [∀ i, NeZero (d i)]

private lemma tendsto_normMatrixTrace_ultralimit
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    Tendsto (fun i ↦ normMatrixTrace (d i) (x i)) (ω : Filter I)
      (𝓝 (limUnder (ω : Filter I) fun i ↦ normMatrixTrace (d i) (x i))) := by
  have hmem : ∀ i : I, normMatrixTrace (d i) (x i) ∈ Metric.closedBall (0 : ℂ) ‖x‖ := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_normMatrixTrace_le (d i) (x i)).trans (CStarLpProduct.norm_apply_le x i)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds'
    (ω.map fun i ↦ normMatrixTrace (d i) (x i)) (Filter.mem_map.mpr (Eventually.of_forall hmem))
  exact tendsto_nhds_limUnder ⟨z, hz⟩

/-- The ultralimit tracial state on `CStarLpProduct (fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ)`
along an ultrafilter `ω : Ultrafilter I`, sending `x` to `lim_{i → ω} normMatrixTrace (d i) (x i)`.
-/
def lpMatrixUltralimitTrace :
    CStarLpProduct (fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ limUnder (ω : Filter I) fun i ↦ normMatrixTrace (d i) (x i)
      map_add' := fun x y ↦ by
        refine tendsto_nhds_unique (tendsto_normMatrixTrace_ultralimit ω d (x + y)) ?_
        have hadd : (fun i ↦ normMatrixTrace (d i) ((x + y) i)) =
            fun i ↦ normMatrixTrace (d i) (x i) + normMatrixTrace (d i) (y i) := funext fun i ↦ by
          rw [CStarLpProduct.add_apply, map_add]
        rw [hadd]
        exact (tendsto_normMatrixTrace_ultralimit ω d x).add
          (tendsto_normMatrixTrace_ultralimit ω d y)
      map_smul' := fun c x ↦ by
        refine tendsto_nhds_unique (tendsto_normMatrixTrace_ultralimit ω d (c • x)) ?_
        have hsmul : (fun i ↦ normMatrixTrace (d i) ((c • x) i)) =
            fun i ↦ c * normMatrixTrace (d i) (x i) := funext fun i ↦ by
          rw [CStarLpProduct.smul_apply, map_smul, smul_eq_mul]
        rw [hsmul, RingHom.id_apply]; exact (tendsto_normMatrixTrace_ultralimit ω d x).const_mul c }
    fun x hx ↦ by
      have hcoord : ∀ i : I, 0 ≤ normMatrixTrace (d i) (x i) := fun i ↦
        (normMatrixTrace (d i)).map_nonneg ((cstarLpProduct_nonneg_iff x).mp hx i)
      have ht := tendsto_normMatrixTrace_ultralimit ω d x
      exact Complex.nonneg_iff.mpr
        ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
          (Eventually.of_forall fun i ↦ (Complex.nonneg_iff.mp (hcoord i)).1),
          (tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
            (tendsto_const_nhds.congr fun i ↦ (Complex.nonneg_iff.mp (hcoord i)).2)).symm⟩

theorem tendsto_lpMatrixUltralimitTrace
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    Tendsto (fun i ↦ normMatrixTrace (d i) (x i)) (ω : Filter I)
      (𝓝 (lpMatrixUltralimitTrace ω d x)) := tendsto_normMatrixTrace_ultralimit ω d x

theorem lpMatrixUltralimitTrace_eq_of_eventually_eq
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ)
    (z : ℂ) (hz : ∀ᶠ i in (ω : Filter I), normMatrixTrace (d i) (x i) = z) :
    lpMatrixUltralimitTrace ω d x = z :=
  tendsto_nhds_unique (tendsto_lpMatrixUltralimitTrace ω d x)
    (tendsto_const_nhds.congr' (hz.mono fun _ h ↦ h.symm))

theorem norm_lpMatrixUltralimitTrace_le
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    ‖lpMatrixUltralimitTrace ω d x‖ ≤ ‖x‖ :=
  le_of_tendsto (tendsto_lpMatrixUltralimitTrace ω d x).norm (Eventually.of_forall fun i ↦
    (norm_normMatrixTrace_le (d i) (x i)).trans (CStarLpProduct.norm_apply_le x i))

theorem isTracialState_lpMatrixUltralimitTrace : (lpMatrixUltralimitTrace ω d).IsTracialState := by
  refine ⟨lpMatrixUltralimitTrace_eq_of_eventually_eq ω d 1 1
    (Eventually.of_forall fun i ↦ by simp), fun x y ↦ ?_⟩
  refine tendsto_nhds_unique (tendsto_lpMatrixUltralimitTrace ω d (x * y)) ?_
  have heq : (fun i ↦ normMatrixTrace (d i) ((y * x) i)) =
      fun i ↦ normMatrixTrace (d i) ((x * y) i) := funext fun i ↦ by
    rw [CStarLpProduct.mul_apply, CStarLpProduct.mul_apply,
      (isTracialState_normMatrixTrace (d i)).map_mul_comm (y i) (x i)]
  rw [← heq]; exact tendsto_lpMatrixUltralimitTrace ω d (y * x)

/-- The closed two-sided kernel ideal of the GNS representation of `lpMatrixUltralimitTrace ω d`. -/
def tracialMatrixUltraproductIdeal :
    TwoSidedIdeal (CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :=
  TwoSidedIdeal.ker (lpMatrixUltralimitTrace ω d).gnsStarAlgHom

instance isClosed_tracialMatrixUltraproductIdeal :
    IsClosed (tracialMatrixUltraproductIdeal ω d :
      Set (CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ)) :=
  TwoSidedIdeal.isClosed_ker
    (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
      (lpMatrixUltralimitTrace ω d).gnsStarAlgHom)

/-- The **tracial matrix ultraproduct** of `(CStarMatrix (Fin (d i)) (Fin (d i)) ℂ)_{i ∈ I}` along
an ultrafilter `ω`, defined as the $C^*$-algebra quotient of `CStarLpProduct` by the GNS kernel
ideal `tracialMatrixUltraproductIdeal ω d`. -/
def TracialMatrixUltraproduct : Type u :=
  (CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) ⧸
    tracialMatrixUltraproductIdeal ω d

instance instCStarAlgebraTracialMatrixUltraproduct : CStarAlgebra (TracialMatrixUltraproduct ω d) :=
  inferInstanceAs (CStarAlgebra ((CStarLpProduct fun i ↦
    CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) ⧸ tracialMatrixUltraproductIdeal ω d))

instance instPartialOrderTracialMatrixUltraproduct : PartialOrder (TracialMatrixUltraproduct ω d) :=
  CStarAlgebra.spectralOrder (TracialMatrixUltraproduct ω d)

instance instStarOrderedRingTracialMatrixUltraproduct :
    StarOrderedRing (TracialMatrixUltraproduct ω d) :=
  CStarAlgebra.spectralOrderedRing (TracialMatrixUltraproduct ω d)

private def toQuotEquiv : TracialMatrixUltraproduct ω d ≃⋆ₐ[ℂ]
    ((CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) ⧸
      tracialMatrixUltraproductIdeal ω d) where
  __ := Equiv.refl _; map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Canonical surjective quotient unital `*`-homomorphism onto `TracialMatrixUltraproduct ω d`. -/
def tracialMatrixUltraproductMk :
    (CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) →⋆ₐ[ℂ]
      TracialMatrixUltraproduct ω d :=
  (toQuotEquiv ω d).symm.toStarAlgHom.comp
    (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (tracialMatrixUltraproductIdeal ω d))

theorem tracialMatrixUltraproductMk_surjective :
    Function.Surjective (tracialMatrixUltraproductMk ω d) :=
  (toQuotEquiv ω d).symm.surjective.comp
    (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (tracialMatrixUltraproductIdeal ω d))

/-- Every tracial matrix ultraproduct `TracialMatrixUltraproduct ω d` has Kirchberg's QWEP. -/
theorem hasQWEP_tracialMatrixUltraproduct : HasQWEP (TracialMatrixUltraproduct ω d) :=
  (hasWEP_cstarLpProduct_cstarMatrix_complex d).hasQWEP.of_surjective
    (tracialMatrixUltraproductMk_surjective ω d)

private lemma gnsStarAlgHom_apply_gnsVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (a : A) : f.gnsStarAlgHom a f.gnsVector = f.toGNS a := by
  rw [f.toGNS_apply]; exact f.gnsNonUnitalStarAlgHom_apply_gnsVector a

private lemma gnsStarAlgHom_apply_toGNS {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (a b : A) :
    f.gnsStarAlgHom a (f.toGNS b) = f.toGNS (a * b) := by
  rw [← gnsStarAlgHom_apply_gnsVector f b, ← gnsStarAlgHom_apply_gnsVector f (a * b), map_mul]; rfl

/-- Canonical GNS `*`-representation of `TracialMatrixUltraproduct ω d` on
`(lpMatrixUltralimitTrace ω d).GNS`. -/
def tracialMatrixUltraproductGNSRep :
    TracialMatrixUltraproduct ω d →⋆ₐ[ℂ]
      ((lpMatrixUltralimitTrace ω d).GNS →L[ℂ] (lpMatrixUltralimitTrace ω d).GNS) :=
  (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (tracialMatrixUltraproductIdeal ω d)
    (lpMatrixUltralimitTrace ω d).gnsStarAlgHom
    fun _ hx ↦ (TwoSidedIdeal.mem_ker _).mp hx).comp (toQuotEquiv ω d).toStarAlgHom

@[simp] theorem tracialMatrixUltraproductGNSRep_mk
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    tracialMatrixUltraproductGNSRep ω d (tracialMatrixUltraproductMk ω d x) =
      (lpMatrixUltralimitTrace ω d).gnsStarAlgHom x := by
  simp only [tracialMatrixUltraproductGNSRep, tracialMatrixUltraproductMk, StarAlgHom.comp_apply,
    StarAlgEquiv.toStarAlgHom_apply, StarAlgEquiv.apply_symm_apply,
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk]

private lemma tracialMatrixUltraproductMk_eq_zero_iff
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    tracialMatrixUltraproductMk ω d x = 0 ↔ x ∈ tracialMatrixUltraproductIdeal ω d := by
  simp only [tracialMatrixUltraproductMk, StarAlgHom.comp_apply,
    StarAlgEquiv.toStarAlgHom_apply, EmbeddingLike.map_eq_zero_iff,
    TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]

theorem tracialMatrixUltraproductGNSRep_injective :
    Function.Injective (tracialMatrixUltraproductGNSRep ω d) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro q hq; obtain ⟨x, rfl⟩ := tracialMatrixUltraproductMk_surjective ω d q
  rw [tracialMatrixUltraproductGNSRep_mk] at hq
  rw [tracialMatrixUltraproductMk_eq_zero_iff]; exact (TwoSidedIdeal.mem_ker _).mpr hq

theorem isometry_tracialMatrixUltraproductGNSRep :
    Isometry (tracialMatrixUltraproductGNSRep ω d) :=
  AddMonoidHomClass.isometry_of_norm (tracialMatrixUltraproductGNSRep ω d)
    (NonUnitalStarAlgHom.norm_map _ (tracialMatrixUltraproductGNSRep_injective ω d))

/-- The canonical tracial state on `TracialMatrixUltraproduct ω d` induced by the GNS vector
`(lpMatrixUltralimitTrace ω d).gnsVector`. -/
def tracialMatrixUltraproductTrace : TracialMatrixUltraproduct ω d →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun q ↦ ⟪(lpMatrixUltralimitTrace ω d).gnsVector,
        tracialMatrixUltraproductGNSRep ω d q (lpMatrixUltralimitTrace ω d).gnsVector⟫_ℂ
      map_add' := fun _ _ ↦ by rw [map_add, add_apply, inner_add_right]
      map_smul' := fun _ _ ↦ by
        rw [map_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    fun q hq ↦ by
      rw [StarOrderedRing.nonneg_iff] at hq
      induction hq using AddSubmonoid.closure_induction with
      | mem _ hx =>
        rcases hx with ⟨r, rfl⟩
        change 0 ≤ ⟪(lpMatrixUltralimitTrace ω d).gnsVector,
          tracialMatrixUltraproductGNSRep ω d (star r * r)
            (lpMatrixUltralimitTrace ω d).gnsVector⟫_ℂ
        rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; positivity
      | zero => simp
      | add x y _ _ hx hy =>
        change 0 ≤ ⟪(lpMatrixUltralimitTrace ω d).gnsVector,
          tracialMatrixUltraproductGNSRep ω d (x + y)
            (lpMatrixUltralimitTrace ω d).gnsVector⟫_ℂ
        rw [map_add, add_apply, inner_add_right]; exact add_nonneg hx hy

@[simp] theorem tracialMatrixUltraproductTrace_mk
    (x : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    tracialMatrixUltraproductTrace ω d (tracialMatrixUltraproductMk ω d x) =
      lpMatrixUltralimitTrace ω d x := by
  change ⟪(lpMatrixUltralimitTrace ω d).gnsVector,
    tracialMatrixUltraproductGNSRep ω d (tracialMatrixUltraproductMk ω d x)
      (lpMatrixUltralimitTrace ω d).gnsVector⟫_ℂ = _
  rw [tracialMatrixUltraproductGNSRep_mk, gnsStarAlgHom_apply_gnsVector,
    PositiveLinearMap.toGNS_apply, PositiveLinearMap.inner_gnsVector_coe]

theorem isTracialState_tracialMatrixUltraproductTrace :
    (tracialMatrixUltraproductTrace ω d).IsTracialState := by
  refine ⟨?_, fun q₁ q₂ ↦ ?_⟩
  · rw [← map_one (tracialMatrixUltraproductMk ω d), tracialMatrixUltraproductTrace_mk]
    exact (isTracialState_lpMatrixUltralimitTrace ω d).map_one
  · obtain ⟨x₁, rfl⟩ := tracialMatrixUltraproductMk_surjective ω d q₁
    obtain ⟨x₂, rfl⟩ := tracialMatrixUltraproductMk_surjective ω d q₂
    rw [← map_mul, ← map_mul, tracialMatrixUltraproductTrace_mk,
      tracialMatrixUltraproductTrace_mk]
    exact (isTracialState_lpMatrixUltralimitTrace ω d).map_mul_comm x₁ x₂

theorem isFaithful_tracialMatrixUltraproductTrace :
    IsFaithfulPositiveLinearMap (tracialMatrixUltraproductTrace ω d) := by
  intro q hq; obtain ⟨x, rfl⟩ := tracialMatrixUltraproductMk_surjective ω d q
  rw [← map_star, ← map_mul, tracialMatrixUltraproductTrace_mk] at hq
  let τ₀ := lpMatrixUltralimitTrace ω d; have hτ₀_tr := isTracialState_lpMatrixUltralimitTrace ω d
  have hvanish : ∀ y : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ,
      τ₀.gnsStarAlgHom x (τ₀.toGNS y) = 0 := fun y ↦ by
    have hnorm0 : ‖τ₀.gnsStarAlgHom x (τ₀.toGNS y)‖ ^ 2 = 0 := by
      have hre : ‖τ₀.gnsStarAlgHom x (τ₀.toGNS y)‖ ^ 2 = (τ₀ (star (x * y) * (x * y))).re := by
        rw [gnsStarAlgHom_apply_toGNS, norm_toGNS_sq_eq_re]
      have hy_le : y * star y ≤ (‖y * star y‖ : ℝ) • 1 := by
        simpa only [Algebra.algebraMap_eq_smul_one] using
          (mul_star_self_nonneg y).isSelfAdjoint.le_algebraMap_norm_self
      have hconj := star_left_conjugate_le_conjugate hy_le (star x)
      rw [star_star, ← Complex.coe_smul, mul_smul_comm, mul_one, smul_mul_assoc,
        Complex.coe_smul] at hconj
      have hmono := OrderHomClass.mono τ₀ hconj
      rw [← Complex.coe_smul, map_smul, smul_eq_mul, hτ₀_tr.map_mul_comm x (star x), hq,
        mul_zero] at hmono
      have htr_eq : τ₀ (star (x * y) * (x * y)) = τ₀ (x * (y * star y) * star x) := by
        rw [hτ₀_tr.map_mul_comm (star (x * y)) (x * y), star_mul, mul_assoc, mul_assoc, mul_assoc]
      have hnonneg : 0 ≤ τ₀ (star (x * y) * (x * y)) := τ₀.map_nonneg (star_mul_self_nonneg _)
      rw [htr_eq] at hnonneg; rw [hre, htr_eq, le_antisymm hmono hnonneg, Complex.zero_re]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact (tracialMatrixUltraproductMk_eq_zero_iff ω d x).mpr (by
    rw [tracialMatrixUltraproductIdeal, TwoSidedIdeal.mem_ker]
    ext v; exact τ₀.denseRange_toGNS.induction_on v (isClosed_eq
      (τ₀.gnsStarAlgHom x).continuous continuous_const) hvanish)

end UltraproductDefs
end TracialMatrixUltraproductSection

/-! ### 3. Residually Finite Group Embeddings and Right-Regular Conditional Expectations -/

section ResiduallyFiniteEmbedding

section PermMat
variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] (e : H ≃ Fin (Fintype.card H))

private def permMatrix (h : H) : CStarMatrix (Fin (Fintype.card H)) (Fin (Fintype.card H)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun a b ↦ if e.symm a = h * e.symm b then 1 else 0)

private lemma permMatrix_one : permMatrix e 1 = 1 := by
  ext a b; simp [permMatrix, CStarMatrix.one_apply]

private lemma permMatrix_mul (h₁ h₂ : H) :
    permMatrix e (h₁ * h₂) = permMatrix e h₁ * permMatrix e h₂ := by
  ext a c; rw [CStarMatrix.mul_apply, Finset.sum_eq_single (e (h₂ * e.symm c))]
  · simp [permMatrix, mul_assoc]
  · intro b _ hb
    have hne : e.symm b ≠ h₂ * e.symm c := fun heq ↦ hb (e.symm.injective (by simpa using heq))
    simp [permMatrix, ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma star_permMatrix (h : H) : star (permMatrix e h) = permMatrix e h⁻¹ := by
  ext a b; simp only [CStarMatrix.star_apply, permMatrix, CStarMatrix.ofMatrix_apply,
    Matrix.of_apply]
  by_cases hab : e.symm b = h * e.symm a
  · have h' : e.symm a = h⁻¹ * e.symm b := eq_inv_mul_iff_mul_eq.mpr hab.symm
    rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hab h1), star_one,
      ite_eq_left_iff.mpr (fun h1 ↦ absurd h' h1)]
  · have h' : e.symm a ≠ h⁻¹ * e.symm b := fun hc ↦ hab (eq_inv_mul_iff_mul_eq.mp hc).symm
    rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hab), star_zero,
      ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 h')]

private lemma permMatrix_mem_unitary (h : H) :
    permMatrix e h ∈ unitary (CStarMatrix (Fin (Fintype.card H)) (Fin (Fintype.card H)) ℂ) := by
  rw [Unitary.mem_iff, star_permMatrix, ← permMatrix_mul, ← permMatrix_mul, inv_mul_cancel,
    mul_inv_cancel, permMatrix_one]
  exact ⟨rfl, rfl⟩

private lemma normMatrixTrace_permMatrix_of_ne_one {h : H} (hh : h ≠ 1) :
    normMatrixTrace (Fintype.card H) (permMatrix e h) = 0 := by
  rw [normMatrixTrace_apply]
  have hdiag : ∀ a : Fin (Fintype.card H), permMatrix e h a a = 0 := fun a ↦ by
    have hne : e.symm a ≠ h * e.symm a := fun heq ↦
      hh (mul_right_cancel (heq.symm.trans (one_mul _).symm))
    simp only [permMatrix, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hne
  simp [hdiag]

end PermMat

section GroupToL2
private def groupAlgebraToL2 (Γ : Type*) [Group Γ] : GroupAlgebra Γ →ₗ[ℂ] L2Group Γ where
  toFun f := let _ : DecidableEq Γ := Classical.decEq Γ
    ReducedGroupCStarAlgebra.subtype Γ
      (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)) (lp.single 2 (1 : Γ) (1 : ℂ))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

private lemma groupAlgebraToL2_single {Γ : Type*} [Group Γ] [DecidableEq Γ] (g : Γ) (c : ℂ) :
    groupAlgebraToL2 Γ (GroupAlgebra.single g c) = c • lp.single 2 g (1 : ℂ) := by
  dsimp only [groupAlgebraToL2, LinearMap.coe_mk, AddHom.coe_mk]
  have heq : (let _ : DecidableEq Γ := Classical.decEq Γ; lp.single 2 (1 : Γ) (1 : ℂ) :
      L2Group Γ) = lp.single 2 (1 : Γ) (1 : ℂ) := by ext h; by_cases hh : h = 1 <;> simp [hh]
  rw [heq, show GroupAlgebra.single g c = c • GroupAlgebra.single g 1 by simp, map_smul,
    map_smul, map_smul, smul_apply, ← GroupCStarAlgebra.coe_ofGroup,
    ← ReducedGroupCStarAlgebra.coe_ofGroup, ReducedGroupCStarAlgebra.subtype_ofGroup,
    leftRegularUnitary_apply_single, mul_one]

private lemma groupAlgebraToL2_apply {Γ : Type*} [Group Γ] (f : GroupAlgebra Γ) (h : Γ) :
    groupAlgebraToL2 Γ f h = f.coeff h := by
  classical
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single_case g c =>
    rw [groupAlgebraToL2_single, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases hgh : h = g
    · subst hgh; simp
    · rw [GroupAlgebra.coeff_single_ne (Ne.symm hgh)]; simp [hgh]

private lemma groupAlgebraToL2_injective (Γ : Type*) [Group Γ] :
    Function.Injective (groupAlgebraToL2 Γ) := fun x y hxy ↦ by
  ext h; rw [← groupAlgebraToL2_apply x h, ← groupAlgebraToL2_apply y h, hxy]

private lemma denseRange_groupAlgebraToL2 (Γ : Type*) [Group Γ] :
    DenseRange (groupAlgebraToL2 Γ) := by
  classical
  intro ξ
  refine mem_closure_of_tendsto
    (lp.hasSum_single (E := fun _ : Γ ↦ ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ)
    (Eventually.of_forall fun s ↦ ⟨∑ g ∈ s, GroupAlgebra.single g (ξ g), ?_⟩)
  rw [map_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [groupAlgebraToL2_single]
  ext h; simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma denseRange_groupAlgebraToL2_subtypeL (Γ : Type*) [Group Γ] :
    DenseRange (LinearMap.range (groupAlgebraToL2 Γ)).subtypeL :=
  (show Dense (LinearMap.range (groupAlgebraToL2 Γ) : Set (L2Group Γ)) from
    fun ξ ↦ by simpa [LinearMap.coe_range] using denseRange_groupAlgebraToL2 Γ ξ).denseRange_val
end GroupToL2

section GNSRight
variable {I : Type u} (ω : Ultrafilter I) (d : I → ℕ) [∀ i, NeZero (d i)]
  (u : unitary (CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ))

private def gnsRightOp :
    (lpMatrixUltralimitTrace ω d).GNS →L[ℂ] (lpMatrixUltralimitTrace ω d).GNS :=
  let τ₀ := lpMatrixUltralimitTrace ω d
  have hτ₀_tr := isTracialState_lpMatrixUltralimitTrace ω d
  let mulLin : τ₀.PreGNS →ₗ[ℂ] τ₀.GNS :=
    { toFun := fun z ↦ ↑(τ₀.toPreGNS (τ₀.ofPreGNS z * (u : CStarLpProduct _)))
      map_add' := fun z₁ z₂ ↦ by simp [add_mul, UniformSpace.Completion.coe_add]
      map_smul' := fun c z ↦ by simp [UniformSpace.Completion.coe_smul] }
  have hnorm : ∀ z : τ₀.PreGNS, ‖mulLin z‖ ≤ 1 * ‖z‖ := fun z ↦ by
    rw [one_mul]; refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    apply Complex.ofReal_injective; push_cast
    change (↑‖(↑(τ₀.toPreGNS (τ₀.ofPreGNS z * ↑u)) : τ₀.GNS)‖ ^ 2 : ℂ) = ↑‖z‖ ^ 2
    rw [UniformSpace.Completion.norm_coe, τ₀.preGNS_norm_sq, τ₀.preGNS_norm_sq,
      τ₀.ofPreGNS_toPreGNS, star_mul]
    calc τ₀ ((star (u : CStarLpProduct _) * star (τ₀.ofPreGNS z)) *
          (τ₀.ofPreGNS z * (u : CStarLpProduct _)))
        = τ₀ (star (u : CStarLpProduct _) *
            ((star (τ₀.ofPreGNS z) * τ₀.ofPreGNS z) * (u : CStarLpProduct _))) := by
          simp only [mul_assoc]
      _ = τ₀ ((star (τ₀.ofPreGNS z) * τ₀.ofPreGNS z) *
            ((u : CStarLpProduct _) * star (u : CStarLpProduct _))) := by
          rw [hτ₀_tr.map_mul_comm, mul_assoc]
      _ = τ₀ (star (τ₀.ofPreGNS z) * τ₀.ofPreGNS z) := by
          rw [← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]
  (mulLin.mkContinuous 1 hnorm).extend (UniformSpace.Completion.toComplL (α := τ₀.PreGNS) (S := ℂ))

private lemma gnsRightOp_apply_toGNS
    (y : CStarLpProduct fun i ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ) :
    gnsRightOp ω d u ((lpMatrixUltralimitTrace ω d).toGNS y) =
      (lpMatrixUltralimitTrace ω d).toGNS (y * (u : CStarLpProduct _)) := by
  let τ₀ := lpMatrixUltralimitTrace ω d
  rw [τ₀.toGNS_apply, τ₀.toGNS_apply]
  change (_ : τ₀.PreGNS →L[ℂ] τ₀.GNS).extend
    (UniformSpace.Completion.toComplL (α := τ₀.PreGNS) (S := ℂ))
    (UniformSpace.Completion.toComplL (α := τ₀.PreGNS) (S := ℂ) (τ₀.toPreGNS y)) = _
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)]
  change (↑(τ₀.toPreGNS (τ₀.ofPreGNS (τ₀.toPreGNS y) * ↑u)) : τ₀.GNS) = ↑(τ₀.toPreGNS (y * ↑u))
  rw [τ₀.ofPreGNS_toPreGNS]

private lemma gnsRightOp_comm_rep (q : TracialMatrixUltraproduct ω d) :
    (tracialMatrixUltraproductGNSRep ω d q).comp (gnsRightOp ω d u) =
      (gnsRightOp ω d u).comp (tracialMatrixUltraproductGNSRep ω d q) := by
  obtain ⟨x, rfl⟩ := tracialMatrixUltraproductMk_surjective ω d q
  rw [tracialMatrixUltraproductGNSRep_mk]; let τ₀ := lpMatrixUltralimitTrace ω d
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine τ₀.denseRange_toGNS.induction_on v (isClosed_eq
    ((τ₀.gnsStarAlgHom x).continuous.comp (gnsRightOp ω d u).continuous)
    ((gnsRightOp ω d u).continuous.comp (τ₀.gnsStarAlgHom x).continuous)) fun y ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [gnsRightOp_apply_toGNS, gnsStarAlgHom_apply_toGNS, gnsStarAlgHom_apply_toGNS,
    gnsRightOp_apply_toGNS, mul_assoc]

private lemma gnsRightOp_adjoint : (gnsRightOp ω d u).adjoint = gnsRightOp ω d u⁻¹ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro w z; let τ₀ := lpMatrixUltralimitTrace ω d
  refine τ₀.denseRange_toGNS.induction_on w (isClosed_eq
    ((gnsRightOp ω d u⁻¹).continuous.inner continuous_const)
    (continuous_id.inner continuous_const)) fun y₁ ↦ ?_
  refine τ₀.denseRange_toGNS.induction_on z (isClosed_eq
    (continuous_const.inner continuous_id)
    (continuous_const.inner (gnsRightOp ω d u).continuous)) fun y₂ ↦ ?_
  rw [gnsRightOp_apply_toGNS, gnsRightOp_apply_toGNS,
    τ₀.toGNS_apply, τ₀.toGNS_apply, τ₀.toGNS_apply, τ₀.toGNS_apply,
    UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    τ₀.preGNS_inner_def, τ₀.preGNS_inner_def, τ₀.ofPreGNS_toPreGNS, τ₀.ofPreGNS_toPreGNS,
    τ₀.ofPreGNS_toPreGNS, τ₀.ofPreGNS_toPreGNS, star_mul, ← Unitary.star_eq_inv,
    Unitary.coe_star, star_star, mul_assoc]
  rw [← mul_assoc (star y₁) y₂]
  exact (isTracialState_lpMatrixUltralimitTrace ω d).map_mul_comm (u : CStarLpProduct _)
    (star y₁ * y₂)
end GNSRight

section RFEmbedding
variable {I : Type u} (ω : Ultrafilter I) (Γ : Type*) [Group Γ] (G : I → Type*)
  [∀ i, Group (G i)] [∀ i, Fintype (G i)]

private def lpPermRep (π : ∀ i, Γ →* G i) :
    Γ →* unitary (CStarLpProduct fun i ↦ CStarMatrix (Fin (Fintype.card (G i)))
      (Fin (Fintype.card (G i))) ℂ) where
  toFun g :=
    let _ (i : I) : DecidableEq (G i) := Classical.decEq (G i)
    let elem : CStarLpProduct fun i ↦ CStarMatrix (Fin (Fintype.card (G i)))
        (Fin (Fintype.card (G i))) ℂ :=
      CStarLpProduct.ofFun (fun i ↦ permMatrix (Fintype.equivFin (G i)) (π i g))
        ⟨1, fun i ↦ norm_unitary_le_one
          ⟨permMatrix (Fintype.equivFin (G i)) (π i g),
            permMatrix_mem_unitary (Fintype.equivFin (G i)) (π i g)⟩⟩
    ⟨elem, by
      rw [Unitary.mem_iff]; constructor
      · ext i a b; simp only [elem, CStarLpProduct.mul_apply, CStarLpProduct.star_apply,
          CStarLpProduct.ofFun_apply, CStarLpProduct.one_apply]
        rw [star_permMatrix, ← permMatrix_mul, ← map_inv, ← map_mul, inv_mul_cancel, map_one,
          permMatrix_one]
      · ext i a b; simp only [elem, CStarLpProduct.mul_apply, CStarLpProduct.star_apply,
          CStarLpProduct.ofFun_apply, CStarLpProduct.one_apply]
        rw [star_permMatrix, ← permMatrix_mul, ← map_inv, ← map_mul, mul_inv_cancel, map_one,
          permMatrix_one]⟩
  map_one' := by
    let _ (i : I) : DecidableEq (G i) := Classical.decEq (G i)
    ext i a b; simp [CStarLpProduct.ofFun_apply, permMatrix_one]
  map_mul' g₁ g₂ := by
    let _ (i : I) : DecidableEq (G i) := Classical.decEq (G i)
    ext i a b; simp [CStarLpProduct.ofFun_apply, permMatrix_mul]

private lemma lpPermRep_apply_coord [∀ i, DecidableEq (G i)]
    (π : ∀ i, Γ →* G i) (g : Γ) (i : I) :
    (lpPermRep Γ G π g : CStarLpProduct fun j ↦ CStarMatrix (Fin (Fintype.card (G j)))
      (Fin (Fintype.card (G j))) ℂ) i = permMatrix (Fintype.equivFin (G i)) (π i g) := by
  change (CStarLpProduct.ofFun (fun j ↦
    @permMatrix (G j) _ _ (Classical.decEq (G j)) (Fintype.equivFin (G j)) (π j g))
    ⟨1, fun j ↦ norm_unitary_le_one
      ⟨@permMatrix (G j) _ _ (Classical.decEq (G j)) (Fintype.equivFin (G j)) (π j g),
        @permMatrix_mem_unitary (G j) _ _ (Classical.decEq (G j)) _ _⟩⟩) i = _
  rw [CStarLpProduct.ofFun_apply]; congr 1; exact Subsingleton.elim _ _

variable [∀ i, Nonempty (G i)] (π : ∀ i, Γ →* G i)

private def lpPermGroupAlgebraHom : GroupAlgebra Γ →⋆ₐ[ℂ] CStarLpProduct fun i ↦
      CStarMatrix (Fin (Fintype.card (G i))) (Fin (Fintype.card (G i))) ℂ :=
  GroupAlgebra.lift (lpPermRep Γ G π)

private def quotPermGroupAlgebraHom :
    GroupAlgebra Γ →⋆ₐ[ℂ] TracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i)) :=
  (tracialMatrixUltraproductMk ω (fun i ↦ Fintype.card (G i))).comp (lpPermGroupAlgebraHom Γ G π)

private lemma trace_quotPermGroupAlgebraHom
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) (f : GroupAlgebra Γ) :
    tracialMatrixUltraproductTrace ω (fun i ↦ Fintype.card (G i))
        (quotPermGroupAlgebraHom ω Γ G π f) =
      canonicalReducedGroupTrace Γ
        (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f)) := by
  classical
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single_case g c =>
    let x : CStarLpProduct fun i ↦ CStarMatrix (Fin (Fintype.card (G i)))
        (Fin (Fintype.card (G i))) ℂ := (lpPermRep Γ G π g : CStarLpProduct _)
    have hL : tracialMatrixUltraproductTrace ω (fun i ↦ Fintype.card (G i))
        (quotPermGroupAlgebraHom ω Γ G π (GroupAlgebra.single g c)) =
        c * lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i)) x := by
      dsimp only [quotPermGroupAlgebraHom, lpPermGroupAlgebraHom, x]
      rw [StarAlgHom.comp_apply, GroupAlgebra.lift_single, map_smul, map_smul,
        tracialMatrixUltraproductTrace_mk, smul_eq_mul]
    have hR : canonicalReducedGroupTrace Γ
        (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ (GroupAlgebra.single g c))) =
        c * canonicalReducedGroupTrace Γ (ReducedGroupCStarAlgebra.ofGroup Γ g) := by
      rw [show GroupAlgebra.single g c = c • GroupAlgebra.single g 1 by simp, map_smul, map_smul,
        map_smul, smul_eq_mul, ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup]
    rw [hL, hR]; congr 1; by_cases hg : g = 1
    · subst hg
      have hx1 : x = 1 := by dsimp [x]; rw [(lpPermRep Γ G π).map_one, Submonoid.coe_one]
      rw [hx1, (isTracialState_lpMatrixUltralimitTrace ω _).map_one,
        (ReducedGroupCStarAlgebra.ofGroup Γ).map_one, Submonoid.coe_one,
        canonicalReducedGroupTrace_one]
    · rw [canonicalReducedGroupTrace_ofGroup_of_ne_one hg]
      refine lpMatrixUltralimitTrace_eq_of_eventually_eq ω (fun i ↦ Fintype.card (G i)) x 0 ?_
      filter_upwards [hsep g hg] with i hi
      change normMatrixTrace (Fintype.card (G i)) (x i) = 0
      rw [show x i = permMatrix (Fintype.equivFin (G i)) (π i g) from
        lpPermRep_apply_coord (Γ := Γ) G π g i]
      exact normMatrixTrace_permMatrix_of_ne_one _ hi

/-- Isometric unital `*`-homomorphism from `ReducedGroupCStarAlgebra Γ` into the tracial matrix
ultraproduct `TracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i))`, induced by a family of
group homomorphisms `π i : Γ →* G i` into finite nonempty groups separating points along `ω`. -/
def reducedGroupToTracialMatrixUltraproduct
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    ReducedGroupCStarAlgebra Γ →⋆ₐ[ℂ]
      TracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i)) :=
  extendOfTracialStateEq
    (tracialMatrixUltraproductTrace ω (fun i ↦ Fintype.card (G i)))
    (isFaithful_tracialMatrixUltraproductTrace ω (fun i ↦ Fintype.card (G i)))
    (quotPermGroupAlgebraHom ω Γ G π) (trace_quotPermGroupAlgebraHom ω Γ G π hsep)

theorem isometry_reducedGroupToTracialMatrixUltraproduct
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    Isometry (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep) :=
  isometry_extendOfTracialStateEq _ _ _ _

private lemma norm_lpPermGroupAlgebraHom_eq
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) (f : GroupAlgebra Γ) :
    ‖(lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))).toGNS
      (lpPermGroupAlgebraHom Γ G π f)‖ = ‖groupAlgebraToL2 Γ f‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_; rw [norm_toGNS_sq_eq_re]
  have htr : lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))
      (star (lpPermGroupAlgebraHom Γ G π f) * lpPermGroupAlgebraHom Γ G π f) =
      canonicalReducedGroupTrace Γ
        (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ (star f * f))) := by
    rw [← map_star, ← map_mul, ← tracialMatrixUltraproductTrace_mk ω (fun i ↦ Fintype.card (G i))]
    exact trace_quotPermGroupAlgebraHom ω Γ G π hsep (star f * f)
  rw [htr, map_mul, map_star, map_mul, map_star,
    ← norm_toGNS_sq_eq_re (canonicalReducedGroupTrace Γ),
      norm_toGNS_canonicalReducedGroupTrace]; rfl

private def gnsInclusionL2 (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    L2Group Γ →L[ℂ] (lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))).GNS :=
  let S := LinearMap.range (groupAlgebraToL2 Γ)
  let e : GroupAlgebra Γ ≃ₗ[ℂ] S :=
    LinearEquiv.ofInjective (groupAlgebraToL2 Γ) (groupAlgebraToL2_injective Γ)
  let τ₀ := lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))
  let V₀Lin : S →ₗ[ℂ] τ₀.GNS :=
    (τ₀.toGNS.toLinearMap.comp (lpPermGroupAlgebraHom Γ G π).toLinearMap).comp e.symm.toLinearMap
  have hV₀_norm : ∀ y : S, ‖V₀Lin y‖ = ‖(y : L2Group Γ)‖ := fun y ↦ by
    obtain ⟨f, rfl⟩ := e.surjective y
    change ‖τ₀.toGNS (lpPermGroupAlgebraHom Γ G π (e.symm (e f)))‖ = ‖groupAlgebraToL2 Γ f‖
    rw [e.symm_apply_apply]; exact norm_lpPermGroupAlgebraHom_eq ω Γ G π hsep f
  (V₀Lin.mkContinuous 1 fun y ↦ by rw [one_mul]; exact (hV₀_norm y).le).extend S.subtypeL

private lemma gnsInclusionL2_apply_groupAlgebra
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) (f : GroupAlgebra Γ) :
    gnsInclusionL2 ω Γ G π hsep (groupAlgebraToL2 Γ f) =
      (lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))).toGNS
        (lpPermGroupAlgebraHom Γ G π f) := by
  let S := LinearMap.range (groupAlgebraToL2 Γ)
  let e : GroupAlgebra Γ ≃ₗ[ℂ] S :=
    LinearEquiv.ofInjective (groupAlgebraToL2 Γ) (groupAlgebraToL2_injective Γ)
  change (_ : S →L[ℂ] _).extend S.subtypeL (S.subtypeL (e f)) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_groupAlgebraToL2_subtypeL Γ)
    isometry_subtype_coe.isUniformInducing]
  change (lpMatrixUltralimitTrace ω (fun i ↦ Fintype.card (G i))).toGNS
    (lpPermGroupAlgebraHom Γ G π (e.symm (e f))) = _; rw [e.symm_apply_apply]

private lemma isometry_gnsInclusionL2
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    Isometry (gnsInclusionL2 ω Γ G π hsep) := by
  refine AddMonoidHomClass.isometry_of_norm (gnsInclusionL2 ω Γ G π hsep) fun ξ ↦ ?_
  refine (denseRange_groupAlgebraToL2 Γ).induction_on ξ
    (isClosed_eq (gnsInclusionL2 ω Γ G π hsep).continuous.norm continuous_norm) fun f ↦ ?_
  rw [gnsInclusionL2_apply_groupAlgebra]; exact norm_lpPermGroupAlgebraHom_eq ω Γ G π hsep f

private lemma gnsInclusionL2_adjoint_comp_self
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    (gnsInclusionL2 ω Γ G π hsep).adjoint.comp (gnsInclusionL2 ω Γ G π hsep) = 1 :=
  (ContinuousLinearMap.isometry_iff_adjoint_comp_self (gnsInclusionL2 ω Γ G π hsep)).mp
    (isometry_gnsInclusionL2 ω Γ G π hsep)

private lemma gnsInclusionL2_intertwine_left
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1)
    (a : ReducedGroupCStarAlgebra Γ) (ξ : L2Group Γ) :
    gnsInclusionL2 ω Γ G π hsep (ReducedGroupCStarAlgebra.subtype Γ a ξ) =
      tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i))
        (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep a)
        (gnsInclusionL2 ω Γ G π hsep ξ) := by
  have hcontA1 : Continuous fun x : ReducedGroupCStarAlgebra Γ ↦
      gnsInclusionL2 ω Γ G π hsep (ReducedGroupCStarAlgebra.subtype Γ x ξ) :=
    (gnsInclusionL2 ω Γ G π hsep).continuous.comp
      ((ContinuousLinearMap.apply ℂ (L2Group Γ) ξ).continuous.comp
        (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
          (ReducedGroupCStarAlgebra.subtype Γ)))
  have hcontA2 : Continuous fun x : ReducedGroupCStarAlgebra Γ ↦
      tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i))
        (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep x)
        (gnsInclusionL2 ω Γ G π hsep ξ) :=
    (ContinuousLinearMap.apply ℂ _ (gnsInclusionL2 ω Γ G π hsep ξ)).continuous.comp
      ((NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
        (tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i)))).comp
        (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
          (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep)))
  refine (denseRange_reducedGroup_ofGroupAlgebra Γ).induction_on a
    (isClosed_eq hcontA1 hcontA2) fun f₁ ↦ ?_
  refine (denseRange_groupAlgebraToL2 Γ).induction_on ξ (isClosed_eq
    ((gnsInclusionL2 ω Γ G π hsep).continuous.comp
      (ReducedGroupCStarAlgebra.subtype Γ _).continuous)
    ((tracialMatrixUltraproductGNSRep ω _ _).continuous.comp
      (gnsInclusionL2 ω Γ G π hsep).continuous)) fun f₂ ↦ ?_
  have hsub : ReducedGroupCStarAlgebra.subtype Γ
      (canonicalQuotient Γ (GroupCStarAlgebra.ofGroupAlgebra Γ f₁)) (groupAlgebraToL2 Γ f₂) =
      groupAlgebraToL2 Γ (f₁ * f₂) := by
    dsimp only [groupAlgebraToL2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul]
  rw [hsub, gnsInclusionL2_apply_groupAlgebra, gnsInclusionL2_apply_groupAlgebra,
    reducedGroupToTracialMatrixUltraproduct, extendOfTracialStateEq_ofGroupAlgebra]
  dsimp [quotPermGroupAlgebraHom]
  rw [tracialMatrixUltraproductGNSRep_mk, map_mul, gnsStarAlgHom_apply_toGNS]

private lemma gnsInclusionL2_intertwine_right
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) (k : Γ) :
    (gnsInclusionL2 ω Γ G π hsep).comp (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ) =
      (gnsRightOp ω (fun i ↦ Fintype.card (G i)) (lpPermRep Γ G π k⁻¹)).comp
        (gnsInclusionL2 ω Γ G π hsep) := by
  classical
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  refine (denseRange_groupAlgebraToL2 Γ).induction_on ξ (isClosed_eq
    ((gnsInclusionL2 ω Γ G π hsep).continuous.comp (rightRegularEquiv k).continuous)
    ((gnsRightOp ω _ _).continuous.comp (gnsInclusionL2 ω Γ G π hsep).continuous)) fun f ↦ ?_
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [ContinuousLinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
  | single_case g c =>
    simp only [ContinuousLinearMap.comp_apply]
    have hL : (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ)
        (groupAlgebraToL2 Γ (GroupAlgebra.single g c)) =
        groupAlgebraToL2 Γ (GroupAlgebra.single (g * k⁻¹) c) := by
      change rightRegularEquiv k (groupAlgebraToL2 Γ (GroupAlgebra.single g c)) = _
      rw [groupAlgebraToL2_single, groupAlgebraToL2_single, map_smul]; congr 1; ext h
      rw [rightRegularEquiv_apply]; simp only [lp.single_apply, Pi.single_apply]
      by_cases hgh : h * k = g
      · rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hgh h1),
          ite_eq_left_iff.mpr (fun h1 ↦ absurd (eq_mul_inv_iff_mul_eq.mpr hgh) h1)]
      · rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hgh),
          ite_eq_right_iff.mpr (fun h1 ↦ absurd (eq_mul_inv_iff_mul_eq.mp h1) hgh)]
    rw [hL, gnsInclusionL2_apply_groupAlgebra, gnsInclusionL2_apply_groupAlgebra]
    dsimp [lpPermGroupAlgebraHom]
    rw [GroupAlgebra.lift_single, GroupAlgebra.lift_single, map_smul, map_smul, map_smul,
      gnsRightOp_apply_toGNS, ← Submonoid.coe_mul, ← map_mul]

/-- The unital completely positive conditional expectation from `TracialMatrixUltraproduct ω d`
into `L2Group Γ →L[ℂ] L2Group Γ`, constructed by compressing the GNS representation along the
canonical embedding `L2Group Γ →L[ℂ] GNS`. -/
def tracialMatrixUltraproductToL2Expectation
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) :
    UCPMap (TracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i)))
      (L2Group Γ →L[ℂ] L2Group Γ) :=
  let V := gnsInclusionL2 ω Γ G π hsep
  let Ecp := compressionCP
    (tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i))).toNonUnitalStarAlgHom V
  UCPMap.ofCompletelyPositiveMap Ecp (by
    dsimp [Ecp]; rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact gnsInclusionL2_adjoint_comp_self ω Γ G π hsep)

theorem tracialMatrixUltraproductToL2Expectation_comp_emb
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1) (a : ReducedGroupCStarAlgebra Γ) :
    tracialMatrixUltraproductToL2Expectation ω Γ G π hsep
        (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep a) =
      ReducedGroupCStarAlgebra.subtype Γ a := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  change (gnsInclusionL2 ω Γ G π hsep).adjoint
    (tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i))
      (reducedGroupToTracialMatrixUltraproduct ω Γ G π hsep a)
      (gnsInclusionL2 ω Γ G π hsep ξ)) = ReducedGroupCStarAlgebra.subtype Γ a ξ
  rw [← gnsInclusionL2_intertwine_left ω Γ G π hsep a ξ]
  have h1 := DFunLike.congr_fun (gnsInclusionL2_adjoint_comp_self ω Γ G π hsep)
    (ReducedGroupCStarAlgebra.subtype Γ a ξ)
  simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using h1

private lemma rightRegularEquiv_adjoint (k : Γ) :
    (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ).adjoint =
      (rightRegularEquiv k⁻¹ : L2Group Γ →L[ℂ] L2Group Γ) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  change ⟪rightRegularEquiv k⁻¹ x, y⟫_ℂ = ⟪x, rightRegularEquiv k y⟫_ℂ
  calc ⟪rightRegularEquiv k⁻¹ x, y⟫_ℂ
      = ⟪rightRegularEquiv k (rightRegularEquiv k⁻¹ x), rightRegularEquiv k y⟫_ℂ :=
        ((rightRegularEquiv k).inner_map_map _ _).symm
    _ = ⟪x, rightRegularEquiv k y⟫_ℂ := by congr 1; ext h; simp [mul_assoc]

theorem commute_rightRegular_tracialMatrixUltraproductToL2Expectation
    (hsep : ∀ g : Γ, g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1)
    (q : TracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i))) (k : Γ) :
    tracialMatrixUltraproductToL2Expectation ω Γ G π hsep q *
        (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ) =
      (rightRegularEquiv k : L2Group Γ →L[ℂ] L2Group Γ) *
        tracialMatrixUltraproductToL2Expectation ω Γ G π hsep q := by
  let V := gnsInclusionL2 ω Γ G π hsep
  let πq := tracialMatrixUltraproductGNSRep ω (fun i ↦ Fintype.card (G i)) q
  let Rk := gnsRightOp ω (fun i ↦ Fintype.card (G i)) (lpPermRep Γ G π k⁻¹)
  let Rkinv := gnsRightOp ω (fun i ↦ Fintype.card (G i)) (lpPermRep Γ G π k)
  let ρk : L2Group Γ →L[ℂ] L2Group Γ := rightRegularEquiv k
  let ρkinv : L2Group Γ →L[ℂ] L2Group Γ := rightRegularEquiv k⁻¹
  have hVR : V.comp ρk = Rk.comp V := gnsInclusionL2_intertwine_right ω Γ G π hsep k
  have hVRinv : V.comp ρkinv = Rkinv.comp V := by
    simpa only [ρkinv, Rkinv, inv_inv] using gnsInclusionL2_intertwine_right ω Γ G π hsep k⁻¹
  have hVadj : ρk.comp V.adjoint = V.adjoint.comp Rk := by
    have hadj := congrArg ContinuousLinearMap.adjoint hVRinv
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
    have hρ : ρkinv.adjoint = ρk := by
      simpa only [ρkinv, ρk, inv_inv] using rightRegularEquiv_adjoint Γ k⁻¹
    have hR : Rkinv.adjoint = Rk := by
      simpa only [Rkinv, Rk, ← map_inv, inv_inv] using
        gnsRightOp_adjoint ω (fun i ↦ Fintype.card (G i)) (lpPermRep Γ G π k)
    rwa [hρ, hR] at hadj
  have hcomm : πq.comp Rk = Rk.comp πq :=
    gnsRightOp_comm_rep ω (fun i ↦ Fintype.card (G i)) (lpPermRep Γ G π k⁻¹) q
  change (V.adjoint.comp (πq.comp V)).comp ρk = ρk.comp (V.adjoint.comp (πq.comp V))
  calc (V.adjoint.comp (πq.comp V)).comp ρk
      = V.adjoint.comp (πq.comp (V.comp ρk)) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = V.adjoint.comp ((πq.comp Rk).comp V) := by
      rw [hVR]; simp only [ContinuousLinearMap.comp_assoc]
    _ = (V.adjoint.comp Rk).comp (πq.comp V) := by
      rw [hcomm]; simp only [ContinuousLinearMap.comp_assoc]
    _ = ρk.comp (V.adjoint.comp (πq.comp V)) := by
      rw [← hVadj]; simp only [ContinuousLinearMap.comp_assoc]

end RFEmbedding
end ResiduallyFiniteEmbedding

/-! ### 4. Subgroup Isometric Embeddings, Equiv Transport, and UCP Retractions -/

section SubgroupMapAndRetract
variable {Γ₁ : Type u} {Γ₂ : Type v} [Group Γ₁] [Group Γ₂]

private def subgroupGroupAlgebraHom (φ : Γ₁ →* Γ₂) :
    GroupAlgebra Γ₁ →⋆ₐ[ℂ] ReducedGroupCStarAlgebra Γ₂ :=
  GroupAlgebra.lift ((ReducedGroupCStarAlgebra.ofGroup Γ₂).comp φ)

private lemma trace_subgroupGroupAlgebraHom (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ)
    (f : GroupAlgebra Γ₁) :
    canonicalReducedGroupTrace Γ₂ (subgroupGroupAlgebraHom φ f) =
      canonicalReducedGroupTrace Γ₁
        (canonicalQuotient Γ₁ (GroupCStarAlgebra.ofGroupAlgebra Γ₁ f)) := by
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single_case g c =>
    have hL : canonicalReducedGroupTrace Γ₂ (subgroupGroupAlgebraHom φ (GroupAlgebra.single g c)) =
        c * canonicalReducedGroupTrace Γ₂ (ReducedGroupCStarAlgebra.ofGroup Γ₂ (φ g)) := by
      simp [subgroupGroupAlgebraHom]
    have hR : canonicalReducedGroupTrace Γ₁
        (canonicalQuotient Γ₁ (GroupCStarAlgebra.ofGroupAlgebra Γ₁ (GroupAlgebra.single g c))) =
        c * canonicalReducedGroupTrace Γ₁ (ReducedGroupCStarAlgebra.ofGroup Γ₁ g) := by
      rw [show GroupAlgebra.single g c = c • GroupAlgebra.single g 1 by simp, map_smul, map_smul,
        map_smul, smul_eq_mul, ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup]
    rw [hL, hR]; congr 1; by_cases hg : g = 1
    · subst hg; simp
    · rw [canonicalReducedGroupTrace_ofGroup_of_ne_one hg,
        canonicalReducedGroupTrace_ofGroup_of_ne_one (fun h1 ↦ hg (hφ (h1.trans (map_one φ).symm)))]

/-- Isometric unital `*`-homomorphism `ReducedGroupCStarAlgebra Γ₁ →⋆ₐ[ℂ]
ReducedGroupCStarAlgebra Γ₂` induced by an injective group homomorphism `φ : Γ₁ →* Γ₂`. -/
def reducedGroupCStarAlgebraMap (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ) :
    ReducedGroupCStarAlgebra Γ₁ →⋆ₐ[ℂ] ReducedGroupCStarAlgebra Γ₂ :=
  extendOfTracialStateEq (canonicalReducedGroupTrace Γ₂)
    (isFaithfulPositiveLinearMap_canonicalReducedGroupTrace Γ₂)
    (subgroupGroupAlgebraHom φ) (trace_subgroupGroupAlgebraHom φ hφ)

theorem isometry_reducedGroupCStarAlgebraMap (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ) :
    Isometry (reducedGroupCStarAlgebraMap φ hφ) := isometry_extendOfTracialStateEq _ _ _ _

@[simp] theorem reducedGroupCStarAlgebraMap_ofGroup (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ)
    (g : Γ₁) :
    reducedGroupCStarAlgebraMap φ hφ (ReducedGroupCStarAlgebra.ofGroup Γ₁ g) =
      ReducedGroupCStarAlgebra.ofGroup Γ₂ (φ g) := by
  rw [reducedGroupCStarAlgebraMap, extendOfTracialStateEq_ofGroup]; simp [subgroupGroupAlgebraHom]

private def pushL2 (φ : Γ₁ → Γ₂) (hφ : Function.Injective φ) : L2Group Γ₁ →ₗᵢ[ℂ] L2Group Γ₂ :=
  let pushFun (ξ : L2Group Γ₁) : Γ₂ → ℂ := by
    classical exact fun y ↦ if hy : y ∈ Set.range φ then ξ (Classical.choose hy) else 0
  have hpush_eq (ξ : L2Group Γ₁) (x : Γ₁) : pushFun ξ (φ x) = ξ x := by
    classical have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩
    dsimp [pushFun]; rw [dite_eq_left hx, hφ (Classical.choose_spec hx)]
  have hpush_zero (ξ : L2Group Γ₁) {y : Γ₂} (hy : y ∉ Set.range φ) : pushFun ξ y = 0 := by
    classical dsimp [pushFun]; rw [dite_eq_right hy]
  have hmem (ξ : L2Group Γ₁) : Memℓp (pushFun ξ) 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff hp]; obtain ⟨s, hs⟩ := (lp.memℓp ξ).summable hp
    refine ⟨s, (hφ.hasSum_iff (f := fun y ↦ ‖pushFun ξ y‖ ^ (2 : ℝ≥0∞).toReal) fun y hy ↦ by
      rw [hpush_zero ξ hy, norm_zero, Real.zero_rpow hp.ne']).mp (hs.congr_fun fun x ↦ by
      simp [hpush_eq])⟩
  { toFun := fun ξ ↦ ⟨pushFun ξ, hmem ξ⟩
    map_add' := fun ξ₁ ξ₂ ↦ by
      ext y; by_cases hy : y ∈ Set.range φ
      · obtain ⟨x, rfl⟩ := hy
        change pushFun (ξ₁ + ξ₂) (φ x) = pushFun ξ₁ (φ x) + pushFun ξ₂ (φ x); simp [hpush_eq]
      · change pushFun (ξ₁ + ξ₂) y = pushFun ξ₁ y + pushFun ξ₂ y; simp [hpush_zero _ hy]
    map_smul' := fun c ξ ↦ by
      ext y; by_cases hy : y ∈ Set.range φ
      · obtain ⟨x, rfl⟩ := hy
        change pushFun (c • ξ) (φ x) = c * pushFun ξ (φ x); simp [hpush_eq]
      · change pushFun (c • ξ) y = c * pushFun ξ y; simp [hpush_zero _ hy]
    norm_map' := fun ξ ↦ by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
      change ‖(⟨pushFun ξ, hmem ξ⟩ : L2Group Γ₂)‖ ^ (2 : ℝ≥0∞).toReal = ‖ξ‖ ^ (2 : ℝ≥0∞).toReal
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
      refine (hφ.tsum_eq (f := fun y ↦ ‖pushFun ξ y‖ ^ (2 : ℝ≥0∞).toReal) fun y hy ↦ ?_).symm.trans
        (tsum_congr fun x ↦ by simp [hpush_eq])
      simp only [Function.mem_support, ne_eq] at hy
      by_contra hnot; exact hy (by simp [hpush_zero ξ hnot]) }

omit [Group Γ₁] [Group Γ₂] in
private lemma pushL2_apply_map (φ : Γ₁ → Γ₂) (hφ : Function.Injective φ) (ξ : L2Group Γ₁)
    (x : Γ₁) : pushL2 φ hφ ξ (φ x) = ξ x := by
  classical change (if hy : φ x ∈ Set.range φ then ξ (Classical.choose hy) else 0) = ξ x
  have hx : φ x ∈ Set.range φ := ⟨x, rfl⟩; rw [dite_eq_left hx, hφ (Classical.choose_spec hx)]

omit [Group Γ₁] [Group Γ₂] in
private lemma pushL2_apply_notMem (φ : Γ₁ → Γ₂) (hφ : Function.Injective φ) (ξ : L2Group Γ₁)
    {y : Γ₂} (hy : y ∉ Set.range φ) : pushL2 φ hφ ξ y = 0 := by
  classical change (if hy' : y ∈ Set.range φ then ξ (Classical.choose hy') else 0) = 0
  rw [dite_eq_right hy]

omit [Group Γ₁] [Group Γ₂] in
private lemma pushL2_adjoint_apply (φ : Γ₁ → Γ₂) (hφ : Function.Injective φ) (η : L2Group Γ₂)
    (x : Γ₁) : (pushL2 φ hφ).toContinuousLinearMap.adjoint η x = η (φ x) := by
  classical
  have hsingle : (pushL2 φ hφ).toContinuousLinearMap (lp.single 2 x (1 : ℂ)) =
      lp.single 2 (φ x) (1 : ℂ) := by
    ext y; change pushL2 φ hφ (lp.single 2 x (1 : ℂ)) y = _
    by_cases hy : y = φ x
    · subst hy; rw [pushL2_apply_map]; simp
    · by_cases hmem : y ∈ Set.range φ
      · obtain ⟨x', rfl⟩ := hmem; rw [pushL2_apply_map]
        have hxx' : x' ≠ x := fun h ↦ hy (congrArg φ h); simp [hxx', hy]
      · rw [pushL2_apply_notMem _ _ _ hmem]; simp [hy]
  rw [show (pushL2 φ hφ).toContinuousLinearMap.adjoint η x =
      ⟪lp.single 2 x (1 : ℂ), (pushL2 φ hφ).toContinuousLinearMap.adjoint η⟫_ℂ from by
      simp [lp.inner_single_left],
    ContinuousLinearMap.adjoint_inner_right, hsingle]; simp [lp.inner_single_left]

private lemma compress_ofGroup_mem (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ) (h : Γ₂) :
    ∃ a : ReducedGroupCStarAlgebra Γ₁,
      (pushL2 φ hφ).toContinuousLinearMap.adjoint.comp
        ((ReducedGroupCStarAlgebra.subtype Γ₂ (ReducedGroupCStarAlgebra.ofGroup Γ₂ h)).comp
          (pushL2 φ hφ).toContinuousLinearMap) = ReducedGroupCStarAlgebra.subtype Γ₁ a := by
  by_cases hh : h ∈ Set.range φ
  · obtain ⟨g, rfl⟩ := hh
    refine ⟨ReducedGroupCStarAlgebra.ofGroup Γ₁ g, ContinuousLinearMap.ext fun ξ ↦ ?_⟩; ext x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      pushL2_adjoint_apply, ReducedGroupCStarAlgebra.subtype_ofGroup,
      leftRegularUnitary_apply_apply, ← map_inv, ← map_mul, pushL2_apply_map]
  · refine ⟨0, ContinuousLinearMap.ext fun ξ ↦ ?_⟩; ext x
    have hnot : (h⁻¹ * φ x) ∉ Set.range φ := fun ⟨x', hx'⟩ ↦ hh ⟨x * x'⁻¹, by
      rw [map_mul, map_inv, hx', mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      pushL2_adjoint_apply, ReducedGroupCStarAlgebra.subtype_ofGroup,
      leftRegularUnitary_apply_apply, pushL2_apply_notMem _ _ _ hnot, map_zero, zero_apply,
      lp.coeFn_zero, Pi.zero_apply]

private lemma compress_mem_reducedGroupCStarAlgebra (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ)
    (b : ReducedGroupCStarAlgebra Γ₂) :
    ((pushL2 φ hφ).toContinuousLinearMap.adjoint.comp
      ((ReducedGroupCStarAlgebra.subtype Γ₂ b).comp (pushL2 φ hφ).toContinuousLinearMap)) ∈
      (leftRegularHom Γ₁).range.topologicalClosure := by
  let L : ReducedGroupCStarAlgebra Γ₂ →L[ℂ] (L2Group Γ₁ →L[ℂ] L2Group Γ₁) :=
    (compressionCP (ReducedGroupCStarAlgebra.subtype Γ₂).toNonUnitalStarAlgHom
      (pushL2 φ hφ).toContinuousLinearMap).toContinuousLinearMap
  change L b ∈ _; refine (denseRange_reducedGroup_ofGroupAlgebra Γ₂).induction_on b
    ((StarSubalgebra.isClosed_topologicalClosure _).preimage L.continuous) fun f ↦ ?_
  induction f using GroupAlgebra.induction_linear with
  | zero => simp [zero_mem]
  | add x y hx hy => simp only [map_add] at hx hy ⊢; exact add_mem hx hy
  | single_case h c =>
    have hq : canonicalQuotient Γ₂ (GroupCStarAlgebra.ofGroupAlgebra Γ₂ (GroupAlgebra.single h c)) =
        c • (ReducedGroupCStarAlgebra.ofGroup Γ₂ h : ReducedGroupCStarAlgebra Γ₂) := by
      rw [show GroupAlgebra.single h c = c • GroupAlgebra.single h 1 by simp, map_smul, map_smul,
        ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup]
    change L (canonicalQuotient Γ₂
      (GroupCStarAlgebra.ofGroupAlgebra Γ₂ (GroupAlgebra.single h c))) ∈ _
    rw [hq, map_smul]; obtain ⟨a, ha⟩ := compress_ofGroup_mem φ hφ h
    refine SMulMemClass.smul_mem c ?_
    change (pushL2 φ hφ).toContinuousLinearMap.adjoint.comp
      ((ReducedGroupCStarAlgebra.subtype Γ₂ (ReducedGroupCStarAlgebra.ofGroup Γ₂ h)).comp
        (pushL2 φ hφ).toContinuousLinearMap) ∈ _
    rw [ha]; exact a.2

/-- Unital completely positive retraction `UCPMap (ReducedGroupCStarAlgebra Γ₂)
(ReducedGroupCStarAlgebra Γ₁)` of `reducedGroupCStarAlgebraMap φ hφ` associated with an injective
group homomorphism `φ : Γ₁ →* Γ₂`. -/
def reducedGroupCStarAlgebraRetract (φ : Γ₁ →* Γ₂) (hφ : Function.Injective φ) :
    UCPMap (ReducedGroupCStarAlgebra Γ₂) (ReducedGroupCStarAlgebra Γ₁) :=
  let V := (pushL2 φ hφ).toContinuousLinearMap
  let Ecp := compressionCP (ReducedGroupCStarAlgebra.subtype Γ₂).toNonUnitalStarAlgHom V
  let toLin : ReducedGroupCStarAlgebra Γ₂ →ₗ[ℂ] ReducedGroupCStarAlgebra Γ₁ :=
    { toFun := fun b ↦ ⟨Ecp b, compress_mem_reducedGroupCStarAlgebra φ hφ b⟩
      map_add' := fun x y ↦ ReducedGroupCStarAlgebra.subtype_injective (by
        change Ecp (x + y) = Ecp x + Ecp y; simp [map_add])
      map_smul' := fun c x ↦ ReducedGroupCStarAlgebra.subtype_injective (by
        change Ecp (c • x) = c • Ecp x; simp [map_smul]) }
  { toLinearMap := toLin
    map_one' := ReducedGroupCStarAlgebra.subtype_injective (by
      change V.adjoint.comp ((1 : _ →L[ℂ] _).comp V) = 1
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      exact (ContinuousLinearMap.isometry_iff_adjoint_comp_self V).mp (pushL2 φ hφ).isometry)
    map_cstarMatrix_nonneg' := fun {o2 s2 o1 s1} k M hM ↦ by
      obtain rfl := partialOrder_eq_of_starOrderedRing
        (ReducedGroupCStarAlgebra.instPartialOrder (Γ := Γ₂)) o2
        (ReducedGroupCStarAlgebra.instStarOrderedRing (Γ := Γ₂)) s2
      obtain rfl := partialOrder_eq_of_starOrderedRing
        (ReducedGroupCStarAlgebra.instPartialOrder (Γ := Γ₁)) o1
        (ReducedGroupCStarAlgebra.instStarOrderedRing (Γ := Γ₁)) s1
      have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k)
          (ReducedGroupCStarAlgebra.subtype Γ₁).toNonUnitalStarAlgHom) :=
        CStarMatrix.map_injective ReducedGroupCStarAlgebra.subtype_injective
      rw [← NonUnitalStarAlgHom.map_le_map_iff
        (CStarMatrix.mapₙₐ (ReducedGroupCStarAlgebra.subtype Γ₁).toNonUnitalStarAlgHom) hinj,
        map_zero, show CStarMatrix.mapₙₐ
          (ReducedGroupCStarAlgebra.subtype Γ₁).toNonUnitalStarAlgHom (M.map toLin) =
          M.map Ecp.toLinearMap from by ext i j; rfl]
      exact Ecp.map_cstarMatrix_nonneg' k M hM }

@[simp] theorem reducedGroupCStarAlgebraRetract_comp_map (φ : Γ₁ →* Γ₂)
    (hφ : Function.Injective φ) (a : ReducedGroupCStarAlgebra Γ₁) :
    reducedGroupCStarAlgebraRetract φ hφ (reducedGroupCStarAlgebraMap φ hφ a) = a := by
  refine (denseRange_reducedGroup_ofGroupAlgebra Γ₁).induction_on a (isClosed_eq
    ((reducedGroupCStarAlgebraRetract φ hφ).toContinuousLinearMap.continuous.comp
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous _)) continuous_id)
    fun f ↦ ?_
  induction f using GroupAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | single_case g c =>
    rw [show canonicalQuotient Γ₁ (GroupCStarAlgebra.ofGroupAlgebra Γ₁ (GroupAlgebra.single g c)) =
        c • (ReducedGroupCStarAlgebra.ofGroup Γ₁ g : ReducedGroupCStarAlgebra Γ₁) from by
        rw [show GroupAlgebra.single g c = c • GroupAlgebra.single g 1 by simp, map_smul, map_smul,
          ReducedGroupCStarAlgebra.coe_ofGroup, GroupCStarAlgebra.coe_ofGroup],
      map_smul, map_smul, reducedGroupCStarAlgebraMap_ofGroup]
    congr 1; refine ReducedGroupCStarAlgebra.subtype_injective (ContinuousLinearMap.ext fun ξ ↦ ?_)
    ext x
    change ((pushL2 φ hφ).toContinuousLinearMap.adjoint.comp
      ((ReducedGroupCStarAlgebra.subtype Γ₂ (ReducedGroupCStarAlgebra.ofGroup Γ₂ (φ g))).comp
        (pushL2 φ hφ).toContinuousLinearMap)) ξ x =
      ReducedGroupCStarAlgebra.subtype Γ₁ (ReducedGroupCStarAlgebra.ofGroup Γ₁ g) ξ x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      pushL2_adjoint_apply, ReducedGroupCStarAlgebra.subtype_ofGroup,
      leftRegularUnitary_apply_apply, ← map_inv, ← map_mul, pushL2_apply_map]

/-- Every injective group homomorphism `φ : Γ₁ →* Γ₂` induces a relatively weakly injective
unital `*`-homomorphism `reducedGroupCStarAlgebraMap φ hφ`. -/
theorem isRelativelyWeaklyInjective_reducedGroupCStarAlgebraMap (φ : Γ₁ →* Γ₂)
    (hφ : Function.Injective φ) :
    IsRelativelyWeaklyInjective (reducedGroupCStarAlgebraMap φ hφ) :=
  IsRelativelyWeaklyInjective.of_ucpRetraction (reducedGroupCStarAlgebraRetract φ hφ)
    (reducedGroupCStarAlgebraRetract_comp_map φ hφ)

private lemma mulEquiv_toMonoidHom_injective (e : Γ₁ ≃* Γ₂) :
    Function.Injective e.toMonoidHom := e.injective

/-- Canonical unital `*`-isomorphism `ReducedGroupCStarAlgebra Γ₁ ≃⋆ₐ[ℂ]
ReducedGroupCStarAlgebra Γ₂` induced by a group isomorphism `e : Γ₁ ≃* Γ₂`. -/
def reducedGroupCStarAlgebraEquivOfMulEquiv (e : Γ₁ ≃* Γ₂) :
    ReducedGroupCStarAlgebra Γ₁ ≃⋆ₐ[ℂ] ReducedGroupCStarAlgebra Γ₂ :=
  StarAlgEquiv.ofStarAlgHom
    (reducedGroupCStarAlgebraMap e.toMonoidHom (mulEquiv_toMonoidHom_injective e))
    (reducedGroupCStarAlgebraMap e.symm.toMonoidHom (mulEquiv_toMonoidHom_injective e.symm))
    (ReducedGroupCStarAlgebra.hom_ext fun g ↦ by
      rw [StarAlgHom.comp_apply, reducedGroupCStarAlgebraMap_ofGroup,
        reducedGroupCStarAlgebraMap_ofGroup]; simp [StarAlgHom.id]; rfl)
    (ReducedGroupCStarAlgebra.hom_ext fun g ↦ by
      rw [StarAlgHom.comp_apply, reducedGroupCStarAlgebraMap_ofGroup,
        reducedGroupCStarAlgebraMap_ofGroup]; simp [StarAlgHom.id]; rfl)

@[simp] theorem reducedGroupCStarAlgebraEquivOfMulEquiv_ofGroup (e : Γ₁ ≃* Γ₂) (g : Γ₁) :
    reducedGroupCStarAlgebraEquivOfMulEquiv e (ReducedGroupCStarAlgebra.ofGroup Γ₁ g) =
      ReducedGroupCStarAlgebra.ofGroup Γ₂ (e g) :=
  reducedGroupCStarAlgebraMap_ofGroup e.toMonoidHom (mulEquiv_toMonoidHom_injective e) g

end SubgroupMapAndRetract

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

example : (normMatrixTrace 2).IsTracialState ∧ IsFaithfulPositiveLinearMap (normMatrixTrace 2) := by
  refine ⟨isTracialState_normMatrixTrace 2, fun X hX ↦ ?_⟩; rw [normMatrixTrace_apply] at hX
  have hsum : (∑ i : Fin 2, (star X * X) i i) = 0 :=
    (mul_eq_zero.mp hX).resolve_left (inv_ne_zero (by norm_num))
  have hdiag : ∀ i : Fin 2, (star X * X) i i = 0 := fun i ↦ by
    have hle : 0 ≤ (star X * X) i i := cstarMatrix_diag_nonneg (star_mul_self_nonneg X) i
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, (star X * X) j j :=
      Finset.sum_nonneg fun j _ ↦ cstarMatrix_diag_nonneg (star_mul_self_nonneg X) j
    rw [← show ∑ j : Fin 2, (star X * X) j j - (star X * X) i i =
        ∑ j ∈ Finset.univ.erase i, (star X * X) j j from by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), add_sub_cancel_left],
      hsum, zero_sub] at hrest
    exact le_antisymm (neg_nonneg.mp hrest) hle
  ext i j
  have hnorm : ∑ r : Fin 2, ‖X r j‖ ^ 2 = 0 := by
    rw [← show ((star X * X) j j).re = ∑ r : Fin 2, ‖X r j‖ ^ 2 from by
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul']
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Complex.ofReal_pow, Complex.ofReal_re],
      hdiag j, Complex.zero_re]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
    sq_nonneg (‖X r j‖)).mp hnorm i (Finset.mem_univ i)))

example : ∃ (τ : (ℂ × ℂ) →ₚ[ℂ] ℂ) (x : ℂ × ℂ),
    τ 1 = 1 ∧ (∀ k : ℕ, (τ ((star x * x) ^ k)).re ≤ (1 : ℝ) ^ (2 * k)) ∧ ¬ ‖x‖ ≤ 1 := by
  refine ⟨⟨⟨⟨fun p ↦ p.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun _ _ h ↦ h.1⟩, (0, 2), rfl,
    fun k ↦ ?_, by norm_num⟩
  cases k with
  | zero => change (1 : ℂ).re ≤ 1; norm_num
  | succ k =>
    have hmul : star ((0 : ℂ), (2 : ℂ)) * (0, 2) = (0, 4) := by ext <;> norm_num
    have hpow : ((0 : ℂ), (4 : ℂ)) ^ (k + 1) = (0, 4 ^ (k + 1)) := by ext <;> simp
    change ((⟨⟨⟨fun p : ℂ × ℂ ↦ p.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      fun _ _ h ↦ h.1⟩ : (ℂ × ℂ) →ₚ[ℂ] ℂ)
      ((star ((0 : ℂ), (2 : ℂ)) * (0, 2)) ^ (k + 1))).re ≤ 1 ^ (2 * (k + 1))
    rw [hmul, hpow]; change (0 : ℂ).re ≤ 1 ^ (2 * (k + 1)); norm_num

example : Nontrivial (TracialMatrixUltraproduct (pure (0 : ℕ)) (fun _ ↦ 2)) ∧
    HasQWEP (TracialMatrixUltraproduct (pure (0 : ℕ)) (fun _ ↦ 2)) := by
  refine ⟨nontrivial_of_ne 1 0 fun h ↦ ?_, hasQWEP_tracialMatrixUltraproduct _ _⟩
  have htr := congrArg (tracialMatrixUltraproductTrace (pure (0 : ℕ)) (fun _ ↦ 2)) h
  rw [(isTracialState_tracialMatrixUltraproductTrace _ _).map_one, map_zero] at htr
  exact one_ne_zero htr

end Witnesses

end PaperLib.CStarAlgebra
