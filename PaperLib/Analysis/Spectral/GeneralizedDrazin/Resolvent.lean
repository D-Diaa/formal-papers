/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.BlockDecomposition
public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Complex.Laurent.Expansion
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import TauCeti.Analysis.Normed.Algebra.Spectrum

import PaperLib.RingTheory.GeneralizedInverse.AdditiveDrazin.Cline
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Spectral Mapping, Resolvent Laurent Expansions, and Drazin Block Reductions

Resolvent, Laurent-series, and holomorphic-calculus characterizations of algebraic and
generalized Drazin invertibility in complex unital Banach algebras, together with algebraic
Drazin block-decomposition and orthogonal-sum theorems:

* Spectral mapping theorem for `TauCeti.holomorphicCalculusOn`.
* Koliha's (1996) resolvent isolation theorem (`isGDrazinInvertible_iff_not_accPt_spectrum`),
  Laurent series expansion (`resolvent_eq_tsum_of_isGDrazinInvertible`), and contour integral
  formula (`gDrazinInverse_eq_circleIntegral_resolvent`).
* Shi–Hou's (2013) meromorphic and polynomial-growth resolvent characterizations of algebraic
  Drazin invertibility (`isDrazinInvertible_iff_meromorphicAt_resolvent`,
  `isDrazinInvertible_of_eventually_norm_resolvent_le`,
  `eventually_norm_resolvent_le_of_isDrazinInvertible`), finite-principal-part Laurent formula
  (`resolvent_eq_sum_sub_tsum_of_isDrazinInvertible`), and contour integral representation
  (`drazinInverse_eq_circleIntegral_resolvent`).
* Holomorphic-calculus criteria for generalized and algebraic Drazin invertibility when
  `f⁻¹(0) ∩ σ(x)` is finite (`isGDrazinInvertible_holomorphicCalculusOn_iff`,
  `isDrazinInvertible_holomorphicCalculusOn_iff`).
* Orthogonal-product sum (`a * b = 0`) and upper/lower-triangular idempotent Peirce corner
  equivalences for algebraic and generalized Drazin invertibility.

## Main declarations

* `GeneralizedDrazin.spectrum_holomorphicCalculusOn`
* `GeneralizedDrazin.isGDrazinInvertible_iff_eventually_mem_resolventSet`
* `GeneralizedDrazin.isGDrazinInvertible_iff_not_accPt_spectrum`
* `GeneralizedDrazin.resolvent_eq_tsum_of_isGDrazinInvertible`
* `GeneralizedDrazin.hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible`
* `GeneralizedDrazin.gDrazinInverse_eq_circleIntegral_resolvent`
* `GeneralizedDrazin.isDrazinInvertible_iff_meromorphicAt_resolvent`
* `GeneralizedDrazin.isDrazinInvertible_of_eventually_norm_resolvent_le`
* `GeneralizedDrazin.eventually_norm_resolvent_le_of_isDrazinInvertible`
* `GeneralizedDrazin.resolvent_eq_sum_sub_tsum_of_isDrazinInvertible`
* `GeneralizedDrazin.drazinInverse_eq_circleIntegral_resolvent`
* `GeneralizedDrazin.isGDrazinInvertible_holomorphicCalculusOn_iff`
* `GeneralizedDrazin.isDrazinInvertible_holomorphicCalculusOn_iff`
* `GeneralizedDrazin.isDrazinInvertible_add_of_mul_eq_zero`
* `GeneralizedDrazin.drazinInverse_add_of_mul_eq_zero`
* `GeneralizedDrazin.isDrazinInvertible_corner_iff_of_mul_one_sub_eq_zero`
* `GeneralizedDrazin.isDrazinInvertible_corner_iff_of_one_sub_mul_eq_zero`
* `GeneralizedDrazin.isGDrazinInvertible_corner_iff_of_mul_one_sub_eq_zero`
* `GeneralizedDrazin.isGDrazinInvertible_corner_iff_of_one_sub_mul_eq_zero`
-/

@[expose] public section

open Complex Filter Metric Set Topology TauCeti TauCeti.HolomorphicFunctions
open scoped Polynomial Real ENNReal NNReal

namespace GeneralizedDrazin

/-! ### 1. Spectral mapping theorem for `TauCeti.holomorphicCalculusOn` -/

section SpectralMapping

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma isUnit_holomorphicFunctions_of_ne_zero {U : TopologicalSpace.Opens ℂ}
    (f : holomorphicFunctions U) (hf : ∀ z ∈ (U : Set ℂ), extend f z ≠ 0) :
    IsUnit f := by
  let g : holomorphicFunctions U :=
    of U (fun z ↦ (extend f z)⁻¹) ((differentiableOn_extend f).fun_inv hf)
  refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
  · ext ⟨z, hz⟩
    change f.val ⟨z, hz⟩ * g.val ⟨z, hz⟩ = 1
    rw [of_apply, ← extend_apply f ⟨z, hz⟩]
    exact mul_inv_cancel₀ (hf z hz)
  · ext ⟨z, hz⟩
    change g.val ⟨z, hz⟩ * f.val ⟨z, hz⟩ = 1
    rw [of_apply, ← extend_apply f ⟨z, hz⟩]
    exact inv_mul_cancel₀ (hf z hz)

/-- **Spectral mapping theorem** for `TauCeti.holomorphicCalculusOn`:
$\sigma(f(a)) = f(\sigma(a))$ for every function $f$ holomorphic on an open neighborhood $U$
of $\sigma(a)$. -/
theorem spectrum_holomorphicCalculusOn (a : A) (U : TopologicalSpace.Opens ℂ)
    (ha : spectrum ℂ a ⊆ U) (f : holomorphicFunctions U) :
    spectrum ℂ (holomorphicCalculusOn a U ha f) = extend f '' spectrum ℂ a := by
  ext lam
  constructor
  · intro hlam
    by_contra hnot
    let Vset : Set ℂ := (U : Set ℂ) ∩ (extend f) ⁻¹' {lam}ᶜ
    have hVopen : IsOpen Vset :=
      (differentiableOn_extend f).continuousOn.isOpen_inter_preimage U.isOpen
        isClosed_singleton.isOpen_compl
    let V : TopologicalSpace.Opens ℂ := ⟨Vset, hVopen⟩
    have hVU : V ≤ U := inter_subset_left
    have haV : spectrum ℂ a ⊆ V := fun z hz ↦ ⟨ha hz, fun heq ↦ hnot ⟨z, hz, heq⟩⟩
    let h : holomorphicFunctions V := algebraMap ℂ (holomorphicFunctions V) lam - restrict hVU f
    have hne : ∀ z ∈ (V : Set ℂ), extend h z ≠ 0 := by
      intro z hz h0
      have hzU : z ∈ (U : Set ℂ) := hVU hz
      rw [extend_apply h ⟨z, hz⟩] at h0
      change lam - (restrict hVU f).val ⟨z, hz⟩ = 0 at h0
      rw [HolomorphicFunctions.restrict_apply, ← extend_apply f ⟨z, hzU⟩, sub_eq_zero] at h0
      exact hz.2 h0.symm
    have hunit : IsUnit (holomorphicCalculusOn a V haV h) :=
      (isUnit_holomorphicFunctions_of_ne_zero h hne).map (holomorphicCalculusOn a V haV)
    have heq : holomorphicCalculusOn a V haV h =
        algebraMap ℂ A lam - holomorphicCalculusOn a U ha f := by
      simp [h, holomorphicCalculusOn_restrict]
    rw [_root_.spectrum.mem_iff] at hlam
    exact hlam (heq ▸ hunit)
  · rintro ⟨μ, hμ, rfl⟩ ⟨u, hu⟩
    let g : ℂ → ℂ := dslope (extend f) μ
    have hg : DifferentiableOn ℂ g U :=
      (Complex.differentiableOn_dslope (U.isOpen.mem_nhds (ha hμ))).mpr (differentiableOn_extend f)
    let gf : holomorphicFunctions U := of U g hg
    have hfac : algebraMap ℂ (holomorphicFunctions U) (extend f μ) - f =
        (algebraMap ℂ (holomorphicFunctions U) μ - of U id differentiableOn_id) * gf := by
      ext ⟨z, hz⟩
      have hsub : extend f μ - extend f z = (μ - z) * g z := by
        have hd : (z - μ) * g z = extend f z - extend f μ := by
          simpa [smul_eq_mul] using sub_smul_dslope (extend f) μ z
        linear_combination hd
      simpa [gf, ← extend_apply f ⟨z, hz⟩] using hsub
    have hfac1 : algebraMap ℂ A (extend f μ) - holomorphicCalculusOn a U ha f =
        (algebraMap ℂ A μ - a) * holomorphicCalculusOn a U ha gf := by
      calc algebraMap ℂ A (extend f μ) - holomorphicCalculusOn a U ha f
          = holomorphicCalculusOn a U ha
              (algebraMap ℂ (holomorphicFunctions U) (extend f μ) - f) := by simp
        _ = (algebraMap ℂ A μ - a) * holomorphicCalculusOn a U ha gf := by
              rw [hfac, map_mul, map_sub, AlgHom.commutes, holomorphicCalculusOn_id]
    have hfac2 : algebraMap ℂ A (extend f μ) - holomorphicCalculusOn a U ha f =
        holomorphicCalculusOn a U ha gf * (algebraMap ℂ A μ - a) := by
      calc algebraMap ℂ A (extend f μ) - holomorphicCalculusOn a U ha f
          = holomorphicCalculusOn a U ha
              (gf * (algebraMap ℂ (holomorphicFunctions U) μ - of U id differentiableOn_id)) := by
            rw [mul_comm, ← hfac]; simp
        _ = holomorphicCalculusOn a U ha gf * (algebraMap ℂ A μ - a) := by
            rw [map_mul, map_sub, AlgHom.commutes, holomorphicCalculusOn_id]
    exact hμ (_root_.spectrum.mem_resolventSet_of_left_right_inverse
      (b := holomorphicCalculusOn a U ha gf * (↑u⁻¹ : A))
      (c := (↑u⁻¹ : A) * holomorphicCalculusOn a U ha gf)
      (by rw [← mul_assoc, ← hfac1, ← hu, Units.mul_inv])
      (by rw [mul_assoc, ← hfac2, ← hu, Units.inv_mul]))

end SpectralMapping

/-! ### 2. Koliha's resolvent characterization and Laurent series -/

section KolihaLaurent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [NormedAlgebra ℂ A] in
private lemma summable_pow_of_gelfandRadius_lt_one {a : A} (ha : gelfandRadius a < 1) :
    Summable (fun n : ℕ ↦ a ^ n) := by
  let r : ℝ := (gelfandRadius a + 1) / 2
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a (r := r) (by dsimp [r]; linarith)
  exact .of_norm_bounded
    ((summable_geometric_of_lt_one (by dsimp [r]; linarith [gelfandRadius_nonneg a])
      (by dsimp [r]; linarith)).mul_left C) hC

private lemma resolvent_laurent_at_point {x : A} (hx : IsGDrazinInvertible x) {z : ℂ}
    (hz0 : z ≠ 0) (hzr : ‖z‖ * gelfandRadius (gDrazinInverse x) < 1) :
    let y := gDrazinInverse x
    let p := gDrazinSpectralIdempotent x
    z ∈ resolventSet ℂ x ∧
      Summable (fun n : ℕ ↦ z ^ (-((n : ℤ) + 1)) • (x ^ n * p)) ∧
      Summable (fun n : ℕ ↦ z ^ n • y ^ (n + 1)) ∧
      resolvent x z =
        (∑' n : ℕ, z ^ (-((n : ℤ) + 1)) • (x ^ n * p)) - ∑' n : ℕ, z ^ n • y ^ (n + 1) := by
  intro y p
  have hy := hx.isGDrazinInverseOf_gDrazinInverse
  have hp : IsIdempotentElem p := isIdempotentElem_gDrazinSpectralIdempotent x
  have hcp : Commute x p := commute_gDrazinSpectralIdempotent x
  have hpy : p * y = 0 := gDrazinSpectralIdempotent_mul_gDrazinInverse x
  have hyp : y * p = 0 := gDrazinInverse_mul_gDrazinSpectralIdempotent x
  have hxy : x * y = 1 - p := by dsimp [p]; rw [gDrazinSpectralIdempotent_def, sub_sub_cancel]
  have hqn : IsQuasinilpotent (z⁻¹ • (x * p)) :=
    (hx.isQuasinilpotent_mul_gDrazinSpectralIdempotent).smul z⁻¹
  have hsum1_pow : Summable (fun n : ℕ ↦ (z⁻¹ • (x * p)) ^ n) :=
    summable_pow_of_gelfandRadius_lt_one (by rw [hqn]; exact zero_lt_one)
  have hxp_pow : ∀ n : ℕ, (x * p) ^ n * p = x ^ n * p := fun n ↦ by
    cases n with
    | zero => simp
    | succ m => rw [hcp.mul_pow, mul_assoc, hp.pow_succ_eq, hp.eq]
  have hsum1 : Summable (fun n : ℕ ↦ z ^ (-((n : ℤ) + 1)) • (x ^ n * p)) := by
    refine (hsum1_pow.mul_right (z⁻¹ • p)).congr fun n ↦ ?_
    rw [smul_pow, smul_mul_smul_comm, ← pow_succ, inv_pow, ← zpow_natCast, ← zpow_neg,
      Nat.cast_add, Nat.cast_one, hxp_pow]
  have hzy_rad : gelfandRadius (z • y) < 1 := by rw [gelfandRadius_smul]; exact hzr
  have hsum2_pow : Summable (fun n : ℕ ↦ (z • y) ^ n) :=
    summable_pow_of_gelfandRadius_lt_one hzy_rad
  have hsum2 : Summable (fun n : ℕ ↦ z ^ n • y ^ (n + 1)) := by
    refine (hsum2_pow.mul_left y).congr fun n ↦ ?_
    rw [smul_pow, mul_smul_comm, ← pow_succ']
  let g1 : A := ∑' n : ℕ, (z⁻¹ • (x * p)) ^ n
  let g2 : A := ∑' n : ℕ, (z • y) ^ n
  have hg1_r : (1 - z⁻¹ • (x * p)) * g1 = 1 := hsum1_pow.one_sub_mul_tsum_pow
  have hg1_l : g1 * (1 - z⁻¹ • (x * p)) = 1 := hsum1_pow.tsum_pow_mul_one_sub
  have hg2_r : (1 - z • y) * g2 = 1 := hsum2_pow.one_sub_mul_tsum_pow
  have hg2_l : g2 * (1 - z • y) = 1 := hsum2_pow.tsum_pow_mul_one_sub
  have hpg1 : Commute p g1 := by
    rw [Commute, SemiconjBy, ← hsum1_pow.tsum_mul_left p, ← hsum1_pow.tsum_mul_right p]
    congr 1; ext n; rw [smul_pow, mul_smul_comm, smul_mul_assoc]
    congr 1; exact ((hcp.symm.mul_right (Commute.refl p)).pow_right n).eq
  have hsplit : g2 = 1 + ∑' n : ℕ, (z • y) ^ (n + 1) := by
    dsimp [g2]; rw [hsum2_pow.tsum_eq_zero_add]; simp
  have htail : Summable (fun n : ℕ ↦ (z • y) ^ (n + 1)) := (summable_nat_add_iff 1).mpr hsum2_pow
  have hpg2 : p * g2 = p := by
    have h0 : p * ∑' n : ℕ, (z • y) ^ (n + 1) = 0 := by
      rw [← htail.tsum_mul_left p]
      convert tsum_zero with n
      rw [pow_succ', smul_pow, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hpy, zero_mul, smul_zero]
    rw [hsplit, mul_add, mul_one, h0, add_zero]
  have hg2p : g2 * p = p := by
    have h0 : (∑' n : ℕ, (z • y) ^ (n + 1)) * p = 0 := by
      rw [← htail.tsum_mul_right p]
      convert tsum_zero with n
      rw [pow_succ, smul_pow, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, hyp, mul_zero, smul_zero, smul_zero]
    rw [hsplit, add_mul, one_mul, h0, add_zero]
  let w : A := g1 * (z⁻¹ • p) - y * g2
  have hw_r : (algebraMap ℂ A z - x) * w = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hA : (z • (1 : A) - x) * (g1 * (z⁻¹ • p)) = p := by
      have hxp : (z • (1 : A) - x) * p = z • ((1 - z⁻¹ • (x * p)) * p) := by
        rw [sub_mul, smul_mul_assoc, one_mul]; symm
        rw [sub_mul 1 (z⁻¹ • (x * p)) p, one_mul, smul_sub, smul_mul_assoc, smul_smul,
          mul_inv_cancel₀ hz0, one_smul, mul_assoc, hp.eq]
      calc (z • (1 : A) - x) * (g1 * (z⁻¹ • p))
          = z⁻¹ • (((z • (1 : A) - x) * p) * g1) := by
            rw [mul_smul_comm, mul_smul_comm, ← hpg1.eq, ← mul_assoc]
        _ = z⁻¹ • (z • ((1 - z⁻¹ • (x * p)) * p) * g1) := by rw [hxp]
        _ = (z⁻¹ * z) • (((1 - z⁻¹ • (x * p)) * g1) * p) := by
            rw [smul_mul_assoc, smul_smul, mul_assoc, hpg1.eq, ← mul_assoc]
        _ = p := by rw [inv_mul_cancel₀ hz0, one_smul, hg1_r, one_mul]
    have hB : (z • (1 : A) - x) * (-(y * g2)) = 1 - p := by
      have h1 : (z • (1 : A) - x) * (-y) = (1 - z • y) - p := by
        rw [mul_neg, sub_mul, smul_mul_assoc, one_mul, hxy]; abel
      calc (z • (1 : A) - x) * (-(y * g2))
          = ((z • (1 : A) - x) * (-y)) * g2 := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = ((1 - z • y) - p) * g2 := by rw [h1]
        _ = (1 - z • y) * g2 - p * g2 := sub_mul _ _ _
        _ = 1 - p := by rw [hg2_r, hpg2]
    dsimp [w]
    rw [sub_eq_add_neg (g1 * (z⁻¹ • p)), mul_add, hA, hB, add_sub_cancel]
  have hw_l : w * (algebraMap ℂ A z - x) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hyg2 : y * g2 = g2 * y := by
      rw [← hsum2_pow.tsum_mul_left y, ← hsum2_pow.tsum_mul_right y]
      congr 1; ext n; rw [smul_pow, mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']
    have hA : (g1 * (z⁻¹ • p)) * (z • (1 : A) - x) = p := by
      have hpx : p * (z • (1 : A) - x) = z • (p * (1 - z⁻¹ • (x * p))) := by
        rw [mul_sub, mul_smul_comm, mul_one]; symm
        rw [mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul,
          ← mul_assoc, ← hcp.eq, mul_assoc, hp.eq]
      calc (g1 * (z⁻¹ • p)) * (z • (1 : A) - x)
          = z⁻¹ • (g1 * (p * (z • (1 : A) - x))) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = z⁻¹ • (g1 * (z • (p * (1 - z⁻¹ • (x * p))))) := by rw [hpx]
        _ = p * (g1 * (1 - z⁻¹ • (x * p))) := by
            rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hz0, one_smul, ← mul_assoc, ← hpg1.eq,
              mul_assoc]
        _ = p := by rw [hg1_l, mul_one]
    have hB : (-(y * g2)) * (z • (1 : A) - x) = 1 - p := by
      have h1 : (-y) * (z • (1 : A) - x) = (1 - z • y) - p := by
        rw [neg_mul, mul_sub, mul_smul_comm, mul_one, ← hy.1.eq, hxy]; abel
      calc (-(y * g2)) * (z • (1 : A) - x)
          = g2 * ((-y) * (z • (1 : A) - x)) := by
            rw [neg_mul, hyg2, mul_assoc, ← mul_neg, ← neg_mul]
        _ = g2 * ((1 - z • y) - p) := by rw [h1]
        _ = g2 * (1 - z • y) - g2 * p := mul_sub _ _ _
        _ = 1 - p := by rw [hg2_l, hg2p]
    dsimp [w]
    rw [sub_eq_add_neg (g1 * (z⁻¹ • p)), add_mul, hA, hB, add_sub_cancel]
  let U : Aˣ := ⟨algebraMap ℂ A z - x, w, hw_r, hw_l⟩
  have hres : z ∈ resolventSet ℂ x := _root_.spectrum.mem_resolventSet_iff.mpr ⟨U, rfl⟩
  have heq_w : resolvent x z = w := by
    rw [_root_.spectrum.resolvent_eq hres]
    exact Units.inv_eq_of_mul_eq_one_right ((congrArg (· * w) (IsUnit.unit_spec hres)).trans hw_r)
  have heq_s1 : g1 * (z⁻¹ • p) = ∑' n : ℕ, z ^ (-((n : ℤ) + 1)) • (x ^ n * p) := by
    rw [← hsum1_pow.tsum_mul_right (z⁻¹ • p)]
    congr 1; ext n
    rw [smul_pow, smul_mul_smul_comm, ← pow_succ, inv_pow, ← zpow_natCast, ← zpow_neg,
      Nat.cast_add, Nat.cast_one, hxp_pow]
  have heq_s2 : y * g2 = ∑' n : ℕ, z ^ n • y ^ (n + 1) := by
    rw [← hsum2_pow.tsum_mul_left y]
    congr 1; ext n; rw [smul_pow, mul_smul_comm, ← pow_succ']
  refine ⟨hres, hsum1, hsum2, ?_⟩
  rw [heq_w]; dsimp [w]; rw [heq_s1, heq_s2]

/-- **Koliha (1996) resolvent isolation criterion**: an element $x$ of a complex unital Banach
algebra is generalized Drazin invertible iff $z \in \rho(x)$ for all sufficiently small $z \neq 0$.
-/
theorem isGDrazinInvertible_iff_eventually_mem_resolventSet (x : A) :
    IsGDrazinInvertible x ↔ ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ resolventSet ℂ x := by
  classical
  constructor
  · intro hx
    let R : ℝ := (gelfandRadius (gDrazinInverse x) + 1)⁻¹
    have hR : 0 < R := by positivity
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
    refine ⟨R, hR, fun z hz h0 ↦ ?_⟩
    have hz_lt : ‖z‖ * gelfandRadius (gDrazinInverse x) < 1 := by
      have hpos : 0 < gelfandRadius (gDrazinInverse x) + 1 := by positivity
      calc ‖z‖ * gelfandRadius (gDrazinInverse x)
          ≤ ‖z‖ * (gelfandRadius (gDrazinInverse x) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
        _ < R * (gelfandRadius (gDrazinInverse x) + 1) :=
            mul_lt_mul_of_pos_right (by simpa [dist_zero_right] using hz) hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    exact (resolvent_laurent_at_point hx h0 hz_lt).1
  · intro hres
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hres)
    let r2 : ℝ := r / 2
    have hr2 : 0 < r2 := half_pos hr
    let U₁ : Set ℂ := ball (0 : ℂ) r2
    let U₂ : Set ℂ := (closedBall (0 : ℂ) r2)ᶜ
    have hUopen : IsOpen (U₁ ∪ U₂) := isOpen_ball.union isClosed_closedBall.isOpen_compl
    let U : TopologicalSpace.Opens ℂ := ⟨U₁ ∪ U₂, hUopen⟩
    have hxU : spectrum ℂ x ⊆ U := by
      intro z hz
      by_cases h1 : ‖z‖ < r2
      · exact Or.inl (by simpa [U₁, dist_zero_right] using h1)
      · have hgt : r2 < ‖z‖ := by
          rcases (not_lt.mp h1).eq_or_lt with heq | hlt
          · exfalso
            have hz_ball : z ∈ ball (0 : ℂ) r := by
              simpa [dist_zero_right, ← heq, r2] using hr2
            have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; simp at heq; linarith
            exact (_root_.spectrum.notMem_iff.mpr (hball z hz_ball hz0)) hz
          · exact hlt
        exact Or.inr (by simpa [U₂, mem_closedBall, dist_zero_right] using hgt)
    let p_fn : ℂ → ℂ := fun z ↦ if z ∈ U₁ then 1 else 0
    let y_fn : ℂ → ℂ := fun z ↦ if z ∈ U₁ then 0 else z⁻¹
    have hp_diff : DifferentiableOn ℂ p_fn U := by
      intro z hz
      rcases hz with hz1 | hz2
      · have hev : p_fn =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds hz1] with w (hw : w ∈ U₁); simp [p_fn, hw]
        exact (differentiableAt_const _ |>.congr_of_eventuallyEq hev).differentiableWithinAt
      · have hev : p_fn =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz2] with w hw
          have hnw : w ∉ U₁ := fun hmem ↦ hw (ball_subset_closedBall hmem)
          simp [p_fn, hnw]
        exact (differentiableAt_const _ |>.congr_of_eventuallyEq hev).differentiableWithinAt
    have hy_diff : DifferentiableOn ℂ y_fn U := by
      intro z hz
      rcases hz with hz1 | hz2
      · have hev : y_fn =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds hz1] with w (hw : w ∈ U₁); simp [y_fn, hw]
        exact (differentiableAt_const _ |>.congr_of_eventuallyEq hev).differentiableWithinAt
      · have hz0 : z ≠ 0 := fun h0 ↦ hz2 (h0 ▸ mem_closedBall_self hr2.le)
        have hev : y_fn =ᶠ[𝓝 z] fun w ↦ w⁻¹ := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz2] with w hw
          have hnw : w ∉ U₁ := fun hmem ↦ hw (ball_subset_closedBall hmem)
          simp [y_fn, hnw]
        exact ((differentiableAt_id.inv hz0).congr_of_eventuallyEq hev).differentiableWithinAt
    let p_hf := of U p_fn hp_diff
    let y_hf := of U y_fn hy_diff
    let y : A := holomorphicCalculusOn x U hxU y_hf
    have hcomm : Commute x y := by
      rw [Commute, SemiconjBy, ← holomorphicCalculusOn_id x U hxU, ← map_mul, ← map_mul, mul_comm]
    have hyxy : y * x * y = y := by
      have hid_eq : y_hf * of U id differentiableOn_id * y_hf = y_hf := by
        ext ⟨z, hz⟩
        simp only [Subalgebra.coe_mul, ContinuousMap.coe_mul, Pi.mul_apply, y_hf, of_apply,
          y_fn, id_eq]
        by_cases hz1 : z ∈ U₁
        · simp [hz1]
        · have hz0 : z ≠ 0 := fun h0 ↦ hz1 (h0 ▸ mem_ball_self hr2)
          simp [hz1, inv_mul_cancel₀ hz0]
      calc y * x * y
          = holomorphicCalculusOn x U hxU (y_hf * of U id differentiableOn_id * y_hf) := by
            simp only [map_mul, holomorphicCalculusOn_id, y]
        _ = y := by rw [hid_eq]
    have hdef_eq : of U id differentiableOn_id - of U id differentiableOn_id ^ 2 * y_hf =
        of U id differentiableOn_id * p_hf := by
      ext ⟨z, hz⟩
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, sq, ContinuousMap.coe_sub,
        ContinuousMap.coe_mul, Pi.sub_apply, Pi.mul_apply, of_apply, id_eq, p_hf, y_hf, p_fn, y_fn]
      by_cases hz1 : z ∈ U₁
      · simp [hz1]
      · simp [hz1]
    have hdef_calc : x - x ^ 2 * y =
        holomorphicCalculusOn x U hxU (of U id differentiableOn_id * p_hf) := by
      calc x - x ^ 2 * y
          = holomorphicCalculusOn x U hxU
              (of U id differentiableOn_id - of U id differentiableOn_id ^ 2 * y_hf) := by
            simp only [map_sub, map_mul, map_pow, holomorphicCalculusOn_id, y]
        _ = holomorphicCalculusOn x U hxU (of U id differentiableOn_id * p_hf) := by rw [hdef_eq]
    have hspec : spectrum ℂ (x - x ^ 2 * y) ⊆ {0} := by
      rw [hdef_calc, spectrum_holomorphicCalculusOn x U hxU]
      rintro _ ⟨z, hz, rfl⟩
      rw [extend_apply _ ⟨z, hxU hz⟩]
      simp only [Subalgebra.coe_mul, ContinuousMap.coe_mul, Pi.mul_apply, of_apply, id_eq, p_hf,
        p_fn, Set.mem_singleton_iff]
      split_ifs with hz1
      · have hzb : z ∈ ball (0 : ℂ) r := ball_subset_ball (by dsimp [r2]; linarith) hz1
        by_cases hz0 : z = 0
        · simp [hz0]
        · exact absurd hz (_root_.spectrum.notMem_iff.mpr (hball z hzb hz0))
      · simp
    exact ⟨y, hcomm, hyxy, isQuasinilpotent_iff_spectrum_subset_singleton_zero.mpr hspec⟩

/-- **Koliha (1996)**: $x$ is generalized Drazin invertible iff $0$ is not an accumulation point of
$\sigma(x)$. -/
theorem isGDrazinInvertible_iff_not_accPt_spectrum (x : A) :
    IsGDrazinInvertible x ↔ ¬ AccPt (0 : ℂ) (𝓟 (spectrum ℂ x)) := by
  rw [isGDrazinInvertible_iff_eventually_mem_resolventSet, accPt_iff_frequently_nhdsNE,
    not_frequently]
  simp only [_root_.spectrum.mem_resolventSet_iff, _root_.spectrum.notMem_iff]

/-- **Koliha (1996) Laurent expansion**: for $x \in A^d$, on the punctured disk
$0 < |z| < (\rho_{\mathrm{sp}}(x^d))^{-1}$ (or all $z \neq 0$ when $x^d$ is quasinilpotent),
the resolvent $z \mapsto (z \cdot 1 - x)^{-1}$ admits the convergent Laurent series
$(\lambda \cdot 1 - x)^{-1} = \sum_{n=0}^{\infty} \lambda^{-(n+1)} x^n x^\pi -
\sum_{n=0}^{\infty} \lambda^n (x^d)^{n+1}$. -/
theorem resolvent_eq_tsum_of_isGDrazinInvertible {x : A} (hx : IsGDrazinInvertible x) {z : ℂ}
    (hz0 : z ≠ 0) (hzr : ‖z‖ * gelfandRadius (gDrazinInverse x) < 1) :
    resolvent x z =
      (∑' n : ℕ, z ^ (-((n : ℤ) + 1)) • (x ^ n * gDrazinSpectralIdempotent x)) -
        ∑' n : ℕ, z ^ n • gDrazinInverse x ^ (n + 1) :=
  (resolvent_laurent_at_point hx hz0 hzr).2.2.2

/-- **`HasLaurentSeriesOnAnnulus` packaging** for the resolvent of $x \in A^d$ on the punctured
disk $0 < \|z\| < R$ around $0$. -/
theorem hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible {x : A}
    (hx : IsGDrazinInvertible x) :
    let y := gDrazinInverse x
    let p := gDrazinSpectralIdempotent x
    let R : ℝ≥0∞ := if gelfandRadius y = 0 then ⊤ else ENNReal.ofReal (gelfandRadius y)⁻¹
    let a : ℤ → A := fun n ↦ if 0 ≤ n then -(y ^ (n.toNat + 1)) else x ^ ((-n - 1).toNat) * p
    HasLaurentSeriesOnAnnulus (resolvent x) a (0 : ℂ) (0 : ℝ) R := by
  intro y p R a
  have hR_pos : ENNReal.ofReal 0 < R := by
    rw [ENNReal.ofReal_zero]
    dsimp [R]
    split_ifs with h0
    · exact ENNReal.zero_lt_top
    · rw [ENNReal.ofReal_pos]
      exact inv_pos.mpr ((gelfandRadius_nonneg y).lt_of_ne' h0)
  refine ⟨le_rfl, hR_pos, fun {w} hw ↦ ?_⟩
  have hw0 : w ≠ 0 := by simpa using hw.2
  have hwr : ‖w‖ * gelfandRadius y < 1 := by
    dsimp [R] at hw
    split_ifs at hw with h0
    · rw [h0, mul_zero]; exact zero_lt_one
    · have hpos : 0 < gelfandRadius y := (gelfandRadius_nonneg y).lt_of_ne' h0
      have hw_eb : ENNReal.ofReal ‖w‖ < ENNReal.ofReal (gelfandRadius y)⁻¹ := by
        simpa [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hw.1
      have hw_lt : ‖w‖ < (gelfandRadius y)⁻¹ :=
        (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hpos)).mp hw_eb
      exact (lt_div_iff₀ hpos).mp (by simpa [one_div] using hw_lt)
  obtain ⟨_, hsum1, hsum2, heq⟩ := resolvent_laurent_at_point hx hw0 hwr
  simp only [sub_zero]
  rw [heq, sub_eq_neg_add]
  refine HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ w ^ n • a n) ?_ ?_
  · refine (hsum2.hasSum.neg).congr_fun fun n ↦ ?_
    simp only [a, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, zpow_natCast, smul_neg]; rfl
  · refine hsum1.hasSum.congr_fun fun n ↦ ?_
    have hnot : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
    have hto : ((-(-((n : ℤ) + 1)) - 1)).toNat = n := by omega
    dsimp only [a]; rw [ite_eq_right hnot, hto]

/-- **Contour integral representation of the generalized Drazin inverse**:
$x^d = -(2\pi i)^{-1} \oint_{|z|=r} z^{-1} (z \cdot 1 - x)^{-1}\,dz$ for any $r > 0$ satisfying
$r \cdot \rho_{\mathrm{sp}}(x^d) < 1$. -/
theorem gDrazinInverse_eq_circleIntegral_resolvent {x : A} (hx : IsGDrazinInvertible x) {r : ℝ}
    (hr0 : 0 < r) (hr : r * gelfandRadius (gDrazinInverse x) < 1) :
    gDrazinInverse x = -(2 * π * I)⁻¹ • ∮ z in C(0, r), z⁻¹ • resolvent x z := by
  have hlaur := hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible hx
  have hlt : ENNReal.ofReal r <
      (if gelfandRadius (gDrazinInverse x) = 0 then ⊤
       else ENNReal.ofReal (gelfandRadius (gDrazinInverse x))⁻¹) := by
    split_ifs with h0
    · exact ENNReal.ofReal_lt_top
    · have hpos : 0 < gelfandRadius (gDrazinInverse x) := (gelfandRadius_nonneg _).lt_of_ne' h0
      rw [ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hpos)]
      simpa only [one_div] using (lt_div_iff₀ hpos).mpr hr
  have hcoeff := hlaur.circleLaurentCoeff_eq hr0 hlt 0
  rw [circleLaurentCoeff_def] at hcoeff
  simp only [sub_zero, neg_zero, zero_sub, zpow_neg_one, le_refl, ↓reduceIte, Int.toNat_zero,
    zero_add, pow_one] at hcoeff
  rw [neg_smul, ← neg_eq_iff_eq_neg]
  exact hcoeff.symm

end KolihaLaurent

private lemma pow_mul_drazinSpectralIdempotent_eq_zero_of_le {A : Type*} [Ring A] {x : A}
    (hx : IsDrazinInvertible x) {n : ℕ} (hle : drazinIndex x ≤ n) :
    x ^ n * drazinSpectralIdempotent x = 0 := by
  have h0 : x ^ drazinIndex x * drazinSpectralIdempotent x = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, ← pow_succ,
      hx.isDrazinInverseOf_drazinInverse.pow_succ_mul_eq_pow le_rfl, sub_self]
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, h0, mul_zero]

/-! ### 3. Shi–Hou (2013) meromorphic resolvent characterization -/

section ShiHou

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Shi–Hou (2013) meromorphic resolvent characterization**: $x \in A$ is algebraically Drazin
invertible iff the resolvent set contains a punctured neighborhood of $0$ and `resolvent x` is
meromorphic at $0$. -/
theorem isDrazinInvertible_iff_meromorphicAt_resolvent (x : A) :
    IsDrazinInvertible x ↔
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ resolventSet ℂ x) ∧ MeromorphicAt (resolvent x) (0 : ℂ) := by
  constructor
  · intro hx
    have ⟨y, k, hy⟩ := hx
    have hx_gd : IsGDrazinInvertible x := ⟨y, hy.isGDrazinInverseOf⟩
    have hp_eq : drazinSpectralIdempotent x = gDrazinSpectralIdempotent x := by
      rw [drazinSpectralIdempotent_def, gDrazinSpectralIdempotent_def,
        hx.gDrazinInverse_eq_drazinInverse]
    have hres := (isGDrazinInvertible_iff_eventually_mem_resolventSet x).mp hx_gd
    refine ⟨hres, ?_⟩
    have hlaur := hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible hx_gd
    let a := fun n : ℤ ↦ if 0 ≤ n then -(gDrazinInverse x ^ (n.toNat + 1))
      else x ^ ((-n - 1).toNat) * gDrazinSpectralIdempotent x
    have hpos_an : AnalyticAt ℂ (laurentPosPart a 0) 0 :=
      hlaur.analyticOnNhd_laurentPosPart 0 (mem_eball_self hlaur.outerRadius_pos)
    let f : ℂ → A := fun z ↦
      (∑ n ∈ Finset.range (k + 1), z ^ (k + 1 - n) • (x ^ n * gDrazinSpectralIdempotent x)) +
        z ^ (k + 2) • laurentPosPart a 0 z
    have hf_an : AnalyticAt ℂ f 0 :=
      (Finset.analyticAt_fun_sum _ fun _ _ ↦ (analyticAt_id.pow _).smul analyticAt_const).add
        ((analyticAt_id.pow (k + 2)).smul hpos_an)
    refine ⟨k + 2, hf_an.congr ?_⟩
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨(gelfandRadius (gDrazinInverse x) + 1)⁻¹, by positivity, fun {z} hz ↦ ?_⟩
    by_cases h0 : z = 0
    · subst h0
      simp only [f, sub_self, zero_pow (Nat.succ_ne_zero (k + 1)), zero_smul]
      rw [Finset.sum_eq_zero, add_zero]
      intro n hn
      rw [zero_pow (by have := Finset.mem_range.mp hn; omega), zero_smul]
    · have hz_lt : ‖z‖ * gelfandRadius (gDrazinInverse x) < 1 := by
        have hpos : 0 < gelfandRadius (gDrazinInverse x) + 1 := by positivity
        calc ‖z‖ * gelfandRadius (gDrazinInverse x)
            ≤ ‖z‖ * (gelfandRadius (gDrazinInverse x) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
          _ < (gelfandRadius (gDrazinInverse x) + 1)⁻¹ *
                (gelfandRadius (gDrazinInverse x) + 1) := by
              gcongr; simpa [dist_zero_right] using hz
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      obtain ⟨_, _, _, hre⟩ := resolvent_laurent_at_point hx_gd h0 hz_lt
      have hvan : ∀ n : ℕ, k + 1 ≤ n → x ^ n * gDrazinSpectralIdempotent x = 0 := fun n hn ↦ by
        rw [← hp_eq]
        exact pow_mul_drazinSpectralIdempotent_eq_zero_of_le hx (hy.drazinIndex_le.trans (by omega))
      have htsum1 : (∑' n : ℕ, z ^ (-((n : ℤ) + 1)) • (x ^ n * gDrazinSpectralIdempotent x)) =
          ∑ n ∈ Finset.range (k + 1), z ^ (-((n : ℤ) + 1)) •
            (x ^ n * gDrazinSpectralIdempotent x) :=
        tsum_eq_sum fun n hn ↦ by
          rw [hvan n (not_lt.mp (by simpa [Finset.mem_range] using hn)), smul_zero]
      have hpos_eq : laurentPosPart a 0 z = -(∑' n : ℕ, z ^ n • gDrazinInverse x ^ (n + 1)) := by
        rw [laurentPosPart_def]; dsimp [a]; simp only [sub_zero, smul_neg, tsum_neg]
      rw [sub_zero, hre, htsum1, sub_eq_add_neg, ← hpos_eq, smul_add, Finset.smul_sum]
      dsimp only [f]
      refine congrArg (· + _) (Finset.sum_congr rfl fun n hn ↦ ?_)
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [smul_smul, ← zpow_natCast z (k + 2), ← zpow_add₀ h0,
        show ((k + 2 : ℕ) : ℤ) + -((n : ℤ) + 1) = ((k + 1 - n : ℕ) : ℤ) from by omega,
        zpow_natCast]
  · rintro ⟨hres, ⟨k, hg⟩⟩
    have hx_gd := (isGDrazinInvertible_iff_eventually_mem_resolventSet x).mpr hres
    have hlaur := hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible hx_gd
    let R0 : ℝ≥0∞ := if gelfandRadius (gDrazinInverse x) = 0 then ⊤
      else ENNReal.ofReal (gelfandRadius (gDrazinInverse x))⁻¹
    let a : ℤ → A := fun n ↦ if 0 ≤ n then -(gDrazinInverse x ^ (n.toNat + 1))
      else x ^ ((-n - 1).toNat) * gDrazinSpectralIdempotent x
    have hlaur_shift : HasLaurentSeriesOnAnnulus (fun z : ℂ ↦ (z - 0) ^ k • resolvent x z)
        (fun m : ℤ ↦ a (m - k)) (0 : ℂ) (0 : ℝ) R0 := by
      refine ⟨hlaur.r_nonneg, hlaur.r_lt, fun {w} hw ↦ ?_⟩
      have hw0 : w ≠ 0 := by simpa using hw.2
      have hs : HasSum (fun n : ℤ ↦ w ^ k • ((w - 0) ^ n • a n))
          ((w - 0) ^ k • resolvent x w) := by
        simpa only [sub_zero] using (hlaur.hasSum hw).const_smul (w ^ k)
      refine ((Equiv.subRight (k : ℤ)).hasSum_iff.mpr hs).congr_fun fun m ↦ ?_
      simp only [Equiv.subRight_apply, Function.comp_def, sub_zero, smul_smul]
      rw [← zpow_natCast w k, ← zpow_add₀ hw0]
      congr 2; omega
    have hcoeff0 := hlaur_shift.coeff_neg_add_one_eq_zero_of_analyticAt hg
      (.of_forall fun _ ↦ rfl) 0
    have hzero : x ^ k * gDrazinSpectralIdempotent x = 0 := by
      have h1 : a (-((0 : ℤ) + 1) - k) = x ^ k * gDrazinSpectralIdempotent x := by
        dsimp [a]
        rw [ite_eq_right (by omega)]
        congr 2; omega
      exact h1 ▸ hcoeff0
    have hy := hx_gd.isGDrazinInverseOf_gDrazinInverse
    refine ⟨gDrazinInverse x, k, hy.1, hy.2.1, ?_⟩
    calc x ^ k * gDrazinInverse x * x = x ^ k * (gDrazinInverse x * x) := by rw [mul_assoc]
      _ = x ^ k * (x * gDrazinInverse x) := by rw [hy.1.eq]
      _ = x ^ k * (1 - gDrazinSpectralIdempotent x) := by
          rw [gDrazinSpectralIdempotent_def, sub_sub_cancel]
      _ = x ^ k := by rw [mul_sub, mul_one, hzero, sub_zero]

/-- **Shi–Hou polynomial resolvent bound criterion**: if `resolvent x z` exists on a punctured
neighborhood of $0$ and satisfies $\|(\lambda \cdot 1 - x)^{-1}\| \le C / |\lambda|^k$ as
$\lambda \to 0$, then $x$ is algebraically Drazin invertible. -/
theorem isDrazinInvertible_of_eventually_norm_resolvent_le {x : A} {k : ℕ} {C : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ resolventSet ℂ x ∧ ‖resolvent x z‖ ≤ C / ‖z‖ ^ k) :
    IsDrazinInvertible x := by
  have hx_gd : IsGDrazinInvertible x :=
    (isGDrazinInvertible_iff_eventually_mem_resolventSet x).mpr (h.mono fun _ hz ↦ hz.1)
  have hlaur := hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible hx_gd
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (h.mono fun _ hz ↦ hz.2))
  obtain ⟨r₁, hr₁0, hr₁R⟩ := hlaur.exists_radius
  have hnorm0 : ‖x ^ (k + 1) * gDrazinSpectralIdempotent x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    let ρ : ℝ := min (min (r / 2) (r₁ / 2)) ((ε / (max C 1 + 1)) ^ (1 / 2 : ℝ))
    have hCpos : 0 < max C 1 + 1 := by positivity
    have hρ0 : 0 < ρ :=
      lt_min (lt_min (half_pos hr0) (half_pos hr₁0)) (Real.rpow_pos_of_pos (div_pos hε hCpos) _)
    have hρr : ρ < r := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr0))
    have hρr₁ : ρ < r₁ :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁0))
    have hρR : ENNReal.ofReal ρ < _ :=
      ((ENNReal.ofReal_lt_ofReal_iff hr₁0).mpr hρr₁).trans hr₁R
    have hcoeff := hlaur.circleLaurentCoeff_eq hρ0 hρR (-((k + 1 : ℕ) + 1 : ℤ))
    have ha_eq : x ^ (k + 1) * gDrazinSpectralIdempotent x =
        circleLaurentCoeff (resolvent x) 0 ρ (-((k + 1 : ℕ) + 1 : ℤ)) := by
      rw [hcoeff, ite_eq_right (by omega)]; congr 2; omega
    rw [ha_eq]
    have hsph : ∀ z ∈ sphere (0 : ℂ) ρ, ‖resolvent x z‖ ≤ max C 1 / ρ ^ k := fun z hz ↦ by
      have hnz : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp hz
      have hzb : z ∈ ball (0 : ℂ) r := by simpa [dist_zero_right, hnz] using hρr
      exact (hball z hzb (norm_ne_zero_iff.mp (hnz ▸ hρ0.ne'))).trans
        (by rw [hnz]; gcongr; exact le_max_left C 1)
    have hle := norm_circleLaurentCoeff_le hρ0.le hsph (-((k + 1 : ℕ) + 1 : ℤ))
    have hpow_eq : max C 1 / ρ ^ k * ρ ^ (- -((k + 1 : ℕ) + 1 : ℤ)) = max C 1 * ρ ^ 2 := by
      rw [neg_neg, ← zpow_natCast ρ k, div_eq_mul_inv, mul_assoc, ← zpow_neg,
        ← zpow_add₀ hρ0.ne',
        show -(k : ℤ) + ((k + 1 : ℕ) + 1 : ℤ) = (2 : ℕ) from by omega, zpow_natCast]
    rw [hpow_eq] at hle
    have hρ2 : ρ ^ 2 ≤ ε / (max C 1 + 1) := by
      calc ρ ^ 2 ≤ ((ε / (max C 1 + 1)) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hρ0.le (min_le_right _ _) 2
        _ = ε / (max C 1 + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hε.le hCpos.le)]; norm_num
    calc ‖circleLaurentCoeff (resolvent x) 0 ρ (-((k + 1 : ℕ) + 1 : ℤ))‖
        ≤ max C 1 * ρ ^ 2 := hle
      _ ≤ max C 1 * (ε / (max C 1 + 1)) := by gcongr
      _ = ε * (max C 1 / (max C 1 + 1)) := by ring
      _ ≤ ε * 1 := by gcongr; rw [div_le_one hCpos]; linarith
      _ = ε := mul_one ε
  have hzero : x ^ (k + 1) * gDrazinSpectralIdempotent x = 0 := norm_eq_zero.mp hnorm0
  have hy := hx_gd.isGDrazinInverseOf_gDrazinInverse
  refine ⟨gDrazinInverse x, k + 1, hy.1, hy.2.1, ?_⟩
  calc x ^ (k + 1) * gDrazinInverse x * x
      = x ^ (k + 1) * (gDrazinInverse x * x) := by rw [mul_assoc]
    _ = x ^ (k + 1) * (x * gDrazinInverse x) := by rw [hy.1.eq]
    _ = x ^ (k + 1) * (1 - gDrazinSpectralIdempotent x) := by
        rw [gDrazinSpectralIdempotent_def, sub_sub_cancel]
    _ = x ^ (k + 1) := by rw [mul_sub, mul_one, hzero, sub_zero]

/-- **Shi–Hou (2013) Laurent expansion**: for algebraically Drazin invertible $x \in A^D$, on
$0 < |z| < (\rho_{\mathrm{sp}}(x^d))^{-1}$,
$(z \cdot 1 - x)^{-1} = \sum_{n=0}^{\mathrm{ind}(x)-1} z^{-(n+1)} x^n (1 - x x^d) -
\sum_{n=0}^{\infty} z^n (x^d)^{n+1}$ (if $\mathrm{ind}(x) = 0$, the first sum vanishes). -/
theorem resolvent_eq_sum_sub_tsum_of_isDrazinInvertible {x : A} (hx : IsDrazinInvertible x)
    {z : ℂ} (hz0 : z ≠ 0) (hzr : ‖z‖ * gelfandRadius (drazinInverse x) < 1) :
    resolvent x z =
      (∑ n ∈ Finset.range (drazinIndex x),
          z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)) -
        ∑' n : ℕ, z ^ n • drazinInverse x ^ (n + 1) := by
  have hd_eq : gDrazinInverse x = drazinInverse x := hx.gDrazinInverse_eq_drazinInverse
  have hp_eq : gDrazinSpectralIdempotent x = drazinSpectralIdempotent x := by
    rw [gDrazinSpectralIdempotent_def, drazinSpectralIdempotent_def, hd_eq]
  rw [resolvent_eq_tsum_of_isGDrazinInvertible hx.isGDrazinInvertible_banach hz0 (by rwa [hd_eq]),
    hd_eq, hp_eq]
  congr 1
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [pow_mul_drazinSpectralIdempotent_eq_zero_of_le hx
    (not_lt.mp (by simpa [Finset.mem_range] using hn)), smul_zero]

/-- **Contour integral representation of the algebraic Drazin inverse**:
$x^d = -(2\pi i)^{-1} \oint_{|z|=r} z^{-1} (z \cdot 1 - x)^{-1}\,dz$ for any $r > 0$ satisfying
$r \cdot \rho_{\mathrm{sp}}(x^d) < 1$. -/
theorem drazinInverse_eq_circleIntegral_resolvent {x : A} (hx : IsDrazinInvertible x) {r : ℝ}
    (hr0 : 0 < r) (hr : r * gelfandRadius (drazinInverse x) < 1) :
    drazinInverse x = -(2 * π * I)⁻¹ • ∮ z in C(0, r), z⁻¹ • resolvent x z := by
  rw [← hx.gDrazinInverse_eq_drazinInverse]
  exact gDrazinInverse_eq_circleIntegral_resolvent hx.isGDrazinInvertible_banach hr0
    (by rwa [hx.gDrazinInverse_eq_drazinInverse])

/-- **Polynomial resolvent bound (necessity)**: if $x \in A^D$, there exists $C > 0$ such that
$\|(z \cdot 1 - x)^{-1}\| \le C / |z|^{\mathrm{ind}(x)}$ on a punctured neighborhood of $0$. -/
theorem eventually_norm_resolvent_le_of_isDrazinInvertible {x : A} (hx : IsDrazinInvertible x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      z ∈ resolventSet ℂ x ∧ ‖resolvent x z‖ ≤ C / ‖z‖ ^ drazinIndex x := by
  have hgd := hx.isGDrazinInvertible_banach
  have hd_eq : gDrazinInverse x = drazinInverse x := hx.gDrazinInverse_eq_drazinInverse
  have hlaur := hasLaurentSeriesOnAnnulus_resolvent_of_isGDrazinInvertible hgd
  let a : ℤ → A := fun n ↦ if 0 ≤ n then -(gDrazinInverse x ^ (n.toNat + 1))
    else x ^ ((-n - 1).toNat) * gDrazinSpectralIdempotent x
  have hpos_an : AnalyticAt ℂ (laurentPosPart a 0) 0 :=
    hlaur.analyticOnNhd_laurentPosPart 0 (mem_eball_self hlaur.outerRadius_pos)
  obtain ⟨r₁, hr₁0, hr₁M⟩ := Metric.eventually_nhds_iff_ball.mp
    (hpos_an.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one ‖laurentPosPart a 0 0‖))
  let M : ℝ := ‖laurentPosPart a 0 0‖ + 1
  let K : ℝ := ∑ n ∈ Finset.range (drazinIndex x), ‖x ^ n * drazinSpectralIdempotent x‖
  let C : ℝ := K + M + 1
  have hC : 0 < C := by
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hM : 0 ≤ M := by positivity
    dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  let R1 : ℝ := min 1 (min r₁ (gelfandRadius (drazinInverse x) + 1)⁻¹)
  have hR1 : 0 < R1 := by positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball]
  refine ⟨R1, hR1, fun z hz h0 ↦ ?_⟩
  have hzn : ‖z‖ < R1 := by simpa [dist_zero_right] using hz
  have hz_le_one : ‖z‖ ≤ 1 := hzn.le.trans (min_le_left _ _)
  have hzr₁ : z ∈ ball (0 : ℂ) r₁ := by
    simpa [dist_zero_right] using hzn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzd : ‖z‖ * gelfandRadius (drazinInverse x) < 1 := by
    have hpos : 0 < gelfandRadius (drazinInverse x) + 1 := by positivity
    calc ‖z‖ * gelfandRadius (drazinInverse x)
        ≤ ‖z‖ * (gelfandRadius (drazinInverse x) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
      _ < (gelfandRadius (drazinInverse x) + 1)⁻¹ * (gelfandRadius (drazinInverse x) + 1) := by
          gcongr; exact hzn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hres : z ∈ resolventSet ℂ x := (resolvent_laurent_at_point hgd h0 (by rwa [hd_eq])).1
  have hexp := resolvent_eq_sum_sub_tsum_of_isDrazinInvertible hx h0 hzd
  have hpos_eq : laurentPosPart a 0 z = -(∑' n : ℕ, z ^ n • drazinInverse x ^ (n + 1)) := by
    rw [laurentPosPart_def]
    dsimp [a]
    simp only [sub_zero, hd_eq, smul_neg, tsum_neg]
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr h0
  have hsum_le :
      ‖∑ n ∈ Finset.range (drazinIndex x),
        z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)‖ ≤
          K / ‖z‖ ^ drazinIndex x := by
    calc ‖∑ n ∈ Finset.range (drazinIndex x),
          z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)‖
        ≤ ∑ n ∈ Finset.range (drazinIndex x),
            ‖z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (drazinIndex x),
            ‖x ^ n * drazinSpectralIdempotent x‖ / ‖z‖ ^ drazinIndex x := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [norm_smul, norm_zpow, zpow_neg, ← div_eq_inv_mul, ← Nat.cast_one, ← Nat.cast_add,
            zpow_natCast]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hzn_pos _)
            (pow_le_pow_of_le_one hzn_pos.le hz_le_one (Finset.mem_range.mp hn))
      _ = K / ‖z‖ ^ drazinIndex x := by rw [← Finset.sum_div]
  have hneg_le : ‖-(∑' n : ℕ, z ^ n • drazinInverse x ^ (n + 1))‖ ≤ M / ‖z‖ ^ drazinIndex x := by
    rw [← hpos_eq]
    calc ‖laurentPosPart a 0 z‖ ≤ M := (hr₁M z hzr₁).le
      _ ≤ M / ‖z‖ ^ drazinIndex x :=
          (le_div_iff₀ (pow_pos hzn_pos _)).mpr
            (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hzn_pos.le hz_le_one))
  refine ⟨hres, ?_⟩
  rw [hexp, sub_eq_add_neg]
  calc ‖(∑ n ∈ Finset.range (drazinIndex x),
          z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)) +
          -(∑' n : ℕ, z ^ n • drazinInverse x ^ (n + 1))‖
      ≤ ‖∑ n ∈ Finset.range (drazinIndex x),
          z ^ (-((n : ℤ) + 1)) • (x ^ n * drazinSpectralIdempotent x)‖ +
          ‖-(∑' n : ℕ, z ^ n • drazinInverse x ^ (n + 1))‖ := norm_add_le _ _
    _ ≤ K / ‖z‖ ^ drazinIndex x + M / ‖z‖ ^ drazinIndex x := add_le_add hsum_le hneg_le
    _ = (K + M) / ‖z‖ ^ drazinIndex x := by rw [← add_div]
    _ ≤ C / ‖z‖ ^ drazinIndex x := by gcongr; dsimp [C]; linarith

end ShiHou

/-! ### 4. Holomorphic-calculus Drazin and g-Drazin criteria (Koliha–Cvetković-Ilić–Deng 2012) -/

section HolomorphicCriteria

section RingCoprime

variable {A : Type*} [Ring A]

private lemma isDrazinInvertible_mul_isUnit_of_commute {a u : A} (hu : IsUnit u)
    (hcomm : Commute a u) : IsDrazinInvertible (a * u) ↔ IsDrazinInvertible a := by
  suffices h : ∀ (b v : A), IsUnit v → Commute b v →
      IsDrazinInvertible b → IsDrazinInvertible (b * v) by
    refine ⟨fun hau ↦ ?_, h a u hu hcomm⟩
    have hu' : IsUnit (↑hu.unit⁻¹ : A) := Units.isUnit _
    have hc' : Commute (a * u) (↑hu.unit⁻¹ : A) :=
      (hcomm.units_inv_right).mul_left (Commute.units_inv_right (Commute.refl u))
    simpa [mul_assoc, hu.unit_spec, Units.mul_inv] using h (a * u) (↑hu.unit⁻¹ : A) hu' hc' hau
  rintro b v hv hcv ⟨y, k, hy⟩
  refine ⟨y * ↑hv.unit⁻¹, max k 0, ?_⟩
  simpa only [hv.unit_spec] using hy.mul_of_commute hv.unit.isDrazinInverseOf_inv hcv

private lemma isDrazinInvertible_of_coprime_pow_mul {a b u v : A} {k : ℕ}
    (hk1 : 1 ≤ k) (hkd : drazinIndex (a * b) ≤ k)
    (hc_ab : Commute a b) (hc_ua : Commute u a) (hc_ub : Commute u b)
    (hc_va : Commute v a) (hc_vb : Commute v b)
    (hcop : u * a ^ k + v * b ^ k = 1) (hab : IsDrazinInvertible (a * b)) :
    IsDrazinInvertible a := by
  let d := drazinInverse (a * b)
  let e := drazinSpectralIdempotent (a * b)
  have hab_pow : (a * b) ^ k * e = 0 := by
    have hyd := hab.isDrazinInverseOf_drazinInverse.mono hkd
    calc (a * b) ^ k * e = (a * b) ^ k * (1 - a * b * d) := by
          dsimp [e]; rw [drazinSpectralIdempotent_def]
      _ = (a * b) ^ k - (a * b) ^ (k + 1) * d := by
            rw [mul_sub, mul_one, pow_succ]; simp only [mul_assoc]
      _ = 0 := by rw [hyd.pow_succ_mul_eq_pow le_rfl, sub_self]
  have habk : a ^ k * b ^ k * e = 0 := by rwa [hc_ab.mul_pow] at hab_pow
  have hc_a_ab : Commute (a * b) a := by
    rw [Commute, SemiconjBy, mul_assoc, ← hc_ab.eq, ← mul_assoc]
  have hc_b_ab : Commute (a * b) b := hc_ab.mul_left (Commute.refl b)
  have hc_ab_u : Commute (a * b) u := hc_ua.symm.mul_left hc_ub.symm
  have hc_ab_v : Commute (a * b) v := hc_va.symm.mul_left hc_vb.symm
  have hce_a : Commute e a := commute_drazinSpectralIdempotent_of_commute hc_a_ab
  have hce_b : Commute e b := commute_drazinSpectralIdempotent_of_commute hc_b_ab
  have hce_u : Commute e u := commute_drazinSpectralIdempotent_of_commute hc_ab_u
  have hce_v : Commute e v := commute_drazinSpectralIdempotent_of_commute hc_ab_v
  have hcd_a : Commute d a := hab.commute_drazinInverse_of_commute hc_a_ab
  have he_idem : IsIdempotentElem e := isIdempotentElem_drazinSpectralIdempotent (a * b)
  let p₁ := u * a ^ k * e
  let p := v * b ^ k * e
  have hp_sum : p₁ + p = e := by dsimp [p₁, p]; rw [← add_mul, hcop, one_mul]
  have hap : a ^ k * p = 0 := by
    calc a ^ k * (v * b ^ k * e) = (a ^ k * v) * b ^ k * e := by simp only [mul_assoc]
      _ = v * (a ^ k * b ^ k * e) := by rw [(hc_va.symm.pow_left k).eq]; simp only [mul_assoc]
      _ = 0 := by rw [habk, mul_zero]
  have hp_mul_p1 : p * p₁ = 0 := by
    calc (v * b ^ k * e) * (u * a ^ k * e)
        = v * (b ^ k * (e * u)) * a ^ k * e := by simp only [mul_assoc]
      _ = v * ((b ^ k * u) * (e * a ^ k)) * e := by rw [hce_u.eq]; simp only [mul_assoc]
      _ = v * u * (b ^ k * a ^ k * e) * e := by
          rw [(hc_ub.symm.pow_left k).eq, (hce_a.pow_right k).eq]; simp only [mul_assoc]
      _ = 0 := by rw [← (hc_ab.pow_pow k k).eq, habk, mul_zero, zero_mul]
  have hp1_mul_p : p₁ * p = 0 := by
    calc (u * a ^ k * e) * (v * b ^ k * e)
        = u * (a ^ k * (e * v) * b ^ k) * e := by simp only [mul_assoc]
      _ = u * ((a ^ k * v) * (e * b ^ k)) * e := by rw [hce_v.eq]; simp only [mul_assoc]
      _ = u * v * (a ^ k * b ^ k * e) * e := by
          rw [(hc_va.symm.pow_left k).eq, (hce_b.pow_right k).eq]; simp only [mul_assoc]
      _ = 0 := by rw [habk, mul_zero, zero_mul]
  have hep1 : e * p₁ = p₁ := by
    calc e * (u * a ^ k * e) = (e * u) * a ^ k * e := by simp only [mul_assoc]
      _ = u * (e * a ^ k) * e := by rw [hce_u.eq]; simp only [mul_assoc]
      _ = u * (a ^ k * (e * e)) := by rw [(hce_a.pow_right k).eq]; simp only [mul_assoc]
      _ = p₁ := by rw [he_idem.eq]; simp only [p₁, mul_assoc]
  have hp1_idem : p₁ * p₁ = p₁ := by
    have h1 : p₁ = e - p := eq_sub_of_add_eq hp_sum
    nth_rw 1 [h1]; rw [sub_mul, hep1, hp_mul_p1, sub_zero]
  have h1e_p : (1 - e) * p = 0 := by
    have hp_e : p * e = p := by dsimp [p]; rw [mul_assoc, he_idem.eq]
    have hce_p : Commute e p :=
      (hce_v.mul_right (hce_b.pow_right k)).mul_right (Commute.refl e)
    calc (1 - e) * p = p - e * p := by rw [sub_mul, one_mul]
      _ = p - p * e := by rw [hce_p.eq]
      _ = 0 := by rw [hp_e, sub_self]
  have hcp1_a : Commute p₁ a :=
    (hc_ua.mul_left ((Commute.refl a).pow_left k)).mul_left hce_a
  let z := b * d * (1 - e) + u * a ^ (k - 1) * p₁
  have hca_z : Commute a z := by
    refine ((hc_ab.mul_right hcd_a.symm).mul_right
      ((Commute.one_right a).sub_right hce_a.symm)).add_right ?_
    exact (hc_ua.symm.mul_right ((Commute.refl a).pow_right (k - 1))).mul_right hcp1_a.symm
  have haz : a * z = 1 - p := by
    have hbd1 : a * (b * d * (1 - e)) = 1 - e := by
      have h1 : a * b * d = 1 - e := by
        dsimp [e]; rw [drazinSpectralIdempotent_def, sub_sub_cancel]
      calc a * (b * d * (1 - e)) = (a * b * d) * (1 - e) := by simp only [mul_assoc]
        _ = (1 - e) * (1 - e) := by rw [h1]
        _ = 1 - e := he_idem.one_sub.eq
    have hau : a * (u * a ^ (k - 1) * p₁) = p₁ := by
      have h1 : a * (u * a ^ (k - 1)) = u * a ^ k := by
        rw [← mul_assoc, ← hc_ua.eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      calc a * (u * a ^ (k - 1) * p₁)
          = (a * (u * a ^ (k - 1))) * p₁ := by simp only [mul_assoc]
        _ = (u * a ^ k) * (e * p₁) := by rw [h1, hep1]
        _ = p₁ * p₁ := by dsimp [p₁]; simp only [mul_assoc]
        _ = p₁ := hp1_idem
    rw [mul_add, hbd1, hau, show 1 - e + p₁ = 1 - p from by rw [← hp_sum]; abel]
  have hzp : z * p = 0 := by
    calc (b * d * (1 - e) + u * a ^ (k - 1) * p₁) * p
        = b * d * ((1 - e) * p) + u * a ^ (k - 1) * (p₁ * p) := by
          rw [add_mul]; simp only [mul_assoc]
      _ = 0 := by rw [h1e_p, hp1_mul_p, mul_zero, mul_zero, add_zero]
  refine ⟨z, k, hca_z, ?_, ?_⟩
  · calc z * a * z = z * (a * z) := by rw [mul_assoc]
      _ = z * (1 - p) := by rw [haz]
      _ = z := by rw [mul_sub, mul_one, hzp, sub_zero]
  · calc a ^ k * z * a = a ^ k * (z * a) := by rw [mul_assoc]
      _ = a ^ k * (a * z) := by rw [hca_z.eq]
      _ = a ^ k * (1 - p) := by rw [haz]
      _ = a ^ k := by rw [mul_sub, mul_one, hap, sub_zero]

end RingCoprime

section BanachHolomorphic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma accPt_iff_forall_ball {c : ℂ} {s : Set ℂ} :
    AccPt c (𝓟 s) ↔ ∀ ε > 0, ∃ y ∈ ball c ε, y ≠ c ∧ y ∈ s := by
  rw [accPt_iff_frequently, (Metric.nhds_basis_ball (x := c)).frequently_iff]

/-- **Generalized Drazin holomorphic-calculus criterion** (Koliha–Cvetković-Ilić–Deng 2012):
if $f$ is holomorphic on an open neighborhood $U$ of $\sigma(x)$ and
$f^{-1}(0) \cap \sigma(x) = S$ is finite, then $f(x) \in A^d$ iff $\delta \cdot 1 - x \in A^d$
for every $\delta \in S$. -/
theorem isGDrazinInvertible_holomorphicCalculusOn_iff {x : A} {U : TopologicalSpace.Opens ℂ}
    (hx : spectrum ℂ x ⊆ U) (f : holomorphicFunctions U) (S : Finset ℂ)
    (hS : ∀ z : ℂ, (z ∈ spectrum ℂ x ∧ extend f z = 0) ↔ z ∈ S) :
    IsGDrazinInvertible (holomorphicCalculusOn x U hx f) ↔
      ∀ z ∈ S, IsGDrazinInvertible (algebraMap ℂ A z - x) := by
  rw [isGDrazinInvertible_iff_not_accPt_spectrum, spectrum_holomorphicCalculusOn]
  constructor
  · intro hnot δ hδ
    rw [isGDrazinInvertible_iff_not_accPt_spectrum]
    intro hacc
    have hδ_spec : δ ∈ spectrum ℂ x := (hS δ).mpr hδ |>.1
    have hδ_f : extend f δ = 0 := (hS δ).mpr hδ |>.2
    have hδ_acc : AccPt δ (𝓟 (spectrum ℂ x)) := by
      rw [accPt_iff_forall_ball] at hacc ⊢
      intro ε hε
      obtain ⟨w, hw_ball, hw0, hw_spec⟩ := hacc ε hε
      refine ⟨δ - w, ?_, fun heq ↦ hw0 (by simpa [sub_eq_self] using heq), ?_⟩
      · simpa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hw_ball
      · have heq : algebraMap ℂ A (δ - w) - x =
            -(algebraMap ℂ A w - (algebraMap ℂ A δ - x)) := by
          rw [map_sub]; abel
        rw [_root_.spectrum.mem_iff, heq, IsUnit.neg_iff]
        exact _root_.spectrum.mem_iff.mp hw_spec
    have hf_an : AnalyticAt ℂ (extend f) δ :=
      (differentiableOn_extend f).analyticAt (U.isOpen.mem_nhds (hx hδ_spec))
    rcases hf_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · rw [accPt_iff_frequently_nhdsNE] at hδ_acc
      have hdisj : ∀ᶠ w in 𝓝 δ, ∀ s ∈ S.erase δ, w ≠ s :=
        (eventually_all_finset (S.erase δ)).mpr fun s hs ↦
          isOpen_ne.mem_nhds (Finset.ne_of_mem_erase hs).symm
      have hev : ∀ᶠ w in 𝓝[≠] δ, extend f w = 0 ∧ w ∉ S := by
        filter_upwards [nhdsWithin_le_nhds hzero, nhdsWithin_le_nhds hdisj,
          self_mem_nhdsWithin] with w hw0 hw_ne hwδ
        exact ⟨hw0, fun hwS ↦ hw_ne w (Finset.mem_erase.mpr ⟨hwδ, hwS⟩) rfl⟩
      obtain ⟨w, hw_spec, hw0, hwS⟩ := (hδ_acc.and_eventually hev).exists
      exact hwS ((hS w).mp ⟨hw_spec, hw0⟩)
    · apply hnot
      rw [accPt_iff_forall_ball]
      intro ε hε
      obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousAt_iff.mp hf_an.continuousAt ε hε
      obtain ⟨r₂, hr₂, hr₂_ne⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      rw [accPt_iff_forall_ball] at hδ_acc
      obtain ⟨w, hw_ball, hw_ne, hw_spec⟩ := hδ_acc (min r₁ r₂) (lt_min hr₁ hr₂)
      have hw_dist : dist w δ < min r₁ r₂ := mem_ball.mp hw_ball
      refine ⟨extend f w, ?_, ?_, w, hw_spec, rfl⟩
      · simpa [mem_ball, hδ_f] using hr₁_ball (hw_dist.trans_le (min_le_left _ _))
      · exact hr₂_ne (hw_dist.trans_le (min_le_right _ _)) hw_ne
  · intro hgd hacc
    rw [accPt_iff_forall_ball] at hacc
    have hseq : ∀ n : ℕ, ∃ z ∈ spectrum ℂ x,
        extend f z ≠ 0 ∧ dist (extend f z) 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := by
      intro n
      obtain ⟨w, hw_ball, hw_ne, z, hz_spec, rfl⟩ := hacc ((n + 1 : ℕ) : ℝ)⁻¹ (by positivity)
      exact ⟨z, hz_spec, hw_ne, mem_ball.mp hw_ball⟩
    choose z hz_spec hz_ne hz_dist using hseq
    obtain ⟨δ, hδ_spec, φ, hφ_mono, hφ_lim⟩ := (_root_.spectrum.isCompact x).isSeqCompact hz_spec
    have hcont : ContinuousAt (extend f) δ :=
      (differentiableOn_extend f).continuousOn.continuousAt (U.isOpen.mem_nhds (hx hδ_spec))
    have hlim_f : Tendsto (fun k ↦ extend f (z (φ k))) atTop (𝓝 (extend f δ)) :=
      hcont.tendsto.comp hφ_lim
    have hlim_0 : Tendsto (fun k ↦ extend f (z (φ k))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa only [dist_zero_right] using (hz_dist (φ k)).le) ?_)
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
        (fun k ↦ Nat.cast_le.mpr (Nat.le_succ (φ k)))
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hδ0 : extend f δ = 0 := tendsto_nhds_unique hlim_f hlim_0
    have hδ_gd := hgd δ ((hS δ).mp ⟨hδ_spec, hδ0⟩)
    rw [isGDrazinInvertible_iff_not_accPt_spectrum] at hδ_gd
    apply hδ_gd
    rw [accPt_iff_forall_ball]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine ⟨δ - z (φ K), ?_, fun h0 ↦ hz_ne (φ K) ((sub_eq_zero.mp h0).symm ▸ hδ0), ?_⟩
    · simpa [mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev] using hK K le_rfl
    · have heq : algebraMap ℂ A (δ - z (φ K)) - (algebraMap ℂ A δ - x) =
          -(algebraMap ℂ A (z (φ K)) - x) := by rw [map_sub]; abel
      rw [_root_.spectrum.mem_iff, heq, IsUnit.neg_iff]
      exact _root_.spectrum.mem_iff.mp (hz_spec (φ K))

omit [CompleteSpace A] in
private lemma isDrazinInvertible_prod_X_sub_C_iff (x : A) (S : Finset ℂ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ S, 1 ≤ m z) :
    IsDrazinInvertible
        (Polynomial.aeval x (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ m z)) ↔
      ∀ z ∈ S, IsDrazinInvertible (algebraMap ℂ A z - x) := by
  classical
  have hc_poly : ∀ p q : ℂ[X], Commute (Polynomial.aeval x p) (Polynomial.aeval x q) :=
    fun p q ↦ by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  induction S using Finset.induction with
  | empty => simp [isDrazinInvertible_one]
  | insert a T haT ih =>
    have hmT : ∀ z ∈ T, 1 ≤ m z := fun z hz ↦ hm z (Finset.mem_insert_of_mem hz)
    have hma : 1 ≤ m a := hm a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert haT, map_mul, Finset.forall_mem_insert]
    let Pa : ℂ[X] := (Polynomial.X - Polynomial.C a) ^ m a
    let PT : ℂ[X] := ∏ z ∈ T, (Polynomial.X - Polynomial.C z) ^ m z
    have hPa_ev : Polynomial.aeval x Pa = (x - algebraMap ℂ A a) ^ m a := by simp [Pa]
    have hcop_pair : ∀ z ∈ T, IsCoprime (Polynomial.X - Polynomial.C a)
        (Polynomial.X - Polynomial.C z) := by
      intro z hz
      have haz : a ≠ z := fun h ↦ haT (h ▸ hz)
      refine ⟨Polynomial.C (z - a)⁻¹, -Polynomial.C (z - a)⁻¹, ?_⟩
      calc Polynomial.C (z - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
            -Polynomial.C (z - a)⁻¹ * (Polynomial.X - Polynomial.C z)
          = Polynomial.C ((z - a)⁻¹ * (z - a)) := by simp [map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr haz.symm), map_one]
    have hcop : IsCoprime Pa PT :=
      (IsCoprime.prod_right fun z hz ↦ (hcop_pair z hz).pow_right).pow_left (m := m a)
    constructor
    · intro hprod
      have ha_pow : IsDrazinInvertible (Polynomial.aeval x Pa) := by
        let k := max (drazinIndex (Polynomial.aeval x Pa * Polynomial.aeval x PT)) 1
        obtain ⟨U, V, hUV⟩ := hcop.pow (m := k) (n := k)
        have hUV_ev := congrArg (Polynomial.aeval x) hUV
        simp only [map_add, map_mul, map_pow, map_one] at hUV_ev
        exact isDrazinInvertible_of_coprime_pow_mul (le_max_right _ _) (le_max_left _ _)
          (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) hUV_ev hprod
      have hT_pow : IsDrazinInvertible (Polynomial.aeval x PT) := by
        let k := max (drazinIndex (Polynomial.aeval x PT * Polynomial.aeval x Pa)) 1
        obtain ⟨U, V, hUV⟩ := hcop.symm.pow (m := k) (n := k)
        have hUV_ev := congrArg (Polynomial.aeval x) hUV
        simp only [map_add, map_mul, map_pow, map_one] at hUV_ev
        exact isDrazinInvertible_of_coprime_pow_mul (le_max_right _ _) (le_max_left _ _)
          (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) (hc_poly _ _) hUV_ev
          ((hc_poly Pa PT).eq ▸ hprod)
      rw [hPa_ev, isDrazinInvertible_pow_iff hma] at ha_pow
      rw [← neg_sub, PaperLib.isDrazinInvertible_neg_iff]
      exact ⟨ha_pow, (ih hmT).mp hT_pow⟩
    · rintro ⟨ha, hT⟩
      rw [← neg_sub, PaperLib.isDrazinInvertible_neg_iff] at ha
      have ha' : IsDrazinInvertible (Polynomial.aeval x Pa) := hPa_ev ▸ ha.pow (m a)
      exact ha'.mul_of_commute ((ih hmT).mpr hT) (hc_poly Pa PT)

/-- **Algebraic Drazin holomorphic-calculus criterion** (Koliha–Cvetković-Ilić–Deng 2012, with
finite-order-zero hypothesis): if $f$ is holomorphic on an open neighborhood $U$ of $\sigma(x)$,
$f^{-1}(0) \cap \sigma(x) = S$ is finite, and $f$ does not vanish to infinite order at any point
of $S$ (i.e., $f$ does not vanish identically on any connected component of $U$ meeting $S$), then
$f(x) \in A^D$ iff $\delta \cdot 1 - x \in A^D$ for every $\delta \in S$. -/
theorem isDrazinInvertible_holomorphicCalculusOn_iff {x : A} {U : TopologicalSpace.Opens ℂ}
    (hx : spectrum ℂ x ⊆ U) (f : holomorphicFunctions U) (S : Finset ℂ)
    (hS : ∀ z : ℂ, (z ∈ spectrum ℂ x ∧ extend f z = 0) ↔ z ∈ S)
    (hfin : ∀ z ∈ S, analyticOrderAt (extend f) z ≠ ⊤) :
    IsDrazinInvertible (holomorphicCalculusOn x U hx f) ↔
      ∀ z ∈ S, IsDrazinInvertible (algebraMap ℂ A z - x) := by
  classical
  let m : ℂ → ℕ := fun z ↦ analyticOrderNatAt (extend f) z
  let P : ℂ[X] := ∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ m z
  have hm_ge : ∀ z ∈ S, 1 ≤ m z := fun z hz ↦ by
    have hf_an : AnalyticAt ℂ (extend f) z :=
      (differentiableOn_extend f).analyticAt (U.isOpen.mem_nhds (hx ((hS z).mpr hz).1))
    have hne0 : analyticOrderAt (extend f) z ≠ 0 :=
      hf_an.analyticOrderAt_ne_zero.mpr ((hS z).mpr hz).2
    have hcast : (m z : ℕ∞) ≠ 0 := by
      dsimp [m]
      rwa [Nat.cast_analyticOrderNatAt (hfin z hz)]
    exact Nat.pos_of_ne_zero fun h0 ↦ hcast (by simp [h0])
  have hP_eval : ∀ w : ℂ, P.eval w = 0 ↔ w ∈ S := by
    intro w
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨z, hz, hpow⟩ ↦ ?_,
      fun hw ↦ ⟨w, hw, by rw [sub_self, zero_pow (by have := hm_ge w hw; omega)]⟩⟩
    rw [pow_eq_zero_iff (by have := hm_ge z hz; omega), sub_eq_zero] at hpow
    rwa [hpow]
  let q_loc : ∀ z : ℂ, ℂ → ℂ := fun z ↦
    if hz : z ∈ S then
      let gz := (((differentiableOn_extend f).analyticAt
        (U.isOpen.mem_nhds (hx ((hS z).mpr hz).1))).analyticOrderAt_ne_top.mp
        (hfin z hz)).choose
      fun w ↦ gz w / ∏ s ∈ S.erase z, (w - s) ^ m s
    else fun _ ↦ 0
  have hq_prop : ∀ z (hz : z ∈ S), AnalyticAt ℂ (q_loc z) z ∧ q_loc z z ≠ 0 ∧
      q_loc z =ᶠ[𝓝 z] fun w ↦ if w = z then q_loc z z else extend f w / P.eval w := by
    intro z hz
    have hf_an : AnalyticAt ℂ (extend f) z :=
      (differentiableOn_extend f).analyticAt (U.isOpen.mem_nhds (hx ((hS z).mpr hz).1))
    have hex := hf_an.analyticOrderAt_ne_top.mp (hfin z hz)
    let gz := hex.choose
    have hgz_an : AnalyticAt ℂ gz z := hex.choose_spec.1
    have hgz_ne : gz z ≠ 0 := hex.choose_spec.2.1
    have hgz_eq : extend f =ᶠ[𝓝 z] fun w ↦ (w - z) ^ m z • gz w := hex.choose_spec.2.2
    have hden_ne : (∏ s ∈ S.erase z, (z - s) ^ m s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s hs ↦ pow_ne_zero _
        (sub_ne_zero.mpr fun hzs ↦ (Finset.ne_of_mem_erase hs) hzs.symm)
    have hden_an : AnalyticAt ℂ (fun w ↦ ∏ s ∈ S.erase z, (w - s) ^ m s) z :=
      Finset.analyticAt_fun_prod _ fun _ _ ↦ ((analyticAt_id.sub analyticAt_const).pow _)
    have hq_eq_fun : q_loc z = fun w ↦ gz w / ∏ s ∈ S.erase z, (w - s) ^ m s := by
      simp [q_loc, hz, gz]
    refine ⟨hq_eq_fun ▸ hgz_an.div hden_an hden_ne,
      hq_eq_fun ▸ div_ne_zero hgz_ne hden_ne, ?_⟩
    have hdisj : ∀ᶠ w in 𝓝 z, ∀ s ∈ S.erase z, w ≠ s :=
      (eventually_all_finset (S.erase z)).mpr fun s hs ↦
        isOpen_ne.mem_nhds (Finset.ne_of_mem_erase hs).symm
    filter_upwards [hgz_eq, hdisj] with w hw_f hw_disj
    by_cases hwz : w = z
    · simp [hwz]
    · have hPw : P.eval w = (w - z) ^ m z * ∏ s ∈ S.erase z, (w - s) ^ m s := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.mul_prod_erase S _ hz]
      have hw_nz : (w - z) ^ m z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwz)
      simp only [hwz, ↓reduceIte, hq_eq_fun, hPw]
      rw [hw_f, smul_eq_mul, mul_div_mul_left _ _ hw_nz]
  let g : ℂ → ℂ := fun w ↦ if w ∈ S then q_loc w w else extend f w / P.eval w
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hwU
    by_cases hwS : w ∈ S
    · obtain ⟨hq_an, _, hq_ev⟩ := hq_prop w hwS
      have hdisj : ∀ᶠ z in 𝓝 w, ∀ s ∈ S.erase w, z ≠ s :=
        (eventually_all_finset (S.erase w)).mpr fun s hs ↦
          isOpen_ne.mem_nhds (Finset.ne_of_mem_erase hs).symm
      have hev : g =ᶠ[𝓝 w] q_loc w := by
        filter_upwards [hq_ev, hdisj] with z hqz hz_disj
        rw [hqz]
        by_cases hzw : z = w
        · subst hzw; simp [g, hwS]
        · have hzS : z ∉ S := fun hzS ↦ hz_disj z (Finset.mem_erase.mpr ⟨hzw, hzS⟩) rfl
          simp [g, hzw, hzS]
      exact (hq_an.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hU_diff : DifferentiableWithinAt ℂ (fun z ↦ extend f z / P.eval z) U w :=
        ((differentiableOn_extend f w hwU).div ((P.differentiable w).differentiableWithinAt)
          (mt (hP_eval w).mp hwS))
      have hev : g =ᶠ[𝓝 w] fun z ↦ extend f z / P.eval z := by
        filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hwS] with z (hzS : z ∉ S)
        simp [g, hzS]
      exact hU_diff.congr_of_eventuallyEq (nhdsWithin_le_nhds hev) (by simp [g, hwS])
  let g_hf : holomorphicFunctions U := of U g hg_diff
  have hfac : f = of U (fun w ↦ P.eval w) P.differentiable.differentiableOn * g_hf := by
    ext ⟨w, hwU⟩
    simp only [Subalgebra.coe_mul, ContinuousMap.coe_mul, Pi.mul_apply, g_hf, of_apply,
      ← extend_apply f ⟨w, hwU⟩]
    by_cases hwS : w ∈ S
    · simp [((hS w).mpr hwS).2, (hP_eval w).mpr hwS]
    · simp [g, hwS, mul_div_cancel₀ _ (mt (hP_eval w).mp hwS)]
  let G : A := holomorphicCalculusOn x U hx g_hf
  have hG_unit : IsUnit G := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ G := by
      rw [spectrum_holomorphicCalculusOn]
      rintro ⟨w, hw_spec, hw0⟩
      rw [extend_apply g_hf ⟨w, hx hw_spec⟩, of_apply] at hw0
      by_cases hwS : w ∈ S
      · simp only [g, hwS, ↓reduceIte] at hw0
        exact (hq_prop w hwS).2.1 hw0
      · have hfn0 : extend f w ≠ 0 := fun hf0 ↦ hwS ((hS w).mp ⟨hw_spec, hf0⟩)
        have hPn0 : P.eval w ≠ 0 := mt (hP_eval w).mp hwS
        simp only [g, hwS, ↓reduceIte, div_eq_zero_iff] at hw0
        exact hfn0 (hw0.elim id (fun h ↦ absurd h hPn0))
    have hres := _root_.spectrum.notMem_iff.mp h0
    rwa [map_zero, zero_sub, IsUnit.neg_iff] at hres
  have hcomm : Commute (Polynomial.aeval x P) G := by
    rw [← holomorphicCalculusOn_polynomial x U hx P, Commute, SemiconjBy, ← map_mul, ← map_mul,
      mul_comm]
  have hcalc : holomorphicCalculusOn x U hx f = Polynomial.aeval x P * G := by
    conv_lhs => rw [hfac, map_mul, holomorphicCalculusOn_polynomial]
  rw [hcalc, isDrazinInvertible_mul_isUnit_of_commute hG_unit hcomm]
  exact isDrazinInvertible_prod_X_sub_C_iff x S m hm_ge

end BanachHolomorphic

end HolomorphicCriteria

/-! ### 5. Orthogonal-product Drazin sum and Peirce corner equivalences -/

section BlockDrazin

private lemma mul_resolvent_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A}
    {z : ℂ} (h : z ∈ resolventSet ℂ a) : (algebraMap ℂ A z - a) * resolvent a z = 1 := by
  rw [_root_.spectrum.resolvent_eq h]
  exact (congrArg (· * (↑h.unit⁻¹ : A)) (IsUnit.unit_spec h).symm).trans (Units.mul_inv h.unit)

private lemma resolvent_mul_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A}
    {z : ℂ} (h : z ∈ resolventSet ℂ a) : resolvent a z * (algebraMap ℂ A z - a) = 1 := by
  rw [_root_.spectrum.resolvent_eq h]
  exact (congrArg ((↑h.unit⁻¹ : A) * ·) (IsUnit.unit_spec h).symm).trans (Units.inv_mul h.unit)

private lemma resolvent_eq_of_inverses {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a w : A}
    {z : ℂ} (hr : (algebraMap ℂ A z - a) * w = 1) (hl : w * (algebraMap ℂ A z - a) = 1) :
    z ∈ resolventSet ℂ a ∧ resolvent a z = w := by
  have hres : z ∈ resolventSet ℂ a :=
    _root_.spectrum.mem_resolventSet_iff.mpr ⟨⟨_, w, hr, hl⟩, rfl⟩
  refine ⟨hres, ?_⟩
  rw [_root_.spectrum.resolvent_eq hres]
  exact Units.inv_eq_of_mul_eq_one_right ((congrArg (· * w) (IsUnit.unit_spec hres)).trans hr)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Additive closure for orthogonal products ($a b = 0$)**: in a complex unital Banach algebra
$A$, if $a, b \in A^D$ satisfy $a b = 0$, then $a + b \in A^D$. -/
theorem isDrazinInvertible_add_of_mul_eq_zero {a b : A} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) : IsDrazinInvertible (a + b) := by
  obtain ⟨Ca, _, hev_a⟩ := eventually_norm_resolvent_le_of_isDrazinInvertible ha
  obtain ⟨Cb, _, hev_b⟩ := eventually_norm_resolvent_le_of_isDrazinInvertible hb
  refine isDrazinInvertible_of_eventually_norm_resolvent_le
    (k := drazinIndex b + drazinIndex a) (C := Cb * Ca) ?_
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_a hev_b ⊢
  obtain ⟨ra, hra, hball_a⟩ := hev_a
  obtain ⟨rb, hrb, hball_b⟩ := hev_b
  refine ⟨min 1 (min ra rb), lt_min zero_lt_one (lt_min hra hrb), fun {z} hz h0 ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa [dist_zero_right] using hz.le.trans (min_le_left _ _)
  obtain ⟨hres_a, hle_a⟩ :=
    hball_a (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))) h0
  obtain ⟨hres_b, hle_b⟩ :=
    hball_b (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))) h0
  let ua := resolvent a z
  let ub := resolvent b z
  have hfac : (algebraMap ℂ A z - a) * (algebraMap ℂ A z - b) =
      z • (algebraMap ℂ A z - (a + b)) := by
    rw [Algebra.algebraMap_eq_smul_one]
    calc (z • (1 : A) - a) * (z • (1 : A) - b)
        = z • (1 : A) * (z • (1 : A)) - a * (z • (1 : A)) - (z • (1 : A) * b - a * b) := by
          rw [mul_sub, sub_mul, sub_mul]
      _ = (z * z) • (1 : A) - z • b - z • a + a * b := by
          simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; abel
      _ = z • (z • (1 : A) - (a + b)) := by rw [hab, add_zero, smul_sub, smul_add, smul_smul]; abel
  have hinv_r : (algebraMap ℂ A z - (a + b)) * (z • (ub * ua)) = 1 := by
    calc (algebraMap ℂ A z - (a + b)) * (z • (ub * ua))
        = (z • (algebraMap ℂ A z - (a + b))) * (ub * ua) := by rw [mul_smul_comm, smul_mul_assoc]
      _ = (algebraMap ℂ A z - a) * (((algebraMap ℂ A z - b) * ub) * ua) := by
          rw [← hfac]; simp only [mul_assoc]
      _ = 1 := by rw [mul_resolvent_eq_one hres_b, one_mul, mul_resolvent_eq_one hres_a]
  have hinv_l : (z • (ub * ua)) * (algebraMap ℂ A z - (a + b)) = 1 := by
    calc (z • (ub * ua)) * (algebraMap ℂ A z - (a + b))
        = (ub * ua) * (z • (algebraMap ℂ A z - (a + b))) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = ub * ((ua * (algebraMap ℂ A z - a)) * (algebraMap ℂ A z - b)) := by
          rw [← hfac]; simp only [mul_assoc]
      _ = 1 := by rw [resolvent_mul_eq_one hres_a, one_mul, resolvent_mul_eq_one hres_b]
  obtain ⟨hres_ab, hres_eq⟩ := resolvent_eq_of_inverses hinv_r hinv_l
  refine ⟨hres_ab, ?_⟩
  rw [hres_eq]
  calc ‖z • (ub * ua)‖ = ‖z‖ * ‖ub * ua‖ := norm_smul z (ub * ua)
    _ ≤ ‖z‖ * (‖ub‖ * ‖ua‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg z)
    _ ≤ 1 * ((Cb / ‖z‖ ^ drazinIndex b) * (Ca / ‖z‖ ^ drazinIndex a)) := by
        refine mul_le_mul hz1 (mul_le_mul hle_b hle_a (norm_nonneg _) (by positivity))
          (by positivity) zero_le_one
    _ = Cb * Ca / ‖z‖ ^ (drazinIndex b + drazinIndex a) := by
        rw [one_mul, pow_add]; ring

/-- **Hartwig–Wang–Wei finite sum formula ($a b = 0$)**: in a complex unital Banach algebra $A$,
if $a, b \in A^D$ and $a b = 0$, then
$(a + b)^d = \sum_{i=0}^{\mathrm{ind}(b)-1} b^i b^\pi (a^d)^{i+1} +
\sum_{i=0}^{\mathrm{ind}(a)-1} (b^d)^{i+1} a^i a^\pi$. -/
theorem drazinInverse_add_of_mul_eq_zero {a b : A} (ha : IsDrazinInvertible a)
    (hb : IsDrazinInvertible b) (hab : a * b = 0) :
    drazinInverse (a + b) =
      (∑ i ∈ Finset.range (drazinIndex b),
        b ^ i * drazinSpectralIdempotent b * drazinInverse a ^ (i + 1)) +
      ∑ i ∈ Finset.range (drazinIndex a),
        drazinInverse b ^ (i + 1) * a ^ i * drazinSpectralIdempotent a := by
  have hab_inv := isDrazinInvertible_add_of_mul_eq_zero ha hb hab
  rw [← hab_inv.gDrazinInverse_eq_drazinInverse,
    gDrazinInverse_add_of_mul_eq_zero ha.isGDrazinInvertible_banach
      hb.isGDrazinInvertible_banach hab,
    gDrazinSpectralIdempotent_def, gDrazinSpectralIdempotent_def,
    ha.gDrazinInverse_eq_drazinInverse, hb.gDrazinInverse_eq_drazinInverse,
    ← drazinSpectralIdempotent_def, ← drazinSpectralIdempotent_def]
  congr 1
  · refine tsum_eq_sum fun i hi ↦ ?_
    rw [pow_mul_drazinSpectralIdempotent_eq_zero_of_le hb
      (not_lt.mp (by simpa [Finset.mem_range] using hi)), zero_mul]
  · refine tsum_eq_sum fun i hi ↦ ?_
    rw [mul_assoc (drazinInverse b ^ (i + 1)), pow_mul_drazinSpectralIdempotent_eq_zero_of_le ha
      (not_lt.mp (by simpa [Finset.mem_range] using hi)), mul_zero]

omit [NormedAlgebra ℂ A] in
/-- **Upper-triangular Peirce corner equivalence** for generalized Drazin invertibility: if
$p = p^2$, $p x (1 - p) = 0$, and $(1 - p) x (1 - p) \in A^d$, then
$x \in A^d \iff p x p \in A^d$. -/
theorem isGDrazinInvertible_corner_iff_of_mul_one_sub_eq_zero {p x : A}
    (hp : IsIdempotentElem p) (hpxq : p * x * (1 - p) = 0)
    (hx22 : IsGDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsGDrazinInvertible x ↔ IsGDrazinInvertible (p * x * p) :=
  ⟨fun hx ↦ hx.corner_of_mul_one_sub_eq_zero hp hpxq hx22,
    fun hx11 ↦ isGDrazinInvertible_of_idempotent_mul_one_sub_eq_zero hp hpxq hx11 hx22⟩

omit [NormedAlgebra ℂ A] in
/-- **Lower-triangular Peirce corner equivalence** for generalized Drazin invertibility: if
$p = p^2$, $(1 - p) x p = 0$, and $p x p \in A^d$, then
$x \in A^d \iff (1 - p) x (1 - p) \in A^d$. -/
theorem isGDrazinInvertible_corner_iff_of_one_sub_mul_eq_zero {p x : A}
    (hp : IsIdempotentElem p) (hqxp : (1 - p) * x * p = 0)
    (hx11 : IsGDrazinInvertible (p * x * p)) :
    IsGDrazinInvertible x ↔ IsGDrazinInvertible ((1 - p) * x * (1 - p)) :=
  ⟨fun hx ↦ hx.corner_of_one_sub_mul_eq_zero hp hqxp hx11,
    fun hx22 ↦ isGDrazinInvertible_of_idempotent_one_sub_mul_eq_zero hp hqxp hx11 hx22⟩

/-- **Upper-triangular Peirce corner equivalence** (Koliha–Cvetković-Ilić–Deng 2012)
for algebraic Drazin invertibility: if $p = p^2$, $p x (1 - p) = 0$, and
$(1 - p) x (1 - p) \in A^D$, then $x \in A^D \iff p x p \in A^D$. -/
theorem isDrazinInvertible_corner_iff_of_mul_one_sub_eq_zero {p x : A}
    (hp : IsIdempotentElem p) (hpxq : p * x * (1 - p) = 0)
    (hx22 : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsDrazinInvertible x ↔ IsDrazinInvertible (p * x * p) := by
  let q := 1 - p; let x11 := p * x * p; let x22 := q * x * q
  have hq : IsIdempotentElem q := hp.one_sub
  have hpq : p * q = 0 := hp.mul_one_sub_self
  have hqp : q * p = 0 := hp.one_sub_mul_self
  have hp_add_q : p + q = 1 := add_sub_cancel p 1
  constructor
  · intro hx
    obtain ⟨C, _, hevx⟩ := eventually_norm_resolvent_le_of_isDrazinInvertible hx
    have hevx22 := (isGDrazinInvertible_iff_eventually_mem_resolventSet x22).mp
      hx22.isGDrazinInvertible_banach
    let k := max (drazinIndex x) 1
    refine isDrazinInvertible_of_eventually_norm_resolvent_le
      (k := k) (C := ‖p‖ * C * ‖p‖ + ‖q‖) ?_
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevx hevx22 ⊢
    obtain ⟨r₁, hr₁, hball₁⟩ := hevx
    obtain ⟨r₂, hr₂, hball₂⟩ := hevx22
    refine ⟨min 1 (min r₁ r₂), lt_min zero_lt_one (lt_min hr₁ hr₂), fun {z} hz h0 ↦ ?_⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_zero_right] using hz.le.trans (min_le_left _ _)
    obtain ⟨hres_x, hle_x⟩ :=
      hball₁ (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))) h0
    have hres_x22 := hball₂ (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _))) h0
    let u := resolvent x z; let v := resolvent x22 z; let a := algebraMap ℂ A z - x
    have hua : a * u = 1 ∧ u * a = 1 := ⟨mul_resolvent_eq_one hres_x, resolvent_mul_eq_one hres_x⟩
    have hpaq : p * a * q = 0 := by
      calc p * a * q = p * (z • (1 : A)) * q - p * x * q := by
            dsimp [a]; rw [Algebra.algebraMap_eq_smul_one, mul_sub p (z • 1) x, sub_mul _ _ q]
        _ = z • (p * q) - 0 := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hpxq]
        _ = 0 := by rw [hpq, smul_zero, sub_zero]
    have hqaqv : (q * a * q) * v = q := by
      have heq : q * a * q = q * (algebraMap ℂ A z - x22) := by
        calc q * a * q = q * (z • (1 : A)) * q - q * x * q := by
              dsimp [a]; rw [Algebra.algebraMap_eq_smul_one, mul_sub q (z • 1) x, sub_mul _ _ q]
          _ = q * (z • (1 : A) - x22) := by
              dsimp [x22]
              rw [mul_sub q (z • 1) (q * x * q), ← mul_assoc q (q * x) q, ← mul_assoc q q x,
                hq.eq, mul_smul_comm, mul_one, smul_mul_assoc, hq.eq]
          _ = q * (algebraMap ℂ A z - x22) := by rw [Algebra.algebraMap_eq_smul_one]
      rw [heq, mul_assoc, mul_resolvent_eq_one hres_x22, mul_one]
    have hpuq : p * u * q = 0 := by
      have h0_eq : p * u * (p + q) * a * q = 0 := by
        rw [hp_add_q, mul_one, mul_assoc p u a, hua.2, mul_one, hpq]
      have hsplit : (p * u * q) * (q * a * q) = 0 := by
        calc (p * u * q) * (q * a * q)
            = p * u * q * a * q := by
              rw [← mul_assoc (p * u * q) (q * a) q, ← mul_assoc (p * u * q) q a,
                mul_assoc (p * u) q q, hq.eq]
          _ = (p * u) * (p * a * q) + p * u * q * a * q := by rw [hpaq, mul_zero, zero_add]
          _ = p * u * (p + q) * a * q := by noncomm_ring
          _ = 0 := h0_eq
      calc p * u * q = (p * u * q) * q := by rw [mul_assoc (p * u) q q, hq.eq]
        _ = (p * u * q) * ((q * a * q) * v) := by nth_rw 2 [← hqaqv]
        _ = ((p * u * q) * (q * a * q)) * v := by simp only [mul_assoc]
        _ = 0 := by rw [hsplit, zero_mul]
    have hpap_l : (algebraMap ℂ A z - x11) * p = p * a * p := by
      dsimp [a, x11]
      rw [Algebra.algebraMap_eq_smul_one, sub_mul _ _ p, smul_mul_assoc, one_mul,
        mul_assoc (p * x) p p, hp.eq]
      symm
      rw [mul_sub p (z • 1) x, sub_mul _ _ p, mul_smul_comm, mul_one, smul_mul_assoc, hp.eq]
    have hpap_r : p * (algebraMap ℂ A z - x11) = p * a * p := by
      dsimp [a, x11]
      rw [Algebra.algebraMap_eq_smul_one, mul_sub p (z • 1) (p * x * p), mul_smul_comm, mul_one,
        ← mul_assoc p (p * x) p, ← mul_assoc p p x, hp.eq]
      symm
      rw [mul_sub p (z • 1) x, sub_mul _ _ p, mul_smul_comm, mul_one, smul_mul_assoc, hp.eq]
    have hx11_q : x11 * q = 0 := by dsimp [x11]; rw [mul_assoc, hpq, mul_zero]
    have hq_x11 : q * x11 = 0 := by
      dsimp [x11]; rw [← mul_assoc q (p * x) p, ← mul_assoc q p x, hqp, zero_mul, zero_mul]
    let w := p * u * p + z⁻¹ • q
    have hinv_r : (algebraMap ℂ A z - x11) * w = 1 := by
      have h1 : (algebraMap ℂ A z - x11) * (p * u * p) = p := by
        calc (algebraMap ℂ A z - x11) * (p * u * p)
            = ((algebraMap ℂ A z - x11) * p) * u * p := by simp only [mul_assoc]
          _ = (p * a * p) * u * p + (p * a * q) * u * p := by
              rw [hpap_l, hpaq, zero_mul, zero_mul, add_zero]
          _ = (p * a * (p + q)) * u * p := by noncomm_ring
          _ = p * (a * u) * p := by rw [hp_add_q, mul_one]; simp only [mul_assoc]
          _ = p := by rw [hua.1, mul_one, hp.eq]
      have h2 : (algebraMap ℂ A z - x11) * (z⁻¹ • q) = q := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, sub_mul _ _ q, smul_mul_assoc, one_mul,
          hx11_q, sub_zero, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [mul_add, h1, h2, hp_add_q]
    have hinv_l : w * (algebraMap ℂ A z - x11) = 1 := by
      have h1 : (p * u * p) * (algebraMap ℂ A z - x11) = p := by
        calc (p * u * p) * (algebraMap ℂ A z - x11)
            = p * u * (p * (algebraMap ℂ A z - x11)) := by simp only [mul_assoc]
          _ = p * u * ((p + q) * a * p) := by
              rw [hpap_r]
              calc p * u * (p * a * p)
                  = p * u * (p * a * p) + (p * u * q) * (a * p) := by
                    rw [hpuq, zero_mul, add_zero]
                _ = p * u * ((p + q) * a * p) := by noncomm_ring
          _ = p * (u * a) * p := by rw [hp_add_q, one_mul]; simp only [mul_assoc]
          _ = p := by rw [hua.2, mul_one, hp.eq]
      have h2 : (z⁻¹ • q) * (algebraMap ℂ A z - x11) = q := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_sub q (z • 1) x11, mul_smul_comm,
          mul_one, hq_x11, sub_zero, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [add_mul, h1, h2, hp_add_q]
    obtain ⟨hres11, hw_eq⟩ := resolvent_eq_of_inverses hinv_r hinv_l
    refine ⟨hres11, ?_⟩
    rw [hw_eq]
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hpow_d : ‖z‖ ^ drazinIndex x ≥ ‖z‖ ^ k :=
      pow_le_pow_of_le_one hzn_pos.le hz1 (le_max_left _ _)
    have hpow_1 : ‖z‖ ≥ ‖z‖ ^ k := by
      simpa using pow_le_pow_of_le_one hzn_pos.le hz1 (le_max_right (drazinIndex x) 1)
    have h1 : ‖p * u * p‖ ≤ (‖p‖ * C * ‖p‖) / ‖z‖ ^ k := by
      calc ‖p * u * p‖ ≤ ‖p‖ * ‖u‖ * ‖p‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg p))
        _ ≤ ‖p‖ * (C / ‖z‖ ^ drazinIndex x) * ‖p‖ := by gcongr
        _ = (‖p‖ * C * ‖p‖) / ‖z‖ ^ drazinIndex x := by ring
        _ ≤ (‖p‖ * C * ‖p‖) / ‖z‖ ^ k :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hzn_pos _) hpow_d
    have h2 : ‖z⁻¹ • q‖ ≤ ‖q‖ / ‖z‖ ^ k := by
      rw [norm_smul, norm_inv, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (norm_nonneg q) (pow_pos hzn_pos _) hpow_1
    calc ‖w‖ ≤ ‖p * u * p‖ + ‖z⁻¹ • q‖ := norm_add_le _ _
      _ ≤ (‖p‖ * C * ‖p‖ + ‖q‖) / ‖z‖ ^ k := by
          rw [add_div]; exact add_le_add h1 h2
  · intro hx11
    have hxp_inv : IsDrazinInvertible (x * p) := by
      have heq1 : (x * p) * p = x * p := by rw [mul_assoc, hp.eq]
      rw [← heq1, PaperLib.isDrazinInvertible_mul_comm, ← mul_assoc]
      exact hx11
    have horth : (x * p) * (q * x * q) = 0 := by
      calc (x * p) * (q * x * q) = x * (p * q) * (x * q) := by simp only [mul_assoc]
        _ = 0 := by rw [hpq]; simp only [mul_zero, zero_mul]
    have hsum : x * p + q * x * q = x := by
      calc x * p + q * x * q = (p + q) * x * p + q * x * q := by rw [hp_add_q, one_mul]
        _ = p * x * p + q * x * p + (p * x * q + q * x * q) := by
            dsimp [q] at hpxq ⊢; rw [hpxq, zero_add]; noncomm_ring
        _ = (p + q) * x * (p + q) := by noncomm_ring
        _ = x := by rw [hp_add_q, one_mul, mul_one]
    rw [← hsum]
    exact isDrazinInvertible_add_of_mul_eq_zero hxp_inv hx22 horth

/-- **Lower-triangular Peirce corner equivalence** (Koliha–Cvetković-Ilić–Deng 2012)
for algebraic Drazin invertibility: if $p = p^2$, $(1 - p) x p = 0$, and $p x p \in A^D$, then
$x \in A^D \iff (1 - p) x (1 - p) \in A^D$. -/
theorem isDrazinInvertible_corner_iff_of_one_sub_mul_eq_zero {p x : A}
    (hp : IsIdempotentElem p) (hqxp : (1 - p) * x * p = 0)
    (hx11 : IsDrazinInvertible (p * x * p)) :
    IsDrazinInvertible x ↔ IsDrazinInvertible ((1 - p) * x * (1 - p)) := by
  have h1p : IsIdempotentElem (1 - p) := hp.one_sub
  have hqxp' : (1 - p) * x * (1 - (1 - p)) = 0 := by rwa [sub_sub_cancel]
  have hx11' : IsDrazinInvertible ((1 - (1 - p)) * x * (1 - (1 - p))) := by rwa [sub_sub_cancel]
  exact isDrazinInvertible_corner_iff_of_mul_one_sub_eq_zero h1p hqxp' hx11'

end BlockDrazin

end GeneralizedDrazin
