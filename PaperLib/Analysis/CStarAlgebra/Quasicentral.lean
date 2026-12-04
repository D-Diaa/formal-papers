module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/-!
# Quasicentral Approximate Units and Arveson's Theorem 6

This module develops the quotient-lifting and quasicentral approximate-unit toolkit built on closed
two-sided ideals in complex $C^*$-algebras:

1. **Norm-preserving quotient lifting** (`TwoSidedIdeal.Quotient.exists_lift_norm_eq`,
   `TwoSidedIdeal.Quotient.exists_lift_norm_le`,
   `TwoSidedIdeal.Quotient.exists_nonneg_le_one_lift`): arbitrary elements of a unital
   $C^*$-quotient $B / I$ lift with exact norm preservation, and positive contractions lift to
   positive contractions.
2. **Jordan decomposition and quasicentral approximate units** (Arveson 1977):
   `CStarAlgebra.exists_positive_sub_of_hermitian` decomposes bounded Hermitian linear functionals
   as differences of positive functionals via Hahn–Banach;
   `TwoSidedIdeal.exists_quasicentral_approxUnit` constructs positive contractions $e \in I$ that
   simultaneously act as an approximate unit on finite subsets of $I$ and almost commute — together
   with $e^{1/2}$ and $(1 - e)^{1/2}$ — with finite subsets of $B$.
3. **Arveson's Theorem 6** (`Submodule.exists_ucp_lift_of_pointNorm_limit`): the set of liftable
   unital completely positive maps from a separable operator system $S \le A$ into $B / I$ is closed
   in the point-norm topology.

## Main declarations

- `TwoSidedIdeal.Quotient.exists_lift_norm_eq`, `TwoSidedIdeal.Quotient.exists_lift_norm_le`,
  `TwoSidedIdeal.Quotient.exists_nonneg_le_one_lift`
- `CStarAlgebra.exists_positive_sub_of_hermitian`, `TwoSidedIdeal.exists_quasicentral_approxUnit`
- `Submodule.exists_ucp_lift_of_pointNorm_limit`

## Source correspondence

- Arveson (1977), *Notes on extensions of $C^*$-algebras*, Duke Math. J. 44(2), 329–355
  (Theorem 1 and Theorem 6).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace Polynomial

/-! ### Section 1: Norm-Preserving General & Contraction Quotient Lifting -/

namespace TwoSidedIdeal.Quotient

section NormPreservingLift

variable {B : Type*} [CStarAlgebra B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]

private lemma mkUnitalStarAlgHom_cfc_eq_algebraMap {f : ℝ → ℝ} (hf : Continuous f) {a : B}
    (ha : IsSelfAdjoint a) {c : ℝ}
    (hspec : ∀ t ∈ quasispectrum ℝ (mkUnitalStarAlgHom I a), f t = c) :
    mkUnitalStarAlgHom I (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
  let π := mkUnitalStarAlgHom I
  let πₙ := mkStarAlgHom I
  have hπₙ_cont : Continuous πₙ := coe_mkStarAlgHom I ▸ continuous_mk I
  have hπ_eq_a : πₙ a = π a := by rw [mkStarAlgHom_apply, mkUnitalStarAlgHom_apply]
  have hf0 : f 0 = c := hspec 0 (quasispectrum.zero_mem ℝ (π a))
  let g : ℝ → ℝ := fun t ↦ f t - c
  have hg_cont : Continuous g := hf.sub continuous_const
  have hg0 : g 0 = 0 := sub_eq_zero.mpr hf0
  have hdecomp : cfc f a = algebraMap ℝ B c + cfcₙ g a := by
    rw [cfcₙ_eq_cfc, cfc_sub f (fun _ ↦ c) a hf.continuousOn continuous_const.continuousOn,
      cfc_const (R := ℝ) c a]
    abel
  have hπg : πₙ (cfcₙ g a) = 0 := by
    have : IsScalarTower ℝ ℂ (B ⧸ I) :=
      inferInstanceAs <| IsScalarTower ℝ ℂ (B ⧸ I.asIdeal)
    have : NonUnitalContinuousFunctionalCalculus ℝ (B ⧸ I) IsSelfAdjoint :=
      QuasispectrumRestricts.cfc (q := IsStarNormal) (p := IsSelfAdjoint) Complex.reCLM
        Complex.isometry_ofReal.isClosedEmbedding (.zero _)
        (fun _ ↦ isSelfAdjoint_iff_isStarNormal_and_quasispectrumRestricts)
    have hπa_sa : IsSelfAdjoint (πₙ a) := ha.map πₙ
    rw [πₙ.map_cfcₙ g a hg_cont.continuousOn hg0 hπₙ_cont ha hπa_sa]
    rw [← cfcₙ_const_zero ℝ (πₙ a)]
    refine cfcₙ_congr fun t ht ↦ ?_
    rw [hπ_eq_a] at ht
    exact sub_eq_zero.mpr (hspec t ht)
  have hπ_alg : π (algebraMap ℝ B c) = algebraMap ℂ (B ⧸ I) (c : ℂ) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ B]
    exact π.commutes (c : ℂ)
  have hπ_eq : π (cfc f a) = algebraMap ℂ (B ⧸ I) (c : ℂ) + πₙ (cfcₙ g a) := by
    rw [hdecomp, map_add, hπ_alg, mkUnitalStarAlgHom_apply, mkStarAlgHom_apply]
  rw [hπ_eq, hπg, add_zero]

/-- Norm-preserving general quotient lifting: every element `q : B ⧸ I` of a unital $C^*$-quotient
lifts to `b : B` with `mkUnitalStarAlgHom I b = q` and `‖b‖ = ‖q‖`. -/
theorem exists_lift_norm_eq (q : B ⧸ I) :
    ∃ b : B, mkUnitalStarAlgHom I b = q ∧ ‖b‖ = ‖q‖ := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let π := mkUnitalStarAlgHom I
  set r : ℝ := ‖q‖
  rcases (norm_nonneg q).eq_or_lt with hr0 | hr
  · refine ⟨0, ?_, by rw [norm_zero, hr0]⟩
    rw [map_zero, norm_eq_zero.mp hr0.symm]
  · obtain ⟨x₀, hx₀⟩ := mkUnitalStarAlgHom_surjective I q
    let f : ℝ → ℝ := fun t ↦ r / Real.sqrt (max (r ^ 2) t)
    have hden_pos (t : ℝ) : 0 < Real.sqrt (max (r ^ 2) t) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hr) (le_max_left _ _))
    have hf_cont : Continuous f :=
      continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_id))
        fun t ↦ (hden_pos t).ne'
    let a : B := star x₀ * x₀
    have ha_nn : 0 ≤ a := star_mul_self_nonneg x₀
    have ha_sa : IsSelfAdjoint a := ha_nn.isSelfAdjoint
    let c : B := cfc f a
    have hc_sa : IsSelfAdjoint c := cfc_predicate f a
    let b : B := x₀ * c
    have hπa : π a = star q * q := by
      dsimp only [a, π]
      rw [map_mul, map_star, hx₀]
    have hπc : π c = 1 := by
      have hspec : ∀ t ∈ quasispectrum ℝ (π a), f t = 1 := fun t ht ↦ by
        rw [hπa] at ht
        have ht_le : t ≤ r ^ 2 := by
          have hn : ‖t‖ ≤ ‖star q * q‖ := quasispectrum.norm_le_norm_of_mem ht
          rw [Real.norm_eq_abs, CStarRing.norm_star_mul_self, ← sq] at hn
          exact (le_abs_self t).trans hn
        dsimp only [f]
        rw [max_eq_left ht_le, Real.sqrt_sq hr.le, div_self hr.ne']
      have h := mkUnitalStarAlgHom_cfc_eq_algebraMap I hf_cont ha_sa hspec
      exact h.trans (by rw [Complex.ofReal_one, map_one])
    have hπb : π b = q := by
      rw [show b = x₀ * c from rfl, map_mul, show π x₀ = q from hx₀, hπc, mul_one]
    have hstarb : star b * b = cfc (fun t : ℝ ↦ f t * t * f t) a := by
      have h1 : star b * b = c * a * c := by
        simp only [b, a, star_mul, hc_sa.star_eq, mul_assoc]
      rw [h1, show c = cfc f a from rfl]
      have hca : cfc f a * a = cfc (fun t : ℝ ↦ f t * t) a := by
        conv_lhs => arg 2; rw [← cfc_id' ℝ a ha_sa]
        exact (cfc_mul f id a hf_cont.continuousOn continuous_id.continuousOn).symm
      rw [hca]
      exact (cfc_mul (fun t : ℝ ↦ f t * t) f a
        (hf_cont.mul continuous_id).continuousOn hf_cont.continuousOn).symm
    have hnorm_sq : ‖b‖ ^ 2 ≤ r ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstarb]
      refine norm_cfc_le (sq_nonneg r) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
      have hm_pos : 0 < max (r ^ 2) t := lt_of_lt_of_le (sq_pos_of_pos hr) (le_max_left _ _)
      have hval : f t * t * f t = t * r ^ 2 / max (r ^ 2) t := by
        dsimp only [f]
        have hsq : Real.sqrt (max (r ^ 2) t) ^ 2 = max (r ^ 2) t := Real.sq_sqrt hm_pos.le
        field_simp [(hden_pos t).ne', hm_pos.ne']
        rw [hsq]
        ring
      rw [Real.norm_eq_abs, hval, abs_of_nonneg (by positivity), div_le_iff₀ hm_pos,
        mul_comm (r ^ 2)]
      exact mul_le_mul_of_nonneg_right (le_max_right (r ^ 2) t) (sq_nonneg r)
    have hble : ‖b‖ ≤ r := by nlinarith [norm_nonneg b, hr.le]
    have hrle : r ≤ ‖b‖ := by
      calc r = ‖π b‖ := by rw [hπb]
        _ ≤ ‖b‖ := by rw [mkUnitalStarAlgHom_apply]; exact norm_mk_le I b
    exact ⟨b, hπb, le_antisymm hble hrle⟩

/-- Norm-bounded general quotient lifting: if `‖q‖ ≤ r` in a unital $C^*$-quotient `B ⧸ I`, then
`q` lifts to `b : B` with `mkUnitalStarAlgHom I b = q` and `‖b‖ ≤ r`. -/
theorem exists_lift_norm_le {q : B ⧸ I} {r : ℝ} (hr : ‖q‖ ≤ r) :
    ∃ b : B, mkUnitalStarAlgHom I b = q ∧ ‖b‖ ≤ r := by
  obtain ⟨b, hb, hnorm⟩ := exists_lift_norm_eq I q
  exact ⟨b, hb, hnorm.le.trans hr⟩

/-- Contractive positive quotient lifting: every positive contraction `0 ≤ q ≤ 1` in `B ⧸ I` lifts
to a positive contraction `0 ≤ b ≤ 1` in `B` with `mkUnitalStarAlgHom I b = q`. -/
theorem exists_nonneg_le_one_lift [PartialOrder B] [StarOrderedRing B]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)] {q : B ⧸ I}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ b : B, 0 ≤ b ∧ b ≤ 1 ∧ mkUnitalStarAlgHom I b = q := by
  by_cases hnt : Nontrivial (B ⧸ I)
  · obtain ⟨b, hb0, hπb, hnorm⟩ := exists_nonneg_lift_norm_eq I hq0
    have hq_norm : ‖q‖ ≤ 1 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg hq1 hq0).trans norm_one.le
    have hb1 : b ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg b hb0).mp (hnorm.trans_le hq_norm)
    exact ⟨b, hb0, hb1, by rwa [mkUnitalStarAlgHom_apply, ← mkStarAlgHom_apply]⟩
  · have : Subsingleton (B ⧸ I) := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨0, le_rfl, zero_le_one, Subsingleton.elim _ _⟩

end NormPreservingLift

end TwoSidedIdeal.Quotient

/-! ### Section 2: Jordan Decomposition & Quasicentral Approximate Units -/

namespace CStarAlgebra

section JordanDecomposition

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma norm_posPart_le_of_le_algebraMap {u : B} (hu : IsSelfAdjoint u) {c : ℝ} (hc : 0 ≤ c)
    (hle : u ≤ algebraMap ℝ B c) : ‖u⁺‖ ≤ c := by
  have hspec : ∀ t ∈ spectrum ℝ u, t ≤ c :=
    (le_algebraMap_iff_spectrum_le (a := u) (r := c)).mp hle
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  refine norm_cfc_le hc fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg t)]
  exact max_le (hspec t ht) hc

private lemma le_algebraMap_norm_posPart {u : B} (hu : IsSelfAdjoint u) :
    u ≤ algebraMap ℝ B ‖u⁺‖ := by
  have h1 : u ≤ u⁺ := by
    conv_lhs => rw [← CFC.posPart_sub_negPart u hu]
    exact sub_le_self u⁺ (CFC.negPart_nonneg u)
  exact h1.trans (CFC.posPart_nonneg u).isSelfAdjoint.le_algebraMap_norm_self

private lemma norm_posPart_add_le {u v : B} (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v) :
    ‖(u + v)⁺‖ ≤ ‖u⁺‖ + ‖v⁺‖ := by
  refine norm_posPart_le_of_le_algebraMap (hu.add hv) (by positivity) ?_
  rw [map_add]
  exact add_le_add (le_algebraMap_norm_posPart hu) (le_algebraMap_norm_posPart hv)

omit [PartialOrder B] [StarOrderedRing B] in
private lemma norm_posPart_smul_of_pos {u : B} (hu : IsSelfAdjoint u) {c : ℝ} (hc : 0 < c) :
    ‖(c • u)⁺‖ = c * ‖u⁺‖ := by
  have hsmul : (c • u)⁺ = c • u⁺ := by
    rw [CFC.posPart_def, CFC.posPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
    rw [← cfc_comp_smul c (·⁺ : ℝ → ℝ) u continuous_posPart.continuousOn hu]
    rw [← cfc_smul (R := ℝ) c (·⁺ : ℝ → ℝ) u continuous_posPart.continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    change max (c * t) 0 = c * max t 0
    rw [mul_max_of_nonneg t 0 hc.le, mul_zero]
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc.le]

omit [PartialOrder B] [StarOrderedRing B] in
private lemma norm_posPart_neg_eq_norm_negPart {u : B} (hu : IsSelfAdjoint u) :
    ‖(-u)⁺‖ = ‖u⁻‖ := by
  have h : (-u)⁺ = u⁻ := by
    rw [CFC.posPart_def, CFC.negPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
    have hneg : (-u) = (-1 : ℝ) • u := by rw [neg_one_smul]
    rw [hneg, ← cfc_comp_smul (-1 : ℝ) (·⁺ : ℝ → ℝ) u continuous_posPart.continuousOn hu]
    refine cfc_congr fun t _ ↦ ?_
    change max ((-1 : ℝ) * t) 0 = max (-t) 0
    rw [neg_one_mul]
  rw [h]

private lemma posPart_neg_eq_zero_of_nonneg {u : B} (hu : 0 ≤ u) : (-u)⁺ = 0 := by
  have h : ‖(-u)⁺‖ = 0 := by
    rw [norm_posPart_neg_eq_norm_negPart hu.isSelfAdjoint]
    have h0 : u⁻ = 0 := by
      rw [CFC.negPart_def, cfcₙ_eq_cfc, ← cfc_const_zero ℝ u]
      refine cfc_congr fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hu ht
      change max (-t) 0 = 0
      exact max_eq_right (neg_nonpos.mpr ht0)
    rw [h0, norm_zero]
  exact norm_eq_zero.mp h

private def extendRealSelfAdjoint (g : selfAdjoint B →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ u : selfAdjoint B, |g u| ≤ C * ‖(u : B)‖) : B →L[ℂ] ℂ :=
  let L : B →ₗ[ℂ] ℂ :=
    { toFun x := (g (realPart x) : ℂ) + Complex.I * (g (imaginaryPart x) : ℂ)
      map_add' x y := by
        simp only [map_add, Complex.ofReal_add]
        ring
      map_smul' c x := by
        have hI : ∀ z : B,
            (g (realPart (Complex.I • z)) : ℂ) +
                Complex.I * (g (imaginaryPart (Complex.I • z)) : ℂ) =
              Complex.I * ((g (realPart z) : ℂ) + Complex.I * (g (imaginaryPart z) : ℂ)) :=
          fun z ↦ by
            have hr : realPart (Complex.I • z) = -imaginaryPart z := by
              ext; simp [imaginaryPart_apply_coe, smul_sub]
            have hi : imaginaryPart (Complex.I • z) = realPart z := by
              ext; simp [realPart_apply_coe, smul_add]
            rw [hr, hi, map_neg, Complex.ofReal_neg]
            ring_nf
            rw [Complex.I_sq]
            ring
        have hR : ∀ (r : ℝ) (z : B),
            (g (realPart ((r : ℂ) • z)) : ℂ) +
                Complex.I * (g (imaginaryPart ((r : ℂ) • z)) : ℂ) =
              (r : ℂ) * ((g (realPart z) : ℂ) + Complex.I * (g (imaginaryPart z) : ℂ)) :=
          fun r z ↦ by
            have hr : realPart ((r : ℂ) • z) = r • realPart z := by
              rw [Complex.coe_smul, map_smul]
            have hi : imaginaryPart ((r : ℂ) • z) = r • imaginaryPart z := by
              rw [Complex.coe_smul, map_smul]
            rw [hr, hi, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
              Complex.ofReal_mul]
            ring
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        conv_lhs => rw [hc, add_smul, mul_smul]
        rw [map_add, map_add, map_add, map_add, Complex.ofReal_add, Complex.ofReal_add,
          mul_add, add_add_add_comm, hR c.re x, hR c.im (Complex.I • x), hI x]
        simp only [RingHom.id_apply, smul_eq_mul]
        conv_rhs => rw [hc]
        ring }
  L.mkContinuous (2 * C) fun x ↦ by
    change ‖(g (realPart x) : ℂ) + Complex.I * (g (imaginaryPart x) : ℂ)‖ ≤ 2 * C * ‖x‖
    have h1 : ‖(g (realPart x) : ℂ)‖ ≤ C * ‖x‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hg (realPart x)).trans (mul_le_mul_of_nonneg_left (realPart.norm_le x) hC)
    have h2 : ‖Complex.I * (g (imaginaryPart x) : ℂ)‖ ≤ C * ‖x‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (hg (imaginaryPart x)).trans (mul_le_mul_of_nonneg_left (imaginaryPart.norm_le x) hC)
    calc ‖(g (realPart x) : ℂ) + Complex.I * (g (imaginaryPart x) : ℂ)‖
        ≤ ‖(g (realPart x) : ℂ)‖ + ‖Complex.I * (g (imaginaryPart x) : ℂ)‖ := norm_add_le _ _
      _ ≤ C * ‖x‖ + C * ‖x‖ := add_le_add h1 h2
      _ = 2 * C * ‖x‖ := by ring

/-- **Jordan decomposition for bounded Hermitian functionals.** Every continuous `ℂ`-linear
functional `f : B →L[ℂ] ℂ` on a unital complex $C^*$-algebra `B` satisfying
`∀ x, f (star x) = star (f x)` decomposes as `f = φ₁ - φ₂` with `φ₁, φ₂ : B →L[ℂ] ℂ` positive. -/
theorem exists_positive_sub_of_hermitian (f : B →L[ℂ] ℂ)
    (hf : ∀ x : B, f (star x) = star (f x)) :
    ∃ φ₁ φ₂ : B →L[ℂ] ℂ,
      (∀ a : B, 0 ≤ a → 0 ≤ φ₁ a) ∧ (∀ a : B, 0 ≤ a → 0 ≤ φ₂ a) ∧ f = φ₁ - φ₂ := by
  let P : selfAdjoint B × selfAdjoint B → ℝ :=
    fun p ↦ ‖f‖ * (‖(p.1 : B)⁺‖ + ‖(p.2 : B)⁺‖)
  have hP_hom : ∀ (c : ℝ), 0 < c → ∀ p, P (c • p) = c * P p := fun c hc p ↦ by
    dsimp only [P]
    have h1 : ‖((c • p.1 : selfAdjoint B) : B)⁺‖ = c * ‖(p.1 : B)⁺‖ :=
      norm_posPart_smul_of_pos p.1.2 hc
    have h2 : ‖((c • p.2 : selfAdjoint B) : B)⁺‖ = c * ‖(p.2 : B)⁺‖ :=
      norm_posPart_smul_of_pos p.2.2 hc
    rw [Prod.smul_fst, Prod.smul_snd, h1, h2]
    ring
  have hP_add : ∀ p q, P (p + q) ≤ P p + P q := fun p q ↦ by
    dsimp only [P]
    rw [Prod.fst_add, Prod.snd_add]
    have h1 : ‖((p.1 + q.1 : selfAdjoint B) : B)⁺‖ ≤ ‖(p.1 : B)⁺‖ + ‖(q.1 : B)⁺‖ :=
      norm_posPart_add_le p.1.2 q.1.2
    have h2 : ‖((p.2 + q.2 : selfAdjoint B) : B)⁺‖ ≤ ‖(p.2 : B)⁺‖ + ‖(q.2 : B)⁺‖ :=
      norm_posPart_add_le p.2.2 q.2.2
    nlinarith [norm_nonneg f]
  let D : Submodule ℝ (selfAdjoint B × selfAdjoint B) :=
    { carrier := {p | p.1 + p.2 = 0}
      add_mem' := fun {p q} hp hq ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
        rw [add_add_add_comm, hp, hq, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c p hp ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd] at hp ⊢
        rw [← smul_add, hp, smul_zero] }
  let L : (selfAdjoint B × selfAdjoint B) →ₗ.[ℝ] ℝ :=
    { domain := D
      toFun :=
        { toFun p := (f (p.1.1 : B)).re
          map_add' p q := by
            change (f ((p.1.1 : B) + (q.1.1 : B))).re = _
            rw [map_add, Complex.add_re]
          map_smul' c p := by
            change (f (c • (p.1.1 : B))).re = c * (f (p.1.1 : B)).re
            rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul] } }
  have hL_le : ∀ p : L.domain, L p ≤ P p.1 := fun p ↦ by
    have hp2 : (p.1.2 : B) = -(p.1.1 : B) := by
      have hsum : p.1.1 + p.1.2 = 0 := p.2
      exact congrArg Subtype.val (eq_neg_of_add_eq_zero_right hsum)
    have hnorm_le : ‖(p.1.1 : B)‖ ≤ ‖(p.1.1 : B)⁺‖ + ‖(p.1.2 : B)⁺‖ := by
      rw [hp2, norm_posPart_neg_eq_norm_negPart p.1.1.2]
      calc ‖(p.1.1 : B)‖ = ‖(p.1.1 : B)⁺ - (p.1.1 : B)⁻‖ := by
            rw [CFC.posPart_sub_negPart (p.1.1 : B) p.1.1.2]
        _ ≤ ‖(p.1.1 : B)⁺‖ + ‖(p.1.1 : B)⁻‖ := norm_sub_le _ _
    calc (f (p.1.1 : B)).re ≤ ‖f (p.1.1 : B)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖(p.1.1 : B)‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (‖(p.1.1 : B)⁺‖ + ‖(p.1.2 : B)⁺‖) :=
          mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg f)
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear L P hP_hom hP_add hL_le
  let g₁ : selfAdjoint B →ₗ[ℝ] ℝ := g.comp (LinearMap.inl ℝ (selfAdjoint B) (selfAdjoint B))
  let g₂ : selfAdjoint B →ₗ[ℝ] ℝ := g.comp (LinearMap.inr ℝ (selfAdjoint B) (selfAdjoint B))
  have h0_sa : ‖((0 : selfAdjoint B) : B)⁺‖ = 0 := by simp
  have hg₁_pos : ∀ u : selfAdjoint B, 0 ≤ (u : B) → 0 ≤ g₁ u := fun u hu ↦ by
    have hle := hg_le (-u, 0)
    have hneg : ‖((-u : selfAdjoint B) : B)⁺‖ = 0 := by
      change ‖(-(u : B))⁺‖ = 0
      rw [posPart_neg_eq_zero_of_nonneg hu, norm_zero]
    have hgu : -g₁ u ≤ 0 := by
      calc -g₁ u = g (-u, 0) := by
            change -g (u, 0) = g (-u, 0)
            rw [← map_neg]; simp
        _ ≤ P (-u, 0) := hle
        _ = 0 := by dsimp only [P]; rw [hneg, h0_sa, add_zero, mul_zero]
    linarith
  have hg₂_pos : ∀ u : selfAdjoint B, 0 ≤ (u : B) → 0 ≤ g₂ u := fun u hu ↦ by
    have hle := hg_le (0, -u)
    have hneg : ‖((-u : selfAdjoint B) : B)⁺‖ = 0 := by
      change ‖(-(u : B))⁺‖ = 0
      rw [posPart_neg_eq_zero_of_nonneg hu, norm_zero]
    have hgu : -g₂ u ≤ 0 := by
      calc -g₂ u = g (0, -u) := by
            change -g (0, u) = g (0, -u)
            rw [← map_neg]; simp
        _ ≤ P (0, -u) := hle
        _ = 0 := by dsimp only [P]; rw [hneg, h0_sa, zero_add, mul_zero]
    linarith
  have hg₁_bd : ∀ u : selfAdjoint B, |g₁ u| ≤ ‖f‖ * ‖(u : B)‖ := fun u ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle := hg_le (-u, 0)
      have hneg : -g₁ u ≤ ‖f‖ * ‖(u : B)‖ := by
        calc -g₁ u = g (-u, 0) := by change -g (u, 0) = g (-u, 0); rw [← map_neg]; simp
          _ ≤ ‖f‖ * (‖(-(u : B))⁺‖ + ‖((0 : selfAdjoint B) : B)⁺‖) := hle
          _ = ‖f‖ * ‖(u : B)⁻‖ := by rw [h0_sa, add_zero, norm_posPart_neg_eq_norm_negPart u.2]
          _ ≤ ‖f‖ * ‖(u : B)‖ :=
              mul_le_mul_of_nonneg_left (CStarAlgebra.norm_negPart_le (u : B)) (norm_nonneg f)
      linarith
    · calc g₁ u = g (u, 0) := rfl
        _ ≤ ‖f‖ * (‖(u : B)⁺‖ + ‖((0 : selfAdjoint B) : B)⁺‖) := hg_le (u, 0)
        _ = ‖f‖ * ‖(u : B)⁺‖ := by rw [h0_sa, add_zero]
        _ ≤ ‖f‖ * ‖(u : B)‖ :=
            mul_le_mul_of_nonneg_left (CStarAlgebra.norm_posPart_le (u : B)) (norm_nonneg f)
  have hg₂_bd : ∀ u : selfAdjoint B, |g₂ u| ≤ ‖f‖ * ‖(u : B)‖ := fun u ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle := hg_le (0, -u)
      have hneg : -g₂ u ≤ ‖f‖ * ‖(u : B)‖ := by
        calc -g₂ u = g (0, -u) := by change -g (0, u) = g (0, -u); rw [← map_neg]; simp
          _ ≤ ‖f‖ * (‖((0 : selfAdjoint B) : B)⁺‖ + ‖(-(u : B))⁺‖) := hle
          _ = ‖f‖ * ‖(u : B)⁻‖ := by rw [h0_sa, zero_add, norm_posPart_neg_eq_norm_negPart u.2]
          _ ≤ ‖f‖ * ‖(u : B)‖ :=
              mul_le_mul_of_nonneg_left (CStarAlgebra.norm_negPart_le (u : B)) (norm_nonneg f)
      linarith
    · calc g₂ u = g (0, u) := rfl
        _ ≤ ‖f‖ * (‖((0 : selfAdjoint B) : B)⁺‖ + ‖(u : B)⁺‖) := hg_le (0, u)
        _ = ‖f‖ * ‖(u : B)⁺‖ := by rw [h0_sa, zero_add]
        _ ≤ ‖f‖ * ‖(u : B)‖ :=
            mul_le_mul_of_nonneg_left (CStarAlgebra.norm_posPart_le (u : B)) (norm_nonneg f)
  let φ₁ : B →L[ℂ] ℂ := extendRealSelfAdjoint g₁ (norm_nonneg f) hg₁_bd
  let φ₂ : B →L[ℂ] ℂ := extendRealSelfAdjoint g₂ (norm_nonneg f) hg₂_bd
  have hφ_sa (ψ : selfAdjoint B →ₗ[ℝ] ℝ) (hbd : ∀ u : selfAdjoint B, |ψ u| ≤ ‖f‖ * ‖(u : B)‖)
      (u : selfAdjoint B) :
      extendRealSelfAdjoint ψ (norm_nonneg f) hbd (u : B) = (ψ u : ℂ) := by
    change (ψ (realPart (u : B)) : ℂ) + Complex.I * (ψ (imaginaryPart (u : B)) : ℂ) = (ψ u : ℂ)
    have hr : realPart (u : B) = u := Subtype.ext (u.2.coe_realPart)
    have hi : imaginaryPart (u : B) = 0 := by ext; simp
    rw [hr, hi, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  refine ⟨φ₁, φ₂, fun a ha ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · rw [show a = (⟨a, ha.isSelfAdjoint⟩ : selfAdjoint B) from rfl, hφ_sa g₁ hg₁_bd]
    exact Complex.zero_le_real.mpr (hg₁_pos ⟨a, ha.isSelfAdjoint⟩ ha)
  · rw [show a = (⟨a, ha.isSelfAdjoint⟩ : selfAdjoint B) from rfl, hφ_sa g₂ hg₂_bd]
    exact Complex.zero_le_real.mpr (hg₂_pos ⟨a, ha.isSelfAdjoint⟩ ha)
  · ext x
    rw [sub_apply]
    have hdiff_sa : ∀ u : selfAdjoint B, f (u : B) = φ₁ (u : B) - φ₂ (u : B) := fun u ↦ by
      rw [hφ_sa g₁ hg₁_bd u, hφ_sa g₂ hg₂_bd u]
      have hsub : g₁ u - g₂ u = (f (u : B)).re := by
        have h1 : g₁ u - g₂ u = g (u, -u) := by
          change g (u, 0) - g (0, u) = g (u, -u)
          rw [← map_sub]; simp
        rw [h1]
        exact hg_ext ⟨(u, -u), by change u + (-u) = 0; simp⟩
      have him : (f (u : B)).im = 0 := by
        have hconj := hf (u : B)
        rw [u.2.star_eq] at hconj
        exact Complex.conj_eq_iff_im.mp hconj.symm
      rw [← Complex.ofReal_sub, hsub]
      exact Complex.ext rfl him
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
    conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
    simp only [map_add, map_smul, smul_eq_mul, hdiff_sa (realPart x), hdiff_sa (imaginaryPart x)]
    ring

end JordanDecomposition

end CStarAlgebra

namespace TwoSidedIdeal

section QuasicentralApproxUnit

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable (I : TwoSidedIdeal B) [IsClosed (I : Set B)]

private lemma tendsto_gns_approxUnit_commutator (φ : B →ₚ[ℂ] ℂ) (y : B) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ φ ((e : B) * y - y * (e : B)))
      (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 0) := by
  let S := I.toNonUnitalStarSubalgebra
  let l := CStarAlgebra.approximateUnit S
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit S
  let H := φ.GNS
  let π : B →⋆ₐ[ℂ] (H →L[ℂ] H) := φ.gnsStarAlgHom
  let ξ : H := φ.gnsVector
  let K₀ : Submodule ℂ H := Submodule.span ℂ {v : H | ∃ a ∈ I, ∃ w : H, π a w = v}
  let K : Submodule ℂ H := K₀.topologicalClosure
  have hK_closed : IsClosed (K : Set H) := K₀.isClosed_topologicalClosure
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let P : H →L[ℂ] H := K.starProjection
  have hπ_orth : ∀ w ∈ Kᗮ, ∀ a ∈ I, π a w = 0 := fun w hw a ha ↦ by
    apply ext_inner_right ℂ; intro u
    rw [inner_zero_left]
    have h1 : ⟪π a w, u⟫_ℂ = ⟪w, π (star a) u⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
    rw [h1]
    exact (Submodule.mem_orthogonal' K w).mp hw _
      (K₀.le_topologicalClosure (Submodule.subset_span ⟨star a, I.star_mem_of_isClosed ha, u, rfl⟩))
  have hπ_strong_K₀ : ∀ w ∈ K₀, Tendsto (fun e : S ↦ π (e : B) w) l (𝓝 w) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, ha, u, rfl⟩
      let a' : S := ⟨a, I.mem_toNonUnitalStarSubalgebra.mpr ha⟩
      have hmul : Tendsto (fun e : S ↦ (e : B) * a) l (𝓝 a) :=
        isometry_subtype_coe.continuous.tendsto a' |>.comp (hl.tendsto_mul_right a')
      have hπ_cont : Continuous fun b : B ↦ π b u :=
        (ContinuousLinearMap.apply ℂ H u).continuous.comp (map_continuous π)
      have hlim := (hπ_cont.tendsto a).comp hmul
      exact hlim.congr fun e ↦ by simp [map_mul]
    · simp only [map_zero]; exact tendsto_const_nhds
    · intro x y _ _ hx hy
      simpa only [map_add] using hx.add hy
    · intro c x _ hx
      simpa only [map_smul] using hx.const_smul c
  have hπ_strong_K : ∀ w ∈ K, Tendsto (fun e : S ↦ π (e : B) w) l (𝓝 w) := by
    intro w hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨w₀, hw₀, hdist⟩ := Metric.mem_closure_iff.mp hw (ε / 3) (by positivity)
    have hlim₀ := Metric.tendsto_nhds.mp (hπ_strong_K₀ w₀ hw₀) (ε / 3) (by positivity)
    filter_upwards [hl.eventually_norm, hlim₀] with e he₁ hclose
    rw [dist_eq_norm] at hdist hclose ⊢
    have hnorm_e : ‖π (e : B)‖ ≤ 1 :=
      (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom (e : B)).trans he₁
    have hdiff : π (e : B) w - w =
        π (e : B) (w - w₀) + (π (e : B) w₀ - w₀) + (w₀ - w) := by
      simp only [map_sub]; abel
    have hstep1 : ‖π (e : B) (w - w₀)‖ ≤ ‖w - w₀‖ :=
      ((π (e : B)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_e)
    calc ‖π (e : B) w - w‖
        ≤ ‖π (e : B) (w - w₀)‖ + ‖π (e : B) w₀ - w₀‖ + ‖w₀ - w‖ := by
          rw [hdiff]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖w - w₀‖ + ‖π (e : B) w₀ - w₀‖ + ‖w - w₀‖ := by
          rw [norm_sub_rev w₀ w]; linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hπ_strong : ∀ v : H, Tendsto (fun e : S ↦ π (e : B) v) l (𝓝 (P v)) := fun v ↦ by
    have hv_eq : v = P v + (v - P v) := (add_sub_cancel (P v) v).symm
    have hPv : P v ∈ K := Submodule.starProjection_apply_mem K v
    have hQv : v - P v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
    refine (hπ_strong_K (P v) hPv).congr fun e ↦ ?_
    conv_rhs => rw [hv_eq]
    rw [map_add, hπ_orth (v - P v) hQv (e : B) (I.mem_toNonUnitalStarSubalgebra.mp e.2), add_zero]
  have hK_inv : ∀ (z : B) (w : H), w ∈ K → π z w ∈ K := fun z w hw ↦ by
    have hK₀_inv : ∀ w₀ ∈ K₀, π z w₀ ∈ K := fun w₀ hw₀ ↦ by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw₀
      · rintro _ ⟨a, ha, u, rfl⟩
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
        exact K₀.le_topologicalClosure
          (Submodule.subset_span ⟨z * a, I.mul_mem_left z a ha, u, rfl⟩)
      · rw [map_zero]; exact K.zero_mem
      · intro x₁ x₂ _ _ h₁ h₂; rw [map_add]; exact K.add_mem h₁ h₂
      · intro c x _ h; rw [map_smul]; exact K.smul_mem c h
    have hsub : (K₀ : Set H) ⊆ (π z) ⁻¹' (K : Set H) := fun w₀ hw₀ ↦ hK₀_inv w₀ hw₀
    exact closure_minimal hsub (hK_closed.preimage (π z).continuous) hw
  have hP_comm : P (π y ξ) = π y (P ξ) := by
    have h1 : π y (P ξ) ∈ K := hK_inv y (P ξ) (Submodule.starProjection_apply_mem K ξ)
    have h2 : π y (ξ - P ξ) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hadj : ⟪u, π y (ξ - P ξ)⟫_ℂ = ⟪π (star y) u, ξ - P ξ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
      rw [hadj]
      exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal ξ) _
        (hK_inv (star y) u hu)
    have hdecomp : π y ξ = π y (P ξ) + π y (ξ - P ξ) := by rw [← map_add, add_sub_cancel]
    have hP1 : P (π y (P ξ)) = π y (P ξ) := Submodule.starProjection_eq_self_iff.mpr h1
    have hP2 : P (π y (ξ - P ξ)) = 0 := by
      rw [show P (π y (ξ - P ξ)) = (K.orthogonalProjectionOnto (π y (ξ - P ξ)) : H) from
        Submodule.starProjection_apply K _,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h2, Submodule.coe_zero]
    rw [hdecomp, map_add, hP1, hP2, add_zero]
  have hφ_eq (b : B) : φ b = ⟪ξ, π b ξ⟫_ℂ := by
    have hb : π b ξ = (φ.toPreGNS b : φ.GNS) := φ.gnsNonUnitalStarAlgHom_apply_gnsVector b
    rw [hb, φ.inner_gnsVector_coe b]
  have hlim1 : Tendsto (fun e : S ↦ ⟪ξ, π (e : B) (π y ξ)⟫_ℂ) l (𝓝 ⟪ξ, P (π y ξ)⟫_ℂ) :=
    (continuous_const.inner continuous_id).tendsto (P (π y ξ)) |>.comp (hπ_strong (π y ξ))
  have hlim2 : Tendsto (fun e : S ↦ ⟪ξ, π y (π (e : B) ξ)⟫_ℂ) l (𝓝 ⟪ξ, π y (P ξ)⟫_ℂ) :=
    (continuous_const.inner (π y).continuous).tendsto (P ξ) |>.comp (hπ_strong ξ)
  have hsub := hlim1.sub hlim2
  rw [hP_comm, sub_self] at hsub
  refine hsub.congr fun e ↦ ?_
  rw [map_sub, hφ_eq, hφ_eq, map_mul, map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private lemma tendsto_clm_approxUnit_commutator (f : B →L[ℂ] ℂ) (y : B) :
    Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ f ((e : B) * y - y * (e : B)))
      (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 0) := by
  let fstar : B →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun x := star (f (star x))
        map_add' x z := by rw [star_add, map_add, star_add]
        map_smul' c x := by
          simp only [star_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply] }
      ‖f‖ fun x ↦ by
        change ‖star (f (star x))‖ ≤ ‖f‖ * ‖x‖
        rw [norm_star, ← norm_star x]
        exact f.le_opNorm (star x)
  let f₁ : B →L[ℂ] ℂ := (2⁻¹ : ℂ) • (f + fstar)
  let f₂ : B →L[ℂ] ℂ := (-(2⁻¹ : ℂ) * Complex.I) • (f - fstar)
  have hf₁_herm : ∀ x : B, f₁ (star x) = star (f₁ x) := fun x ↦ by
    change (2⁻¹ : ℂ) * (f (star x) + star (f (star (star x)))) =
      star ((2⁻¹ : ℂ) * (f x + star (f (star x))))
    rw [star_star, star_mul', star_add, star_star, show star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) by simp]
    ring
  have hf₂_herm : ∀ x : B, f₂ (star x) = star (f₂ x) := fun x ↦ by
    change (-(2⁻¹ : ℂ) * Complex.I) * (f (star x) - star (f (star (star x)))) =
      star ((-(2⁻¹ : ℂ) * Complex.I) * (f x - star (f (star x))))
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) * Complex.I := by
      simp [Complex.conj_I]
    rw [star_star, star_mul', star_sub, star_star, hc]
    ring
  have hf_eq (x : B) : f x = f₁ x + Complex.I * f₂ x := by
    change f x = (2⁻¹ : ℂ) * (f x + star (f (star x))) +
      Complex.I * ((-(2⁻¹ : ℂ) * Complex.I) * (f x - star (f (star x))))
    ring_nf
    rw [Complex.I_sq]
    ring
  obtain ⟨φ₁, φ₂, hφ₁, hφ₂, hf₁_eq⟩ := CStarAlgebra.exists_positive_sub_of_hermitian f₁ hf₁_herm
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hf₂_eq⟩ := CStarAlgebra.exists_positive_sub_of_hermitian f₂ hf₂_herm
  have hpos (φ : B →L[ℂ] ℂ) (hφ : ∀ a : B, 0 ≤ a → 0 ≤ φ a) :
      Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ φ ((e : B) * y - y * (e : B)))
        (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 0) :=
    tendsto_gns_approxUnit_commutator I (PositiveLinearMap.mk₀ φ.toLinearMap hφ) y
  have h1 : Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ f₁ ((e : B) * y - y * (e : B)))
      (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 0) := by
    rw [hf₁_eq]
    simpa only [sub_apply, sub_self] using (hpos φ₁ hφ₁).sub (hpos φ₂ hφ₂)
  have h2 : Tendsto (fun e : I.toNonUnitalStarSubalgebra ↦ f₂ ((e : B) * y - y * (e : B)))
      (CStarAlgebra.approximateUnit I.toNonUnitalStarSubalgebra) (𝓝 0) := by
    rw [hf₂_eq]
    simpa only [sub_apply, sub_self] using (hpos ψ₁ hψ₁).sub (hpos ψ₂ hψ₂)
  simpa only [mul_zero, add_zero, hf_eq] using h1.add (h2.const_mul Complex.I)

private lemma exists_approxUnit_commutator_lt (S : Finset B) (F : Finset I)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ e : B, e ∈ I ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (∀ a ∈ F, ‖(1 - e) * (a : B)‖ < ε) ∧ (∀ y ∈ S, ‖e * y - y * e‖ < δ) := by
  classical
  let C₀ : Set B := {e : B | e ∈ I ∧ 0 ≤ e ∧ e ≤ 1 ∧ ∀ a ∈ F, ‖(1 - e) * (a : B)‖ < ε}
  have hC₀_conv : Convex ℝ C₀ := by
    intro e₁ he₁ e₂ he₂ t₁ t₂ ht₁ ht₂ ht12
    refine ⟨?_, ?_, ?_, fun a ha ↦ ?_⟩
    · rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact I.add_mem (I.smul_mem_of_isClosed _ he₁.1) (I.smul_mem_of_isClosed _ he₂.1)
    · exact add_nonneg (smul_nonneg ht₁ he₁.2.1) (smul_nonneg ht₂ he₂.2.1)
    · calc t₁ • e₁ + t₂ • e₂ ≤ t₁ • (1 : B) + t₂ • (1 : B) :=
            add_le_add (smul_le_smul_of_nonneg_left he₁.2.2.1 ht₁)
              (smul_le_smul_of_nonneg_left he₂.2.2.1 ht₂)
        _ = (t₁ + t₂) • (1 : B) := (add_smul t₁ t₂ 1).symm
        _ = 1 := by rw [ht12, one_smul]
    · have hcomb : (1 - (t₁ • e₁ + t₂ • e₂)) * (a : B) =
          t₁ • ((1 - e₁) * (a : B)) + t₂ • ((1 - e₂) * (a : B)) := by
        have h1 : (1 : B) = t₁ • (1 : B) + t₂ • (1 : B) := by rw [← add_smul, ht12, one_smul]
        calc (1 - (t₁ • e₁ + t₂ • e₂)) * (a : B)
            = (t₁ • (1 - e₁) + t₂ • (1 - e₂)) * (a : B) := by
              congr 1; conv_lhs => rw [h1]
              rw [smul_sub, smul_sub]; abel
          _ = t₁ • ((1 - e₁) * (a : B)) + t₂ • ((1 - e₂) * (a : B)) := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      rw [hcomb]
      have hle : ‖t₁ • ((1 - e₁) * (a : B)) + t₂ • ((1 - e₂) * (a : B))‖ ≤
          t₁ * ‖(1 - e₁) * (a : B)‖ + t₂ * ‖(1 - e₂) * (a : B)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
      have hlt : t₁ * ‖(1 - e₁) * (a : B)‖ + t₂ * ‖(1 - e₂) * (a : B)‖ < (t₁ + t₂) * ε := by
        rcases ht₁.eq_or_lt with rfl | ht₁_pos
        · have ht₂1 : t₂ = 1 := by linarith
          rw [ht₂1]; simpa using he₂.2.2.2 a ha
        · have h1 := mul_lt_mul_of_pos_left (he₁.2.2.2 a ha) ht₁_pos
          have h2 := mul_le_mul_of_nonneg_left (he₂.2.2.2 a ha).le ht₂
          linarith
      rw [ht12, one_mul] at hlt
      exact hle.trans_lt hlt
  let T : B →ₗ[ℝ] (↥S → B) :=
    { toFun e y := e * (y : B) - (y : B) * e
      map_add' e₁ e₂ := by ext y; simp only [Pi.add_apply]; noncomm_ring
      map_smul' c e := by
        ext y
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_mul_assoc, mul_smul_comm] }
  let K : Set (↥S → B) := T '' C₀
  have hK_conv : Convex ℝ (closure K) := (hC₀_conv.linear_image T).closure
  have h0_mem : (0 : ↥S → B) ∈ closure K := by
    by_contra h0_not
    obtain ⟨Λ, u, h0u, huK⟩ :=
      RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hK_conv isClosed_closure h0_not
    rw [map_zero, map_zero] at h0u
    let ι (y : S) : B →L[ℂ] (↥S → B) :=
      LinearMap.mkContinuous
        { toFun b := Pi.single (M := fun _ : S ↦ B) y b
          map_add' b₁ b₂ := Pi.single_add (f := fun _ : S ↦ B) y b₁ b₂
          map_smul' c b := by
            simpa using (Pi.single_smul (f := fun _ : S ↦ B) y c b) }
        1 fun b ↦ by
          rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Pi.norm_single]
    have hΛ_sum (v : ↥S → B) : Λ v = ∑ y : S, (Λ.comp (ι y)) (v y) := by
      have hv : v = ∑ y : S, ι y (v y) := by
        ext z
        simp only [Finset.sum_apply, ι, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.single_apply]
        rw [Finset.sum_eq_single z (fun y _ hy ↦ by simp [hy.symm])
          (fun hz ↦ absurd (Finset.mem_univ z) hz)]
        simp
      conv_lhs => rw [hv]
      rw [map_sum]
      rfl
    let A_I := I.toNonUnitalStarSubalgebra
    let l := CStarAlgebra.approximateUnit A_I
    have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit A_I
    have : l.NeBot := hl.neBot
    have hΛ_tendsto : Tendsto (fun e : A_I ↦ (Λ (T (e : B))).re) l (𝓝 0) := by
      have hC : Tendsto (fun e : A_I ↦ Λ (T (e : B))) l (𝓝 0) := by
        have hsum : Tendsto
            (fun e : A_I ↦ ∑ y : S, (Λ.comp (ι y)) ((e : B) * (y : B) - (y : B) * (e : B)))
            l (𝓝 (∑ _y : S, (0 : ℂ))) :=
          tendsto_finsetSum Finset.univ fun y _ ↦
            tendsto_clm_approxUnit_commutator I (Λ.comp (ι y)) (y : B)
        rw [Finset.sum_const_zero] at hsum
        exact hsum.congr fun e ↦ (hΛ_sum (T (e : B))).symm
      simpa only [Function.comp_def, Complex.zero_re] using
        (Complex.continuous_re.tendsto 0).comp hC
    have hev_lt : ∀ᶠ e : A_I in l, (Λ (T (e : B))).re < u :=
      hΛ_tendsto.eventually (gt_mem_nhds h0u)
    have hev_F : ∀ᶠ e : A_I in l, ∀ a ∈ F, ‖(1 - (e : B)) * (a : B)‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro a _
      let a' : A_I := ⟨(a : B), I.mem_toNonUnitalStarSubalgebra.mpr a.2⟩
      have hlim : Tendsto (fun e : A_I ↦ (e : B) * (a : B)) l (𝓝 (a : B)) :=
        isometry_subtype_coe.continuous.tendsto a' |>.comp (hl.tendsto_mul_right a')
      have hnorm := Metric.tendsto_nhds.mp hlim ε hε
      filter_upwards [hnorm] with e he
      rw [dist_eq_norm, norm_sub_rev] at he
      simpa [sub_mul, one_mul] using he
    have hev_C₀ : ∀ᶠ e : A_I in l, (e : B) ∈ C₀ := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm, hev_F] with e he₀ he₁ heF
      refine ⟨I.mem_toNonUnitalStarSubalgebra.mp e.2, he₀,
        (CStarAlgebra.norm_le_one_iff_of_nonneg (e : B) he₀).mp he₁, heF⟩
    obtain ⟨e, heC₀, helt⟩ := (hev_C₀.and hev_lt).exists
    have hgt : u < (Λ (T (e : B))).re := huK (T (e : B)) (subset_closure ⟨(e : B), heC₀, rfl⟩)
    linarith
  obtain ⟨z, ⟨e, heC₀, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp h0_mem δ hδ
  refine ⟨e, heC₀.1, heC₀.2.1, heC₀.2.2.1, heC₀.2.2.2, fun y hy ↦ ?_⟩
  rw [dist_zero_left] at hdist
  exact (norm_le_pi_norm (T e) ⟨y, hy⟩).trans_lt hdist

omit [PartialOrder B] [StarOrderedRing B] in
private lemma cfc_polynomial_eval_eq_aeval {e : B} (he : IsSelfAdjoint e) (p : ℝ[X]) :
    cfc (fun t : ℝ ↦ p.eval t) e = Polynomial.aeval e p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (f := fun t ↦ p.eval t) (g := fun t ↦ q.eval t) (a := e)
      p.continuous.continuousOn q.continuous.continuousOn, hp, hq]
  | monomial n r =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    have h1 : cfc (fun t : ℝ ↦ r * t ^ n) e = algebraMap ℝ B r * cfc (fun t : ℝ ↦ t ^ n) e := by
      rw [← cfc_const (R := ℝ) r e]
      exact cfc_mul (fun _ ↦ r) (fun t : ℝ ↦ t ^ n) e continuous_const.continuousOn
        (continuous_pow n).continuousOn
    rw [h1, cfc_pow_id (R := ℝ) e n]

omit [PartialOrder B] [StarOrderedRing B] in
private lemma norm_pow_commutator_le {e y : B} (he : ‖e‖ ≤ 1) :
    ∀ n : ℕ, ‖e ^ n * y - y * e ^ n‖ ≤ (n : ℝ) * ‖e * y - y * e‖
  | 0 => by simp
  | n + 1 => by
    have hsplit : e ^ (n + 1) * y - y * e ^ (n + 1) =
        e * (e ^ n * y - y * e ^ n) + (e * y - y * e) * e ^ n := by
      rw [pow_succ']
      noncomm_ring
    have he_pow : ‖e ^ n‖ ≤ 1 := by
      cases n with
      | zero =>
        by_cases hnt : Nontrivial B
        · simp
        · have : Subsingleton B := not_nontrivial_iff_subsingleton.mp hnt
          rw [Subsingleton.elim (e ^ 0) 0, norm_zero]; exact zero_le_one
      | succ m => exact (norm_pow_le' e (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg e) he)
    have h1 : ‖e * (e ^ n * y - y * e ^ n)‖ ≤ ‖e ^ n * y - y * e ^ n‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he)
    have h2 : ‖(e * y - y * e) * e ^ n‖ ≤ ‖e * y - y * e‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he_pow)
    calc ‖e ^ (n + 1) * y - y * e ^ (n + 1)‖
        ≤ ‖e * (e ^ n * y - y * e ^ n)‖ + ‖(e * y - y * e) * e ^ n‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (n : ℝ) * ‖e * y - y * e‖ + ‖e * y - y * e‖ :=
          add_le_add (h1.trans (norm_pow_commutator_le he n)) h2
      _ = ((n + 1 : ℕ) : ℝ) * ‖e * y - y * e‖ := by push_cast; ring

omit [PartialOrder B] [StarOrderedRing B] in
private lemma norm_aeval_commutator_le {e y : B} (he : ‖e‖ ≤ 1) (p : ℝ[X]) :
    ‖Polynomial.aeval e p * y - y * Polynomial.aeval e p‖ ≤
      (∑ k ∈ p.support, |p.coeff k| * (k : ℝ)) * ‖e * y - y * e‖ := by
  have hexp : Polynomial.aeval e p * y - y * Polynomial.aeval e p =
      ∑ k ∈ p.support, p.coeff k • (e ^ k * y - y * e ^ k) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_sub, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, mul_assoc,
        ← mul_assoc y, ← Algebra.commutes (p.coeff k) y, mul_assoc]
    · intro k _ hk
      rw [Polynomial.notMem_support_iff.mp hk, zero_smul, zero_mul, mul_zero, sub_self]
  rw [hexp, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_pow_commutator_le he k) (abs_nonneg _)

private lemma exists_commutator_delta_of_continuousOn (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (S : Finset B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : B, 0 ≤ e → e ≤ 1 →
      (∀ y ∈ S, ‖e * y - y * e‖ < δ) → ∀ y ∈ S, ‖cfc f e * y - y * cfc f e‖ < ε := by
  let M : ℝ := ((S.sup (fun y ↦ ‖y‖₊) : NNReal) : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_ge : ∀ y ∈ S, ‖y‖ ≤ M := fun y hy ↦ by
    have hle : (‖y‖₊ : ℝ) ≤ ((S.sup (fun z ↦ ‖z‖₊) : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun z ↦ ‖z‖₊) hy)
    linarith [show (‖y‖₊ : ℝ) = ‖y‖ from rfl]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf (ε / (4 * M)) (by positivity)
  let C : ℝ := (∑ k ∈ p.support, |p.coeff k| * (k : ℝ)) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ k ∈ p.support, |p.coeff k| * (k : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg k)
    linarith
  refine ⟨ε / (2 * C), by positivity, fun e he0 he1 hcomm y hy ↦ ?_⟩
  have he_norm : ‖e‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg e he0).mpr he1
  have hspec : ∀ t ∈ spectrum ℝ e, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨spectrum_nonneg_of_nonneg he0 ht,
      (le_algebraMap_iff_spectrum_le (a := e) (r := (1 : ℝ))).mp
        (by simpa using he1) t ht⟩
  have happrox : ‖cfc f e - Polynomial.aeval e p‖ ≤ ε / (4 * M) := by
    rw [← cfc_polynomial_eval_eq_aeval he0.isSelfAdjoint p,
      ← cfc_sub f (fun t ↦ p.eval t) e (hf.mono hspec) p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (hspec t ht)).le
  have hsplit : cfc f e * y - y * cfc f e =
      (cfc f e - Polynomial.aeval e p) * y +
        (Polynomial.aeval e p * y - y * Polynomial.aeval e p) +
        y * (Polynomial.aeval e p - cfc f e) := by noncomm_ring
  have h1 : ‖(cfc f e - Polynomial.aeval e p) * y‖ ≤ ε / 4 := by
    calc ‖(cfc f e - Polynomial.aeval e p) * y‖
        ≤ ‖cfc f e - Polynomial.aeval e p‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ (ε / (4 * M)) * M := mul_le_mul happrox (hM_ge y hy) (norm_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have h3 : ‖y * (Polynomial.aeval e p - cfc f e)‖ ≤ ε / 4 := by
    calc ‖y * (Polynomial.aeval e p - cfc f e)‖
        ≤ ‖y‖ * ‖Polynomial.aeval e p - cfc f e‖ := norm_mul_le _ _
      _ = ‖y‖ * ‖cfc f e - Polynomial.aeval e p‖ := by rw [norm_sub_rev]
      _ ≤ M * (ε / (4 * M)) := mul_le_mul (hM_ge y hy) happrox (norm_nonneg _) hM_pos.le
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have h2 : ‖Polynomial.aeval e p * y - y * Polynomial.aeval e p‖ < ε / 2 := by
    have hle := norm_aeval_commutator_le he_norm p (y := y)
    have hC_ge : ∑ k ∈ p.support, |p.coeff k| * (k : ℝ) ≤ C := by dsimp only [C]; linarith
    have hlt := hcomm y hy
    calc ‖Polynomial.aeval e p * y - y * Polynomial.aeval e p‖
        ≤ (∑ k ∈ p.support, |p.coeff k| * (k : ℝ)) * ‖e * y - y * e‖ := hle
      _ ≤ C * ‖e * y - y * e‖ := mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _)
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  calc ‖cfc f e * y - y * cfc f e‖
      ≤ ‖(cfc f e - Polynomial.aeval e p) * y‖ +
          ‖Polynomial.aeval e p * y - y * Polynomial.aeval e p‖ +
          ‖y * (Polynomial.aeval e p - cfc f e)‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith
    _ = ε := by ring

/-- **Existence of quasicentral approximate units (Arveson).** For any closed two-sided ideal
`I : TwoSidedIdeal B` in a unital $C^*$-algebra `B`, finite subsets `S : Finset B` and
`F : Finset I`, and `ε > 0`, there exists a positive contraction `e ∈ I` (`0 ≤ e ≤ 1`) such that
`‖(1 - e) * a‖ < ε` for all `a ∈ F`, and `e`, `cfc Real.sqrt e`, and `cfc Real.sqrt (1 - e)` all
commute with every `y ∈ S` up to `ε`. -/
theorem exists_quasicentral_approxUnit (S : Finset B) (F : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : B, e ∈ I ∧ 0 ≤ e ∧ e ≤ 1 ∧
      (∀ a ∈ F, ‖(1 - e) * (a : B)‖ < ε) ∧
      (∀ y ∈ S, ‖e * y - y * e‖ < ε) ∧
      (∀ y ∈ S, ‖cfc Real.sqrt e * y - y * cfc Real.sqrt e‖ < ε) ∧
      (∀ y ∈ S, ‖cfc Real.sqrt (1 - e) * y - y * cfc Real.sqrt (1 - e)‖ < ε) := by
  obtain ⟨δ₁, hδ₁, hsqrt⟩ := exists_commutator_delta_of_continuousOn Real.sqrt
    Real.continuous_sqrt.continuousOn S hε
  obtain ⟨δ₂, hδ₂, hsqrt1⟩ := exists_commutator_delta_of_continuousOn (fun t ↦ Real.sqrt (1 - t))
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn S hε
  let δ := min ε (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hε (lt_min hδ₁ hδ₂)
  obtain ⟨e, heI, he0, he1, heF, heS⟩ := exists_approxUnit_commutator_lt I S F hε hδ
  have hS1 : ∀ y ∈ S, ‖e * y - y * e‖ < δ₁ := fun y hy ↦
    (heS y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hS2 : ∀ y ∈ S, ‖e * y - y * e‖ < δ₂ := fun y hy ↦
    (heS y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcomp : cfc Real.sqrt (1 - e) = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) e := by
    have h1e : 1 - e = cfc (fun t : ℝ ↦ 1 - t) e := by
      rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t ↦ t) e continuous_const.continuousOn
        continuous_id.continuousOn, cfc_const_one ℝ e, cfc_id' ℝ e he0.isSelfAdjoint]
    conv_lhs => rw [h1e]
    exact (cfc_comp Real.sqrt (fun t : ℝ ↦ 1 - t) e he0.isSelfAdjoint
      Real.continuous_sqrt.continuousOn (continuous_const.sub continuous_id).continuousOn).symm
  refine ⟨e, heI, he0, he1, heF,
    fun y hy ↦ (heS y hy).trans_le (min_le_left _ _),
    hsqrt e he0 he1 hS1, ?_⟩
  rw [hcomp]
  exact hsqrt1 e he0 he1 hS2

end QuasicentralApproxUnit

end TwoSidedIdeal

/-! ### Section 3: Arveson's Theorem 6 (Point-Norm Closedness of Liftable UCP Maps) -/

namespace Submodule

section ArvesonTheorem6

private lemma norm_le_of_sub_nonneg_of_add_nonneg {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {y : C} {r : ℝ} (hr : 0 ≤ r)
    (h1 : 0 ≤ (r : ℂ) • (1 : C) - y) (h2 : 0 ≤ (r : ℂ) • (1 : C) + y) : ‖y‖ ≤ r := by
  have hy_sa : IsSelfAdjoint y := by
    have hsub : IsSelfAdjoint ((r : ℂ) • (1 : C) - y) := h1.isSelfAdjoint
    have hr_sa : IsSelfAdjoint ((r : ℂ) • (1 : C)) := by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    simpa using hr_sa.sub hsub
  have hle1 : y ≤ algebraMap ℝ C r := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    exact sub_nonneg.mp h1
  have hle2 : -y ≤ algebraMap ℝ C r := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, ← sub_nonneg, sub_neg_eq_add]
    exact h2
  have hsp1 : ∀ t ∈ spectrum ℝ y, t ≤ r :=
    (le_algebraMap_iff_spectrum_le (a := y) (r := r)).mp hle1
  have hsp2 : ∀ t ∈ spectrum ℝ y, -r ≤ t := fun t ht ↦ by
    have hnn : 0 ≤ y + algebraMap ℝ C r := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, add_comm]
      exact h2
    have hsum : y + algebraMap ℝ C r = cfc (fun s : ℝ ↦ s + r) y := by
      rw [cfc_add (f := fun s ↦ s) (g := fun _ ↦ r) (a := y) continuous_id.continuousOn
        continuous_const.continuousOn, cfc_id' ℝ y hy_sa, cfc_const (R := ℝ) r y]
    rw [hsum, cfc_nonneg_iff (fun s ↦ s + r) y] at hnn
    linarith [hnn t ht]
  rw [← cfc_id ℝ y hy_sa]
  refine norm_cfc_le hr fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hsp2 t ht, hsp1 t ht⟩

private lemma norm_ucp_le_two_mul {A C : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S) {θ : S →ₗ[ℂ] C}
    (hθ : PaperLib.Submodule.IsCompletelyPositiveOn S θ) (hθ1 : θ ⟨1, hS.one_mem⟩ = 1) (x : S) :
    ‖θ x‖ ≤ 2 * ‖x‖ := by
  let oneS : S := ⟨1, hS.one_mem⟩
  have hsa : ∀ h : S, IsSelfAdjoint (h : A) → ‖θ h‖ ≤ ‖(h : A)‖ := fun h hh ↦ by
    have hpos1 : 0 ≤ (((‖(h : A)‖ : ℂ) • oneS - h : S) : A) := by
      rw [Submodule.coe_sub, Submodule.coe_smul, sub_nonneg]
      simpa [oneS, Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        hh.le_algebraMap_norm_self
    have hpos2 : 0 ≤ (((‖(h : A)‖ : ℂ) • oneS + h : S) : A) := by
      rw [Submodule.coe_add, Submodule.coe_smul]
      have hsub := sub_nonneg.mpr hh.neg_algebraMap_norm_le_self
      rw [sub_neg_eq_add, add_comm] at hsub
      simpa [oneS, Algebra.algebraMap_eq_smul_one, Complex.real_smul] using hsub
    have h1 := hθ.map_nonneg hpos1
    have h2 := hθ.map_nonneg hpos2
    rw [map_sub, map_smul, hθ1] at h1
    rw [map_add, map_smul, hθ1] at h2
    exact norm_le_of_sub_nonneg_of_add_nonneg (norm_nonneg _) h1 h2
  let xs : S := ⟨star (x : A), hS.star_mem x.2⟩
  let h₁ : S := (2⁻¹ : ℂ) • (x + xs)
  let h₂ : S := (-(2⁻¹ : ℂ) * Complex.I) • (x - xs)
  have hh₁ : IsSelfAdjoint (h₁ : A) := by
    rw [IsSelfAdjoint, Submodule.coe_smul, Submodule.coe_add, star_smul, star_add, star_star]
    simp [xs, add_comm]
  have hh₂ : IsSelfAdjoint (h₂ : A) := by
    have hc : star (-(2⁻¹ : ℂ) * Complex.I) = -(-(2⁻¹ : ℂ) * Complex.I) := by
      simp [Complex.conj_I]
    rw [IsSelfAdjoint, Submodule.coe_smul, Submodule.coe_sub, star_smul, star_sub, star_star, hc,
      neg_smul, ← smul_neg, neg_sub]
  have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
    rw [show Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = -(2⁻¹ : ℂ) * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  have hhalf (y : A) : (2⁻¹ : ℂ) • y + (2⁻¹ : ℂ) • y = y := by rw [← add_smul]; norm_num
  have hx_dec : x = h₁ + Complex.I • h₂ := by
    ext
    simp only [h₁, h₂, xs, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
      smul_add, smul_sub, smul_smul, hI]
    exact (hhalf _).symm.trans (by abel)
  have hn₁ : ‖(h₁ : A)‖ ≤ ‖(x : A)‖ := by
    calc ‖(2⁻¹ : ℂ) • ((x : A) + star (x : A))‖
        = (2⁻¹ : ℝ) * ‖(x : A) + star (x : A)‖ := by rw [norm_smul]; norm_num
      _ ≤ (2⁻¹ : ℝ) * (‖(x : A)‖ + ‖star (x : A)‖) := by gcongr; exact norm_add_le _ _
      _ = ‖(x : A)‖ := by rw [norm_star]; ring
  have hn₂ : ‖(h₂ : A)‖ ≤ ‖(x : A)‖ := by
    have hc_norm : ‖(-(2⁻¹ : ℂ) * Complex.I)‖ = 2⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]; norm_num
    calc ‖(-(2⁻¹ : ℂ) * Complex.I) • ((x : A) - star (x : A))‖
        = (2⁻¹ : ℝ) * ‖(x : A) - star (x : A)‖ := by rw [norm_smul, hc_norm]
      _ ≤ (2⁻¹ : ℝ) * (‖(x : A)‖ + ‖star (x : A)‖) := by gcongr; exact norm_sub_le _ _
      _ = ‖(x : A)‖ := by rw [norm_star]; ring
  calc ‖θ x‖ = ‖θ h₁ + Complex.I • θ h₂‖ := by rw [hx_dec, map_add, map_smul θ Complex.I h₂]
    _ ≤ ‖θ h₁‖ + ‖Complex.I • θ h₂‖ := norm_add_le _ _
    _ = ‖θ h₁‖ + ‖θ h₂‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖(h₁ : A)‖ + ‖(h₂ : A)‖ := add_le_add (hsa h₁ hh₁) (hsa h₂ hh₂)
    _ ≤ ‖(x : A)‖ + ‖(x : A)‖ := add_le_add hn₁ hn₂
    _ = 2 * ‖x‖ := by change ‖(x : A)‖ + ‖(x : A)‖ = 2 * ‖(x : A)‖; ring

private lemma cfc_sqrt_mul_self_and_norm_le {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {e : B} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    IsSelfAdjoint (cfc Real.sqrt e) ∧ cfc Real.sqrt e * cfc Real.sqrt e = e ∧
      ‖cfc Real.sqrt e‖ ≤ 1 := by
  have hsa : IsSelfAdjoint (cfc Real.sqrt e) := cfc_predicate Real.sqrt e
  have hmul : cfc Real.sqrt e * cfc Real.sqrt e = e := by
    rw [← cfc_mul Real.sqrt Real.sqrt e Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    conv_rhs => rw [← cfc_id ℝ e he0.isSelfAdjoint]
    refine cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg he0 ht)
  have hnorm : ‖cfc Real.sqrt e‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg he0 ht
    have ht1 : t ≤ 1 :=
      (le_algebraMap_iff_spectrum_le (a := e) (r := (1 : ℝ))).mp (by simpa using he1) t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact Real.sqrt_le_one.mpr ht1
  exact ⟨hsa, hmul, hnorm⟩

private lemma glue_ucp_properties {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    {θ ψ : S →ₗ[ℂ] B} (hθ : PaperLib.Submodule.IsCompletelyPositiveOn S θ)
    (hθ1 : θ ⟨1, hS.one_mem⟩ = 1)
    (hψ : PaperLib.Submodule.IsCompletelyPositiveOn S ψ) (hψ1 : ψ ⟨1, hS.one_mem⟩ = 1)
    {e : B} (heI : e ∈ I) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    let a := cfc Real.sqrt e
    let b := cfc Real.sqrt (1 - e)
    let θ' : S →ₗ[ℂ] B :=
      { toFun x := b * ψ x * b + a * θ x * a
        map_add' x y := by simp only [map_add]; noncomm_ring
        map_smul' c x := by
          simp only [map_smul, RingHom.id_apply, smul_add, mul_smul_comm, smul_mul_assoc] }
    PaperLib.Submodule.IsCompletelyPositiveOn S θ' ∧ θ' ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (θ' x) =
        TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x)) ∧
      (∀ (x : S) (d z : B), ψ x - θ x = d + z →
        ‖θ' x - θ x‖ ≤ ‖d‖ + ‖b * z - z * b‖ + ‖(1 - e) * z‖ +
          ‖b * θ x - θ x * b‖ + ‖a * θ x - θ x * a‖) := by
  have h1e0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have h1e1 : 1 - e ≤ 1 := sub_le_self 1 he0
  obtain ⟨ha_sa, ha_sq, ha_norm⟩ := cfc_sqrt_mul_self_and_norm_le he0 he1
  obtain ⟨hb_sa, hb_sq, hb_norm⟩ := cfc_sqrt_mul_self_and_norm_le h1e0 h1e1
  set a := cfc Real.sqrt e
  set b := cfc Real.sqrt (1 - e)
  let θ' : S →ₗ[ℂ] B :=
    { toFun x := b * ψ x * b + a * θ x * a
      map_add' x y := by simp only [map_add]; noncomm_ring
      map_smul' c x := by
        simp only [map_smul, RingHom.id_apply, smul_add, mul_smul_comm, smul_mul_assoc] }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k M hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hsum :
        (∑ i : Fin k, ∑ j : Fin k, star (v i) * θ' (M i j) * v j) =
          (∑ i : Fin k, ∑ j : Fin k, star (b * v i) * ψ (M i j) * (b * v j)) +
            (∑ i : Fin k, ∑ j : Fin k, star (a * v i) * θ (M i j) * (a * v j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star (v i) * (b * ψ (M i j) * b + a * θ (M i j) * a) * v j = _
      rw [star_mul, star_mul, hb_sa.star_eq, ha_sa.star_eq]
      noncomm_ring
    have hpos : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (v i) * θ' (M i j) * v j := by
      rw [hsum]
      exact add_nonneg
        (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hψ k M hM) fun i ↦ b * v i)
        (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hθ k M hM) fun i ↦ a * v i)
    exact hpos
  · change b * ψ ⟨1, hS.one_mem⟩ * b + a * θ ⟨1, hS.one_mem⟩ * a = 1
    rw [hψ1, hθ1, mul_one, mul_one, hb_sq, ha_sq, sub_add_cancel]
  · intro x
    let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
    have hπe : π e = 0 := by
      rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact heI
    have hπa : π a = 0 := by
      have hspec : ∀ t ∈ quasispectrum ℝ (π e), Real.sqrt t = 0 := fun t ht ↦ by
        rw [hπe, quasispectrum.zero_eq] at ht
        rw [Set.mem_singleton_iff.mp ht, Real.sqrt_zero]
      have h := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_cfc_eq_algebraMap I
        Real.continuous_sqrt he0.isSelfAdjoint hspec
      exact h.trans (by rw [Complex.ofReal_zero, map_zero])
    have hπb : π b = 1 := by
      have hb_eq : b = cfc (fun t : ℝ ↦ Real.sqrt (1 - t)) e := by
        have h1e : 1 - e = cfc (fun t : ℝ ↦ 1 - t) e := by
          rw [cfc_sub (fun _ ↦ (1 : ℝ)) (fun t ↦ t) e continuous_const.continuousOn
            continuous_id.continuousOn, cfc_const_one ℝ e, cfc_id' ℝ e he0.isSelfAdjoint]
        change cfc Real.sqrt (1 - e) = _
        conv_lhs => rw [h1e]
        exact (cfc_comp Real.sqrt (fun t : ℝ ↦ 1 - t) e he0.isSelfAdjoint
          Real.continuous_sqrt.continuousOn (continuous_const.sub continuous_id).continuousOn).symm
      have hspec : ∀ t ∈ quasispectrum ℝ (π e), Real.sqrt (1 - t) = 1 := fun t ht ↦ by
        rw [hπe, quasispectrum.zero_eq] at ht
        rw [Set.mem_singleton_iff.mp ht, sub_zero, Real.sqrt_one]
      have h := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_cfc_eq_algebraMap I
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)) he0.isSelfAdjoint hspec
      rw [hb_eq]
      exact h.trans (by rw [Complex.ofReal_one, map_one])
    change π (b * ψ x * b + a * θ x * a) = π (ψ x)
    rw [map_add, map_mul, map_mul, map_mul, map_mul, hπb, hπa, one_mul, mul_one, zero_mul,
      zero_mul, add_zero]
  · intro x d z hdz
    have hsplit : θ' x - θ x =
        b * d * b + b * (z * b - b * z) + (1 - e) * z +
          b * (θ x * b - b * θ x) + a * (θ x * a - a * θ x) := by
      change b * ψ x * b + a * θ x * a - θ x = _
      have hψeq : ψ x = θ x + d + z := by
        calc ψ x = θ x + (ψ x - θ x) := (add_sub_cancel _ _).symm
          _ = θ x + d + z := by rw [hdz, add_assoc]
      have h1 : b * b + a * a = 1 := by rw [hb_sq, ha_sq, sub_add_cancel]
      calc b * ψ x * b + a * θ x * a - θ x
          = b * (θ x + d + z) * b + a * θ x * a - (b * b + a * a) * θ x := by
            rw [hψeq, h1, one_mul]
        _ = b * d * b + b * (z * b - b * z) + (b * b) * z +
            b * (θ x * b - b * θ x) + a * (θ x * a - a * θ x) := by noncomm_ring
        _ = b * d * b + b * (z * b - b * z) + (1 - e) * z +
            b * (θ x * b - b * θ x) + a * (θ x * a - a * θ x) := by rw [hb_sq]
    have hbd (w : B) : ‖b * w * b‖ ≤ ‖w‖ :=
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb_norm)).trans
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb_norm))
    have hbl (w : B) : ‖b * w‖ ≤ ‖w‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb_norm)
    have hal (w : B) : ‖a * w‖ ≤ ‖w‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha_norm)
    rw [hsplit]
    calc ‖b * d * b + b * (z * b - b * z) + (1 - e) * z +
            b * (θ x * b - b * θ x) + a * (θ x * a - a * θ x)‖
        ≤ ‖b * d * b‖ + ‖b * (z * b - b * z)‖ + ‖(1 - e) * z‖ +
            ‖b * (θ x * b - b * θ x)‖ + ‖a * (θ x * a - a * θ x)‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
          exact norm_add_le _ _
      _ ≤ ‖d‖ + ‖z * b - b * z‖ + ‖(1 - e) * z‖ + ‖θ x * b - b * θ x‖ + ‖θ x * a - a * θ x‖ := by
          gcongr
          · exact hbd d
          · exact hbl _
          · exact hbl _
          · exact hal _
      _ = ‖d‖ + ‖b * z - z * b‖ + ‖(1 - e) * z‖ + ‖b * θ x - θ x * b‖ + ‖a * θ x - θ x * a‖ := by
          rw [norm_sub_rev (z * b), norm_sub_rev (θ x * b), norm_sub_rev (θ x * a)]

private lemma glue_ucp_step {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    {φ : S →ₗ[ℂ] (B ⧸ I)}
    (happrox : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) - φ x‖ < ε)
    (seq : ℕ → S) (k : ℕ) (θ : S →ₗ[ℂ] B)
    (hθ : PaperLib.Submodule.IsCompletelyPositiveOn S θ) (hθ1 : θ ⟨1, hS.one_mem⟩ = 1)
    (hθ_close : ∀ m ≤ k,
      ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (θ (seq m)) - φ (seq m)‖ <
        (1 / 2 : ℝ) ^ (k + 2)) :
    ∃ θ' : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S θ' ∧ θ' ⟨1, hS.one_mem⟩ = 1 ∧
      (∀ m ≤ k + 1,
        ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (θ' (seq m)) - φ (seq m)‖ <
          (1 / 2 : ℝ) ^ (k + 3)) ∧
      (∀ m ≤ k, ‖θ' (seq m) - θ (seq m)‖ < (1 / 2 : ℝ) ^ k) := by
  classical
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  let Fk : Finset S := (Finset.range (k + 1)).image seq
  let Fk1 : Finset S := (Finset.range (k + 2)).image seq
  have hε1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  obtain ⟨ψ, hψ, hψ1, hψ_close⟩ := happrox Fk1 hε1
  have hdiff_quot : ∀ m ≤ k, ‖π (ψ (seq m) - θ (seq m))‖ < (1 / 2 : ℝ) ^ (k + 1) := fun m hm ↦ by
    have hm1 : seq m ∈ Fk1 :=
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
    have h1 := hψ_close (seq m) hm1
    have h2 := hθ_close m hm
    have hsplit : π (ψ (seq m) - θ (seq m)) = (π (ψ (seq m)) - φ (seq m)) -
        (π (θ (seq m)) - φ (seq m)) := by rw [map_sub]; abel
    have hpow : (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 2) < (1 / 2 : ℝ) ^ (k + 1) := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have h1' : (1 / 2 : ℝ) ^ (k + 3) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      have h2' : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
      linarith
    exact (hsplit ▸ norm_sub_le _ _).trans_lt ((add_lt_add h1 h2).trans hpow)
  have hex_dz : ∀ m : Fin (k + 1), ∃ (d : B) (z : I),
      ψ (seq m.1) - θ (seq m.1) = d + (z : B) ∧ ‖d‖ < (1 / 2 : ℝ) ^ (k + 1) := fun m ↦ by
    obtain ⟨d, hπd, hnd⟩ := TwoSidedIdeal.Quotient.exists_lift_norm_eq I
      (π (ψ (seq m.1) - θ (seq m.1)))
    have hzI : ψ (seq m.1) - θ (seq m.1) - d ∈ I := by
      rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem,
        ← TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply, map_sub, hπd, sub_self]
    refine ⟨d, ⟨ψ (seq m.1) - θ (seq m.1) - d, hzI⟩, (add_sub_cancel d _).symm, ?_⟩
    rw [hnd]
    exact hdiff_quot m.1 (Nat.lt_succ_iff.mp m.2)
  choose df zf hdz hdn using hex_dz
  let F_I : Finset I := Finset.univ.image zf
  let S_B : Finset B := (Finset.univ.image fun m : Fin (k + 1) ↦ (zf m : B)) ∪
    (Finset.univ.image fun m : Fin (k + 1) ↦ θ (seq m.1))
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  obtain ⟨e, heI, he0, he1, heF, _, heSqrt, heSqrt1⟩ :=
    TwoSidedIdeal.exists_quasicentral_approxUnit I S_B F_I hδ
  obtain ⟨hθ'_cp, hθ'_1, hθ'_π, hθ'_diff⟩ :=
    glue_ucp_properties hS I hθ hθ1 hψ hψ1 heI he0 he1
  let a := cfc Real.sqrt e
  let b := cfc Real.sqrt (1 - e)
  let θ' : S →ₗ[ℂ] B :=
    { toFun x := b * ψ x * b + a * θ x * a
      map_add' x y := by simp only [map_add]; noncomm_ring
      map_smul' c x := by
        simp only [map_smul, RingHom.id_apply, smul_add, mul_smul_comm, smul_mul_assoc] }
  refine ⟨θ', hθ'_cp, hθ'_1, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hθ'_π (seq m)]
    exact hψ_close (seq m) (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
  · let m' : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    have hbd := hθ'_diff (seq m) (df m') (zf m' : B) (hdz m')
    have hz_mem_F : zf m' ∈ F_I := Finset.mem_image_of_mem zf (Finset.mem_univ m')
    have hz_mem_S : (zf m' : B) ∈ S_B :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m', Finset.mem_univ m', rfl⟩)
    have hθ_mem_S : θ (seq m) ∈ S_B :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', Finset.mem_univ m', rfl⟩)
    have h1 : ‖df m'‖ < (1 / 2 : ℝ) ^ (k + 1) := hdn m'
    have h2 : ‖b * (zf m' : B) - (zf m' : B) * b‖ < (1 / 2 : ℝ) ^ (k + 3) := heSqrt1 _ hz_mem_S
    have h3 : ‖(1 - e) * (zf m' : B)‖ < (1 / 2 : ℝ) ^ (k + 3) := heF _ hz_mem_F
    have h4 : ‖b * θ (seq m) - θ (seq m) * b‖ < (1 / 2 : ℝ) ^ (k + 3) := heSqrt1 _ hθ_mem_S
    have h5 : ‖a * θ (seq m) - θ (seq m) * a‖ < (1 / 2 : ℝ) ^ (k + 3) := heSqrt _ hθ_mem_S
    have hsum : (1 / 2 : ℝ) ^ (k + 1) + 4 * (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) ^ k := by ring
    linarith

/-- **Arveson's Theorem 6 (point-norm closedness of liftable u.c.p. maps).** Let `S ≤ A` be a
separable operator system in a unital $C^*$-algebra `A`, `I` a closed two-sided ideal in a unital
$C^*$-algebra `B`, and `φ : S →ₗ[ℂ] (B ⧸ I)` a u.c.p. map
(`PaperLib.Submodule.IsCompletelyPositiveOn S φ`, `φ ⟨1, hS.one_mem⟩ = 1`). If `φ` is a point-norm
limit of quotient compositions of u.c.p. maps `ψ : S →ₗ[ℂ] B`, then `φ` admits an exact u.c.p. lift
`Ψ : S →ₗ[ℂ] B`. -/
theorem exists_ucp_lift_of_pointNorm_limit {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : Submodule ℂ A) [TopologicalSpace.SeparableSpace S]
    (hS : PaperLib.Submodule.IsOperatorSystem S)
    (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    (φ : S →ₗ[ℂ] (B ⧸ I)) (hφ : PaperLib.Submodule.IsCompletelyPositiveOn S φ)
    (hφ1 : φ ⟨1, hS.one_mem⟩ = 1)
    (happrox : ∀ (F : Finset S) {ε : ℝ}, 0 < ε →
      ∃ ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S ψ ∧ ψ ⟨1, hS.one_mem⟩ = 1 ∧
        ∀ x ∈ F, ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (ψ x) - φ x‖ < ε) :
    ∃ Ψ : S →ₗ[ℂ] B, PaperLib.Submodule.IsCompletelyPositiveOn S Ψ ∧ Ψ ⟨1, hS.one_mem⟩ = 1 ∧
      ∀ x : S, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I (Ψ x) = φ x := by
  classical
  have : Nonempty S := ⟨0⟩
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq S
  let π := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I
  have hπ_cont : Continuous π := TwoSidedIdeal.Quotient.coe_mkUnitalStarAlgHom I ▸
    TwoSidedIdeal.Quotient.continuous_mk I
  let State (k : ℕ) :=
    { θ : S →ₗ[ℂ] B // PaperLib.Submodule.IsCompletelyPositiveOn S θ ∧ θ ⟨1, hS.one_mem⟩ = 1 ∧
      ∀ m ≤ k, ‖π (θ (seq m)) - φ (seq m)‖ < (1 / 2 : ℝ) ^ (k + 2) }
  have hbase : ∃ θ₀ : S →ₗ[ℂ] B,
      PaperLib.Submodule.IsCompletelyPositiveOn S θ₀ ∧ θ₀ ⟨1, hS.one_mem⟩ = 1 ∧
      ∀ m ≤ 0, ‖π (θ₀ (seq m)) - φ (seq m)‖ < (1 / 2 : ℝ) ^ (0 + 2) := by
    obtain ⟨θ₀, hθ₀, hθ₀1, hθ₀c⟩ := happrox {seq 0} (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 2)
    exact ⟨θ₀, hθ₀, hθ₀1, fun m hm ↦ by
      rw [Nat.le_zero.mp hm]; exact hθ₀c (seq 0) (Finset.mem_singleton_self _)⟩
  let s₀ : State 0 := ⟨hbase.choose, hbase.choose_spec⟩
  let next (k : ℕ) (sk : State k) : State (k + 1) :=
    let h := glue_ucp_step hS I happrox seq k sk.1 sk.2.1 sk.2.2.1 sk.2.2.2
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  have hnext_dist (k : ℕ) (sk : State k) :
      ∀ m ≤ k, ‖(next k sk).1 (seq m) - sk.1 (seq m)‖ < (1 / 2 : ℝ) ^ k :=
    (glue_ucp_step hS I happrox seq k sk.1 sk.2.1 sk.2.2.1 sk.2.2.2).choose_spec.2.2.2
  let seqState : ∀ k : ℕ, State k := fun k ↦ Nat.rec s₀ next k
  let θ : ℕ → (S →ₗ[ℂ] B) := fun k ↦ (seqState k).1
  have hθ_cp (k : ℕ) : PaperLib.Submodule.IsCompletelyPositiveOn S (θ k) := (seqState k).2.1
  have hθ_1 (k : ℕ) : θ k ⟨1, hS.one_mem⟩ = 1 := (seqState k).2.2.1
  have hθ_close (k m : ℕ) (hm : m ≤ k) :
      ‖π (θ k (seq m)) - φ (seq m)‖ < (1 / 2 : ℝ) ^ (k + 2) := (seqState k).2.2.2 m hm
  have hθ_step (k m : ℕ) (hm : m ≤ k) : ‖θ (k + 1) (seq m) - θ k (seq m)‖ < (1 / 2 : ℝ) ^ k :=
    hnext_dist k (seqState k) m hm
  have hθ_bound (k : ℕ) (x : S) : ‖θ k x‖ ≤ 2 * ‖x‖ :=
    norm_ucp_le_two_mul hS (hθ_cp k) (hθ_1 k) x
  have hCauchy_seq (m : ℕ) : CauchySeq (fun k ↦ θ k (seq m)) := by
    have hshift : CauchySeq (fun j ↦ θ (m + j) (seq m)) := by
      refine cauchySeq_of_le_geometric (1 / 2) ((1 / 2 : ℝ) ^ m) (by norm_num) fun j ↦ ?_
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖θ (m + (j + 1)) (seq m) - θ (m + j) (seq m)‖
          = ‖θ ((m + j) + 1) (seq m) - θ (m + j) (seq m)‖ := by rw [add_assoc]
        _ ≤ (1 / 2 : ℝ) ^ (m + j) := (hθ_step (m + j) m (Nat.le_add_right m j)).le
        _ = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ j := pow_add (1 / 2 : ℝ) m j
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨m + N, fun a ha b hb ↦ ?_⟩
    have h1 := hN (a - m) (by omega) (b - m) (by omega)
    rwa [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)] at h1
  have hCauchy (x : S) : CauchySeq (fun k ↦ θ k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hseq_dense x) (ε / 6) (by positivity)
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hCauchy_seq m) (ε / 3) (by positivity)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have hsplit : θ a x - θ b x =
        θ a (x - seq m) + (θ a (seq m) - θ b (seq m)) - θ b (x - seq m) := by
      simp only [map_sub]; abel
    have h1 : ‖θ a (x - seq m)‖ < ε / 3 :=
      (hθ_bound a (x - seq m)).trans_lt (by linarith)
    have h2 : ‖θ a (seq m) - θ b (seq m)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN a ha b hb
    have h3 : ‖θ b (x - seq m)‖ < ε / 3 :=
      (hθ_bound b (x - seq m)).trans_lt (by linarith)
    calc ‖θ a x - θ b x‖
        ≤ ‖θ a (x - seq m) + (θ a (seq m) - θ b (seq m))‖ + ‖θ b (x - seq m)‖ :=
          hsplit ▸ norm_sub_le _ _
      _ ≤ ‖θ a (x - seq m)‖ + ‖θ a (seq m) - θ b (seq m)‖ + ‖θ b (x - seq m)‖ :=
          add_le_add_left (norm_add_le _ _) _
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hlim (x : S) : ∃ b : B, Tendsto (fun k ↦ θ k x) atTop (𝓝 b) :=
    cauchySeq_tendsto_of_complete (hCauchy x)
  choose Ψfun hΨ_lim using hlim
  let Ψ : S →ₗ[ℂ] B :=
    { toFun := Ψfun
      map_add' x y := tendsto_nhds_unique (hΨ_lim (x + y))
        ((hΨ_lim x).add (hΨ_lim y) |>.congr fun k ↦ (map_add (θ k) x y).symm)
      map_smul' c x := tendsto_nhds_unique (hΨ_lim (c • x))
        (((hΨ_lim x).const_smul c).congr fun k ↦ (map_smul (θ k) c x).symm) }
  have hΨ_cp : PaperLib.Submodule.IsCompletelyPositiveOn S Ψ := by
    intro n M hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hsum_lim : Tendsto
        (fun k ↦ ∑ i : Fin n, ∑ j : Fin n, star (v i) * θ k (M i j) * v j)
        atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n, star (v i) * Ψ (M i j) * v j)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        ((hΨ_lim (M i j)).const_mul (star (v i))).mul_const (v j)
    exact isClosed_Ici.mem_of_tendsto hsum_lim (Eventually.of_forall fun k ↦
      CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (hθ_cp k n M hM) v)
  have hΨ_1 : Ψ ⟨1, hS.one_mem⟩ = 1 :=
    tendsto_nhds_unique (hΨ_lim ⟨1, hS.one_mem⟩)
      (tendsto_const_nhds.congr fun k ↦ (hθ_1 k).symm)
  have hΨ_seq : ∀ m : ℕ, π (Ψ (seq m)) = φ (seq m) := fun m ↦ by
    have hlim1 : Tendsto (fun k ↦ π (θ k (seq m))) atTop (𝓝 (π (Ψ (seq m)))) :=
      (hπ_cont.tendsto (Ψ (seq m))).comp (hΨ_lim (seq m))
    have hlim2 : Tendsto (fun k ↦ π (θ k (seq m))) atTop (𝓝 (φ (seq m))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) atTop (𝓝 0) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0)).mul_const ((1 / 2 : ℝ) ^ 2)
        rw [zero_mul] at h0
        exact h0.congr fun k ↦ (pow_add (1 / 2 : ℝ) k 2).symm
      refine squeeze_zero_norm' ?_ hgeom
      filter_upwards [eventually_ge_atTop m] with k hk
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hθ_close k m hk).le
    exact tendsto_nhds_unique hlim1 hlim2
  have hΨ_cont : Continuous (fun x : S ↦ π (Ψ x)) :=
    hπ_cont.comp (Ψ.mkContinuous 2 (norm_ucp_le_two_mul hS hΨ_cp hΨ_1)).continuous
  have hφ_cont : Continuous φ :=
    (φ.mkContinuous 2 (norm_ucp_le_two_mul hS hφ hφ1)).continuous
  refine ⟨Ψ, hΨ_cp, hΨ_1, fun x ↦ ?_⟩
  exact hseq_dense.equalizer hΨ_cont hφ_cont (funext hΨ_seq) |> fun h ↦ congrFun h x

end ArvesonTheorem6

end Submodule
