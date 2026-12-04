/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev

import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# General Morrey and Sobolev Embeddings on Bounded Euclidean Lipschitz Domains

Under standard Lean axioms, this module establishes dimension-general and exponent-general Morrey
and Sobolev embeddings on bounded Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`):

1. **General Morrey embedding `W^{k,p}(Ω) ↪ L^∞(Ω)`** (`0 < d`, `1 ≤ p ≤ ∞`, `d < k * p`):
   `exists_wkp_ae_bound_of_morrey` and `exists_wkp_Linfty_bound` establish a.e. pointwise and
   `L^∞` bounds for scalar `W^{k,p}(Ω)` functions on any bounded Lipschitz domain `Ω ⊆ ℝ^d`,
   and `exists_sobolevHkVec_Linfty_bound` lifts this to `H^k(Ω; ℝ^d) ↪ L^∞(Ω; ℝ^d)` whenever
   `d < 2 * k`.
2. **Canonical Sobolev conjugate embeddings `W^{1,p}(Ω) ↪ L^q(Ω)` and `W^{k,2}(Ω) ↪ L^q(Ω)`**:
   `exists_w1p_Lp_bound` and `exists_w1p_Lp_bound_of_conjugate` cover all `1 ≤ p`, `q < ∞`
   satisfying the canonical Sobolev exponent inequality `p⁻¹ ≤ q⁻¹ + d⁻¹` (including the critical
   conjugate exponent `p*` with `(p*)⁻¹ + d⁻¹ = p⁻¹` and all subcritical exponents), and
   `exists_wkp_Lp_bound_of_admissible` covers higher-order `W^{k,2}(Ω) ↪ L^q(Ω)` embeddings for
   every `SobolevExpAdmissible d k q`.
3. **Unit-ball sharpness witness (`L^p ⊄ L^∞`)**:
   `exists_memLp_not_memLp_top_unitBall` and `exists_memLp_two_not_memLp_top_unitBall` construct
   explicit radial singularities in `L^p(B(0, 1)) \ L^∞(B(0, 1))` for all `d ≥ 1` and
   `0 < p < ∞`.

## Main declarations

* `PaperLib.Sobolev.exists_wkp_ae_bound_of_morrey`,
  `PaperLib.Sobolev.exists_wkp_Linfty_bound`,
  `PaperLib.Sobolev.exists_sobolevHkVec_Linfty_bound`.
* `PaperLib.Sobolev.exists_w1p_Lp_bound`,
  `PaperLib.Sobolev.exists_w1p_Lp_bound_of_conjugate`,
  `PaperLib.Sobolev.exists_wkp_Lp_bound_of_admissible`.
* `PaperLib.Sobolev.exists_memLp_not_memLp_top_unitBall`,
  `PaperLib.Sobolev.exists_memLp_two_not_memLp_top_unitBall`.
-/

noncomputable section

namespace PaperLib.Sobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

section Helpers

private abbrev restrictMeas {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

private theorem exists_lipschitz_split_opens {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) (L : ℝ≥0),
      (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (euclideanSplitEquiv hd) ⁻¹'
          (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) ∧
      (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith L ∧
      IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
  obtain ⟨L, hLip, hBdd⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  exact ⟨Ω', L, (Set.preimage_image_eq _ (euclideanSplitEquiv hd).injective).symm, hLip, hBdd⟩

private theorem finrank_split_eq {d : ℕ} (hd : 0 < d) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
  rw [show finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1))) from
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

private theorem euclidean_norm_le_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, ‖x i‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i)

private theorem exists_morrey_exponent {d j : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hd : 0 < d) (hptop : p ≠ ⊤) (hdkp : (d : ℝ≥0∞) < ((j + 1 : ℕ) : ℝ≥0∞) * p) :
    ∃ q₀ : ℝ≥0,
      (d : ℝ≥0) < q₀ ∧
      p⁻¹ ≤ (q₀ : ℝ≥0∞)⁻¹ + (j : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ∧
      (q₀ : ℝ≥0∞)⁻¹ ≤ p⁻¹ := by
  set p₀ : ℝ≥0 := p.toNNReal
  have hp_eq : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hptop
  have hp₀_pos : (0 : ℝ≥0) < p₀ := by
    have h1 : (1 : ℝ≥0) ≤ p₀ := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_one, hp_eq]
      exact hp.out
    exact zero_lt_one.trans_le h1
  have hd_pos : (0 : ℝ≥0) < (d : ℝ≥0) := by exact_mod_cast hd
  have hdk_nn : (d : ℝ≥0) < ((j + 1 : ℕ) : ℝ≥0) * p₀ := by
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_natCast, hp_eq]
    exact hdkp
  have hinv_lt : p₀⁻¹ < (j : ℝ≥0) * (d : ℝ≥0)⁻¹ + (d : ℝ≥0)⁻¹ := by
    have h1 : (d : ℝ≥0) < ((j : ℝ≥0) + 1) * p₀ := by simpa [Nat.cast_add] using hdk_nn
    have hmul : p₀⁻¹ * ((d : ℝ≥0) * p₀) <
        ((j : ℝ≥0) * (d : ℝ≥0)⁻¹ + (d : ℝ≥0)⁻¹) * ((d : ℝ≥0) * p₀) := by
      have hlhs : p₀⁻¹ * ((d : ℝ≥0) * p₀) = (d : ℝ≥0) := by
        rw [mul_comm (d : ℝ≥0) p₀, ← mul_assoc, inv_mul_cancel₀ hp₀_pos.ne', one_mul]
      have hrhs : ((j : ℝ≥0) * (d : ℝ≥0)⁻¹ + (d : ℝ≥0)⁻¹) * ((d : ℝ≥0) * p₀) =
          ((j : ℝ≥0) + 1) * p₀ := by
        rw [add_mul, mul_assoc (j : ℝ≥0), ← mul_assoc (d : ℝ≥0)⁻¹,
          inv_mul_cancel₀ hd_pos.ne', one_mul, add_mul, one_mul]
      rw [hlhs, hrhs]; exact h1
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  by_cases hle : p₀⁻¹ ≤ (j : ℝ≥0) * (d : ℝ≥0)⁻¹
  · refine ⟨max p₀ ((d : ℝ≥0) + 1),
      lt_of_lt_of_le (lt_add_one (d : ℝ≥0)) (le_max_right _ _), ?_, ?_⟩
    · rw [← hp_eq, ← ENNReal.coe_inv hp₀_pos.ne']
      refine le_trans ?_ le_add_self
      rw [← ENNReal.coe_natCast j, ← ENNReal.coe_natCast d, ← ENNReal.coe_inv hd_pos.ne',
        ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      exact hle
    · rw [← hp_eq]
      exact ENNReal.inv_le_inv.mpr (ENNReal.coe_le_coe.mpr (le_max_left _ _))
  · push Not at hle
    set r : ℝ≥0 := p₀⁻¹ - (j : ℝ≥0) * (d : ℝ≥0)⁻¹
    have hr_pos : 0 < r := tsub_pos_of_lt hle
    have hr_lt : r < (d : ℝ≥0)⁻¹ :=
      (tsub_lt_iff_left hle.le).mpr (by simpa [add_comm] using hinv_lt)
    have hr_le : r ≤ p₀⁻¹ := tsub_le_self
    refine ⟨r⁻¹, ?_, ?_, ?_⟩
    · have hlt := (inv_lt_inv₀ (inv_pos.mpr hd_pos) hr_pos).mpr hr_lt
      rwa [inv_inv] at hlt
    · have hq0 : r⁻¹ ≠ 0 := inv_ne_zero hr_pos.ne'
      rw [← hp_eq, ← ENNReal.coe_inv hp₀_pos.ne', ← ENNReal.coe_inv hq0, inv_inv,
        ← ENNReal.coe_natCast j, ← ENNReal.coe_natCast d, ← ENNReal.coe_inv hd_pos.ne',
        ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe, tsub_add_cancel_of_le hle.le]
    · rw [← hp_eq, ← ENNReal.coe_inv hp₀_pos.ne', ← ENNReal.coe_inv (inv_ne_zero hr_pos.ne'),
        inv_inv, ENNReal.coe_le_coe]
      exact hr_le

end Helpers

/-! ### Section 1: General Morrey Embeddings `W^{k,p}(Ω) ↪ L^∞(Ω)` -/

section MorreyEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **General scalar Morrey a.e. bound (`d < k * p`)** on bounded Lipschitz domains
`Ω ⊆ ℝ^d` (`0 < d`, `1 ≤ p ≤ ∞`): there exists `C > 0` such that
`‖u(x)‖ ≤ C ‖u‖_{W^{k,p}(Ω)}` for a.e. `x ∈ Ω`. -/
public theorem exists_wkp_ae_bound_of_morrey {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hdkp : (d : ℝ≥0∞) < (k : ℝ≥0∞) * p)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : Wkp volume Ω p k,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖Wkp.value k u x‖ ≤ C * ‖u‖ := by
  by_cases hptop : p = ⊤
  · subst hptop
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hmem : MemLp (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (restrictMeas Ω) :=
      Lp.memLp (Wkp.value k u)
    have hess : ∀ᵐ x ∂restrictMeas Ω,
        ‖Wkp.value k u x‖ₑ ≤ eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (restrictMeas Ω) := by
      rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
      exact ENNReal.ae_le_essSup (‖Wkp.value k u ·‖ₑ)
    filter_upwards [hess] with x hx
    have htr := ENNReal.toReal_mono hmem.eLpNorm_ne_top hx
    rw [toReal_eNorm, ← Lp.norm_def] at htr
    rw [one_mul]
    exact htr.trans (Wkp.norm_value_le k u)
  · have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simp at hdkp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    obtain ⟨Ω', L, hUV, hLip, hBdd⟩ := exists_lipschitz_split_opens hd hΩ
    obtain ⟨q₀, hq, hq₁, hq₂⟩ := exists_morrey_exponent hd hptop hdkp
    have hq_split : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) < q₀ := by
      rwa [finrank_split_eq hd]
    have hq₁_split : p⁻¹ ≤ (q₀ : ℝ≥0∞)⁻¹ +
        (j : ℝ≥0∞) * (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ := by
      rwa [finrank_split_eq hd]
    obtain ⟨T, hT⟩ := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith
      (p := p) j hq_split hq₁_split hq₂ hLip hBdd
    let e := euclideanSplitEquiv hd
    let Φ := wkpCompLIE (p := p) e hUV (j + 1)
    have hmp : MeasurePreserving e (restrictMeas Ω) (volume.restrict (Ω' : Set _)) :=
      measurePreserving_restrict_of_lie e hUV
    refine ⟨max 1 ‖T‖, by positivity, fun u ↦ ?_⟩
    have hae' : ∀ᵐ y ∂volume.restrict (Ω' : Set _),
        ‖Wkp.value (j + 1) (Φ.symm u) y‖ ≤ max 1 ‖T‖ * ‖Φ.symm u‖ := by
      filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet,
        ae_restrict_of_ae (hT (Φ.symm u))] with y hy hTy
      rw [← hTy hy]
      calc ‖T (Φ.symm u) ⟨y, subset_closure hy⟩‖ ≤ ‖T (Φ.symm u)‖ := (T (Φ.symm u)).norm_apply_le _
        _ ≤ ‖T‖ * ‖Φ.symm u‖ := T.le_opNorm _
        _ ≤ max 1 ‖T‖ * ‖Φ.symm u‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    filter_upwards [hmp.quasiMeasurePreserving.ae hae',
      hmp.quasiMeasurePreserving.ae (value_wkpCompLIE_symm_ae (p := p) e hUV (j + 1) u)]
      with x hx1 hx2
    rw [hx2, LinearIsometryEquiv.symm_apply_apply] at hx1
    simpa only [Φ.symm.norm_map] using hx1

/-- **General scalar Morrey embedding `W^{k,p}(Ω) ↪ L^∞(Ω)` (`d < k * p`)** on bounded Lipschitz
domains `Ω ⊆ ℝ^d` (`0 < d`, `1 ≤ p ≤ ∞`). -/
public theorem exists_wkp_Linfty_bound {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hd : 0 < d) (hdkp : (d : ℝ≥0∞) < (k : ℝ≥0∞) * p)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : Wkp volume Ω p k,
      MemLp (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  obtain ⟨C₀, hC₀, hae⟩ := exists_wkp_ae_bound_of_morrey (Ω := Ω) (k := k) (p := p) hd hdkp hΩ
  refine ⟨C₀, hC₀, fun u ↦
    ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) (C₀ * ‖u‖) (hae u), ?_⟩⟩
  have hle : eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (restrictMeas Ω) ≤
      ENNReal.ofReal (C₀ * ‖u‖) := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (Lp.aestronglyMeasurable _) (hae u)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC₀.le (norm_nonneg u)))

/-- **General vector Morrey embedding `H^k(Ω; ℝ^d) ↪ L^∞(Ω; ℝ^d)` (`d < 2 * k`)** on bounded
Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`). -/
public theorem exists_sobolevHkVec_Linfty_bound {k : ℕ} (hd : 0 < d) (hdk : d < 2 * k)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C > 0, ∀ u : SobolevHkVec Ω k,
      (∀ i : Fin d,
        MemLp (Wkp.value k (u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (eLpNorm (Wkp.value k (u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖) ∧
      MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  have hdk2 : (d : ℝ≥0∞) < (k : ℝ≥0∞) * (2 : ℝ≥0∞) := by
    rw [show (k : ℝ≥0∞) * (2 : ℝ≥0∞) = ((2 * k : ℕ) : ℝ≥0∞) by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]]
    exact_mod_cast hdk
  obtain ⟨C₀, hC₀, hae⟩ := exists_wkp_ae_bound_of_morrey (Ω := Ω) (k := k) (p := 2) hd hdk2 hΩ
  refine ⟨(d : ℝ) * C₀, mul_pos (by exact_mod_cast hd) hC₀, fun u ↦ ?_⟩
  have hae_i (i : Fin d) : ∀ᵐ x ∂restrictMeas Ω, ‖Wkp.value k (u i) x‖ ≤ C₀ * ‖u‖ := by
    filter_upwards [hae (u i)] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) hC₀.le)
  have hcomp (i : Fin d) :
      MemLp (Wkp.value k (u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (restrictMeas Ω) ∧
      (eLpNorm (Wkp.value k (u i) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤ (restrictMeas Ω)).toReal ≤
        ((d : ℝ) * C₀) * ‖u‖ := by
    have hm := memLp_top_of_bound (Lp.aestronglyMeasurable _) (C₀ * ‖u‖) (hae_i i)
    have hle : eLpNorm (Wkp.value k (u i) : _ → ℝ) ⊤ (restrictMeas Ω) ≤
        ENNReal.ofReal (C₀ * ‖u‖) := by
      simpa using eLpNorm_le_of_ae_bound (p := ⊤) (Lp.aestronglyMeasurable _) (hae_i i)
    have htr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC₀.le (norm_nonneg u)))
    exact ⟨hm, htr.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC₀.le (by exact_mod_cast hd)) (norm_nonneg u))⟩
  have hae_norm : ∀ᵐ x ∂restrictMeas Ω,
      ‖WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)‖ ≤ (d : ℝ) * C₀ * ‖u‖ := by
    filter_upwards [ae_all_iff.mpr hae_i] with x hx
    calc ‖WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)‖
        ≤ ∑ i : Fin d, ‖Wkp.value k (u i) x‖ := euclidean_norm_le_sum _
      _ ≤ ∑ _i : Fin d, C₀ * ‖u‖ := Finset.sum_le_sum fun i _ ↦ hx i
      _ = (d : ℝ) * C₀ * ‖u‖ := by simp [Finset.sum_const, mul_assoc]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)) (restrictMeas Ω) := by
    have heq : (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)) =
        ∑ i : Fin d, fun x ↦ Wkp.value k (u i) x • EuclideanSpace.single i (1 : ℝ) := by
      funext x; rw [Finset.sum_apply]; refine PiLp.ext fun j ↦ ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm (i : Fin d) :
          (Wkp.value k (u i) x • EuclideanSpace.single i (1 : ℝ)) j =
            if j = i then Wkp.value k (u i) x else 0 := by
        rw [PiLp.smul_apply, smul_eq_mul,
          show (EuclideanSpace.single i (1 : ℝ)).ofLp j =
            Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j from rfl, Pi.single_apply]
        split_ifs <;> simp
      simp_rw [hterm]; simp [Finset.sum_ite_eq Finset.univ j]
    rw [heq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable (Wkp.value k (u i))).smul_const _
  refine ⟨hcomp, memLp_top_of_bound hmeas ((d : ℝ) * C₀ * ‖u‖) hae_norm, ?_⟩
  have hle : eLpNorm (fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ Wkp.value k (u i) x)) ⊤
      (restrictMeas Ω) ≤ ENNReal.ofReal ((d : ℝ) * C₀ * ‖u‖) := by
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) hmeas hae_norm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC₀.le) (norm_nonneg u)))

end MorreyEmbeddings

/-! ### Section 2: General Sobolev Conjugate Embeddings on Bounded Lipschitz Domains -/

section SobolevEmbeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Canonical first-order Sobolev embedding `W^{1,p}(Ω) ↪ L^q(Ω)`** on any bounded Lipschitz
domain `Ω ⊆ ℝ^d` (`0 < d`) for any `1 ≤ p ≤ ∞` and any finite target exponent `q < ∞` satisfying
the Sobolev exponent inequality `p⁻¹ ≤ q⁻¹ + d⁻¹` (covering both critical `q = p*` and all
subcritical `q < p*`). -/
public theorem exists_w1p_Lp_bound {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hq : q ≠ ⊤) (hexp : p⁻¹ ≤ q⁻¹ + (d : ℝ≥0∞)⁻¹) :
    ∃ C > 0, ∀ u : W1p volume Ω p,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  by_cases hq0 : q = 0
  · subst hq0; refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rw [memLp_zero_iff_aestronglyMeasurable, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _),
      ENNReal.toReal_zero, one_mul]
    exact ⟨Lp.aestronglyMeasurable _, norm_nonneg u⟩
  obtain ⟨Ω', L, hUV, hLip, hBdd⟩ := exists_lipschitz_split_opens hd hΩ
  have hsplit : ∃ C : ℝ≥0, ∀ v : W1p volume Ω' p,
      eLpNorm (W1p.value v) q (volume.restrict (Ω' : Set _)) ≤ C * ‖v‖ₑ := by
    rcases hexp.eq_or_lt with heq | hlt
    · have hexp' : q⁻¹ +
          (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ = p⁻¹ := by
        rw [finrank_split_eq hd]; exact heq.symm
      exact W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith hq hexp' hLip hBdd le_rfl
    · have hsub' : p⁻¹ < q⁻¹ +
          (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ := by
        rwa [finrank_split_eq hd]
      exact W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
        hq hsub' hLip hBdd
  obtain ⟨C, hC⟩ := hsplit
  let e := euclideanSplitEquiv hd
  let Φ := wkpCompLIE (p := p) e hUV 1
  have hVU : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) := by
    ext y; rw [Set.mem_preimage, hUV, Set.mem_preimage, e.apply_symm_apply]
  have hmp_inv : MeasurePreserving e.symm (volume.restrict (Ω' : Set _)) (restrictMeas Ω) :=
    measurePreserving_restrict_of_lie e.symm hVU
  refine ⟨(C : ℝ) + 1, by positivity, fun u ↦ ?_⟩
  let v : Wkp volume Ω' p 1 := Φ.symm (u : Wkp volume Ω p 1)
  have heq : eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q (restrictMeas Ω) =
      eLpNorm (W1p.value v) q (volume.restrict (Ω' : Set _)) := by
    rw [← Wkp.value_one u, ← Wkp.value_one v,
      ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp_inv]
    exact (eLpNorm_congr_ae (value_wkpCompLIE_symm_ae (p := p) e hUV 1 u)).symm
  have hv_enorm : ‖v‖ₑ = ‖u‖ₑ := by
    have hv_norm : ‖v‖ = ‖(u : Wkp volume Ω p 1)‖ := Φ.symm.norm_map _
    rw [← ofReal_norm, ← ofReal_norm, hv_norm]
  have hbound : eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q (restrictMeas Ω) ≤
      (C : ℝ≥0∞) * ‖u‖ₑ := by rw [heq, ← hv_enorm]; exact hC v
  have hfin : (C : ℝ≥0∞) * ‖u‖ₑ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top
  refine ⟨hbound.trans_lt hfin, ?_⟩
  have hreal := ENNReal.toReal_mono hfin.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal
  exact hreal.trans (by linarith [norm_nonneg u])

/-- **Canonical Sobolev conjugate embedding `W^{1,p}(Ω) ↪ L^q(Ω)` for `q ≤ p*`** on any bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), where `(p*)⁻¹ + d⁻¹ = p⁻¹` and `p* < ∞`. -/
public theorem exists_w1p_Lp_bound_of_conjugate {p pstar q : ℝ≥0∞} [Fact (1 ≤ p)] (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (d : ℝ≥0∞)⁻¹ = p⁻¹) (hq : q ≤ pstar) :
    ∃ C > 0, ∀ u : W1p volume Ω p,
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ :=
  exists_w1p_Lp_bound hd hΩ (ne_top_of_le_ne_top hpstar hq)
    (hexp.symm.le.trans (add_le_add_left (ENNReal.inv_le_inv.mpr hq) _))

/-- **Higher-order Sobolev embedding `W^{k,2}(Ω) ↪ L^q(Ω)`** on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`) for every admissible exponent `SobolevExpAdmissible d k q` (supercritical,
critical, or subcritical). -/
public theorem exists_wkp_Lp_bound_of_admissible {k : ℕ} (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {q : ℝ≥0∞} (hadm : SobolevExpAdmissible d k q) :
    ∃ C > 0, ∀ u : Wkp volume Ω 2 k,
      MemLp (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ C * ‖u‖ := by
  obtain ⟨Ω', L, hUV, hLip, hBdd⟩ := exists_lipschitz_split_opens hd hΩ
  have hadm' : SobolevExpAdmissible
      (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) k q := by
    rwa [finrank_split_eq hd]
  obtain ⟨C, hC⟩ := exists_eLpNorm_value_le_of_admissible hLip hBdd hadm'
  let e := euclideanSplitEquiv hd
  let Φ := wkpCompLIE (p := 2) e hUV k
  have hVU : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) := by
    ext y; rw [Set.mem_preimage, hUV, Set.mem_preimage, e.apply_symm_apply]
  have hmp_inv : MeasurePreserving e.symm (volume.restrict (Ω' : Set _)) (restrictMeas Ω) :=
    measurePreserving_restrict_of_lie e.symm hVU
  refine ⟨(C : ℝ) + 1, by positivity, fun u ↦ ?_⟩
  let v : Wkp volume Ω' 2 k := Φ.symm u
  have heq : eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q (restrictMeas Ω) =
      eLpNorm (Wkp.value k v) q (volume.restrict (Ω' : Set _)) := by
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp_inv]
    exact (eLpNorm_congr_ae (value_wkpCompLIE_symm_ae (p := 2) e hUV k u)).symm
  have hv_enorm : ‖v‖ₑ = ‖u‖ₑ := by
    have hv_norm : ‖v‖ = ‖u‖ := Φ.symm.norm_map _
    rw [← ofReal_norm, ← ofReal_norm, hv_norm]
  have hbound : eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q (restrictMeas Ω) ≤
      (C : ℝ≥0∞) * ‖u‖ₑ := by rw [heq, ← hv_enorm]; exact hC v
  have hfin : (C : ℝ≥0∞) * ‖u‖ₑ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top
  refine ⟨hbound.trans_lt hfin, ?_⟩
  have hreal := ENNReal.toReal_mono hfin.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at hreal
  exact hreal.trans (by linarith [norm_nonneg u])

end SobolevEmbeddings

/-! ### Section 3: Unit-Ball Sharpness Witness (`L^p ⊄ L^∞`) -/

section UnitBallSharpness

/-- **Sharpness witness on `B(0, 1) ⊆ ℝ^d` (`0 < d`, `0 < p < ∞`)**: `L^p(B(0, 1)) ⊄ L^∞`,
witnessed by the radial singularity `x ↦ ‖x‖ ^ (-d / (2 * p))`. -/
public theorem exists_memLp_not_memLp_top_unitBall {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp f p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      ¬ MemLp f ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
      simp at h0⟩⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let α : ℝ := (d : ℝ) / (2 * p.toReal)
  have hα_pos : 0 < α := by positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x‖ ^ (-α)
  let μB := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hf_meas : AEStronglyMeasurable f μB :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hint_p : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μB := by
    have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(d : ℝ) / 2))
        (Metric.ball 0 1) volume := integrableOn_norm_rpow_ball (by
        rw [finrank_euclideanSpace_fin]; linarith)
    refine hball.congr ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin d))))] with x _
    simp only [f, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    dsimp only [α]
    field_simp [hp_pos.ne']
  have hmem_p : MemLp f p μB := by
    simp only [MemLp, eLpNorm, eLpNorm', hf_meas, hp0, hptop, ↓reduceIte]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have heq : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μB) = ∫⁻ x, ‖‖f x‖ ^ p.toReal‖ₑ ∂μB := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) hp_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) _)]
    rw [heq]
    exact hint_p.hasFiniteIntegral.ne
  refine ⟨f, hmem_p, fun htop ↦ ?_⟩
  set C : ℝ := (eLpNorm f ⊤ μB).toReal
  have hae : ∀ᵐ x ∂μB, ‖f x‖ ≤ C := by
    have hess : ∀ᵐ x ∂μB, ‖f x‖ₑ ≤ eLpNorm f ⊤ μB := by
      rw [eLpNorm_exponent_top hf_meas]; exact ENNReal.ae_le_essSup (‖f ·‖ₑ)
    filter_upwards [hess] with x hx
    have htr := ENNReal.toReal_mono htop.eLpNorm_ne_top hx; rwa [toReal_eNorm] at htr
  have hC1 : 0 < C + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  let r : ℝ := min (1 / 2 : ℝ) ((C + 1) ^ (-α⁻¹))
  have hr : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos hC1 _)
  let μr := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by norm_num))
  have hae_r : ∀ᵐ x ∂μr, ‖f x‖ ≤ C := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hae_gt : ∀ᵐ x ∂μr, C + 1 < ‖f x‖ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (measure_singleton (0 : EuclideanSpace ℝ (Fin d))))] with x hx hx0
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxlt : ‖x‖ < (C + 1) ^ (-α⁻¹) := hxr.trans_le (min_le_right _ _)
    have hpow : (C + 1) < ‖x‖ ^ (-α) := by
      have h1 : (C + 1) = ((C + 1) ^ (-α⁻¹)) ^ (-α) := by
        rw [← Real.rpow_mul hC1.le, neg_mul_neg, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
      rw [h1]; exact Real.rpow_lt_rpow_of_neg hxpos hxlt (neg_lt_zero.mpr hα_pos)
    simpa only [f, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)] using hpow
  have hbot : ∀ᵐ _x ∂μr, False := by filter_upwards [hae_r, hae_gt] with _ h1 h2; linarith
  have hm0 : μr Set.univ = 0 := by simpa using MeasureTheory.ae_iff.mp hbot
  rw [Measure.restrict_apply_univ] at hm0
  exact (Metric.measure_ball_pos volume 0 hr).ne' hm0

/-- **Sharpness witness on `B(0, 1) ⊆ ℝ^d` (`0 < d`)**: `L²(B(0, 1)) ⊄ L^∞`. -/
public theorem exists_memLp_two_not_memLp_top_unitBall {d : ℕ} (hd : 0 < d) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp f 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      ¬ MemLp f ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  exists_memLp_not_memLp_top_unitBall hd (by norm_num) ENNReal.ofNat_ne_top

end UnitBallSharpness

end PaperLib.Sobolev
