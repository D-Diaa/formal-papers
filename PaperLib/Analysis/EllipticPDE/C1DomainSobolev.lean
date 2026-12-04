/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.C1LipschitzDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Higher-Order Sobolev Embeddings on Bounded Open `C¹` Domains

Constructs continuous linear directional derivative operators on `W^{k,p}`, proves the higher-order
Sobolev embedding theorems (`L^q` subcritical range and `C^{m,γ}` Hölder range including
integer-threshold exponents) on bounded open `C¹` domains via `EllipticPDE.HasC1Boundary` and
Lipschitz chart reduction, and provides concrete Euclidean ball witnesses under standard Lean
axioms.

## Main declarations

* `TauCeti.Wkp.lineDerivL`, `TauCeti.Wkp.lineDerivL_zero_apply`,
  `TauCeti.Wkp.hasWeakLineDerivOn_lineDerivL`.
* `TauCeti.Wkp.exists_lpEmbeddingL_of_hasC1Boundary`,
  `TauCeti.Wkp.exists_contDiffOn_holderOnWith_of_hasC1Boundary`.
* `EllipticPDE.sobolev_embedding_lp_of_hasC1Boundary`,
  `EllipticPDE.sobolev_embedding_holder_of_hasC1Boundary`.
* `EllipticPDE.ball_sobolev_witness`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace TauCeti.Wkp

/-! ### Section 1: Continuous linear directional derivatives on `W^{k,p}` -/

section LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lineDerivLZero (v : E) : Wkp mu Omega p 1 →L[ℝ] Wkp mu Omega p 0 :=
  ((innerSL ℝ v).compLpL p (mu.restrict Omega)).comp (Wkp.iteratedGradientL 0)

private lemma hasWeakLineDerivOn_lineDerivLZero (v : E) (w : Wkp mu Omega p 1) :
    HasWeakLineDerivOn mu Omega (Wkp.value 1 w) (Wkp.value 0 (lineDerivLZero v w)) v := by
  rw [Wkp.value_zero]
  refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (μ := mu.restrict Omega) (p := p)
    (Wkp.iteratedGradient 0 w)] with x hx
  dsimp only [lineDerivLZero]
  rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply, hx,
    innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

/-- Evaluation of `TauCeti.Wkp.lineDerivL` at order `0` is pairing the weak gradient with `v`. -/
theorem lineDerivL_zero_apply (v : E) (u : Wkp mu Omega p 1) :
    lineDerivL (mu := mu) (Omega := Omega) (p := p) v 0 u =
      (innerSL ℝ v).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient 0 u) := by
  refine (lineDerivL_eq_of_hasWeakLineDerivOn (hasWeakLineDerivOn_lineDerivLZero v u)).trans ?_
  dsimp only [lineDerivLZero]
  rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]

end LineDeriv

/-! ### Section 2: Operator-level Sobolev embeddings on bounded open `C¹` domains -/

section SobolevEmbeddings

private lemma finrank_withLp_prod_euclidean {d : ℕ} (hd : 0 < d) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
  rw [(PDE.euclideanSplitEquiv hd).toLinearEquiv.finrank_eq.symm, finrank_euclideanSpace_fin]

private abbrev splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨PDE.euclideanSplitEquiv hd '' (Ω : Set _),
    (PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitOpens_preimage_eq {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ((splitOpens hd Ω : Set _) = (PDE.euclideanSplitEquiv hd).symm ⁻¹' (Ω : Set _)) ∧
      ((Ω : Set _) = PDE.euclideanSplitEquiv hd ⁻¹' (splitOpens hd Ω : Set _)) := by
  refine ⟨?_, ?_⟩ <;> ext y
  · exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
      rwa [mem_preimage, ← hxy, (PDE.euclideanSplitEquiv hd).symm_apply_apply],
      fun hy ↦ ⟨_, hy, (PDE.euclideanSplitEquiv hd).apply_symm_apply y⟩⟩
  · exact ⟨fun hx ↦ ⟨y, hx, rfl⟩,
      fun ⟨z, hz, hzy⟩ ↦ by simpa [(PDE.euclideanSplitEquiv hd).injective hzy] using hz⟩

private lemma splitOpens_isLipschitzDomainWith_one {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : EllipticPDE.HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).IsLipschitzDomainWith
      1 :=
  hΩ.isLipschitzDomainWith_one hd Ω.isOpen (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv

private lemma lp_exp_subcritical {d k : ℕ} (hd : 2 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (hk : (k : ℝ) < (d : ℝ) / p.toReal) :
    let q : ℝ≥0∞ := ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)
    q ≠ ⊤ ∧ 1 ≤ q ∧
      q⁻¹ + (k : ℝ≥0∞) * (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
        ℝ≥0∞)⁻¹ = p⁻¹ := by
  have hd0 : (0 : ℕ) < d := by omega
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hdiff : 0 < p.toReal⁻¹ - (k : ℝ) / d := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    have hk' := (lt_div_iff₀ hp_pos).mp hk
    calc (k : ℝ) = (k : ℝ) * p.toReal * p.toReal⁻¹ := by field_simp
      _ < d * p.toReal⁻¹ := by gcongr
      _ = p.toReal⁻¹ * d := mul_comm _ _
  set qr : ℝ := (p.toReal⁻¹ - (k : ℝ) / d)⁻¹
  have hqr_pos : 0 < qr := inv_pos.mpr hdiff
  have hqr_ge1 : 1 ≤ qr := (one_le_inv₀ hdiff).2 <|
    (sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ hp1)
  let q : ℝ≥0∞ := ENNReal.ofReal qr
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.one_le_ofReal.2 hqr_ge1, ?_⟩
  rw [finrank_withLp_prod_euclidean hd0]
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hqr_pos).ne'
  have hd_ne0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hterm : (k : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (ENNReal.inv_ne_top.mpr hd_ne0)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hq0, hterm⟩)
    (ENNReal.inv_ne_top.mpr hp0), ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq0) hterm,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hqr_pos.le]
  dsimp only [qr]; rw [inv_inv]; ring

/-- **Higher-order Sobolev embedding into `L^q` on bounded open `C¹` domains.** For `2 ≤ d`,
`1 ≤ p < ∞`, and `k < d / p`, `W^{k,p}(Ω)` embeds continuously and linearly into `L^q(Ω)` for
`1/q = 1/p - k/d` (including `k = 0`, where `q = p`). -/
theorem exists_lpEmbeddingL_of_hasC1Boundary {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : EllipticPDE.HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {k : ℕ} (hk : (k : ℝ) < (d : ℝ) / p.toReal) :
    let q : ℝ≥0∞ := ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)
    have : Fact (1 ≤ q) := ⟨by
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
      refine ENNReal.one_le_ofReal.2 ((one_le_inv₀ ?_).2
        ((sub_le_self _ (by positivity)).trans (inv_le_one_of_one_le₀ hp1)))
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      have hk' := (lt_div_iff₀ hp_pos).mp hk
      calc (k : ℝ) = (k : ℝ) * p.toReal * p.toReal⁻¹ := by field_simp
        _ < d * p.toReal⁻¹ := by gcongr
        _ = p.toReal⁻¹ * d := mul_comm _ _⟩
    ∃ T : Wkp volume Ω p k →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ u, T u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Wkp.value k u := by
  have hd0 : 0 < d := by omega
  obtain ⟨hq_top, hq1, hexp⟩ := lp_exp_subcritical hd hp_top hk
  have : Fact (1 ≤ ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)) := ⟨hq1⟩
  let e := PDE.euclideanSplitEquiv hd0; let Ω' := splitOpens hd0 Ω
  obtain ⟨hΩ'Ω, hΩΩ'⟩ := splitOpens_preimage_eq hd0 Ω
  have hLip := splitOpens_isLipschitzDomainWith_one hd0 hΩ
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    e.isometry.lipschitzWith.isBounded_image hΩ_bdd
  obtain ⟨T', hT'⟩ := Wkp.exists_lpEmbeddingL_of_isLipschitzDomainWith k hq_top hexp hLip hb'
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set _)) (volume.restrict (Ω' : Set _)) := by
    rw [hΩΩ']; exact e.measurePreserving.restrict_preimage_emb e.toHomeomorph.measurableEmbedding _
  let S₁ := Wkp.compLinearIsometryEquivL (p := p) e.symm hΩ'Ω k
  let S₂ := (Lp.compMeasurePreservingₗᵢ (E := ℝ)
    (p := ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)) ℝ e hmp).toContinuousLinearMap
  refine ⟨(S₂.comp T').comp S₁, fun u ↦ ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (T' (S₁ u)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (hT' (S₁ u)),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (Wkp.value_compLinearIsometryEquivL_ae e.symm hΩ'Ω k u)] with x h1 h2 h3
  change (Lp.compMeasurePreserving e hmp (T' (S₁ u)) : _ → ℝ) x = Wkp.value k u x
  simp only [Function.comp_apply, e.symm_apply_apply] at h1 h2 h3; rw [h1, h2, h3]

section LowerOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lowerOrderAddL (a : ℕ) : (m : ℕ) → Wkp mu Omega p (a + m) →L[ℝ] Wkp mu Omega p a
  | 0 => ContinuousLinearMap.id ℝ _
  | m + 1 => (lowerOrderAddL a m).comp (Wkp.lowerOrderL (a + m))

private lemma value_lowerOrderAddL (a : ℕ) : ∀ (m : ℕ) (u : Wkp mu Omega p (a + m)),
    Wkp.value a (lowerOrderAddL a m u) = Wkp.value (a + m) u
  | 0, _ => rfl
  | m + 1, u => by
    rw [lowerOrderAddL, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply,
      value_lowerOrderAddL a m, ← Wkp.value_succ]; rfl
end LowerOrder

private lemma exists_base_morreyL_of_hasC1Boundary {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : EllipticPDE.HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hγ_case : ((d : ℝ) / p.toReal = Nat.floor ((d : ℝ) / p.toReal)) ∨
      (γ = (Nat.floor ((d : ℝ) / p.toReal) : ℝ) + 1 - (d : ℝ) / p.toReal)) :
    let N : ℕ := Nat.floor ((d : ℝ) / p.toReal)
    ∃ M : Wkp volume Ω p (N + 1) →L[ℝ]
        HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ,
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω, M u ⟨x, subset_closure hx⟩ = Wkp.value (N + 1) u x := by
  have hd0 : 0 < d := by omega
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hd_pos : (0 : ℝ) < d := by positivity
  set N : ℕ := Nat.floor ((d : ℝ) / p.toReal)
  let e := PDE.euclideanSplitEquiv hd0; let Ω' := splitOpens hd0 Ω
  obtain ⟨hΩ'Ω, _⟩ := splitOpens_preimage_eq hd0 Ω
  have hLip := splitOpens_isLipschitzDomainWith_one hd0 hΩ
  have hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    e.isometry.lipschitzWith.isBounded_image hΩ_bdd
  have : CompactSpace (closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) :=
    isCompact_iff_compactSpace.mp hb'.isCompact_closure
  let q : ℝ≥0 := (d : ℝ≥0) / (1 - γ.toNNReal)
  have hq_coe : (q : ℝ) = d / (1 - γ) := by
    simp only [q, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_sub (Real.toNNReal_le_one.mpr hγ₁.le), NNReal.coe_one,
      Real.coe_toNNReal γ hγ₀.le]
  have hq_gt : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) < q := by
    rw [finrank_withLp_prod_euclidean hd0, ← NNReal.coe_lt_coe, NNReal.coe_natCast, hq_coe]
    exact (lt_div_iff₀ (sub_pos.mpr hγ₁)).mpr (by nlinarith)
  have hq_exp_eq : 1 - (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) / q =
      γ.toNNReal := by
    have hd_le_q : (d : ℝ≥0) ≤ q := by rw [← finrank_withLp_prod_euclidean hd0]; exact hq_gt.le
    rw [finrank_withLp_prod_euclidean hd0, ← NNReal.coe_inj,
      NNReal.coe_sub (div_le_one_of_le₀ hd_le_q q.coe_nonneg),
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, hq_coe, Real.coe_toNNReal γ hγ₀.le]
    field_simp; ring
  have hq0 : q ≠ 0 := by rw [← NNReal.coe_ne_zero, hq_coe]; positivity
  have hqinv_real : ((q : ℝ≥0∞)⁻¹).toReal = (1 - γ) / d := by
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, hq_coe, inv_div]
  have hq₁ : p⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + N * (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
      ℝ≥0∞)⁻¹ := by
    rw [finrank_withLp_prod_euclidean hd0]
    have hq_nt : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hq0)
    have hN_nt : (N : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hd0.ne'))
    rw [← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hp0) (ENNReal.add_ne_top.mpr ⟨hq_nt,
      hN_nt⟩), ENNReal.toReal_add hq_nt hN_nt]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hqinv_real]
    rcases hγ_case with h_int | h_frac
    · have hp_inv_eq : p.toReal⁻¹ = (N : ℝ) / d := by rw [← h_int]; field_simp
      rw [hp_inv_eq, div_eq_mul_inv]; linarith [show 0 ≤ (1 - γ) / d by positivity]
    · rw [h_frac]
      have : (1 - ((N : ℝ) + 1 - (d : ℝ) / p.toReal)) / d + (N : ℝ) * (d : ℝ)⁻¹ = p.toReal⁻¹ := by
        field_simp; ring
      linarith
  have hq₂ : (q : ℝ≥0∞)⁻¹ ≤ p⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr (by exact_mod_cast hq0))
      (ENNReal.inv_ne_top.mpr hp0), hqinv_real, ENNReal.toReal_inv]
    rcases hγ_case with h_int | h_frac
    · have hN_pos : (1 : ℝ) ≤ N := by
        have hdp_pos : 0 < (d : ℝ) / p.toReal := div_pos hd_pos hp_pos
        rw [h_int] at hdp_pos
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hdp_pos : 0 < N))
      have hp_inv_eq : p.toReal⁻¹ = (N : ℝ) / d := by rw [← h_int]; field_simp
      rw [hp_inv_eq]; exact div_le_div_of_nonneg_right (by linarith) hd_pos.le
    · rw [h_frac]
      have h1 : (1 - ((N : ℝ) + 1 - (d : ℝ) / p.toReal)) / d = p.toReal⁻¹ - (N : ℝ) / d := by
        field_simp; ring
      rw [h1]; exact sub_le_self _ (by positivity)
  obtain ⟨M_raw, hM_raw⟩ := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith N hq_gt hq₁ hq₂
    hLip hb'
  let M' := (HolderSpace.inclusionL hq_exp_eq.symm.le).comp M_raw
  let clMap : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) →
      closure (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    fun x ↦ ⟨e x.1, by
      have him : closure (Ω' : Set _) = e '' closure (Ω : Set _) := by
        change closure (e '' (Ω : Set _)) = e '' closure (Ω : Set _)
        exact (e.toHomeomorph.image_closure (Ω : Set _)).symm
      rw [him]; exact mem_image_of_mem e x.2⟩
  have hcl_lip : LipschitzWith 1 clMap := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, clMap, Subtype.dist_eq, e.dist_map, le_rfl]
  let S₁ := Wkp.compLinearIsometryEquivL (p := p) e.symm hΩ'Ω (N + 1)
  let S₂ := HolderSpace.compLipschitzL (α := γ.toNNReal) (Y := ℝ) clMap hcl_lip
  refine ⟨(S₂.comp M').comp S₁, fun u ↦ ?_⟩
  have h1 : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      M_raw (S₁ u) ⟨e x, subset_closure (⟨x, hx, rfl⟩ : e x ∈ Ω')⟩ =
        Wkp.value (N + 1) (S₁ u) (e x) := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae (hM_raw (S₁ u))] with x hx hxΩ
    exact hx ⟨x, hxΩ, rfl⟩
  have h2 := (ae_restrict_iff' Ω'.isOpen.measurableSet).1
    (Wkp.value_compLinearIsometryEquivL_ae e.symm hΩ'Ω (N + 1) u)
  have h3 : ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      Wkp.value (N + 1) (S₁ u) (e x) = Wkp.value (N + 1) u x := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae h2] with x hx hxΩ
    simpa only [e.symm_apply_apply] using hx ⟨x, hxΩ, rfl⟩
  filter_upwards [h1, h3] with x hx1 hx3 hxΩ
  change S₂ (M' (S₁ u)) ⟨x, subset_closure hxΩ⟩ = Wkp.value (N + 1) u x
  rw [HolderSpace.compLipschitzL_apply]; dsimp only [M', clMap]
  rw [ContinuousLinearMap.comp_apply, HolderSpace.inclusionL_apply]
  exact (hx1 hxΩ).trans (hx3 hxΩ)

private def liftDerivRightL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (v : E) : (E [×j]→L[ℝ] ℝ) →L[ℝ] (E [×j + 1]→L[ℝ] ℝ) :=
  let cR := (continuousMultilinearCurryRightEquiv' ℝ j E ℝ).symm
  cR.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ E) ℝ
      (E →L[ℝ] ℝ) (ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ v)))

private def holderRepL {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} {α : ℝ≥0} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ) : X →ₗ[ℝ] (E → ℝ) where
  toFun u x := by classical exact if hx : x ∈ closure (Ω : Set E) then M u ⟨x, hx⟩ else 0
  map_add' u v := by classical ext x; by_cases hx : x ∈ closure (Ω : Set E) <;> simp [hx]
  map_smul' c u := by classical ext x; by_cases hx : x ∈ closure (Ω : Set E) <;> simp [hx]

private lemma holderRepL_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} {α : ℝ≥0} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ) (u : X) {x : E}
    (hx : x ∈ closure (Ω : Set E)) :
    holderRepL M u x = M u ⟨x, hx⟩ := by
  classical exact dite_eq_left hx

private lemma continuousOn_holderRepL {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} {α : ℝ≥0} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] HolderSpace α (closure (Ω : Set E)) ℝ) (u : X) :
    ContinuousOn (holderRepL M u) (Ω : Set E) := by
  have hc : ContinuousOn (holderRepL M u) (closure (Ω : Set E)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (M u).continuous using 1
    ext x; exact holderRepL_eq_of_mem M u x.2
  exact hc.mono subset_closure

private lemma exists_sobolevHolderRepsAux {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : ℝ} (N : ℕ)
    (M : Wkp volume Ω p (N + 1) →L[ℝ]
      HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ)
    (hM : ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
      M u ⟨x, subset_closure hx⟩ = Wkp.value (N + 1) u x) :
    ∀ m : ℕ,
      let s := (N + 1) + m
      let ML : Wkp volume Ω p s →L[ℝ]
          HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ :=
        M.comp (lowerOrderAddL (N + 1) m)
      ∃ H : ∀ j ≤ m, Wkp volume Ω p s →L[ℝ]
          HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
            (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ),
        ∀ u : Wkp volume Ω p s,
          ContDiffOn ℝ m (holderRepL ML u) (Ω : Set _) ∧
          ∀ j (hj : j ≤ m), ∀ (x) (hx : x ∈ (Ω : Set _)),
            iteratedFDeriv ℝ j (holderRepL ML u) x = H j hj u ⟨x, subset_closure hx⟩
  | 0 => by
    let curry0 := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨fun j hj ↦ match j, hj with
      | 0, _ => (HolderSpace.compLeftL curry0).comp M
      | _ + 1, hj => absurd hj (by omega), fun u ↦ ⟨?_, fun j hj x hx ↦ ?_⟩⟩
    · rw [Nat.cast_zero, contDiffOn_zero]; exact continuousOn_holderRepL M u
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      ext v; simp only [iteratedFDeriv_zero_apply, ContinuousLinearMap.comp_apply,
        HolderSpace.compLeftL_apply, curry0]
      rw [holderRepL_eq_of_mem _ u (subset_closure hx)]; rfl
  | m + 1 => by
    let E₀ := EuclideanSpace ℝ (Fin d); let s' := (N + 1) + m; let s := s' + 1
    let ML' := M.comp (lowerOrderAddL (N + 1) m); let ML := M.comp (lowerOrderAddL (N + 1) (m + 1))
    obtain ⟨H_prev, hH_prev⟩ := exists_sobolevHolderRepsAux N M hM m
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let curry0 := (continuousMultilinearCurryFin0 ℝ E₀ ℝ).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    let H_cur : ∀ j ≤ m + 1, Wkp volume Ω p s →L[ℝ]
        HolderSpace γ.toNNReal (closure (Ω : Set E₀)) (E₀ [×j]→L[ℝ] ℝ) := fun j hj ↦
      match j, hj with
      | 0, _ => (HolderSpace.compLeftL curry0).comp ML
      | j' + 1, hj' =>
        ∑ i : Fin d, (HolderSpace.compLeftL (liftDerivRightL j' (b i))).comp
          ((H_prev j' (by omega)).comp (Wkp.lineDerivL (b i) s'))
    refine ⟨H_cur, fun u ↦ ?_⟩
    have hML_ae : ∀ (r : ℕ) (w : Wkp volume Ω p ((N + 1) + r)),
        (holderRepL (M.comp (lowerOrderAddL (N + 1) r)) w : E₀ → ℝ) =ᵐ[
          volume.restrict (Ω : Set E₀)] Wkp.value ((N + 1) + r) w := fun r w ↦ by
      refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
      filter_upwards [hM (lowerOrderAddL (N + 1) r w)] with x hx hxΩ
      rw [holderRepL_eq_of_mem _ w (subset_closure hxΩ), ContinuousLinearMap.comp_apply,
        hx hxΩ, value_lowerOrderAddL]
    let d_u : Fin d → Wkp volume Ω p s' := fun i ↦ Wkp.lineDerivL (b i) s' u
    let G : Fin d → E₀ → ℝ := fun i ↦ holderRepL ML' (d_u i)
    have hG_cd : ∀ i, ContDiffOn ℝ m (G i) (Ω : Set E₀) := fun i ↦ (hH_prev (d_u i)).1
    have hG_weak : ∀ i, HasWeakLineDerivOn volume Ω (holderRepL ML u) (G i) (b i) :=
      fun i ↦ ((Wkp.hasWeakLineDerivOn_lineDerivL (b i) s' u).congr_ae
        (hML_ae (m + 1) u).symm).congr_ae_deriv (hML_ae m (d_u i)).symm
    have hu_cont : ContinuousOn (holderRepL ML u) (Ω : Set E₀) := continuousOn_holderRepL ML u
    obtain ⟨hU_cd, hu_weak⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn (k := (m : ℕ∞)) hG_cd
      (hu_cont.locallyIntegrableOn Ω.isOpen.measurableSet) hG_weak
    have hu_cd : ContDiffOn ℝ (m + 1 : ℕ) (holderRepL ML u) (Ω : Set E₀) := by
      have hcast : ((m : ℕ∞) : ℕ∞ω) + 1 = ((m + 1 : ℕ) : ℕ∞ω) := by push_cast; rfl
      exact hcast ▸ hu_weak.contDiffOn_succ hu_cont hU_cd
    have hfderiv_eq : ∀ x ∈ (Ω : Set E₀),
        fderiv ℝ (holderRepL ML u) x = ∑ i, G i x • innerSL ℝ (b i) := fun x hx ↦
      hu_weak.fderiv_eq_of_continuousOn hu_cont hU_cd.continuousOn hx
    refine ⟨hu_cd, fun j hj x hx ↦ ?_⟩
    cases j with
    | zero =>
      ext v; simp only [H_cur, iteratedFDeriv_zero_apply, ContinuousLinearMap.comp_apply,
        HolderSpace.compLeftL_apply, curry0]
      rw [holderRepL_eq_of_mem ML u (subset_closure hx)]; rfl
    | succ j' =>
      have hj'_le : j' ≤ m := by omega
      have hev : fderiv ℝ (holderRepL ML u) =ᶠ[𝓝 x] fun y ↦ ∑ i, G i y • innerSL ℝ (b i) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(Ω : Set E₀), Ω.isOpen.mem_nhds hx, fun y hy ↦ hfderiv_eq y hy⟩
      have hT_cd : ∀ i ∈ Finset.univ, ContDiffAt ℝ j'
          (fun y ↦ ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b i)) (G i y)) x :=
        fun i _ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b i))).contDiff.contDiffAt.comp
          x (((hG_cd i).contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj'_le))
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        (hev.iteratedFDeriv ℝ j').eq_of_nhds,
        show (fun y ↦ ∑ i, G i y • innerSL ℝ (b i)) =
          fun y ↦ ∑ i, ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b i)) (G i y) from rfl,
        iteratedFDeriv_fun_sum_apply hT_cd, map_sum]
      simp only [H_cur, FunLike.coe_sum, Finset.sum_apply, HolderSpace.sum_apply,
        ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let ts := ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (b i))
      have hcomp : (fun y ↦ ts (G i y)) = ts ∘ G i := rfl
      rw [hcomp, ts.iteratedFDeriv_comp_left
        (((hG_cd i).contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj'_le)) le_rfl,
        (hH_prev (d_u i)).2 j' hj'_le x hx]
      simp only [HolderSpace.compLeftL_apply, liftDerivRightL, ts]; rfl

/-- **Higher-order Sobolev–Morrey embedding into `C^{m,γ}` on bounded open `C¹` domains.**
For `2 ≤ d`, `1 ≤ p < ∞`, and `d / p < k`, putting `m := k - 1 - ⌊d / p⌋₊`, there exist a
linear representative map `rep : W^{k,p}(Ω) →ₗ[ℝ] (ℝᵈ → ℝ)` and continuous linear derivative
embeddings `H_j : W^{k,p}(Ω) →L[ℝ] HolderSpace γ.toNNReal (closure Ω) (ℝᵈ [×j]→L[ℝ] ℝ)` for
every `j ≤ m`, with a uniform constant `C > 0`, valid for every `γ ∈ (0, 1)` when `d / p ∈ ℕ` and
for `γ ≤ ⌊d / p⌋ + 1 - d / p` when `d / p ∉ ℕ`. -/
theorem exists_contDiffOn_holderOnWith_of_hasC1Boundary {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : EllipticPDE.HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {k : ℕ} (hk : (d : ℝ) / p.toReal < (k : ℝ))
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hγ_le : (d : ℝ) / p.toReal ∉ Set.range ((↑) : ℕ → ℝ) →
      γ ≤ ⌊(d : ℝ) / p.toReal⌋ + 1 - (d : ℝ) / p.toReal) :
    let m : ℕ := k - 1 - Nat.floor ((d : ℝ) / p.toReal)
    ∃ (rep : Wkp volume Ω p k →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
      (H : ∀ j ≤ m, Wkp volume Ω p k →L[ℝ]
        HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ)),
      ∃ C > 0, ∀ u : Wkp volume Ω p k,
        rep u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Wkp.value k u ∧
        ContDiffOn ℝ m (rep u) (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∀ j (hj : j ≤ m),
          (∀ (x) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
            iteratedFDeriv ℝ j (rep u) x = H j hj u ⟨x, subset_closure hx⟩) ∧
          HolderOnWith (C * ‖u‖).toNNReal γ.toNNReal (iteratedFDeriv ℝ j (rep u))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
          ‖H j hj u‖ ≤ C * ‖u‖ := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  set r₀ : ℝ := (d : ℝ) / p.toReal; set N : ℕ := Nat.floor r₀
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (Nat.cast_nonneg d) hp_pos.le
  have hN_le_r₀ : (N : ℝ) ≤ r₀ := Nat.floor_le hr₀_nn
  have hk_ge : N + 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_lt.mp (hN_le_r₀.trans_lt hk))
  obtain ⟨m, rfl⟩ : ∃ m, k = (N + 1) + m := ⟨k - 1 - N, by omega⟩
  dsimp only; rw [show (N + 1) + m - 1 - N = m by omega]
  let γ₀ : ℝ := if r₀ ∈ Set.range ((↑) : ℕ → ℝ) then γ else (N : ℝ) + 1 - r₀
  have hγ₀_pos : 0 < γ₀ := by
    dsimp only [γ₀]; split_ifs with hr
    · exact hγ₀
    · linarith [Nat.lt_floor_add_one r₀]
  have hγ₀_lt : γ₀ < 1 := by
    dsimp only [γ₀]; split_ifs with hr
    · exact hγ₁
    · linarith [lt_of_le_of_ne hN_le_r₀ fun h ↦ hr ⟨N, h⟩]
  have hγ_le_γ₀ : γ.toNNReal ≤ γ₀.toNNReal := by
    refine Real.toNNReal_le_toNNReal ?_
    dsimp only [γ₀]; split_ifs with hr
    · exact le_rfl
    · simpa only [N, r₀, ← natCast_floor_eq_intCast_floor (R := ℝ) hr₀_nn] using hγ_le hr
  have hγ₀_case : (r₀ = N) ∨ (γ₀ = (N : ℝ) + 1 - r₀) := by
    dsimp only [γ₀]; split_ifs with hr
    · left; rcases hr with ⟨n, hn⟩
      rw [← hn]; simp only [N, ← hn, Nat.floor_natCast]
    · right; rfl
  obtain ⟨M₀, hM₀⟩ := exists_base_morreyL_of_hasC1Boundary hd hΩ_bdd hΩ hp_top hγ₀_pos hγ₀_lt
    hγ₀_case
  obtain ⟨H₀, hH₀⟩ := exists_sobolevHolderRepsAux N M₀ hM₀ m
  have : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_iff_compactSpace.mp hΩ_bdd.isCompact_closure
  let H : ∀ j ≤ m, Wkp volume Ω p ((N + 1) + m) →L[ℝ]
      HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ) := fun j hj ↦
    (HolderSpace.inclusionL hγ_le_γ₀).comp (H₀ j hj)
  let rep := holderRepL (M₀.comp (lowerOrderAddL (N + 1) m))
  let C : ℝ := 1 + ∑ j : Fin (m + 1), ‖H j.1 (Nat.lt_succ_iff.mp j.2)‖
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine ⟨rep, H, C, hC, fun u ↦ ⟨?_, (hH₀ u).1, fun j hj ↦ ?_⟩⟩
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hM₀ (lowerOrderAddL (N + 1) m u)] with x hx hxΩ
    rw [holderRepL_eq_of_mem _ u (subset_closure hxΩ), ContinuousLinearMap.comp_apply,
      hx hxΩ, value_lowerOrderAddL]
  · have heq : ∀ (x) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        iteratedFDeriv ℝ j (rep u) x = H j hj u ⟨x, subset_closure hx⟩ := fun x hx ↦ by
      rw [(hH₀ u).2 j hj x hx]
      exact (HolderSpace.inclusionL_apply hγ_le_γ₀ (H₀ j hj u) ⟨x, subset_closure hx⟩).symm
    have hnorm : ‖H j hj u‖ ≤ C * ‖u‖ := by
      have hHle : ‖H j hj‖ ≤ C := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin (m + 1) ↦ ‖H i.1 (Nat.lt_succ_iff.mp i.2)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (⟨j, Nat.lt_succ_iff.mpr hj⟩ : Fin (m + 1)))
        linarith
      exact ((H j hj).le_opNorm u).trans (mul_le_mul_of_nonneg_right hHle (norm_nonneg u))
    refine ⟨heq, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, hnorm⟩
    rw [heq x hx, heq y hy]
    have h1 := (H j hj u).holderWith_nnnorm.dist_le ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
    rw [Subtype.dist_eq] at h1; rw [Real.coe_toNNReal _ (mul_nonneg hC.le (norm_nonneg u))]
    exact h1.trans (mul_le_mul_of_nonneg_right (by simpa using hnorm) (by positivity))

end SobolevEmbeddings

end TauCeti.Wkp

/-! ### Section 3: Sobolev inequalities and ball witness on bounded open `C¹` domains -/

namespace EllipticPDE

open TauCeti

/-- **Sobolev inequality into `L^q` on bounded open `C¹` domains.** For `2 ≤ d`, `1 ≤ p < ∞`,
and `k < d / p`, there exists `C > 0` such that every `u ∈ W^{k,p}(Ω)` satisfies
`MemLp (Wkp.value k u) q (volume.restrict Ω)` and `‖u‖_{L^q(Ω)} ≤ C ‖u‖_{W^{k,p}(Ω)}` for
`1/q = 1/p - k/d`. -/
theorem sobolev_embedding_lp_of_hasC1Boundary {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {k : ℕ} (hk : (k : ℝ) < (d : ℝ) / p.toReal) :
    let q : ℝ≥0∞ := ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)
    ∃ C > 0, ∀ u : Wkp volume Ω p k,
      MemLp (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      eLpNorm (Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨_, hq1, _⟩ := Wkp.lp_exp_subcritical hd hp_top hk
  have : Fact (1 ≤ ENNReal.ofReal ((p.toReal⁻¹ - (k : ℝ) / d)⁻¹)) := ⟨hq1⟩
  obtain ⟨T, hT⟩ := Wkp.exists_lpEmbeddingL_of_hasC1Boundary hd hΩ_bdd hΩ hp_top hk
  refine ⟨max 1 ‖T‖, by positivity, fun u ↦ ⟨(Lp.memLp (T u)).ae_eq (hT u), ?_⟩⟩
  rw [eLpNorm_congr_ae (hT u).symm, ← MeasureTheory.Lp.eNorm_def (T u), ← ofReal_norm (T u),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((T.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)))

/-- **Full Sobolev–Morrey embedding into `C^{m,γ}` on bounded open `C¹` domains.** For `2 ≤ d`,
`1 ≤ p < ∞`, and `d / p < k`, putting `m := k - 1 - ⌊d / p⌋₊`, handles both the non-integer
exponent `γ = ⌊d / p⌋ + 1 - d / p` when `d / p ∉ ℕ` and every `γ ∈ (0, 1)` when `d / p ∈ ℕ`,
producing a linear representative `rep` and continuous linear derivative embeddings `H_j` for
`j ≤ m` with a uniform constant `C > 0`. -/
theorem sobolev_embedding_holder_of_hasC1Boundary {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ : HasC1Boundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {k : ℕ} (hk : (d : ℝ) / p.toReal < (k : ℝ))
    {γ : ℝ}
    (hγ : ((d : ℝ) / p.toReal ∉ Set.range ((↑) : ℕ → ℝ) ∧
        γ = ⌊(d : ℝ) / p.toReal⌋ + 1 - (d : ℝ) / p.toReal) ∨
      ((d : ℝ) / p.toReal ∈ Set.range ((↑) : ℕ → ℝ) ∧ γ ∈ Set.Ioo (0 : ℝ) 1)) :
    let m : ℕ := k - 1 - Nat.floor ((d : ℝ) / p.toReal)
    ∃ (rep : Wkp volume Ω p k →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
      (H : ∀ j ≤ m, Wkp volume Ω p k →L[ℝ]
        HolderSpace γ.toNNReal (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
          (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ)),
      ∃ C > 0, ∀ u : Wkp volume Ω p k,
        rep u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Wkp.value k u ∧
        ContDiffOn ℝ m (rep u) (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∀ j (hj : j ≤ m),
          (∀ (x) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))),
            iteratedFDeriv ℝ j (rep u) x = H j hj u ⟨x, subset_closure hx⟩) ∧
          ‖H j hj u‖ ≤ C * ‖u‖ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  have hr₀_nn : 0 ≤ (d : ℝ) / p.toReal := by positivity
  have hγ_bounds : 0 < γ ∧ γ < 1 ∧ ((d : ℝ) / p.toReal ∉ Set.range ((↑) : ℕ → ℝ) →
      γ ≤ ⌊(d : ℝ) / p.toReal⌋ + 1 - (d : ℝ) / p.toReal) := by
    rcases hγ with ⟨hnot, rfl⟩ | ⟨hin, hIoo⟩
    · have hfl : (Nat.floor ((d : ℝ) / p.toReal) : ℝ) = ⌊(d : ℝ) / p.toReal⌋ :=
        natCast_floor_eq_intCast_floor hr₀_nn
      have hlt : (Nat.floor ((d : ℝ) / p.toReal) : ℝ) < (d : ℝ) / p.toReal :=
        lt_of_le_of_ne (Nat.floor_le hr₀_nn) fun h ↦ hnot ⟨_, h⟩
      have hlt1 := Nat.lt_floor_add_one ((d : ℝ) / p.toReal)
      rw [hfl] at hlt hlt1; exact ⟨by linarith, by linarith, fun _ ↦ le_rfl⟩
    · exact ⟨hIoo.1, hIoo.2, fun hnot ↦ absurd hin hnot⟩
  obtain ⟨rep, H, C, hC, hspec⟩ := Wkp.exists_contDiffOn_holderOnWith_of_hasC1Boundary
    hd hΩ_bdd hΩ hp_top hk hγ_bounds.1 hγ_bounds.2.1 hγ_bounds.2.2
  exact ⟨rep, H, C, hC, fun u ↦
    ⟨(hspec u).1, (hspec u).2.1, fun j hj ↦ ⟨((hspec u).2.2 j hj).1, ((hspec u).2.2 j hj).2.2⟩⟩⟩

/-- Concrete witness on Euclidean balls: for any ball `B = ball c R` (`R > 0`), `B` has `C¹`
boundary, `W^{1,2}(B)` embeds boundedly into `L⁶(B)` in dimension `3`, and `W^{2,2}(B)` embeds
boundedly into `C^{0,γ}(closure B)` for every `γ ∈ (0, 1)` in dimension `2`. -/
theorem ball_sobolev_witness {R : ℝ} (hR : 0 < R)
    (c₃ : EuclideanSpace ℝ (Fin 3)) (c₂ : EuclideanSpace ℝ (Fin 2)) :
    HasC1Boundary (ball c₃ R) ∧
      (∃ C > 0, ∀ u : Wkp volume ⟨ball c₃ R, isOpen_ball⟩ 2 1,
        MemLp (Wkp.value 1 u : EuclideanSpace ℝ (Fin 3) → ℝ) 6
          (volume.restrict (ball c₃ R)) ∧
        eLpNorm (Wkp.value 1 u : EuclideanSpace ℝ (Fin 3) → ℝ) 6
          (volume.restrict (ball c₃ R)) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∃ (rep : Wkp volume ⟨ball c₂ R, isOpen_ball⟩ 2 2 →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 2) → ℝ))
          (H : Wkp volume ⟨ball c₂ R, isOpen_ball⟩ 2 2 →L[ℝ]
            HolderSpace γ.toNNReal (closure (ball c₂ R))
              (EuclideanSpace ℝ (Fin 2) [×0]→L[ℝ] ℝ)),
          ∃ C > 0, ∀ u,
            rep u =ᵐ[volume.restrict (ball c₂ R)] Wkp.value 2 u ∧
            ContinuousOn (rep u) (ball c₂ R) ∧
            (∀ (x) (hx : x ∈ ball c₂ R),
              iteratedFDeriv ℝ 0 (rep u) x = H u ⟨x, subset_closure hx⟩) ∧
            ‖H u‖ ≤ C * ‖u‖) := by
  have hc₃ : HasC1Boundary (ball c₃ R) := hasC1Boundary_ball c₃ hR
  have hlp := sobolev_embedding_lp_of_hasC1Boundary (d := 3) (by omega)
    (Ω := ⟨ball c₃ R, isOpen_ball⟩) isBounded_ball hc₃ (p := 2) (by norm_num) (k := 1)
    (by norm_num)
  rw [show ENNReal.ofReal (((2 : ℝ≥0∞).toReal⁻¹ - (1 : ℕ) / (3 : ℕ))⁻¹) = 6 by norm_num] at hlp
  refine ⟨hc₃, hlp, fun γ hγ ↦ ?_⟩
  obtain ⟨rep, H, C, hC, hspec⟩ := sobolev_embedding_holder_of_hasC1Boundary (d := 2)
    (by omega) (Ω := ⟨ball c₂ R, isOpen_ball⟩) isBounded_ball (hasC1Boundary_ball c₂ hR)
    (p := 2) (by norm_num) (k := 2) (by norm_num) (Or.inr ⟨⟨1, by norm_num⟩, hγ⟩)
  have hm0 : 2 - 1 - Nat.floor (((2 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal) = 0 := by norm_num
  refine ⟨rep, H 0 (by omega), C, hC, fun u ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hspec u; rw [hm0, Nat.cast_zero, contDiffOn_zero] at h2
  exact ⟨h1, h2, (h3 0 (by omega)).1, (h3 0 (by omega)).2⟩

end EllipticPDE

end
