/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.Cracktip
public import PaperLib.Topology.Hyperspace.CompactLimits

import PaperLib.Analysis.MumfordShah.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Blow-Up Limits and Symmetry Equivalence for Planar Mumford–Shah Pairs

Symmetry equivalence of planar Mumford–Shah pairs under complex rotations, sign flips, vertical
shifts, and almost-everywhere modifications, together with Kuratowski convergence of closed planar
sets and blow-up limits of admissible Mumford–Shah pairs.

## Main declarations

- `MeasureTheory.IsMSPairSymmEquiv`: equivalence of planar pairs `(u₁, K₁)` and `(u₂, K₂)`
  up to planar rotation `ζ` (`‖ζ‖ = 1`), sign flip `σ` (`|σ| = 1`), additive constant `c`,
  and almost-everywhere modification on `K₂ᶜ`, with reflexivity, symmetry, transitivity, and
  preservation of `IsMSAdmissible` and `IsAbsoluteGlobalMinimizer`.
- `MeasureTheory.isAbsoluteGlobalMinimizer_cracktip_of_symmEquiv` and
  `MeasureTheory.isAbsoluteGlobalMinimizer_cracktip_of_exists_symm`: transferring absolute global
  minimality from any symmetry-equivalent pair to `(cracktipFun, cracktipSet)`.
- `MeasureTheory.KuratowskiLim`: Kuratowski convergence of sequences of planar sets via
  `TopologicalSpace.seqSetLiminf` and `TopologicalSpace.seqSetLimsup`, proving the sequential
  characterization (`kuratowskiLim_iff_exists_tendsto`), closedness (`KuratowskiLim.isClosed`),
  eventual avoidance of compact subsets of its complement
  (`KuratowskiLim.eventually_subset_compl_of_isCompact`), eventual congruence
  (`KuratowskiLim.congr_eventually`), and preservation of constant closed sets and rescaled
  cracktip sets (`kuratowskiLim_const`, `kuratowskiLim_cracktipSet_rescale`).
- `MeasureTheory.IsMSBlowUp`: blow-up limit of a planar Mumford–Shah pair `(u, K)` at center `p`
  via Kuratowski convergence of rescaled crack sets and `L²_loc` convergence modulo connected-open
  constants on compact subsets of the complementary open domain.
- Positive and negative witnesses: `isMSBlowUp_cracktip_zero`, `isMSBlowUp_const_empty`,
  `isMSPairSymmEquiv_cracktip_neg`, `not_isMSPairSymmEquiv_empty_unitSegment`,
  `not_kuratowskiLim_empty_cracktipSet`, `not_isMSBlowUp_const_empty_cracktip`.
-/

public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Symmetry equivalence for planar Mumford–Shah pairs -/

private noncomputable def unitMulAffineIsometryEquiv {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ℂ ≃ᵃⁱ[ℝ] ℂ :=
  LinearIsometryEquiv.toAffineIsometryEquiv
    { toFun := fun z ↦ ζ * z
      invFun := fun w ↦ ζ⁻¹ * w
      left_inv := fun z ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, inv_mul_cancel₀ hζ0]
      right_inv := fun w ↦ by
        have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
        simp [← mul_assoc, mul_inv_cancel₀ hζ0]
      map_add' := fun z₁ z₂ ↦ mul_add ζ z₁ z₂
      map_smul' := fun r z ↦ by simp [Complex.real_smul, mul_left_comm]
      norm_map' := fun z ↦ by simp [hζ] }

private theorem measurePreserving_unitMul {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    MeasurePreserving (unitMulAffineIsometryEquiv hζ) volume volume :=
  (unitMulAffineIsometryEquiv hζ).linearIsometryEquiv.measurePreserving

/-- Symmetry equivalence between two planar Mumford–Shah pairs `(u₁, K₁)` and `(u₂, K₂)`:
there exist a unit complex rotation `ζ` (`‖ζ‖ = 1`), an additive constant `c`, and a sign `σ`
(`|σ| = 1`) such that `K₂ = {z | ζ * z ∈ K₁}` and `u₂(z) = σ * u₁(ζ * z) + c` almost
everywhere on `K₂ᶜ`. -/
def IsMSPairSymmEquiv (u₁ : ℂ → ℝ) (K₁ : Set ℂ) (u₂ : ℂ → ℝ) (K₂ : Set ℂ) :
    Prop :=
  ∃ (ζ : ℂ) (c σ : ℝ), ‖ζ‖ = 1 ∧ |σ| = 1 ∧ K₂ = {z | ζ * z ∈ K₁} ∧
    u₂ =ᵐ[volume.restrict K₂ᶜ] fun z ↦ σ * u₁ (ζ * z) + c

/-- Definitional unfolding of `MeasureTheory.IsMSPairSymmEquiv`. -/
theorem isMSPairSymmEquiv_def (u₁ : ℂ → ℝ) (K₁ : Set ℂ) (u₂ : ℂ → ℝ)
    (K₂ : Set ℂ) :
    IsMSPairSymmEquiv u₁ K₁ u₂ K₂ ↔
      ∃ (ζ : ℂ) (c σ : ℝ), ‖ζ‖ = 1 ∧ |σ| = 1 ∧ K₂ = {z | ζ * z ∈ K₁} ∧
        u₂ =ᵐ[volume.restrict K₂ᶜ] fun z ↦ σ * u₁ (ζ * z) + c := Iff.rfl

section PairSymmEquiv

variable {u u₁ u₂ u₃ : ℂ → ℝ} {K K₁ K₂ K₃ : Set ℂ}

theorem isMSPairSymmEquiv_iff :
    IsMSPairSymmEquiv u₁ K₁ u₂ K₂ ↔
      ∃ (ζ : ℂ) (c σ : ℝ), ‖ζ‖ = 1 ∧ |σ| = 1 ∧ K₂ = {z | ζ * z ∈ K₁} ∧
        u₂ =ᵐ[volume.restrict K₂ᶜ] fun z ↦ σ * u₁ (ζ * z) + c := Iff.rfl

@[simp]
theorem isMSPairSymmEquiv_refl (u : ℂ → ℝ) (K : Set ℂ) : IsMSPairSymmEquiv u K u K :=
  ⟨1, 0, 1, norm_one, abs_one, by ext z; simp, by simp⟩

/-- Symmetry of `MeasureTheory.IsMSPairSymmEquiv`. -/
theorem IsMSPairSymmEquiv.symm (h : IsMSPairSymmEquiv u₁ K₁ u₂ K₂) :
    IsMSPairSymmEquiv u₂ K₂ u₁ K₁ := by
  obtain ⟨ζ, c, σ, hζ, hσ, hK, hu⟩ := isMSPairSymmEquiv_iff.1 h
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hζinv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  have hσsq : σ * σ = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> ring
  have hK' : K₁ = {w | ζ⁻¹ * w ∈ K₂} := by
    ext w
    simp only [mem_ofPred_eq, hK, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  let e : ℂ ≃ᵃⁱ[ℝ] ℂ := unitMulAffineIsometryEquiv hζinv
  have he_pre : e ⁻¹' K₂ᶜ = K₁ᶜ := by
    ext w
    change ζ⁻¹ * w ∉ K₂ ↔ w ∉ K₁
    simp only [hK', mem_ofPred_eq]
  have hmp : MeasurePreserving e (volume.restrict K₁ᶜ) (volume.restrict K₂ᶜ) := by
    rw [← he_pre]
    exact (measurePreserving_unitMul hζinv).restrict_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding K₂ᶜ
  have hu' : u₁ =ᵐ[volume.restrict K₁ᶜ] fun w ↦ σ * u₂ (ζ⁻¹ * w) + -(σ * c) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hu] with w hw
    change u₂ (ζ⁻¹ * w) = σ * u₁ (ζ * (ζ⁻¹ * w)) + c at hw
    rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul] at hw
    rw [hw]
    calc u₁ w = (σ * σ) * u₁ w := by rw [hσsq, one_mul]
      _ = σ * (σ * u₁ w + c) + -(σ * c) := by ring
  exact isMSPairSymmEquiv_iff.2 ⟨ζ⁻¹, -(σ * c), σ, hζinv, hσ, hK', hu'⟩

/-- Transitivity of `MeasureTheory.IsMSPairSymmEquiv`. -/
theorem IsMSPairSymmEquiv.trans (h₁₂ : IsMSPairSymmEquiv u₁ K₁ u₂ K₂)
    (h₂₃ : IsMSPairSymmEquiv u₂ K₂ u₃ K₃) : IsMSPairSymmEquiv u₁ K₁ u₃ K₃ := by
  obtain ⟨ζ₁, c₁, σ₁, hζ₁, hσ₁, hK₁₂, hu₁₂⟩ :=
    isMSPairSymmEquiv_iff.1 h₁₂
  obtain ⟨ζ₂, c₂, σ₂, hζ₂, hσ₂, hK₂₃, hu₂₃⟩ :=
    isMSPairSymmEquiv_iff.1 h₂₃
  have hζ : ‖ζ₁ * ζ₂‖ = 1 := by rw [norm_mul, hζ₁, hζ₂, one_mul]
  have hσ : |σ₂ * σ₁| = 1 := by rw [abs_mul, hσ₂, hσ₁, one_mul]
  have hK : K₃ = {z | (ζ₁ * ζ₂) * z ∈ K₁} := by
    ext z; simp only [hK₂₃, hK₁₂, mem_ofPred_eq, mul_assoc]
  let e₂ : ℂ ≃ᵃⁱ[ℝ] ℂ := unitMulAffineIsometryEquiv hζ₂
  have he₂_pre : e₂ ⁻¹' K₂ᶜ = K₃ᶜ := by
    ext z
    change ζ₂ * z ∉ K₂ ↔ z ∉ K₃
    simp only [hK₂₃, mem_ofPred_eq]
  have hmp : MeasurePreserving e₂ (volume.restrict K₃ᶜ) (volume.restrict K₂ᶜ) := by
    rw [← he₂_pre]
    exact (measurePreserving_unitMul hζ₂).restrict_preimage_emb
      e₂.toHomeomorph.toMeasurableEquiv.measurableEmbedding K₂ᶜ
  have hu : u₃ =ᵐ[volume.restrict K₃ᶜ]
      fun z ↦ (σ₂ * σ₁) * u₁ ((ζ₁ * ζ₂) * z) + (σ₂ * c₁ + c₂) := by
    filter_upwards [hu₂₃, hmp.quasiMeasurePreserving.ae_eq_comp hu₁₂]
      with z hz₂₃ hz₁₂
    change u₂ (ζ₂ * z) = σ₁ * u₁ (ζ₁ * (ζ₂ * z)) + c₁ at hz₁₂
    have harg : ζ₁ * (ζ₂ * z) = (ζ₁ * ζ₂) * z := (mul_assoc ζ₁ ζ₂ z).symm
    rw [hz₂₃, hz₁₂, harg]
    ring
  exact isMSPairSymmEquiv_iff.2
    ⟨ζ₁ * ζ₂, σ₂ * c₁ + c₂, σ₂ * σ₁, hζ, hσ, hK, hu⟩

/-- Symmetry equivalence preserves Mumford–Shah admissibility. -/
theorem IsMSPairSymmEquiv.isMSAdmissible (heq : IsMSPairSymmEquiv u₁ K₁ u₂ K₂)
    (h₁ : IsMSAdmissible u₁ K₁) : IsMSAdmissible u₂ K₂ := by
  obtain ⟨ζ, c, σ, hζ, hσ, hK, hu⟩ := isMSPairSymmEquiv_iff.1 heq
  have hKeq : (unitMulAffineIsometryEquiv hζ) ⁻¹' K₁ = K₂ := by
    rw [hK]; rfl
  have hadm1 : IsMSAdmissible (u₁ ∘ unitMulAffineIsometryEquiv hζ) K₂ := by
    rw [← hKeq]
    exact h₁.comp_affineIsometryEquiv (unitMulAffineIsometryEquiv hζ)
  have hadm2 : IsMSAdmissible (fun z ↦ σ * u₁ (ζ * z) + c) K₂ :=
    (hadm1.smul_sign hσ).add_const c
  exact hadm2.congr_ae hu.symm

/-- Symmetry equivalence preserves Mumford–Shah admissibility in both directions. -/
theorem IsMSPairSymmEquiv.isMSAdmissible_iff (heq : IsMSPairSymmEquiv u₁ K₁ u₂ K₂) :
    IsMSAdmissible u₁ K₁ ↔ IsMSAdmissible u₂ K₂ :=
  ⟨fun h₁ ↦ heq.isMSAdmissible h₁, fun h₂ ↦ heq.symm.isMSAdmissible h₂⟩

/-- Symmetry equivalence preserves absolute global minimizers of the planar Mumford–Shah
functional. -/
theorem IsMSPairSymmEquiv.isAbsoluteGlobalMinimizer (heq : IsMSPairSymmEquiv u₁ K₁ u₂ K₂)
    (h₁ : IsAbsoluteGlobalMinimizer u₁ K₁) : IsAbsoluteGlobalMinimizer u₂ K₂ := by
  obtain ⟨ζ, c, σ, hζ, hσ, hK, hu⟩ := isMSPairSymmEquiv_iff.1 heq
  have hmin1 : IsAbsoluteGlobalMinimizer (fun z ↦ u₁ (ζ * z)) K₂ := by
    rw [hK]
    exact h₁.comp_unitMul hζ
  exact ((hmin1.smul_sign hσ).add_const c).congr_ae hu.symm

/-- Symmetry equivalence preserves absolute global minimizers in both directions. -/
theorem IsMSPairSymmEquiv.isAbsoluteGlobalMinimizer_iff
    (heq : IsMSPairSymmEquiv u₁ K₁ u₂ K₂) :
    IsAbsoluteGlobalMinimizer u₁ K₁ ↔ IsAbsoluteGlobalMinimizer u₂ K₂ :=
  ⟨fun h₁ ↦ heq.isAbsoluteGlobalMinimizer h₁,
    fun h₂ ↦ heq.symm.isAbsoluteGlobalMinimizer h₂⟩

/-- If `(u, K)` is an absolute global minimizer symmetry-equivalent to
`(cracktipFun, cracktipSet)`, then `(cracktipFun, cracktipSet)` is an absolute global
minimizer. -/
theorem isAbsoluteGlobalMinimizer_cracktip_of_symmEquiv (h : IsAbsoluteGlobalMinimizer u K)
    (heq : IsMSPairSymmEquiv u K cracktipFun cracktipSet) :
    IsAbsoluteGlobalMinimizer cracktipFun cracktipSet :=
  heq.isAbsoluteGlobalMinimizer h

/-- Direct symmetry transfer to `(cracktipFun, cracktipSet)` from explicit rotation, vertical
shift, and sign-flip witnesses. -/
theorem isAbsoluteGlobalMinimizer_cracktip_of_exists_symm (h : IsAbsoluteGlobalMinimizer u K)
    (hrot : ∃ (ζ : ℂ) (c σ : ℝ), ‖ζ‖ = 1 ∧ |σ| = 1 ∧
      cracktipSet = {z | ζ * z ∈ K} ∧
      cracktipFun =ᵐ[volume.restrict cracktipSetᶜ] fun z ↦ σ * u (ζ * z) + c) :
    IsAbsoluteGlobalMinimizer cracktipFun cracktipSet :=
  isAbsoluteGlobalMinimizer_cracktip_of_symmEquiv h (isMSPairSymmEquiv_iff.2 hrot)

end PairSymmEquiv

/-! ### Kuratowski convergence of planar sets and blow-up limits -/

/-- **Kuratowski convergence** of a sequence of planar sets `Kseq : ℕ → Set ℂ` to
`KLim : Set ℂ`: both the Kuratowski sequential lower limit `TopologicalSpace.seqSetLiminf Kseq`
and upper limit `TopologicalSpace.seqSetLimsup Kseq` equal `KLim`. -/
def KuratowskiLim (Kseq : ℕ → Set ℂ) (KLim : Set ℂ) : Prop :=
  TopologicalSpace.seqSetLiminf Kseq = KLim ∧ TopologicalSpace.seqSetLimsup Kseq = KLim

/-- Definitional unfolding of `MeasureTheory.KuratowskiLim`. -/
theorem kuratowskiLim_def (Kseq : ℕ → Set ℂ) (KLim : Set ℂ) :
    KuratowskiLim Kseq KLim ↔
      TopologicalSpace.seqSetLiminf Kseq = KLim ∧
        TopologicalSpace.seqSetLimsup Kseq = KLim :=
  Iff.rfl

section Kuratowski

variable {Kseq Kseq₁ Kseq₂ : ℕ → Set ℂ} {K KLim C : Set ℂ}

theorem kuratowskiLim_iff :
    KuratowskiLim Kseq KLim ↔
      TopologicalSpace.seqSetLiminf Kseq = KLim ∧
        TopologicalSpace.seqSetLimsup Kseq = KLim :=
  Iff.rfl

/-- Sequential and subsequential characterization of `MeasureTheory.KuratowskiLim`. -/
theorem kuratowskiLim_iff_exists_tendsto {Kseq : ℕ → Set ℂ} {KLim : Set ℂ} :
    KuratowskiLim Kseq KLim ↔
      (∀ z ∈ KLim,
        ∃ x : ℕ → ℂ, (∀ᶠ n in Filter.atTop, x n ∈ Kseq n) ∧
          Filter.Tendsto x Filter.atTop (𝓝 z)) ∧
        (∀ z : ℂ, (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ℕ → ℂ,
          (∀ k, x k ∈ Kseq (φ k)) ∧ Filter.Tendsto x Filter.atTop (𝓝 z)) → z ∈ KLim) := by
  constructor
  · intro h
    refine ⟨fun z hz ↦ ?_, fun z ⟨φ, hφ, x, hxmem, hxt⟩ ↦ ?_⟩
    · rw [← h.1] at hz
      obtain ⟨x, hxt, hxmem⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1 hz
      exact ⟨x, hxmem, hxt⟩
    · rw [← h.2]
      exact TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2 ⟨φ, x, hφ, hxt, hxmem⟩
  · rintro ⟨h1, h2⟩
    have hinf : KLim ⊆ TopologicalSpace.seqSetLiminf Kseq := fun z hz ↦
      let ⟨x, hxmem, hxt⟩ := h1 z hz
      TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2 ⟨x, hxt, hxmem⟩
    have hsup : TopologicalSpace.seqSetLimsup Kseq ⊆ KLim := fun z hz ↦
      let ⟨φ, x, hφ, hxt, hxmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hz
      h2 z ⟨φ, hφ, x, hxmem, hxt⟩
    exact ⟨subset_antisymm
      ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup Kseq).trans hsup) hinf,
      subset_antisymm hsup
        (hinf.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup Kseq))⟩

/-- Every Kuratowski limit of planar sets is closed. -/
theorem KuratowskiLim.isClosed (h : KuratowskiLim Kseq KLim) : IsClosed KLim :=
  h.2 ▸ TopologicalSpace.isClosed_seqSetLimsup Kseq

/-- Any compact subset of the complement of a Kuratowski limit is eventually disjoint from the
approximating sequence. -/
theorem KuratowskiLim.eventually_subset_compl_of_isCompact (h : KuratowskiLim Kseq KLim)
    (hC : IsCompact C) (hCK : C ⊆ KLimᶜ) : ∀ᶠ n in Filter.atTop, C ⊆ (Kseq n)ᶜ := by
  by_contra hnot
  have hfreq : ∃ᶠ n in Filter.atTop, ∃ x ∈ C, x ∈ Kseq n := by
    refine (not_eventually.1 hnot).mono fun n hn ↦ ?_
    rw [not_subset] at hn
    obtain ⟨x, hxC, hxK⟩ := hn
    exact ⟨x, hxC, not_not.1 hxK⟩
  obtain ⟨φ, hφ_mono, hφ_sat⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose x hxC hxK using hφ_sat
  obtain ⟨z, hzC, ψ, hψ_mono, hz_tend⟩ := hC.isSeqCompact hxC
  have hzK : z ∈ KLim := h.2 ▸ TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
    ⟨φ ∘ ψ, x ∘ ψ, hφ_mono.comp hψ_mono, hz_tend, fun k ↦ hxK (ψ k)⟩
  exact hCK hzC hzK

/-- A constant sequence of a closed planar set Kuratowski-converges to itself. -/
theorem kuratowskiLim_const (hK : IsClosed K) : KuratowskiLim (fun _ ↦ K) K :=
  ⟨by rw [TopologicalSpace.seqSetLiminf_const, hK.closure_eq],
    by rw [TopologicalSpace.seqSetLimsup_const, hK.closure_eq]⟩

/-- Kuratowski convergence is invariant under eventual equality of the set sequence. -/
theorem KuratowskiLim.congr_eventually (h : KuratowskiLim Kseq₁ KLim)
    (heq : ∀ᶠ n in Filter.atTop, Kseq₁ n = Kseq₂ n) : KuratowskiLim Kseq₂ KLim :=
  ⟨subset_antisymm
    ((TopologicalSpace.seqSetLiminf_mono (heq.mono fun _ h ↦ h.symm.subset)).trans h.1.le)
    (h.1.symm.le.trans (TopologicalSpace.seqSetLiminf_mono (heq.mono fun _ h ↦ h.subset))),
  subset_antisymm
    ((TopologicalSpace.seqSetLimsup_mono (heq.mono fun _ h ↦ h.symm.subset)).trans h.2.le)
    (h.2.symm.le.trans (TopologicalSpace.seqSetLimsup_mono (heq.mono fun _ h ↦ h.subset)))⟩

/-- Kuratowski convergence is invariant under pointwise equality of the set sequence. -/
theorem KuratowskiLim.congr (h : KuratowskiLim Kseq₁ KLim) (heq : ∀ n, Kseq₁ n = Kseq₂ n) :
    KuratowskiLim Kseq₂ KLim :=
  h.congr_eventually (Filter.Eventually.of_forall heq)

/-- Rescaling `cracktipSet` at `0` by any sequence of positive radii Kuratowski-converges to
`cracktipSet`. -/
theorem kuratowskiLim_cracktipSet_rescale {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    KuratowskiLim (fun n ↦ msRescaleSet 0 (r n) cracktipSet) cracktipSet := by
  have heq : ∀ n, cracktipSet = msRescaleSet 0 (r n) cracktipSet := fun n ↦
    (msRescaleSet_cracktipSet (hr n)).symm
  exact (kuratowskiLim_const isClosed_cracktipSet).congr heq

end Kuratowski

/-- **Blow-up limit** of a planar Mumford–Shah pair `(u, K)` centered at `p`: there exists a
radius sequence `r n > 0` tending to `0` such that the rescaled crack sets
`msRescaleSet p (r n) K` Kuratowski-converge to `KLim`, and on every connected open subset
`U ⊆ KLimᶜ` there exist additive constants `c n` such that for every compact `C ⊆ U`,
eventually `C ⊆ (msRescaleSet p (r n) K)ᶜ` and `msRescaleFun p (r n) u + c n` converges to
`uLim` in `L²(C)`. -/
def IsMSBlowUp (u : ℂ → ℝ) (K : Set ℂ) (p : ℂ) (uLim : ℂ → ℝ) (KLim : Set ℂ) :
    Prop :=
  ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (𝓝 0) ∧
    KuratowskiLim (fun n ↦ msRescaleSet p (r n) K) KLim ∧
    ∀ U : Set ℂ, IsOpen U → IsConnected U → U ⊆ KLimᶜ →
      ∃ c : ℕ → ℝ, ∀ C : Set ℂ, IsCompact C → C ⊆ U →
        (∀ᶠ n in Filter.atTop, C ⊆ (msRescaleSet p (r n) K)ᶜ) ∧
        Filter.Tendsto
          (fun n ↦ eLpNorm (fun z ↦ msRescaleFun p (r n) u z + c n - uLim z) 2
            (volume.restrict C))
          Filter.atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.IsMSBlowUp`. -/
theorem isMSBlowUp_def (u : ℂ → ℝ) (K : Set ℂ) (p : ℂ) (uLim : ℂ → ℝ)
    (KLim : Set ℂ) :
    IsMSBlowUp u K p uLim KLim ↔
      ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (𝓝 0) ∧
        KuratowskiLim (fun n ↦ msRescaleSet p (r n) K) KLim ∧
        ∀ U : Set ℂ, IsOpen U → IsConnected U → U ⊆ KLimᶜ →
          ∃ c : ℕ → ℝ, ∀ C : Set ℂ, IsCompact C → C ⊆ U →
            (∀ᶠ n in Filter.atTop, C ⊆ (msRescaleSet p (r n) K)ᶜ) ∧
            Filter.Tendsto
              (fun n ↦ eLpNorm (fun z ↦ msRescaleFun p (r n) u z + c n - uLim z) 2
                (volume.restrict C))
              Filter.atTop (𝓝 0) := Iff.rfl

section BlowUp

variable {u uLim vLim : ℂ → ℝ} {K KLim : Set ℂ} {p : ℂ}

theorem isMSBlowUp_iff :
    IsMSBlowUp u K p uLim KLim ↔
      ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (𝓝 0) ∧
        KuratowskiLim (fun n ↦ msRescaleSet p (r n) K) KLim ∧
        ∀ U : Set ℂ, IsOpen U → IsConnected U → U ⊆ KLimᶜ →
          ∃ c : ℕ → ℝ, ∀ C : Set ℂ, IsCompact C → C ⊆ U →
            (∀ᶠ n in Filter.atTop, C ⊆ (msRescaleSet p (r n) K)ᶜ) ∧
            Filter.Tendsto
              (fun n ↦ eLpNorm (fun z ↦ msRescaleFun p (r n) u z + c n - uLim z) 2
                (volume.restrict C))
              Filter.atTop (𝓝 0) := Iff.rfl

/-- The crack set `KLim` of any Mumford–Shah blow-up limit is closed. -/
theorem IsMSBlowUp.isClosed (h : IsMSBlowUp u K p uLim KLim) : IsClosed KLim := by
  obtain ⟨_, _, _, hK, _⟩ := isMSBlowUp_iff.1 h
  exact hK.isClosed

/-- Modifying the blow-up limit function `uLim` on a Lebesgue-null subset of `KLimᶜ` preserves
`IsMSBlowUp`. -/
theorem IsMSBlowUp.congr_ae (h : IsMSBlowUp u K p uLim KLim)
    (huv : uLim =ᵐ[volume.restrict KLimᶜ] vLim) : IsMSBlowUp u K p vLim KLim := by
  obtain ⟨r, hr, hr0, hK, hconv⟩ := isMSBlowUp_iff.1 h
  refine isMSBlowUp_iff.2 ⟨r, hr, hr0, hK, fun U hUo hUc hUK ↦ ?_⟩
  obtain ⟨c, hc⟩ := hconv U hUo hUc hUK
  refine ⟨c, fun C hCc hCU ↦ ⟨(hc C hCc hCU).1, ?_⟩⟩
  have hC_ae : uLim =ᵐ[volume.restrict C] vLim :=
    ae_mono (Measure.restrict_mono (hCU.trans hUK) le_rfl) huv
  have hnorm_eq : (fun n ↦ eLpNorm (fun z ↦ msRescaleFun p (r n) u z + c n - vLim z) 2
      (volume.restrict C)) =
      fun n ↦ eLpNorm (fun z ↦ msRescaleFun p (r n) u z + c n - uLim z) 2
        (volume.restrict C) := funext fun n ↦ by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hC_ae] with z hz
    rw [hz]
  rw [hnorm_eq]
  exact (hc C hCc hCU).2

end BlowUp

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Self-similarity witness: `(cracktipFun, cracktipSet)` is its own blow-up limit at `0`. -/
theorem isMSBlowUp_cracktip_zero :
    IsMSBlowUp cracktipFun cracktipSet 0 cracktipFun cracktipSet := by
  let r : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr0 : Filter.Tendsto r Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine isMSBlowUp_iff.2 ⟨r, hr, hr0, kuratowskiLim_cracktipSet_rescale hr,
    fun U _ _ hUK ↦ ⟨fun _ ↦ 0, fun C hCc hCU ↦ ?_⟩⟩
  refine ⟨(kuratowskiLim_cracktipSet_rescale hr).eventually_subset_compl_of_isCompact hCc
    (hCU.trans hUK), ?_⟩
  have heq : ∀ n, (fun z ↦ msRescaleFun 0 (r n) cracktipFun z + 0 - cracktipFun z) = 0 :=
    fun n ↦ funext fun z ↦ by
      rw [msRescaleFun_cracktipFun (hr n), add_zero, sub_self, Pi.zero_apply]
  simp_rw [heq, eLpNorm_zero]
  exact tendsto_const_nhds

/-- Blow-up of any constant function with empty crack set at any center `p` yields `(0, ∅)`. -/
theorem isMSBlowUp_const_empty (c : ℝ) (p : ℂ) :
    IsMSBlowUp (fun _ ↦ c) ∅ p (fun _ ↦ 0) ∅ := by
  let r : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr0 : Filter.Tendsto r Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK : KuratowskiLim (fun n ↦ msRescaleSet p (r n) ∅) ∅ := by
    simp_rw [msRescaleSet_empty]
    exact kuratowskiLim_const isClosed_empty
  refine isMSBlowUp_iff.2 ⟨r, hr, hr0, hK, fun U _ _ hUK ↦
    ⟨fun n ↦ -((r n) ^ (-(1 / 2 : ℝ)) * c), fun C hCc hCU ↦ ?_⟩⟩
  refine ⟨hK.eventually_subset_compl_of_isCompact hCc (hCU.trans hUK), ?_⟩
  have heq : ∀ n, (fun z ↦ msRescaleFun p (r n) (fun _ ↦ c) z +
      -((r n) ^ (-(1 / 2 : ℝ)) * c) - 0) = 0 := fun n ↦ funext fun z ↦ by
    rw [msRescaleFun_apply, add_neg_cancel, sub_zero, Pi.zero_apply]
  simp_rw [heq, eLpNorm_zero]
  exact tendsto_const_nhds

/-- Positive witness: `(cracktipFun, cracktipSet)` is symmetry-equivalent to
`(-cracktipFun, cracktipSet)`. -/
theorem isMSPairSymmEquiv_cracktip_neg :
    IsMSPairSymmEquiv cracktipFun cracktipSet (-cracktipFun) cracktipSet :=
  isMSPairSymmEquiv_iff.2 ⟨1, 0, -1, norm_one, by norm_num, by ext z; simp,
    EventuallyEq.of_eq (funext fun z ↦ by simp)⟩

/-- Negative witness: `(0, ∅)` is not symmetry-equivalent to `(0, [0, 1])`. -/
theorem not_isMSPairSymmEquiv_empty_unitSegment :
    ¬ IsMSPairSymmEquiv (fun _ ↦ (0 : ℝ)) ∅ (fun _ ↦ (0 : ℝ))
      {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by
  intro h
  obtain ⟨ζ, _, _, _, _, hK, _⟩ := isMSPairSymmEquiv_iff.1 h
  have h0 : (0 : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im = 0} := by simp
  rw [hK] at h0
  exact h0

/-- Negative witness: the constant empty sequence does not Kuratowski-converge to
`cracktipSet`. -/
theorem not_kuratowskiLim_empty_cracktipSet :
    ¬ KuratowskiLim (fun _ ↦ (∅ : Set ℂ)) cracktipSet := by
  intro h
  have hemp : (∅ : Set ℂ) = cracktipSet := by
    rw [← (kuratowskiLim_const isClosed_empty).1, h.1]
  exact Set.notMem_empty 0 (hemp ▸ zero_mem_cracktipSet)

/-- Negative witness: `(c, ∅)` cannot blow up to `(cracktipFun, cracktipSet)`. -/
theorem not_isMSBlowUp_const_empty_cracktip (c : ℝ) (p : ℂ) :
    ¬ IsMSBlowUp (fun _ ↦ c) ∅ p cracktipFun cracktipSet := by
  intro h
  obtain ⟨_, _, _, hK, _⟩ := isMSBlowUp_iff.1 h
  simp_rw [msRescaleSet_empty] at hK
  exact not_kuratowskiLim_empty_cracktipSet hK

end Witnesses

end MeasureTheory
