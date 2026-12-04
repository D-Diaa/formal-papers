module

public import PaperLib.Algebra.VectorLattice.Projection
public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.OgasawaraMaeda
public import PaperLib.Analysis.BanachLattice.RieszSpace.Basic
public import PaperLib.Analysis.BanachLattice.RieszSpace.ExtendedContinuous
public import PaperLib.Analysis.BanachLattice.RieszSpace.ExtendedContinuousCalculus
public import PaperLib.Topology.Compactification.GleasonCover.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Canonical Universal Completion and Order-Ideal Embedding for Dedekind-Complete Riesz Spaces

This module constructs the canonical universal completion and order-ideal embedding of any
Dedekind-complete real Riesz space admitting a weak order unit:

1. **Canonical universal completion and weak-unit embedding**:
   - `UniversalCompletion E := ExtendedContinuous (VectorLattice.OgasawaraSpace E)`, which is
     both Dedekind complete and laterally complete (`universalCompletion_isUniversallyComplete`).
   - For a weak unit `e`, `principalBandElem_eq_top_of_isWeakUnit` and
     `dense_localDomain_of_isWeakUnit` yield the canonical real-linear Riesz embedding
     `universalEmbedding e : E →ₗ[ℝ] UniversalCompletion E`, sending `e` to `1` and band
     projections of `e` to clopen indicators (`universalEmbedding_bandProj_unit`).
2. **Order-continuity, order density, and the order-ideal theorem**:
   - Order-continuity (`universalEmbedding_isLUB`, `universalEmbedding_isGLB`), truncation
     membership (`truncate_mem_range_universalEmbedding`), and the Maeda–Ogasawara order-ideal
     theorem (`mem_range_universalEmbedding_of_abs_le`, `universalEmbeddingOrderIdeal`,
     `range_universalEmbedding_isOrderDense`).
3. **Non-degenerate concrete witnesses**: instantiations on `ℝ` with unit `1` and `Fin 2 → ℝ`
   with unit `1`.

## Main declarations

- `PaperLib.RieszSpace.UniversalCompletion`,
  `PaperLib.RieszSpace.universalCompletion_isLaterallyComplete`,
  `PaperLib.RieszSpace.universalCompletion_isUniversallyComplete`,
  `PaperLib.RieszSpace.principalBandElem_eq_top_of_isWeakUnit`,
  `PaperLib.RieszSpace.dense_localDomain_of_isWeakUnit`,
  `PaperLib.RieszSpace.universalEmbedding`,
  `PaperLib.RieszSpace.universalEmbedding_unit`, `PaperLib.RieszSpace.universalEmbedding_sup`,
  `PaperLib.RieszSpace.universalEmbedding_inf`, `PaperLib.RieszSpace.universalEmbedding_abs`,
  `PaperLib.RieszSpace.universalEmbedding_posPart`,
  `PaperLib.RieszSpace.universalEmbedding_negPart`,
  `PaperLib.RieszSpace.universalEmbedding_le_iff`,
  `PaperLib.RieszSpace.universalEmbedding_injective`,
  `PaperLib.RieszSpace.universalEmbedding_bandProj_unit`,
  `PaperLib.RieszSpace.universalEmbedding_isLUB`,
  `PaperLib.RieszSpace.universalEmbedding_isGLB`,
  `PaperLib.RieszSpace.truncate_mem_range_universalEmbedding`,
  `PaperLib.RieszSpace.mem_range_universalEmbedding_of_abs_le`,
  `PaperLib.RieszSpace.range_universalEmbedding_isOrderDense`,
  `PaperLib.RieszSpace.universalEmbeddingOrderIdeal`
- Concrete witnesses: `PaperLib.RieszSpace.universalEmbedding_real_bijective`,
  `PaperLib.RieszSpace.universalEmbedding_fin_two_nontrivial_bandProj`
-/

public section

namespace PaperLib.RieszSpace

open Set Topology Filter

universe u

private lemma coe_toReal_of_mem {K : Type*} [TopologicalSpace K] {f : ExtendedContinuous K}
    {ω : K} (hω : ω ∈ f.finiteLocus) : ((f ω).toReal : EReal) = f ω :=
  EReal.coe_toReal hω.1 hω.2

private lemma nonneg_toReal_of_nonneg {K : Type*} [TopologicalSpace K]
    {f : ExtendedContinuous K} (hf : 0 ≤ f) {ω : K} (hω : ω ∈ f.finiteLocus) :
    0 ≤ (f ω).toReal := by
  have h0 : ((0 : ℝ) : EReal) ≤ ((f ω).toReal : EReal) := by
    rw [EReal.coe_zero, coe_toReal_of_mem hω, ← ExtendedContinuous.zero_apply (K := K) ω]
    exact hf ω
  exact EReal.coe_le_coe_iff.mp h0

private lemma ereal_coe_max (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe h)]

section UniversalCompletionDef

/-- The canonical universal completion `Eᵘ` of an Archimedean real Riesz space `E`, realized as
the space of extended continuous functions on the Ogasawara–Maeda Stonean spectrum
`VectorLattice.OgasawaraSpace E`. -/
abbrev UniversalCompletion (E : Type u) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] : Type u :=
  ExtendedContinuous (VectorLattice.OgasawaraSpace E)

/-- The canonical universal completion `UniversalCompletion E` is laterally complete. -/
theorem universalCompletion_isLaterallyComplete (E : Type u) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] :
    VectorLattice.IsLaterallyComplete (UniversalCompletion E) :=
  extendedContinuous_isLaterallyComplete

/-- The canonical universal completion `UniversalCompletion E` is universally complete. -/
theorem universalCompletion_isUniversallyComplete (E : Type u) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] :
    VectorLattice.IsUniversallyComplete (UniversalCompletion E) :=
  extendedContinuous_isUniversallyComplete

end UniversalCompletionDef

section WeakUnitEmbedding

variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

/-- A weak order unit `e` generates the top band `⊤` in `VectorLattice.BandLattice E`. -/
theorem principalBandElem_eq_top_of_isWeakUnit (e : E) [IsWeakUnit e] :
    VectorLattice.principalBandElem e = ⊤ := by
  rw [← compl_eq_bot]
  refine le_antisymm (fun x hx ↦ VectorLattice.BandLattice.mem_bot.mpr ?_) bot_le
  have hdisj : VectorLattice.Disjoint x e :=
    VectorLattice.mem_compl_principalBandElem_iff.mp hx
  rw [VectorLattice.disjoint_iff, abs_of_nonneg (IsWeakUnit.nonneg (e := e))] at hdisj
  exact IsWeakUnit.eq_zero_of_abs_inf_eq_zero x hdisj

/-- For any weak unit `e` and `x : E`, the local spectral domain `VectorLattice.localDomain e x`
is dense in `VectorLattice.OgasawaraSpace E`. -/
theorem dense_localDomain_of_isWeakUnit (e : E) [IsWeakUnit e] (x : E) :
    Dense (VectorLattice.localDomain e x) := by
  rw [dense_iff_closure_eq, VectorLattice.closure_localDomain (IsWeakUnit.nonneg (e := e)) x,
    principalBandElem_eq_top_of_isWeakUnit e, StoneSpectrum.basicSet_top]

private lemma continuous_localFun_ereal (e : E) [IsWeakUnit e] (x : E) :
    Continuous (fun σ : VectorLattice.localDomain e x ↦
      ((VectorLattice.localFun e x σ.1 : ℝ) : EReal)) :=
  continuous_coe_real_ereal.comp
    (continuousOn_iff_continuous_domRestrict.mp
      (VectorLattice.continuousOn_localFun (IsWeakUnit.nonneg (e := e)) x))

private noncomputable def universalEmbeddingFun (e : E) [IsWeakUnit e] (x : E) :
    UniversalCompletion E where
  toContinuousMap :=
    ContinuousMap.extendFromDense (dense_localDomain_of_isWeakUnit e x) _
      (continuous_localFun_ereal e x)
  dense_finite' := (dense_localDomain_of_isWeakUnit e x).mono fun σ hσ ↦ by
    have hfσ := ContinuousMap.extendFromDense_apply_mem (dense_localDomain_of_isWeakUnit e x)
      (fun τ : VectorLattice.localDomain e x ↦ ((VectorLattice.localFun e x τ.1 : ℝ) : EReal))
      (continuous_localFun_ereal e x) hσ
    exact ⟨hfσ ▸ EReal.coe_ne_top _, hfσ ▸ EReal.coe_ne_bot _⟩

private lemma universalEmbeddingFun_apply_of_mem (e : E) [IsWeakUnit e] {x : E}
    {σ : VectorLattice.OgasawaraSpace E} (hσ : σ ∈ VectorLattice.localDomain e x) :
    universalEmbeddingFun e x σ = ((VectorLattice.localFun e x σ : ℝ) : EReal) :=
  ContinuousMap.extendFromDense_apply_mem (dense_localDomain_of_isWeakUnit e x) _
    (continuous_localFun_ereal e x) hσ

private lemma localDomain_subset_finiteLocus_fun (e : E) [IsWeakUnit e] (x : E) :
    VectorLattice.localDomain e x ⊆ (universalEmbeddingFun e x).finiteLocus := fun σ hσ ↦ by
  rw [ExtendedContinuous.mem_finiteLocus, universalEmbeddingFun_apply_of_mem e hσ]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

private lemma universalEmbeddingFun_add (e : E) [IsWeakUnit e] (x y : E) :
    universalEmbeddingFun e (x + y) =
      universalEmbeddingFun e x + universalEmbeddingFun e y := by
  have hU : Dense (VectorLattice.localDomain e x ∩ VectorLattice.localDomain e y) :=
    (dense_localDomain_of_isWeakUnit e x).inter_of_isOpen_right
      (dense_localDomain_of_isWeakUnit e y) (VectorLattice.isOpen_localDomain e y)
  refine ExtendedContinuous.ext_on_dense hU fun σ ⟨hσx, hσy⟩ ↦ ?_
  have hσxy : σ ∈ VectorLattice.localDomain e (x + y) :=
    VectorLattice.localDomain_inter_subset_add e x y ⟨hσx, hσy⟩
  rw [universalEmbeddingFun_apply_of_mem e hσxy,
    ExtendedContinuous.add_apply_of_mem (localDomain_subset_finiteLocus_fun e x hσx)
      (localDomain_subset_finiteLocus_fun e y hσy),
    universalEmbeddingFun_apply_of_mem e hσx, universalEmbeddingFun_apply_of_mem e hσy,
    ← EReal.coe_add, VectorLattice.localFun_add (IsWeakUnit.nonneg (e := e)) hσx hσy]

private lemma universalEmbeddingFun_smul (e : E) [IsWeakUnit e] (c : ℝ) (x : E) :
    universalEmbeddingFun e (c • x) = c • universalEmbeddingFun e x := by
  refine ExtendedContinuous.ext_on_dense (dense_localDomain_of_isWeakUnit e x) fun σ hσ ↦ ?_
  have hσc : σ ∈ VectorLattice.localDomain e (c • x) :=
    VectorLattice.localDomain_subset_smul e c x hσ
  rw [universalEmbeddingFun_apply_of_mem e hσc,
    ExtendedContinuous.smul_apply_of_mem c (localDomain_subset_finiteLocus_fun e x hσ),
    universalEmbeddingFun_apply_of_mem e hσ, ← EReal.coe_mul,
    VectorLattice.localFun_smul (IsWeakUnit.nonneg (e := e)) c hσ]

/-- The canonical real-linear Riesz embedding `E →ₗ[ℝ] UniversalCompletion E` determined by a
weak order unit `e`. -/
noncomputable def universalEmbedding (e : E) [IsWeakUnit e] :
    E →ₗ[ℝ] UniversalCompletion E where
  toFun := universalEmbeddingFun e
  map_add' := universalEmbeddingFun_add e
  map_smul' := universalEmbeddingFun_smul e

/-- Pointwise evaluation of `universalEmbedding e x` on `VectorLattice.localDomain e x`. -/
@[simp]
theorem universalEmbedding_apply_of_mem (e : E) [IsWeakUnit e] {x : E}
    {σ : VectorLattice.OgasawaraSpace E} (hσ : σ ∈ VectorLattice.localDomain e x) :
    universalEmbedding e x σ = ((VectorLattice.localFun e x σ : ℝ) : EReal) :=
  universalEmbeddingFun_apply_of_mem e hσ

/-- `VectorLattice.localDomain e x` is contained in `(universalEmbedding e x).finiteLocus`. -/
theorem localDomain_subset_finiteLocus_universalEmbedding (e : E) [IsWeakUnit e] (x : E) :
    VectorLattice.localDomain e x ⊆ (universalEmbedding e x).finiteLocus :=
  localDomain_subset_finiteLocus_fun e x

private lemma eq_of_forall_pos_bounds_real {u v : ℝ}
    (hlo : ∀ ε : ℝ, 0 < ε → v - ε ≤ u) (hhi : ∀ ε : ℝ, 0 < ε → u ≤ v + ε) : u = v := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    linarith [hhi ((u - v) / 2) (half_pos (sub_pos.mpr hgt))]
  · by_contra hlt
    push Not at hlt
    linarith [hlo ((v - u) / 2) (half_pos (sub_pos.mpr hlt))]

/-- The canonical universal embedding maps the weak unit `e` to `1`. -/
@[simp]
theorem universalEmbedding_unit (e : E) [IsWeakUnit e] :
    universalEmbedding e e = 1 := by
  have he0 : 0 ≤ e := IsWeakUnit.nonneg
  refine ExtendedContinuous.ext_on_dense (dense_localDomain_of_isWeakUnit e e) fun σ hσ ↦ ?_
  rw [universalEmbedding_apply_of_mem e hσ, ExtendedContinuous.one_apply, ← EReal.coe_one]
  refine congrArg (fun r : ℝ ↦ (r : EReal)) (eq_of_forall_pos_bounds_real (fun ε hε ↦ ?_)
    (fun ε hε ↦ ?_))
  · refine VectorLattice.le_localFun_of_posBand_mem he0 hσ ?_
    have hpos : VectorLattice.posBand e e (1 - ε) = ⊤ := by
      rw [VectorLattice.posBand_def, show e - (1 - ε) • e = ε • e by
        rw [sub_smul, one_smul]; abel,
        posPart_eq_self.mpr (smul_nonneg hε.le he0),
        VectorLattice.principalBandElem_smul_of_ne_zero hε.ne',
        principalBandElem_eq_top_of_isWeakUnit e]
    rw [hpos]
    exact StoneSpectrum.top_mem σ
  · refine VectorLattice.localFun_le_of_negBand_mem he0 hσ ?_
    have hneg : VectorLattice.negBand e e (1 + ε) = ⊤ := by
      rw [VectorLattice.negBand_def, show (1 + ε) • e - e = ε • e by
        rw [add_smul, one_smul]; abel,
        posPart_eq_self.mpr (smul_nonneg hε.le he0),
        VectorLattice.principalBandElem_smul_of_ne_zero hε.ne',
        principalBandElem_eq_top_of_isWeakUnit e]
    rw [hneg]
    exact StoneSpectrum.top_mem σ

/-- `universalEmbedding e` preserves binary suprema. -/
@[simp]
theorem universalEmbedding_sup (e : E) [IsWeakUnit e] (x y : E) :
    universalEmbedding e (x ⊔ y) = universalEmbedding e x ⊔ universalEmbedding e y := by
  have hU : Dense (VectorLattice.localDomain e x ∩ VectorLattice.localDomain e y) :=
    (dense_localDomain_of_isWeakUnit e x).inter_of_isOpen_right
      (dense_localDomain_of_isWeakUnit e y) (VectorLattice.isOpen_localDomain e y)
  refine ExtendedContinuous.ext_on_dense hU fun σ ⟨hσx, hσy⟩ ↦ ?_
  have hσxy : σ ∈ VectorLattice.localDomain e (x ⊔ y) :=
    VectorLattice.localDomain_inter_subset_sup e x y ⟨hσx, hσy⟩
  rw [universalEmbedding_apply_of_mem e hσxy, ExtendedContinuous.sup_apply,
    universalEmbedding_apply_of_mem e hσx, universalEmbedding_apply_of_mem e hσy,
    VectorLattice.localFun_sup (IsWeakUnit.nonneg (e := e)) hσx hσy, ereal_coe_max]

/-- `universalEmbedding e` preserves binary infima. -/
@[simp]
theorem universalEmbedding_inf (e : E) [IsWeakUnit e] (x y : E) :
    universalEmbedding e (x ⊓ y) = universalEmbedding e x ⊓ universalEmbedding e y := by
  have h1 : x ⊓ y = -((-x) ⊔ (-y)) := by rw [neg_sup, neg_neg, neg_neg]
  have h2 : universalEmbedding e x ⊓ universalEmbedding e y =
      -((-universalEmbedding e x) ⊔ (-universalEmbedding e y)) := by
    rw [neg_sup, neg_neg, neg_neg]
  rw [h1, map_neg, universalEmbedding_sup, map_neg, map_neg, ← h2]

/-- `universalEmbedding e` preserves absolute values. -/
@[simp]
theorem universalEmbedding_abs (e : E) [IsWeakUnit e] (x : E) :
    universalEmbedding e |x| = |universalEmbedding e x| := by
  have h1 : |x| = x ⊔ -x := rfl
  have h2 : |universalEmbedding e x| = universalEmbedding e x ⊔ -universalEmbedding e x := rfl
  rw [h1, h2, universalEmbedding_sup, map_neg]

/-- `universalEmbedding e` preserves positive parts. -/
@[simp]
theorem universalEmbedding_posPart (e : E) [IsWeakUnit e] (x : E) :
    universalEmbedding e x⁺ = (universalEmbedding e x)⁺ := by
  rw [posPart_def, posPart_def, universalEmbedding_sup, map_zero]

/-- `universalEmbedding e` preserves negative parts. -/
@[simp]
theorem universalEmbedding_negPart (e : E) [IsWeakUnit e] (x : E) :
    universalEmbedding e x⁻ = (universalEmbedding e x)⁻ := by
  rw [← posPart_neg, ← posPart_neg, universalEmbedding_posPart, map_neg]

private lemma eq_zero_of_universalEmbedding_eq_zero_of_nonneg (e : E) [IsWeakUnit e] {z : E}
    (hz : 0 ≤ z) (h0 : universalEmbedding e z = 0) : z = 0 := by
  have he0 : 0 ≤ e := IsWeakUnit.nonneg
  by_contra hne
  have hnot_all : ¬ ∀ n : ℕ, n • z ≤ e := fun hall ↦
    hne (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hz he0 hall)
  push Not at hnot_all
  obtain ⟨n, hn⟩ := hnot_all
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0n ↦ by
    rw [h0n, zero_nsmul] at hn
    exact hn he0
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hpos_ne : (z - (n : ℝ)⁻¹ • e)⁺ ≠ 0 := by
    intro hzero
    have hle : z ≤ (n : ℝ)⁻¹ • e := sub_nonpos.mp (posPart_eq_zero.mp hzero)
    have hns : (n : ℝ) • z ≤ e := by
      have h1 := smul_le_smul_of_nonneg_left hle hnr.le
      rwa [smul_smul, mul_inv_cancel₀ hnr.ne', one_smul] at h1
    rw [Nat.cast_smul_eq_nsmul] at hns
    exact hn hns
  have hband_ne : VectorLattice.posBand e z (n : ℝ)⁻¹ ≠ ⊥ := by
    rw [VectorLattice.posBand_def, ne_eq, VectorLattice.principalBandElem_eq_bot_iff]
    exact hpos_ne
  have hbasic_ne : (StoneSpectrum.basicSet (VectorLattice.posBand e z (n : ℝ)⁻¹)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, ← StoneSpectrum.basicSet_bot] at hemp
    exact hband_ne (StoneSpectrum.basicSet_injective hemp)
  obtain ⟨σ, hσ_mem, hσ_dom⟩ :=
    (dense_localDomain_of_isWeakUnit e z).inter_open_nonempty
      (StoneSpectrum.basicSet (VectorLattice.posBand e z (n : ℝ)⁻¹))
      (StoneSpectrum.isOpen_basicSet _) hbasic_ne
  have hle_local : (n : ℝ)⁻¹ ≤ VectorLattice.localFun e z σ :=
    VectorLattice.le_localFun_of_posBand_mem he0 hσ_dom hσ_mem
  have heval : VectorLattice.localFun e z σ = 0 := by
    have hσ0 : universalEmbedding e z σ = (0 : UniversalCompletion E) σ :=
      congrArg (fun f ↦ f σ) h0
    rw [universalEmbedding_apply_of_mem e hσ_dom, ExtendedContinuous.zero_apply,
      ← EReal.coe_zero] at hσ0
    exact EReal.coe_eq_coe_iff.mp hσ0
  rw [heval] at hle_local
  exact not_lt_of_ge hle_local (inv_pos.mpr hnr)

/-- `universalEmbedding e` is an order embedding:
`universalEmbedding e x ≤ universalEmbedding e y ↔ x ≤ y`. -/
@[simp]
theorem universalEmbedding_le_iff (e : E) [IsWeakUnit e] {x y : E} :
    universalEmbedding e x ≤ universalEmbedding e y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpos : universalEmbedding e (x - y)⁺ = 0 := by
      rw [universalEmbedding_posPart, map_sub, posPart_eq_zero, sub_nonpos]
      exact h
    have hxy : (x - y)⁺ = 0 :=
      eq_zero_of_universalEmbedding_eq_zero_of_nonneg e (posPart_nonneg _) hpos
    exact sub_nonpos.mp (posPart_eq_zero.mp hxy)
  · rw [← sup_eq_right, ← universalEmbedding_sup, sup_eq_right.mpr h]

/-- `universalEmbedding e` is injective. -/
theorem universalEmbedding_injective (e : E) [IsWeakUnit e] :
    Function.Injective (universalEmbedding e) := fun _ _ h ↦
  le_antisymm ((universalEmbedding_le_iff e).mp h.le) ((universalEmbedding_le_iff e).mp h.ge)

end WeakUnitEmbedding

section DedekindCompleteEmbedding

variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]

private lemma principalBandElem_bandProj_unit (e : E) [IsWeakUnit e]
    (B : VectorLattice.BandLattice E) :
    VectorLattice.principalBandElem
      (VectorLattice.bandProj B.toSubmodule
        (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) e) = B := by
  set hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
  set b := VectorLattice.bandProj B.toSubmodule hB e
  set c := e - b
  have hbB : b ∈ B := VectorLattice.bandProj_mem B.toSubmodule hB e
  have hcB : c ∈ VectorLattice.disjointComplement (B : Set E) :=
    VectorLattice.sub_bandProj_mem_disjointComplement B.toSubmodule hB e
  refine le_antisymm (VectorLattice.principalBandElem_le_iff.mpr hbB)
    (disjoint_compl_right_iff.mp (disjoint_iff.mpr ?_))
  refine le_antisymm (fun w ⟨hwB, hwb⟩ ↦ VectorLattice.BandLattice.mem_bot.mpr ?_) bot_le
  have hdw_b : VectorLattice.Disjoint w b :=
    VectorLattice.mem_compl_principalBandElem_iff.mp hwb
  have hdw_c : VectorLattice.Disjoint w c := (hcB w hwB).symm
  have hdw_e : VectorLattice.Disjoint w e := by
    simpa only [c, add_sub_cancel] using VectorLattice.disjoint_add_right hdw_b hdw_c
  rw [VectorLattice.disjoint_iff, abs_of_nonneg (IsWeakUnit.nonneg (e := e))] at hdw_e
  exact IsWeakUnit.eq_zero_of_abs_inf_eq_zero w hdw_e

private lemma principalBandElem_sub_bandProj_unit (e : E) [IsWeakUnit e]
    (B : VectorLattice.BandLattice E) :
    VectorLattice.principalBandElem
      (e - VectorLattice.bandProj B.toSubmodule
        (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) e) = Bᶜ := by
  set hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
  set b := VectorLattice.bandProj B.toSubmodule hB e
  set c := e - b
  have hbB : b ∈ B := VectorLattice.bandProj_mem B.toSubmodule hB e
  have hcB : c ∈ Bᶜ := VectorLattice.sub_bandProj_mem_disjointComplement B.toSubmodule hB e
  refine le_antisymm (VectorLattice.principalBandElem_le_iff.mpr hcB)
    (disjoint_compl_right_iff.mp (disjoint_iff.mpr ?_))
  refine le_antisymm (fun w ⟨hwBc, hwc⟩ ↦ VectorLattice.BandLattice.mem_bot.mpr ?_) bot_le
  have hdw_c : VectorLattice.Disjoint w c :=
    VectorLattice.mem_compl_principalBandElem_iff.mp hwc
  have hdw_b : VectorLattice.Disjoint w b := hwBc b hbB
  have hdw_e : VectorLattice.Disjoint w e := by
    simpa only [c, add_sub_cancel] using VectorLattice.disjoint_add_right hdw_b hdw_c
  rw [VectorLattice.disjoint_iff, abs_of_nonneg (IsWeakUnit.nonneg (e := e))] at hdw_e
  exact IsWeakUnit.eq_zero_of_abs_inf_eq_zero w hdw_e

omit [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E] in
private lemma posPart_sub_of_disjoint {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : VectorLattice.Disjoint a b) : (a - b)⁺ = a := by
  rw [sub_eq_add_neg,
    VectorLattice.posPart_add_eq_of_disjoint (VectorLattice.disjoint_neg_right.mpr hab),
    posPart_eq_self.mpr ha, posPart_neg, negPart_eq_zero.mpr hb, add_zero]

/-- The band projection of the weak unit `e` onto a band `B` embeds as the clopen indicator
function of `StoneSpectrum.basicClopen B`. -/
theorem universalEmbedding_bandProj_unit (e : E) [IsWeakUnit e] (B : VectorLattice.BandLattice E) :
    universalEmbedding e
      (VectorLattice.bandProj B.toSubmodule
        (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) e) =
      ExtendedContinuous.indicator (StoneSpectrum.basicClopen B) := by
  set hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
  set b := VectorLattice.bandProj B.toSubmodule hB e
  set c := e - b
  have he0 : 0 ≤ e := IsWeakUnit.nonneg
  have hb0 : 0 ≤ b := VectorLattice.bandProj_nonneg B.toSubmodule hB he0
  have hbe : b ≤ e := VectorLattice.bandProj_le B.toSubmodule hB he0
  have hc0 : 0 ≤ c := sub_nonneg.mpr hbe
  have hbc : b + c = e := add_sub_cancel b e
  have hdisj_bc : VectorLattice.Disjoint b c :=
    ((VectorLattice.sub_bandProj_mem_disjointComplement B.toSubmodule hB e) b
      (VectorLattice.bandProj_mem B.toSubmodule hB e)).symm
  have hPb : VectorLattice.principalBandElem b = B := principalBandElem_bandProj_unit e B
  have hPc : VectorLattice.principalBandElem c = Bᶜ := principalBandElem_sub_bandProj_unit e B
  refine ExtendedContinuous.ext_on_dense (dense_localDomain_of_isWeakUnit e b) fun σ hσ ↦ ?_
  rw [universalEmbedding_apply_of_mem e hσ, ExtendedContinuous.indicator_apply]
  by_cases hBσ : B ∈ σ
  · have hmem : σ ∈ StoneSpectrum.basicClopen B := hBσ
    simp only [hmem, ↓reduceIte, ← EReal.coe_one]
    refine congrArg (fun r : ℝ ↦ (r : EReal)) (eq_of_forall_pos_bounds_real (fun ε hε ↦ ?_)
      (fun ε hε ↦ ?_))
    · by_cases hε1 : ε < 1
      · refine VectorLattice.le_localFun_of_posBand_mem he0 hσ ?_
        have hdecomp : b - (1 - ε) • e = ε • b - (1 - ε) • c := by
          rw [← hbc, smul_add, sub_smul, one_smul, sub_smul, one_smul]; abel
        have hpos : (b - (1 - ε) • e)⁺ = ε • b := by
          rw [hdecomp]
          exact posPart_sub_of_disjoint (smul_nonneg hε.le hb0)
            (smul_nonneg (sub_nonneg.mpr hε1.le) hc0)
            (VectorLattice.disjoint_smul_right (1 - ε)
              (VectorLattice.disjoint_smul_left ε hdisj_bc))
        rw [VectorLattice.posBand_def, hpos,
          VectorLattice.principalBandElem_smul_of_ne_zero hε.ne', hPb]
        exact hBσ
      · push Not at hε1
        have hneg : 1 - ε ≤ 0 := by linarith
        refine le_trans hneg (VectorLattice.le_localFun_of_posBand_mem he0 hσ ?_)
        have h0_le : VectorLattice.posBand e b 0 = B := by
          rw [VectorLattice.posBand_def, zero_smul, sub_zero, posPart_eq_self.mpr hb0, hPb]
        rw [h0_le]
        exact hBσ
    · refine VectorLattice.localFun_le_of_negBand_mem he0 hσ ?_
      have hle : ε • e ≤ ((1 + ε) • e - b)⁺ := by
        calc ε • e = (1 + ε) • e - e := by rw [add_smul, one_smul]; abel
          _ ≤ (1 + ε) • e - b := sub_le_sub_left hbe _
          _ ≤ ((1 + ε) • e - b)⁺ := le_sup_left
      have htop : VectorLattice.negBand e b (1 + ε) = ⊤ := by
        refine le_antisymm le_top ?_
        rw [← principalBandElem_eq_top_of_isWeakUnit e,
          ← VectorLattice.principalBandElem_smul_of_ne_zero hε.ne' e]
        exact VectorLattice.principalBandElem_le_of_nonneg_le (smul_nonneg hε.le he0) hle
      rw [htop]
      exact StoneSpectrum.top_mem σ
  · have hmem : σ ∉ StoneSpectrum.basicClopen B := hBσ
    have hBcσ : Bᶜ ∈ σ := StoneSpectrum.compl_mem_iff.mpr hBσ
    simp only [hmem, ↓reduceIte, ← EReal.coe_zero]
    refine congrArg (fun r : ℝ ↦ (r : EReal)) (eq_of_forall_pos_bounds_real (fun ε hε ↦ ?_)
      (fun ε hε ↦ ?_))
    · refine VectorLattice.le_localFun_of_posBand_mem he0 hσ ?_
      have hle : ε • e ≤ (b - (0 - ε) • e)⁺ := by
        calc ε • e ≤ b + ε • e := le_add_of_nonneg_left hb0
          _ = b - (0 - ε) • e := by rw [zero_sub, neg_smul, sub_neg_eq_add]
          _ ≤ (b - (0 - ε) • e)⁺ := le_sup_left
      have htop : VectorLattice.posBand e b (0 - ε) = ⊤ := by
        refine le_antisymm le_top ?_
        rw [← principalBandElem_eq_top_of_isWeakUnit e,
          ← VectorLattice.principalBandElem_smul_of_ne_zero hε.ne' e]
        exact VectorLattice.principalBandElem_le_of_nonneg_le (smul_nonneg hε.le he0) hle
      rw [htop]
      exact StoneSpectrum.top_mem σ
    · by_cases hε1 : ε < 1
      · refine VectorLattice.localFun_le_of_negBand_mem he0 hσ ?_
        have hdecomp : (0 + ε) • e - b = ε • c - (1 - ε) • b := by
          rw [zero_add, ← hbc, smul_add, sub_smul, one_smul]; abel
        have hpos : ((0 + ε) • e - b)⁺ = ε • c := by
          rw [hdecomp]
          exact posPart_sub_of_disjoint (smul_nonneg hε.le hc0)
            (smul_nonneg (sub_nonneg.mpr hε1.le) hb0)
            (VectorLattice.disjoint_smul_right (1 - ε)
              (VectorLattice.disjoint_smul_left ε hdisj_bc.symm))
        rw [VectorLattice.negBand_def, hpos,
          VectorLattice.principalBandElem_smul_of_ne_zero hε.ne', hPc]
        exact hBcσ
      · push Not at hε1
        have hle_half : VectorLattice.localFun e b σ ≤ 1 / 2 := by
          refine VectorLattice.localFun_le_of_negBand_mem he0 hσ ?_
          have hdecomp : ((1 / 2 : ℝ) • e - b) = (1 / 2 : ℝ) • c - (1 / 2 : ℝ) • b := by
            rw [← hbc, smul_add]; module
          have hpos : ((1 / 2 : ℝ) • e - b)⁺ = (1 / 2 : ℝ) • c := by
            rw [hdecomp]
            exact posPart_sub_of_disjoint (smul_nonneg (by norm_num) hc0)
              (smul_nonneg (by norm_num) hb0)
              (VectorLattice.disjoint_smul_right (1 / 2)
                (VectorLattice.disjoint_smul_left (1 / 2) hdisj_bc.symm))
          rw [VectorLattice.negBand_def, hpos,
            VectorLattice.principalBandElem_smul_of_ne_zero (by norm_num), hPc]
          exact hBcσ
        linarith

/-- Order-continuity of `universalEmbedding e`: it preserves `IsLUB` of every subset of `E`. -/
theorem universalEmbedding_isLUB (e : E) [IsWeakUnit e] {S : Set E} {u : E}
    (hu : IsLUB S u) : IsLUB (universalEmbedding e '' S) (universalEmbedding e u) := by
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact (universalEmbedding_le_iff e).mpr (hu.1 hs),
    fun w hw ↦ ?_⟩
  by_contra hnot
  set h : UniversalCompletion E := universalEmbedding e u - w
  have hnot0 : ¬ h ≤ 0 := fun hle ↦ hnot (sub_nonpos.mp hle)
  have hex : ∃ σ₀ ∈ h.finiteLocus, (0 : ℝ) < (h σ₀).toReal := by
    by_contra hall
    push Not at hall
    apply hnot0
    refine ExtendedContinuous.le_of_dense h.dense_finiteLocus fun ω hω ↦ ?_
    rw [ExtendedContinuous.zero_apply, ← coe_toReal_of_mem hω, ← EReal.coe_zero]
    exact EReal.coe_le_coe (hall ω hω)
  obtain ⟨σ₀, hσ₀_fin, hσ₀_pos⟩ := hex
  set ε : ℝ := (h σ₀).toReal / 2
  have hε : 0 < ε := half_pos hσ₀_pos
  let W : Set (VectorLattice.OgasawaraSpace E) := {σ | (ε : EReal) < h σ}
  have hW_open : IsOpen W := isOpen_lt continuous_const h.toContinuousMap.continuous
  have hσ₀W : σ₀ ∈ W := by
    change (ε : EReal) < h σ₀
    rw [← coe_toReal_of_mem hσ₀_fin]
    exact EReal.coe_lt_coe (half_lt_self hσ₀_pos)
  obtain ⟨_, ⟨B, rfl⟩, hσ₀B, hBW⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hσ₀W hW_open
  let hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
  let pE : E := VectorLattice.bandProj B.toSubmodule hB e
  let p : UniversalCompletion E := ExtendedContinuous.indicator (StoneSpectrum.basicClopen B)
  have hp_eq : universalEmbedding e pE = p := universalEmbedding_bandProj_unit e B
  have hp0 : 0 ≤ p := fun ω ↦ by
    change (0 : UniversalCompletion E) ω ≤
      ExtendedContinuous.indicator (StoneSpectrum.basicClopen B) ω
    rw [ExtendedContinuous.indicator_apply, ExtendedContinuous.zero_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hp1 : p ≤ 1 := fun ω ↦ by
    change ExtendedContinuous.indicator (StoneSpectrum.basicClopen B) ω ≤
      (1 : UniversalCompletion E) ω
    rw [ExtendedContinuous.indicator_apply, ExtendedContinuous.one_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  have hεp_le : ε • p ≤ p * h := by
    refine ExtendedContinuous.le_of_dense h.dense_finiteLocus fun ω _ ↦ ?_
    have hp_fin : ω ∈ p.finiteLocus := by
      simp [p, ExtendedContinuous.finiteLocus_indicator]
    rw [ExtendedContinuous.smul_apply_of_mem ε hp_fin, ExtendedContinuous.indicator_apply,
      ExtendedContinuous.indicator_mul_apply]
    by_cases hωB : ω ∈ StoneSpectrum.basicClopen B
    · simp only [hωB, ↓reduceIte, mul_one]
      exact le_of_lt (hBW hωB)
    · simp only [hωB, ↓reduceIte, mul_zero, le_rfl]
  have hpw : p * w ≤ p * universalEmbedding e u - ε • p := by
    have h1 : ε • p ≤ p * universalEmbedding e u - p * w := by
      simpa only [h, mul_sub] using hεp_le
    exact le_sub_iff_add_le.mpr (by
      have h2 := add_le_add_right h1 (p * w)
      rwa [add_sub_cancel] at h2)
  have hub_sub : ∀ s ∈ S, s ≤ u - ε • pE := fun s hs ↦ by
    rw [← universalEmbedding_le_iff e, map_sub, map_smul, hp_eq]
    have hsw : universalEmbedding e s ≤ w := hw ⟨s, hs, rfl⟩
    have hsu : universalEmbedding e s ≤ universalEmbedding e u :=
      (universalEmbedding_le_iff e).mpr (hu.1 hs)
    have hpart1 : p * universalEmbedding e s ≤ p * universalEmbedding e u - ε • p :=
      (mul_le_mul_of_nonneg_left hsw hp0).trans hpw
    have hpart2 : (1 - p) * universalEmbedding e s ≤ (1 - p) * universalEmbedding e u :=
      mul_le_mul_of_nonneg_left hsu (sub_nonneg.mpr hp1)
    have hsum := add_le_add hpart1 hpart2
    have hlhs : p * universalEmbedding e s + (1 - p) * universalEmbedding e s =
        universalEmbedding e s := by ring
    have hrhs : (p * universalEmbedding e u - ε • p) + (1 - p) * universalEmbedding e u =
        universalEmbedding e u - ε • p := by ring
    rwa [hlhs, hrhs] at hsum
  have hu_le : u ≤ u - ε • pE := hu.2 hub_sub
  have hεpE_le0 : ε • pE ≤ 0 := by
    have h1 := add_le_add_left hu_le (-u)
    simpa [sub_eq_add_neg] using h1
  have hpE_le0 : pE ≤ 0 := by
    have h1 := smul_le_smul_of_nonneg_left hεpE_le0 (inv_pos.mpr hε).le
    rwa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, smul_zero] at h1
  have hpE0 : pE = 0 :=
    le_antisymm hpE_le0 (VectorLattice.bandProj_nonneg B.toSubmodule hB IsWeakUnit.nonneg)
  have hp_zero : p = 0 := by
    rw [← hp_eq, hpE0, map_zero]
  have h10 : (1 : EReal) = 0 := by
    have hσ := congrArg (fun f : UniversalCompletion E ↦ f σ₀) hp_zero
    rw [ExtendedContinuous.indicator_apply, ExtendedContinuous.zero_apply] at hσ
    have hmem : σ₀ ∈ StoneSpectrum.basicClopen B := hσ₀B
    simp only [hmem, ↓reduceIte] at hσ
    exact hσ
  exact one_ne_zero h10

/-- Order-continuity of `universalEmbedding e`: it preserves `IsGLB` of every subset of `E`. -/
theorem universalEmbedding_isGLB (e : E) [IsWeakUnit e] {S : Set E} {u : E}
    (hu : IsGLB S u) : IsGLB (universalEmbedding e '' S) (universalEmbedding e u) := by
  have hneg : IsLUB (Neg.neg '' S) (-u) := by
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact neg_le_neg (hu.1 hs), fun w hw ↦ ?_⟩
    exact neg_le.mp (hu.2 fun s hs ↦ neg_le.mp (hw ⟨s, hs, rfl⟩))
  have hlub := universalEmbedding_isLUB e hneg
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact (universalEmbedding_le_iff e).mpr (hu.1 hs),
    fun w hw ↦ ?_⟩
  have hneg_w : -universalEmbedding e u ≤ -w := by
    rw [← map_neg]
    refine hlub.2 ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rw [map_neg]
    exact neg_le_neg (hw ⟨s, hs, rfl⟩)
  exact neg_le_neg_iff.mp hneg_w

private lemma indicator_mem_range_universalEmbedding (e : E) [IsWeakUnit e]
    (C : TopologicalSpace.Clopens (VectorLattice.OgasawaraSpace E)) :
    ExtendedContinuous.indicator C ∈ Set.range (universalEmbedding e) := by
  obtain ⟨B, rfl⟩ := StoneSpectrum.basicClopen_surjective C
  exact ⟨VectorLattice.bandProj B.toSubmodule
      (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) e,
    universalEmbedding_bandProj_unit e B⟩

private lemma finiteLocus_eq_univ_of_bounded {y : UniversalCompletion E} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) : y.finiteLocus = Set.univ := by
  ext σ
  simp only [ExtendedContinuous.mem_finiteLocus, Set.mem_univ, iff_true]
  refine ⟨fun htop ↦ ?_, fun hbot ↦ ?_⟩
  · have hle : (⊤ : EReal) ≤ 1 := htop ▸ hy1 σ
    exact not_lt_of_ge hle (EReal.coe_lt_top 1)
  · have hge : (0 : EReal) ≤ ⊥ := hbot ▸ hy0 σ
    exact not_lt_of_ge hge (EReal.bot_lt_coe 0)

private lemma sum_indicator_apply (n : ℕ)
    (C : ℕ → TopologicalSpace.Clopens (VectorLattice.OgasawaraSpace E))
    (σ : VectorLattice.OgasawaraSpace E) :
    (∑ k ∈ Finset.Icc 1 (n + 1), ExtendedContinuous.indicator (C k)) σ =
      ((∑ k ∈ Finset.Icc 1 (n + 1),
        @ite ℝ (σ ∈ C k) (Classical.propDecidable _) 1 0 : ℝ) : EReal) := by
  classical
  have haux : ∀ s : Finset ℕ,
      (∑ k ∈ s, ExtendedContinuous.indicator (C k)) σ =
        ((∑ k ∈ s, if σ ∈ C k then (1 : ℝ) else 0 : ℝ) : EReal) ∧
      σ ∈ (∑ k ∈ s, ExtendedContinuous.indicator (C k)).finiteLocus := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [ExtendedContinuous.zero_apply, ExtendedContinuous.finiteLocus_zero]
    | @insert a s has ih =>
      have ha_fin : σ ∈ (ExtendedContinuous.indicator (C a)).finiteLocus := by
        simp [ExtendedContinuous.finiteLocus_indicator]
      have hite : (@ite EReal (σ ∈ C a) (Classical.propDecidable _) 1 0) =
          (((if σ ∈ C a then (1 : ℝ) else 0) : ℝ) : EReal) := by
        split_ifs <;> simp
      have heq : (∑ k ∈ insert a s, ExtendedContinuous.indicator (C k)) σ =
          ((∑ k ∈ insert a s, if σ ∈ C k then (1 : ℝ) else 0 : ℝ) : EReal) := by
        rw [Finset.sum_insert has, Finset.sum_insert has,
          ExtendedContinuous.add_apply_of_mem ha_fin ih.2, ih.1,
          ExtendedContinuous.indicator_apply, hite, ← EReal.coe_add]
      refine ⟨heq, ?_⟩
      rw [ExtendedContinuous.mem_finiteLocus, heq]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  simpa using (haux (Finset.Icc 1 (n + 1))).1

private lemma mem_range_universalEmbedding_of_nonneg_le_one (e : E) [IsWeakUnit e]
    {y : UniversalCompletion E} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ∈ Set.range (universalEmbedding e) := by
  classical
  have hy_univ : y.finiteLocus = Set.univ := finiteLocus_eq_univ_of_bounded hy0 hy1
  let U : ℕ → ℕ → Set (VectorLattice.OgasawaraSpace E) :=
    fun n k ↦ {σ | (((k : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) < y σ}
  have hU_open : ∀ n k, IsOpen (U n k) := fun n k ↦
    isOpen_lt continuous_const y.toContinuousMap.continuous
  let C : ℕ → ℕ → TopologicalSpace.Clopens (VectorLattice.OgasawaraSpace E) :=
    fun n k ↦ ⟨closure (U n k), ⟨isClosed_closure, ExtremallyDisconnected.open_closure _
      (hU_open n k)⟩⟩
  let s : ℕ → UniversalCompletion E := fun n ↦
    (1 / (n + 1 : ℝ)) • ∑ k ∈ Finset.Icc 1 (n + 1), ExtendedContinuous.indicator (C n k)
  have hs_range : ∀ n : ℕ, s n ∈ Set.range (universalEmbedding e) := fun n ↦ by
    have hsum : ∑ k ∈ Finset.Icc 1 (n + 1), ExtendedContinuous.indicator (C n k) ∈
        (LinearMap.range (universalEmbedding e)) :=
      Submodule.sum_mem _ fun k _ ↦ indicator_mem_range_universalEmbedding e (C n k)
    exact (LinearMap.range (universalEmbedding e)).smul_mem (1 / (n + 1 : ℝ)) hsum
  have hs_le : ∀ n : ℕ, s n ≤ y := fun n σ ↦ by
    dsimp only
    dsimp only [s]
    have hsum_fin : σ ∈ (∑ k ∈ Finset.Icc 1 (n + 1),
        ExtendedContinuous.indicator (C n k)).finiteLocus := by
      rw [ExtendedContinuous.mem_finiteLocus, sum_indicator_apply]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    rw [ExtendedContinuous.smul_apply_of_mem (1 / (n + 1 : ℝ)) hsum_fin,
      sum_indicator_apply, ← EReal.coe_mul, ← coe_toReal_of_mem (hy_univ.symm ▸ Set.mem_univ σ)]
    refine EReal.coe_le_coe ?_
    set A : Finset ℕ := (Finset.Icc 1 (n + 1)).filter fun k ↦ σ ∈ C n k
    have hsum_card : (∑ k ∈ Finset.Icc 1 (n + 1),
        if σ ∈ C n k then (1 : ℝ) else 0) = (A.card : ℝ) := by
      simp [A, Finset.sum_boole]
    rw [hsum_card]
    rcases Nat.eq_zero_or_pos A.card with hcard0 | hcard_pos
    · rw [hcard0, Nat.cast_zero, mul_zero]
      exact nonneg_toReal_of_nonneg hy0 (hy_univ.symm ▸ Set.mem_univ σ)
    · have hAnti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → σ ∈ C n k₂ → σ ∈ C n k₁ := fun hle hmem ↦ by
        refine closure_mono (fun τ hτ ↦ ?_) hmem
        exact lt_of_le_of_lt (EReal.coe_le_coe (div_le_div_of_nonneg_right
          (Nat.cast_le.mpr hle) (by positivity))) hτ
      have hcard_mem : σ ∈ C n A.card := by
        by_contra hnot
        have hsub : A ⊆ Finset.Icc 1 (A.card - 1) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hk_lt : k < A.card := by
            by_contra hge
            push Not at hge
            exact hnot (hAnti hge (Finset.mem_filter.mp hk).2)
          exact Finset.mem_Icc.mpr ⟨hk1, Nat.le_sub_one_of_lt hk_lt⟩
        have hle_card := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle_card
        omega
      have hle_y : ((((A.card : ℝ) / (n + 1 : ℝ)) : ℝ) : EReal) ≤ y σ := by
        have hclosed : IsClosed {τ : VectorLattice.OgasawaraSpace E |
            (((A.card : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) ≤ y τ} :=
          isClosed_le continuous_const y.toContinuousMap.continuous
        have hsub_u : U n A.card ⊆ {τ : VectorLattice.OgasawaraSpace E |
            (((A.card : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) ≤ y τ} := fun τ hτ ↦ by
          change (((A.card : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) < y τ at hτ
          change (((A.card : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) ≤ y τ
          exact le_of_lt hτ
        exact hclosed.closure_subset_iff.mpr hsub_u hcard_mem
      rw [← coe_toReal_of_mem (hy_univ.symm ▸ Set.mem_univ σ)] at hle_y
      simpa [one_div, div_eq_inv_mul] using EReal.coe_le_coe_iff.mp hle_y
  have hy_sub_le : ∀ n : ℕ, y - (2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E) ≤ s n :=
    fun n σ ↦ by
      dsimp only
      dsimp only [s]
      have hsum_fin : σ ∈ (∑ k ∈ Finset.Icc 1 (n + 1),
          ExtendedContinuous.indicator (C n k)).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus, sum_indicator_apply]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      have h1_fin : σ ∈ (1 : UniversalCompletion E).finiteLocus := by
        simp [ExtendedContinuous.finiteLocus_one]
      have h2_fin : σ ∈ ((2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E)).finiteLocus := by
        rw [ExtendedContinuous.mem_finiteLocus,
          ExtendedContinuous.smul_apply_of_mem (2 / (n + 1 : ℝ)) h1_fin,
          ExtendedContinuous.one_apply, mul_one]
        exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
      rw [ExtendedContinuous.sub_apply_of_mem (hy_univ.symm ▸ Set.mem_univ σ) h2_fin,
        ExtendedContinuous.smul_apply_of_mem (2 / (n + 1 : ℝ)) h1_fin,
        ExtendedContinuous.one_apply, mul_one,
        ExtendedContinuous.smul_apply_of_mem (1 / (n + 1 : ℝ)) hsum_fin,
        sum_indicator_apply, ← EReal.coe_mul,
        ← coe_toReal_of_mem (hy_univ.symm ▸ Set.mem_univ σ), ← EReal.coe_sub]
      refine EReal.coe_le_coe ?_
      set t : ℝ := (y σ).toReal
      have ht0 : 0 ≤ t := nonneg_toReal_of_nonneg hy0 (hy_univ.symm ▸ Set.mem_univ σ)
      have ht1 : t ≤ 1 := by
        have hle := hy1 σ
        dsimp only at hle
        rw [ExtendedContinuous.one_apply, ← coe_toReal_of_mem (hy_univ.symm ▸ Set.mem_univ σ),
          ← EReal.coe_one] at hle
        exact EReal.coe_le_coe_iff.mp hle
      set A : Finset ℕ := (Finset.Icc 1 (n + 1)).filter fun k ↦ σ ∈ C n k
      have hsum_card : (∑ k ∈ Finset.Icc 1 (n + 1),
          if σ ∈ C n k then (1 : ℝ) else 0) = (A.card : ℝ) := by
        simp [A, Finset.sum_boole]
      rw [hsum_card]
      set j : ℕ := ⌊(n + 1 : ℝ) * t⌋₊
      have hj_le : (j : ℝ) ≤ (n + 1 : ℝ) * t := Nat.floor_le (by positivity)
      have hlt_j : (n + 1 : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_le_n1 : j ≤ n + 1 := by
        have h1 : (j : ℝ) ≤ (n + 1 : ℝ) := hj_le.trans (by nlinarith)
        exact_mod_cast h1
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · have ht_lt : t < 1 / (n + 1 : ℝ) := by
          rw [hj0, Nat.cast_zero, zero_add] at hlt_j
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have hnonneg : 0 ≤ 1 / (n + 1 : ℝ) * (A.card : ℝ) := by positivity
        have hneg : t - 2 / (n + 1 : ℝ) ≤ 0 := by
          have : 1 / (n + 1 : ℝ) ≤ 2 / (n + 1 : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        exact hneg.trans hnonneg
      · have hsub : Finset.Icc 1 (j - 1) ⊆ A := fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkj : k ≤ j - 1 := (Finset.mem_Icc.mp hk).2
          have hk_lt_j : (k : ℝ) < (j : ℝ) := by
            have : k < j := by omega
            exact_mod_cast this
          have hk_lt_t : (k : ℝ) / (n + 1 : ℝ) < t := by
            rw [div_lt_iff₀ (by positivity)]
            linarith
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, subset_closure ?_⟩
          change (((k : ℝ) / (n + 1 : ℝ) : ℝ) : EReal) < y σ
          rw [← coe_toReal_of_mem (hy_univ.symm ▸ Set.mem_univ σ)]
          exact EReal.coe_lt_coe hk_lt_t
        have hcard_ge : j - 1 ≤ A.card := by
          simpa [Nat.card_Icc] using Finset.card_le_card hsub
        have hcard_ge_r : (j : ℝ) - 1 ≤ (A.card : ℝ) := by
          have h1 : ((j - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hcard_ge
          rwa [Nat.cast_sub hj_pos, Nat.cast_one] at h1
        have hpos_d : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hbound : ((j : ℝ) - 1) / (n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) * (A.card : ℝ) := by
          rw [one_div, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hcard_ge_r (inv_nonneg.mpr hpos_d.le)
        have hbound2 : t - 2 / (n + 1 : ℝ) ≤ ((j : ℝ) - 1) / (n + 1 : ℝ) := by
          rw [sub_div]
          have : (n + 1 : ℝ) * t ≤ (j : ℝ) + 1 := hlt_j.le
          have hmul := div_le_div_of_nonneg_right this hpos_d.le
          rw [mul_div_cancel_left₀ _ hpos_d.ne', add_div] at hmul
          have h2 : (2 : ℝ) / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by ring
          linarith
        exact hbound2.trans hbound
  have hLUB_s : IsLUB (Set.range s) y := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hs_le n, fun w hw ↦ ?_⟩
    have hpos_zero : (y - w)⁺ = 0 := by
      refine eq_zero_of_smul_le (posPart_nonneg (y - w))
        (y := (2 : ℝ) • (1 : UniversalCompletion E)) fun n ↦ ?_
      rcases n with _ | n
      · simp [smul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          (zero_le_one : (0 : UniversalCompletion E) ≤ 1)]
      · have hsn : s n ≤ w := hw ⟨n, rfl⟩
        have hsub : y - w ≤ (2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E) := by
          have h1 := hy_sub_le n
          have h2 : y - (2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E) ≤ w := h1.trans hsn
          exact sub_le_iff_le_add.mpr (by
            have h3 := add_le_add_right h2 ((2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E))
            rwa [add_sub_cancel] at h3)
        have hpos_le : (y - w)⁺ ≤ (2 / (n + 1 : ℝ)) • (1 : UniversalCompletion E) :=
          sup_le hsub (smul_nonneg (by positivity) zero_le_one)
        have hmul := smul_le_smul_of_nonneg_left hpos_le
          (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
        rw [smul_smul, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ (2 : ℝ) (by positivity : (n : ℝ) + 1 ≠ 0)] at hmul
        simpa only [Nat.cast_add, Nat.cast_one] using hmul
    exact sub_nonpos.mp (posPart_eq_zero.mp hpos_zero)
  choose a ha using hs_range
  have ha_le : ∀ n : ℕ, a n ≤ e := fun n ↦ by
    rw [← universalEmbedding_le_iff e, ha n, universalEmbedding_unit e]
    exact (hs_le n).trans hy1
  have hbdd_a : BddAbove (Set.range a) := ⟨e, by rintro _ ⟨n, rfl⟩; exact ha_le n⟩
  have hLUB_a : IsLUB (Set.range a) (sSup (Set.range a)) :=
    isLUB_csSup (Set.range_nonempty a) hbdd_a
  have hLUB_img := universalEmbedding_isLUB e hLUB_a
  have himg_eq : universalEmbedding e '' Set.range a = Set.range s := by
    ext z
    exact ⟨by rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (ha n).symm⟩,
      by rintro ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, ha n⟩⟩
  rw [himg_eq] at hLUB_img
  exact ⟨sSup (Set.range a), hLUB_img.unique hLUB_s⟩

/-- Every natural truncation `y ⊓ (n : ℝ) • 1` of a nonnegative `y : UniversalCompletion E` lies
in the range of `universalEmbedding e`. -/
theorem truncate_mem_range_universalEmbedding (e : E) [IsWeakUnit e] {y : UniversalCompletion E}
    (hy : 0 ≤ y) (n : ℕ) :
    y ⊓ (n : ℝ) • (1 : UniversalCompletion E) ∈ Set.range (universalEmbedding e) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    rw [map_zero, Nat.cast_zero, zero_smul, inf_eq_right.mpr hy]
  · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set z : UniversalCompletion E := (n : ℝ)⁻¹ • (y ⊓ (n : ℝ) • (1 : UniversalCompletion E))
    have hz0 : 0 ≤ z :=
      smul_nonneg (inv_nonneg.mpr hnr.le) (le_inf hy (smul_nonneg hnr.le zero_le_one))
    have hz1 : z ≤ 1 := by
      have h1 := smul_le_smul_of_nonneg_left
        (inf_le_right : y ⊓ (n : ℝ) • (1 : UniversalCompletion E) ≤ (n : ℝ) • 1)
        (inv_nonneg.mpr hnr.le)
      rwa [smul_smul, inv_mul_cancel₀ hnr.ne', one_smul] at h1
    obtain ⟨a, ha⟩ := mem_range_universalEmbedding_of_nonneg_le_one e hz0 hz1
    refine ⟨(n : ℝ) • a, ?_⟩
    rw [map_smul, ha, smul_smul, mul_inv_cancel₀ hnr.ne', one_smul]

private lemma mem_range_universalEmbedding_of_nonneg_le (e : E) [IsWeakUnit e]
    {y : UniversalCompletion E} {x : E} (hy : 0 ≤ y) (h : y ≤ universalEmbedding e x) :
    y ∈ Set.range (universalEmbedding e) := by
  have htrunc : ∀ n : ℕ, ∃ z : E,
      universalEmbedding e z = y ⊓ (n : ℝ) • (1 : UniversalCompletion E) :=
    fun n ↦ truncate_mem_range_universalEmbedding e hy n
  choose z hz using htrunc
  have hz_le : ∀ n : ℕ, z n ≤ x := fun n ↦ by
    rw [← universalEmbedding_le_iff e, hz n]
    exact inf_le_left.trans h
  have hLUB_z : IsLUB (Set.range z) (sSup (Set.range z)) :=
    isLUB_csSup (Set.range_nonempty z) ⟨x, by rintro _ ⟨n, rfl⟩; exact hz_le n⟩
  have hLUB_img := universalEmbedding_isLUB e hLUB_z
  have himg_eq : universalEmbedding e '' Set.range z =
      Set.range fun n : ℕ ↦ y ⊓ (n : ℝ) • (1 : UniversalCompletion E) := by
    ext w
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hz]
  rw [himg_eq] at hLUB_img
  exact ⟨sSup (Set.range z), hLUB_img.unique (extendedContinuous_isLUB_truncate_nat hy)⟩

/-- **Order-ideal theorem**: the range of `universalEmbedding e` is an order ideal in
`UniversalCompletion E`: if `|y| ≤ universalEmbedding e x`, then `y` lies in the range of
`universalEmbedding e`. -/
theorem mem_range_universalEmbedding_of_abs_le (e : E) [IsWeakUnit e]
    {y : UniversalCompletion E} {x : E} (h : |y| ≤ universalEmbedding e x) :
    y ∈ Set.range (universalEmbedding e) := by
  obtain ⟨a, ha⟩ := mem_range_universalEmbedding_of_nonneg_le e (posPart_nonneg y)
    ((sup_le (le_abs_self y) (abs_nonneg y)).trans h)
  obtain ⟨b, hb⟩ := mem_range_universalEmbedding_of_nonneg_le e (negPart_nonneg y)
    ((sup_le (neg_le_abs y) (abs_nonneg y)).trans h)
  refine ⟨a - b, ?_⟩
  rw [map_sub, ha, hb, posPart_sub_negPart]

/-- The range of `universalEmbedding e` as an `OrderIdeal (UniversalCompletion E)`. -/
noncomputable def universalEmbeddingOrderIdeal (e : E) [IsWeakUnit e] :
    OrderIdeal (UniversalCompletion E) where
  toSubmodule := LinearMap.range (universalEmbedding e)
  solid' _ _ hxy hy := by
    obtain ⟨x, rfl⟩ := hy
    exact mem_range_universalEmbedding_of_abs_le e (hxy.trans (by rw [← universalEmbedding_abs]))

/-- Membership characterization for `universalEmbeddingOrderIdeal`. -/
@[simp]
theorem mem_universalEmbeddingOrderIdeal_iff (e : E) [IsWeakUnit e]
    {y : UniversalCompletion E} :
    y ∈ universalEmbeddingOrderIdeal e ↔ y ∈ Set.range (universalEmbedding e) := Iff.rfl

/-- The range of `universalEmbedding e` is order dense in `UniversalCompletion E`. -/
theorem range_universalEmbedding_isOrderDense (e : E) [IsWeakUnit e] :
    IsOrderDense (Set.range (universalEmbedding e)) := by
  intro y hy
  have hy0 : 0 ≤ y ⊓ 1 := le_inf hy.le zero_le_one
  have hy1 : y ⊓ 1 ≤ 1 := inf_le_right
  have hy_pos : 0 < y ⊓ 1 := by
    refine lt_of_le_of_ne hy0 fun h0 ↦ ?_
    have hnot : ¬ y ≤ 0 := hy.not_ge
    apply hnot
    refine ExtendedContinuous.le_of_dense y.dense_finiteLocus fun ω _ ↦ ?_
    have hmin : (y ⊓ 1) ω = (0 : UniversalCompletion E) ω := congrArg (fun f ↦ f ω) h0.symm
    rw [ExtendedContinuous.inf_apply, ExtendedContinuous.one_apply,
      ExtendedContinuous.zero_apply] at hmin
    rcases min_cases (y ω) (1 : EReal) with ⟨hl, _⟩ | ⟨hr, hle⟩
    · exact (hl.symm.trans hmin).le
    · rw [hr] at hmin
      exact False.elim (one_ne_zero hmin)
  have hz_mem : y ⊓ 1 ∈ Set.range (universalEmbedding e) := by
    refine mem_range_universalEmbedding_of_abs_le e (x := e) ?_
    rw [abs_of_nonneg hy0, universalEmbedding_unit e]
    exact hy1
  exact ⟨y ⊓ 1, hz_mem, hy_pos, inf_le_left⟩

end DedekindCompleteEmbedding

section ConcreteWitnesses

/-- The canonical universal embedding of `ℝ` with weak unit `1` is bijective. -/
theorem universalEmbedding_real_bijective :
    ∃ (hA : IsArchimedeanLatticeGroup ℝ) (hU : IsWeakUnit (1 : ℝ)),
      Function.Bijective (@universalEmbedding ℝ _ _ _ _ _ hA 1 hU) := by
  have hA : IsArchimedeanLatticeGroup ℝ :=
    isArchimedeanLatticeGroup_of_conditionallyComplete ℝ
  have hU : IsWeakUnit (1 : ℝ) :=
    (isWeakUnit_iff (1 : ℝ)).mpr ⟨zero_le_one, fun x hx ↦ by
      by_contra hne
      have hpos : 0 < |x| := abs_pos.mpr hne
      exact (lt_min hpos zero_lt_one).ne' hx⟩
  refine ⟨hA, hU, @universalEmbedding_injective ℝ _ _ _ _ _ hA 1 hU, fun y ↦ ?_⟩
  obtain ⟨σ₀⟩ := VectorLattice.nonempty_ogasawaraSpace_real
  have hsub := VectorLattice.subsingleton_ogasawaraSpace_real
  have hfin : σ₀ ∈ y.finiteLocus := by
    have : Nonempty (VectorLattice.OgasawaraSpace ℝ) := ⟨σ₀⟩
    obtain ⟨τ, hτ⟩ := y.dense_finiteLocus.nonempty
    rwa [Subsingleton.elim σ₀ τ]
  refine ⟨(y σ₀).toReal, ?_⟩
  refine ExtendedContinuous.ext_on_dense y.dense_finiteLocus fun σ _ ↦ ?_
  rw [Subsingleton.elim σ σ₀]
  have h1_fin : σ₀ ∈ (1 : UniversalCompletion ℝ).finiteLocus := by
    simp [ExtendedContinuous.finiteLocus_one]
  have heq : @universalEmbedding ℝ _ _ _ _ _ hA 1 hU (y σ₀).toReal =
      (y σ₀).toReal • (1 : UniversalCompletion ℝ) := by
    have hsm := (@universalEmbedding ℝ _ _ _ _ _ hA 1 hU).map_smul (y σ₀).toReal (1 : ℝ)
    simpa only [smul_eq_mul, mul_one, @universalEmbedding_unit ℝ _ _ _ _ _ hA 1 hU] using hsm
  rw [heq, ExtendedContinuous.smul_apply_of_mem (y σ₀).toReal h1_fin,
    ExtendedContinuous.one_apply, mul_one, coe_toReal_of_mem hfin]

/-- On `Fin 2 → ℝ` with weak unit `1`, the canonical universal embedding is injective and sends
the first-coordinate band projection of `1` to a strictly nontrivial clopen indicator between
`0` and `1`. -/
theorem universalEmbedding_fin_two_nontrivial_bandProj :
    ∃ (hA : IsArchimedeanLatticeGroup (Fin 2 → ℝ)),
      Function.Injective (@universalEmbedding (Fin 2 → ℝ) _ _ _ _ _ hA 1 instIsWeakUnitOneFinTwo) ∧
      ∃ B : VectorLattice.BandLattice (Fin 2 → ℝ),
        0 < @universalEmbedding (Fin 2 → ℝ) _ _ _ _ _ hA 1 instIsWeakUnitOneFinTwo
          (VectorLattice.bandProj B.toSubmodule
            (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) 1) ∧
        @universalEmbedding (Fin 2 → ℝ) _ _ _ _ _ hA 1 instIsWeakUnitOneFinTwo
          (VectorLattice.bandProj B.toSubmodule
            (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand) 1) < 1 := by
  have hA : IsArchimedeanLatticeGroup (Fin 2 → ℝ) :=
    isArchimedeanLatticeGroup_of_conditionallyComplete (Fin 2 → ℝ)
  have : IsArchimedeanLatticeGroup (Fin 2 → ℝ) := hA
  refine ⟨hA, universalEmbedding_injective (1 : Fin 2 → ℝ), ?_⟩
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let B : VectorLattice.BandLattice (Fin 2 → ℝ) := VectorLattice.principalBandElem e₀
  refine ⟨B, ?_, ?_⟩
  · have hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
    have hproj_eq : VectorLattice.bandProj B.toSubmodule hB (1 : Fin 2 → ℝ) = e₀ := by
      refine VectorLattice.bandProj_eq_of_decomp hB (c := (![0, 1] : Fin 2 → ℝ))
        (VectorLattice.mem_principalBandElem_self e₀) ?_ ?_
      · intro y hy
        have hye1 : VectorLattice.Disjoint (![0, 1] : Fin 2 → ℝ) e₀ := by
          rw [VectorLattice.disjoint_iff]
          ext i
          fin_cases i <;> simp [e₀]
        have hcomp : (![0, 1] : Fin 2 → ℝ) ∈ Bᶜ :=
          VectorLattice.mem_compl_principalBandElem_iff.mpr hye1
        exact hcomp y hy
      · ext i
        fin_cases i <;> simp [e₀]
    rw [hproj_eq]
    have h0_lt : (0 : Fin 2 → ℝ) < e₀ := by
      refine lt_of_le_of_ne (fun i ↦ by fin_cases i <;> simp [e₀]) fun h ↦ ?_
      have h0 := congrFun h 0
      simp [e₀] at h0
    refine lt_of_le_of_ne ?_ ?_
    · rw [← map_zero (universalEmbedding (1 : Fin 2 → ℝ))]
      exact (universalEmbedding_le_iff (1 : Fin 2 → ℝ)).mpr h0_lt.le
    · intro hEq
      have h0 := universalEmbedding_injective (1 : Fin 2 → ℝ)
        ((map_zero (universalEmbedding (1 : Fin 2 → ℝ))).trans hEq)
      exact h0_lt.ne h0
  · have hB := VectorLattice.isProjectionBand_of_conditionallyCompleteLattice B.isBand
    have hproj_eq : VectorLattice.bandProj B.toSubmodule hB (1 : Fin 2 → ℝ) = e₀ := by
      refine VectorLattice.bandProj_eq_of_decomp hB (c := (![0, 1] : Fin 2 → ℝ))
        (VectorLattice.mem_principalBandElem_self e₀) ?_ ?_
      · intro y hy
        have hye1 : VectorLattice.Disjoint (![0, 1] : Fin 2 → ℝ) e₀ := by
          rw [VectorLattice.disjoint_iff]
          ext i
          fin_cases i <;> simp [e₀]
        exact (VectorLattice.mem_compl_principalBandElem_iff.mpr hye1) y hy
      · ext i
        fin_cases i <;> simp [e₀]
    rw [hproj_eq]
    have h_lt1 : e₀ < (1 : Fin 2 → ℝ) := by
      refine lt_of_le_of_ne (fun i ↦ by fin_cases i <;> simp [e₀]) fun h ↦ ?_
      have h1 := congrFun h 1
      simp [e₀] at h1
    refine lt_of_le_of_ne ?_ ?_
    · rw [← universalEmbedding_unit (1 : Fin 2 → ℝ)]
      exact (universalEmbedding_le_iff (1 : Fin 2 → ℝ)).mpr h_lt1.le
    · intro hEq
      have h1 := universalEmbedding_injective (1 : Fin 2 → ℝ)
        (hEq.trans (universalEmbedding_unit (1 : Fin 2 → ℝ)).symm)
      exact h_lt1.ne h1

end ConcreteWitnesses

end PaperLib.RieszSpace
