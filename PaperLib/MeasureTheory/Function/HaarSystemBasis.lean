module

public import PaperLib.Analysis.BallCovering.BasisConstants
public import PaperLib.MeasureTheory.Function.HaarSystemSpace

import Mathlib.Analysis.Normed.Module.Bases

/-!
# Dyadic Averaging Projections and the Monotone Haar Basis

This module establishes the Schauder basis properties of the breadth-first Haar system in any
Haar system space `X` over `[0, 1]`:

1. **Dyadic averaging projections on `unitInterval.haarSpan` and `X`**:
   `unitInterval.dyadicProjHaarSpan` and `HaarSystemSpace.dyadicProjHaar` are norm-`1` projections
   commuting with `HaarSystemSpace.toL1`, nested via `P n ∘ P m = P (min n m)`, and converging
   strongly to the identity (`[Prim 2022, Proposition 2.13(c)]`).
2. **Monotone Haar Schauder basis & injectivity of `toL1`**:
   `HaarSystemSpace.haarBasis` is a monotone Schauder basis of `X` (`isMonotone_haarBasis`), and
   `HaarSystemSpace.toL1` is injective (`toL1_injective`, `[Prim 2022, Proposition 2.13(a),(c)]`).

## References

* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II: Function Spaces*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete 97, Springer (1979), Proposition 2.c.1.
* R. Lechner, P. Motakis, P. F. X. Müller, and Th. Schlumprecht, *Categorization of
  rearangement-invariant Banach function spaces via the Haar system*, Forum Math. Sigma 10
  (2022), e32, Proposition 2.13.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal unitInterval

namespace MeasureTheory

namespace unitInterval

/-- The `n`-th dyadic support cell on `[0, 1]`, equal to `Set.univ` for `n = 0` and
`TauCeti.unitInterval.dyadicCell n` for `n ≥ 1`. -/
def haarSupportCell (n : ℕ) : Set I :=
  if n = 0 then Set.univ else TauCeti.unitInterval.dyadicCell n

@[simp]
theorem haarSupportCell_zero : haarSupportCell 0 = Set.univ :=
  ite_eq_left rfl

theorem haarSupportCell_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    haarSupportCell n = TauCeti.unitInterval.dyadicCell n :=
  ite_eq_right hn

theorem measurableSet_haarSupportCell (n : ℕ) : MeasurableSet (haarSupportCell n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [haarSupportCell_of_ne_zero hn]
    exact TauCeti.unitInterval.measurableSet_dyadicCell n

theorem volume_haarSupportCell_pos (n : ℕ) : 0 < volume (haarSupportCell n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [haarSupportCell_of_ne_zero hn,
      TauCeti.unitInterval.volume_dyadicCell (Nat.pos_of_ne_zero hn)]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

theorem volume_haarSupportCell_ne_top (n : ℕ) : volume (haarSupportCell n) ≠ ⊤ :=
  measure_ne_top volume _

theorem volume_haarSupportCell_real_pos (n : ℕ) : 0 < (volume (haarSupportCell n)).toReal :=
  ENNReal.toReal_pos (volume_haarSupportCell_pos n).ne' (volume_haarSupportCell_ne_top n)

theorem haarFun_sq_ae_eq_indicator (n : ℕ) :
    (fun t : I ↦ TauCeti.unitInterval.haarFun n t ^ 2) =ᵐ[volume]
      (haarSupportCell n).indicator (1 : I → ℝ) := by
  refine ae_of_all _ fun t ↦ ?_
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [haarSupportCell_of_ne_zero hn]
    by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell n
    · rw [Set.indicator_of_mem ht, Pi.one_apply]
      rcases (TauCeti.unitInterval.dyadicCell_eq_union (Nat.pos_of_ne_zero hn)).subset ht with
        hL | hR
      · rw [TauCeti.unitInterval.haarFun_eq_one (Nat.pos_of_ne_zero hn) hL]; norm_num
      · rw [TauCeti.unitInterval.haarFun_eq_neg_one (Nat.pos_of_ne_zero hn) hR]; norm_num
    · rw [Set.indicator_of_notMem ht,
        TauCeti.unitInterval.haarFun_eq_zero (Nat.pos_of_ne_zero hn) ht]
      norm_num

theorem integral_haarFun_mul_self (n : ℕ) :
    ∫ t : I, TauCeti.unitInterval.haarFun n t * TauCeti.unitInterval.haarFun n t =
      (volume (haarSupportCell n)).toReal := by
  have hsq : (fun t : I ↦ TauCeti.unitInterval.haarFun n t * TauCeti.unitInterval.haarFun n t) =
      (fun t : I ↦ TauCeti.unitInterval.haarFun n t ^ 2) := funext fun t ↦ (sq _).symm
  rw [hsq, integral_congr_ae (haarFun_sq_ae_eq_indicator n),
    integral_indicator_one (measurableSet_haarSupportCell n), measureReal_def]

theorem integral_haarFun_mul_of_ne {n m : ℕ} (hnm : n ≠ m) :
    ∫ t : I, TauCeti.unitInterval.haarFun n t * TauCeti.unitInterval.haarFun m t = 0 := by
  wlog hlt : n < m generalizing n m
  · have hgt : m < n := lt_of_le_of_ne (not_lt.mp hlt) hnm.symm
    simpa only [mul_comm] using this hnm.symm hgt
  have hm : 0 < m := Nat.zero_lt_of_lt hlt
  have hmeas : Measurable[MeasurableSpace.comap (TauCeti.unitInterval.dyadicAtom m) ⊤]
      (TauCeti.unitInterval.haarFun n) := by
    rw [← TauCeti.unitInterval.dyadicFiltration_eq_comap_dyadicAtom m]
    exact (TauCeti.unitInterval.measurable_haarFun_dyadicFiltration n).mono
      (TauCeti.unitInterval.dyadicFiltration.mono (by omega)) le_rfl
  obtain ⟨x₀, hx₀⟩ : (TauCeti.unitInterval.dyadicCell m).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (by
      rw [TauCeti.unitInterval.volume_dyadicCell hm]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  obtain ⟨S, -, hS⟩ := hmeas (measurableSet_singleton (TauCeti.unitInterval.haarFun n x₀))
  have hmS : m ∈ S := by
    have hx₀_pre : x₀ ∈ TauCeti.unitInterval.haarFun n ⁻¹' {TauCeti.unitInterval.haarFun n x₀} :=
      rfl
    rw [← hS] at hx₀_pre
    have hatom₀ : TauCeti.unitInterval.dyadicAtom m x₀ = m :=
      (TauCeti.unitInterval.dyadicAtom_eq_iff ⟨le_rfl, by omega⟩).mpr hx₀
    simpa [hatom₀] using hx₀_pre
  have hprod : (fun t : I ↦ TauCeti.unitInterval.haarFun n t * TauCeti.unitInterval.haarFun m t) =
      fun t : I ↦ TauCeti.unitInterval.haarFun n x₀ * TauCeti.unitInterval.haarFun m t := by
    ext t
    by_cases ht : t ∈ TauCeti.unitInterval.dyadicCell m
    · have hatom : TauCeti.unitInterval.dyadicAtom m t = m :=
        (TauCeti.unitInterval.dyadicAtom_eq_iff ⟨le_rfl, by omega⟩).mpr ht
      have ht_pre : t ∈ TauCeti.unitInterval.dyadicAtom m ⁻¹' S := by
        simpa [hatom] using hmS
      rw [hS] at ht_pre
      have hnt : TauCeti.unitInterval.haarFun n t = TauCeti.unitInterval.haarFun n x₀ := ht_pre
      rw [hnt]
    · rw [TauCeti.unitInterval.haarFun_eq_zero hm ht, mul_zero, mul_zero]
  rw [hprod, integral_const_mul, TauCeti.unitInterval.integral_haarFun hm, mul_zero]

private lemma dyadicCell_two_pow_add_eq (k i : ℕ) (hi : i < 2 ^ k) :
    TauCeti.unitInterval.dyadicCell (2 ^ k + i) =
      TauCeti.unitInterval.cellIdx (2 ^ k) ⁻¹' {i} := by
  have hpos : 0 < 2 ^ k + i := Nat.add_pos_left (Nat.two_pow_pos k) i
  have hlog : Nat.log 2 (2 ^ k + i) = k := by
    have hlt_pow : 2 ^ Nat.log 2 (2 ^ k + i) < 2 ^ (k + 1) :=
      (Nat.pow_log_le_self 2 hpos.ne').trans_lt (by rw [pow_succ']; omega)
    have hlt : Nat.log 2 (2 ^ k + i) < k + 1 :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt_pow
    exact le_antisymm (Nat.lt_succ_iff.mp hlt)
      (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _))
  rw [TauCeti.unitInterval.dyadicCell_eq_preimage_cellIdx hpos, hlog, Nat.add_sub_cancel_left]

private lemma dyadicStep_apply_of_lt {k i : ℕ} (hi : i < 2 ^ k) (c : ℕ → ℝ)
    {x : I} (hx : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i)) :
    (∑ j ∈ Finset.range (2 ^ k),
      c j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ)) x = c i := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp [Set.indicator_of_mem hx]
  · intro j hj hji
    have hx_idx : TauCeti.unitInterval.cellIdx (2 ^ k) x = i :=
      (dyadicCell_two_pow_add_eq k i hi).subset hx
    have hnot : x ∉ TauCeti.unitInterval.dyadicCell (2 ^ k + j) := by
      rw [dyadicCell_two_pow_add_eq k j (Finset.mem_range.mp hj)]
      simpa [hx_idx] using hji.symm
    simp [Set.indicator_of_notMem hnot]

/-- Two functions in `unitInterval.haarSpan` that are a.e. equal on `[0, 1]` are identical. -/
theorem eq_of_ae_eq_of_mem_haarSpan {f g : I → ℝ} (hf : f ∈ haarSpan) (hg : g ∈ haarSpan)
    (hfg : f =ᵐ[volume] g) : f = g := by
  have hdiff : f - g ∈ haarSpan := Submodule.sub_mem haarSpan hf hg
  obtain ⟨k, c, hkc⟩ := exists_dyadicStep_of_mem_haarSpan hdiff
  ext x
  let i := TauCeti.unitInterval.cellIdx (2 ^ k) x
  have hi : i < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
  have hx_cell : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i) := by
    rw [dyadicCell_two_pow_add_eq k i hi]; rfl
  have hcell_pos : 0 < volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) := by
    rw [TauCeti.unitInterval.volume_dyadicCell (by omega)]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hinter : (TauCeti.unitInterval.dyadicCell (2 ^ k + i) ∩ {y : I | f y = g y}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_compl : TauCeti.unitInterval.dyadicCell (2 ^ k + i) ⊆ {y : I | f y ≠ g y} := by
      intro z hz hzeq
      exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzeq⟩
    exact hcell_pos.ne' (measure_mono_null hsub_compl (ae_iff.mp hfg))
  obtain ⟨z, hz_cell, hz_eq⟩ := hinter
  have hfx : (f - g) x = c i := by
    rw [hkc]; exact dyadicStep_apply_of_lt hi c hx_cell
  have hfz : (f - g) z = c i := by
    rw [hkc]; exact dyadicStep_apply_of_lt hi c hz_cell
  have hsub0 : (f - g) x = 0 := by
    rw [hfx, ← hfz, Pi.sub_apply, sub_eq_zero.mpr hz_eq]
  exact sub_eq_zero.mp hsub0

/-- The canonical embedding of `unitInterval.haarSpan` into `Lp ℝ p (volume : Measure I)` is
injective for every `p : ℝ≥0∞`. -/
theorem toLp_haarSpan_injective (p : ℝ≥0∞) :
    Function.Injective (fun f : haarSpan ↦ (memLp_of_mem_haarSpan p f.2).toLp f.1) := by
  intro f g hfg
  have hae : f.1 =ᵐ[volume] g.1 :=
    (memLp_of_mem_haarSpan p f.2).coeFn_toLp.symm.trans
      ((Lp.ext_iff.mp hfg).trans (memLp_of_mem_haarSpan p g.2).coeFn_toLp)
  exact Subtype.ext (eq_of_ae_eq_of_mem_haarSpan f.2 g.2 hae)

/-- Dyadic averaging projection of rank `N` acting on `unitInterval.haarSpan`. -/
def dyadicProjHaarSpan (N : ℕ) : haarSpan →ₗ[ℝ] haarSpan where
  toFun f :=
    if N = 0 then 0
    else ∑ n ∈ Finset.Ico N (2 * N),
      (⨍ y in TauCeti.unitInterval.dyadicCell n, f.1 y) •
        ⟨(TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ),
          indicator_dyadicCell_mem_haarSpan n⟩
  map_add' f g := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp only [ite_eq_right hN, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      simp only [setAverage_eq, smul_eq_mul, ← mul_add]
      congr 1
      exact integral_add
        ((memLp_of_mem_haarSpan 1 f.2).integrable le_rfl).integrableOn
        ((memLp_of_mem_haarSpan 1 g.2).integrable le_rfl).integrableOn
  map_smul' c f := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · simp only [ite_eq_right hN, RingHom.id_apply, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 1
      simp only [setAverage_eq, smul_eq_mul]
      rw [← mul_left_comm]
      congr 1
      exact integral_const_mul c f.1

@[simp]
theorem dyadicProjHaarSpan_zero (f : haarSpan) : dyadicProjHaarSpan 0 f = 0 := by
  simp [dyadicProjHaarSpan]

theorem dyadicProjHaarSpan_of_ne_zero {N : ℕ} (hN : N ≠ 0) (f : haarSpan) :
    dyadicProjHaarSpan N f = ∑ n ∈ Finset.Ico N (2 * N),
      (⨍ y in TauCeti.unitInterval.dyadicCell n, f.1 y) •
        ⟨(TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ),
          indicator_dyadicCell_mem_haarSpan n⟩ := by
  simp [dyadicProjHaarSpan, hN]

/-- `dyadicProjHaarSpan N` corresponds under `toLp` to
`TauCeti.unitInterval.dyadicProj ℝ p N`. -/
theorem toLp_dyadicProjHaarSpan (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (f : haarSpan) :
    (memLp_of_mem_haarSpan p (dyadicProjHaarSpan N f).2).toLp (dyadicProjHaarSpan N f).1 =
      TauCeti.unitInterval.dyadicProj ℝ p N ((memLp_of_mem_haarSpan p f.2).toLp f.1) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [TauCeti.unitInterval.dyadicProj_eq_sum (Nat.pos_of_ne_zero hN)]
    refine Lp.ext ?_
    have h_avg : ∀ n ∈ Finset.Ico N (2 * N),
        (⨍ y in TauCeti.unitInterval.dyadicCell n, f.1 y) =
          (⨍ y in TauCeti.unitInterval.dyadicCell n,
            ((memLp_of_mem_haarSpan p f.2).toLp f.1) y) := by
      intro n _
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact setIntegral_congr_ae (TauCeti.unitInterval.measurableSet_dyadicCell n)
        ((memLp_of_mem_haarSpan p f.2).coeFn_toLp.symm.mono fun _ h _ ↦ h)
    have h_ind : ∀ n ∈ Finset.Ico N (2 * N),
        ∀ᵐ x ∂(volume : Measure I),
          (((⨍ y in TauCeti.unitInterval.dyadicCell n,
              ((memLp_of_mem_haarSpan p f.2).toLp f.1) y) •
            indicatorConstLp p (TauCeti.unitInterval.measurableSet_dyadicCell n)
              (measure_ne_top volume (TauCeti.unitInterval.dyadicCell n)) (1 : ℝ)) : I → ℝ) x =
            (⨍ y in TauCeti.unitInterval.dyadicCell n, f.1 y) *
              (TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ) x := by
      intro n hn
      filter_upwards [(indicatorConstLp_coeFn :
          (indicatorConstLp p (TauCeti.unitInterval.measurableSet_dyadicCell n)
            (measure_ne_top volume (TauCeti.unitInterval.dyadicCell n)) (1 : ℝ) : I → ℝ) =ᵐ[volume]
          (TauCeti.unitInterval.dyadicCell n).indicator (fun _ ↦ (1 : ℝ)))] with x h2
      rw [Pi.smul_apply, h2, ← h_avg n hn, smul_eq_mul]
      rfl
    have h_ind_all : ∀ᵐ x ∂(volume : Measure I), ∀ n ∈ Finset.Ico N (2 * N),
        (((⨍ y in TauCeti.unitInterval.dyadicCell n,
            ((memLp_of_mem_haarSpan p f.2).toLp f.1) y) •
          indicatorConstLp p (TauCeti.unitInterval.measurableSet_dyadicCell n)
            (measure_ne_top volume (TauCeti.unitInterval.dyadicCell n)) (1 : ℝ)) : I → ℝ) x =
          (⨍ y in TauCeti.unitInterval.dyadicCell n, f.1 y) *
            (TauCeti.unitInterval.dyadicCell n).indicator (1 : I → ℝ) x :=
      (eventually_all_finset (Finset.Ico N (2 * N))).mpr h_ind
    filter_upwards [(memLp_of_mem_haarSpan p (dyadicProjHaarSpan N f).2).coeFn_toLp,
      Lp.coeFn_finsetSum (Finset.Ico N (2 * N)) (fun n ↦
        (⨍ y in TauCeti.unitInterval.dyadicCell n,
          ((memLp_of_mem_haarSpan p f.2).toLp f.1) y) •
          indicatorConstLp p (TauCeti.unitInterval.measurableSet_dyadicCell n)
            (measure_ne_top volume (TauCeti.unitInterval.dyadicCell n)) (1 : ℝ)),
      ae_all_iff.mpr fun n : ℕ ↦ Lp.coeFn_smul
        (⨍ y in TauCeti.unitInterval.dyadicCell n,
          ((memLp_of_mem_haarSpan p f.2).toLp f.1) y)
        (indicatorConstLp p (TauCeti.unitInterval.measurableSet_dyadicCell n)
          (measure_ne_top volume (TauCeti.unitInterval.dyadicCell n)) (1 : ℝ)),
      h_ind_all] with x hL hR hsmul hterm
    rw [hL, hR, dyadicProjHaarSpan_of_ne_zero hN, Submodule.coe_sum, Finset.sum_apply x,
      Finset.sum_apply x]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hsmul n, hterm n hn]
    rfl

theorem dyadicProjHaarSpan_comp (n m : ℕ) (f : haarSpan) :
    dyadicProjHaarSpan n (dyadicProjHaarSpan m f) = dyadicProjHaarSpan (min n m) f := by
  apply toLp_haarSpan_injective 1
  dsimp only
  rw [toLp_dyadicProjHaarSpan, toLp_dyadicProjHaarSpan, toLp_dyadicProjHaarSpan,
    TauCeti.unitInterval.dyadicProj_dyadicProj]

private lemma toLp_haarFun_eq_haarBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    (memLp_of_mem_haarSpan p (haarFun_mem_haarSpan n)).toLp (TauCeti.unitInterval.haarFun n) =
      TauCeti.unitInterval.haarBasis ℝ p hp n := by
  refine Lp.ext ?_
  filter_upwards [(memLp_of_mem_haarSpan p (haarFun_mem_haarSpan n)).coeFn_toLp,
    TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := p) hp n] with x h1 h2
  rw [h1, h2, RCLike.ofReal_real_eq_id, id_eq]

theorem dyadicProjHaarSpan_haarFun (N n : ℕ) :
    dyadicProjHaarSpan N ⟨TauCeti.unitInterval.haarFun n, haarFun_mem_haarSpan n⟩ =
      if n < N then ⟨TauCeti.unitInterval.haarFun n, haarFun_mem_haarSpan n⟩ else 0 := by
  apply toLp_haarSpan_injective 1
  dsimp only
  rw [toLp_dyadicProjHaarSpan]
  split_ifs with h
  · rw [toLp_haarFun_eq_haarBasis 1 ENNReal.one_ne_top n,
      ← TauCeti.unitInterval.haarBasis_proj (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top,
      SchauderBasis.proj_apply]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h)]
    · rw [(TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).ortho]
      simp
    · intro i _ hin
      rw [(TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).ortho]
      simp [hin]
  · rw [toLp_haarFun_eq_haarBasis 1 ENNReal.one_ne_top n,
      ← TauCeti.unitInterval.haarBasis_proj (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top,
      SchauderBasis.proj_apply]
    have hsum0 : ∑ i ∈ Finset.range N,
        (TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).coord i
          (TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top n) •
          TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : i ≠ n := by have := Finset.mem_range.mp hi; omega
      rw [(TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).ortho]
      simp [hin]
    rw [hsum0]
    exact Lp.ext ((Lp.coeFn_zero ℝ 1 (volume : Measure I)).trans
      (memLp_of_mem_haarSpan 1 (0 : haarSpan).2).coeFn_toLp.symm)

private lemma setAverage_dyadicCell_two_pow_add (k i : ℕ) (hi : i < 2 ^ k) (c : ℕ → ℝ) :
    (⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ k + i),
      ∑ j ∈ Finset.range (2 ^ k),
        c j * (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ) y) = c i := by
  have hvol : volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) ≠ 0 := by
    rw [TauCeti.unitInterval.volume_dyadicCell (by omega)]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hcongr : ∀ y ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i),
      (∑ j ∈ Finset.range (2 ^ k),
        c j * (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ) y) = c i := by
    intro y hy
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      dyadicStep_apply_of_lt hi c hy
  rw [setAverage_congr_fun (TauCeti.unitInterval.measurableSet_dyadicCell _) (ae_of_all _ hcongr),
    setAverage_const hvol (measure_ne_top volume _)]

theorem dyadicProjHaarSpan_two_pow_of_step {k : ℕ} (c : ℕ → ℝ) :
    dyadicProjHaarSpan (2 ^ k)
      ⟨∑ j ∈ Finset.range (2 ^ k),
          c j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ),
        by
          refine Submodule.sum_mem haarSpan fun j _ ↦
            Submodule.smul_mem haarSpan (c j) (indicator_dyadicCell_mem_haarSpan _)⟩ =
      ⟨∑ j ∈ Finset.range (2 ^ k),
          c j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ),
        by
          refine Submodule.sum_mem haarSpan fun j _ ↦
            Submodule.smul_mem haarSpan (c j) (indicator_dyadicCell_mem_haarSpan _)⟩ := by
  ext x
  rw [dyadicProjHaarSpan_of_ne_zero (Nat.two_pow_pos k).ne', Submodule.coe_sum]
  simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  have h_ico : Finset.Ico (2 ^ k) (2 * 2 ^ k) =
      (Finset.range (2 ^ k)).map ⟨fun i ↦ 2 ^ k + i, add_right_injective _⟩ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨n - 2 ^ k, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [h_ico, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [setAverage_dyadicCell_two_pow_add k i (Finset.mem_range.mp hi) c]

theorem exists_nat_forall_ge_dyadicProjHaarSpan_eq (f : haarSpan) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, dyadicProjHaarSpan N f = f := by
  obtain ⟨k, c, hfc⟩ := exists_dyadicStep_of_mem_haarSpan f.2
  have hf_eq : f = ⟨∑ j ∈ Finset.range (2 ^ k),
      c j • (TauCeti.unitInterval.dyadicCell (2 ^ k + j)).indicator (1 : I → ℝ),
    Submodule.sum_mem haarSpan fun j _ ↦
      Submodule.smul_mem haarSpan (c j) (indicator_dyadicCell_mem_haarSpan _)⟩ := Subtype.ext hfc
  refine ⟨2 ^ k, fun N hN ↦ ?_⟩
  have h2k : dyadicProjHaarSpan (2 ^ k) f = f := by
    rw [hf_eq]; exact dyadicProjHaarSpan_two_pow_of_step c
  calc dyadicProjHaarSpan N f
      = dyadicProjHaarSpan N (dyadicProjHaarSpan (2 ^ k) f) := by rw [h2k]
    _ = dyadicProjHaarSpan (min N (2 ^ k)) f := dyadicProjHaarSpan_comp N (2 ^ k) f
    _ = dyadicProjHaarSpan (2 ^ k) f := by rw [Nat.min_eq_right hN]
    _ = f := h2k

private lemma volume_dyadicCell_two_pow_add (k i : ℕ) (hi : i < 2 ^ k) :
    volume (TauCeti.unitInterval.dyadicCell (2 ^ k + i)) = ((2 ^ k : ℝ≥0∞))⁻¹ := by
  have hpos : 0 < 2 ^ k + i := Nat.add_pos_left (Nat.two_pow_pos k) i
  have hlog : Nat.log 2 (2 ^ k + i) = k := by
    have hlt_pow : 2 ^ Nat.log 2 (2 ^ k + i) < 2 ^ (k + 1) :=
      (Nat.pow_log_le_self 2 hpos.ne').trans_lt (by rw [pow_succ']; omega)
    have hlt : Nat.log 2 (2 ^ k + i) < k + 1 :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt_pow
    exact le_antisymm (Nat.lt_succ_iff.mp hlt)
      (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _))
  rw [TauCeti.unitInterval.volume_dyadicCell hpos, hlog, Nat.cast_pow, Nat.cast_ofNat]

end unitInterval

namespace HaarSystemSpace

section Basis

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [HaarSystemSpace X]

private lemma equimeasurableENorm_dyadicStep_perm (k : ℕ) (c : ℕ → ℝ)
    (perm : Equiv.Perm (Fin (2 ^ k))) :
    EquimeasurableENorm
      (∑ i ∈ Finset.range (2 ^ k),
        (if hi : i < 2 ^ k then c (perm ⟨i, hi⟩) else 0) •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ))
      (volume : Measure I)
      (∑ i ∈ Finset.range (2 ^ k),
        c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ))
      (volume : Measure I) := by
  rw [equimeasurableENorm_iff]
  intro t
  let f₁ : I → ℝ := ∑ i ∈ Finset.range (2 ^ k),
    (if hi : i < 2 ^ k then c (perm ⟨i, hi⟩) else 0) •
      (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)
  let f₂ : I → ℝ := ∑ i ∈ Finset.range (2 ^ k),
    c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ)
  have hset₁ : {x : I | t < ‖f₁ x‖ₑ} =
      ⋃ i ∈ (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ t < ‖c (perm i)‖ₑ)),
        TauCeti.unitInterval.dyadicCell (2 ^ k + i.1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    let i₀ : Fin (2 ^ k) :=
      ⟨TauCeti.unitInterval.cellIdx (2 ^ k) x,
        TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x⟩
    have hxi₀ : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i₀.1) := by
      rw [unitInterval.dyadicCell_two_pow_add_eq k i₀.1 i₀.2]; rfl
    have hf₁x : f₁ x = c (perm i₀) := by
      dsimp only [f₁]
      rw [unitInterval.dyadicStep_apply_of_lt i₀.2 _ hxi₀,
        dite_eq_left_of_eq_true (eq_true i₀.2)]
    constructor
    · intro hlt
      exact ⟨i₀, hf₁x ▸ hlt, hxi₀⟩
    · rintro ⟨i, hlt, hxi⟩
      have heq : i = i₀ := by
        have hsub := (unitInterval.dyadicCell_two_pow_add_eq k i.1 i.2).subset hxi
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hsub
        exact Fin.ext hsub.symm
      subst heq
      rwa [hf₁x]
  have hset₂ : {x : I | t < ‖f₂ x‖ₑ} =
      ⋃ i ∈ (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ t < ‖c i‖ₑ)),
        TauCeti.unitInterval.dyadicCell (2 ^ k + i.1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    let i₀ : Fin (2 ^ k) :=
      ⟨TauCeti.unitInterval.cellIdx (2 ^ k) x,
        TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x⟩
    have hxi₀ : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + i₀.1) := by
      rw [unitInterval.dyadicCell_two_pow_add_eq k i₀.1 i₀.2]; rfl
    have hf₂x : f₂ x = c i₀ := unitInterval.dyadicStep_apply_of_lt i₀.2 _ hxi₀
    constructor
    · intro hlt
      exact ⟨i₀, hf₂x ▸ hlt, hxi₀⟩
    · rintro ⟨i, hlt, hxi⟩
      have heq : i = i₀ := by
        have hsub := (unitInterval.dyadicCell_two_pow_add_eq k i.1 i.2).subset hxi
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hsub
        exact Fin.ext hsub.symm
      subst heq
      rwa [hf₂x]
  have hdisj : PairwiseDisjoint (Set.univ : Set (Fin (2 ^ k)))
      (fun i : Fin (2 ^ k) ↦ TauCeti.unitInterval.dyadicCell (2 ^ k + i.1)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [unitInterval.dyadicCell_two_pow_add_eq k i.1 i.2,
      unitInterval.dyadicCell_two_pow_add_eq k j.1 j.2]
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr (Fin.val_ne_of_ne hij))
  rw [hset₁, hset₂,
    measure_biUnion_finset (hdisj.subset (Set.subset_univ _))
      (fun i _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell _),
    measure_biUnion_finset (hdisj.subset (Set.subset_univ _))
      (fun i _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell _)]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ perm i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ perm.injective h)
    (fun j _ ↦ ⟨perm.symm j, Finset.mem_univ _, perm.apply_symm_apply j⟩)
    (fun i _ ↦ ?_)
  split_ifs with h
  · rw [unitInterval.volume_dyadicCell_two_pow_add k i.1 i.2,
      unitInterval.volume_dyadicCell_two_pow_add k (perm i).1 (perm i).2]
  · rfl

private lemma norm_embedHaarSpan_dyadicProjHaarSpan_two_pow_le (m : ℕ)
    (f : unitInterval.haarSpan) :
    ‖embedHaarSpan (X := X) (unitInterval.dyadicProjHaarSpan (2 ^ m) f)‖ ≤
      ‖embedHaarSpan (X := X) f‖ := by
  obtain ⟨k₀, c₀, hfc₀⟩ := unitInterval.exists_dyadicStep_of_mem_haarSpan f.2
  let k := max m k₀
  have hmk : m ≤ k := le_max_left m k₀
  have hk₀ : k₀ ≤ k := le_max_right m k₀
  have hfk_mem : (unitInterval.dyadicProjHaarSpan (2 ^ k) f).1 =
      ∑ i ∈ Finset.range (2 ^ k),
        (⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ k + i), f.1 y) •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ) := by
    rw [unitInterval.dyadicProjHaarSpan_of_ne_zero (Nat.two_pow_pos k).ne',
      Submodule.coe_sum]
    have h_ico : Finset.Ico (2 ^ k) (2 * 2 ^ k) =
        (Finset.range (2 ^ k)).map ⟨fun i ↦ 2 ^ k + i, add_right_injective _⟩ := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨n - 2 ^ k, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [h_ico, Finset.sum_map]
    rfl
  have hfk_eq : unitInterval.dyadicProjHaarSpan (2 ^ k) f = f := by
    have hf₀ : f = ⟨∑ j ∈ Finset.range (2 ^ k₀),
        c₀ j • (TauCeti.unitInterval.dyadicCell (2 ^ k₀ + j)).indicator (1 : I → ℝ),
      Submodule.sum_mem unitInterval.haarSpan fun j _ ↦
        Submodule.smul_mem unitInterval.haarSpan (c₀ j)
          (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩ := Subtype.ext hfc₀
    have h2k₀ : unitInterval.dyadicProjHaarSpan (2 ^ k₀) f = f := by
      rw [hf₀]; exact unitInterval.dyadicProjHaarSpan_two_pow_of_step c₀
    calc unitInterval.dyadicProjHaarSpan (2 ^ k) f
        = unitInterval.dyadicProjHaarSpan (2 ^ k)
            (unitInterval.dyadicProjHaarSpan (2 ^ k₀) f) := by rw [h2k₀]
      _ = unitInterval.dyadicProjHaarSpan (min (2 ^ k) (2 ^ k₀)) f :=
            unitInterval.dyadicProjHaarSpan_comp (2 ^ k) (2 ^ k₀) f
      _ = unitInterval.dyadicProjHaarSpan (2 ^ k₀) f := by
            rw [Nat.min_eq_right (Nat.pow_le_pow_right two_pos hk₀)]
      _ = f := h2k₀
  let B := 2 ^ (k - m)
  have hB_pos : 0 < B := Nat.two_pow_pos (k - m)
  have h2k_eq : 2 ^ k = 2 ^ m * B := by
    rw [← pow_add, Nat.add_sub_of_le hmk]
  let c : ℕ → ℝ := fun i ↦ ⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ k + i), f.1 y
  let rot (r : ℕ) : Equiv.Perm (Fin (2 ^ k)) :=
    { toFun := fun i ↦
        ⟨(i.1 / B) * B + (i.1 % B + r) % B, by
          have hi : i.1 < 2 ^ m * B := h2k_eq ▸ i.2
          have hq : i.1 / B < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod : (i.1 % B + r) % B < B := Nat.mod_lt _ hB_pos
          have hle : (i.1 / B + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq
          exact lt_of_lt_of_le (by nlinarith) h2k_eq.ge⟩
      invFun := fun i ↦
        ⟨(i.1 / B) * B + (i.1 % B + (B - r % B)) % B, by
          have hi : i.1 < 2 ^ m * B := h2k_eq ▸ i.2
          have hq : i.1 / B < 2 ^ m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod : (i.1 % B + (B - r % B)) % B < B := Nat.mod_lt _ hB_pos
          have hle : (i.1 / B + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq
          exact lt_of_lt_of_le (by nlinarith) h2k_eq.ge⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        set q := i.1 / B
        set rem := i.1 % B
        have hrem : rem < B := Nat.mod_lt _ hB_pos
        have hr : r % B < B := Nat.mod_lt _ hB_pos
        set a := (rem + r) % B
        have ha : a < B := Nat.mod_lt _ hB_pos
        have hdiv_eq : (q * B + a) / B = q := by
          rw [mul_comm q B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt ha, add_zero]
        have hmod_eq : (q * B + a) % B = a := by
          rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        rw [hdiv_eq, hmod_eq]
        have h1 : (a + (B - r % B)) % B = (rem + r + (B - r % B)) % B :=
          Nat.mod_add_mod _ _ _
        have hdiv_r := Nat.mod_add_div r B
        have h2 : rem + r + (B - r % B) = (rem + B) + B * (r / B) := by omega
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
        have hdm := Nat.div_add_mod i.1 B
        dsimp only [q, rem]
        linarith [mul_comm B (i.1 / B)]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        set q := i.1 / B
        set rem := i.1 % B
        have hrem : rem < B := Nat.mod_lt _ hB_pos
        have hr : r % B < B := Nat.mod_lt _ hB_pos
        set a := (rem + (B - r % B)) % B
        have ha : a < B := Nat.mod_lt _ hB_pos
        have hdiv_eq : (q * B + a) / B = q := by
          rw [mul_comm q B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt ha, add_zero]
        have hmod_eq : (q * B + a) % B = a := by
          rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        rw [hdiv_eq, hmod_eq]
        have h1 : (a + r) % B = (rem + (B - r % B) + r) % B := Nat.mod_add_mod _ _ _
        have hdiv_r := Nat.mod_add_div r B
        have h2 : rem + (B - r % B) + r = (rem + B) + B * (r / B) := by omega
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
        have hdm := Nat.div_add_mod i.1 B
        dsimp only [q, rem]
        linarith [mul_comm B (i.1 / B)] }
  let fRot (r : ℕ) : unitInterval.haarSpan :=
    ⟨∑ i ∈ Finset.range (2 ^ k),
        (if hi : i < 2 ^ k then c (rot r ⟨i, hi⟩) else 0) •
          (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
        Submodule.smul_mem unitInterval.haarSpan _
          (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩
  have hfRot_norm (r : ℕ) : ‖embedHaarSpan (X := X) (fRot r)‖ = ‖embedHaarSpan (X := X) f‖ := by
    have hf_step : f = ⟨∑ i ∈ Finset.range (2 ^ k),
        c i • (TauCeti.unitInterval.dyadicCell (2 ^ k + i)).indicator (1 : I → ℝ),
      Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
        Submodule.smul_mem unitInterval.haarSpan _
          (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩ :=
      Subtype.ext (by rw [← hfk_eq, hfk_mem])
    rw [hf_step]
    exact norm_embedHaarSpan_eq_of_equimeasurableENorm _ _
      (equimeasurableENorm_dyadicStep_perm k c (rot r))
  have havg_eq : unitInterval.dyadicProjHaarSpan (2 ^ m) f =
      ((B : ℝ))⁻¹ • ∑ r ∈ Finset.range B, fRot r := by
    calc unitInterval.dyadicProjHaarSpan (2 ^ m) f
        = unitInterval.dyadicProjHaarSpan (2 ^ m)
            (unitInterval.dyadicProjHaarSpan (2 ^ k) f) := by rw [hfk_eq]
      _ = unitInterval.dyadicProjHaarSpan (min (2 ^ m) (2 ^ k)) f :=
            unitInterval.dyadicProjHaarSpan_comp (2 ^ m) (2 ^ k) f
      _ = unitInterval.dyadicProjHaarSpan (2 ^ m) f := by
            rw [Nat.min_eq_left (Nat.pow_le_pow_right two_pos hmk)]
      _ = ((B : ℝ))⁻¹ • ∑ r ∈ Finset.range B, fRot r := by
          ext x
          let idx := TauCeti.unitInterval.cellIdx (2 ^ k) x
          have hidx : idx < 2 ^ k := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos k) x
          have hx_cell : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ k + idx) := by
            rw [unitInterval.dyadicCell_two_pow_add_eq k idx hidx]; rfl
          let q := idx / B
          have hq : q < 2 ^ m :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h2k_eq]; exact hidx)
          have hq_cell : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ m + q) := by
            rw [unitInterval.dyadicCell_two_pow_add_eq m q hq, Set.mem_preimage,
              Set.mem_singleton_iff]
            have h1 := TauCeti.unitInterval.cellIdx_mul_div (m := 2 ^ m) hB_pos x
            rw [← h2k_eq] at h1
            exact h1.symm
          have hLHS : (unitInterval.dyadicProjHaarSpan (2 ^ m) f).1 x =
              ⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ m + q), f.1 y := by
            rw [unitInterval.dyadicProjHaarSpan_of_ne_zero (Nat.two_pow_pos m).ne',
              Submodule.coe_sum, Finset.sum_apply]
            rw [Finset.sum_eq_single_of_mem (2 ^ m + q)
              (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)]
            · simp [Set.indicator_of_mem hq_cell]
            · intro n hn hnq
              have hnot : x ∉ TauCeti.unitInterval.dyadicCell n := by
                intro hxn
                have hatom_q : TauCeti.unitInterval.dyadicAtom (2 ^ m) x = 2 ^ m + q :=
                  (TauCeti.unitInterval.dyadicAtom_eq_iff
                    ⟨Nat.le_add_right _ _, by omega⟩).mpr hq_cell
                have hatom_n : TauCeti.unitInterval.dyadicAtom (2 ^ m) x = n :=
                  (TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.mp hn)).mpr hxn
                exact hnq (hatom_n.symm.trans hatom_q)
              simp [Set.indicator_of_notMem hnot]
          have hRHS : (((B : ℝ))⁻¹ • ∑ r ∈ Finset.range B, fRot r).1 x =
              ((B : ℝ))⁻¹ * ∑ j ∈ Finset.range B, c (q * B + j) := by
            simp only [SetLike.val_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply,
              smul_eq_mul]
            congr 1
            have hterm (r : ℕ) : (fRot r).1 x = c (q * B + (idx % B + r) % B) := by
              dsimp only [fRot]
              rw [unitInterval.dyadicStep_apply_of_lt hidx _ hx_cell,
                dite_eq_left_of_eq_true (eq_true hidx)]
              rfl
            simp_rw [hterm]
            refine Finset.sum_bij (fun r _ ↦ (idx % B + r) % B)
              (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hB_pos))
              (fun r₁ hr₁ r₂ hr₂ hmod ↦ ?_)
              (fun j hj ↦ ⟨(j + (B - idx % B)) % B,
                Finset.mem_range.mpr (Nat.mod_lt _ hB_pos), by
                  have hrem : idx % B < B := Nat.mod_lt _ hB_pos
                  have hj' : j < B := Finset.mem_range.mp hj
                  have h1 : (idx % B + (j + (B - idx % B)) % B) % B =
                      (idx % B + (j + (B - idx % B))) % B := Nat.add_mod_mod _ _ _
                  have h2 : idx % B + (j + (B - idx % B)) = j + B := by omega
                  rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj']⟩)
              (fun _ _ ↦ rfl)
            have hr₁' : r₁ < B := Finset.mem_range.mp hr₁
            have hr₂' : r₂ < B := Finset.mem_range.mp hr₂
            have hdiv₁ := Nat.div_add_mod (idx % B + r₁) B
            have hdiv₂ := Nat.div_add_mod (idx % B + r₂) B
            have hq_le {a b q₁ q₂ : ℕ} (ha : a < B) (hb : b < B)
                (heq : B * q₁ + b = B * q₂ + a) : q₁ ≤ q₂ := by
              by_contra hlt; push Not at hlt
              have : B * (q₂ + 1) ≤ B * q₁ := Nat.mul_le_mul_left B hlt
              linarith
            have hdiv_eq : (idx % B + r₁) / B = (idx % B + r₂) / B :=
              le_antisymm (hq_le hr₁' hr₂' (by linarith)) (hq_le hr₂' hr₁' (by linarith))
            rw [hdiv_eq] at hdiv₁
            omega
          have hcell_vol : volume (TauCeti.unitInterval.dyadicCell (2 ^ m + q)) =
              ENNReal.ofReal ((2 ^ m : ℝ)⁻¹) := by
            rw [unitInterval.volume_dyadicCell_two_pow_add m q hq,
              ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_cast
          have hsub_vol (j : ℕ) (hj : j < B) :
              volume (TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j))) =
                ENNReal.ofReal ((2 ^ k : ℝ)⁻¹) := by
            have hlt_k : q * B + j < 2 ^ k := by
              rw [h2k_eq]; have : (q + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq; nlinarith
            rw [unitInterval.volume_dyadicCell_two_pow_add k _ hlt_k,
              ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_cast
          have hpartition : TauCeti.unitInterval.dyadicCell (2 ^ m + q) =
              ⋃ j ∈ Finset.range B, TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j)) := by
            ext y
            simp only [Set.mem_iUnion, Finset.mem_range]
            rw [unitInterval.dyadicCell_two_pow_add_eq m q hq, Set.mem_preimage,
              Set.mem_singleton_iff]
            constructor
            · intro hy
              let r := TauCeti.unitInterval.cellIdx (2 ^ k) y % B
              have hr : r < B := Nat.mod_lt _ hB_pos
              have hdiv : TauCeti.unitInterval.cellIdx (2 ^ k) y / B = q := by
                have h1 := TauCeti.unitInterval.cellIdx_mul_div (m := 2 ^ m) hB_pos y
                rw [← h2k_eq] at h1
                exact h1.trans hy
              have hidx_y : TauCeti.unitInterval.cellIdx (2 ^ k) y = q * B + r := by
                have := Nat.div_add_mod (TauCeti.unitInterval.cellIdx (2 ^ k) y) B
                rw [hdiv, mul_comm] at this; exact this.symm
              have hlt_k : q * B + r < 2 ^ k := by
                rw [h2k_eq]; have : (q + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq
                nlinarith
              refine ⟨r, hr, ?_⟩
              rw [unitInterval.dyadicCell_two_pow_add_eq k _ hlt_k]; exact hidx_y
            · rintro ⟨j, hj, hy⟩
              have hlt_k : q * B + j < 2 ^ k := by
                rw [h2k_eq]; have : (q + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq
                nlinarith
              have hidx_y : TauCeti.unitInterval.cellIdx (2 ^ k) y = q * B + j :=
                (unitInterval.dyadicCell_two_pow_add_eq k _ hlt_k).subset hy
              have h1 := TauCeti.unitInterval.cellIdx_mul_div (m := 2 ^ m) hB_pos y
              rw [← h2k_eq, hidx_y, mul_comm q B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hj,
                add_zero] at h1
              exact h1.symm
          have hdisj_sub : PairwiseDisjoint (Finset.range B : Set ℕ)
              (fun j ↦ TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j))) := by
            intro j₁ hj₁ j₂ hj₂ hne
            dsimp only [Function.onFun]
            have hlt₁ : q * B + j₁ < 2 ^ k := by
              have := Finset.mem_range.mp hj₁
              rw [h2k_eq]; have : (q + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq; nlinarith
            have hlt₂ : q * B + j₂ < 2 ^ k := by
              have := Finset.mem_range.mp hj₂
              rw [h2k_eq]; have : (q + 1) * B ≤ 2 ^ m * B := Nat.mul_le_mul_right B hq; nlinarith
            rw [unitInterval.dyadicCell_two_pow_add_eq k _ hlt₁,
              unitInterval.dyadicCell_two_pow_add_eq k _ hlt₂]
            exact Disjoint.preimage _ (Set.disjoint_singleton.mpr (by omega))
          have hint_f : IntegrableOn f.1 (TauCeti.unitInterval.dyadicCell (2 ^ m + q)) volume :=
            ((unitInterval.memLp_of_mem_haarSpan 1 f.2).integrable le_rfl).integrableOn
          have hint_union : ∫ y in TauCeti.unitInterval.dyadicCell (2 ^ m + q), f.1 y =
              ∑ j ∈ Finset.range B,
                ∫ y in TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j)), f.1 y := by
            rw [hpartition]
            exact integral_biUnion_finset (Finset.range B)
              (fun _ _ ↦ TauCeti.unitInterval.measurableSet_dyadicCell _) hdisj_sub
              (fun j hj ↦ hint_f.mono_set (by
                rw [hpartition]
                exact Set.subset_biUnion_of_mem
                  (u := fun j ↦ TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j)))
                  (Finset.mem_coe.mpr hj)))
          rw [hLHS, hRHS, setAverage_eq, smul_eq_mul, hint_union, measureReal_def, hcell_vol,
            ENNReal.toReal_ofReal (by positivity), inv_inv]
          have hterm_int : ∀ j ∈ Finset.range B,
              ∫ y in TauCeti.unitInterval.dyadicCell (2 ^ k + (q * B + j)), f.1 y =
                ((2 ^ k : ℝ))⁻¹ * c (q * B + j) := by
            intro j hj
            have hj' := Finset.mem_range.mp hj
            dsimp only [c]
            rw [setAverage_eq, smul_eq_mul, measureReal_def, hsub_vol j hj',
              ENNReal.toReal_ofReal (by positivity), inv_inv, ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
          rw [Finset.sum_congr rfl hterm_int, ← Finset.mul_sum, ← mul_assoc]
          congr 1
          have h2k_real : (2 ^ k : ℝ) = (2 ^ m : ℝ) * (B : ℝ) := by exact_mod_cast h2k_eq
          rw [h2k_real, mul_inv, mul_comm ((2 ^ m : ℝ)⁻¹), mul_comm ((B : ℝ)⁻¹), ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
  rw [havg_eq, map_smul, norm_smul, Real.norm_of_nonneg (by positivity), map_sum]
  calc ((B : ℝ))⁻¹ * ‖∑ r ∈ Finset.range B, embedHaarSpan (X := X) (fRot r)‖
      ≤ ((B : ℝ))⁻¹ * ∑ r ∈ Finset.range B, ‖embedHaarSpan (X := X) (fRot r)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((B : ℝ))⁻¹ * ∑ _r ∈ Finset.range B, ‖embedHaarSpan (X := X) f‖ := by
        simp_rw [hfRot_norm]
    _ = ‖embedHaarSpan (X := X) f‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]

/-- For every `N : ℕ` and `f ∈ unitInterval.haarSpan`, the dyadic averaging projection
`dyadicProjHaarSpan N` is contractive in `X`:
`‖embedHaarSpan (dyadicProjHaarSpan N f)‖ ≤ ‖embedHaarSpan f‖`. -/
theorem norm_embedHaarSpan_dyadicProjHaarSpan_le (N : ℕ) (f : unitInterval.haarSpan) :
    ‖embedHaarSpan (X := X) (unitInterval.dyadicProjHaarSpan N f)‖ ≤
      ‖embedHaarSpan (X := X) f‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  let k := Nat.log 2 N
  have hk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have hlt_succ : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  let g := unitInterval.dyadicProjHaarSpan (2 ^ (k + 1)) f
  have hg_norm : ‖embedHaarSpan (X := X) g‖ ≤ ‖embedHaarSpan (X := X) f‖ :=
    norm_embedHaarSpan_dyadicProjHaarSpan_two_pow_le X (k + 1) f
  have hNg : unitInterval.dyadicProjHaarSpan N g = unitInterval.dyadicProjHaarSpan N f := by
    rw [unitInterval.dyadicProjHaarSpan_comp, Nat.min_eq_left hlt_succ.le]
  let c : ℕ → ℝ := fun i ↦ ⨍ y in TauCeti.unitInterval.dyadicCell (2 ^ (k + 1) + i), f.1 y
  have hg_mem : g.1 = ∑ i ∈ Finset.range (2 ^ (k + 1)),
      c i • (TauCeti.unitInterval.dyadicCell (2 ^ (k + 1) + i)).indicator (1 : I → ℝ) := by
    dsimp only [g]
    rw [unitInterval.dyadicProjHaarSpan_of_ne_zero (Nat.two_pow_pos (k + 1)).ne',
      Submodule.coe_sum]
    have h_ico : Finset.Ico (2 ^ (k + 1)) (2 * 2 ^ (k + 1)) =
        (Finset.range (2 ^ (k + 1))).map ⟨fun i ↦ 2 ^ (k + 1) + i, add_right_injective _⟩ := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨n - 2 ^ (k + 1), by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [h_ico, Finset.sum_map]
    rfl
  let thresh := 2 * (N - 2 ^ k)
  let swapIdx (i : ℕ) : ℕ :=
    if thresh ≤ i then (if i % 2 = 0 then i + 1 else i - 1) else i
  have heven : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  let perm : Equiv.Perm (Fin (2 ^ (k + 1))) :=
    { toFun := fun i ↦
        ⟨swapIdx i.1, by
          have hi := i.2
          dsimp only [swapIdx]
          split_ifs <;> omega⟩
      invFun := fun i ↦
        ⟨swapIdx i.1, by
          have hi := i.2
          dsimp only [swapIdx]
          split_ifs <;> omega⟩
      left_inv := fun i ↦ Fin.ext <| by
        have hi := i.2
        dsimp only [swapIdx]
        split_ifs <;> omega
      right_inv := fun i ↦ Fin.ext <| by
        have hi := i.2
        dsimp only [swapIdx]
        split_ifs <;> omega }
  let gPerm : unitInterval.haarSpan :=
    ⟨∑ i ∈ Finset.range (2 ^ (k + 1)),
        (if hi : i < 2 ^ (k + 1) then c (perm ⟨i, hi⟩) else 0) •
          (TauCeti.unitInterval.dyadicCell (2 ^ (k + 1) + i)).indicator (1 : I → ℝ),
      Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
        Submodule.smul_mem unitInterval.haarSpan _
          (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩
  have hgPerm_norm : ‖embedHaarSpan (X := X) gPerm‖ = ‖embedHaarSpan (X := X) g‖ := by
    have hg_eq : g = ⟨∑ i ∈ Finset.range (2 ^ (k + 1)),
        c i • (TauCeti.unitInterval.dyadicCell (2 ^ (k + 1) + i)).indicator (1 : I → ℝ),
      Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
        Submodule.smul_mem unitInterval.haarSpan _
          (unitInterval.indicator_dyadicCell_mem_haarSpan _)⟩ := Subtype.ext hg_mem
    rw [hg_eq]
    exact norm_embedHaarSpan_eq_of_equimeasurableENorm _ _
      (equimeasurableENorm_dyadicStep_perm (k + 1) c perm)
  have hproj_avg : unitInterval.dyadicProjHaarSpan N g = (1 / 2 : ℝ) • (g + gPerm) := by
    ext x
    let idx := TauCeti.unitInterval.cellIdx (2 ^ (k + 1)) x
    have hidx : idx < 2 ^ (k + 1) := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos (k + 1)) x
    have hx_cell : x ∈ TauCeti.unitInterval.dyadicCell (2 ^ (k + 1) + idx) := by
      rw [unitInterval.dyadicCell_two_pow_add_eq (k + 1) idx hidx]; rfl
    have hgx : g.1 x = c idx := by
      rw [hg_mem]; exact unitInterval.dyadicStep_apply_of_lt hidx c hx_cell
    have hgPermx : gPerm.1 x = c (swapIdx idx) := by
      dsimp only [gPerm]
      rw [unitInterval.dyadicStep_apply_of_lt hidx _ hx_cell,
        dite_eq_left_of_eq_true (eq_true hidx)]
      rfl
    have hRHS : ((1 / 2 : ℝ) • (g + gPerm)).1 x = (1 / 2 : ℝ) * (c idx + c (swapIdx idx)) := by
      simp only [SetLike.val_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hgx, hgPermx]
    rw [hRHS]
    by_cases hlt : idx < thresh
    · have hswap : swapIdx idx = idx := ite_eq_right (not_le.mpr hlt)
      rw [hswap]
      have hhalf : (1 / 2 : ℝ) * (c idx + c idx) = c idx := by ring
      rw [hhalf]
      let n := 2 ^ (k + 1) + idx
      have hn_ico : n ∈ Finset.Ico N (2 * N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [unitInterval.dyadicProjHaarSpan_of_ne_zero hN.ne', Submodule.coe_sum,
        Finset.sum_apply x]
      rw [Finset.sum_eq_single_of_mem n hn_ico]
      · dsimp only [n]
        simp only [SetLike.val_smul, Pi.smul_apply, Set.indicator_of_mem hx_cell, Pi.one_apply,
          smul_eq_mul, mul_one]
        have hvol : volume (TauCeti.unitInterval.dyadicCell n) ≠ 0 := by
          rw [unitInterval.volume_dyadicCell_two_pow_add (k + 1) idx hidx]
          exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top 2))
        have hcongr : ∀ y ∈ TauCeti.unitInterval.dyadicCell n, g.1 y = c idx := by
          intro y hy; rw [hg_mem]; exact unitInterval.dyadicStep_apply_of_lt hidx c hy
        rw [setAverage_congr_fun (TauCeti.unitInterval.measurableSet_dyadicCell n)
            (ae_of_all _ hcongr),
          setAverage_const hvol (measure_ne_top volume _)]
      · intro m hm hmn
        have hnot : x ∉ TauCeti.unitInterval.dyadicCell m := by
          intro hxm
          have hat1 :=
            (TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.mp hn_ico)).mpr hx_cell
          have hat2 := (TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.mp hm)).mpr hxm
          exact hmn (hat2.symm.trans hat1)
        simp [Set.indicator_of_notMem hnot]
    · push Not at hlt
      let q := idx / 2
      have hq : q < 2 ^ k := by omega
      let n := 2 ^ k + q
      have hn_pos : 0 < n := Nat.add_pos_left (Nat.two_pow_pos k) q
      have hn_ico : n ∈ Finset.Ico N (2 * N) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h2n_eq : 2 * n = 2 ^ (k + 1) + 2 * q := by omega
      have h2n1_eq : 2 * n + 1 = 2 ^ (k + 1) + (2 * q + 1) := by omega
      have hx_in_n : x ∈ TauCeti.unitInterval.dyadicCell n := by
        rw [TauCeti.unitInterval.dyadicCell_eq_union hn_pos, Set.mem_union]
        rcases Nat.even_or_odd idx with ⟨r, hr⟩ | ⟨r, hr⟩
        · left
          have hqr : 2 * n = 2 ^ (k + 1) + idx := by omega
          rwa [hqr]
        · right
          have hqr : 2 * n + 1 = 2 ^ (k + 1) + idx := by omega
          rwa [hqr]
      rw [unitInterval.dyadicProjHaarSpan_of_ne_zero hN.ne', Submodule.coe_sum,
        Finset.sum_apply x]
      rw [Finset.sum_eq_single_of_mem n hn_ico]
      · simp only [SetLike.val_smul, Pi.smul_apply, Set.indicator_of_mem hx_in_n, Pi.one_apply,
          smul_eq_mul, mul_one]
        dsimp only [n]
        have hvol_n : volume (TauCeti.unitInterval.dyadicCell n) =
            ENNReal.ofReal ((2 ^ k : ℝ)⁻¹) := by
          rw [unitInterval.volume_dyadicCell_two_pow_add k q hq,
            ENNReal.ofReal_inv_of_pos (by positivity)]
          norm_cast
        have hvol_L : volume (TauCeti.unitInterval.dyadicCell (2 * n)) =
            ENNReal.ofReal ((2 ^ (k + 1) : ℝ)⁻¹) := by
          rw [h2n_eq, unitInterval.volume_dyadicCell_two_pow_add (k + 1) (2 * q) (by omega),
            ENNReal.ofReal_inv_of_pos (by positivity)]
          norm_cast
        have hvol_R : volume (TauCeti.unitInterval.dyadicCell (2 * n + 1)) =
            ENNReal.ofReal ((2 ^ (k + 1) : ℝ)⁻¹) := by
          rw [h2n1_eq, unitInterval.volume_dyadicCell_two_pow_add (k + 1) (2 * q + 1) (by omega),
            ENNReal.ofReal_inv_of_pos (by positivity)]
          norm_cast
        have hint_g : IntegrableOn g.1 (TauCeti.unitInterval.dyadicCell n) volume :=
          ((unitInterval.memLp_of_mem_haarSpan 1 g.2).integrable le_rfl).integrableOn
        have hint_split : ∫ y in TauCeti.unitInterval.dyadicCell n, g.1 y =
            (∫ y in TauCeti.unitInterval.dyadicCell (2 * n), g.1 y) +
              (∫ y in TauCeti.unitInterval.dyadicCell (2 * n + 1), g.1 y) := by
          rw [TauCeti.unitInterval.dyadicCell_eq_union hn_pos]
          exact setIntegral_union TauCeti.unitInterval.disjoint_dyadicCell_two_mul
            (TauCeti.unitInterval.measurableSet_dyadicCell _)
            (hint_g.mono_set (by
              rw [TauCeti.unitInterval.dyadicCell_eq_union hn_pos]; exact Set.subset_union_left))
            (hint_g.mono_set (by
              rw [TauCeti.unitInterval.dyadicCell_eq_union hn_pos]; exact Set.subset_union_right))
        have hint_L : ∫ y in TauCeti.unitInterval.dyadicCell (2 * n), g.1 y =
            ((2 ^ (k + 1) : ℝ))⁻¹ * c (2 * q) := by
          have hcongr : ∀ y ∈ TauCeti.unitInterval.dyadicCell (2 * n), g.1 y = c (2 * q) := by
            intro y hy; rw [h2n_eq] at hy
            rw [hg_mem]; exact unitInterval.dyadicStep_apply_of_lt (by omega) c hy
          rw [setIntegral_congr_fun (TauCeti.unitInterval.measurableSet_dyadicCell _) hcongr,
            MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, hvol_L,
            ENNReal.toReal_ofReal (by positivity)]
        have hint_R : ∫ y in TauCeti.unitInterval.dyadicCell (2 * n + 1), g.1 y =
            ((2 ^ (k + 1) : ℝ))⁻¹ * c (2 * q + 1) := by
          have hcongr : ∀ y ∈ TauCeti.unitInterval.dyadicCell (2 * n + 1),
              g.1 y = c (2 * q + 1) := by
            intro y hy; rw [h2n1_eq] at hy
            rw [hg_mem]; exact unitInterval.dyadicStep_apply_of_lt (by omega) c hy
          rw [setIntegral_congr_fun (TauCeti.unitInterval.measurableSet_dyadicCell _) hcongr,
            MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, hvol_R,
            ENNReal.toReal_ofReal (by positivity)]
        rw [setAverage_eq, smul_eq_mul, hint_split, hint_L, hint_R, measureReal_def, hvol_n,
          ENNReal.toReal_ofReal (by positivity), inv_inv]
        have hpair : c idx + c (swapIdx idx) = c (2 * q) + c (2 * q + 1) := by
          dsimp only [swapIdx]
          rw [ite_eq_left hlt]
          split_ifs with hev
          · have h1 : c idx = c (2 * q) := congrArg c (by omega)
            have h2 : c (idx + 1) = c (2 * q + 1) := congrArg c (by omega)
            rw [h1, h2]
          · have h1 : c idx = c (2 * q + 1) := congrArg c (by omega)
            have h2 : c (idx - 1) = c (2 * q) := congrArg c (by omega)
            rw [h1, h2, add_comm]
        rw [hpair, pow_succ', mul_inv]
        simp only [← inv_pow]
        field_simp
        rw [← mul_pow]
        norm_num
      · intro m hm hmn
        have hnot : x ∉ TauCeti.unitInterval.dyadicCell m := by
          intro hxm
          have hat1 :=
            (TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.mp hn_ico)).mpr hx_in_n
          have hat2 := (TauCeti.unitInterval.dyadicAtom_eq_iff (Finset.mem_Ico.mp hm)).mpr hxm
          exact hmn (hat2.symm.trans hat1)
        simp [Set.indicator_of_notMem hnot]
  rw [← hNg, hproj_avg, map_smul, map_add, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * ‖embedHaarSpan (X := X) g + embedHaarSpan (X := X) gPerm‖
      ≤ (1 / 2 : ℝ) * (‖embedHaarSpan (X := X) g‖ + ‖embedHaarSpan (X := X) gPerm‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = ‖embedHaarSpan (X := X) g‖ := by rw [hgPerm_norm]; ring
    _ ≤ ‖embedHaarSpan (X := X) f‖ := hg_norm

private def haarSpanEquivRange :
    unitInterval.haarSpan ≃ₗ[ℝ] LinearMap.range (embedHaarSpan (X := X)) :=
  LinearEquiv.ofInjective (embedHaarSpan (X := X)) embedHaarSpan_injective

private lemma denseRange_haarSpanRange_subtype :
    DenseRange (LinearMap.range (embedHaarSpan (X := X))).subtypeL := by
  have hset : Set.range (LinearMap.range (embedHaarSpan (X := X))).subtypeL =
      Set.range (embedHaarSpan (X := X)) := by
    ext x; simp
  rw [DenseRange, hset]
  exact denseRange_embedHaarSpan

private def dyadicProjHaarOnRange (N : ℕ) :
    LinearMap.range (embedHaarSpan (X := X)) →L[ℝ] X :=
  LinearMap.mkContinuous
    ((embedHaarSpan (X := X)).comp
      ((unitInterval.dyadicProjHaarSpan N).comp (haarSpanEquivRange X).symm.toLinearMap))
    1
    (fun y ↦ by
      let f := (haarSpanEquivRange X).symm y
      have hy : embedHaarSpan (X := X) f = y.1 :=
        congrArg Subtype.val ((haarSpanEquivRange X).apply_symm_apply y)
      change ‖embedHaarSpan (X := X) (unitInterval.dyadicProjHaarSpan N f)‖ ≤ 1 * ‖y.1‖
      rw [one_mul, ← hy]
      exact norm_embedHaarSpan_dyadicProjHaarSpan_le X N f)

/-- Canonical dyadic averaging projection `dyadicProjHaar X N : X →L[ℝ] X` of rank `N` on any
Haar system space `X` (Lechner et al. 2022, Proposition 2.13(c)). -/
def dyadicProjHaar (N : ℕ) : X →L[ℝ] X :=
  (dyadicProjHaarOnRange X N).extend (LinearMap.range (embedHaarSpan (X := X))).subtypeL

@[simp]
theorem dyadicProjHaar_embedHaarSpan (N : ℕ) (f : unitInterval.haarSpan) :
    dyadicProjHaar X N (embedHaarSpan (X := X) f) =
      embedHaarSpan (X := X) (unitInterval.dyadicProjHaarSpan N f) := by
  let y : LinearMap.range (embedHaarSpan (X := X)) := haarSpanEquivRange X f
  have hy : (LinearMap.range (embedHaarSpan (X := X))).subtypeL y = embedHaarSpan (X := X) f := rfl
  rw [← hy, dyadicProjHaar, (dyadicProjHaarOnRange X N).extend_eq
    (denseRange_haarSpanRange_subtype X) isometry_subtype_coe.isUniformInducing y]
  change embedHaarSpan (X := X)
    (unitInterval.dyadicProjHaarSpan N ((haarSpanEquivRange X).symm y)) = _
  dsimp only [y]
  rw [(haarSpanEquivRange X).symm_apply_apply f]

theorem norm_dyadicProjHaar_apply_le (N : ℕ) (x : X) :
    ‖dyadicProjHaar X N x‖ ≤ ‖x‖ := by
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_le (dyadicProjHaar X N).continuous.norm continuous_norm) fun f ↦ ?_
  rw [dyadicProjHaar_embedHaarSpan]
  exact norm_embedHaarSpan_dyadicProjHaarSpan_le X N f

theorem norm_dyadicProjHaar_le (N : ℕ) : ‖dyadicProjHaar X N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_dyadicProjHaar_apply_le X N x

@[simp]
theorem dyadicProjHaar_zero : dyadicProjHaar X 0 = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_eq (dyadicProjHaar X 0).continuous continuous_const) fun f ↦ ?_
  simp

theorem dyadicProjHaar_comp (n m : ℕ) (x : X) :
    dyadicProjHaar X n (dyadicProjHaar X m x) = dyadicProjHaar X (min n m) x := by
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_eq ((dyadicProjHaar X n).comp (dyadicProjHaar X m)).continuous
      (dyadicProjHaar X (min n m)).continuous) fun f ↦ ?_
  simp only [dyadicProjHaar_embedHaarSpan, unitInterval.dyadicProjHaarSpan_comp]

theorem tendsto_dyadicProjHaar (x : X) :
    Tendsto (fun N ↦ dyadicProjHaar X N x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp
    ((denseRange_embedHaarSpan (X := X)).closure_range ▸ Set.mem_univ x) (ε / 3) (by linarith)
  obtain ⟨f, rfl⟩ := hy_mem
  obtain ⟨N₀, hN₀⟩ := unitInterval.exists_nat_forall_ge_dyadicProjHaarSpan_eq f
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hfix : dyadicProjHaar X N (embedHaarSpan (X := X) f) = embedHaarSpan (X := X) f := by
    rw [dyadicProjHaar_embedHaarSpan, hN₀ N hN]
  have hfix' : dist (dyadicProjHaar X N (embedHaarSpan (X := X) f)) x =
      dist (embedHaarSpan (X := X) f) x := by
    rw [hfix]
  have h1 : dist (dyadicProjHaar X N x) (dyadicProjHaar X N (embedHaarSpan (X := X) f)) ≤
      dist x (embedHaarSpan (X := X) f) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_dyadicProjHaar_apply_le X N _
  calc dist (dyadicProjHaar X N x) x
      ≤ dist (dyadicProjHaar X N x) (dyadicProjHaar X N (embedHaarSpan (X := X) f)) +
          dist (dyadicProjHaar X N (embedHaarSpan (X := X) f)) x := dist_triangle _ _ _
    _ ≤ dist x (embedHaarSpan (X := X) f) + dist (embedHaarSpan (X := X) f) x := by
        rw [hfix']; exact add_le_add_left h1 _
    _ = 2 * dist x (embedHaarSpan (X := X) f) := by
        rw [dist_comm (embedHaarSpan (X := X) f) x]; ring
    _ < ε := by linarith

theorem toL1_dyadicProjHaar (N : ℕ) (x : X) :
    toL1 X (dyadicProjHaar X N x) = TauCeti.unitInterval.dyadicProj ℝ 1 N (toL1 X x) := by
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (isClosed_eq ((toL1 X).comp (dyadicProjHaar X N)).continuous
      ((TauCeti.unitInterval.dyadicProj ℝ 1 N).comp (toL1 X)).continuous) fun f ↦ ?_
  rw [dyadicProjHaar_embedHaarSpan, toL1_embedHaarSpan, toL1_embedHaarSpan,
    unitInterval.toLp_dyadicProjHaarSpan]

private lemma dyadicProjHaar_mem_span_fin (N : ℕ) (x : X) :
    dyadicProjHaar X N x ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ haarVec X i) := by
  let S := Submodule.span ℝ (Set.range fun i : Fin N ↦ haarVec X i)
  have hfinS : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hcl : IsClosed (S : Set X) := Submodule.isClosed_of_finiteDimensional S
  refine (denseRange_embedHaarSpan (X := X)).induction_on x
    (hcl.preimage (dyadicProjHaar X N).continuous) fun f ↦ ?_
  change dyadicProjHaar X N (embedHaarSpan (X := X) f) ∈ S
  rw [dyadicProjHaar_embedHaarSpan]
  let b := TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top
  let a : ℕ → ℝ := fun i ↦ b.coord i ((unitInterval.memLp_of_mem_haarSpan 1 f.2).toLp f.1)
  let fN : unitInterval.haarSpan :=
    ⟨∑ i : Fin N, a i • TauCeti.unitInterval.haarFun i,
      Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
        Submodule.smul_mem unitInterval.haarSpan _ (unitInterval.haarFun_mem_haarSpan i)⟩
  have hproj_eq : unitInterval.dyadicProjHaarSpan N f = fN := by
    refine unitInterval.toLp_haarSpan_injective 1 ?_
    dsimp only
    rw [unitInterval.toLp_dyadicProjHaarSpan,
      ← TauCeti.unitInterval.haarBasis_proj (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top, b.proj_apply]
    refine Lp.ext ?_
    have h1 := (unitInterval.memLp_of_mem_haarSpan 1 fN.2).coeFn_toLp
    have h2 := Lp.coeFn_finsetSum (Finset.range N) fun i ↦ a i • b i
    filter_upwards [h1, h2, ae_all_iff.mpr fun i : Fin N ↦ (Lp.coeFn_smul (a i) (b i)),
      ae_all_iff.mpr fun i : Fin N ↦
        TauCeti.unitInterval.coeFn_haarBasis (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top i]
      with t ht1 ht2 ht3 ht4
    rw [ht1, ht2]
    simp only [fN, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hk), ht3 ⟨k, Finset.mem_range.mp hk⟩, Pi.smul_apply,
      ht4 ⟨k, Finset.mem_range.mp hk⟩, RCLike.ofReal_real_eq_id, id_eq]
  rw [hproj_eq]
  have hfN_eq : fN = ∑ i : Fin N,
      a i • ⟨TauCeti.unitInterval.haarFun i, unitInterval.haarFun_mem_haarSpan i⟩ :=
    Subtype.ext (by simp [fN])
  rw [hfN_eq, map_sum]
  refine Submodule.sum_mem S fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem S (a i) (Submodule.subset_span ⟨i, (haarVec_def X i).symm⟩)

theorem finrank_range_dyadicProjHaar (N : ℕ) :
    Module.finrank ℝ (dyadicProjHaar X N).toLinearMap.range = N := by
  let R := (dyadicProjHaar X N).toLinearMap.range
  let S := Submodule.span ℝ (Set.range fun i : Fin N ↦ haarVec X i)
  have hfinS : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hle : R ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact dyadicProjHaar_mem_span_fin X N x
  have : FiniteDimensional ℝ R := Submodule.finiteDimensional_of_le hle
  refine le_antisymm ((Submodule.finrank_mono hle).trans
    ((finrank_range_le_card _).trans (by simp))) ?_
  have hli : LinearIndependent ℝ fun i : Fin N ↦
      (⟨haarVec X i, ⟨haarVec X i, by
        rw [haarVec_def, ContinuousLinearMap.coe_coe, dyadicProjHaar_embedHaarSpan,
          unitInterval.dyadicProjHaarSpan_haarFun, ite_eq_left i.2]⟩⟩ : R) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    have hg0 : ∑ j : Fin N, g j • haarVec X j = 0 := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val hg
    have hL1 := congrArg (toL1 X) hg0
    rw [map_sum, map_zero] at hL1
    simp_rw [map_smul, haarVec_def, toL1_embedHaarSpan,
      unitInterval.toLp_haarFun_eq_haarBasis 1 ENNReal.one_ne_top] at hL1
    have hcoord := congrArg ((TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).coord i) hL1
    simp only [map_sum, map_smul, map_zero,
      (TauCeti.unitInterval.haarBasis ℝ 1 ENNReal.one_ne_top).ortho, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro j _ hji; simp [Fin.val_ne_of_ne hji]
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  simpa using hli.fintype_card_le_finrank

/-- **The monotone Haar Schauder basis** of a Haar system space `X`
(Lechner et al. 2022, Proposition 2.13(c)). -/
def haarBasis : SchauderBasis ℝ X :=
  SchauderBasis.RankOneDecomposition.basis
    { P := dyadicProjHaar X
      e := haarVec X
      proj_zero := dyadicProjHaar_zero X
      finrank_range := finrank_range_dyadicProjHaar X
      proj_comp := dyadicProjHaar_comp X
      proj_tendsto := tendsto_dyadicProjHaar X
      e_mem_range := fun n ↦ ⟨haarVec X n, by
        rw [ContinuousLinearMap.coe_coe, SchauderBasis.succSub, sub_apply,
          haarVec_def, dyadicProjHaar_embedHaarSpan, dyadicProjHaar_embedHaarSpan,
          unitInterval.dyadicProjHaarSpan_haarFun, unitInterval.dyadicProjHaarSpan_haarFun,
          ite_eq_left (Nat.lt_succ_self n), ite_eq_right (lt_irrefl n), map_zero, sub_zero]⟩
      e_ne_zero := haarVec_ne_zero X }

@[simp]
theorem haarBasis_apply (n : ℕ) : haarBasis X n = haarVec X n :=
  congrFun (SchauderBasis.RankOneDecomposition.basis_coe _) n

@[simp]
theorem haarBasis_proj : (haarBasis X).proj = dyadicProjHaar X :=
  SchauderBasis.RankOneDecomposition.basis_proj _

/-- The Haar basis of any Haar system space `X` is a **monotone** Schauder basis
(Lechner et al. 2022, Proposition 2.13(c)). -/
theorem isMonotone_haarBasis : (haarBasis X).IsMonotone :=
  SchauderBasis.isMonotone_iff.mpr fun n ↦ by
    rw [haarBasis_proj]
    exact norm_dyadicProjHaar_le X n

/-- The canonical continuous linear embedding `HaarSystemSpace.toL1 X : X →L[ℝ] Lp ℝ 1 volume` is
injective for every Haar system space `X` (Lechner et al. 2022, Proposition 2.13(a)). -/
theorem toL1_injective : Function.Injective (toL1 X) := by
  change Function.Injective (toL1 X).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx0 : toL1 X x = 0 := hx
  have hproj0 : ∀ N : ℕ, dyadicProjHaar X N x = 0 := by
    intro N
    have hL1N : toL1 X (dyadicProjHaar X N x) = 0 := by
      rw [toL1_dyadicProjHaar, hx0, map_zero]
    have hmem : dyadicProjHaar X N x ∈
        Submodule.span ℝ (Set.range fun i : Fin N ↦ haarVec X i) :=
      dyadicProjHaar_mem_span_fin X N x
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    let fN : unitInterval.haarSpan :=
      ⟨∑ i : Fin N, c i • TauCeti.unitInterval.haarFun i,
        Submodule.sum_mem unitInterval.haarSpan fun i _ ↦
          Submodule.smul_mem unitInterval.haarSpan _ (unitInterval.haarFun_mem_haarSpan i)⟩
    have hfN_eq : fN = ∑ i : Fin N,
        c i • ⟨TauCeti.unitInterval.haarFun i, unitInterval.haarFun_mem_haarSpan i⟩ :=
      Subtype.ext (by simp [fN])
    have heq_fN : dyadicProjHaar X N x = embedHaarSpan (X := X) fN := by
      rw [← hc, hfN_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, haarVec_def]
    rw [heq_fN, toL1_embedHaarSpan] at hL1N
    have hfN0 : fN = 0 := unitInterval.toLp_haarSpan_injective 1
      (hL1N.trans (Lp.ext ((Lp.coeFn_zero ℝ 1 (volume : Measure I)).trans
        (unitInterval.memLp_of_mem_haarSpan 1 (0 : unitInterval.haarSpan).2).coeFn_toLp.symm)))
    rw [heq_fN, hfN0, map_zero]
  exact tendsto_nhds_unique (tendsto_dyadicProjHaar X x)
    (tendsto_const_nhds.congr fun N ↦ (hproj0 N).symm)

end Basis
end HaarSystemSpace
end MeasureTheory
