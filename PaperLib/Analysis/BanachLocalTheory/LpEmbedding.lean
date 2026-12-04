module

public import PaperLib.Analysis.BanachLocalTheory.TypeCotype
public import PaperLib.Analysis.BanachLocalTheory.UnitIntervalRademacher

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Complemented `ℓ^p` Embeddings into Atomless `Lp` Spaces and Hilbert Obstructions

Develops complemented isometric `ℓ^p` embeddings into `Lp 𝕜 p μ` (`1 ≤ p < ∞`, `𝕜 ∈ {ℝ, ℂ}`)
from pairwise disjoint sequences of measurable sets of positive finite measure, specializes to
atomless nonzero measures (including `(unitInterval, volume)`), and deduces sharp Rademacher
type/cotype obstructions and non-isomorphism with Hilbert-space subspaces when `p ≠ 2`.

## Main declarations

- `MeasureTheory.exists_pairwiseDisjoint_pos_lt_top_of_isAtomless`: extracts a pairwise disjoint
  sequence of measurable sets of positive finite measure for any atomless nonzero measure.
- `MeasureTheory.disjointUnitLp`, `MeasureTheory.disjointUnitLp_def`,
  `MeasureTheory.coeFn_disjointUnitLp`,
  `MeasureTheory.norm_disjointUnitLp`, `MeasureTheory.norm_sum_smul_disjointUnitLp`: normalized
  indicator
  sequence in `Lp 𝕜 p μ` spanning an isometric copy of `ℓ^p(ℕ, 𝕜)`.
- `MeasureTheory.lpEmbedLpOfPairwiseDisjoint`, `MeasureTheory.lpEmbedLpOfPairwiseDisjoint_apply`,
  `MeasureTheory.lpProjLpOfPairwiseDisjoint`, `MeasureTheory.lpProjLpOfPairwiseDisjoint_apply`,
  `MeasureTheory.norm_lpProjLpOfPairwiseDisjoint_le`,
  `MeasureTheory.lpProjLpOfPairwiseDisjoint_comp_embed`:
  `𝕜`-linear isometry `lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ` and norm-one conditional-expectation
  left inverse `Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p`.
- `MeasureTheory.exists_linearIsometry_lp_Lp_of_pairwiseDisjoint`,
  `MeasureTheory.exists_complemented_linearIsometry_lp_Lp_of_pairwiseDisjoint`,
  `MeasureTheory.exists_linearIsometry_lp_Lp_of_isAtomless`,
  `MeasureTheory.exists_complemented_linearIsometry_lp_Lp_of_isAtomless`,
  `MeasureTheory.exists_linearIsometry_lp_Lp_of_nullSingletonClass`,
  `MeasureTheory.unitInterval.exists_linearIsometry_lp_Lp`,
  `MeasureTheory.unitInterval.exists_complemented_linearIsometry_lp_Lp`: existence of complemented
  isometric `ℓ^p` copies in atomless, standard Borel singleton-null, and unit-interval `Lp` spaces.
- `MeasureTheory.le_min_two_of_hasType_Lp_of_pairwiseDisjoint`,
  `MeasureTheory.max_two_le_of_hasCotype_Lp_of_pairwiseDisjoint`,
  `MeasureTheory.le_min_two_of_hasType_Lp_of_isAtomless`,
  `MeasureTheory.max_two_le_of_hasCotype_Lp_of_isAtomless`: sharpness of Rademacher type `min p 2`
  and cotype `max p 2` for atomless nonzero `Lp 𝕜 p μ`.
- `MeasureTheory.not_exists_addMonoidHom_two_sided_bound_innerProductSpace_of_lp`,
  `MeasureTheory.not_exists_clm_lower_bound_innerProductSpace_of_Lp`,
  `MeasureTheory.isEmpty_continuousLinearEquiv_submodule_innerProductSpace_of_Lp`,
  `MeasureTheory.not_exists_closed_submodule_continuousLinearEquiv_hilbert_of_Lp`,
  `MeasureTheory.isEmpty_continuousLinearEquiv_innerProductSpace_of_Lp`,
  `MeasureTheory.unitInterval.not_exists_clm_lower_bound_innerProductSpace`,
  `MeasureTheory.unitInterval.isEmpty_continuousLinearEquiv_submodule_innerProductSpace`:
  Hilbert-subspace
  and inner-product-space non-embeddability and non-isomorphism obstructions for `p ≠ 2`.
- `MeasureTheory.not_hasType_Lp_one_two_unitInterval`,
  `MeasureTheory.not_hasCotype_Lp_two_unitInterval_of_two_lt`,
  `MeasureTheory.isEmpty_Lp_one_and_gt_two_equiv_lp_two_unitInterval`: negative `[Nontrivial]`
  sharpness and `L^p([0, 1]) ≄ ℓ^2` witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TauCeti Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology unitInterval

namespace MeasureTheory

section Helpers

private lemma eq_of_ofReal_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ENNReal.ofReal x = ENNReal.ofReal y) : x = y := by
  simpa [ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy] using congrArg ENNReal.toReal h

private lemma lp_norm_nonneg {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (f : Lp E p μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma lintegral_enorm_rpow_eq_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : Lp E p μ) :
    ∫⁻ x, ‖(f : α → E) x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (lp_norm_nonneg f) hp_pos.le, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

end Helpers

section LpEmbedding

private lemma exists_disjoint_split_of_pos_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsAtomless μ] {E : Set α} (hE : MeasurableSet E) (hpos : 0 < μ E) (hfin : μ E < ∞) :
    ∃ A R, MeasurableSet A ∧ MeasurableSet R ∧ Disjoint A R ∧ A ∪ R = E ∧
      0 < μ A ∧ μ A < ∞ ∧ 0 < μ R ∧ μ R < ∞ := by
  obtain ⟨A, hA, hAE, hApos, hAlt⟩ := IsAtomless.exists_lt_lt hE hpos
  have hAfin : μ A < ∞ := hAlt.trans hfin
  have hR_pos : 0 < μ (E \ A) := by
    rw [measure_sdiff hAE hA.nullMeasurableSet hAfin.ne]
    exact tsub_pos_of_lt hAlt
  exact ⟨A, E \ A, hA, hE.diff hA, disjoint_sdiff_self_right, Set.union_sdiff_cancel hAE,
    hApos, hAfin, hR_pos, (measure_mono Set.sdiff_subset).trans_lt hfin⟩

/-- Every atomless nonzero measure `μ` admits a sequence of pairwise disjoint measurable sets of
positive finite measure. -/
theorem exists_pairwiseDisjoint_pos_lt_top_of_isAtomless {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsAtomless μ] (hμ : μ ≠ 0) :
    ∃ A : ℕ → Set α, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧
      ∀ n, 0 < μ (A n) ∧ μ (A n) < ∞ := by
  obtain ⟨E₀, hE₀m, _, hE₀pos, hE₀fin⟩ :=
    IsSemifinite.exists_pos_lt_top MeasurableSet.univ (Measure.measure_univ_pos.2 hμ)
  let Step := {S : Set α // MeasurableSet S ∧ 0 < μ S ∧ μ S < ∞}
  let next : Step → Step × Step := fun S ↦
    let h := exists_disjoint_split_of_pos_fin S.2.1 S.2.2.1 S.2.2.2
    let hspec := Classical.choose_spec (Classical.choose_spec h)
    (⟨Classical.choose h, hspec.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩,
     ⟨Classical.choose (Classical.choose_spec h), hspec.2.1,
       hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2⟩)
  let rem : ℕ → Step := Nat.rec ⟨E₀, hE₀m, hE₀pos, hE₀fin⟩ fun _ R ↦ (next R).2
  have hnext_sub (S : Step) :
      (next S).1.1 ⊆ S.1 ∧ (next S).2.1 ⊆ S.1 ∧ Disjoint (next S).1.1 (next S).2.1 := by
    have hspec :=
      Classical.choose_spec (Classical.choose_spec (exists_disjoint_split_of_pos_fin S.2.1
        S.2.2.1 S.2.2.2))
    exact ⟨hspec.2.2.2.1 ▸ Set.subset_union_left,
      hspec.2.2.2.1 ▸ Set.subset_union_right, hspec.2.2.1⟩
  have hrem_mono {m n : ℕ} (hmn : m ≤ n) : (rem n).1 ⊆ (rem m).1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact (hnext_sub (rem (m + k))).2.1.trans (ih (by omega))
  refine ⟨fun n ↦ (next (rem n)).1.1, fun n ↦ (next (rem n)).1.2.1, fun m n hmn ↦ ?_,
    fun n ↦ (next (rem n)).1.2.2⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (hnext_sub (rem m)).2.2.mono_right ((hnext_sub (rem n)).1.trans (hrem_mono hlt))
  · exact (hnext_sub (rem n)).2.2.symm.mono_left ((hnext_sub (rem m)).1.trans (hrem_mono hgt))

section DisjointSystem

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Normalized indicator vector `(μ(A n)) ^ (-1 / p) • 1_{A n}` in `Lp 𝕜 p μ`. -/
def disjointUnitLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n)) (hAfin : ∀ n, μ (A n) < ∞) (n : ℕ) :
    Lp 𝕜 p μ :=
  ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜) • indicatorConstLp p (hAm n) (hAfin n).ne (1 : 𝕜)

/-- Defining formula for `MeasureTheory.disjointUnitLp`. -/
theorem disjointUnitLp_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n)) (hAfin : ∀ n, μ (A n) < ∞) (n : ℕ) :
    disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n =
      ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜) •
        indicatorConstLp p (hAm n) (hAfin n).ne (1 : 𝕜) :=
  rfl

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} {A : ℕ → Set α}

/-- Almost-everywhere representative of `disjointUnitLp`. -/
theorem coeFn_disjointUnitLp (hAm : ∀ n, MeasurableSet (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (n : ℕ) :
    (⇑(disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n) : α → 𝕜) =ᵐ[μ]
      fun x ↦ (A n).indicator (fun _ ↦ ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x := by
  rw [disjointUnitLp_def]
  filter_upwards [Lp.coeFn_smul ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)
      (indicatorConstLp p (hAm n) (hAfin n).ne (1 : 𝕜)),
    indicatorConstLp_coeFn (μ := μ) (p := p) (s := A n) (hs := hAm n)
      (hμs := (hAfin n).ne) (c := (1 : 𝕜))] with x h1 h2
  rw [h1, Pi.smul_apply, h2]
  by_cases hx : x ∈ A n <;> simp [hx, smul_eq_mul]

variable [Fact (1 ≤ p)]

/-- Each normalized indicator `disjointUnitLp` has `Lp` norm `1` (`1 ≤ p < ∞`). -/
@[simp]
theorem norm_disjointUnitLp (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) (n : ℕ) :
    ‖disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n‖ = 1 := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hμr : 0 < μ.real (A n) := ENNReal.toReal_pos (hApos n).ne' (hAfin n).ne
  rw [disjointUnitLp_def, norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg hμr.le _),
    norm_indicatorConstLp hp₀ hp_top, norm_one, one_mul, one_div, ← Real.rpow_add hμr,
    neg_add_cancel, Real.rpow_zero]

/-- Exact `ℓ^p` norm identity for finite linear combinations of `disjointUnitLp` (`1 ≤ p < ∞`). -/
theorem norm_sum_smul_disjointUnitLp (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (s : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ n ∈ s, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n‖ =
      (∑ n ∈ s, ‖c n‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  refine (Real.rpow_left_inj (norm_nonneg _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) hp_pos.ne').1 ?_
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), inv_mul_cancel₀ hp_pos.ne',
    Real.rpow_one]
  refine eq_of_ofReal_eq (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
  have hterm_ae (n : ℕ) : (⇑(c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n) : α → 𝕜) =ᵐ[μ]
      fun x ↦ (A n).indicator (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x := by
    filter_upwards [Lp.coeFn_smul (c n) (disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n),
      coeFn_disjointUnitLp (𝕜 := 𝕜) (p := p) hAm hAfin n] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    by_cases hx : x ∈ A n <;> simp [hx]
  have hsum_ae :
      (⇑(∑ n ∈ s, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n) : α → 𝕜) =ᵐ[μ] fun x ↦
        ∑ n ∈ s, (A n).indicator (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x := by
    filter_upwards [Lp.coeFn_finsetSum s fun n ↦ c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n,
      ae_all_iff.2 hterm_ae] with x h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ h2 n
  have hpt (x : α) :
      ‖∑ n ∈ s, (A n).indicator
          (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x‖ₑ ^ p.toReal =
        ∑ n ∈ s, ‖(A n).indicator
          (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x‖ₑ ^ p.toReal := by
    by_cases hx : ∃ n ∈ s, x ∈ A n
    · rcases hx with ⟨n₀, hn₀, hxn₀⟩
      have huniq {n : ℕ} (hn : n ∈ s) (hne : n ≠ n₀) : x ∉ A n := fun hxn ↦
        Set.disjoint_left.1 (hAd hne) hxn hxn₀
      rw [Finset.sum_eq_single_of_mem n₀ hn₀ fun n hn hne ↦ by
          rw [Set.indicator_of_notMem (huniq hn hne)],
        Finset.sum_eq_single_of_mem n₀ hn₀ fun n hn hne ↦ by
          rw [Set.indicator_of_notMem (huniq hn hne), eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]]
    · push Not at hx
      have h0 (n : ℕ) (hn : n ∈ s) :
          (A n).indicator (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x = 0 :=
        Set.indicator_of_notMem (hx n hn) _
      rw [Finset.sum_eq_zero fun n hn ↦ h0 n hn,
        Finset.sum_eq_zero fun n hn ↦ by rw [h0 n hn, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos],
        eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
  have hterm_int (n : ℕ) :
      ∫⁻ x, ‖(A n).indicator
          (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x‖ₑ ^ p.toReal ∂μ =
        ENNReal.ofReal (‖c n‖ ^ p.toReal) := by
    rw [lintegral_congr_ae ((hterm_ae n).symm.mono fun x hx ↦
          congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) hx),
      lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top, norm_smul,
      norm_disjointUnitLp hp_top hAm hApos hAfin n, mul_one]
  rw [← lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top,
    lintegral_congr_ae (hsum_ae.mono fun x hx ↦ show
      ‖(⇑(∑ n ∈ s, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n) : α → 𝕜) x‖ₑ ^ p.toReal =
        ∑ n ∈ s, ‖(A n).indicator
          (fun _ ↦ c n * ((μ.real (A n) ^ (-p.toReal⁻¹) : ℝ) : 𝕜)) x‖ₑ ^ p.toReal by
      dsimp only at hx
      rw [hx, hpt]),
    lintegral_finsetSum' s fun n _ ↦
      ((measurable_const.indicator (hAm n)).aemeasurable.eNorm).pow_const p.toReal,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact Finset.sum_congr rfl fun n _ ↦ hterm_int n

private lemma summable_smul_disjointUnitLp (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (c : lp (fun _ : ℕ ↦ 𝕜) p) :
    Summable (fun n ↦ c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp c).summable hp_pos) _
    (Real.rpow_pos_of_pos hε p.toReal)
  refine ⟨s, fun t ht ↦ ?_⟩
  rw [norm_sum_smul_disjointUnitLp hp_top hAm hAd hApos hAfin t c]
  have hst := hs t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hst
  have hε_eq : (ε ^ p.toReal) ^ p.toReal⁻¹ = ε := by
    rw [← Real.rpow_mul hε.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  exact (Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hst
    (inv_pos.2 hp_pos)).trans_eq hε_eq

/-- Canonical `𝕜`-linear isometry `lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ` induced by a pairwise
disjoint sequence of measurable sets of positive finite measure (`1 ≤ p < ∞`). -/
def lpEmbedLpOfPairwiseDisjoint (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) :
    lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ :=
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  { toFun := fun c ↦ ∑' n, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n
    map_add' := fun c d ↦ by
      simp_rw [lp.coeFn_add, Pi.add_apply, add_smul]
      exact (summable_smul_disjointUnitLp hp_top hAm hAd hApos hAfin c).tsum_add
        (summable_smul_disjointUnitLp hp_top hAm hAd hApos hAfin d)
    map_smul' := fun r c ↦ by
      simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
      exact (summable_smul_disjointUnitLp hp_top hAm hAd hApos hAfin c).tsum_const_smul r
    norm_map' := fun c ↦ by
      have htend_norm :
          Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n‖)
            atTop (𝓝 ‖∑' n, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n‖) :=
        (summable_smul_disjointUnitLp hp_top hAm hAd hApos hAfin c).hasSum.tendsto_sum_nat.norm
      have htend_c : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, ‖c n‖ ^ p.toReal) ^ p.toReal⁻¹)
          atTop (𝓝 ((∑' n, ‖c n‖ ^ p.toReal) ^ p.toReal⁻¹)) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (inv_nonneg.2 hp_pos.le))).tendsto.comp
          ((lp.memℓp c).summable hp_pos).hasSum.tendsto_sum_nat
      have hcongr :
          (fun N ↦ ‖∑ n ∈ Finset.range N, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n‖) =
            fun N ↦ (∑ n ∈ Finset.range N, ‖c n‖ ^ p.toReal) ^ p.toReal⁻¹ :=
        funext fun N ↦ norm_sum_smul_disjointUnitLp hp_top hAm hAd hApos hAfin (Finset.range N) c
      rw [hcongr] at htend_norm
      rw [lp.norm_eq_tsum_rpow hp_pos, one_div]
      exact tendsto_nhds_unique htend_norm htend_c }

/-- Formula for `lpEmbedLpOfPairwiseDisjoint`. -/
theorem lpEmbedLpOfPairwiseDisjoint_apply (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (c : lp (fun _ : ℕ ↦ 𝕜) p) :
    lpEmbedLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin c =
      ∑' n, c n • disjointUnitLp (μ := μ) 𝕜 p hAm hAfin n :=
  rfl

private lemma enorm_coord_rpow_le_setLIntegral (hp_top : p ≠ ∞) (hApos : ∀ n, 0 < μ (A n))
    (hAfin : ∀ n, μ (A n) < ∞) (f : Lp 𝕜 p μ) (n : ℕ) :
    ENNReal.ofReal
        (‖((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) *
          ∫ x in A n, (f : α → 𝕜) x ∂μ‖ ^ p.toReal) ≤
      ∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := by
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_ge1
  have hμr : 0 < μ.real (A n) := ENNReal.toReal_pos (hApos n).ne' (hAfin n).ne
  have hfin_m : IsFiniteMeasure (μ.restrict (A n)) := ⟨by simpa using hAfin n⟩
  have hint : IntegrableOn (f : α → 𝕜) (A n) μ :=
    ((Lp.memLp f).restrict (A n)).integrable Fact.out
  have hholder :
      ENNReal.ofReal (μ.real (A n) ^ (p.toReal⁻¹ - 1) * ∫ x in A n, ‖(f : α → 𝕜) x‖ ∂μ) ≤
        (∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hμr.le _),
      ofReal_integral_norm_eq_lintegral_eNorm hint]
    rcases eq_or_lt_of_le hp_ge1 with hp1 | hp1_lt
    · simp [← hp1, Real.rpow_zero]
    · set q : ℝ := p.toReal / (p.toReal - 1)
      have hpq : p.toReal.HolderConjugate q := .conjExponent hp1_lt
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (A n)) hpq
        (Lp.stronglyMeasurable f).eNorm.aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ ↦ (1 : ℝ≥0∞)) _)
      simp only [lintegral_const, Measure.restrict_apply .univ, Set.univ_inter, one_div] at hhol
      have hhol' : ∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ∂μ ≤
          (∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ * μ (A n) ^ q⁻¹ := by
        simpa [Pi.mul_apply, ENNReal.one_rpow] using hhol
      have hq_inv : q⁻¹ = 1 - p.toReal⁻¹ := by have hsum := hpq.inv_add_inv_eq_one; linarith
      have hμ_eq : ENNReal.ofReal (μ.real (A n) ^ (p.toReal⁻¹ - 1)) * μ (A n) ^ q⁻¹ = 1 := by
        rw [← ENNReal.ofReal_toReal (hAfin n).ne, ← Measure.real_def,
          ENNReal.ofReal_rpow_of_nonneg hμr.le hpq.symm.inv_nonneg,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hμr.le _), ← Real.rpow_add hμr, hq_inv,
          sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one]
      calc ENNReal.ofReal (μ.real (A n) ^ (p.toReal⁻¹ - 1)) * ∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ∂μ
          ≤ ENNReal.ofReal (μ.real (A n) ^ (p.toReal⁻¹ - 1)) *
              ((∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ * μ (A n) ^ q⁻¹) :=
            mul_le_mul_right hhol' _
        _ = (ENNReal.ofReal (μ.real (A n) ^ (p.toReal⁻¹ - 1)) * μ (A n) ^ q⁻¹) *
              (∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by ring
        _ = (∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹ := by rw [hμ_eq, one_mul]
  have hprod :
      ‖((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) * ∫ x in A n, (f : α → 𝕜) x ∂μ‖ ≤
        μ.real (A n) ^ (p.toReal⁻¹ - 1) * ∫ x in A n, ‖(f : α → 𝕜) x‖ ∂μ := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hμr.le _)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (Real.rpow_nonneg hμr.le _)
  calc ENNReal.ofReal (‖((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) *
            ∫ x in A n, (f : α → 𝕜) x ∂μ‖ ^ p.toReal)
      ≤ ENNReal.ofReal
          ((μ.real (A n) ^ (p.toReal⁻¹ - 1) * ∫ x in A n, ‖(f : α → 𝕜) x‖ ∂μ) ^ p.toReal) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hprod hp_pos.le)
    _ ≤ ((∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ) ^ p.toReal⁻¹) ^ p.toReal := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le]
        exact ENNReal.rpow_le_rpow hholder hp_pos.le
    _ = ∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]

/-- Norm-one `𝕜`-linear left inverse `Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p` to
`lpEmbedLpOfPairwiseDisjoint` (`1 ≤ p < ∞`). -/
def lpProjLpOfPairwiseDisjoint (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) :
    Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  let coord : Lp 𝕜 p μ → ℕ → 𝕜 :=
    fun f n ↦ ((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) * ∫ x in A n, (f : α → 𝕜) x ∂μ
  have hsum_le (f : Lp 𝕜 p μ) (s : Finset ℕ) :
      ∑ n ∈ s, ‖coord f n‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top f]
    calc ∑ n ∈ s, ENNReal.ofReal (‖coord f n‖ ^ p.toReal)
        ≤ ∑ n ∈ s, ∫⁻ x in A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ :=
          Finset.sum_le_sum fun n _ ↦ enorm_coord_rpow_le_setLIntegral hp_top hApos hAfin f n
      _ = ∫⁻ x in ⋃ n ∈ s, A n, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := by
          rw [← lintegral_biUnion_finset (hAd.set_pairwise _) (fun n _ ↦ hAm n)]
      _ ≤ ∫⁻ x, ‖(f : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
  have hmem (f : Lp 𝕜 p μ) : Memℓp (coord f) p :=
    (memℓp_gen_iff hp_pos).2 (summable_of_sum_le (fun _ ↦ by positivity) fun s ↦ hsum_le f s)
  have hcoord_add (f g : Lp 𝕜 p μ) (n : ℕ) : coord (f + g) n = coord f n + coord g n := by
    have hfin_m : IsFiniteMeasure (μ.restrict (A n)) := ⟨by simpa using hAfin n⟩
    dsimp only [coord]
    have hadd : (fun x ↦ (⇑(f + g) : α → 𝕜) x) =ᵐ[μ.restrict (A n)]
        fun x ↦ (f : α → 𝕜) x + (g : α → 𝕜) x :=
      (Lp.coeFn_add f g).restrict
    rw [integral_congr_ae hadd, integral_add (((Lp.memLp f).restrict (A n)).integrable Fact.out)
      (((Lp.memLp g).restrict (A n)).integrable Fact.out), mul_add]
  have hcoord_smul (r : 𝕜) (f : Lp 𝕜 p μ) (n : ℕ) : coord (r • f) n = r * coord f n := by
    dsimp only [coord]
    have hsm : (fun x ↦ (⇑(r • f) : α → 𝕜) x) =ᵐ[μ.restrict (A n)] fun x ↦ r • (f : α → 𝕜) x :=
      (Lp.coeFn_smul r f).restrict
    rw [integral_congr_ae hsm, integral_smul, smul_eq_mul, mul_left_comm]
  let L : Lp 𝕜 p μ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun f ↦ ⟨coord f, hmem f⟩
      map_add' := fun f g ↦ by ext n; exact hcoord_add f g n
      map_smul' := fun r f ↦ by ext n; exact hcoord_smul r f n }
  L.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg f) fun s ↦ hsum_le f s

/-- Coordinate evaluation of `lpProjLpOfPairwiseDisjoint`. -/
@[simp]
theorem lpProjLpOfPairwiseDisjoint_apply (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (f : Lp 𝕜 p μ) (n : ℕ) :
    lpProjLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin f n =
      ((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) * ∫ x in A n, (f : α → 𝕜) x ∂μ :=
  rfl

/-- Operator norm of `lpProjLpOfPairwiseDisjoint` is at most `1`. -/
theorem norm_lpProjLpOfPairwiseDisjoint_le (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) :
    ‖lpProjLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin‖ ≤ 1 := by
  dsimp only [lpProjLpOfPairwiseDisjoint]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `lpProjLpOfPairwiseDisjoint` is a left inverse to `lpEmbedLpOfPairwiseDisjoint`. -/
@[simp]
theorem lpProjLpOfPairwiseDisjoint_comp_embed (hp_top : p ≠ ∞) (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (c : lp (fun _ : ℕ ↦ 𝕜) p) :
    lpProjLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin
        (lpEmbedLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin c) =
      c := by
  let P := lpProjLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin
  have hunit (m : ℕ) :
      P (disjointUnitLp (μ := μ) 𝕜 p hAm hAfin m) = lp.single (E := fun _ : ℕ ↦ 𝕜) p m 1 := by
    ext n
    rw [show P (disjointUnitLp (μ := μ) 𝕜 p hAm hAfin m) n =
        ((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜) *
          ∫ x in A n, (⇑(disjointUnitLp (μ := μ) 𝕜 p hAm hAfin m) : α → 𝕜) x ∂μ from rfl,
      integral_congr_ae ((coeFn_disjointUnitLp (𝕜 := 𝕜) (p := p) hAm hAfin m).restrict),
      lp.single_apply, Pi.single_apply]
    by_cases hnm : n = m
    · subst hnm
      have hμr : 0 < μ.real (A n) := ENNReal.toReal_pos (hApos n).ne' (hAfin n).ne
      rw [setIntegral_indicator (hAm n), Set.inter_self, setIntegral_const, Algebra.smul_def]
      simp only [↓reduceIte]
      rw [← mul_assoc, mul_right_comm ((μ.real (A n) ^ (p.toReal⁻¹ - 1) : ℝ) : 𝕜),
        ← RCLike.ofReal_mul, ← Real.rpow_add hμr,
        show p.toReal⁻¹ - 1 + -p.toReal⁻¹ = (-1 : ℝ) by ring, ← RCLike.ofReal_mul,
        Real.rpow_neg_one, inv_mul_cancel₀ hμr.ne', RCLike.ofReal_one]
    · rw [setIntegral_indicator (hAm m), (hAd hnm).inter_eq, setIntegral_empty, mul_zero]
      simp [hnm]
  have hP_sum :=
    ((summable_smul_disjointUnitLp hp_top hAm hAd hApos hAfin c).hasSum).map P P.continuous
  have hP_eq : HasSum (fun n ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) p n (c n)) (P (
      lpEmbedLpOfPairwiseDisjoint (μ := μ) (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin c)) := by
    refine hP_sum.congr_fun fun n ↦ ?_
    rw [Function.comp_apply, P.map_smul, hunit n]
    ext k
    by_cases hkn : k = n <;> simp [lp.single_apply, hkn]
  exact hP_eq.unique (lp.hasSum_single hp_top c)

end DisjointSystem

section ExistenceEmbeddings

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Existence of a `𝕜`-linear isometry `lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ` (`1 ≤ p < ∞`). -/
theorem exists_linearIsometry_lp_Lp_of_pairwiseDisjoint (hp_top : p ≠ ∞)
    {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n)) (hAd : Pairwise (Disjoint on A))
    (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ) :=
  ⟨lpEmbedLpOfPairwiseDisjoint hp_top hAm hAd hApos hAfin⟩

/-- Complemented `ℓ^p` embedding from pairwise disjoint sets (`1 ≤ p < ∞`). -/
theorem exists_complemented_linearIsometry_lp_Lp_of_pairwiseDisjoint (hp_top : p ≠ ∞)
    {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n)) (hAd : Pairwise (Disjoint on A))
    (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞) :
    ∃ (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ) (P : Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p),
      ‖P‖ ≤ 1 ∧ ∀ c, P (T c) = c :=
  ⟨lpEmbedLpOfPairwiseDisjoint hp_top hAm hAd hApos hAfin,
   lpProjLpOfPairwiseDisjoint hp_top hAm hAd hApos hAfin,
   norm_lpProjLpOfPairwiseDisjoint_le hp_top hAm hAd hApos hAfin,
   lpProjLpOfPairwiseDisjoint_comp_embed hp_top hAm hAd hApos hAfin⟩

/-- **Isometric `ℓ^p` embedding into atomless nonzero `Lp 𝕜 p μ` (`1 ≤ p < ∞`).** -/
theorem exists_linearIsometry_lp_Lp_of_isAtomless [IsAtomless μ] (hμ : μ ≠ 0) (hp_top : p ≠ ∞) :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ) := by
  obtain ⟨A, hAm, hAd, hAb⟩ := exists_pairwiseDisjoint_pos_lt_top_of_isAtomless hμ
  exact exists_linearIsometry_lp_Lp_of_pairwiseDisjoint hp_top hAm hAd
    (fun n ↦ (hAb n).1) (fun n ↦ (hAb n).2)

/-- **Complemented isometric `ℓ^p` embedding into atomless nonzero `Lp 𝕜 p μ` (`1 ≤ p < ∞`).** -/
theorem exists_complemented_linearIsometry_lp_Lp_of_isAtomless [IsAtomless μ] (hμ : μ ≠ 0)
    (hp_top : p ≠ ∞) :
    ∃ (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ) (P : Lp 𝕜 p μ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p),
      ‖P‖ ≤ 1 ∧ ∀ c, P (T c) = c := by
  obtain ⟨A, hAm, hAd, hAb⟩ := exists_pairwiseDisjoint_pos_lt_top_of_isAtomless hμ
  exact exists_complemented_linearIsometry_lp_Lp_of_pairwiseDisjoint hp_top hAm hAd
    (fun n ↦ (hAb n).1) (fun n ↦ (hAb n).2)

/-- Isometric `ℓ^p` embedding into `Lp 𝕜 p μ` (`1 ≤ p < ∞`) on a standard Borel space for any
nonzero `σ`-finite measure vanishing on singletons. -/
theorem exists_linearIsometry_lp_Lp_of_nullSingletonClass [StandardBorelSpace α]
    [SigmaFinite μ] [NullSingletonClass μ] (hμ : μ ≠ 0) (hp_top : p ≠ ∞) :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p μ) := by
  have : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_linearIsometry_lp_Lp_of_isAtomless hμ hp_top

end ExistenceEmbeddings

/-- Isometric `ℓ^p` embedding into `Lp 𝕜 p (volume : Measure unitInterval)` (`1 ≤ p < ∞`). -/
theorem unitInterval.exists_linearIsometry_lp_Lp (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) :
    Nonempty (lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure I)) := by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  exact exists_linearIsometry_lp_Lp_of_isAtomless unitInterval.volume_unitInterval_ne_zero hp_top

/-- Complemented isometric `ℓ^p` embedding into `Lp 𝕜 p (volume : Measure unitInterval)`
(`1 ≤ p < ∞`). -/
theorem unitInterval.exists_complemented_linearIsometry_lp_Lp (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ (T : lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[𝕜] Lp 𝕜 p (volume : Measure I))
      (P : Lp 𝕜 p (volume : Measure I) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p),
      ‖P‖ ≤ 1 ∧ ∀ c, P (T c) = c := by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  exact exists_complemented_linearIsometry_lp_Lp_of_isAtomless
    unitInterval.volume_unitInterval_ne_zero hp_top

end LpEmbedding

section Obstructions

private def lpOfRealEmbed {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : ℕ ↦ ℝ) p →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ 𝕜) p where
  toFun x := ⟨fun n ↦ (x n : 𝕜), by
    have hnorm (n : ℕ) : ‖(x n : 𝕜)‖ = ‖x n‖ := by rw [RCLike.norm_ofReal, Real.norm_eq_abs]
    change Memℓp (fun n ↦ (x n : 𝕜)) p
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [memℓp_infty_iff]
      obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (lp.memℓp x)
      exact ⟨C, by rintro _ ⟨n, rfl⟩; dsimp only; rw [hnorm n]; exact hC ⟨n, rfl⟩⟩
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      rw [memℓp_gen_iff hp_pos]
      simpa [hnorm] using (memℓp_gen_iff hp_pos).1 (lp.memℓp x)⟩
  map_add' x y := by ext n; change ((x n + y n : ℝ) : 𝕜) = (x n : 𝕜) + (y n : 𝕜); simp
  map_smul' c x := by ext n; change ((c * x n : ℝ) : 𝕜) = c • (x n : 𝕜); simp [Algebra.smul_def]
  norm_map' x := by
    have hnorm (n : ℕ) : ‖(x n : 𝕜)‖ = ‖x n‖ := by rw [RCLike.norm_ofReal, Real.norm_eq_abs]
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]; congr 1; funext n; exact hnorm n
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
      congr 2
      funext n
      change ‖(x n : 𝕜)‖ ^ p.toReal = ‖x n‖ ^ p.toReal
      rw [hnorm n]

/-- **Sharpness of Rademacher type `min p 2` on `Lp 𝕜 p μ`.** -/
theorem le_min_two_of_hasType_Lp_of_pairwiseDisjoint {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] {C : ℝ≥0}
    (hp_top : p ≠ ∞) {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (h : HasType (MeasureTheory.Lp 𝕜 p μ) r C) : r ≤ min p 2 := by
  obtain ⟨ι⟩ :=
    exists_linearIsometry_lp_Lp_of_pairwiseDisjoint (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin
  have hreal : HasType (lp (fun _ : ℕ ↦ ℝ) p) r C :=
    (h.of_linearIsometry ι).of_linearIsometry (lpOfRealEmbed p)
  exact le_min (hreal.le_of_lp hp_top) hreal.le_two

/-- **Sharpness of Rademacher cotype `max p 2` on `Lp 𝕜 p μ`.** -/
theorem max_two_le_of_hasCotype_Lp_of_pairwiseDisjoint {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ≥0}
    (hp_top : p ≠ ∞) {A : ℕ → Set α} (hAm : ∀ n, MeasurableSet (A n))
    (hAd : Pairwise (Disjoint on A)) (hApos : ∀ n, 0 < μ (A n)) (hAfin : ∀ n, μ (A n) < ∞)
    (h : HasCotype (MeasureTheory.Lp 𝕜 p μ) q C) : max p 2 ≤ q := by
  obtain ⟨ι⟩ :=
    exists_linearIsometry_lp_Lp_of_pairwiseDisjoint (𝕜 := 𝕜) (p := p) hp_top hAm hAd hApos hAfin
  have hreal : HasCotype (lp (fun _ : ℕ ↦ ℝ) p) q C :=
    (h.of_linearIsometry ι).of_linearIsometry (lpOfRealEmbed p)
  exact max_le (hreal.le_of_lp hp_top) hreal.two_le

/-- Sharpness of Rademacher type `min p 2` for atomless nonzero `Lp 𝕜 p μ` (`1 ≤ p < ∞`). -/
theorem le_min_two_of_hasType_Lp_of_isAtomless {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsAtomless μ] (hμ : μ ≠ 0) [RCLike 𝕜] {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] {C : ℝ≥0} (hp_top : p ≠ ∞)
    (h : HasType (MeasureTheory.Lp 𝕜 p μ) r C) : r ≤ min p 2 := by
  obtain ⟨A, hAm, hAd, hAb⟩ := exists_pairwiseDisjoint_pos_lt_top_of_isAtomless hμ
  exact le_min_two_of_hasType_Lp_of_pairwiseDisjoint hp_top hAm hAd
    (fun n ↦ (hAb n).1) (fun n ↦ (hAb n).2) h

/-- Sharpness of Rademacher cotype `max p 2` for atomless nonzero `Lp 𝕜 p μ` (`1 ≤ p < ∞`). -/
theorem max_two_le_of_hasCotype_Lp_of_isAtomless {α 𝕜 : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsAtomless μ] (hμ : μ ≠ 0) [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {C : ℝ≥0} (hp_top : p ≠ ∞)
    (h : HasCotype (MeasureTheory.Lp 𝕜 p μ) q C) : max p 2 ≤ q := by
  obtain ⟨A, hAm, hAd, hAb⟩ := exists_pairwiseDisjoint_pos_lt_top_of_isAtomless hμ
  exact max_two_le_of_hasCotype_Lp_of_pairwiseDisjoint hp_top hAm hAd
    (fun n ↦ (hAb n).1) (fun n ↦ (hAb n).2) h

/-- **Master Hilbert-subspace obstruction**. -/
theorem not_exists_addMonoidHom_two_sided_bound_innerProductSpace_of_lp
    {E H 𝕜' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [RCLike 𝕜']
    [InnerProductSpace 𝕜' H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (ι : lp (fun _ : ℕ ↦ ℝ) p →ₗᵢ[ℝ] E) (T : E →+ H)
    {K M : ℝ≥0} (hK : ∀ x, ‖x‖ ≤ (K : ℝ) * ‖T x‖) (hM : ∀ x, ‖T x‖ ≤ (M : ℝ) * ‖x‖) : False := by
  have hT2 : HasType E 2 (K * 1 * M) := (hasType_two_of_innerProductSpace 𝕜' H).of_map T hK hM
  have hC2 : HasCotype E 2 (K * 1 * M) := (hasCotype_two_of_innerProductSpace 𝕜' H).of_map T hK hM
  exact hp2 (le_antisymm ((HasCotype.of_linearIsometry hC2 ι).le_of_lp hp_top)
    ((HasType.of_linearIsometry hT2 ι).le_of_lp hp_top))

section LpHilbertObstructions

/-- **No lower-bounded continuous linear map from `Lp 𝕜 p μ` (`p ≠ 2`) into an inner product
space.** -/
theorem not_exists_clm_lower_bound_innerProductSpace_of_Lp
    {α 𝕜 𝕜₀ 𝕜' H : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NontriviallyNormedField 𝕜₀] [NormedSpace 𝕜₀ (Lp 𝕜 p μ)] [NormedAddCommGroup H]
    [RCLike 𝕜'] [InnerProductSpace 𝕜' H] [NormedSpace 𝕜₀ H] [IsAtomless μ] (hμ : μ ≠ 0)
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) (T : Lp 𝕜 p μ →L[𝕜₀] H)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ f : Lp 𝕜 p μ, c * ‖f‖ ≤ ‖T f‖) : False := by
  obtain ⟨ι⟩ := exists_linearIsometry_lp_Lp_of_isAtomless (𝕜 := 𝕜) (p := p) hμ hp_top
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  let M : ℝ≥0 := ⟨‖T‖, norm_nonneg T⟩
  have hK (f : Lp 𝕜 p μ) : ‖f‖ ≤ (K : ℝ) * ‖T f‖ := by
    change ‖f‖ ≤ c⁻¹ * ‖T f‖
    rw [le_inv_mul_iff₀ hc]
    exact hlow f
  let ιR : lp (fun _ : ℕ ↦ 𝕜) p →ₗᵢ[ℝ] Lp 𝕜 p μ :=
    { toLinearMap := ι.toLinearMap.restrictScalars ℝ
      norm_map' := ι.norm_map }
  exact not_exists_addMonoidHom_two_sided_bound_innerProductSpace_of_lp (𝕜' := 𝕜') hp_top hp2
    (ιR.comp (lpOfRealEmbed p)) T.toAddMonoidHom (K := K) (M := M) hK (fun f ↦ T.le_opNorm f)

/-- **Non-isomorphism of `Lp 𝕜 p μ` (`p ≠ 2`) with any subspace of an inner product space.** -/
theorem isEmpty_continuousLinearEquiv_submodule_innerProductSpace_of_Lp
    {α 𝕜 𝕜' H : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [InnerProductSpace 𝕜' H]
    [IsAtomless μ] (hμ : μ ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (S : Submodule 𝕜 H) : IsEmpty (Lp 𝕜 p μ ≃L[𝕜] S) := by
  refine ⟨fun U ↦ ?_⟩
  let T : Lp 𝕜 p μ →L[𝕜] H := S.subtypeL.comp (U : Lp 𝕜 p μ →L[𝕜] S)
  have hUinv : 0 < ‖(U.symm : S →L[𝕜] Lp 𝕜 p μ)‖ + 1 := by positivity
  have hlow (f : Lp 𝕜 p μ) : (‖(U.symm : S →L[𝕜] Lp 𝕜 p μ)‖ + 1)⁻¹ * ‖f‖ ≤ ‖T f‖ := by
    rw [inv_mul_le_iff₀ hUinv]
    have h1 : ‖f‖ ≤ ‖(U.symm : S →L[𝕜] Lp 𝕜 p μ)‖ * ‖U f‖ := by
      simpa using (U.symm : S →L[𝕜] Lp 𝕜 p μ).le_opNorm (U f)
    have h2 : ‖U f‖ = ‖T f‖ := rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact not_exists_clm_lower_bound_innerProductSpace_of_Lp (𝕜' := 𝕜') hμ hp_top hp2 T
    (inv_pos.2 hUinv) hlow

/-- **Non-isomorphism of `Lp 𝕜 p μ` (`p ≠ 2`) with any closed subspace of an inner product
(in particular, Hilbert) space.** -/
theorem not_exists_closed_submodule_continuousLinearEquiv_hilbert_of_Lp
    {α 𝕜 H : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [IsAtomless μ] (hμ : μ ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2) :
    ¬ ∃ S : Submodule 𝕜 H, IsClosed (S : Set H) ∧ Nonempty (Lp 𝕜 p μ ≃L[𝕜] S) := by
  rintro ⟨S, _, ⟨U⟩⟩
  exact (isEmpty_continuousLinearEquiv_submodule_innerProductSpace_of_Lp (𝕜' := 𝕜) hμ hp_top hp2
    S).false U

/-- **Non-isomorphism of `Lp 𝕜 p μ` (`p ≠ 2`) with any inner product space.** -/
theorem isEmpty_continuousLinearEquiv_innerProductSpace_of_Lp
    {α 𝕜 H : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [IsAtomless μ] (hμ : μ ≠ 0) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp2 : p ≠ 2) : IsEmpty (Lp 𝕜 p μ ≃L[𝕜] H) := by
  refine ⟨fun U ↦ ?_⟩
  have hUinv : 0 < ‖(U.symm : H →L[𝕜] Lp 𝕜 p μ)‖ + 1 := by positivity
  have hlow (f : Lp 𝕜 p μ) :
      (‖(U.symm : H →L[𝕜] Lp 𝕜 p μ)‖ + 1)⁻¹ * ‖f‖ ≤ ‖(U : Lp 𝕜 p μ →L[𝕜] H) f‖ := by
    rw [inv_mul_le_iff₀ hUinv]
    have h1 : ‖f‖ ≤ ‖(U.symm : H →L[𝕜] Lp 𝕜 p μ)‖ * ‖U f‖ := by
      simpa using (U.symm : H →L[𝕜] Lp 𝕜 p μ).le_opNorm (U f)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  exact not_exists_clm_lower_bound_innerProductSpace_of_Lp (𝕜' := 𝕜) hμ hp_top hp2
    (U : Lp 𝕜 p μ →L[𝕜] H) (inv_pos.2 hUinv) hlow

/-- On `unitInterval`, `Lp 𝕜 p (volume : Measure unitInterval)` (`1 ≤ p < ∞`, `p ≠ 2`) admits no
lower-bounded continuous linear map into any inner product space. -/
theorem unitInterval.not_exists_clm_lower_bound_innerProductSpace
    {𝕜 𝕜₀ 𝕜' H : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] [NontriviallyNormedField 𝕜₀]
    [NormedSpace 𝕜₀ (Lp 𝕜 p (volume : Measure I))] [NormedAddCommGroup H] [RCLike 𝕜']
    [InnerProductSpace 𝕜' H] [NormedSpace 𝕜₀ H] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (T : Lp 𝕜 p (volume : Measure I) →L[𝕜₀] H) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ f, c * ‖f‖ ≤ ‖T f‖) : False := by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  exact not_exists_clm_lower_bound_innerProductSpace_of_Lp (𝕜' := 𝕜')
    unitInterval.volume_unitInterval_ne_zero hp_top hp2 T hc hlow

/-- On `unitInterval`, `Lp 𝕜 p (volume : Measure unitInterval)` (`1 ≤ p < ∞`, `p ≠ 2`) is not
isomorphic to any subspace of any inner product space. -/
theorem unitInterval.isEmpty_continuousLinearEquiv_submodule_innerProductSpace
    {𝕜 𝕜' H : Type*} [RCLike 𝕜] [RCLike 𝕜'] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [InnerProductSpace 𝕜' H] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp2 : p ≠ 2)
    (S : Submodule 𝕜 H) :
    IsEmpty (Lp 𝕜 p (volume : Measure I) ≃L[𝕜] S) := by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  exact isEmpty_continuousLinearEquiv_submodule_innerProductSpace_of_Lp (𝕜' := 𝕜')
    unitInterval.volume_unitInterval_ne_zero hp_top hp2 S

end LpHilbertObstructions

end Obstructions

section Witnesses

/-- Negative sharpness witness: `Lp ℝ 1 (volume : Measure unitInterval)` does not have Rademacher
type `2` for any constant `C`. -/
theorem not_hasType_Lp_one_two_unitInterval (C : ℝ≥0) :
    ¬ HasType (Lp ℝ 1 (volume : Measure I)) 2 C := fun h ↦ by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  have hle : (2 : ℝ≥0∞) ≤ min (1 : ℝ≥0∞) 2 :=
    le_min_two_of_hasType_Lp_of_isAtomless unitInterval.volume_unitInterval_ne_zero
      ENNReal.one_ne_top h
  norm_num at hle

/-- Negative sharpness witness: `Lp ℝ p (volume : Measure unitInterval)` (`2 < p < ∞`) does not
have Rademacher cotype `2` for any constant `C`. -/
theorem not_hasCotype_Lp_two_unitInterval_of_two_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : 2 < p)
    (hp_top : p ≠ ∞) (C : ℝ≥0) : ¬ HasCotype (Lp ℝ p (volume : Measure I)) 2 C := fun h ↦ by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  have hle : max p 2 ≤ 2 :=
    max_two_le_of_hasCotype_Lp_of_isAtomless unitInterval.volume_unitInterval_ne_zero hp_top h
  exact not_lt_of_ge (le_trans (le_max_left p 2) hle) hp₂

/-- Concrete non-isomorphism witnesses: `L^1([0, 1])` and `L^p([0, 1])` (`2 < p < ∞`) are not
isomorphic to `ℓ^2(ℕ, ℝ)`. -/
theorem isEmpty_Lp_one_and_gt_two_equiv_lp_two_unitInterval {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : 2 < p)
    (hp_top : p ≠ ∞) :
    IsEmpty (Lp ℝ 1 (volume : Measure I) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsEmpty (Lp ℝ p (volume : Measure I) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : IsAtomless (volume : Measure I) := unitInterval.isAtomless_volume_unitInterval
  exact ⟨isEmpty_continuousLinearEquiv_innerProductSpace_of_Lp
      unitInterval.volume_unitInterval_ne_zero ENNReal.one_ne_top (by norm_num),
    isEmpty_continuousLinearEquiv_innerProductSpace_of_Lp unitInterval.volume_unitInterval_ne_zero
      hp_top hp₂.ne'⟩

end Witnesses

end MeasureTheory

end
