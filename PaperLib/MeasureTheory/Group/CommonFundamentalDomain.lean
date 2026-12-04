/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Gabor.LiuWang
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Common Fundamental Domains of Equal-Covolume Lattices

Proves under standard Lean axioms Theorem 1.1 of D. Han and Y. Wang, *Lattice tiling and the
Weyl-Heisenberg frames*, Geom. Funct. Anal. 11 (2001), 742–758: full-rank `ℤ`-lattices `L₁, L₂` in a
finite-dimensional real inner product Borel space `E` admit a common Borel additive fundamental
domain iff `ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume`, via countable
cut-and-translate reassembly, asymptotic cube density, and `Nat.rec` greedy exhaustion.

## Main declarations
* `MeasureTheory.covolume_eq_of_common_isAddFundamentalDomain`,
  `MeasureTheory.IsAddFundamentalDomain.iUnion_vadd_of_ae_partition`,
  `MeasureTheory.isTilingPair_coe_iff_isAddFundamentalDomain`.
* `MeasureTheory.euclideanClosedCube`, `MeasureTheory.tendsto_volume_inter_euclideanClosedCube_div`,
  `MeasureTheory.volume_inter_eq_of_common_vadd_invariant_of_covolume_eq`.
* `MeasureTheory.exists_common_isAddFundamentalDomain_iff_covolume_eq`,
  `MeasureTheory.exists_common_isTilingPair_iff_covolume_eq`,
  `MeasureTheory.euclideanMatrixLattice`,
  `MeasureTheory.exists_common_isAddFundamentalDomain_euclideanMatrixLattice_iff`,
  `MeasureTheory.commonFundamentalDomain_diag_sqrt_two_witness`,
  `MeasureTheory.not_exists_common_isAddFundamentalDomain_two_smul_zLattice`.
-/

@[expose] public section
noncomputable section

open Filter Function Module Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Covolume Necessity, Cut-and-Translate Stability, and `IsTilingPair` Bridge -/

section CovolumeNecessity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measure_fundamentalDomain_eq_ofReal_covolume {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] {Ω : Set E} (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    (hΩ : IsAddFundamentalDomain L Ω μ) : μ Ω = ENNReal.ofReal (ZLattice.covolume L μ) := by
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  let b := Module.Free.chooseBasis ℤ L
  have hfin := (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top (μ := μ)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hΩ, measureReal_def,
    ENNReal.ofReal_toReal (hΩ.measure_eq (ZLattice.isAddFundamentalDomain b μ) ▸ hfin.ne)]

/-- Full `ℤ`-lattices sharing an additive fundamental domain under `μ` have equal covolume. -/
theorem covolume_eq_of_common_isAddFundamentalDomain {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] {Q : Set E}
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] (h₁ : IsAddFundamentalDomain L₁ Q μ)
    (h₂ : IsAddFundamentalDomain L₂ Q μ) : ZLattice.covolume L₁ μ = ZLattice.covolume L₂ μ := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L₁ μ h₁,
    ZLattice.covolume_eq_measure_fundamentalDomain L₂ μ h₂]

/-- A Borel `L`-invariant set meets every additive fundamental domain of `L` in equal measure. -/
theorem volume_inter_eq_of_vadd_invariant {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω₁ Ω₂ S : Set E} (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    (hΩ₁ : IsAddFundamentalDomain L Ω₁ μ) (hΩ₂ : IsAddFundamentalDomain L Ω₂ μ)
    (hS : MeasurableSet S) (hinv : ∀ l : L, (l : E) +ᵥ S = S) : μ (S ∩ Ω₁) = μ (S ∩ Ω₂) := by
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  let ν : Measure E := μ.restrict S
  have hν_inv : VAddInvariantMeasure L E ν := ⟨fun l t ht ↦ by
    dsimp [ν]
    rw [Measure.restrict_apply (ht.preimage (measurable_const_vadd l)), Measure.restrict_apply ht,
      show ((l +ᵥ ·) ⁻¹' t) ∩ S = (l +ᵥ ·) ⁻¹' (t ∩ S) by
        ext x; refine and_congr_right fun _ ↦ ?_; change x ∈ S ↔ (l : E) +ᵥ x ∈ S
        conv_rhs => rw [← hinv l]
        exact Set.vadd_mem_vadd_set_iff.symm, measure_preimage_vadd]⟩
  have heq : ν Ω₁ = ν Ω₂ := (hΩ₁.mono Measure.restrict_le_self.absolutelyContinuous).measure_eq
    (hΩ₂.mono Measure.restrict_le_self.absolutelyContinuous)
  simpa only [ν, Measure.restrict_apply₀' hS.nullMeasurableSet, Set.inter_comm] using heq
end CovolumeNecessity

/-- **Countable cut-and-translate stability** of additive fundamental domains. -/
theorem IsAddFundamentalDomain.iUnion_vadd_of_ae_partition {G α : Type*} [AddGroup G] [Countable G]
    [MeasurableSpace α] [AddAction G α] [MeasurableConstVAdd G α] {μ : Measure α}
    [VAddInvariantMeasure G α μ] {F : Set α} (hF : IsAddFundamentalDomain G F μ) {P : ℕ → Set α}
    (hP_meas : ∀ n, NullMeasurableSet (P n) μ) (hP_sub : ∀ n, P n ⊆ F)
    (hP_disj : Pairwise (AEDisjoint μ on P)) (hP_cov : μ (F \ ⋃ n, P n) = 0) (g : ℕ → G) :
    IsAddFundamentalDomain G (⋃ n, g n +ᵥ P n) μ := by
  refine ⟨.iUnion fun n ↦ Set.preimage_vadd_neg (g n) (P n) ▸
      (hP_meas n).preimage (measurePreserving_vadd (-g n) μ).quasiMeasurePreserving, ?_, ?_⟩
  · have hbad : μ (⋃ h : G, h +ᵥ (F \ ⋃ n, P n)) = 0 :=
      measure_iUnion_null fun h ↦ by rw [measure_vadd]; exact hP_cov
    filter_upwards [hF.ae_covers, compl_mem_ae_iff.mpr hbad] with x ⟨h₀, hh₀⟩ hxbad
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (by
      by_contra hnot
      exact hxbad (Set.mem_iUnion.mpr ⟨-h₀, h₀ +ᵥ x, ⟨hh₀, hnot⟩, neg_vadd_vadd _ _⟩))
    exact ⟨g n + h₀, Set.mem_iUnion.mpr ⟨n, by rw [add_vadd]; exact Set.vadd_mem_vadd_set hn⟩⟩
  · intro k₁ k₂ hne; change AEDisjoint μ (k₁ +ᵥ ⋃ n, g n +ᵥ P n) (k₂ +ᵥ ⋃ m, g m +ᵥ P m)
    rw [Set.vadd_set_iUnion, Set.vadd_set_iUnion, AEDisjoint.iUnion_left_iff]; intro n
    rw [AEDisjoint.iUnion_right_iff]; intro m; rw [← add_vadd, ← add_vadd]
    by_cases heq : k₁ + g n = k₂ + g m
    · have hnm : n ≠ m := fun h ↦ hne (add_right_cancel (congrArg g h ▸ heq))
      simpa only [Set.preimage_vadd_neg, neg_neg, heq] using (hP_disj hnm).preimage
        (measurePreserving_vadd (-(k₁ + g n)) μ).quasiMeasurePreserving
    · exact (hF.aedisjoint heq).mono (Set.vadd_set_mono (hP_sub n)) (Set.vadd_set_mono (hP_sub m))

section TilingBridge
variable {d : ℕ}

/-- A translational tiling pair `(Ω, G)` for an additive subgroup `G` makes `Ω` fundamental. -/
theorem IsTilingPair.isAddFundamentalDomain {G : AddSubgroup (EuclideanSpace ℝ (Fin d))}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (h : IsTilingPair Ω (G : Set (EuclideanSpace ℝ (Fin d)))) :
    IsAddFundamentalDomain G Ω volume := by
  refine ⟨h.measurableSet.nullMeasurableSet, ?_, fun g₁ g₂ hne ↦
    h.measure_inter_eq_zero g₁.2 g₂.2 (Subtype.coe_ne_coe.mpr hne)⟩
  filter_upwards [compl_mem_ae_iff.mpr h.measure_diff_iUnion_eq_zero] with x hx
  have hmem : x ∈ ⋃ t ∈ (G : Set (EuclideanSpace ℝ (Fin d))), t +ᵥ Ω := by
    by_contra hnot; exact hx ⟨Set.mem_univ x, hnot⟩
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨⟨-t, G.neg_mem ht⟩, Set.mem_vadd_set_iff_neg_vadd_mem.mp hxt⟩

/-- For a full `ℤ`-lattice `L`, `(Q, L)` is a tiling pair iff `Q` is Borel and fundamental. -/
theorem isTilingPair_coe_iff_isAddFundamentalDomain {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : Set (EuclideanSpace ℝ (Fin d))} :
    IsTilingPair Q (L : Set (EuclideanSpace ℝ (Fin d))) ↔
      MeasurableSet Q ∧ IsAddFundamentalDomain L Q volume := by
  refine ⟨fun h ↦ ⟨h.measurableSet, h.isAddFundamentalDomain (G := L.toAddSubgroup)⟩,
    fun ⟨hmeas, hfund⟩ ↦ ?_⟩
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hvol := measure_fundamentalDomain_eq_ofReal_covolume volume hfund
  exact isTilingPair_of_isAddFundamentalDomain (G := L.toAddSubgroup) hmeas
    (hvol ▸ ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos L volume))
    (hvol ▸ ENNReal.ofReal_lt_top) hfund

/-- If `(Q, L)` is a tiling pair for a full `ℤ`-lattice `L`, its covolume is `(volume Q).toReal`. -/
theorem IsTilingPair.covolume_eq_volume_toReal {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    [DiscreteTopology L] [IsZLattice ℝ L] {Q : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsTilingPair Q (L : Set (EuclideanSpace ℝ (Fin d)))) :
    ZLattice.covolume L volume = (volume Q).toReal := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (isTilingPair_coe_iff_isAddFundamentalDomain.mp h).2, measureReal_def]
end TilingBridge

/-! ### 2. Asymptotic Cube Density of Lattice-Invariant Borel Sets -/

section AsymptoticCubeDensity

/-- The centered closed cube `[-R, R]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanClosedCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-R) R}

lemma euclideanClosedCube_def (d : ℕ) (R : ℝ) :
    euclideanClosedCube d R = {x | ∀ i : Fin d, x i ∈ Set.Icc (-R) R} := rfl

@[simp, grind =] lemma mem_euclideanClosedCube_iff {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanClosedCube d R ↔ ∀ i : Fin d, x i ∈ Set.Icc (-R) R := Iff.rfl

private lemma isCompact_euclideanClosedCube (d : ℕ) (R : ℝ) :
    IsCompact (euclideanClosedCube d R) := by
  rw [show euclideanClosedCube d R = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) by
    ext; simp only [mem_euclideanClosedCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The closed cube `[-R, R]^d` in `EuclideanSpace ℝ (Fin d)` is Borel measurable. -/
theorem measurableSet_euclideanClosedCube (d : ℕ) (R : ℝ) :
    MeasurableSet (euclideanClosedCube d R) :=
  (isCompact_euclideanClosedCube d R).isClosed.measurableSet

/-- For `0 ≤ R`, `euclideanClosedCube d R` has Lebesgue measure `ENNReal.ofReal ((2 * R) ^ d)`. -/
theorem volume_euclideanClosedCube {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (euclideanClosedCube d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [show euclideanClosedCube d R = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) by
    ext; simp only [mem_euclideanClosedCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc,
    sub_neg_eq_add, ← two_mul, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]

private lemma tendsto_one_add_div_pow_mul (a c V : ℝ) (d : ℕ) :
    Tendsto (fun R : ℝ ↦ c * ((1 + a / R) ^ d / V)) atTop (𝓝 (c / V)) := by
  have h1 : Tendsto (fun R : ℝ ↦ (1 + a / R) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_id)).pow d
  simpa [div_eq_mul_inv] using (h1.div_const V).const_mul c

private lemma one_add_div_pow_eq (c : ℝ) {R : ℝ} (hR : R ≠ 0) (d : ℕ) :
    (1 + c / R) ^ d = (2 * (R + c)) ^ d / (2 * R) ^ d := by rw [← div_pow]; congr 1; field_simp [hR]

private lemma tendsto_volume_inter_cube_zspan {d : ℕ} {ι : Type*} [Finite ι]
    (b : Basis ι ℝ (EuclideanSpace ℝ (Fin d)))
    (hV_pos : 0 < (volume (ZSpan.fundamentalDomain b)).toReal)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hinv : ∀ l : Submodule.span ℤ (Set.range b), (l : EuclideanSpace ℝ (Fin d)) +ᵥ S = S) :
    Tendsto (fun R : ℝ ↦ (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d) atTop
      (𝓝 ((volume (S ∩ ZSpan.fundamentalDomain b)).toReal /
        (volume (ZSpan.fundamentalDomain b)).toReal)) := by
  cases nonempty_fintype ι; let E := EuclideanSpace ℝ (Fin d)
  let L₀ := Submodule.span ℤ (Set.range b); let F : Set E := ZSpan.fundamentalDomain b
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have hF_fin : volume F < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp
    (ZSpan.fundamentalDomain_isBounded b)
  let D : ℝ := max C 0 + 1; have hD_pos : 0 < D := by positivity
  have hF_coord : ∀ y ∈ F, ∀ i : Fin d, |y i| ≤ D := fun y hy i ↦ by
    have hci : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    linarith [show ‖y‖ ≤ C by simpa using hC hy, le_max_left C 0]
  have hF_cover : ∀ x : E, ∃ l : L₀, x ∈ (l : E) +ᵥ F := fun x ↦ by
    obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
    exact ⟨-v, (v : E) + x, hv, by change -(v : E) + ((v : E) + x) = x; abel⟩
  have hF_disj : Pairwise (Disjoint on fun l : L₀ ↦ (l : E) +ᵥ F) := fun l₁ l₂ hne ↦
    Set.disjoint_left.mpr fun x ⟨y₁, hy₁, hy₁x⟩ ⟨y₂, hy₂, hy₂x⟩ ↦ hne <| by
      have hv : ∀ {l : L₀} {y : E}, (l : E) +ᵥ y = x → y ∈ F → (-l) +ᵥ x ∈ F := fun {l y} hyx hy ↦
        by change -(l : E) + x ∈ F; rw [← hyx]; simpa [vadd_eq_add] using hy
      exact neg_injective ((ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).unique
        (hv hy₁x hy₁) (hv hy₂x hy₂))
  let hT_fin : ∀ r : ℝ, {l : L₀ | (l : E) ∈ euclideanClosedCube d r}.Finite := fun r ↦
    ((ZSpan.setFinite_inter b (isCompact_euclideanClosedCube d r).isBounded).preimage
      Subtype.val_injective.injOn).subset fun l hl ↦ ⟨hl, l.2⟩
  have h_piece : ∀ (W : Set E), MeasurableSet W → (∀ l : L₀, (l : E) +ᵥ W = W) →
      ∀ T : Finset L₀, volume (⋃ l ∈ T, W ∩ ((l : E) +ᵥ F)) = T.card * volume (W ∩ F) := by
    intro W hW hWinv T
    rw [measure_biUnion_finset
      (fun l₁ _ l₂ _ hne ↦ (hF_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun l _ ↦ hW.inter (hF_meas.const_vadd (l : E)))]
    have ht : ∀ l : L₀, volume (W ∩ ((l : E) +ᵥ F)) = volume (W ∩ F) := fun l ↦ by
      rw [show W ∩ ((l : E) +ᵥ F) = (l : E) +ᵥ (W ∩ F) by
        conv_lhs => rw [← hWinv l, ← Set.vadd_set_inter], measure_vadd]
    simp_rw [ht, Finset.sum_const, nsmul_eq_mul]
  have h_in : ∀ {r : ℝ}, 0 ≤ r + D → ∀ (W : Set E), MeasurableSet W → (∀ l : L₀, (l : E) +ᵥ W = W) →
      ((hT_fin r).toFinset.card : ℝ) * (volume (W ∩ F)).toReal ≤
        (volume (W ∩ euclideanClosedCube d (r + D))).toReal := fun {r} hr W hW hWinv ↦ by
    have hsub : (⋃ l ∈ (hT_fin r).toFinset, W ∩ ((l : E) +ᵥ F)) ⊆
        W ∩ euclideanClosedCube d (r + D) := by
      rintro x hx; obtain ⟨l, hl, hxW, y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
      refine ⟨hxW, fun i ↦ ?_⟩; rw [← hxy]
      have hli := ((hT_fin r).mem_toFinset.mp hl) i; have hyi := abs_le.mp (hF_coord y hy i)
      exact ⟨by change -(r + D) ≤ (l : E) i + y i; linarith [hli.1],
        by change (l : E) i + y i ≤ r + D; linarith [hli.2]⟩
    have hv := measure_mono (μ := volume) hsub; rw [h_piece W hW hWinv] at hv
    have hc : volume (W ∩ euclideanClosedCube d (r + D)) ≠ ⊤ := (lt_of_le_of_lt
      (measure_mono Set.inter_subset_right)
      (by rw [volume_euclideanClosedCube hr]; exact ENNReal.ofReal_lt_top)).ne
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using ENNReal.toReal_mono hc hv
  have h_out : ∀ (r : ℝ) (W : Set E), MeasurableSet W → (∀ l : L₀, (l : E) +ᵥ W = W) →
      (volume (W ∩ euclideanClosedCube d (r - D))).toReal ≤
        ((hT_fin r).toFinset.card : ℝ) * (volume (W ∩ F)).toReal := fun r W hW hWinv ↦ by
    have hv : volume (W ∩ euclideanClosedCube d (r - D)) ≤
        volume (⋃ l ∈ (hT_fin r).toFinset, W ∩ ((l : E) +ᵥ F)) :=
      measure_mono fun x ⟨hxW, hxR⟩ ↦ by
        obtain ⟨l, y, hy, hyx⟩ := hF_cover x
        refine Set.mem_iUnion₂.mpr ⟨l, (hT_fin r).mem_toFinset.mpr fun i ↦ ?_, hxW, y, hy, hyx⟩
        obtain ⟨h₁, h₂⟩ := hxR i; rw [← hyx] at h₁ h₂
        change -(r - D) ≤ (l : E) i + y i at h₁; change (l : E) i + y i ≤ r - D at h₂
        have hyi := abs_le.mp (hF_coord y hy i); exact ⟨by linarith, by linarith⟩
    rw [h_piece W hW hWinv] at hv
    have hWF_fin : volume (W ∩ F) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hF_fin
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hWF_fin.ne) hv
  let vS : ℝ := (volume (S ∩ F)).toReal; let V : ℝ := (volume F).toReal
  have hbd : ∀ᶠ R : ℝ in atTop,
      vS * ((1 - 2 * D / R) ^ d / V) ≤ (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d ∧
      (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d ≤
        vS * ((1 + 2 * D / R) ^ d / V) := (eventually_gt_atTop (2 * D)).mono fun R hRM ↦ by
    have hR_pos : 0 < R := by linarith
    have h2R : 0 < (2 * R) ^ d := by positivity
    refine ⟨?_, ?_⟩
    · have hcard : (2 * (R - 2 * D)) ^ d ≤ ((hT_fin (R - D)).toFinset.card : ℝ) * V := by
        have h := h_out (R - D) Set.univ .univ fun _ ↦ Set.vadd_set_univ
        rwa [Set.univ_inter, Set.univ_inter, show R - D - D = R - 2 * D by ring,
          volume_euclideanClosedCube (by linarith), ENNReal.toReal_ofReal (by positivity)] at h
      have hS_low : ((hT_fin (R - D)).toFinset.card : ℝ) * vS ≤
          (volume (S ∩ euclideanClosedCube d R)).toReal := by
        simpa [sub_add_cancel, vS] using h_in (r := R - D) (by linarith) S hS hinv
      have hrat : (1 - 2 * D / R) ^ d / V ≤ ((hT_fin (R - D)).toFinset.card : ℝ) / (2 * R) ^ d := by
        rw [show 1 - 2 * D / R = 1 + -(2 * D) / R by ring,
          one_add_div_pow_eq (-(2 * D)) hR_pos.ne' d, ← sub_eq_add_neg, div_div,
          div_le_iff₀ (mul_pos h2R hV_pos)]
        exact hcard.trans_eq (by dsimp [V, F]; field_simp [h2R.ne'])
      calc vS * ((1 - 2 * D / R) ^ d / V)
          ≤ vS * (((hT_fin (R - D)).toFinset.card : ℝ) / (2 * R) ^ d) :=
            mul_le_mul_of_nonneg_left hrat ENNReal.toReal_nonneg
        _ = ((hT_fin (R - D)).toFinset.card : ℝ) * vS / (2 * R) ^ d := by ring
        _ ≤ (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d :=
            div_le_div_of_nonneg_right hS_low h2R.le
    · have hcard : ((hT_fin (R + D)).toFinset.card : ℝ) * V ≤ (2 * (R + 2 * D)) ^ d := by
        have h := h_in (r := R + D) (by positivity) Set.univ .univ fun _ ↦ Set.vadd_set_univ
        rwa [Set.univ_inter, Set.univ_inter, show R + D + D = R + 2 * D by ring,
          volume_euclideanClosedCube (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
      have hS_high : (volume (S ∩ euclideanClosedCube d R)).toReal ≤
          ((hT_fin (R + D)).toFinset.card : ℝ) * vS := by
        simpa [add_sub_cancel_right, vS] using h_out (R + D) S hS hinv
      have hrat : ((hT_fin (R + D)).toFinset.card : ℝ) / (2 * R) ^ d ≤ (1 + 2 * D / R) ^ d / V := by
        rw [one_add_div_pow_eq (2 * D) hR_pos.ne' d, div_div, le_div_iff₀ (mul_pos h2R hV_pos)]
        exact (by dsimp [V, F]; field_simp [h2R.ne'] :
          ((hT_fin (R + D)).toFinset.card : ℝ) / (2 * R) ^ d * ((2 * R) ^ d * V) =
            ((hT_fin (R + D)).toFinset.card : ℝ) * V).trans_le hcard
      calc (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d
          ≤ ((hT_fin (R + D)).toFinset.card : ℝ) * vS / (2 * R) ^ d :=
            div_le_div_of_nonneg_right hS_high h2R.le
        _ = vS * (((hT_fin (R + D)).toFinset.card : ℝ) / (2 * R) ^ d) := by ring
        _ ≤ vS * ((1 + 2 * D / R) ^ d / V) := mul_le_mul_of_nonneg_left hrat ENNReal.toReal_nonneg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_one_add_div_pow_mul (-(2 * D)) vS V d).congr fun R ↦ by ring)
    (tendsto_one_add_div_pow_mul (2 * D) vS V d) (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)

/-- **Asymptotic cube density of lattice-periodic Borel sets.** -/
theorem tendsto_volume_inter_euclideanClosedCube_div {d : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAddFundamentalDomain L Ω volume)
    (hS : MeasurableSet S) (hinv : ∀ l : L, (l : EuclideanSpace ℝ (Fin d)) +ᵥ S = S) :
    Tendsto (fun R : ℝ ↦ (volume (S ∩ euclideanClosedCube d R)).toReal / (2 * R) ^ d)
      atTop (𝓝 ((volume (S ∩ Ω)).toReal / ZLattice.covolume L volume)) := by
  let b₀ := Module.Free.chooseBasis ℤ L; let b := b₀.ofZLatticeBasis ℝ L
  have hF_fund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZLattice.isAddFundamentalDomain b₀ volume
  have hV : (volume (ZSpan.fundamentalDomain b)).toReal = ZLattice.covolume L volume :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF_fund).symm
  rw [volume_inter_eq_of_vadd_invariant volume hΩ hF_fund hS hinv, ← hV]
  exact tendsto_volume_inter_cube_zspan b (hV ▸ ZLattice.covolume_pos L volume) hS
    fun l ↦ hinv ⟨l.1, (SetLike.ext_iff.mp (b₀.ofZLatticeBasis_span ℝ) _).mp l.2⟩

/-- **Equal fundamental-domain mass of doubly lattice-invariant Borel sets.** -/
theorem volume_inter_eq_of_common_vadd_invariant_of_covolume_eq {d : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] {Ω₁ Ω₂ S : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume)
    (hΩ₁ : IsAddFundamentalDomain L₁ Ω₁ volume) (hΩ₂ : IsAddFundamentalDomain L₂ Ω₂ volume)
    (hS : MeasurableSet S) (hinv₁ : ∀ l : L₁, (l : EuclideanSpace ℝ (Fin d)) +ᵥ S = S)
    (hinv₂ : ∀ l : L₂, (l : EuclideanSpace ℝ (Fin d)) +ᵥ S = S) :
    volume (S ∩ Ω₁) = volume (S ∩ Ω₂) := by
  have hdiv := hcov ▸ tendsto_nhds_unique
    (tendsto_volume_inter_euclideanClosedCube_div hΩ₁ hS hinv₁)
    (tendsto_volume_inter_euclideanClosedCube_div hΩ₂ hS hinv₂)
  have hfin : ∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
      {Ω}, IsAddFundamentalDomain L Ω volume → volume (S ∩ Ω) ≠ ⊤ := fun hΩ ↦
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) <| by
      rw [measure_fundamentalDomain_eq_ofReal_covolume volume hΩ]; exact ENNReal.ofReal_lt_top).ne
  exact (ENNReal.toReal_eq_toReal_iff' (hfin hΩ₁) (hfin hΩ₂)).mp
    ((div_left_inj₀ (ZLattice.covolume_pos L₂ volume).ne').mp hdiv)
end AsymptoticCubeDensity

/-! ### 3. Sequential Greedy Matching and Common Borel Fundamental Domains -/

section GreedyCommonFundamentalDomain

private def greedyRem {E : Type*} [AddCommGroup E] {L₁ L₂ : Submodule ℤ E}
    (F₁ F₂ : Set E) (e : ℕ → L₁ × L₂) : ℕ → Set E × Set E
  | 0 => (F₁, F₂)
  | n + 1 =>
    let p := greedyRem F₁ F₂ e n; let q := (((e n).1 : E) +ᵥ p.1) ∩ (((e n).2 : E) +ᵥ p.2)
    (p.1 \ ((-((e n).1 : E)) +ᵥ q), p.2 \ ((-((e n).2 : E)) +ᵥ q))

private def greedyStep {E : Type*} [AddCommGroup E] {L₁ L₂ : Submodule ℤ E}
    (F₁ F₂ : Set E) (e : ℕ → L₁ × L₂) (n : ℕ) : Set E :=
  (((e n).1 : E) +ᵥ (greedyRem F₁ F₂ e n).1) ∩ (((e n).2 : E) +ᵥ (greedyRem F₁ F₂ e n).2)

private lemma greedyRem_swap {E : Type*} [AddCommGroup E] {L₁ L₂ : Submodule ℤ E}
    (F₁ F₂ : Set E) (e : ℕ → L₁ × L₂) :
    ∀ n, greedyRem F₂ F₁ (Prod.swap ∘ e) n = (greedyRem F₁ F₂ e n).swap
  | 0 => rfl
  | n + 1 => by
    simp only [greedyRem, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
      greedyRem_swap F₁ F₂ e n, Set.inter_comm]; rfl

private lemma greedyStep_swap {E : Type*} [AddCommGroup E] {L₁ L₂ : Submodule ℤ E}
    (F₁ F₂ : Set E) (e : ℕ → L₁ × L₂) (n : ℕ) :
    greedyStep F₂ F₁ (Prod.swap ∘ e) n = greedyStep F₁ F₂ e n := by
  simp only [greedyStep, greedyRem_swap, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    Set.inter_comm]

private lemma greedySide_props {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {L₁ L₂ : Submodule ℤ E} {F₁ F₂ : Set E} (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (e : ℕ → L₁ × L₂) :
    let E₁ := fun n ↦ (greedyRem F₁ F₂ e n).1; let Qs := greedyStep F₁ F₂ e
    let A := fun n ↦ (-((e n).1 : E)) +ᵥ Qs n
    (∀ n, MeasurableSet (E₁ n)) ∧ (∀ n, MeasurableSet (Qs n)) ∧ (∀ n, MeasurableSet (A n)) ∧
      (∀ n, A n ⊆ F₁) ∧ Pairwise (Disjoint on A) ∧
      (⋂ n, E₁ n) = F₁ \ ⋃ n, A n ∧ F₁ = (⋂ n, E₁ n) ∪ ⋃ n, A n := by
  intro E₁ Qs A
  have hp : ∀ k, MeasurableSet (greedyRem F₁ F₂ e k).1 ∧ MeasurableSet (greedyRem F₁ F₂ e k).2 :=
    fun k ↦ Nat.rec ⟨hF₁, hF₂⟩ (fun m ih ↦
      let hq := (ih.1.const_vadd ((e m).1 : E)).inter (ih.2.const_vadd ((e m).2 : E))
      ⟨ih.1.diff (hq.const_vadd _), ih.2.diff (hq.const_vadd _)⟩) k
  have hQ_meas : ∀ n, MeasurableSet (Qs n) := fun n ↦
    ((hp n).1.const_vadd _).inter ((hp n).2.const_vadd _)
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ (hQ_meas n).const_vadd _
  have hA_sub_E₁ : ∀ n, A n ⊆ E₁ n := fun n x ⟨y, hq, hyx⟩ ↦ by
    obtain ⟨z, hz, hzy⟩ := hq.1
    rw [← hyx, ← hzy]; change -((e n).1 : E) + (((e n).1 : E) + z) ∈ E₁ n; rwa [neg_add_cancel_left]
  have hE₁_anti : Antitone E₁ := antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  have hA_sub_F₁ : ∀ n, A n ⊆ F₁ := fun n ↦ (hA_sub_E₁ n).trans (hE₁_anti (Nat.zero_le n))
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun _ hxm hxn ↦
        (hE₁_anti (Nat.succ_le_of_lt hlt) (hA_sub_E₁ n hxn)).2 hxm
    · exact (hmn rfl).elim
    · exact (Set.disjoint_left.mpr fun _ hxn hxm ↦
        (hE₁_anti (Nat.succ_le_of_lt hgt) (hA_sub_E₁ m hxm)).2 hxn).symm
  have hinf : (⋂ n, E₁ n) = F₁ \ ⋃ k, A k := Set.ext fun x ↦ by
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    exact ⟨fun h ↦ ⟨h 0, fun k ↦ (h (k + 1)).2⟩,
      fun ⟨hxF, hnot⟩ n ↦ Nat.rec hxF (fun k ih ↦ ⟨ih, hnot k⟩) n⟩
  refine ⟨fun n ↦ (hp n).1, hQ_meas, hA_meas, hA_sub_F₁, hA_disj, hinf, ?_⟩
  rw [hinf, Set.sdiff_union_self, Set.union_eq_self_of_subset_right (Set.iUnion_subset hA_sub_F₁)]

private lemma exists_common_isAddFundamentalDomain_euclidean {d : ℕ}
    (L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hcov : ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume) :
    ∃ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q ∧
      IsAddFundamentalDomain L₁ Q volume ∧ IsAddFundamentalDomain L₂ Q volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let F₁ : Set E := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L₁).ofZLatticeBasis ℝ L₁)
  let F₂ : Set E := ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L₂).ofZLatticeBasis ℝ L₂)
  have hF₁_meas : MeasurableSet F₁ := ZSpan.fundamentalDomain_measurableSet _
  have hF₂_meas : MeasurableSet F₂ := ZSpan.fundamentalDomain_measurableSet _
  have hF₁_fund : IsAddFundamentalDomain L₁ F₁ volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L₁) volume
  have hF₂_fund : IsAddFundamentalDomain L₂ F₂ volume :=
    ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L₂) volume
  have hF₁_eq_F₂ : volume F₁ = volume F₂ := by
    rw [measure_fundamentalDomain_eq_ofReal_covolume volume hF₁_fund,
      measure_fundamentalDomain_eq_ofReal_covolume volume hF₂_fund, hcov]
  have hF₁_fin : volume F₁ < ⊤ := by
    rw [measure_fundamentalDomain_eq_ofReal_covolume volume hF₁_fund]; exact ENNReal.ofReal_lt_top
  obtain ⟨e, he⟩ := exists_surjective_nat (L₁ × L₂)
  let E₁ : ℕ → Set E := fun n ↦ (greedyRem F₁ F₂ e n).1
  let E₂ : ℕ → Set E := fun n ↦ (greedyRem F₁ F₂ e n).2
  let Qs : ℕ → Set E := greedyStep F₁ F₂ e
  let A : ℕ → Set E := fun n ↦ (-((e n).1 : E)) +ᵥ Qs n
  let B : ℕ → Set E := fun n ↦ (-((e n).2 : E)) +ᵥ Qs n
  obtain ⟨hE₁_meas, hQ_meas, hA_meas, hA_sub_F₁, hA_disj, hE₁_inf_eq, hF₁_part⟩ :=
    greedySide_props hF₁_meas hF₂_meas e
  obtain ⟨_, _, hB_meas, hB_sub_F₂, hB_disj, hE₂_inf_eq, hF₂_part⟩ := by
    simpa only [greedyRem_swap, greedyStep_swap, Function.comp_apply, Prod.fst_swap] using
      greedySide_props hF₂_meas hF₁_meas (Prod.swap ∘ e)
  let E₁_inf : Set E := ⋂ n, E₁ n; let E₂_inf : Set E := ⋂ n, E₂ n
  have hinf_disj : ∀ (l₁ : L₁) (l₂ : L₂), Disjoint ((l₁ : E) +ᵥ E₁_inf) ((l₂ : E) +ᵥ E₂_inf) := by
    intro l₁ l₂; obtain ⟨n, hn⟩ := he (l₁, l₂)
    refine Set.disjoint_left.mpr fun x ⟨y, hy_inf, hyx⟩ hx₂ ↦ ?_; rw [← hyx] at hx₂
    have hq : ((e n).1 : E) +ᵥ y ∈ Qs n := by
      simp only [Qs, greedyStep, hn]
      exact ⟨Set.vadd_set_mono (Set.iInter_subset E₁ n) (Set.vadd_mem_vadd_set hy_inf),
        Set.vadd_set_mono (Set.iInter_subset E₂ n) hx₂⟩
    exact (Set.iInter_subset E₁ (n + 1) hy_inf).2 ⟨((e n).1 : E) +ᵥ y, hq, neg_vadd_vadd _ y⟩
  let S : Set E := ⋃ (l₁ : L₁) (l₂ : L₂), ((l₁ : E) + (l₂ : E)) +ᵥ E₁_inf
  have hS_meas : MeasurableSet S :=
    .iUnion fun _ ↦ .iUnion fun _ ↦ (MeasurableSet.iInter hE₁_meas).const_vadd _
  have hS_inv : ∀ (v₁ : L₁) (v₂ : L₂), ((v₁ : E) + (v₂ : E)) +ᵥ S = S := fun v₁ v₂ ↦ by
    ext x; simp only [S, Set.vadd_set_iUnion, ← add_vadd, Set.mem_iUnion]
    exact ⟨fun ⟨l₁, l₂, hx⟩ ↦ ⟨v₁ + l₁, v₂ + l₂, by
        rwa [show ((v₁ + l₁ : L₁) : E) + ((v₂ + l₂ : L₂) : E) =
          ((v₁ : E) + (v₂ : E)) + ((l₁ : E) + (l₂ : E)) by push_cast; abel]⟩,
      fun ⟨l₁, l₂, hx⟩ ↦ ⟨-v₁ + l₁, -v₂ + l₂, by
        rwa [show ((v₁ : E) + (v₂ : E)) + (((-v₁ + l₁ : L₁) : E) + ((-v₂ + l₂ : L₂) : E)) =
          (l₁ : E) + (l₂ : E) by push_cast; abel]⟩⟩
  have hS_disj_E₂ : Disjoint S E₂_inf :=
    Set.disjoint_iUnion_left.mpr fun l₁ ↦ Set.disjoint_iUnion_left.mpr fun l₂ ↦
      Set.disjoint_left.mpr fun x ⟨y, hy₁, hyx⟩ hx₂ ↦ by
        rw [← hyx] at hx₂
        exact Set.disjoint_left.mp (hinf_disj l₁ (-l₂)) (Set.vadd_mem_vadd_set hy₁)
          ⟨((l₁ : E) + (l₂ : E)) +ᵥ y, hx₂,
            by change -(l₂ : E) + (((l₁ : E) + (l₂ : E)) + y) = (l₁ : E) + y; abel⟩
  have hSB_eq_SA : ∀ n, volume (S ∩ B n) = volume (S ∩ A n) := fun n ↦ by
    let d_n : E := ((e n).1 : E) + -((e n).2 : E)
    have hSn : d_n +ᵥ S = S := by simpa [d_n] using hS_inv (e n).1 (-(e n).2)
    rw [show B n = d_n +ᵥ A n by simp only [B, A, d_n, vadd_vadd]; congr 1; abel,
      show S ∩ (d_n +ᵥ A n) = d_n +ᵥ (S ∩ A n) by
        conv_lhs => rw [← hSn, ← Set.vadd_set_inter], measure_vadd]
  have hSF₁ : volume (S ∩ F₁) = volume E₁_inf + ∑' n, volume (S ∩ A n) := by
    have hsub : E₁_inf ⊆ S := fun x hx ↦ Set.mem_iUnion₂.mpr ⟨0, 0, by simpa using hx⟩
    have hd : Disjoint E₁_inf (⋃ n, S ∩ A n) := (show E₁_inf = F₁ \ ⋃ n, A n from hE₁_inf_eq) ▸
      Set.disjoint_sdiff_left.mono_right (Set.iUnion_mono fun _ ↦ Set.inter_subset_right)
    rw [show S ∩ F₁ = E₁_inf ∪ ⋃ n, S ∩ A n by
        rw [hF₁_part, Set.inter_union_distrib_left, Set.inter_eq_right.mpr hsub, Set.inter_iUnion],
      measure_union hd (.iUnion fun n ↦ hS_meas.inter (hA_meas n)),
      measure_iUnion (fun _ _ h ↦ (hA_disj h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun n ↦ hS_meas.inter (hA_meas n))]
  have hSF₂ : volume (S ∩ F₂) = ∑' n, volume (S ∩ A n) := by
    rw [show S ∩ F₂ = ⋃ n, S ∩ B n by
        rw [hF₂_part, Set.inter_union_distrib_left, hS_disj_E₂.inter_eq, Set.empty_union,
          Set.inter_iUnion],
      measure_iUnion (fun _ _ h ↦ (hB_disj h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun n ↦ hS_meas.inter (hB_meas n)), tsum_congr hSB_eq_SA]
  have hSF_eq := volume_inter_eq_of_common_vadd_invariant_of_covolume_eq hcov hF₁_fund hF₂_fund
    hS_meas (fun g ↦ by simpa using hS_inv g 0) (fun g ↦ by simpa using hS_inv 0 g)
  have hsum_ne : (∑' n, volume (S ∩ A n)) ≠ ⊤ := by
    rw [← hSF₂, ← hSF_eq]; exact (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hF₁_fin).ne
  have hE₁_null : volume E₁_inf = 0 :=
    (ENNReal.add_left_inj hsum_ne).mp (by rw [zero_add, ← hSF₁, hSF_eq, hSF₂])
  have hE₂_null : volume E₂_inf = 0 := by
    have hd₁ : Disjoint E₁_inf (⋃ n, A n) :=
      (show E₁_inf = F₁ \ ⋃ n, A n from hE₁_inf_eq) ▸ Set.disjoint_sdiff_left
    have hd₂ : Disjoint E₂_inf (⋃ n, B n) :=
      (show E₂_inf = F₂ \ ⋃ n, B n from hE₂_inf_eq) ▸ Set.disjoint_sdiff_left
    have hBA_vol : ∀ n, volume (B n) = volume (A n) := fun n ↦ by dsimp [B, A]; simp [measure_vadd]
    have hF₂_sum : volume F₂ = volume E₂_inf + volume F₁ := by
      rw [hF₂_part, measure_union hd₂ (.iUnion hB_meas), measure_iUnion hB_disj hB_meas,
        tsum_congr hBA_vol, hF₁_part, measure_union hd₁ (.iUnion hA_meas), hE₁_null, zero_add,
        measure_iUnion hA_disj hA_meas]
    exact (ENNReal.add_left_inj hF₁_fin.ne).mp (by rw [zero_add, ← hF₂_sum, hF₁_eq_F₂])
  have : MeasurableVAdd L₁ E := inferInstanceAs (MeasurableVAdd L₁.toAddSubgroup E)
  have : VAddInvariantMeasure L₁ E volume :=
    inferInstanceAs (VAddInvariantMeasure L₁.toAddSubgroup E volume)
  have : MeasurableVAdd L₂ E := inferInstanceAs (MeasurableVAdd L₂.toAddSubgroup E)
  have : VAddInvariantMeasure L₂ E volume :=
    inferInstanceAs (VAddInvariantMeasure L₂.toAddSubgroup E volume)
  refine ⟨⋃ n, Qs n, .iUnion hQ_meas, ?_, ?_⟩
  · rw [show (⋃ n, Qs n) = ⋃ n, ((e n).1 : L₁) +ᵥ A n from
      Set.iUnion_congr fun n ↦ (vadd_neg_vadd ((e n).1 : E) (Qs n)).symm]
    exact hF₁_fund.iUnion_vadd_of_ae_partition (fun n ↦ (hA_meas n).nullMeasurableSet) hA_sub_F₁
      (hA_disj.mono fun _ _ hd ↦ hd.aedisjoint)
      (by rwa [← show E₁_inf = F₁ \ ⋃ n, A n from hE₁_inf_eq]) (fun n ↦ (e n).1)
  · rw [show (⋃ n, Qs n) = ⋃ n, ((e n).2 : L₂) +ᵥ B n from
      Set.iUnion_congr fun n ↦ (vadd_neg_vadd ((e n).2 : E) (Qs n)).symm]
    exact hF₂_fund.iUnion_vadd_of_ae_partition (fun n ↦ (hB_meas n).nullMeasurableSet) hB_sub_F₂
      (hB_disj.mono fun _ _ hd ↦ hd.aedisjoint)
      (by rwa [← show E₂_inf = F₂ \ ⋃ n, B n from hE₂_inf_eq]) (fun n ↦ (e n).2)

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L₁ L₂ : Submodule ℤ E)
  [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]

/-- **Existence of a common Borel fundamental domain for equal-covolume lattices (Han–Wang).** -/
theorem exists_common_isAddFundamentalDomain_of_covolume_eq
    (hcov : ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume) :
    ∃ Q : Set E, MeasurableSet Q ∧
      IsAddFundamentalDomain L₁ Q volume ∧ IsAddFundamentalDomain L₂ Q volume := by
  let o := stdOrthonormalBasis ℝ E
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E := o.repr.symm.toContinuousLinearEquiv
  have hf : MeasurePreserving f volume volume := o.measurePreserving_repr_symm
  have hcov' : ZLattice.covolume (ZLattice.comap ℝ L₁ f.toLinearMap) volume =
      ZLattice.covolume (ZLattice.comap ℝ L₂ f.toLinearMap) volume := by
    rw [ZLattice.covolume_comap L₁ volume volume hf, ZLattice.covolume_comap L₂ volume volume hf,
      hcov]
  obtain ⟨Q', hQ'_meas, hQ'₁, hQ'₂⟩ := exists_common_isAddFundamentalDomain_euclidean _ _ hcov'
  have hsc : ∀ (L : Submodule ℤ E) (g : ZLattice.comap ℝ L f.toLinearMap) (x : E),
      f.symm ((ZLattice.comap_equiv ℝ L f.toLinearEquiv).symm g +ᵥ x) = g +ᵥ f.symm x := by
    intro L g x; let l : L := (ZLattice.comap_equiv ℝ L f.toLinearEquiv).symm g
    have hl : f.symm (l : E) = (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      congrArg Subtype.val ((ZLattice.comap_equiv ℝ L f.toLinearEquiv).apply_symm_apply g)
    change f.symm ((l : E) + x) = (g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) + f.symm x
    rw [map_add, hl]
  exact ⟨f.symm ⁻¹' Q', hQ'_meas.preimage f.symm.continuous.measurable,
    hQ'₁.preimage_of_equiv o.measurePreserving_repr.quasiMeasurePreserving
      (ZLattice.comap_equiv ℝ L₁ f.toLinearEquiv).symm.bijective (hsc L₁),
    hQ'₂.preimage_of_equiv o.measurePreserving_repr.quasiMeasurePreserving
      (ZLattice.comap_equiv ℝ L₂ f.toLinearEquiv).symm.bijective (hsc L₂)⟩

/-- **Han–Wang common fundamental domain theorem.** -/
theorem exists_common_isAddFundamentalDomain_iff_covolume_eq :
    (∃ Q : Set E, MeasurableSet Q ∧
      IsAddFundamentalDomain L₁ Q volume ∧ IsAddFundamentalDomain L₂ Q volume) ↔
      ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume :=
  ⟨fun ⟨_, _, h₁, h₂⟩ ↦ covolume_eq_of_common_isAddFundamentalDomain volume h₁ h₂,
    exists_common_isAddFundamentalDomain_of_covolume_eq L₁ L₂⟩
end InnerProductSpace

/-- **Common translational tiling characterization** for full `ℤ`-lattices in `ℝ^d`. -/
theorem exists_common_isTilingPair_iff_covolume_eq {d : ℕ}
    (L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    (∃ Q : Set (EuclideanSpace ℝ (Fin d)),
      IsTilingPair Q (L₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsTilingPair Q (L₂ : Set (EuclideanSpace ℝ (Fin d)))) ↔
      ZLattice.covolume L₁ volume = ZLattice.covolume L₂ volume := by
  rw [← exists_common_isAddFundamentalDomain_iff_covolume_eq L₁ L₂]; refine exists_congr fun Q ↦ ?_
  rw [isTilingPair_coe_iff_isAddFundamentalDomain, isTilingPair_coe_iff_isAddFundamentalDomain]
  tauto
end GreedyCommonFundamentalDomain

/-! ### 4. Invertible Matrix Lattices and Concrete Positive & Negative Witnesses -/

section MatrixLatticesAndWitnesses
variable {d : ℕ}

/-- The `ℤ`-submodule `M(ℤ^d)` in `EuclideanSpace ℝ (Fin d)` spanned by the columns of `M`. -/
def euclideanMatrixLattice (M : Matrix (Fin d) (Fin d) ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range fun i : Fin d ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1))

lemma euclideanMatrixLattice_def (M : Matrix (Fin d) (Fin d) ℝ) :
    euclideanMatrixLattice M = Submodule.span ℤ (Set.range fun i : Fin d ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single i 1)) := rfl

/-- The underlying set of `euclideanMatrixLattice 1` is `Set.range zLatticeVec` (`ℤ^d`). -/
@[simp] theorem coe_euclideanMatrixLattice_one (d : ℕ) :
    (euclideanMatrixLattice (1 : Matrix (Fin d) (Fin d) ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) = Set.range (@zLatticeVec d) := by
  rw [show euclideanMatrixLattice (1 : Matrix (Fin d) (Fin d) ℝ) =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) by
    rw [euclideanMatrixLattice_def]; congr 1; ext; simp [EuclideanSpace.basisFun_apply]]
  ext v; rw [SetLike.mem_coe, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ i ↦ ?_⟩
  · choose k hk using fun i ↦ (by simpa [EuclideanSpace.basisFun_repr] using h i :
      ∃ k : ℤ, (k : ℝ) = v i)
    exact ⟨k, by ext i; exact hk i⟩
  · subst hk; exact ⟨k i, by simp [EuclideanSpace.basisFun_repr]⟩

/-- The underlying set of `euclideanMatrixLattice M` is `M '' zLattice d`. -/
theorem coe_euclideanMatrixLattice_eq_image_zLattice (M : Matrix (Fin d) (Fin d) ℝ) :
    (euclideanMatrixLattice M : Set (EuclideanSpace ℝ (Fin d))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M '' (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [show euclideanMatrixLattice M = Submodule.map
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap.restrictScalars ℤ)
      (euclideanMatrixLattice (1 : Matrix (Fin d) (Fin d) ℝ)) by
    rw [euclideanMatrixLattice_def, euclideanMatrixLattice_def, Submodule.map_span]; congr 1
    ext; simp, Submodule.map_coe, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe,
    coe_euclideanMatrixLattice_one, zLattice_def]

private def euclideanMatrixBasis (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det ≠ 0) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map (M.toEuclideanCLE hM).toLinearEquiv

private lemma euclideanMatrixLattice_eq_span_basis {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    euclideanMatrixLattice M = Submodule.span ℤ (Set.range (euclideanMatrixBasis M hM)) := by
  rw [euclideanMatrixLattice_def]; congr 1; ext
  simp [euclideanMatrixBasis, EuclideanSpace.basisFun_apply, Matrix.toEuclideanCLM_apply]

/-- For invertible `M`, `euclideanMatrixLattice M` carries the discrete topology. -/
theorem discreteTopology_euclideanMatrixLattice {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    DiscreteTopology (euclideanMatrixLattice M) := by
  rw [euclideanMatrixLattice_eq_span_basis hM]; infer_instance

/-- For invertible `M`, `euclideanMatrixLattice M` is a full `ℤ`-lattice in `ℝ^d`. -/
theorem isZLattice_euclideanMatrixLattice {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0)
    [DiscreteTopology (euclideanMatrixLattice M)] : IsZLattice ℝ (euclideanMatrixLattice M) :=
  ⟨by rw [euclideanMatrixLattice_eq_span_basis hM]; exact ZSpan.span_top _⟩

private lemma matrixLattice_insts {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    ∃ (_ : DiscreteTopology (euclideanMatrixLattice M)), IsZLattice ℝ (euclideanMatrixLattice M) :=
  let h := discreteTopology_euclideanMatrixLattice hM; ⟨h, isZLattice_euclideanMatrixLattice hM⟩

/-- For invertible `M`, the covolume of `euclideanMatrixLattice M` equals `|M.det|`. -/
theorem covolume_euclideanMatrixLattice {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) :
    ZLattice.covolume (euclideanMatrixLattice M) volume = |M.det| := by
  let e₀ := EuclideanSpace.basisFun (Fin d) ℝ; let bM := euclideanMatrixBasis M hM
  obtain ⟨_, _⟩ := matrixLattice_insts hM
  have hfund : IsAddFundamentalDomain (euclideanMatrixLattice M) (ZSpan.fundamentalDomain bM)
      volume := euclideanMatrixLattice_eq_span_basis hM ▸ ZSpan.isAddFundamentalDomain bM volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hfund, measureReal_def,
    show ZSpan.fundamentalDomain bM =
      (M.toEuclideanCLE hM) '' ZSpan.fundamentalDomain e₀.toBasis from
        (ZSpan.map_fundamentalDomain e₀.toBasis (M.toEuclideanCLE hM).toLinearEquiv).symm,
    Measure.addHaar_image_continuousLinearEquiv, e₀.volume_fundamentalDomain, mul_one,
    Matrix.det_toEuclideanCLE, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Invertible matrices `M, N` share a common Borel fundamental domain iff `|M.det| = |N.det|`. -/
theorem exists_common_isAddFundamentalDomain_euclideanMatrixLattice_iff
    {M N : Matrix (Fin d) (Fin d) ℝ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    (∃ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q ∧
      IsAddFundamentalDomain (euclideanMatrixLattice M) Q volume ∧
      IsAddFundamentalDomain (euclideanMatrixLattice N) Q volume) ↔ |M.det| = |N.det| := by
  obtain ⟨_, _⟩ := matrixLattice_insts hM; obtain ⟨_, _⟩ := matrixLattice_insts hN
  rw [exists_common_isAddFundamentalDomain_iff_covolume_eq, covolume_euclideanMatrixLattice hM,
    covolume_euclideanMatrixLattice hN]

/-- Invertible matrices `M, N` admit a common translational tile `Q` iff `|M.det| = |N.det|`. -/
theorem exists_common_isTilingPair_euclideanMatrixLattice_iff {M N : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    (∃ Q : Set (EuclideanSpace ℝ (Fin d)),
      IsTilingPair Q (euclideanMatrixLattice M : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsTilingPair Q (euclideanMatrixLattice N : Set (EuclideanSpace ℝ (Fin d)))) ↔
      |M.det| = |N.det| := by
  obtain ⟨_, _⟩ := matrixLattice_insts hM; obtain ⟨_, _⟩ := matrixLattice_insts hN
  rw [exists_common_isTilingPair_iff_covolume_eq, covolume_euclideanMatrixLattice hM,
    covolume_euclideanMatrixLattice hN]

/-- **Positive witness (`d = 2`).** `M = diag(√2, (√2)⁻¹)` and `I₂` generate distinct lattices yet
share a common Borel fundamental domain `Q` of volume `1` forming tiling pairs with both. -/
theorem commonFundamentalDomain_diag_sqrt_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt 2, (Real.sqrt 2)⁻¹]
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    euclideanMatrixLattice M ≠ euclideanMatrixLattice I₂ ∧
      ∃ Q : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet Q ∧ volume Q = 1 ∧
        IsAddFundamentalDomain (euclideanMatrixLattice M) Q volume ∧
        IsAddFundamentalDomain (euclideanMatrixLattice I₂) Q volume ∧
        IsTilingPair Q (euclideanMatrixLattice M : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsTilingPair Q (zLattice 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro M I₂; have hdetM : M.det = 1 := by simp [M, Matrix.det_diagonal, Fin.prod_univ_two]
  have hM_ne : M.det ≠ 0 := hdetM ▸ one_ne_zero; have hN_ne : I₂.det ≠ 0 := by simp [I₂]
  have hneq : euclideanMatrixLattice M ≠ euclideanMatrixLattice I₂ := fun heq ↦ by
    let v : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) M (zLatticeVec ![1, 0])
    have hvM : v ∈ (euclideanMatrixLattice M : Set _) :=
      (coe_euclideanMatrixLattice_eq_image_zLattice M).symm ▸
        ⟨zLatticeVec ![1, 0], zLattice_def 2 ▸ ⟨![1, 0], rfl⟩, rfl⟩
    rw [heq, show I₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, coe_euclideanMatrixLattice_one]
      at hvM; obtain ⟨k, hk⟩ := hvM
    have hk0 : (k 0 : ℝ) = Real.sqrt 2 := by
      have hv0 : v 0 = Real.sqrt 2 := by
        simp [v, M, zLatticeVec_def, Matrix.toEuclideanCLM_apply, Matrix.mulVec_diagonal]
      simpa [hv0] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hk
    have hsq : k 0 * k 0 = 2 := Int.cast_injective (α := ℝ) (by push_cast; rw [hk0]; norm_num)
    rcases le_or_gt (k 0) (-2) with _ | _ <;>
      [nlinarith; rcases lt_or_ge (k 0) 2 with _ | _ <;> [interval_cases k 0 <;> omega; nlinarith]]
  obtain ⟨Q, hQ_meas, hQM, hQ1⟩ :=
    (exists_common_isAddFundamentalDomain_euclideanMatrixLattice_iff hM_ne hN_ne).mpr
      (by simp [hdetM, I₂])
  obtain ⟨_, _⟩ := matrixLattice_insts hM_ne; obtain ⟨_, _⟩ := matrixLattice_insts hN_ne
  have hvolQ : volume Q = 1 := by
    rw [measure_fundamentalDomain_eq_ofReal_covolume volume hQM,
      covolume_euclideanMatrixLattice hM_ne, hdetM, abs_one, ENNReal.ofReal_one]
  exact ⟨hneq, Q, hQ_meas, hvolQ, hQM, hQ1,
    isTilingPair_coe_iff_isAddFundamentalDomain.mpr ⟨hQ_meas, hQM⟩, by
      rw [zLattice_def, ← coe_euclideanMatrixLattice_one]
      exact isTilingPair_coe_iff_isAddFundamentalDomain.mpr ⟨hQ_meas, hQ1⟩⟩

/-- **Negative witness (`d ≥ 1`).** `2 • ℤ^d` and `ℤ^d` admit no common fundamental domain. -/
theorem not_exists_common_isAddFundamentalDomain_two_smul_zLattice (d : ℕ) [NeZero d] :
    ¬ ∃ Q : Set (EuclideanSpace ℝ (Fin d)),
        IsAddFundamentalDomain
            (euclideanMatrixLattice ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) Q volume ∧
          IsAddFundamentalDomain
            (euclideanMatrixLattice (1 : Matrix (Fin d) (Fin d) ℝ)) Q volume := by
  rintro ⟨Q, hQ2, hQ1⟩
  let M : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • 1; let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  have hM_ne : M.det ≠ 0 := by simp [M]
  have h1_ne : I_d.det ≠ 0 := by simp [I_d]
  obtain ⟨_, _⟩ := matrixLattice_insts hM_ne; obtain ⟨_, _⟩ := matrixLattice_insts h1_ne
  have hcov := covolume_eq_of_common_isAddFundamentalDomain volume hQ2 hQ1
  rw [covolume_euclideanMatrixLattice hM_ne, covolume_euclideanMatrixLattice h1_ne,
    show M.det = (2 : ℝ) ^ d by simp [M], show I_d.det = 1 by simp [I_d],
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d), abs_one] at hcov
  exact (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (NeZero.ne d)).ne' hcov

/-- **Negative tiling-pair witness (`d ≥ 1`).** `(2 : ℝ) • ℤ^d` and `ℤ^d` share no tile `Q`. -/
theorem not_exists_common_isTilingPair_two_smul_zLattice (d : ℕ) [NeZero d] :
    ¬ ∃ Q : Set (EuclideanSpace ℝ (Fin d)),
        IsTilingPair Q ((2 : ℝ) • (zLattice d : Set (EuclideanSpace ℝ (Fin d)))) ∧
          IsTilingPair Q (zLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨Q, hQ2, hQ1⟩
  let M : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • 1; let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  rw [← show (euclideanMatrixLattice M : Set (EuclideanSpace ℝ (Fin d))) =
      (2 : ℝ) • (zLattice d : Set _) by
    rw [coe_euclideanMatrixLattice_eq_image_zLattice]; ext; simp [M, Set.mem_smul_set]] at hQ2
  rw [zLattice_def, ← coe_euclideanMatrixLattice_one] at hQ1
  exact not_exists_common_isAddFundamentalDomain_two_smul_zLattice d
    ⟨Q, hQ2.isAddFundamentalDomain (G := (euclideanMatrixLattice M).toAddSubgroup),
      hQ1.isAddFundamentalDomain (G := (euclideanMatrixLattice I_d).toAddSubgroup)⟩
end MatrixLatticesAndWitnesses

end MeasureTheory
