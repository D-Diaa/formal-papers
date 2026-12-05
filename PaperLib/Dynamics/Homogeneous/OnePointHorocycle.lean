module

public import PaperLib.Dynamics.Homogeneous.HorocycleEntropy
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.UniformSpace.OfCompactT2
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Handel–Kitchens Zero Entropy on One-Point Compactifications of $\mathrm{SL}(2, \mathbb{R})/\Gamma$

Continuous extension of left translations by $\mathrm{SL}(2, \mathbb{R})$ on
$\mathrm{SL}(2, \mathbb{R}) / \Gamma$ to the Alexandroff one-point compactification
`OnePoint (SL(2, ℝ) ⧸ Γ)` fixing `OnePoint.infty`, and pure-proofs under standard Lean axioms of
zero Kolmogorov–Sinai
entropy and zero Adler–Konheim–McAndrew topological entropy for the extended upper and lower
horocycle maps for every closed subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$.

## Main declarations

- `Dynamics.onePointSl2Action`, `Dynamics.onePointSl2Action_def`,
  `Dynamics.onePointSl2Action_some`, `Dynamics.onePointSl2Action_infty`,
  `Dynamics.continuous_onePointSl2Action`, `Dynamics.onePointSl2Action_one`,
  `Dynamics.onePointSl2Action_mul`.
- `Dynamics.kolmogorovSinaiEntropy_onePointSl2LowerHorocycle_eq_zero`,
  `Dynamics.kolmogorovSinaiEntropy_onePointSl2UpperHorocycle_eq_zero`.
- `Dynamics.akmEntropy_onePointSl2LowerHorocycle_eq_zero`,
  `Dynamics.akmEntropy_onePointSl2UpperHorocycle_eq_zero`.
- `Dynamics.akmEntropy_onePointSl2LowerHorocycle_modular_eq_zero`,
  `Dynamics.exists_nontrivial_mixed_onePointSl2LowerHorocycle_entropy_eq_zero`.
-/

public section
open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal MatrixGroups
namespace Dynamics

/-! ### 1. Continuous extension of the $\mathrm{SL}(2, \mathbb{R})$ left action to `OnePoint` -/

section OnePointAction
/-- Continuous extension of left translation by `g : SL(2, ℝ)` on `SL(2, ℝ) ⧸ Γ` to its one-point
compactification `OnePoint (SL(2, ℝ) ⧸ Γ)`, fixing `OnePoint.infty`. -/
def onePointSl2Action (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) :
    OnePoint (SL(2, ℝ) ⧸ Γ) → OnePoint (SL(2, ℝ) ⧸ Γ) :=
  OnePoint.map (fun x : SL(2, ℝ) ⧸ Γ ↦ g • x)

/-- Definitional unfolding of `Dynamics.onePointSl2Action`. -/
lemma onePointSl2Action_def (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) :
    onePointSl2Action Γ g = OnePoint.map (fun x : SL(2, ℝ) ⧸ Γ ↦ g • x) := by rw [onePointSl2Action]

/-- Evaluation of `Dynamics.onePointSl2Action` on `OnePoint.some x`. -/
@[simp, grind =] lemma onePointSl2Action_some (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ))
    (x : SL(2, ℝ) ⧸ Γ) : onePointSl2Action Γ g (OnePoint.some x) = OnePoint.some (g • x) := by
  rw [onePointSl2Action_def]; rfl

/-- Evaluation of `Dynamics.onePointSl2Action` at `OnePoint.infty`. -/
@[simp, grind =] lemma onePointSl2Action_infty (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) :
    onePointSl2Action Γ g OnePoint.infty = OnePoint.infty := by rw [onePointSl2Action_def]; rfl

/-- For every subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{R})$ and every
$g \in \mathrm{SL}(2, \mathbb{R})$, `onePointSl2Action Γ g` is continuous. -/
@[fun_prop] theorem continuous_onePointSl2Action (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) :
    Continuous (onePointSl2Action Γ g) := by
  rw [onePointSl2Action_def]
  exact (Homeomorph.onePointCongr
    (Homeomorph.smul g : (SL(2, ℝ) ⧸ Γ) ≃ₜ (SL(2, ℝ) ⧸ Γ))).continuous

/-- The identity $1 \in \mathrm{SL}(2, \mathbb{R})$ acts trivially on `OnePoint (SL(2, ℝ) ⧸ Γ)`. -/
@[simp] theorem onePointSl2Action_one (Γ : Subgroup SL(2, ℝ)) (z : OnePoint (SL(2, ℝ) ⧸ Γ)) :
    onePointSl2Action Γ 1 z = z := by
  cases z using OnePoint.rec with
  | infty => exact onePointSl2Action_infty Γ 1
  | coe x => rw [onePointSl2Action_some, one_smul]

/-- Multiplicativity of `Dynamics.onePointSl2Action` in the group element. -/
theorem onePointSl2Action_mul (Γ : Subgroup SL(2, ℝ)) (g₁ g₂ : SL(2, ℝ))
    (z : OnePoint (SL(2, ℝ) ⧸ Γ)) :
    onePointSl2Action Γ (g₁ * g₂) z = onePointSl2Action Γ g₁ (onePointSl2Action Γ g₂ z) := by
  cases z using OnePoint.rec with
  | infty => simp only [onePointSl2Action_infty]
  | coe x => simp only [onePointSl2Action_some, mul_smul]
end OnePointAction

/-! ### 2. Kolmogorov–Sinai entropy reduction from `OnePoint X` to `X` -/

section OnePointEntropyReduction
private lemma sum_parts_preimage_eq {X Y : Type*} (P : Finpartition (Set.univ : Set Y))
    (f : X → Y) (g : Set X → ℝ) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) := by
  classical
  have hfilt : (P.parts.image (f ⁻¹' ·)).erase ∅ =
      (P.parts.filter fun A ↦ f ⁻¹' A ≠ ∅).image (f ⁻¹' ·) := by
    ext B; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, A, hA, h⟩ ↦ ⟨A, ⟨hA, h ▸ hB⟩, h⟩,
      fun ⟨A, ⟨hA, hne⟩, h⟩ ↦ ⟨h ▸ hne, A, hA, h⟩⟩
  have hinj : Set.InjOn (f ⁻¹' ·) ↑(P.parts.filter fun A ↦ f ⁻¹' A ≠ ∅) := fun A₁ h₁ A₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; dsimp only at h12; by_contra hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ (P.disjoint h₁.1 h₂.1 hne).preimage f))
  rw [Finpartition.parts_preimage, hfilt, Finset.sum_image hinj,
    ← Finset.sum_filter_add_sum_filter_not P.parts (fun A ↦ f ⁻¹' A ≠ ∅),
    Finset.sum_eq_zero (s := P.parts.filter fun A ↦ ¬f ⁻¹' A ≠ ∅) fun A hA ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp hA).2, hg], add_zero]

private lemma preimage_dynamicalRefinement_eq {X Y : Type*} {π : X → Y} {T : X → X} {S : Y → Y}
    (hconj : Function.Semiconj π T S) (Q : Finpartition (Set.univ : Set Y)) (n : ℕ) :
    (Q.preimage π).dynamicalRefinement T n = (Q.dynamicalRefinement S n).preimage π := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.preimage_comp, hconj.comp_eq,
      Finpartition.preimage_comp, ← Finpartition.preimage_inf,
      Finpartition.dynamicalRefinement_succ]

private lemma negMulLog_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.negMulLog, neg_mul, ← mul_neg, ← Real.log_inv]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)) hx
    rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at h; linarith

private lemma partitionEntropy_onePoint_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    {ν : Measure (OnePoint X)} [IsProbabilityMeasure ν] {μ : Measure X} [IsProbabilityMeasure μ]
    (hU0 : ν (Set.range (OnePoint.some : X → OnePoint X)) ≠ 0)
    (hμ_apply : ∀ s : Set X, MeasurableSet s →
      μ s = (ν (Set.range (OnePoint.some : X → OnePoint X)))⁻¹ * ν (OnePoint.some '' s))
    (Q : Finpartition (Set.univ : Set (OnePoint X))) (hQ : ∀ A ∈ Q.parts, MeasurableSet A) :
    partitionEntropy ν Q ≤ 2 + ν.real (Set.range (OnePoint.some : X → OnePoint X)) *
      partitionEntropy μ (Q.preimage OnePoint.some) := by
  classical
  let U : Set (OnePoint X) := Set.range (OnePoint.some : X → OnePoint X)
  have hEmb := OnePoint.isOpenEmbedding_coe (X := X).measurableEmbedding
  have hq_pos : 0 < ν.real U := ENNReal.toReal_pos hU0 (measure_ne_top ν U)
  have hq_le1 : ν.real U ≤ 1 := (measureReal_mono (Set.subset_univ U)).trans_eq probReal_univ
  have hsup : (⋃ A ∈ Q.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  obtain ⟨A₀, hA₀, hinf⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ OnePoint.infty)
  have hsplit : ∀ A ∈ Q.parts.erase A₀, Real.negMulLog (ν.real A) =
      μ.real (OnePoint.some ⁻¹' A) * Real.negMulLog (ν.real U) +
        ν.real U * Real.negMulLog (μ.real (OnePoint.some ⁻¹' A)) := fun A hA ↦ by
    have hA_mem := Finset.mem_of_mem_erase hA
    have hnotinf : OnePoint.infty ∉ A :=
      fun h ↦ Set.disjoint_left.mp (Q.disjoint hA_mem hA₀ (Finset.mem_erase.mp hA).1) h hinf
    have himg : OnePoint.some '' (OnePoint.some ⁻¹' A) = A := by
      ext z; cases z using OnePoint.rec with
      | infty => simp [hnotinf]
      | coe x => simp [OnePoint.coe_injective.mem_set_image]
    have hrel : ν.real A = ν.real U * μ.real (OnePoint.some ⁻¹' A) := by
      rw [Measure.real, Measure.real, Measure.real, hμ_apply _ (hEmb.measurable (hQ A hA_mem)),
        himg, ENNReal.toReal_mul, ENNReal.toReal_inv,
        mul_inv_cancel_left₀ (by simpa [Measure.real] using hq_pos.ne')]
    rw [hrel, Real.negMulLog_mul]
  have hsum_le1 : ∑ A ∈ Q.parts.erase A₀, μ.real (OnePoint.some ⁻¹' A) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
      measureReal_nonneg).trans_eq <|
      (measureReal_biUnion_finset (μ := μ) (fun _ h₁ _ h₂ hne ↦ (Q.disjoint h₁ h₂ hne).preimage _)
        (fun A hA ↦ hEmb.measurable (hQ A hA))).symm.trans
        (by rw [← Set.preimage_iUnion₂]; simp [hsup])
  have hsum_ent : ∑ A ∈ Q.parts.erase A₀, Real.negMulLog (μ.real (OnePoint.some ⁻¹' A)) ≤
      partitionEntropy μ (Q.preimage OnePoint.some) := by
    rw [partitionEntropy_def, sum_parts_preimage_eq Q OnePoint.some
      (fun B ↦ Real.negMulLog (μ.real B)) (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
      Real.negMulLog_nonneg measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  rw [partitionEntropy_def, ← Finset.add_sum_erase _ _ hA₀, Finset.sum_congr rfl hsplit,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hmul1 : (∑ A ∈ Q.parts.erase A₀, μ.real (OnePoint.some ⁻¹' A)) *
      Real.negMulLog (ν.real U) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hsum_le1 (Real.negMulLog_nonneg hq_pos.le hq_le1)).trans
      (by linarith [negMulLog_le_one hq_pos.le])
  linarith [negMulLog_le_one (measureReal_nonneg (μ := ν) (s := A₀)),
    mul_le_mul_of_nonneg_left hsum_ent hq_pos.le]

private lemma kolmogorovSinaiEntropy_onePointMap_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    {T : X → X} (hT_meas : Measurable T) {ν : Measure (OnePoint X)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (OnePoint.map T) ν ν)
    (hzero : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      MeasurePreserving T μ μ → kolmogorovSinaiEntropy T μ = 0) :
    kolmogorovSinaiEntropy (OnePoint.map T) ν = 0 := by
  let U : Set (OnePoint X) := Set.range (OnePoint.some : X → OnePoint X)
  have hEmb := OnePoint.isOpenEmbedding_coe (X := X).measurableEmbedding
  rw [kolmogorovSinaiEntropy_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) bot_le
  suffices h0 : dynamicalPartitionEntropy (OnePoint.map T) ν P ≤ 0 from
    (ENNReal.ofReal_eq_zero.mpr h0).le
  by_cases hU0 : ν U = 0
  · refine (hν.dynamicalPartitionEntropy_le_partitionEntropy hP).trans_eq ?_
    rw [partitionEntropy_def]; refine Finset.sum_eq_zero fun A hA ↦ ?_
    by_cases hinf : OnePoint.infty ∈ A
    · have hsum := measure_add_measure_compl (μ := ν) (hP A hA)
      have hAc0 : ν Aᶜ = 0 := measure_mono_null (fun z hz ↦ by
        by_contra hzU; exact hz ((OnePoint.notMem_range_coe_iff.mp hzU) ▸ hinf)) hU0
      rw [hAc0, add_zero, measure_univ] at hsum
      rw [Measure.real, hsum, ENNReal.toReal_one, Real.negMulLog_one]
    · have hA0 : ν A = 0 := measure_mono_null (fun z hz ↦ by
        by_contra hzU; exact hinf ((OnePoint.notMem_range_coe_iff.mp hzU) ▸ hz)) hU0
      rw [Measure.real, hA0, ENNReal.toReal_zero, Real.negMulLog_zero]
  · let μ : Measure X := (ν U)⁻¹ • ν.comap (OnePoint.some : X → OnePoint X)
    have hμ_apply (s : Set X) (hs : MeasurableSet s) : μ s = (ν U)⁻¹ * ν (OnePoint.some '' s) := by
      simp only [μ, smul_apply, smul_eq_mul,
        Measure.comap_apply _ hEmb.injective (fun _ ht ↦ hEmb.measurableSet_image.mpr ht) ν hs]
    have _ : IsProbabilityMeasure μ := ⟨by
      rw [hμ_apply Set.univ MeasurableSet.univ, Set.image_univ,
        ENNReal.inv_mul_cancel hU0 (measure_ne_top ν U)]⟩
    have hμ_mp : MeasurePreserving T μ μ := ⟨hT_meas, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hT_meas hs, hμ_apply _ (hT_meas hs), hμ_apply _ hs]
      have hpre : OnePoint.map T ⁻¹' (OnePoint.some '' s) = OnePoint.some '' (T ⁻¹' s) := by
        ext z; cases z using OnePoint.rec with
        | infty => simp
        | coe x => simp [OnePoint.coe_injective.mem_set_image]
      rw [← hpre, hν.measure_preimage (hEmb.measurableSet_image.mpr hs).nullMeasurableSet]⟩
    let P' : Finpartition (Set.univ : Set X) := P.preimage OnePoint.some
    have hP' : ∀ B ∈ P'.parts, MeasurableSet B := fun _ ↦
      Finpartition.measurableSet_of_mem_preimage hP hEmb.measurable
    have hP'_le0 : dynamicalPartitionEntropy T μ P' ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp <| le_antisymm (by
        rw [← hzero μ hμ_mp, kolmogorovSinaiEntropy_def]
        exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set X))
          (_ : ∀ B ∈ R.parts, MeasurableSet B) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy T μ R)) P' hP') bot_le
    have hconj : Function.Semiconj (OnePoint.some : X → OnePoint X) T (OnePoint.map T) :=
      fun _ ↦ rfl
    have hle_lim : dynamicalPartitionEntropy (OnePoint.map T) ν P ≤
        0 + ν.real U * dynamicalPartitionEntropy T μ P' := by
      refine le_of_tendsto_of_tendsto (hν.tendsto_partitionEntropy_div hP)
        ((tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_natCast_atTop_atTop).add
          ((hμ_mp.tendsto_partitionEntropy_div hP').const_mul (ν.real U)))
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc partitionEntropy ν (P.dynamicalRefinement (OnePoint.map T) n) / (n : ℝ)
          ≤ (2 + ν.real U * partitionEntropy μ
              ((P.dynamicalRefinement (OnePoint.map T) n).preimage OnePoint.some)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (partitionEntropy_onePoint_le hU0 hμ_apply _ fun _ ↦
              P.measurableSet_of_mem_dynamicalRefinement hP hν.measurable n) hn_pos.le
        _ = (2 : ℝ) / (n : ℝ) +
              ν.real U * (partitionEntropy μ (P'.dynamicalRefinement T n) / (n : ℝ)) := by
            rw [← preimage_dynamicalRefinement_eq hconj P n, add_div, mul_div_assoc]
    nlinarith [measureReal_nonneg (μ := ν) (s := U)]

end OnePointEntropyReduction

/-! ### 3. Zero Kolmogorov–Sinai and topological entropy on `OnePoint (SL(2, ℝ) ⧸ Γ)` -/

section OnePointHorocycleEntropy
/-- **Zero Kolmogorov–Sinai entropy of compactified lower horocycle maps**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$, $s \in \mathbb{R}$, and invariant Borel probability measure
$\nu$ on `OnePoint (SL(2, ℝ) ⧸ Γ)`, $h_\nu(\widehat{u^-(s)}) = 0$. -/
theorem kolmogorovSinaiEntropy_onePointSl2LowerHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ Γ))] [BorelSpace (OnePoint (SL(2, ℝ) ⧸ Γ))]
    {ν : Measure (OnePoint (SL(2, ℝ) ⧸ Γ))} [IsProbabilityMeasure ν] {s : ℝ}
    (hT : MeasurePreserving (onePointSl2Action Γ (sl2LowerHorocycle s)) ν ν) :
    kolmogorovSinaiEntropy (onePointSl2Action Γ (sl2LowerHorocycle s)) ν = 0 := by
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ Γ) := borel _; have _ : BorelSpace (SL(2, ℝ) ⧸ Γ) := ⟨rfl⟩
  rw [onePointSl2Action_def] at hT ⊢
  exact kolmogorovSinaiEntropy_onePointMap_eq_zero (continuous_const_smul _).measurable hT
    fun _ _ hμ ↦ kolmogorovSinaiEntropy_sl2LowerHorocycle_eq_zero hΓ hμ

/-- **Zero Kolmogorov–Sinai entropy of compactified upper horocycle maps**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$, $s \in \mathbb{R}$, and invariant Borel probability measure
$\nu$ on `OnePoint (SL(2, ℝ) ⧸ Γ)`, $h_\nu(\widehat{u^+(s)}) = 0$. -/
theorem kolmogorovSinaiEntropy_onePointSl2UpperHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ)))
    [MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ Γ))] [BorelSpace (OnePoint (SL(2, ℝ) ⧸ Γ))]
    {ν : Measure (OnePoint (SL(2, ℝ) ⧸ Γ))} [IsProbabilityMeasure ν] {s : ℝ}
    (hT : MeasurePreserving (onePointSl2Action Γ (sl2UpperHorocycle s)) ν ν) :
    kolmogorovSinaiEntropy (onePointSl2Action Γ (sl2UpperHorocycle s)) ν = 0 := by
  let _ : MeasurableSpace (SL(2, ℝ) ⧸ Γ) := borel _; have _ : BorelSpace (SL(2, ℝ) ⧸ Γ) := ⟨rfl⟩
  rw [onePointSl2Action_def] at hT ⊢
  exact kolmogorovSinaiEntropy_onePointMap_eq_zero (continuous_const_smul _).measurable hT
    fun _ _ hμ ↦ kolmogorovSinaiEntropy_sl2UpperHorocycle_eq_zero hΓ hμ

private lemma akmEntropy_onePointSl2_eq_zero_of_ks
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ))) {g : SL(2, ℝ)}
    (hks : ∀ [MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ Γ))] [BorelSpace (OnePoint (SL(2, ℝ) ⧸ Γ))]
      (ν : Measure (OnePoint (SL(2, ℝ) ⧸ Γ))) [IsProbabilityMeasure ν],
      MeasurePreserving (onePointSl2Action Γ g) ν ν →
      kolmogorovSinaiEntropy (onePointSl2Action Γ g) ν = 0) :
    akmEntropy (onePointSl2Action Γ g) Set.univ = 0 := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have _ : IsClosed (Γ : Set SL(2, ℝ)) := hΓ
  have _ : T2Space (SL(2, ℝ) ⧸ Γ) := QuotientGroup.instT2Space
  have _ : LocallyCompactSpace (SL(2, ℝ) ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  let _ : MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ Γ)) := borel _
  have _ : BorelSpace (OnePoint (SL(2, ℝ) ⧸ Γ)) := ⟨rfl⟩
  let _ : UniformSpace (OnePoint (SL(2, ℝ) ⧸ Γ)) := uniformSpaceOfCompactR1
  refine le_antisymm ?_ (by
    rw [akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ _ _)]
    exact coverEntropy_nonneg _ Set.univ_nonempty)
  rw [variationalPrinciple_akmEntropy (continuous_onePointSl2Action Γ g)]
  exact iSup_le fun ν ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hmp ↦ by rw [hks ν hmp]; rfl

/-- **Handel–Kitchens zero topological entropy (lower horocycle)**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$ and $s \in \mathbb{R}$, the extended lower horocycle map on
`OnePoint (SL(2, ℝ) ⧸ Γ)` has zero Adler–Konheim–McAndrew topological entropy. -/
theorem akmEntropy_onePointSl2LowerHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ))) (s : ℝ) :
    akmEntropy (onePointSl2Action Γ (sl2LowerHorocycle s)) Set.univ = 0 :=
  akmEntropy_onePointSl2_eq_zero_of_ks hΓ fun _ _ hmp ↦
    kolmogorovSinaiEntropy_onePointSl2LowerHorocycle_eq_zero hΓ hmp

/-- **Handel–Kitchens zero topological entropy (upper horocycle)**: for any closed subgroup
$\Gamma \le \mathrm{SL}(2, \mathbb{R})$ and $s \in \mathbb{R}$, the extended upper horocycle map on
`OnePoint (SL(2, ℝ) ⧸ Γ)` has zero Adler–Konheim–McAndrew topological entropy. -/
theorem akmEntropy_onePointSl2UpperHorocycle_eq_zero
    {Γ : Subgroup SL(2, ℝ)} (hΓ : IsClosed (Γ : Set SL(2, ℝ))) (s : ℝ) :
    akmEntropy (onePointSl2Action Γ (sl2UpperHorocycle s)) Set.univ = 0 :=
  akmEntropy_onePointSl2_eq_zero_of_ks hΓ fun _ _ hmp ↦
    kolmogorovSinaiEntropy_onePointSl2UpperHorocycle_eq_zero hΓ hmp
end OnePointHorocycleEntropy

/-! ### 4. Modular quotient non-vacuity witnesses -/

section ModularWitnesses
/-- Concrete witness on $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$: every extended
time-$s$ lower horocycle map on `OnePoint (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)` has zero
topological entropy. -/
theorem akmEntropy_onePointSl2LowerHorocycle_modular_eq_zero (s : ℝ) :
    akmEntropy (onePointSl2Action (specialLinearIntSubgroup 2) (sl2LowerHorocycle s))
      Set.univ = 0 :=
  akmEntropy_onePointSl2LowerHorocycle_eq_zero (isClosed_specialLinearIntSubgroup 2) s

/-- Nontrivial mixed witness on `OnePoint (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)`: a non-Dirac
Borel probability measure assigning positive mass to both the interior quotient and `OnePoint.infty`
that is preserved by `onePointSl2Action (specialLinearIntSubgroup 2) (sl2LowerHorocycle 1)` and has
zero Kolmogorov–Sinai entropy. -/
theorem exists_nontrivial_mixed_onePointSl2LowerHorocycle_entropy_eq_zero :
    let _ : MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) := borel _
    ∃ ν : Measure (OnePoint (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)),
      IsProbabilityMeasure ν ∧
      0 < ν (Set.range (OnePoint.some : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 → _)) ∧
      0 < ν {OnePoint.infty} ∧ (∀ z, ν ≠ Measure.dirac z) ∧
      MeasurePreserving
        (onePointSl2Action (specialLinearIntSubgroup 2) (sl2LowerHorocycle 1)) ν ν ∧
      kolmogorovSinaiEntropy
        (onePointSl2Action (specialLinearIntSubgroup 2) (sl2LowerHorocycle 1)) ν = 0 := by
  let Γ := specialLinearIntSubgroup 2
  let _ : MeasurableSpace (OnePoint (SL(2, ℝ) ⧸ Γ)) := borel _
  have _ : BorelSpace (OnePoint (SL(2, ℝ) ⧸ Γ)) := ⟨rfl⟩
  let x₀ : SL(2, ℝ) ⧸ Γ := QuotientGroup.mk 1; let z₀ : OnePoint (SL(2, ℝ) ⧸ Γ) := OnePoint.some x₀
  let ν : Measure (OnePoint (SL(2, ℝ) ⧸ Γ)) :=
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac z₀ + Measure.dirac OnePoint.infty)
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hposU : 0 < ν (Set.range (OnePoint.some : SL(2, ℝ) ⧸ Γ → _)) := by
    simp only [ν, z₀, smul_apply, add_apply,
      Measure.dirac_apply' _ OnePoint.isOpen_range_coe.measurableSet, smul_eq_mul,
      Set.indicator_of_mem (Set.mem_range_self x₀),
      Set.indicator_of_notMem OnePoint.infty_notMem_range_coe, Pi.one_apply, add_zero, mul_one]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hposInf : 0 < ν {OnePoint.infty} := by
    simp only [ν, z₀, smul_apply, add_apply,
      Measure.dirac_apply' _ OnePoint.isClosed_infty.measurableSet, smul_eq_mul,
      Set.indicator_of_mem (Set.mem_singleton OnePoint.infty),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (OnePoint.coe_ne_infty x₀)),
      Pi.one_apply, zero_add, mul_one]
    exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hnot_dirac : ∀ z, ν ≠ Measure.dirac z := fun z heq ↦ by
    cases z using OnePoint.rec with
    | infty =>
      have h := congrArg (fun μ : Measure _ ↦ μ (Set.range OnePoint.some)) heq
      simp only [Measure.dirac_apply' _ OnePoint.isOpen_range_coe.measurableSet,
        Set.indicator_of_notMem OnePoint.infty_notMem_range_coe] at h
      exact hposU.ne' h
    | coe x =>
      have h := congrArg (fun μ : Measure _ ↦ μ {OnePoint.infty}) heq
      simp only [Measure.dirac_apply' _ OnePoint.isClosed_infty.measurableSet,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (OnePoint.coe_ne_infty x))] at h
      exact hposInf.ne' h
  have hfix : sl2LowerHorocycle 1 • x₀ = x₀ := by
    change QuotientGroup.mk (sl2LowerHorocycle 1 * 1) = (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ Γ)
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact Γ.inv_mem sl2LowerHorocycle_one_mem_specialLinearIntSubgroup
  have hm := (continuous_onePointSl2Action Γ (sl2LowerHorocycle 1)).measurable
  have hmp : MeasurePreserving (onePointSl2Action Γ (sl2LowerHorocycle 1)) ν ν := ⟨hm, by
    rw [show ν = (2⁻¹ : ℝ≥0∞) • (Measure.dirac z₀ + Measure.dirac OnePoint.infty) from rfl,
      Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm z₀,
      Measure.map_dirac' hm OnePoint.infty, onePointSl2Action_some, hfix, onePointSl2Action_infty]⟩
  exact ⟨ν, hprob, hposU, hposInf, hnot_dirac, hmp,
    kolmogorovSinaiEntropy_onePointSl2LowerHorocycle_eq_zero
      (isClosed_specialLinearIntSubgroup 2) hmp⟩
end ModularWitnesses
end Dynamics
