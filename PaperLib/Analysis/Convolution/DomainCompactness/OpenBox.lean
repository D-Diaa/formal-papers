module

public import PaperLib.Analysis.Convolution.DomainCompactness.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Euclidean Open Boxes, Difference Sets, and Automatic `2^d k₁` `L¹` Integrability

This module develops axis-aligned open Euclidean boxes $\Omega = \prod_{i=1}^d (a_i, b_i) \subseteq
\mathbb{R}^d$, their difference sets $\Omega - \Omega$, the automatic upgrade from the
essential-supremum slice bound `MeasureTheory.HasBoundedKernelSlice` to $k \in L^1(\Omega - \Omega)$
with sharp orthant constant $\int_{\Omega - \Omega} |k(z)|\,\mathrm{d}z \le 2^d k_1$, and the
open-set closure identity $\overline{\Omega} - \Omega = \Omega - \Omega$.

## Main declarations

- `MeasureTheory.euclideanOpenBox`, `MeasureTheory.euclideanOpenBox_def`,
  `MeasureTheory.mem_euclideanOpenBox`: axis-aligned open Euclidean boxes and membership API.
- `MeasureTheory.isOpen_euclideanOpenBox`, `MeasureTheory.isBounded_euclideanOpenBox`,
  `MeasureTheory.nonempty_euclideanOpenBox`, `MeasureTheory.euclideanOpenBox_sub_self_eq`:
  topological, boundedness, nonemptiness, and exact difference-set properties.
- `MeasureTheory.integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox`,
  `MeasureTheory.setIntegral_abs_sub_le_two_pow_of_hasBoundedKernelSlice`: automatic $2^d k_1$
  $L^1(\Omega - \Omega)$ upgrade on nonempty open boxes.
- `MeasureTheory.closure_sub_self_eq`: open-set closure-difference identity
  $\overline{\Omega} - \Omega = \Omega - \Omega$ in a seminormed additive commutative group.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal Pointwise

namespace MeasureTheory

section EuclideanOpenBox

variable {d : ℕ}

/-- Axis-aligned open Euclidean box $\prod_{i=1}^d (a_i, b_i) \subseteq \mathbb{R}^d$. -/
def euclideanOpenBox (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)}

/-- Definitional formula for `MeasureTheory.euclideanOpenBox`. -/
lemma euclideanOpenBox_def (a b : Fin d → ℝ) :
    euclideanOpenBox a b = {x | ∀ i : Fin d, x i ∈ Ioo (a i) (b i)} := by rfl

/-- Coordinatewise membership characterization for `MeasureTheory.euclideanOpenBox`. -/
@[simp, grind =]
lemma mem_euclideanOpenBox {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanOpenBox a b ↔ ∀ i : Fin d, x i ∈ Ioo (a i) (b i) := by rfl

/-- Every `MeasureTheory.euclideanOpenBox` is open in $\mathbb{R}^d$. -/
theorem isOpen_euclideanOpenBox (a b : Fin d → ℝ) :
    IsOpen (euclideanOpenBox a b) := by
  have heq : euclideanOpenBox a b =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ioo (a i) (b i) := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every `MeasureTheory.euclideanOpenBox` is bounded in $\mathbb{R}^d$. -/
theorem isBounded_euclideanOpenBox (a b : Fin d → ℝ) :
    Bornology.IsBounded (euclideanOpenBox a b) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (∑ i : Fin d, (max |a i| |b i|) ^ 2), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : |x i| ≤ max |a i| |b i| := abs_le.mpr
    ⟨by linarith [(mem_euclideanOpenBox.mp hx i).1, neg_abs_le (a i), le_max_left |a i| |b i|],
      by linarith [(mem_euclideanOpenBox.mp hx i).2, le_abs_self (b i), le_max_right |a i| |b i|]⟩
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

/-- When $a_i < b_i$ for every coordinate $i$, `MeasureTheory.euclideanOpenBox` is nonempty. -/
theorem nonempty_euclideanOpenBox {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    (euclideanOpenBox a b).Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (a i + b i) / 2),
    mem_euclideanOpenBox.mpr fun i ↦ ?_⟩
  simp only [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, mem_Ioo]
  exact ⟨by linarith [hab i], by linarith [hab i]⟩

/-- Exact characterization of the difference set $\Omega - \Omega$ of an open box
$\Omega = \prod_{i=1}^d (a_i, b_i)$ as $\prod_{i=1}^d (-(b_i - a_i), b_i - a_i)$. -/
theorem euclideanOpenBox_sub_self_eq (a b : Fin d → ℝ) :
    euclideanOpenBox a b - euclideanOpenBox a b =
      euclideanOpenBox (fun i ↦ -(b i - a i)) (fun i ↦ b i - a i) := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [mem_euclideanOpenBox] at hx hy ⊢; intro i; simp only [PiLp.sub_apply, mem_Ioo]
    exact ⟨by linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2],
      by linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]⟩
  · intro hz; rw [mem_euclideanOpenBox] at hz
    let x : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (a i + b i + z i) / 2)
    let y : EuclideanSpace ℝ (Fin d) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (a i + b i - z i) / 2)
    refine ⟨x, mem_euclideanOpenBox.mpr fun i ↦ ?_, y, mem_euclideanOpenBox.mpr fun i ↦ ?_, ?_⟩
    · simp only [x, PiLp.coe_symm_continuousLinearEquiv, mem_Ioo]
      exact ⟨by linarith [(hz i).1, (hz i).2], by linarith [(hz i).1, (hz i).2]⟩
    · simp only [y, PiLp.coe_symm_continuousLinearEquiv, mem_Ioo]
      exact ⟨by linarith [(hz i).1, (hz i).2], by linarith [(hz i).1, (hz i).2]⟩
    · ext i; simp only [x, y, PiLp.sub_apply, PiLp.coe_symm_continuousLinearEquiv]; ring

private lemma measure_coord_zero_eq_zero (i : Fin d) :
    volume {z : EuclideanSpace ℝ (Fin d) | z i = 0} = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  have hK_ne : K ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    simp [K] at hmem
  rw [show {z : EuclideanSpace ℝ (Fin d) | z i = 0} = (K : Set _) by ext z; simp [K]]
  exact Measure.addHaar_submodule volume K hK_ne

private lemma mem_orthant_shrunk_mono {L α β : ℝ} (hL : 0 < L) (hαβ : α ≤ β) {s : Bool} {t : ℝ}
    (ht : t ∈ Ioo (cond s (-α * L) 0) (cond s 0 (α * L))) :
    t ∈ Ioo (cond s (-β * L) 0) (cond s 0 (β * L)) := by
  have hmul : α * L ≤ β * L := mul_le_mul_of_nonneg_right hαβ hL.le
  cases s <;> simp only [Bool.cond_false, Bool.cond_true, mem_Ioo] at ht ⊢ <;>
    exact ⟨by linarith, by linarith⟩

private lemma exists_nat_mem_orthant_shrunk {L t : ℝ} {s : Bool}
    (ht : t ∈ Ioo (cond s (-L) 0) (cond s 0 L)) :
    ∃ N : ℕ, t ∈ Ioo (cond s (-(1 - 1 / ((N : ℝ) + 2)) * L) 0)
      (cond s 0 ((1 - 1 / ((N : ℝ) + 2)) * L)) := by
  let u : ℝ := cond s (-t) t
  have hu : 0 < u ∧ u < L := by
    cases s <;> simp only [u, Bool.cond_false, Bool.cond_true, mem_Ioo] at ht ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (L - u))
  have h_step : u < (1 - 1 / ((N : ℝ) + 2)) * L := by
    have h1 : L / ((N : ℝ) + 2) < L - u := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hu.2)).mp hN]
    linarith [show (1 - 1 / ((N : ℝ) + 2)) * L = L - L / ((N : ℝ) + 2) by ring]
  refine ⟨N, ?_⟩
  cases s <;> simp only [u, Bool.cond_false, Bool.cond_true] at hu h_step ⊢ <;>
    exact ⟨by linarith, by linarith⟩

private lemma lintegral_orthant_le_of_hasBoundedKernelSlice {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) {k₁ : ℝ}
    (hk₁ : ∀ᵐ x ∂volume.restrict (euclideanOpenBox a b),
      ∫ y in euclideanOpenBox a b, |k (x - y)| ≤ k₁)
    (σ : Fin d → Bool) :
    ∫⁻ z in euclideanOpenBox
        (fun i ↦ cond (σ i) (-(b i - a i)) 0) (fun i ↦ cond (σ i) 0 (b i - a i)),
      ‖k z‖ₑ ≤ ENNReal.ofReal k₁ := by
  let Ω := euclideanOpenBox a b
  let L : Fin d → ℝ := fun i ↦ b i - a i
  have hL : ∀ i, 0 < L i := fun i ↦ sub_pos.mpr (hab i)
  let c : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let O := euclideanOpenBox (fun i ↦ cond (σ i) (-L i) 0) (fun i ↦ cond (σ i) 0 (L i))
  let O_sub : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    euclideanOpenBox (fun i ↦ cond (σ i) (-c n * L i) 0) (fun i ↦ cond (σ i) 0 (c n * L i))
  have h_step : ∀ n : ℕ, ∫⁻ z in O_sub n, ‖k z‖ₑ ≤ ENNReal.ofReal k₁ := fun n ↦ by
    let C_n : Set (EuclideanSpace ℝ (Fin d)) := euclideanOpenBox
      (fun i ↦ cond (σ i) (a i) (b i - L i / ((n : ℝ) + 2)))
      (fun i ↦ cond (σ i) (a i + L i / ((n : ℝ) + 2)) (b i))
    have hC_ne : C_n.Nonempty := nonempty_euclideanOpenBox fun i ↦ by
      have hpos : 0 < L i / ((n : ℝ) + 2) := div_pos (hL i) (by positivity)
      cases σ i <;> simp only [Bool.cond_false, Bool.cond_true] <;> linarith
    have hC_sub : C_n ⊆ Ω := fun x hx ↦ mem_euclideanOpenBox.mpr fun i ↦ by
      have h_lt : L i / ((n : ℝ) + 2) < L i := div_lt_self (hL i) (by linarith)
      have hxi := mem_euclideanOpenBox.mp hx i
      cases hσ : σ i <;> simp only [hσ, Bool.cond_false, Bool.cond_true, mem_Ioo, L] at hxi ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    have hC_pos : 0 < (volume.restrict Ω) C_n := by
      rw [Measure.restrict_apply (isOpen_euclideanOpenBox _ _).measurableSet,
        inter_eq_self_of_subset_left hC_sub]
      exact (isOpen_euclideanOpenBox _ _).measure_pos volume hC_ne
    have h_ex : ∃ x ∈ C_n,
        IntegrableOn (fun y ↦ k (x - y)) Ω volume ∧ ∫ y in Ω, |k (x - y)| ≤ k₁ := by
      by_contra! hnone
      have h_sub_compl : C_n ⊆ {x | ¬(IntegrableOn (fun y ↦ k (x - y)) Ω volume ∧
          ∫ y in Ω, |k (x - y)| ≤ k₁)} := fun x hx hgood ↦ (hnone x hx hgood.1).not_ge hgood.2
      exact hC_pos.ne' (measure_mono_null h_sub_compl (mem_ae_iff.mp (hk.ae_integrableOn.and hk₁)))
    rcases h_ex with ⟨x, hxC, hx_int, hx_le⟩
    have hO_img : O_sub n ⊆ (fun y ↦ x - y) '' Ω := fun z hz ↦ by
      refine ⟨x - z, mem_euclideanOpenBox.mpr fun i ↦ ?_, sub_sub_cancel x z⟩
      have hzi := mem_euclideanOpenBox.mp hz i; have hxi := mem_euclideanOpenBox.mp hxC i
      have heq_c : c n * L i = L i - L i / ((n : ℝ) + 2) := by dsimp [c]; ring
      cases hσ : σ i <;>
        simp only [hσ, Bool.cond_false, Bool.cond_true, PiLp.sub_apply, mem_Ioo, L] at hzi hxi ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    have hmp := (Measure.measurePreserving_sub_left volume x).restrict_image_emb
      (measurableEmbedding_subLeft x) Ω
    calc
      ∫⁻ z in O_sub n, ‖k z‖ₑ ≤ ∫⁻ z in (fun y ↦ x - y) '' Ω, ‖k z‖ₑ := lintegral_mono_set hO_img
      _ = ∫⁻ y in Ω, ‖k (x - y)‖ₑ :=
        (hmp.lintegral_comp_emb (measurableEmbedding_subLeft x) (fun z ↦ ‖k z‖ₑ)).symm
      _ = ENNReal.ofReal (∫ y in Ω, |k (x - y)|) := by
        simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm hx_int).symm
      _ ≤ ENNReal.ofReal k₁ := ENNReal.ofReal_le_ofReal hx_le
  let fseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n ↦ (O_sub n).indicator fun z ↦ ‖k z‖ₑ
  have hc_mono : Monotone c := fun m n hmn ↦ by
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    dsimp [c]; linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hmn']
  have hf_mono : ∀ z, Monotone fun n ↦ fseq n z := fun z m n hmn ↦ by
    dsimp only [fseq]
    by_cases hzm : z ∈ O_sub m
    · rw [indicator_of_mem hzm, indicator_of_mem (mem_euclideanOpenBox.mpr fun i ↦
        mem_orthant_shrunk_mono (hL i) (hc_mono hmn) (mem_euclideanOpenBox.mp hzm i))]
    · rw [indicator_of_notMem hzm]; exact zero_le
  have h_sup : (fun z ↦ ⨆ n : ℕ, fseq n z) = O.indicator fun z ↦ ‖k z‖ₑ := by
    ext z
    by_cases hzO : z ∈ O
    · rw [indicator_of_mem hzO]
      refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ z) ?_
      choose n_fn hn_fn using fun i ↦ exists_nat_mem_orthant_shrunk (mem_euclideanOpenBox.mp hzO i)
      let N_max : ℕ := Finset.univ.sup n_fn
      have hz_mem : z ∈ O_sub N_max := mem_euclideanOpenBox.mpr fun i ↦
        mem_orthant_shrunk_mono (hL i) (hc_mono (Finset.le_sup (Finset.mem_univ i))) (hn_fn i)
      exact le_iSup_of_le N_max (by simp [fseq, indicator_of_mem hz_mem])
    · rw [indicator_of_notMem hzO]
      refine le_antisymm (iSup_le fun n ↦ ?_) zero_le
      have hz_not : z ∉ O_sub n := fun hsub ↦ hzO (mem_euclideanOpenBox.mpr fun i ↦ by
        have hc_le : c n ≤ 1 := by dsimp [c]; linarith [show (0 : ℝ) < 1 / (n + 2) by positivity]
        have hm := mem_orthant_shrunk_mono (hL i) hc_le (mem_euclideanOpenBox.mp hsub i)
        simpa only [one_mul, neg_one_mul] using hm)
      simp [fseq, indicator_of_notMem hz_not]
  rw [← lintegral_indicator (isOpen_euclideanOpenBox _ _).measurableSet, ← h_sup,
    lintegral_iSup' (fun n ↦ hk.aestronglyMeasurable.eNorm.indicator
      (isOpen_euclideanOpenBox _ _).measurableSet) (ae_of_all _ hf_mono)]
  exact iSup_le fun n ↦ by
    rw [lintegral_indicator (isOpen_euclideanOpenBox _ _).measurableSet]; exact h_step n

private lemma lintegral_sub_le_two_pow_of_hasBoundedKernelSlice {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) {k₁ : ℝ}
    (hk₁ : ∀ᵐ x ∂volume.restrict (euclideanOpenBox a b),
      ∫ y in euclideanOpenBox a b, |k (x - y)| ≤ k₁) :
    ∫⁻ z in euclideanOpenBox a b - euclideanOpenBox a b, ‖k z‖ₑ ≤
      (2 ^ d : ℝ≥0∞) * ENNReal.ofReal k₁ := by
  let D := euclideanOpenBox a b - euclideanOpenBox a b
  let O : (Fin d → Bool) → Set (EuclideanSpace ℝ (Fin d)) := fun σ ↦
    euclideanOpenBox (fun i ↦ cond (σ i) (-(b i - a i)) 0) (fun i ↦ cond (σ i) 0 (b i - a i))
  let Z : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin d, {z | z i = 0}
  have hZ_lint : ∫⁻ z in Z, ‖k z‖ₑ = 0 := by
    rw [Measure.restrict_eq_zero.mpr (measure_iUnion_null measure_coord_zero_eq_zero),
      lintegral_zero_measure]
  have hD_cover : D ⊆ (⋃ σ : Fin d → Bool, O σ) ∪ Z := fun z hz ↦ by
    dsimp only [D] at hz; rw [euclideanOpenBox_sub_self_eq, mem_euclideanOpenBox] at hz
    by_cases h_zero : ∃ i : Fin d, z i = 0
    · exact Or.inr (mem_iUnion.mpr h_zero)
    · push Not at h_zero
      have h_ex_σ : ∀ i : Fin d, ∃ s : Bool,
          z i ∈ Ioo (cond s (-(b i - a i)) 0) (cond s 0 (b i - a i)) := fun i ↦ by
        rcases lt_or_gt_of_ne (h_zero i) with hneg | hpos
        · exact ⟨true, (hz i).1, hneg⟩
        · exact ⟨false, hpos, (hz i).2⟩
      choose σ hσ using h_ex_σ
      exact Or.inl (mem_iUnion.mpr ⟨σ, mem_euclideanOpenBox.mpr hσ⟩)
  have h_fin_biUnion : ∀ s : Finset (Fin d → Bool),
      ∫⁻ z in ⋃ σ ∈ s, O σ, ‖k z‖ₑ ≤ ∑ σ ∈ s, ∫⁻ z in O σ, ‖k z‖ₑ := fun s ↦ by
    refine Finset.induction_on s (by simp) fun σ s hσ ih ↦ ?_
    rw [Finset.set_biUnion_insert, Finset.sum_insert hσ]
    exact (lintegral_union_le _ _ _).trans (by gcongr)
  calc
    ∫⁻ z in D, ‖k z‖ₑ ≤ ∫⁻ z in (⋃ σ : Fin d → Bool, O σ) ∪ Z, ‖k z‖ₑ := lintegral_mono_set hD_cover
    _ ≤ (∫⁻ z in ⋃ σ : Fin d → Bool, O σ, ‖k z‖ₑ) + ∫⁻ z in Z, ‖k z‖ₑ := lintegral_union_le _ _ _
    _ = ∫⁻ z in ⋃ σ ∈ (Finset.univ : Finset (Fin d → Bool)), O σ, ‖k z‖ₑ := by simp [hZ_lint]
    _ ≤ ∑ σ ∈ (Finset.univ : Finset (Fin d → Bool)), ∫⁻ z in O σ, ‖k z‖ₑ :=
      h_fin_biUnion Finset.univ
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin d → Bool)), ENNReal.ofReal k₁ :=
      Finset.sum_le_sum fun σ _ ↦ lintegral_orthant_le_of_hasBoundedKernelSlice hab hk hk₁ σ
    _ = (2 ^ d : ℝ≥0∞) * ENNReal.ofReal k₁ := by simp [Fintype.card_fin, Fintype.card_bool]

/-- On any nonempty open box $\Omega = \prod_{i=1}^d (a_i, b_i)$ ($a_i < b_i$ for all $i$),
`MeasureTheory.HasBoundedKernelSlice` automatically upgrades to $k \in L^1(\Omega - \Omega)$. -/
theorem integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) :
    IntegrableOn k (euclideanOpenBox a b - euclideanOpenBox a b) volume := by
  refine ⟨hk.aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact (lintegral_sub_le_two_pow_of_hasBoundedKernelSlice hab hk
    hk.ae_integral_abs_le_sliceBound).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) ENNReal.ofReal_lt_top)

/-- Sharp orthant bound $\int_{z \in \Omega - \Omega} |k(z)|\,\mathrm{d}z \le 2^d k_1$ on any
nonempty open box $\Omega = \prod_{i=1}^d (a_i, b_i)$ when $k$ satisfies
`MeasureTheory.HasBoundedKernelSlice` with essential slice bound $k_1 \ge 0$. -/
theorem setIntegral_abs_sub_le_two_pow_of_hasBoundedKernelSlice {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : HasBoundedKernelSlice k (euclideanOpenBox a b)) {k₁ : ℝ} (hk₁_nn : 0 ≤ k₁)
    (hk₁ : ∀ᵐ x ∂volume.restrict (euclideanOpenBox a b),
      ∫ y in euclideanOpenBox a b, |k (x - y)| ≤ k₁) :
    ∫ z in euclideanOpenBox a b - euclideanOpenBox a b, |k z| ≤ (2 ^ d : ℝ) * k₁ := by
  have hk_int := integrableOn_sub_of_hasBoundedKernelSlice_euclideanOpenBox hab hk
  have h_enn : ENNReal.ofReal (∫ z in euclideanOpenBox a b - euclideanOpenBox a b, |k z|) ≤
      ENNReal.ofReal ((2 ^ d : ℝ) * k₁) := by
    have h_eq : ENNReal.ofReal (∫ z in euclideanOpenBox a b - euclideanOpenBox a b, |k z|) =
        ∫⁻ z in euclideanOpenBox a b - euclideanOpenBox a b, ‖k z‖ₑ := by
      simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hk_int
    rw [h_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    exact lintegral_sub_le_two_pow_of_hasBoundedKernelSlice hab hk hk₁
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hk₁_nn)).mp h_enn

end EuclideanOpenBox

section ClosureDifference

/-- For any open set $\Omega$ in a seminormed additive group, $\overline{\Omega} - \Omega =
\Omega - \Omega$. -/
theorem closure_sub_self_eq {G : Type*} [SeminormedAddCommGroup G] {Ω : Set G}
    (hΩ_open : IsOpen Ω) :
    closure Ω - Ω = Ω - Ω := by
  refine Subset.antisymm ?_ (sub_subset_sub subset_closure Subset.rfl)
  rintro z ⟨x, hx, y, hy, rfl⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open y hy
  obtain ⟨x', hx'_Ω, hx'_dist⟩ := Metric.mem_closure_iff.mp hx r hr_pos
  refine ⟨x', hx'_Ω, y + (x' - x), hr_sub ?_, by abel_nf⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm]; exact hx'_dist

end ClosureDifference

end MeasureTheory
