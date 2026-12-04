module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PointwiseProduct
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Separation.Regular
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Herz–Arsac Restriction and Extension Theorems for the Fourier Algebra `A(G)`

We prove the full Herz–Arsac restriction and near-isometric extension theorems for the Fourier
algebra `A(G)` of an arbitrary locally compact Hausdorff group `G` and any closed subgroup
`H ≤ G`, equipped with arbitrary regular left Haar measures `μG` and `μH`, directly under standard
Lean axioms (with no `SecondCountableTopology`, `SigmaFinite`, `NormalSpace`, unimodularity, or
quotient-measure assumptions):

- `PaperLib.TopologicalGroup.FourierAlgebra.exists_restrict_norm_le`: every `u ∈ A(G)` restricts
  to an element `w ∈ A(H)` with `‖w‖ ≤ ‖u‖`.
- `PaperLib.TopologicalGroup.FourierAlgebra.restrictCLM`: the resulting contractive continuous
  linear restriction map `A(G) →L[ℂ] A(H)`.
- `PaperLib.TopologicalGroup.FourierAlgebra.exists_extend_norm_le`: for every `w ∈ A(H)` and
  `ε > 0`, there exists `u ∈ A(G)` extending `w` with `‖u‖ ≤ ‖w‖ + ε`.

## Method

We use the Weil-free subgroup-averaging operator `(T_H φ)(x) = ∫_H φ(s⁻¹ x) dμ_H(s)` on
`C_c(G, ℝ)`. By compact-support Fubini (`PointwiseProduct.lean`) and left invariance of `μG`,
`T_H` satisfies the exact adjoint identity
`∫_G F(x) (T_H φ)(x) dμ_G(x) = ∫_G φ(y) (∫_H F(s y) dμ_H(s)) dμ_G(y)`
without constructing a quasi-invariant measure on `G/H` or modular functions. For restriction,
we build a nonnegative bump `β ∈ C_c(G, ℝ)` with `T_H β = 1` on `tsupport f ∪ tsupport h` and
integrate shifted `A(H)` coefficients against `β dμ_G`. For extension, we extend `f, h ∈ C_c(H, ℂ)`
to `f̃, h̃ ∈ C_c(G, ℂ)` via local compact-closure Tietze extension, modulate by `√(T_H φ)` for a
normalized bump `φ` supported in a small identity neighborhood, approximate arbitrary `w ∈ A(H)` by
finite sums of `C_c(H)` coefficients, and lift to exact extensions via a geometric series.

## References

- Carl Herz, *Harmonic synthesis for subgroups*, Ann. Inst. Fourier (Grenoble) **23** (1973),
  no. 3, 91–123, Théorème 1b. DOI: `10.5802/aif.473`.
- Gilbert Arsac, *Sur l'espace de Banach engendré par les coefficients d'une représentation
  unitaire*, Publ. Dép. Math. (Lyon) **13** (1976), no. 2, 1–101, Proposition 2.4.
- Eberhard Kaniuth and Anthony To-Ming Lau, *Fourier and Fourier-Stieltjes Algebras on Locally
  Compact Groups*, Math. Surveys Monogr., vol. 231, Amer. Math. Soc., 2018, Theorem 2.6.4.
  DOI: `10.1090/surv/231`.
-/

public section

open scoped ENNReal NNReal ComplexInnerProductSpace Topology Pointwise
open MeasureTheory Filter Topology

namespace PaperLib.TopologicalGroup.FourierAlgebra

/-! ### Subgroup-averaging operator `T_H` and its Fubini adjoint identity -/

section SubgroupAvg

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
  (H : Subgroup G) [IsClosed (H : Set G)]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]

/-- The subgroup-averaging operator `(T_H φ)(x) = ∫_H φ(s⁻¹ x) dμ_H(s)` on `C_c(G, ℝ)`. -/
noncomputable def subgroupAvg (φ : CompactlySupportedContinuousMap G ℝ) (x : G) : ℝ :=
  ∫ s : H, φ (s.1⁻¹ * x) ∂μH

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsClosed (H : Set G)] [LocallyCompactSpace H] [μH.Regular] in
private lemma subgroupAvg_mul_left (φ : CompactlySupportedContinuousMap G ℝ) (t : H) (x : G) :
    subgroupAvg H μH φ (t.1 * x) = subgroupAvg H μH φ x := by
  unfold subgroupAvg
  have hrew : ∀ s : H, φ (s.1⁻¹ * (t.1 * x)) = φ ((t⁻¹ * s).1⁻¹ * x) := fun s ↦ by
    congr 1
    simp [mul_assoc]
  simp_rw [hrew]
  exact MeasureTheory.integral_mul_left_eq_self (μ := μH) (fun s : H ↦ φ (s.1⁻¹ * x)) t⁻¹

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsClosed (H : Set G)] [LocallyCompactSpace H] [BorelSpace H]
  [μH.IsHaarMeasure] [μH.Regular] in
private lemma subgroupAvg_nonneg {φ : CompactlySupportedContinuousMap G ℝ} (hφ : ∀ y, 0 ≤ φ y)
    (x : G) : 0 ≤ subgroupAvg H μH φ x :=
  integral_nonneg fun s ↦ hφ (s.1⁻¹ * x)

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace H] [μH.Regular] in
private lemma continuous_subgroupAvg (φ : CompactlySupportedContinuousMap G ℝ) :
    Continuous (subgroupAvg H μH φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds x₀
  have hH_closed : IsClosed (H : Set G) := inferInstance
  let KH : Set H := Subtype.val ⁻¹' (V * (tsupport (φ : G → ℝ))⁻¹)
  have hKH : IsCompact KH :=
    hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (hV_comp.mul φ.hasCompactSupport.inv)
  have hcont_prod : Continuous (fun p : V × H ↦ φ (p.2.1⁻¹ * p.1.1)) :=
    φ.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).inv.mul
        (continuous_subtype_val.comp continuous_fst))
  have hsupp : ∀ (x : V) (s : H), s ∉ KH → φ (s.1⁻¹ * x.1) = 0 := fun x s hs ↦ by
    by_contra hne
    apply hs
    exact ⟨x.1, x.2, (s.1⁻¹ * x.1)⁻¹,
      Set.mem_inv.mpr (by simpa using subset_tsupport _ hne), by simp⟩
  have hcontV : Continuous (fun x : V ↦ subgroupAvg H μH φ x.1) :=
    continuous_integral_of_compact_support μH hKH hcont_prod hsupp
  exact (continuousOn_iff_continuous_domRestrict.mpr hcontV).continuousAt hV_nhds

omit [LocallyCompactSpace G] [μG.Regular] [LocallyCompactSpace H] [μH.Regular] in
private lemma integral_mul_subgroupAvg_real
    (F φ : CompactlySupportedContinuousMap G ℝ) :
    ∫ x, F x * subgroupAvg H μH φ x ∂μG =
      ∫ y, φ y * (∫ s : H, F (s.1 * y) ∂μH) ∂μG := by
  have hH_closed : IsClosed (H : Set G) := inferInstance
  let K₁ : Set G := tsupport (F : G → ℝ)
  have hK₁ : IsCompact K₁ := F.hasCompactSupport
  let K₂ : Set H := Subtype.val ⁻¹' (K₁ * (tsupport (φ : G → ℝ))⁻¹)
  have hK₂ : IsCompact K₂ :=
    hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hK₁.mul φ.hasCompactSupport.inv)
  have hstep1 : ∀ x : G, F x * subgroupAvg H μH φ x = ∫ s : H, F x * φ (s.1⁻¹ * x) ∂μH :=
    fun x ↦ (integral_const_mul (F x) _).symm
  simp_rw [hstep1]
  let g₁ : G → H → ℝ := fun x s ↦ F x * φ (s.1⁻¹ * x)
  have hg₁_cont : Continuous (Function.uncurry g₁) :=
    (F.continuous.comp continuous_fst).mul
      (φ.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst))
  have hg₁_supp : ∀ x s, x ∉ K₁ ∨ s ∉ K₂ → g₁ x s = 0 := fun x s h ↦ by
    rcases h with hx | hs
    · simp [g₁, image_eq_zero_of_notMem_tsupport hx]
    · by_cases hF : F x = 0
      · simp [g₁, hF]
      · have hφ0 : φ (s.1⁻¹ * x) = 0 := by
          by_contra hne
          exact hs ⟨x, subset_tsupport _ hF, (s.1⁻¹ * x)⁻¹,
            Set.mem_inv.mpr (by simpa using subset_tsupport _ hne), by simp⟩
        simp [g₁, hφ0]
  rw [integral_integral_swap_of_compact_support_real μG μH hK₁ hK₂ hg₁_cont hg₁_supp]
  dsimp only [g₁]
  have hshift : ∀ s : H, ∫ x : G, F x * φ (s.1⁻¹ * x) ∂μG = ∫ y : G, F (s.1 * y) * φ y ∂μG :=
    fun s ↦ by
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := μG)
        (fun x : G ↦ F x * φ (s.1⁻¹ * x)) s.1
      rw [← hinv]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp
  simp_rw [hshift]
  let g₂ : H → G → ℝ := fun s y ↦ F (s.1 * y) * φ y
  have hg₂_cont : Continuous (Function.uncurry g₂) :=
    (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
      (φ.continuous.comp continuous_snd)
  have hg₂_supp : ∀ s y, s ∉ K₂ ∨ y ∉ tsupport (φ : G → ℝ) → g₂ s y = 0 := fun s y h ↦ by
    rcases h with hs | hy
    · by_cases hφ : φ y = 0
      · simp [g₂, hφ]
      · have hF0 : F (s.1 * y) = 0 := by
          by_contra hne
          exact hs ⟨s.1 * y, subset_tsupport _ hne, y⁻¹,
            Set.mem_inv.mpr (by simpa using subset_tsupport _ hφ), by simp [mul_assoc]⟩
        simp [g₂, hF0]
    · simp [g₂, image_eq_zero_of_notMem_tsupport hy]
  rw [integral_integral_swap_of_compact_support_real μH μG hK₂ φ.hasCompactSupport hg₂_cont
    hg₂_supp]
  dsimp only [g₂]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [mul_comm (F _) (φ y)]
  exact integral_const_mul (φ y) _

omit [LocallyCompactSpace G] [μG.Regular] [LocallyCompactSpace H] [μH.Regular] in
private lemma integral_mul_subgroupAvg_complex
    (F : CompactlySupportedContinuousMap G ℂ) (φ : CompactlySupportedContinuousMap G ℝ) :
    ∫ x, F x * (subgroupAvg H μH φ x : ℂ) ∂μG =
      ∫ y, (φ y : ℂ) * (∫ s : H, F (s.1 * y) ∂μH) ∂μG := by
  have hH_closed : IsClosed (H : Set G) := inferInstance
  let K₁ : Set G := tsupport (F : G → ℂ)
  have hK₁ : IsCompact K₁ := F.hasCompactSupport
  let K₂ : Set H := Subtype.val ⁻¹' (K₁ * (tsupport (φ : G → ℝ))⁻¹)
  have hK₂ : IsCompact K₂ :=
    hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hK₁.mul φ.hasCompactSupport.inv)
  have hstep1 : ∀ x : G,
      F x * (subgroupAvg H μH φ x : ℂ) = ∫ s : H, F x * (φ (s.1⁻¹ * x) : ℂ) ∂μH := fun x ↦ by
    have hcoe : (subgroupAvg H μH φ x : ℂ) = ∫ s : H, (φ (s.1⁻¹ * x) : ℂ) ∂μH :=
      (integral_ofReal (𝕜 := ℂ) (μ := μH) (f := fun s : H ↦ φ (s.1⁻¹ * x))).symm
    rw [hcoe, ← integral_const_mul]
  simp_rw [hstep1]
  let g₁ : G → H → ℂ := fun x s ↦ F x * (φ (s.1⁻¹ * x) : ℂ)
  have hg₁_cont : Continuous (Function.uncurry g₁) :=
    (F.continuous.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp
        (φ.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_fst)))
  have hg₁_supp : ∀ x s, x ∉ K₁ ∨ s ∉ K₂ → g₁ x s = 0 := fun x s h ↦ by
    rcases h with hx | hs
    · simp [g₁, image_eq_zero_of_notMem_tsupport hx]
    · by_cases hF : F x = 0
      · simp [g₁, hF]
      · have hφ0 : φ (s.1⁻¹ * x) = 0 := by
          by_contra hne
          exact hs ⟨x, subset_tsupport _ hF, (s.1⁻¹ * x)⁻¹,
            Set.mem_inv.mpr (by simpa using subset_tsupport _ hne), by simp⟩
        simp [g₁, hφ0]
  rw [integral_integral_swap_of_compact_support μG μH hK₁ hK₂ hg₁_cont hg₁_supp]
  dsimp only [g₁]
  have hshift : ∀ s : H,
      ∫ x : G, F x * (φ (s.1⁻¹ * x) : ℂ) ∂μG = ∫ y : G, F (s.1 * y) * (φ y : ℂ) ∂μG :=
    fun s ↦ by
      have hinv := MeasureTheory.integral_mul_left_eq_self (μ := μG)
        (fun x : G ↦ F x * (φ (s.1⁻¹ * x) : ℂ)) s.1
      rw [← hinv]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp
  simp_rw [hshift]
  let g₂ : H → G → ℂ := fun s y ↦ F (s.1 * y) * (φ y : ℂ)
  have hg₂_cont : Continuous (Function.uncurry g₂) :=
    (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd)).mul
      (Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd))
  have hg₂_supp : ∀ s y, s ∉ K₂ ∨ y ∉ tsupport (φ : G → ℝ) → g₂ s y = 0 := fun s y h ↦ by
    rcases h with hs | hy
    · by_cases hφ : φ y = 0
      · simp [g₂, hφ]
      · have hF0 : F (s.1 * y) = 0 := by
          by_contra hne
          exact hs ⟨s.1 * y, subset_tsupport _ hne, y⁻¹,
            Set.mem_inv.mpr (by simpa using subset_tsupport _ hφ), by simp [mul_assoc]⟩
        simp [g₂, hF0]
    · simp [g₂, image_eq_zero_of_notMem_tsupport hy]
  rw [integral_integral_swap_of_compact_support μH μG hK₂ φ.hasCompactSupport hg₂_cont hg₂_supp]
  dsimp only [g₂]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp_rw [mul_comm (F _) (φ y : ℂ)]
  exact integral_const_mul (φ y : ℂ) _

end SubgroupAvg

/-! ### Herz–Arsac contractive restriction onto closed subgroups -/

section Restriction

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
  (H : Subgroup G) [IsClosed (H : Set G)]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace H] [μH.Regular] in
private lemma exists_cc_subgroupAvg_eq_one_on {K : Set G} (hK : IsCompact K) :
    ∃ β : CompactlySupportedContinuousMap G ℝ,
      (∀ y, 0 ≤ β y) ∧ (∀ x ∈ K, subgroupAvg H μH β x = 1) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨ψ₀, hψ₀_one, _, hψ₀_supp, hψ₀_Icc⟩ :=
      exists_continuous_one_zero_of_isCompact (X := G) (s := {(1 : G)}) (t := ∅)
        isCompact_singleton isClosed_empty (Set.disjoint_empty _)
    let ψ₀cc : CompactlySupportedContinuousMap G ℝ := ⟨ψ₀, hψ₀_supp⟩
    have hψ₀_nn : ∀ y, 0 ≤ ψ₀cc y := fun y ↦ (hψ₀_Icc y).1
    have hψ₀_at1 : ψ₀cc 1 = 1 := hψ₀_one (Set.mem_singleton 1)
    have hH_closed : IsClosed (H : Set G) := inferInstance
    have havg1_pos : 0 < subgroupAvg H μH ψ₀cc 1 := by
      let g : H → ℝ := fun s ↦ ψ₀cc (s.1⁻¹ * 1)
      have hg_cont : Continuous g :=
        ψ₀cc.continuous.comp ((continuous_subtype_val.inv).mul continuous_const)
      have hg_supp : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
            ψ₀cc.hasCompactSupport.inv) fun s hs ↦ ?_
        have hne : ψ₀cc s.1⁻¹ ≠ 0 := by simpa [g] using hs
        exact Set.mem_inv.mpr (by simpa using subset_tsupport _ hne)
      exact integral_pos_of_integrable_nonneg_ne_zero (x := (1 : H)) hg_cont
        (hg_cont.integrable_of_hasCompactSupport hg_supp) (fun s ↦ hψ₀_nn _)
        (by simp [hψ₀_at1])
    let ψ : G → CompactlySupportedContinuousMap G ℝ := fun x ↦
      ⟨⟨fun y ↦ ψ₀cc (y * x⁻¹), ψ₀cc.continuous.comp (continuous_id.mul continuous_const)⟩, by
        refine HasCompactSupport.of_support_subset_isCompact
          (ψ₀cc.hasCompactSupport.mul isCompact_singleton (t := {x})) fun y hy ↦ ?_
        exact ⟨y * x⁻¹, subset_tsupport _ hy, x, Set.mem_singleton x, by simp⟩⟩
    have hψ_nn : ∀ x y, 0 ≤ ψ x y := fun x y ↦ hψ₀_nn (y * x⁻¹)
    have hψ_pos : ∀ x : G, 0 < subgroupAvg H μH (ψ x) x := fun x ↦ by
      have heq : subgroupAvg H μH (ψ x) x = subgroupAvg H μH ψ₀cc 1 := by
        unfold subgroupAvg
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        change ψ₀cc (s.1⁻¹ * x * x⁻¹) = ψ₀cc (s.1⁻¹ * 1)
        simp [mul_assoc]
      rw [heq]; exact havg1_pos
    let U : G → Set G := fun x ↦ {z : G | 0 < subgroupAvg H μH (ψ x) z}
    have hU_open : ∀ x : G, IsOpen (U x) := fun x ↦
      isOpen_lt continuous_const (continuous_subgroupAvg H μH (ψ x))
    have hU_cov : K ⊆ ⋃ x : G, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hψ_pos x⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU_open hU_cov
    let φ₀ : CompactlySupportedContinuousMap G ℝ := ∑ x ∈ s, ψ x
    have hφ₀_eval : ∀ y : G, φ₀ y = ∑ x ∈ s, ψ x y := fun y ↦ by
      simp [φ₀]
    have hφ₀_nn : ∀ y : G, 0 ≤ φ₀ y := fun y ↦ by
      rw [hφ₀_eval]; exact Finset.sum_nonneg fun x _ ↦ hψ_nn x y
    have havg_sum : ∀ z : G,
        subgroupAvg H μH φ₀ z = ∑ x ∈ s, subgroupAvg H μH (ψ x) z := fun z ↦ by
      unfold subgroupAvg
      simp_rw [hφ₀_eval]
      refine integral_finsetSum s fun x _ ↦ ?_
      have hc : Continuous (fun t : H ↦ ψ x (t.1⁻¹ * z)) :=
        (ψ x).continuous.comp (continuous_subtype_val.inv.mul continuous_const)
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
          (isCompact_singleton.mul (ψ x).hasCompactSupport.inv (s := {z}))) fun t ht ↦ ?_
      exact ⟨z, Set.mem_singleton z, (t.1⁻¹ * z)⁻¹,
        Set.mem_inv.mpr (by simpa using subset_tsupport (ψ x : G → ℝ) ht), by simp⟩
    have hΨ₀_pos : ∀ z ∈ K, 0 < subgroupAvg H μH φ₀ z := fun z hz ↦ by
      have hmem := hs hz
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨x₀, hx₀s, hzx₀⟩ := hmem
      rw [havg_sum]
      exact Finset.sum_pos' (fun x _ ↦ subgroupAvg_nonneg H μH (hψ_nn x) z) ⟨x₀, hx₀s, hzx₀⟩
    obtain ⟨xm, hxmK, hxm_min⟩ :=
      hK.exists_isMinOn hKne (continuous_subgroupAvg H μH φ₀).continuousOn
    let c : ℝ := subgroupAvg H μH φ₀ xm
    have hc : 0 < c := hΨ₀_pos xm hxmK
    let denom : G → ℝ := fun y ↦ max (subgroupAvg H μH φ₀ y) (c / 2)
    have hdenom_cont : Continuous denom :=
      (continuous_subgroupAvg H μH φ₀).max continuous_const
    have hdenom_pos : ∀ y : G, 0 < denom y := fun y ↦
      lt_of_lt_of_le (half_pos hc) (le_max_right _ _)
    let β : CompactlySupportedContinuousMap G ℝ :=
      ⟨⟨fun y ↦ φ₀ y / denom y, φ₀.continuous.div hdenom_cont fun y ↦ (hdenom_pos y).ne'⟩,
        HasCompactSupport.of_support_subset_isCompact φ₀.hasCompactSupport fun y hy ↦ by
          refine subset_tsupport _ fun h0 ↦ hy ?_
          simp [h0]⟩
    refine ⟨β, fun y ↦ div_nonneg (hφ₀_nn y) (hdenom_pos y).le, fun x hx ↦ ?_⟩
    have hx_ge : c ≤ subgroupAvg H μH φ₀ x := hxm_min hx
    have hdenom_eq : ∀ t : H, denom (t.1⁻¹ * x) = subgroupAvg H μH φ₀ x := fun t ↦ by
      dsimp only [denom]
      have hinv : subgroupAvg H μH φ₀ (t.1⁻¹ * x) = subgroupAvg H μH φ₀ x :=
        subgroupAvg_mul_left H μH φ₀ t⁻¹ x
      rw [hinv, max_eq_left (by linarith)]
    unfold subgroupAvg
    have hrew : ∀ t : H, β (t.1⁻¹ * x) = φ₀ (t.1⁻¹ * x) / subgroupAvg H μH φ₀ x := fun t ↦ by
      change φ₀ (t.1⁻¹ * x) / denom (t.1⁻¹ * x) = _
      rw [hdenom_eq t]
    simp_rw [hrew]
    rw [integral_div]
    exact div_self (hΨ₀_pos x hx).ne'
  · refine ⟨0, fun _ ↦ le_rfl, fun x hx ↦ False.elim (hKne ⟨x, hx⟩)⟩

private def rightShiftSubgroup (f : CompactlySupportedContinuousMap G ℂ) (y : G) :
    CompactlySupportedContinuousMap H ℂ :=
  ⟨⟨fun s : H ↦ f (s.1 * y),
    f.continuous.comp (continuous_subtype_val.mul continuous_const)⟩, by
    have hH_closed : IsClosed (H : Set G) := inferInstance
    refine HasCompactSupport.of_support_subset_isCompact
      (hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
        (f.hasCompactSupport.mul isCompact_singleton (t := {y⁻¹}))) fun s hs ↦ ?_
    exact ⟨s.1 * y, subset_tsupport _ hs, y⁻¹, Set.mem_singleton y⁻¹, by simp⟩⟩

omit [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace H] [μH.Regular] in
private lemma continuous_ccToLp_subgroup_right_shift
    (f : CompactlySupportedContinuousMap G ℂ) :
    Continuous (fun y : G ↦ ccToLp μH (rightShiftSubgroup H f y)) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds y₀
  have hH_closed : IsClosed (H : Set G) := inferInstance
  let KH : Set H := Subtype.val ⁻¹' (tsupport (f : G → ℂ) * V⁻¹)
  have hKH : IsCompact KH :=
    hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (f.hasCompactSupport.mul hV_comp.inv)
  have hKH_fin : μH KH < ⊤ := hKH.measure_lt_top
  let mK : ℝ := (μH KH).toReal
  have hmK : 0 ≤ mK := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (Real.sqrt mK + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hcover : ∀ s : KH, ∃ U ∈ 𝓝 y₀, ∃ W ∈ 𝓝 s,
      ∀ y ∈ U, ∀ s' : KH, s' ∈ W → ‖f (s'.1.1 * y) - f (s'.1.1 * y₀)‖ < δ := fun s ↦ by
    have hcont : Continuous (fun p : G × KH ↦ f (p.2.1.1 * p.1)) :=
      f.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).mul
          continuous_fst)
    have h1 : ∀ᶠ p : G × KH in 𝓝 (y₀, s),
        dist (f (p.2.1.1 * p.1)) (f (s.1.1 * y₀)) < δ / 2 :=
      (hcont.continuousAt (x := (y₀, s))).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hδ))
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
    obtain ⟨U, hU, W, hW, hUW⟩ := h1
    refine ⟨{y | U y}, hU, {s' | W s'}, hW, fun y hy s' hs' ↦ ?_⟩
    have hsy : ‖f (s'.1.1 * y) - f (s.1.1 * y₀)‖ < δ / 2 := by
      simpa [dist_eq_norm] using hUW hy hs'
    have hsy0 : ‖f (s'.1.1 * y₀) - f (s.1.1 * y₀)‖ < δ / 2 := by
      simpa [dist_eq_norm] using hUW (mem_of_mem_nhds hU) hs'
    calc ‖f (s'.1.1 * y) - f (s'.1.1 * y₀)‖
        = ‖(f (s'.1.1 * y) - f (s.1.1 * y₀)) - (f (s'.1.1 * y₀) - f (s.1.1 * y₀))‖ := by ring_nf
      _ ≤ ‖f (s'.1.1 * y) - f (s.1.1 * y₀)‖ + ‖f (s'.1.1 * y₀) - f (s.1.1 * y₀)‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hsy hsy0
      _ = δ := add_halves δ
  choose U hU W hW hUW using hcover
  have _ : CompactSpace KH := isCompact_iff_compactSpace.mp hKH
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover W (fun s _ ↦ hW s)
  have hU_mem : (V ∩ ⋂ s ∈ t, U s) ∈ 𝓝 y₀ :=
    Filter.inter_mem hV_nhds ((Filter.biInter_finset_mem t).mpr fun s _ ↦ hU s)
  refine Filter.mem_of_superset hU_mem fun y ⟨hyV, hyU⟩ ↦ ?_
  change dist (ccToLp μH (rightShiftSubgroup H f y)) (ccToLp μH (rightShiftSubgroup H f y₀)) < ε
  rw [dist_eq_norm, ccToLp_sub]
  have hsq := cc_lp_norm_sq_eq_integral μH (rightShiftSubgroup H f y - rightShiftSubgroup H f y₀)
  have hbound :
      ∫ s : H, ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2 ∂μH ≤
        mK * δ ^ 2 := by
    have hzero : ∀ s ∉ KH,
        ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2 = 0 := fun s hs ↦ by
      have hy1 : f (s.1 * y) = 0 := by
        by_contra hne
        exact hs ⟨s.1 * y, subset_tsupport _ hne, y⁻¹, Set.mem_inv.mpr (by simpa using hyV),
          by simp⟩
      have hy0 : f (s.1 * y₀) = 0 := by
        by_contra hne
        exact hs ⟨s.1 * y₀, subset_tsupport _ hne, y₀⁻¹,
          Set.mem_inv.mpr (by simpa using mem_of_mem_nhds hV_nhds), by simp⟩
      change ‖f (s.1 * y) - f (s.1 * y₀)‖ ^ 2 = 0
      simp [hy1, hy0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := KH) hzero]
    have hpt : ∀ s ∈ KH,
        ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2 ≤ δ ^ 2 := fun s hs ↦ by
      have hsu : (⟨s, hs⟩ : KH) ∈ ⋃ s₀ ∈ t, W s₀ := ht.2 (Set.mem_univ _)
      rw [Set.mem_iUnion₂] at hsu
      obtain ⟨s₀, hs₀t, hsW⟩ := hsu
      have hlt := (hUW s₀ y (Set.mem_iInter₂.mp hyU s₀ hs₀t) ⟨s, hs⟩ hsW).le
      exact pow_le_pow_left₀ (norm_nonneg _) hlt 2
    have hint_sq :
        Integrable (fun s : H ↦
          ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2) μH :=
      ((rightShiftSubgroup H f y - rightShiftSubgroup H f y₀).continuous.norm.pow
        2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (rightShiftSubgroup H f y - rightShiftSubgroup H f y₀).hasCompactSupport fun s hs ↦
          subset_tsupport _ fun h0 ↦ hs (by
            change ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2 = 0
            rw [h0]; simp))
    calc ∫ s in KH, ‖(rightShiftSubgroup H f y - rightShiftSubgroup H f y₀) s‖ ^ 2 ∂μH
        ≤ ∫ _ in KH, δ ^ 2 ∂μH :=
          setIntegral_mono_on hint_sq.integrableOn (integrableOn_const hKH_fin.ne)
            hKH.isClosed.measurableSet hpt
      _ = mK * δ ^ 2 := by simp [mK, Measure.real]
  have hnorm_le :
      ‖ccToLp μH (rightShiftSubgroup H f y - rightShiftSubgroup H f y₀)‖ ≤
        Real.sqrt mK * δ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    refine (Real.sqrt_le_sqrt hbound).trans_eq ?_
    rw [Real.sqrt_mul hmK, Real.sqrt_sq hδ.le]
  have hlt : Real.sqrt mK * δ < ε := by
    have h1 : Real.sqrt mK < Real.sqrt mK + 1 := by linarith
    calc Real.sqrt mK * δ
        < (Real.sqrt mK + 1) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact lt_of_le_of_lt hnorm_le hlt

private theorem exists_restrict_coeff_cc (f h : CompactlySupportedContinuousMap G ℂ) :
    ∃ w : FourierAlgebra H μH,
      (∀ t : H, w t = coeff μG (ccToLp μG f) (ccToLp μG h) t.1) ∧
      ‖w‖ ≤ ‖ccToLp μG f‖ * ‖ccToLp μG h‖ := by
  let K : Set G := tsupport (f : G → ℂ) ∪ tsupport (h : G → ℂ)
  have hK : IsCompact K := f.hasCompactSupport.union h.hasCompactSupport
  obtain ⟨β, hβ_nn, hβ_one⟩ := exists_cc_subgroupAvg_eq_one_on H μH hK
  let ξy : G → CompactlySupportedContinuousMap H ℂ := rightShiftSubgroup H f
  let ηy : G → CompactlySupportedContinuousMap H ℂ := rightShiftSubgroup H h
  let ξLp : G → Lp ℂ 2 μH := fun y ↦ ccToLp μH (ξy y)
  let ηLp : G → Lp ℂ 2 μH := fun y ↦ ccToLp μH (ηy y)
  have hξ_cont : Continuous ξLp := continuous_ccToLp_subgroup_right_shift H μH f
  have hη_cont : Continuous ηLp := continuous_ccToLp_subgroup_right_shift H μH h
  let Φ : G → FourierAlgebra H μH := fun y ↦ (β y : ℂ) • coeff μH (ξLp y) (ηLp y)
  have hΦ_cont : Continuous Φ :=
    (Complex.continuous_ofReal.comp β.continuous).smul
      ((continuous_coeff μH).comp (hξ_cont.prodMk hη_cont))
  have hΦ_supp : HasCompactSupport Φ :=
    HasCompactSupport.of_support_subset_isCompact β.hasCompactSupport fun y hy ↦
      subset_tsupport _ fun h0 ↦ hy (by simp [Φ, h0])
  have hΦ_int : Integrable Φ μG := hΦ_cont.integrable_of_hasCompactSupport hΦ_supp
  refine ⟨∫ y, Φ y ∂μG, ?_, ?_⟩
  · intro t
    rw [← evalCLM_apply μH t, ← (evalCLM μH t).integral_comp_comm hΦ_int]
    let F : CompactlySupportedContinuousMap G ℂ :=
      ⟨⟨fun x ↦ starRingEnd ℂ (h x) * f (t.1⁻¹ * x),
        (Complex.continuous_conj.comp h.continuous).mul
          (f.continuous.comp (continuous_const.mul continuous_id))⟩,
        HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport fun x hx ↦
          subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
    have heval : ∀ y : G,
        evalCLM μH t (Φ y) = (β y : ℂ) * ∫ s : H, F (s.1 * y) ∂μH := fun y ↦ by
      rw [evalCLM_apply]
      change (β y : ℂ) * coeff μH (ξLp y) (ηLp y) t = _
      rw [cc_leftRegularCoeff_eq_integral μH (ξy y) (ηy y) t]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      change starRingEnd ℂ (h (s.1 * y)) * f ((t⁻¹ * s).1 * y) =
        starRingEnd ℂ (h (s.1 * y)) * f (t.1⁻¹ * (s.1 * y))
      simp [mul_assoc]
    simp_rw [heval]
    rw [← integral_mul_subgroupAvg_complex μG H μH F β]
    change _ = coeff μG (ccToLp μG f) (ccToLp μG h) t.1
    rw [cc_leftRegularCoeff_eq_integral μG f h t.1]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (h : G → ℂ)
    · have hxK : x ∈ K := Or.inr hx
      rw [hβ_one x hxK, Complex.ofReal_one, mul_one]
      rfl
    · have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport hx
      change (starRingEnd ℂ (h x) * f (t.1⁻¹ * x)) * _ = starRingEnd ℂ (h x) * f (t.1⁻¹ * x)
      simp [hh0]
  · have hstep1 : ‖∫ y, Φ y ∂μG‖ ≤ ∫ y, β y * (‖ξLp y‖ * ‖ηLp y‖) ∂μG := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_cont : Continuous (fun y ↦ β y * (‖ξLp y‖ * ‖ηLp y‖)) :=
        β.continuous.mul (hξ_cont.norm.mul hη_cont.norm)
      have hdom_supp : HasCompactSupport (fun y ↦ β y * (‖ξLp y‖ * ‖ηLp y‖)) :=
        HasCompactSupport.of_support_subset_isCompact β.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0])
      refine integral_mono hΦ_int.norm (hdom_cont.integrable_of_hasCompactSupport hdom_supp)
        fun y ↦ ?_
      dsimp only [Φ]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hβ_nn y)]
      exact mul_le_mul_of_nonneg_left (norm_coeff_le (ξLp y) (ηLp y)) (hβ_nn y)
    let a : G → ℝ := fun y ↦ Real.sqrt (β y) * ‖ξLp y‖
    let b : G → ℝ := fun y ↦ Real.sqrt (β y) * ‖ηLp y‖
    have hab_eq : ∀ y : G, β y * (‖ξLp y‖ * ‖ηLp y‖) = a y * b y := fun y ↦ by
      dsimp only [a, b]
      calc β y * (‖ξLp y‖ * ‖ηLp y‖)
          = (Real.sqrt (β y) * Real.sqrt (β y)) * (‖ξLp y‖ * ‖ηLp y‖) := by
            rw [Real.mul_self_sqrt (hβ_nn y)]
        _ = (Real.sqrt (β y) * ‖ξLp y‖) * (Real.sqrt (β y) * ‖ηLp y‖) := by ring
    have ha2_eq : ∀ y : G, a y ^ 2 = β y * ‖ξLp y‖ ^ 2 := fun y ↦ by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (hβ_nn y)]
    have hb2_eq : ∀ y : G, b y ^ 2 = β y * ‖ηLp y‖ ^ 2 := fun y ↦ by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (hβ_nn y)]
    have ha2_int : Integrable (fun y ↦ a y ^ 2) μG := by
      simp_rw [ha2_eq]
      exact (β.continuous.mul (hξ_cont.norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact β.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    have hb2_int : Integrable (fun y ↦ b y ^ 2) μG := by
      simp_rw [hb2_eq]
      exact (β.continuous.mul (hη_cont.norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact β.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    have hab_int : Integrable (fun y ↦ a y * b y) μG := by
      simp_rw [← hab_eq]
      exact (β.continuous.mul (hξ_cont.norm.mul hη_cont.norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact β.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    have hA_val : ∫ y, a y ^ 2 ∂μG = ‖ccToLp μG f‖ ^ 2 := by
      simp_rw [ha2_eq]
      let Ff : CompactlySupportedContinuousMap G ℝ :=
        ⟨⟨fun x ↦ ‖f x‖ ^ 2, f.continuous.norm.pow 2⟩,
          HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx ↦
            subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
      have hinner : ∀ y : G, ‖ξLp y‖ ^ 2 = ∫ s : H, Ff (s.1 * y) ∂μH := fun y ↦
        cc_lp_norm_sq_eq_integral μH (ξy y)
      simp_rw [hinner]
      rw [← integral_mul_subgroupAvg_real μG H μH Ff β, cc_lp_norm_sq_eq_integral μG f]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (f : G → ℂ)
      · rw [hβ_one x (Or.inl hx), mul_one]; rfl
      · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        change ‖f x‖ ^ 2 * _ = ‖f x‖ ^ 2
        simp [hf0]
    have hB_val : ∫ y, b y ^ 2 ∂μG = ‖ccToLp μG h‖ ^ 2 := by
      simp_rw [hb2_eq]
      let Fh : CompactlySupportedContinuousMap G ℝ :=
        ⟨⟨fun x ↦ ‖h x‖ ^ 2, h.continuous.norm.pow 2⟩,
          HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport fun x hx ↦
            subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
      have hinner : ∀ y : G, ‖ηLp y‖ ^ 2 = ∫ s : H, Fh (s.1 * y) ∂μH := fun y ↦
        cc_lp_norm_sq_eq_integral μH (ηy y)
      simp_rw [hinner]
      rw [← integral_mul_subgroupAvg_real μG H μH Fh β, cc_lp_norm_sq_eq_integral μG h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (h : G → ℂ)
      · rw [hβ_one x (Or.inr hx), mul_one]; rfl
      · have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport hx
        change ‖h x‖ ^ 2 * _ = ‖h x‖ ^ 2
        simp [hh0]
    refine hstep1.trans ?_
    simp_rw [hab_eq]
    refine (real_integral_mul_le_sqrt_mul_sqrt μG ha2_int hb2_int hab_int).trans_eq ?_
    rw [hA_val, hB_val, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private theorem exists_restrict_coeff (ξ η : Lp ℂ 2 μG) :
    ∃ w : FourierAlgebra H μH,
      (∀ t : H, w t = coeff μG ξ η t.1) ∧ ‖w‖ ≤ ‖ξ‖ * ‖η‖ := by
  have happrox : ∀ n : ℕ, ∃ f h : CompactlySupportedContinuousMap G ℂ,
      ‖ξ - ccToLp μG f‖ < 1 / (n + 1 : ℝ) ∧ ‖η - ccToLp μG h‖ < 1 / (n + 1 : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨f, hf⟩ := exists_cc_norm_sub_lt ξ hpos
    obtain ⟨h, hh⟩ := exists_cc_norm_sub_lt η hpos
    exact ⟨f, h, hf, hh⟩
  choose f h hf hh using happrox
  let wseq : ℕ → FourierAlgebra H μH := fun n ↦
    (exists_restrict_coeff_cc μG H μH (f n) (h n)).choose
  have hw_eval : ∀ n (t : H),
      wseq n t = coeff μG (ccToLp μG (f n)) (ccToLp μG (h n)) t.1 := fun n t ↦
    (exists_restrict_coeff_cc μG H μH (f n) (h n)).choose_spec.1 t
  have hw_norm : ∀ n, ‖wseq n‖ ≤ ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h n)‖ := fun n ↦
    (exists_restrict_coeff_cc μG H μH (f n) (h n)).choose_spec.2
  have hf_le : ∀ n, ‖ccToLp μG (f n)‖ ≤ ‖ξ‖ + 1 / (n + 1 : ℝ) := fun n ↦ by
    have h1 : ‖ccToLp μG (f n)‖ ≤ ‖ξ‖ + ‖ξ - ccToLp μG (f n)‖ := by
      calc ‖ccToLp μG (f n)‖ = ‖ξ - (ξ - ccToLp μG (f n))‖ := by abel_nf
        _ ≤ ‖ξ‖ + ‖ξ - ccToLp μG (f n)‖ := norm_sub_le _ _
    linarith [hf n]
  have hh_le : ∀ n, ‖ccToLp μG (h n)‖ ≤ ‖η‖ + 1 / (n + 1 : ℝ) := fun n ↦ by
    have h1 : ‖ccToLp μG (h n)‖ ≤ ‖η‖ + ‖η - ccToLp μG (h n)‖ := by
      calc ‖ccToLp μG (h n)‖ = ‖η - (η - ccToLp μG (h n))‖ := by abel_nf
        _ ≤ ‖η‖ + ‖η - ccToLp μG (h n)‖ := norm_sub_le _ _
    linarith [hh n]
  have hdiff_bound : ∀ m n : ℕ,
      ‖wseq m - wseq n‖ ≤
        ‖ccToLp μG (f m) - ccToLp μG (f n)‖ * ‖ccToLp μG (h m)‖ +
        ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h m) - ccToLp μG (h n)‖ := fun m n ↦ by
    obtain ⟨w₁, hw₁_ev, hw₁_nm⟩ := exists_restrict_coeff_cc μG H μH (f m - f n) (h m)
    obtain ⟨w₂, hw₂_ev, hw₂_nm⟩ := exists_restrict_coeff_cc μG H μH (f n) (h m - h n)
    have hEq : wseq m - wseq n = w₁ + w₂ := by
      apply FourierAlgebra.ext
      ext t
      change wseq m t - wseq n t = w₁ t + w₂ t
      rw [hw_eval m t, hw_eval n t, hw₁_ev t, hw₂_ev t, ← ccToLp_sub, ← ccToLp_sub]
      simp only [coeff_apply, map_sub, inner_sub_right, inner_sub_left]
      ring
    rw [hEq]
    calc ‖w₁ + w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_add_le w₁ w₂
      _ ≤ ‖ccToLp μG (f m - f n)‖ * ‖ccToLp μG (h m)‖ +
          ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h m - h n)‖ := add_le_add hw₁_nm hw₂_nm
      _ = ‖ccToLp μG (f m) - ccToLp μG (f n)‖ * ‖ccToLp μG (h m)‖ +
          ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h m) - ccToLp μG (h n)‖ := by
        rw [← ccToLp_sub, ← ccToLp_sub]
  have hcauchy : CauchySeq wseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := ‖ξ‖ + ‖η‖ + 2
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * M / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : (1 : ℝ) / (m + 1 : ℝ) < ε / (8 * M) := by
      have hm_pos : (0 : ℝ) < m + 1 := by positivity
      have hNm : (8 * M / ε) < m + 1 := by
        have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      rw [div_lt_div_iff₀ hm_pos (by positivity)]
      have := (div_lt_iff₀ hε).mp hNm
      linarith
    have hn1 : (1 : ℝ) / (n + 1 : ℝ) < ε / (8 * M) := by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hNn : (8 * M / ε) < n + 1 := by
        have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        linarith
      rw [div_lt_div_iff₀ hn_pos (by positivity)]
      have := (div_lt_iff₀ hε).mp hNn
      linarith
    have hf_diff : ‖ccToLp μG (f m) - ccToLp μG (f n)‖ < ε / (4 * M) := by
      calc ‖ccToLp μG (f m) - ccToLp μG (f n)‖
          = ‖(ξ - ccToLp μG (f n)) - (ξ - ccToLp μG (f m))‖ := by abel_nf
        _ ≤ ‖ξ - ccToLp μG (f n)‖ + ‖ξ - ccToLp μG (f m)‖ := norm_sub_le _ _
        _ < 1 / (n + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_lt_add (hf n) (hf m)
        _ < ε / (8 * M) + ε / (8 * M) := add_lt_add hn1 hm1
        _ = ε / (4 * M) := by field_simp; ring
    have hh_diff : ‖ccToLp μG (h m) - ccToLp μG (h n)‖ < ε / (4 * M) := by
      calc ‖ccToLp μG (h m) - ccToLp μG (h n)‖
          = ‖(η - ccToLp μG (h n)) - (η - ccToLp μG (h m))‖ := by abel_nf
        _ ≤ ‖η - ccToLp μG (h n)‖ + ‖η - ccToLp μG (h m)‖ := norm_sub_le _ _
        _ < 1 / (n + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_lt_add (hh n) (hh m)
        _ < ε / (8 * M) + ε / (8 * M) := add_lt_add hn1 hm1
        _ = ε / (4 * M) := by field_simp; ring
    have hhm_M : ‖ccToLp μG (h m)‖ ≤ M := by
      have h1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hh_le m, norm_nonneg ξ]
    have hfn_M : ‖ccToLp μG (f n)‖ ≤ M := by
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith [hf_le n, norm_nonneg η]
    rw [dist_eq_norm]
    calc ‖wseq m - wseq n‖
        ≤ ‖ccToLp μG (f m) - ccToLp μG (f n)‖ * ‖ccToLp μG (h m)‖ +
          ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h m) - ccToLp μG (h n)‖ := hdiff_bound m n
      _ ≤ (ε / (4 * M)) * M + M * (ε / (4 * M)) := by
        have h1 : ‖ccToLp μG (f m) - ccToLp μG (f n)‖ * ‖ccToLp μG (h m)‖ ≤
            (ε / (4 * M)) * M :=
          mul_le_mul hf_diff.le hhm_M (norm_nonneg _) (by positivity)
        have h2 : ‖ccToLp μG (f n)‖ * ‖ccToLp μG (h m) - ccToLp μG (h n)‖ ≤
            M * (ε / (4 * M)) :=
          mul_le_mul hfn_M hh_diff.le (norm_nonneg _) hM.le
        linarith
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, ?_, ?_⟩
  · intro t
    have h1 : Tendsto (fun n ↦ wseq n t) atTop (𝓝 (w t)) := by
      simpa only [Function.comp_def, evalCLM_apply] using
        (evalCLM μH t).continuous.continuousAt.tendsto.comp hw_lim
    have h2 : Tendsto (fun n ↦ coeff μG (ccToLp μG (f n)) (ccToLp μG (h n)) t.1)
        atTop (𝓝 (coeff μG ξ η t.1)) := by
      have hf_lim : Tendsto (fun n ↦ ccToLp μG (f n)) atTop (𝓝 ξ) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [norm_sub_rev]; exact (hf n).le
      have hh_lim : Tendsto (fun n ↦ ccToLp μG (h n)) atTop (𝓝 η) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [norm_sub_rev]; exact (hh n).le
      have hc := (((evalCLM μG t.1).continuous.comp
        (continuous_coeff μG)).continuousAt (x := (ξ, η))).tendsto
      simpa only [Function.comp_def, evalCLM_apply] using hc.comp (hf_lim.prodMk_nhds hh_lim)
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hw_eval n t).symm)
  · have hlim_norm : Tendsto (fun n ↦ ‖wseq n‖) atTop (𝓝 ‖w‖) := hw_lim.norm
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (‖ξ‖ + 1 / (n + 1 : ℝ)) * (‖η‖ + 1 / (n + 1 : ℝ)))
        atTop (𝓝 (‖ξ‖ * ‖η‖)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ‖ξ‖ + 1 / (n + 1 : ℝ)) atTop (𝓝 (‖ξ‖ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ ‖η‖ + 1 / (n + 1 : ℝ)) atTop (𝓝 (‖η‖ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.mul h2
    exact le_of_tendsto_of_tendsto hlim_norm hlim_rhs (Eventually.of_forall fun n ↦
      (hw_norm n).trans (mul_le_mul (hf_le n) (hh_le n) (norm_nonneg _) (by positivity)))

/-- **Herz–Arsac contractive restriction onto closed subgroups**: for any locally compact Hausdorff
group `G` with regular left Haar measure `μG`, closed subgroup `H ≤ G` with regular left Haar
measure `μH`, and `u ∈ A(G)`, there exists `w ∈ A(H)` restricting `u` with `‖w‖ ≤ ‖u‖`. -/
theorem exists_restrict_norm_le (u : FourierAlgebra G μG) :
    ∃ w : FourierAlgebra H μH, (∀ h : H, w h = u h.1) ∧ ‖w‖ ≤ ‖u‖ := by
  have happrox_eps : ∀ ε : ℝ, 0 < ε →
      ∃ w : FourierAlgebra H μH, (∀ h : H, w h = u h.1) ∧ ‖w‖ ≤ ‖u‖ + ε := fun ε hε ↦ by
    obtain ⟨ξ, η, hsum, hsumm, hlt⟩ :=
      exists_hasSum_coeff_of_norm_lt u (by linarith : ‖u‖ < ‖u‖ + ε)
    let wterm : ℕ → FourierAlgebra H μH := fun n ↦
      (exists_restrict_coeff μG H μH (ξ n) (η n)).choose
    have hw_eval : ∀ n (h : H), wterm n h = coeff μG (ξ n) (η n) h.1 := fun n h ↦
      (exists_restrict_coeff μG H μH (ξ n) (η n)).choose_spec.1 h
    have hw_norm : ∀ n, ‖wterm n‖ ≤ ‖ξ n‖ * ‖η n‖ := fun n ↦
      (exists_restrict_coeff μG H μH (ξ n) (η n)).choose_spec.2
    have hwsumm : Summable wterm := Summable.of_norm_bounded hsumm hw_norm
    have hwsumm_norm : Summable (fun n ↦ ‖wterm n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hw_norm hsumm
    refine ⟨∑' n, wterm n, ?_, ?_⟩
    · intro h
      have h1 : HasSum (fun n ↦ wterm n h) ((∑' n, wterm n) h) := by
        simpa only [Function.comp_def, evalCLM_apply] using
          hwsumm.hasSum.map (evalCLM μH h) (evalCLM μH h).continuous
      have h2 : HasSum (fun n ↦ coeff μG (ξ n) (η n) h.1) (u h.1) := by
        simpa only [Function.comp_def, evalCLM_apply] using
          hsum.map (evalCLM μG h.1) (evalCLM μG h.1).continuous
      exact h1.unique (h2.congr_fun fun n ↦ hw_eval n h)
    · calc ‖∑' n, wterm n‖
          ≤ ∑' n, ‖wterm n‖ := norm_tsum_le_tsum_norm hwsumm_norm
        _ ≤ ∑' n, ‖ξ n‖ * ‖η n‖ := hwsumm_norm.tsum_le_tsum hw_norm hsumm
        _ ≤ ‖u‖ + ε := hlt.le
  obtain ⟨w, hw_ev, _⟩ := happrox_eps 1 zero_lt_one
  refine ⟨w, hw_ev, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨w', hw'_ev, hw'_nm⟩ := happrox_eps ε hε
  have heq : w = w' := by
    apply FourierAlgebra.ext
    ext h
    change w h = w' h
    rw [hw_ev h, hw'_ev h]
  rwa [heq]

/-- The contractive continuous linear restriction map `A(G) →L[ℂ] A(H)` onto a closed subgroup. -/
noncomputable def restrictCLM : FourierAlgebra G μG →L[ℂ] FourierAlgebra H μH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (exists_restrict_norm_le μG H μH u).choose
      map_add' := fun u v ↦ by
        apply FourierAlgebra.ext
        ext h
        change (exists_restrict_norm_le μG H μH (u + v)).choose h =
          (exists_restrict_norm_le μG H μH u).choose h +
          (exists_restrict_norm_le μG H μH v).choose h
        rw [(exists_restrict_norm_le μG H μH (u + v)).choose_spec.1 h,
          (exists_restrict_norm_le μG H μH u).choose_spec.1 h,
          (exists_restrict_norm_le μG H μH v).choose_spec.1 h]
        rfl
      map_smul' := fun c u ↦ by
        apply FourierAlgebra.ext
        ext h
        change (exists_restrict_norm_le μG H μH (c • u)).choose h =
          c * (exists_restrict_norm_le μG H μH u).choose h
        rw [(exists_restrict_norm_le μG H μH (c • u)).choose_spec.1 h,
          (exists_restrict_norm_le μG H μH u).choose_spec.1 h]
        rfl }
    1 fun u ↦ by
      rw [one_mul]
      exact (exists_restrict_norm_le μG H μH u).choose_spec.2

/-- Pointwise evaluation of `restrictCLM`. -/
theorem restrictCLM_apply (u : FourierAlgebra G μG) (h : H) :
    restrictCLM μG H μH u h = u h.1 :=
  (exists_restrict_norm_le μG H μH u).choose_spec.1 h

/-- Contractivity of `restrictCLM`. -/
theorem norm_restrictCLM_le (u : FourierAlgebra G μG) :
    ‖restrictCLM μG H μH u‖ ≤ ‖u‖ :=
  (exists_restrict_norm_le μG H μH u).choose_spec.2

end Restriction

/-! ### Herz–Arsac near-isometric extension from closed subgroups -/

section Extension

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
  (H : Subgroup G) [IsClosed (H : Set G)]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] in
private lemma exists_cc_extend (f : CompactlySupportedContinuousMap H ℂ) :
    ∃ fExt : CompactlySupportedContinuousMap G ℂ, ∀ s : H, fExt s.1 = f s := by
  classical
  have hH_closed : IsClosed (H : Set G) := inferInstance
  let K : Set G := Subtype.val '' tsupport (f : H → ℂ)
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  obtain ⟨U, hU_open, hKU, _, hN_comp⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (Set.subset_univ K)
  let N := closure U
  have _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp
  let S₁ : Set N := {x : N | x.1 ∈ (H : Set G)}
  let S₂ : Set N := {x : N | x.1 ∈ frontier U}
  have hS₁_closed : IsClosed S₁ := hH_closed.preimage continuous_subtype_val
  have hS₂_closed : IsClosed S₂ := isClosed_frontier.preimage continuous_subtype_val
  let S : Set N := S₁ ∪ S₂
  have hS_closed : IsClosed S := hS₁_closed.union hS₂_closed
  let g : N → ℂ := fun x ↦ if hx : x.1 ∈ (H : Set G) then f ⟨x.1, hx⟩ else 0
  have hg_zero_S₂ : ∀ x ∈ S₂, g x = 0 := fun x hx ↦ by
    dsimp only [g]
    split_ifs with hH
    · have hnotU : x.1 ∉ U := by
        have hfr : x.1 ∈ closure U \ interior U := hx
        rw [hU_open.interior_eq] at hfr
        exact hfr.2
      have hnotK : x.1 ∉ K := fun hmem ↦ hnotU (hKU hmem)
      have hnotSupp : (⟨x.1, hH⟩ : H) ∉ tsupport (f : H → ℂ) := fun hmem ↦
        hnotK ⟨⟨x.1, hH⟩, hmem, rfl⟩
      exact image_eq_zero_of_notMem_tsupport hnotSupp
    · rfl
  have hg_contOn_S : ContinuousOn g S := by
    rw [continuousOn_union_iff_of_isClosed hS₁_closed hS₂_closed]
    refine ⟨?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun x : S₁ ↦ f ⟨x.1.1, x.2⟩) :=
        f.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ x.2)
      refine hcont.congr fun x ↦ ?_
      change f ⟨x.1.1, x.2⟩ = g x.1
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd x.2 h
    · exact continuousOn_const.congr fun x hx ↦ hg_zero_S₂ x hx
  let gre : C(S, ℝ) :=
    ⟨fun x ↦ (g x.1).re, Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp
      hg_contOn_S)⟩
  let gim : C(S, ℝ) :=
    ⟨fun x ↦ (g x.1).im, Complex.continuous_im.comp (continuousOn_iff_continuous_domRestrict.mp
      hg_contOn_S)⟩
  obtain ⟨Gre, _, hGre_eq⟩ := gre.exists_restrict_eq_forall_mem_of_closed
    (t := Set.univ) (fun _ ↦ Set.mem_univ _) Set.univ_nonempty hS_closed
  obtain ⟨Gim, _, hGim_eq⟩ := gim.exists_restrict_eq_forall_mem_of_closed
    (t := Set.univ) (fun _ ↦ Set.mem_univ _) Set.univ_nonempty hS_closed
  let GN : C(N, ℂ) :=
    ⟨fun x ↦ (Gre x : ℂ) + (Gim x : ℂ) * Complex.I,
      (Complex.continuous_ofReal.comp Gre.continuous).add
        ((Complex.continuous_ofReal.comp Gim.continuous).mul continuous_const)⟩
  have hGN_eq_S : ∀ (x : N) (hx : x ∈ S), GN x = g x := fun x hx ↦ by
    have h1 : Gre x = (g x).re := by
      have := congrArg (fun φ : C(S, ℝ) ↦ φ ⟨x, hx⟩) hGre_eq
      exact this
    have h2 : Gim x = (g x).im := by
      have := congrArg (fun φ : C(S, ℝ) ↦ φ ⟨x, hx⟩) hGim_eq
      exact this
    change (Gre x : ℂ) + (Gim x : ℂ) * Complex.I = g x
    rw [h1, h2, Complex.re_add_im]
  let ftilde : G → ℂ := fun y ↦ if hy : y ∈ closure U then GN ⟨y, hy⟩ else 0
  have hftilde_zero_Uc : ∀ y ∈ Uᶜ, ftilde y = 0 := fun y hy ↦ by
    dsimp only [ftilde]
    split_ifs with hcl
    · have hy_fr : y ∈ frontier U := by
        rw [frontier, hU_open.interior_eq]
        exact ⟨hcl, hy⟩
      have hy_S₂ : (⟨y, hcl⟩ : N) ∈ S₂ := hy_fr
      rw [hGN_eq_S ⟨y, hcl⟩ (Or.inr hy_S₂)]
      exact hg_zero_S₂ ⟨y, hcl⟩ hy_S₂
    · rfl
  have hftilde_cont : Continuous ftilde := by
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set G) = closure U ∪ Uᶜ := by
      ext y
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hy : y ∈ U
      · exact Or.inl (subset_closure hy)
      · exact Or.inr hy
    rw [huniv, continuousOn_union_iff_of_isClosed isClosed_closure hU_open.isClosed_compl]
    refine ⟨?_, continuousOn_const.congr fun y hy ↦ hftilde_zero_Uc y hy⟩
    rw [continuousOn_iff_continuous_domRestrict]
    refine GN.continuous.congr fun y ↦ ?_
    change GN y = ftilde y.1
    dsimp only [ftilde]
    split_ifs with h
    · rfl
    · exact absurd y.2 h
  have hftilde_supp : HasCompactSupport ftilde :=
    HasCompactSupport.of_support_subset_isCompact hN_comp fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [ftilde, hnot])
  refine ⟨⟨⟨ftilde, hftilde_cont⟩, hftilde_supp⟩, fun s ↦ ?_⟩
  change ftilde s.1 = f s
  dsimp only [ftilde]
  split_ifs with hcl
  · have hs_S₁ : (⟨s.1, hcl⟩ : N) ∈ S₁ := s.2
    rw [hGN_eq_S ⟨s.1, hcl⟩ (Or.inl hs_S₁)]
    simp [g, s.2]
  · have hnotU : s.1 ∉ U := fun hmem ↦ hcl (subset_closure hmem)
    have hnotK : s.1 ∉ K := fun hmem ↦ hnotU (hKU hmem)
    have hnotSupp : s ∉ tsupport (f : H → ℂ) := fun hmem ↦ hnotK ⟨s, hmem, rfl⟩
    exact (image_eq_zero_of_notMem_tsupport hnotSupp).symm

private theorem exists_approx_extend_coeff_cc
    (f h : CompactlySupportedContinuousMap H ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : FourierAlgebra G μG,
      ‖u‖ ≤ ‖ccToLp μH f‖ * ‖ccToLp μH h‖ + δ ∧
      ‖restrictCLM μG H μH u - coeff μH (ccToLp μH f) (ccToLp μH h)‖ < δ := by
  obtain ⟨fExt, hfExt⟩ := exists_cc_extend H f
  obtain ⟨hExt, hhExt⟩ := exists_cc_extend H h
  let ξy : G → CompactlySupportedContinuousMap H ℂ := rightShiftSubgroup H fExt
  let ηy : G → CompactlySupportedContinuousMap H ℂ := rightShiftSubgroup H hExt
  let ξLp : G → Lp ℂ 2 μH := fun y ↦ ccToLp μH (ξy y)
  let ηLp : G → Lp ℂ 2 μH := fun y ↦ ccToLp μH (ηy y)
  have hξ_one : ξLp 1 = ccToLp μH f := by
    have heq : ξy 1 = f := by
      ext s
      change fExt (s.1 * 1) = f s
      rw [mul_one, hfExt s]
    simp [ξLp, heq]
  have hη_one : ηLp 1 = ccToLp μH h := by
    have heq : ηy 1 = h := by
      ext s
      change hExt (s.1 * 1) = h s
      rw [mul_one, hhExt s]
    simp [ηLp, heq]
  have hξ_cont : Continuous ξLp := continuous_ccToLp_subgroup_right_shift H μH fExt
  have hη_cont : Continuous ηLp := continuous_ccToLp_subgroup_right_shift H μH hExt
  have hcoeff_cont : Continuous (fun y : G ↦ coeff μH (ξLp y) (ηLp y)) :=
    (continuous_coeff μH).comp (hξ_cont.prodMk hη_cont)
  let a₀ : ℝ := ‖ccToLp μH f‖
  let b₀ : ℝ := ‖ccToLp μH h‖
  let γ : ℝ := min 1 (δ / (a₀ + b₀ + 1))
  have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  have hγ_mul : (a₀ + γ) * (b₀ + γ) ≤ a₀ * b₀ + δ := by
    have hle : γ ≤ δ / (a₀ + b₀ + 1) := min_le_right _ _
    have hmul : γ * (a₀ + b₀ + 1) ≤ δ := (le_div_iff₀ (by positivity : 0 < a₀ + b₀ + 1)).mp hle
    nlinarith [norm_nonneg (ccToLp μH f), norm_nonneg (ccToLp μH h)]
  have hU₁ : {y : G | ‖ξLp y - ξLp 1‖ < γ} ∈ 𝓝 (1 : G) := by
    have h1 := (hξ_cont.continuousAt (x := (1 : G))).tendsto.eventually
      (Metric.ball_mem_nhds (ξLp 1) hγ_pos)
    filter_upwards [h1] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hU₂ : {y : G | ‖ηLp y - ηLp 1‖ < γ} ∈ 𝓝 (1 : G) := by
    have h1 := (hη_cont.continuousAt (x := (1 : G))).tendsto.eventually
      (Metric.ball_mem_nhds (ηLp 1) hγ_pos)
    filter_upwards [h1] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hU₃ : {y : G | ‖coeff μH (ξLp y) (ηLp y) - coeff μH (ξLp 1) (ηLp 1)‖ < δ / 2} ∈
      𝓝 (1 : G) := by
    have h1 := (hcoeff_cont.continuousAt (x := (1 : G))).tendsto.eventually
      (Metric.ball_mem_nhds (coeff μH (ξLp 1) (ηLp 1)) (half_pos hδ))
    filter_upwards [h1] with y hy
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨U, hU_sub, hU_open, h1U⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃))
  obtain ⟨ψ, hψ_one, hψ_zero, hψ_supp, hψ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact (X := G) (s := {(1 : G)}) (t := Uᶜ)
      isCompact_singleton hU_open.isClosed_compl (by simp [h1U])
  let ψcc : CompactlySupportedContinuousMap G ℝ := ⟨ψ, hψ_supp⟩
  have hψ_nn : ∀ y, 0 ≤ ψcc y := fun y ↦ (hψ_Icc y).1
  have hI_pos : 0 < ∫ y, ψcc y ∂μG :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (1 : G)) ψcc.continuous
      (ψcc.continuous.integrable_of_hasCompactSupport ψcc.hasCompactSupport) hψ_nn
      (by simp [ψcc, hψ_one (Set.mem_singleton 1)])
  let I : ℝ := ∫ y, ψcc y ∂μG
  let φ : CompactlySupportedContinuousMap G ℝ := I⁻¹ • ψcc
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hψ_nn y)
  have hφ_zero : ∀ y ∉ U, φ y = 0 := fun y hy ↦ by
    change I⁻¹ * ψcc y = 0
    rw [show ψcc y = 0 from hψ_zero hy, mul_zero]
  have hφ_int1 : ∫ y, φ y ∂μG = 1 := by
    change ∫ y, I⁻¹ * ψcc y ∂μG = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  let Φ : G → ℝ := subgroupAvg H μH φ
  have hΦ_cont : Continuous Φ := continuous_subgroupAvg H μH φ
  have hΦ_nn : ∀ x, 0 ≤ Φ x := subgroupAvg_nonneg H μH hφ_nn
  let Ξ : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨fun x ↦ fExt x * ((Real.sqrt (Φ x) : ℝ) : ℂ),
      fExt.continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hΦ_cont))⟩,
      HasCompactSupport.of_support_subset_isCompact fExt.hasCompactSupport fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  let Η : CompactlySupportedContinuousMap G ℂ :=
    ⟨⟨fun x ↦ hExt x * ((Real.sqrt (Φ x) : ℝ) : ℂ),
      hExt.continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hΦ_cont))⟩,
      HasCompactSupport.of_support_subset_isCompact hExt.hasCompactSupport fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  let u : FourierAlgebra G μG := coeff μG (ccToLp μG Ξ) (ccToLp μG Η)
  refine ⟨u, ?_, ?_⟩
  · have hΞ_norm : ‖ccToLp μG Ξ‖ ≤ a₀ + γ := by
      have hsq : ‖ccToLp μG Ξ‖ ^ 2 ≤ (a₀ + γ) ^ 2 := by
        rw [cc_lp_norm_sq_eq_integral μG Ξ]
        let Ff : CompactlySupportedContinuousMap G ℝ :=
          ⟨⟨fun x ↦ ‖fExt x‖ ^ 2, fExt.continuous.norm.pow 2⟩,
            HasCompactSupport.of_support_subset_isCompact fExt.hasCompactSupport fun x hx ↦
              subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
        have hpt : ∀ x : G, ‖Ξ x‖ ^ 2 = Ff x * Φ x := fun x ↦ by
          change ‖fExt x * ((Real.sqrt (Φ x) : ℝ) : ℂ)‖ ^ 2 = ‖fExt x‖ ^ 2 * Φ x
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hΦ_nn x)]
        simp_rw [hpt]
        rw [integral_mul_subgroupAvg_real μG H μH Ff φ]
        have hinner : ∀ y : G, ∫ s : H, Ff (s.1 * y) ∂μH = ‖ξLp y‖ ^ 2 := fun y ↦
          (cc_lp_norm_sq_eq_integral μH (ξy y)).symm
        simp_rw [hinner]
        have hlhs_int : Integrable (fun y ↦ φ y * ‖ξLp y‖ ^ 2) μG :=
          (φ.continuous.mul (hξ_cont.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        have hrhs_int : Integrable (fun y ↦ φ y * (a₀ + γ) ^ 2) μG :=
          (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        calc ∫ y, φ y * ‖ξLp y‖ ^ 2 ∂μG
            ≤ ∫ y, φ y * (a₀ + γ) ^ 2 ∂μG := by
              refine integral_mono hlhs_int hrhs_int fun y ↦ ?_
              by_cases hy : y ∈ U
              · have hlt : ‖ξLp y - ξLp 1‖ < γ := (hU_sub hy).1
                have hle : ‖ξLp y‖ ≤ a₀ + γ := by
                  have htri : ‖ξLp y‖ ≤ ‖ξLp 1‖ + ‖ξLp y - ξLp 1‖ := by
                    calc ‖ξLp y‖ = ‖ξLp 1 + (ξLp y - ξLp 1)‖ := by abel_nf
                      _ ≤ ‖ξLp 1‖ + ‖ξLp y - ξLp 1‖ := norm_add_le _ _
                  rw [hξ_one] at htri hlt
                  linarith
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hφ_nn y)
              · rw [hφ_zero y hy, zero_mul, zero_mul]
          _ = (∫ y, φ y ∂μG) * (a₀ + γ) ^ 2 := integral_mul_const _ _
          _ = (a₀ + γ) ^ 2 := by rw [hφ_int1, one_mul]
      nlinarith [sq_nonneg (‖ccToLp μG Ξ‖ - (a₀ + γ)), norm_nonneg (ccToLp μG Ξ), hγ_pos,
        norm_nonneg (ccToLp μH f)]
    have hΗ_norm : ‖ccToLp μG Η‖ ≤ b₀ + γ := by
      have hsq : ‖ccToLp μG Η‖ ^ 2 ≤ (b₀ + γ) ^ 2 := by
        rw [cc_lp_norm_sq_eq_integral μG Η]
        let Fh : CompactlySupportedContinuousMap G ℝ :=
          ⟨⟨fun x ↦ ‖hExt x‖ ^ 2, hExt.continuous.norm.pow 2⟩,
            HasCompactSupport.of_support_subset_isCompact hExt.hasCompactSupport fun x hx ↦
              subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
        have hpt : ∀ x : G, ‖Η x‖ ^ 2 = Fh x * Φ x := fun x ↦ by
          change ‖hExt x * ((Real.sqrt (Φ x) : ℝ) : ℂ)‖ ^ 2 = ‖hExt x‖ ^ 2 * Φ x
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hΦ_nn x)]
        simp_rw [hpt]
        rw [integral_mul_subgroupAvg_real μG H μH Fh φ]
        have hinner : ∀ y : G, ∫ s : H, Fh (s.1 * y) ∂μH = ‖ηLp y‖ ^ 2 := fun y ↦
          (cc_lp_norm_sq_eq_integral μH (ηy y)).symm
        simp_rw [hinner]
        have hlhs_int : Integrable (fun y ↦ φ y * ‖ηLp y‖ ^ 2) μG :=
          (φ.continuous.mul (hη_cont.norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        have hrhs_int : Integrable (fun y ↦ φ y * (b₀ + γ) ^ 2) μG :=
          (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
              subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
        calc ∫ y, φ y * ‖ηLp y‖ ^ 2 ∂μG
            ≤ ∫ y, φ y * (b₀ + γ) ^ 2 ∂μG := by
              refine integral_mono hlhs_int hrhs_int fun y ↦ ?_
              by_cases hy : y ∈ U
              · have hlt : ‖ηLp y - ηLp 1‖ < γ := (hU_sub hy).2.1
                have hle : ‖ηLp y‖ ≤ b₀ + γ := by
                  have htri : ‖ηLp y‖ ≤ ‖ηLp 1‖ + ‖ηLp y - ηLp 1‖ := by
                    calc ‖ηLp y‖ = ‖ηLp 1 + (ηLp y - ηLp 1)‖ := by abel_nf
                      _ ≤ ‖ηLp 1‖ + ‖ηLp y - ηLp 1‖ := norm_add_le _ _
                  rw [hη_one] at htri hlt
                  linarith
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hφ_nn y)
              · rw [hφ_zero y hy, zero_mul, zero_mul]
          _ = (∫ y, φ y ∂μG) * (b₀ + γ) ^ 2 := integral_mul_const _ _
          _ = (b₀ + γ) ^ 2 := by rw [hφ_int1, one_mul]
      nlinarith [sq_nonneg (‖ccToLp μG Η‖ - (b₀ + γ)), norm_nonneg (ccToLp μG Η), hγ_pos,
        norm_nonneg (ccToLp μH h)]
    calc ‖u‖ ≤ ‖ccToLp μG Ξ‖ * ‖ccToLp μG Η‖ := norm_coeff_le _ _
      _ ≤ (a₀ + γ) * (b₀ + γ) := mul_le_mul hΞ_norm hΗ_norm (norm_nonneg _) (by positivity)
      _ ≤ a₀ * b₀ + δ := hγ_mul
  · let Ψ : G → FourierAlgebra H μH := fun y ↦ (φ y : ℂ) • coeff μH (ξLp y) (ηLp y)
    have hΨ_cont : Continuous Ψ :=
      (Complex.continuous_ofReal.comp φ.continuous).smul hcoeff_cont
    have hΨ_supp : HasCompactSupport Ψ :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
        subset_tsupport _ fun h0 ↦ hy (by simp [Ψ, h0])
    have hΨ_int : Integrable Ψ μG := hΨ_cont.integrable_of_hasCompactSupport hΨ_supp
    have hrestr_eq : restrictCLM μG H μH u = ∫ y, Ψ y ∂μG := by
      apply FourierAlgebra.ext
      ext t
      change restrictCLM μG H μH u t = (∫ y, Ψ y ∂μG) t
      rw [restrictCLM_apply, ← evalCLM_apply μH t, ← (evalCLM μH t).integral_comp_comm hΨ_int]
      let F : CompactlySupportedContinuousMap G ℂ :=
        ⟨⟨fun x ↦ starRingEnd ℂ (hExt x) * fExt (t.1⁻¹ * x),
          (Complex.continuous_conj.comp hExt.continuous).mul
            (fExt.continuous.comp (continuous_const.mul continuous_id))⟩,
          HasCompactSupport.of_support_subset_isCompact hExt.hasCompactSupport fun x hx ↦
            subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
      have heval : ∀ y : G,
          evalCLM μH t (Ψ y) = (φ y : ℂ) * ∫ s : H, F (s.1 * y) ∂μH := fun y ↦ by
        rw [evalCLM_apply]
        change (φ y : ℂ) * coeff μH (ξLp y) (ηLp y) t = _
        rw [cc_leftRegularCoeff_eq_integral μH (ξy y) (ηy y) t]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        change starRingEnd ℂ (hExt (s.1 * y)) * fExt ((t⁻¹ * s).1 * y) =
          starRingEnd ℂ (hExt (s.1 * y)) * fExt (t.1⁻¹ * (s.1 * y))
        simp [mul_assoc]
      simp_rw [heval]
      rw [← integral_mul_subgroupAvg_complex μG H μH F φ]
      change coeff μG (ccToLp μG Ξ) (ccToLp μG Η) t.1 = _
      rw [cc_leftRegularCoeff_eq_integral μG Ξ Η t.1]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hΦ_inv : Φ (t.1⁻¹ * x) = Φ x := subgroupAvg_mul_left H μH φ t⁻¹ x
      change starRingEnd ℂ (hExt x * ((Real.sqrt (Φ x) : ℝ) : ℂ)) *
          (fExt (t.1⁻¹ * x) * ((Real.sqrt (Φ (t.1⁻¹ * x)) : ℝ) : ℂ)) =
        (starRingEnd ℂ (hExt x) * fExt (t.1⁻¹ * x)) * (Φ x : ℂ)
      rw [hΦ_inv, map_mul, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (Φ x) : ℝ) : ℂ) * ((Real.sqrt (Φ x) : ℝ) : ℂ) = (Φ x : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hΦ_nn x)]
      calc starRingEnd ℂ (hExt x) * ((Real.sqrt (Φ x) : ℝ) : ℂ) *
            (fExt (t.1⁻¹ * x) * ((Real.sqrt (Φ x) : ℝ) : ℂ))
          = (starRingEnd ℂ (hExt x) * fExt (t.1⁻¹ * x)) *
            (((Real.sqrt (Φ x) : ℝ) : ℂ) * ((Real.sqrt (Φ x) : ℝ) : ℂ)) := by ring
        _ = (starRingEnd ℂ (hExt x) * fExt (t.1⁻¹ * x)) * (Φ x : ℂ) := by rw [hsq]
    let w₀ : FourierAlgebra H μH := coeff μH (ccToLp μH f) (ccToLp μH h)
    have hw₀_eq : w₀ = coeff μH (ξLp 1) (ηLp 1) := by rw [hξ_one, hη_one]
    have hw₀_int : ∫ y, (φ y : ℂ) • w₀ ∂μG = w₀ := by
      rw [integral_smul_const]
      have h1 : ∫ y, (φ y : ℂ) ∂μG = ((∫ y, φ y ∂μG : ℝ) : ℂ) := integral_ofReal
      rw [h1, hφ_int1, Complex.ofReal_one, one_smul]
    have hconst_int : Integrable (fun y ↦ (φ y : ℂ) • w₀) μG :=
      ((Complex.continuous_ofReal.comp φ.continuous).smul
        continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    change ‖restrictCLM μG H μH u - w₀‖ < δ
    rw [hrestr_eq, ← hw₀_int, ← integral_sub hΨ_int hconst_int]
    have hdom_int : Integrable (fun y ↦ φ y * (δ / 2)) μG :=
      (φ.continuous.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy ↦
          subset_tsupport _ fun h0 ↦ hy (by simp [h0]))
    calc ‖∫ y, (Ψ y - (φ y : ℂ) • w₀) ∂μG‖
        ≤ ∫ y, ‖Ψ y - (φ y : ℂ) • w₀‖ ∂μG := norm_integral_le_integral_norm _
      _ ≤ ∫ y, φ y * (δ / 2) ∂μG := by
        refine integral_mono (hΨ_int.sub hconst_int).norm hdom_int fun y ↦ ?_
        dsimp only [Ψ]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hφ_nn y)]
        by_cases hy : y ∈ U
        · have hlt : ‖coeff μH (ξLp y) (ηLp y) - w₀‖ < δ / 2 := by
            rw [hw₀_eq]; exact (hU_sub hy).2.2
          exact mul_le_mul_of_nonneg_left hlt.le (hφ_nn y)
        · rw [hφ_zero y hy, zero_mul, zero_mul]
      _ = (∫ y, φ y ∂μG) * (δ / 2) := integral_mul_const _ _
      _ = δ / 2 := by rw [hφ_int1, one_mul]
      _ < δ := half_lt_self hδ

private theorem exists_approx_extend
    (w : FourierAlgebra H μH) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : FourierAlgebra G μG,
      ‖u‖ ≤ ‖w‖ + δ ∧ ‖restrictCLM μG H μH u - w‖ < δ := by
  obtain ⟨ξ, η, hsum, hsumm, hlt⟩ :=
    exists_hasSum_coeff_of_norm_lt w (by linarith : ‖w‖ < ‖w‖ + δ / 4)
  have htend := hsum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (δ / 3) (by positivity)
  have htail : ‖(∑ n ∈ Finset.range N, coeff μH (ξ n) (η n)) - w‖ < δ / 3 := by
    simpa [dist_eq_norm] using hN N le_rfl
  by_cases hN0 : N = 0
  · refine ⟨0, by rw [norm_zero]; linarith [norm_nonneg w, hδ], ?_⟩
    rw [map_zero]
    rw [hN0, Finset.range_zero, Finset.sum_empty] at htail
    linarith
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    let τ : ℝ := δ / (4 * N)
    have hτ : 0 < τ := div_pos hδ (by positivity)
    have hterm : ∀ n : ℕ, ∃ u_n : FourierAlgebra G μG,
        ‖u_n‖ ≤ ‖ξ n‖ * ‖η n‖ + 2 * τ ∧
        ‖restrictCLM μG H μH u_n - coeff μH (ξ n) (η n)‖ < 2 * τ := fun n ↦ by
      let r : ℝ := min 1 (τ / (‖ξ n‖ + ‖η n‖ + 1))
      have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hτ (by positivity))
      have hr_le1 : r ≤ 1 := min_le_left _ _
      have hr_mul : r * (‖ξ n‖ + ‖η n‖ + 1) ≤ τ :=
        (le_div_iff₀ (by positivity : 0 < ‖ξ n‖ + ‖η n‖ + 1)).mp (min_le_right _ _)
      obtain ⟨f, hf⟩ := exists_cc_norm_sub_lt (ξ n) hr_pos
      obtain ⟨h, hh⟩ := exists_cc_norm_sub_lt (η n) hr_pos
      have hf_le : ‖ccToLp μH f‖ ≤ ‖ξ n‖ + r := by
        have h1 : ‖ccToLp μH f‖ ≤ ‖ξ n‖ + ‖ξ n - ccToLp μH f‖ := by
          calc ‖ccToLp μH f‖ = ‖ξ n - (ξ n - ccToLp μH f)‖ := by abel_nf
            _ ≤ ‖ξ n‖ + ‖ξ n - ccToLp μH f‖ := norm_sub_le _ _
        linarith
      have hh_le : ‖ccToLp μH h‖ ≤ ‖η n‖ + r := by
        have h1 : ‖ccToLp μH h‖ ≤ ‖η n‖ + ‖η n - ccToLp μH h‖ := by
          calc ‖ccToLp μH h‖ = ‖η n - (η n - ccToLp μH h)‖ := by abel_nf
            _ ≤ ‖η n‖ + ‖η n - ccToLp μH h‖ := norm_sub_le _ _
        linarith
      have hprod_le : ‖ccToLp μH f‖ * ‖ccToLp μH h‖ ≤ ‖ξ n‖ * ‖η n‖ + τ := by
        have h1 : ‖ccToLp μH f‖ * ‖ccToLp μH h‖ ≤ (‖ξ n‖ + r) * (‖η n‖ + r) :=
          mul_le_mul hf_le hh_le (norm_nonneg _) (by positivity)
        nlinarith [norm_nonneg (ξ n), norm_nonneg (η n)]
      have hcoeff_diff :
          ‖coeff μH (ccToLp μH f) (ccToLp μH h) - coeff μH (ξ n) (η n)‖ < τ := by
        have hsplit : coeff μH (ccToLp μH f) (ccToLp μH h) - coeff μH (ξ n) (η n) =
            coeff μH (ccToLp μH f - ξ n) (ccToLp μH h) +
            coeff μH (ξ n) (ccToLp μH h - η n) := by
          apply FourierAlgebra.ext
          ext s
          change coeff μH (ccToLp μH f) (ccToLp μH h) s - coeff μH (ξ n) (η n) s =
            coeff μH (ccToLp μH f - ξ n) (ccToLp μH h) s +
            coeff μH (ξ n) (ccToLp μH h - η n) s
          simp only [coeff_apply, map_sub, inner_sub_right, inner_sub_left]
          ring
        rw [hsplit]
        have hf' : ‖ccToLp μH f - ξ n‖ < r := by rwa [norm_sub_rev]
        have hh' : ‖ccToLp μH h - η n‖ < r := by rwa [norm_sub_rev]
        have h1 : ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖ ≤ r * (‖η n‖ + r) := by
          calc ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖
              ≤ ‖ccToLp μH f - ξ n‖ * ‖ccToLp μH h‖ := norm_coeff_le _ _
            _ ≤ r * (‖η n‖ + r) := mul_le_mul hf'.le hh_le (norm_nonneg _) hr_pos.le
        have h2 : ‖coeff μH (ξ n) (ccToLp μH h - η n)‖ ≤ ‖ξ n‖ * r := by
          calc ‖coeff μH (ξ n) (ccToLp μH h - η n)‖
              ≤ ‖ξ n‖ * ‖ccToLp μH h - η n‖ := norm_coeff_le _ _
            _ ≤ ‖ξ n‖ * r := mul_le_mul_of_nonneg_left hh'.le (norm_nonneg _)
        have hstrict : ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖ +
            ‖coeff μH (ξ n) (ccToLp μH h - η n)‖ < r * (‖ξ n‖ + ‖η n‖ + 1) := by
          by_cases hhh : ‖ccToLp μH h‖ = 0
          · have h10 : ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖ = 0 :=
              le_antisymm ((norm_coeff_le _ _).trans (by rw [hhh, mul_zero])) (norm_nonneg _)
            nlinarith [norm_nonneg (ξ n), norm_nonneg (η n)]
          · have h1lt : ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖ < r * (‖η n‖ + r) := by
              have hhh_pos : 0 < ‖ccToLp μH h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hhh)
              calc ‖coeff μH (ccToLp μH f - ξ n) (ccToLp μH h)‖
                  ≤ ‖ccToLp μH f - ξ n‖ * ‖ccToLp μH h‖ := norm_coeff_le _ _
                _ < r * ‖ccToLp μH h‖ := mul_lt_mul_of_pos_right hf' hhh_pos
                _ ≤ r * (‖η n‖ + r) := mul_le_mul_of_nonneg_left hh_le hr_pos.le
            nlinarith [norm_nonneg (ξ n), norm_nonneg (η n)]
        exact (norm_add_le _ _).trans_lt (hstrict.trans_le hr_mul)
      obtain ⟨u_n, hu_nm, hu_err⟩ := exists_approx_extend_coeff_cc μG H μH f h hτ
      refine ⟨u_n, by linarith, ?_⟩
      calc ‖restrictCLM μG H μH u_n - coeff μH (ξ n) (η n)‖
          = ‖(restrictCLM μG H μH u_n - coeff μH (ccToLp μH f) (ccToLp μH h)) +
            (coeff μH (ccToLp μH f) (ccToLp μH h) - coeff μH (ξ n) (η n))‖ := by abel_nf
        _ ≤ ‖restrictCLM μG H μH u_n - coeff μH (ccToLp μH f) (ccToLp μH h)‖ +
            ‖coeff μH (ccToLp μH f) (ccToLp μH h) - coeff μH (ξ n) (η n)‖ := norm_add_le _ _
        _ < τ + τ := add_lt_add hu_err hcoeff_diff
        _ = 2 * τ := by ring
    choose useq huseq_nm huseq_err using hterm
    refine ⟨∑ n ∈ Finset.range N, useq n, ?_, ?_⟩
    · have hsum_le : ∑ n ∈ Finset.range N, ‖ξ n‖ * ‖η n‖ ≤ ∑' n, ‖ξ n‖ * ‖η n‖ :=
        hsumm.sum_le_tsum (Finset.range N) fun n _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hNτ : (N : ℝ) * (2 * τ) = δ / 2 := by
        dsimp only [τ]; field_simp [hNpos.ne']; ring
      calc ‖∑ n ∈ Finset.range N, useq n‖
          ≤ ∑ n ∈ Finset.range N, ‖useq n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N, (‖ξ n‖ * ‖η n‖ + 2 * τ) :=
          Finset.sum_le_sum fun n _ ↦ huseq_nm n
        _ = (∑ n ∈ Finset.range N, ‖ξ n‖ * ‖η n‖) + (N : ℝ) * (2 * τ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (∑' n, ‖ξ n‖ * ‖η n‖) + δ / 2 := by linarith
        _ ≤ ‖w‖ + δ := by linarith
    · rw [map_sum]
      have hsplit : (∑ n ∈ Finset.range N, restrictCLM μG H μH (useq n)) - w =
          (∑ n ∈ Finset.range N, (restrictCLM μG H μH (useq n) - coeff μH (ξ n) (η n))) +
          ((∑ n ∈ Finset.range N, coeff μH (ξ n) (η n)) - w) := by
        rw [Finset.sum_sub_distrib]; abel
      rw [hsplit]
      have hNτ : (N : ℝ) * (2 * τ) = δ / 2 := by
        dsimp only [τ]; field_simp [hNpos.ne']; ring
      have h1 : ‖∑ n ∈ Finset.range N, (restrictCLM μG H μH (useq n) - coeff μH (ξ n) (η n))‖ <
          δ / 2 := by
        have hlt_sum :
            ∑ n ∈ Finset.range N, ‖restrictCLM μG H μH (useq n) - coeff μH (ξ n) (η n)‖ <
              ∑ _ ∈ Finset.range N, (2 * τ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN0)
            fun n _ ↦ huseq_err n
        refine (norm_sum_le _ _).trans_lt (hlt_sum.trans_eq ?_)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hNτ]
      calc ‖(∑ n ∈ Finset.range N, (restrictCLM μG H μH (useq n) - coeff μH (ξ n) (η n))) +
            ((∑ n ∈ Finset.range N, coeff μH (ξ n) (η n)) - w)‖
          ≤ ‖∑ n ∈ Finset.range N, (restrictCLM μG H μH (useq n) - coeff μH (ξ n) (η n))‖ +
            ‖(∑ n ∈ Finset.range N, coeff μH (ξ n) (η n)) - w‖ := norm_add_le _ _
        _ < δ / 2 + δ / 3 := add_lt_add h1 htail
        _ < δ := by linarith

/-- **Herz–Arsac near-isometric extension from closed subgroups**: for any locally compact
Hausdorff group `G` with regular left Haar measure `μG`, closed subgroup `H ≤ G` with regular left
Haar measure `μH`, `w ∈ A(H)`, and `ε > 0`, there exists `u ∈ A(G)` restricting to `w` on `H` with
`‖u‖ ≤ ‖w‖ + ε`. -/
theorem exists_extend_norm_le
    (w : FourierAlgebra H μH) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : FourierAlgebra G μG, (∀ h : H, u h.1 = w h) ∧ ‖u‖ ≤ ‖w‖ + ε := by
  let δ : ℕ → ℝ := fun k ↦ ε / (4 : ℝ) ^ (k + 1)
  have hδ : ∀ k, 0 < δ k := fun k ↦ div_pos hε (by positivity)
  let pair : ℕ → FourierAlgebra G μG × FourierAlgebra H μH :=
    Nat.rec
      (let u₀ := (exists_approx_extend μG H μH w (hδ 0)).choose;
        (u₀, w - restrictCLM μG H μH u₀))
      (fun k prev ↦
        let u' := (exists_approx_extend μG H μH prev.2 (hδ (k + 1))).choose;
        (u', prev.2 - restrictCLM μG H μH u'))
  let u : ℕ → FourierAlgebra G μG := fun k ↦ (pair k).1
  let r : ℕ → FourierAlgebra H μH := fun k ↦ (pair k).2
  have hu0_nm : ‖u 0‖ ≤ ‖w‖ + δ 0 :=
    (exists_approx_extend μG H μH w (hδ 0)).choose_spec.1
  have hr0_lt : ‖r 0‖ < δ 0 := by
    have h1 := (exists_approx_extend μG H μH w (hδ 0)).choose_spec.2
    change ‖w - restrictCLM μG H μH (u 0)‖ < δ 0
    rwa [norm_sub_rev]
  have husucc_nm : ∀ k, ‖u (k + 1)‖ ≤ ‖r k‖ + δ (k + 1) := fun k ↦
    (exists_approx_extend μG H μH (pair k).2 (hδ (k + 1))).choose_spec.1
  have hrsucc_lt : ∀ k, ‖r (k + 1)‖ < δ (k + 1) := fun k ↦ by
    have h1 := (exists_approx_extend μG H μH (pair k).2 (hδ (k + 1))).choose_spec.2
    change ‖(pair k).2 - restrictCLM μG H μH (u (k + 1))‖ < δ (k + 1)
    rwa [norm_sub_rev]
  have hr_lt : ∀ k, ‖r k‖ < δ k := fun k ↦ by
    cases k with
    | zero => exact hr0_lt
    | succ k => exact hrsucc_lt k
  have hsum_r : ∀ k, (∑ i ∈ Finset.range (k + 1), restrictCLM μG H μH (u i)) + r k = w := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      change restrictCLM μG H μH (u 0) + (w - restrictCLM μG H μH (u 0)) = w
      abel
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hstep : restrictCLM μG H μH (u (k + 1)) + r (k + 1) = r k := by
        change restrictCLM μG H μH (u (k + 1)) + (r k - restrictCLM μG H μH (u (k + 1))) = r k
        abel
      rw [hstep, ih]
  let b : ℕ → ℝ := fun k ↦
    match k with
    | 0 => ‖w‖ + δ 0
    | k + 1 => 5 * ε / (4 : ℝ) ^ (k + 2)
  have hu_le_b : ∀ k, ‖u k‖ ≤ b k := fun k ↦ by
    cases k with
    | zero => exact hu0_nm
    | succ k =>
      have h1 : ‖u (k + 1)‖ ≤ δ k + δ (k + 1) := by linarith [husucc_nm k, hr_lt k]
      have h2 : δ k + δ (k + 1) = 5 * ε / (4 : ℝ) ^ (k + 2) := by
        dsimp only [δ]
        rw [pow_succ (4 : ℝ) (k + 1)]
        field_simp
        ring
      exact h1.trans_eq h2
  have hb_summ : Summable b := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun k : ℕ ↦ (5 * ε / 16) * ((1 / 4 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    refine hgeom.congr fun k ↦ ?_
    change (5 * ε / 16) * ((1 / 4 : ℝ) ^ k) = 5 * ε / (4 : ℝ) ^ (k + 2)
    rw [one_div, inv_pow, show (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k by
      rw [pow_add]; norm_num; ring]
    field_simp
  have hu_summ : Summable u := Summable.of_norm_bounded hb_summ hu_le_b
  have hu_summ_norm : Summable (fun k ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_le_b hb_summ
  have htsum_b : ∑' k, b k = ‖w‖ + (2 / 3 : ℝ) * ε := by
    rw [hb_summ.tsum_eq_zero_add]
    have htail_eq : (fun k : ℕ ↦ b (k + 1)) = fun k : ℕ ↦ (5 * ε / 16) * ((1 / 4 : ℝ) ^ k) :=
      funext fun k ↦ by
        change 5 * ε / (4 : ℝ) ^ (k + 2) = (5 * ε / 16) * ((1 / 4 : ℝ) ^ k)
        rw [one_div, inv_pow, show (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k by
          rw [pow_add]; norm_num; ring]
        field_simp
    rw [htail_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    change ‖w‖ + ε / (4 : ℝ) ^ 1 + 5 * ε / 16 * (1 - 1 / 4)⁻¹ = ‖w‖ + 2 / 3 * ε
    ring
  refine ⟨∑' k, u k, ?_, ?_⟩
  · have hrestr : restrictCLM μG H μH (∑' k, u k) = w := by
      have h1 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), restrictCLM μG H μH (u i))
          atTop (𝓝 (restrictCLM μG H μH (∑' k, u k))) := by
        have hhs : HasSum (fun k ↦ restrictCLM μG H μH (u k))
            (restrictCLM μG H μH (∑' k, u k)) :=
          hu_summ.hasSum.map (restrictCLM μG H μH) (restrictCLM μG H μH).continuous
        exact hhs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), restrictCLM μG H μH (u i))
          atTop (𝓝 w) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hrew : ∀ n, ‖(∑ i ∈ Finset.range (n + 1), restrictCLM μG H μH (u i)) - w‖ =
            ‖r n‖ := fun n ↦ by
          have heq : (∑ i ∈ Finset.range (n + 1), restrictCLM μG H μH (u i)) - w = -r n := by
            exact eq_neg_of_add_eq_zero_left (by rw [← hsum_r n]; abel)
          rw [heq, norm_neg]
        simp_rw [hrew]
        have hδ_zero : Tendsto δ atTop (𝓝 0) := by
          have hpow : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
              (tendsto_add_atTop_nat 1)
          have hmul : Tendsto (fun k : ℕ ↦ ε * ((1 / 4 : ℝ) ^ (k + 1))) atTop (𝓝 (ε * 0)) :=
            hpow.const_mul ε
          rw [mul_zero] at hmul
          refine hmul.congr fun k ↦ ?_
          dsimp only [δ]
          rw [one_div, inv_pow, div_eq_mul_inv]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hr_lt n).le) hδ_zero
      exact tendsto_nhds_unique h1 h2
    intro h
    rw [← restrictCLM_apply μG H μH, hrestr]
  · calc ‖∑' k, u k‖
        ≤ ∑' k, ‖u k‖ := norm_tsum_le_tsum_norm hu_summ_norm
      _ ≤ ∑' k, b k := hu_summ_norm.tsum_le_tsum hu_le_b hb_summ
      _ = ‖w‖ + (2 / 3 : ℝ) * ε := htsum_b
      _ ≤ ‖w‖ + ε := by linarith

end Extension

end PaperLib.TopologicalGroup.FourierAlgebra
