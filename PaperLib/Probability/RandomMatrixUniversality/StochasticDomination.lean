module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stochastic Domination Calculus, Uniform Moments, and Rigidity-to-Kolmogorov Transfer

Foundations (under standard Lean axioms) for random matrix universality: Erdős--Knowles--Yau--Yin
uniform stochastic
domination (`IsAsymptoticallyDominated`) over `N`-indexed measure spaces with full algebraic
calculus, convergence in probability, and Rademacher witnesses; uniform finite moments
(`HasUniformMoments`) transferred from subexponential tails and the standard Wigner predicate
(`IsStandardWignerMatrix`) with GOE/GUE witnesses; and the semicircle edge-density comparison and
deterministic rigidity-to-Kolmogorov--Smirnov transfer.

## Main declarations

* `IsAsymptoticallyDominated`, `isAsymptoticallyDominated_iff`,
  `isAsymptoticallyDominated_of_nonneg_iff`, `IsAsymptoticallyDominated.refl`,
  `isAsymptoticallyDominated_zero`, `IsAsymptoticallyDominated.mono`,
  `IsAsymptoticallyDominated.of_subset`, `IsAsymptoticallyDominated.comp_index`,
  `IsAsymptoticallyDominated.congr_ae`, `IsAsymptoticallyDominated.add`,
  `IsAsymptoticallyDominated.add_same`, `IsAsymptoticallyDominated.const_smul`,
  `IsAsymptoticallyDominated.mul`, `IsAsymptoticallyDominated.of_norm_le_pullback`,
  `IsAsymptoticallyDominated.tendsto_measureReal_gt_zero`,
  `isAsymptoticallyDominated_rademacher_id`, `not_isAsymptoticallyDominated_rademacher_one_inv`.
* `HasUniformMoments`, `hasUniformMoments_def`, `HasUniformMoments.neg`,
  `hasUniformMoments_of_hasSubexpTail`, `hasUniformMoments_gaussianEnsemble_one`,
  `hasUniformMoments_gaussianEnsemble_two`, `IsStandardWignerMatrix`, `isStandardWignerMatrix_def`,
  `IsStandardWignerMatrix.isHermitian`, `IsStandardWignerMatrix.neg`,
  `isStandardWignerMatrix_gaussianEnsemble_one`, `isStandardWignerMatrix_gaussianEnsemble_two`.
* `semicircleSymmetricRank`, `semicircleSymmetricRank_def`, `one_le_semicircleSymmetricRank`,
  `semicircleSymmetricRank_le`, `semicircleSymmetricRank_rev`, `semicircleKolmogorovDist`,
  `semicircleKolmogorovDist_def`, `semicircleKolmogorovDist_nonneg`,
  `abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist`, `semicircleKolmogorovDist_le_iff`,
  `semicircleKolmogorovDist_neg`, `semicircleEdgeDensityConst`, `semicircleEdgeDensityConst_def`,
  `semicircleEdgeDensityConst_pos`, `semicircleKolmogorovRigidityConst`,
  `semicircleKolmogorovRigidityConst_def`, `four_le_semicircleKolmogorovRigidityConst`,
  `semicircleKolmogorovRigidityConst_pos`, `stdSemicircleDensity_le_mul_min_cdf_rpow`,
  `semicircleKolmogorovDist_le_of_eigenvalue_rigidity`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Erdős--Knowles--Yau--Yin uniform stochastic domination -/

section StochDom
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {ι : ℕ → Type*}

/-- Erdős--Knowles--Yau--Yin uniform stochastic domination `ξ ≺ ζ` over index sets `U N` and
`N`-indexed measure spaces `(Ω N, P N)`. -/
def IsAsymptoticallyDominated {E : Type*} [SeminormedAddCommGroup E] (P : ∀ N, Measure (Ω N))
    (U : ∀ N, Set (ι N)) (ξ : ∀ N, ι N → Ω N → E) (ζ : ∀ N, ι N → Ω N → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
    (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ξ N u ω‖} ≤ (N : ℝ) ^ (-D)

/-- Definitional unfolding of `ProbabilityTheory.IsAsymptoticallyDominated`. -/
theorem isAsymptoticallyDominated_iff {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N)) (ξ : ∀ N, ι N → Ω N → E)
    (ζ : ∀ N, ι N → Ω N → ℝ) : IsAsymptoticallyDominated P U ξ ζ ↔
      ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
        (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ξ N u ω‖} ≤ (N : ℝ) ^ (-D) := Iff.rfl

/-- For nonnegative real families `ξ ≥ 0`, `IsAsymptoticallyDominated` drops the outer norm. -/
theorem isAsymptoticallyDominated_of_nonneg_iff (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    {ξ : ∀ N, ι N → Ω N → ℝ} (hξ : ∀ N, ∀ u ∈ U N, ∀ ω, 0 ≤ ξ N u ω) (ζ : ∀ N, ι N → Ω N → ℝ) :
    IsAsymptoticallyDominated P U ξ ζ ↔
      ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u ∈ U N,
        (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω < ξ N u ω} ≤ (N : ℝ) ^ (-D) := by
  simp only [isAsymptoticallyDominated_iff]
  refine forall₄_congr fun ε _ D _ ↦ exists_congr fun _ ↦ forall₂_congr fun N _ ↦
    forall₂_congr fun u hu ↦ ?_
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ξ N u ω‖} = {ω | (N : ℝ) ^ ε * ζ N u ω < ξ N u ω} by
    ext ω; simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (hξ N u hu ω)]]

/-- Reflexivity of `IsAsymptoticallyDominated` for nonnegative scale families `ζ ≥ 0`. -/
theorem IsAsymptoticallyDominated.refl (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    {ζ : ∀ N, ι N → Ω N → ℝ} (hζ : ∀ N, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ζ ζ := fun ε hε _ _ ↦ ⟨1, fun N hN u hu ↦ by
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ζ N u ω‖} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt,
      Real.norm_of_nonneg (hζ N u hu ω)]
    exact le_mul_of_one_le_left (hζ N u hu ω) (Real.one_le_rpow (by exact_mod_cast hN) hε.le),
    measureReal_empty]; positivity⟩

/-- Zero is asymptotically dominated by any nonnegative scale family `ζ ≥ 0`. -/
theorem isAsymptoticallyDominated_zero {E : Type*} [SeminormedAddCommGroup E]
    (P : ∀ N, Measure (Ω N)) (U : ∀ N, Set (ι N))
    {ζ : ∀ N, ι N → Ω N → ℝ} (hζ : ∀ N, ∀ u ∈ U N, ∀ ω, 0 ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U (fun _ _ _ ↦ (0 : E)) ζ := fun ε _ _ _ ↦ ⟨1, fun N _ u hu ↦ by
  rw [show {ω | (N : ℝ) ^ ε * ζ N u ω < ‖(0 : E)‖} = ∅ by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, norm_zero]
    exact mul_nonneg (by positivity) (hζ N u hu ω), measureReal_empty]; positivity⟩

variable {P : ∀ N, Measure (Ω N)} {U : ∀ N, Set (ι N)}
/-- Pointwise monotonicity of `IsAsymptoticallyDominated`. -/
theorem IsAsymptoticallyDominated.mono {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E₁} {ξ' : ∀ N, ι N → Ω N → E₂} {ζ ζ' : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ' ζ')
    (hξ : ∀ N, ∀ u ∈ U N, ∀ ω, ‖ξ N u ω‖ ≤ ‖ξ' N u ω‖)
    (hζ : ∀ N, ∀ u ∈ U N, ∀ ω, ζ' N u ω ≤ ζ N u ω) :
    IsAsymptoticallyDominated P U ξ ζ := fun ε hε D hD ↦
  let ⟨N₀, hN₀⟩ := h ε hε D hD
  ⟨N₀, fun N hN u hu ↦ (measureReal_mono fun ω hω ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hζ N u hu ω) (by positivity))
      (lt_of_lt_of_le hω (hξ N u hu ω))).trans (hN₀ N hN u hu)⟩

/-- Restriction to smaller index sets preserves `IsAsymptoticallyDominated`. -/
theorem IsAsymptoticallyDominated.of_subset {E : Type*} [SeminormedAddCommGroup E]
    {U' : ∀ N, Set (ι N)} {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ) (hsub : ∀ N, U' N ⊆ U N) :
    IsAsymptoticallyDominated P U' ξ ζ := fun ε hε D hD ↦
  let ⟨N₀, hN₀⟩ := h ε hε D hD; ⟨N₀, fun N hN u hu ↦ hN₀ N hN u (hsub N hu)⟩

/-- Reindexing along `f : ∀ N, ι' N → ι N` preserves `IsAsymptoticallyDominated`. -/
theorem IsAsymptoticallyDominated.comp_index {ι' : ℕ → Type*} {E : Type*}
    [SeminormedAddCommGroup E] {U' : ∀ N, Set (ι' N)}
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ) (f : ∀ N, ι' N → ι N)
    (hf : ∀ N, ∀ u ∈ U' N, f N u ∈ U N) :
    IsAsymptoticallyDominated P U' (fun N u ↦ ξ N (f N u)) (fun N u ↦ ζ N (f N u)) :=
  fun ε hε D hD ↦ let ⟨N₀, hN₀⟩ := h ε hε D hD; ⟨N₀, fun N hN u hu ↦ hN₀ N hN (f N u) (hf N u hu)⟩

/-- Almost-everywhere congruence preserves `IsAsymptoticallyDominated`. -/
theorem IsAsymptoticallyDominated.congr_ae {E : Type*} [SeminormedAddCommGroup E]
    {ξ₁ ξ₂ : ∀ N, ι N → Ω N → E} {ζ₁ ζ₂ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ₁ ζ₁)
    (hξ : ∀ N, ∀ u ∈ U N, ξ₁ N u =ᵐ[P N] ξ₂ N u) (hζ : ∀ N, ∀ u ∈ U N, ζ₁ N u =ᵐ[P N] ζ₂ N u) :
    IsAsymptoticallyDominated P U ξ₂ ζ₂ := fun ε hε D hD ↦ by
  obtain ⟨N₀, hN₀⟩ := h ε hε D hD; refine ⟨N₀, fun N hN u hu ↦ ?_⟩
  rw [measureReal_congr (show ({ω | (N : ℝ) ^ ε * ζ₂ N u ω < ‖ξ₂ N u ω‖} : Set (Ω N)) =ᵐ[P N]
      {ω | (N : ℝ) ^ ε * ζ₁ N u ω < ‖ξ₁ N u ω‖} by
    filter_upwards [hξ N u hu, hζ N u hu] with ω h1 h2; simp only [h1, h2])]
  exact hN₀ N hN u hu

private lemma IsAsymptoticallyDominated.of_event_subset_union {E E₁ E₂ : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [∀ N, IsFiniteMeasure (P N)] {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    {ξ₁ : ∀ N, ι N → Ω N → E₁} {ζ₁ : ∀ N, ι N → Ω N → ℝ}
    {ξ₂ : ∀ N, ι N → Ω N → E₂} {ζ₂ : ∀ N, ι N → Ω N → ℝ}
    (h₁ : IsAsymptoticallyDominated P U ξ₁ ζ₁) (h₂ : IsAsymptoticallyDominated P U ξ₂ ζ₂)
    (δ : ℝ → ℝ) (hδ : ∀ {ε}, 0 < ε → 0 < δ ε)
    (hsub : ∀ {ε : ℝ}, 0 < ε → ∃ N₃ : ℕ, ∀ {N : ℕ}, N₃ ≤ N → ∀ u ∈ U N,
      {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ξ N u ω‖} ⊆
        {ω | (N : ℝ) ^ δ ε * ζ₁ N u ω < ‖ξ₁ N u ω‖} ∪
          {ω | (N : ℝ) ^ δ ε * ζ₂ N u ω < ‖ξ₂ N u ω‖}) :
    IsAsymptoticallyDominated P U ξ ζ := fun ε hε D hD ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ (δ ε) (hδ hε) (D + 1) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (δ ε) (hδ hε) (D + 1) (by positivity)
  obtain ⟨N₃, hN₃⟩ := hsub hε
  refine ⟨max 2 (max N₃ (max N₁ N₂)), fun N hN u hu ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle₃ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hle₁ : N₁ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hle₂ : N₂ ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have h2le : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    rw [show (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; ring_nf]
    have hinv : (N : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by exact_mod_cast hN2)
    calc 2 * ((N : ℝ) ^ (-D) * (N : ℝ)⁻¹) ≤ 2 * ((N : ℝ) ^ (-D) * (2 : ℝ)⁻¹) := by gcongr
      _ = (N : ℝ) ^ (-D) := by ring
  calc (P N).real {ω | (N : ℝ) ^ ε * ζ N u ω < ‖ξ N u ω‖}
      ≤ (P N).real ({ω | (N : ℝ) ^ δ ε * ζ₁ N u ω < ‖ξ₁ N u ω‖} ∪
          {ω | (N : ℝ) ^ δ ε * ζ₂ N u ω < ‖ξ₂ N u ω‖}) := measureReal_mono (hN₃ hle₃ u hu)
    _ ≤ (P N).real {ω | (N : ℝ) ^ δ ε * ζ₁ N u ω < ‖ξ₁ N u ω‖} +
          (P N).real {ω | (N : ℝ) ^ δ ε * ζ₂ N u ω < ‖ξ₂ N u ω‖} := measureReal_union_le _ _
    _ ≤ (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) :=
        add_le_add (hN₁ N hle₁ u hu) (hN₂ N hle₂ u hu)
    _ ≤ (N : ℝ) ^ (-D) := by linarith

/-- Additive closure: `ξ₁ ≺ ζ₁` and `ξ₂ ≺ ζ₂` imply `ξ₁ + ξ₂ ≺ ζ₁ + ζ₂`. -/
theorem IsAsymptoticallyDominated.add {E : Type*} [SeminormedAddCommGroup E]
    [∀ N, IsFiniteMeasure (P N)] {ξ₁ ξ₂ : ∀ N, ι N → Ω N → E} {ζ₁ ζ₂ : ∀ N, ι N → Ω N → ℝ}
    (h₁ : IsAsymptoticallyDominated P U ξ₁ ζ₁) (h₂ : IsAsymptoticallyDominated P U ξ₂ ζ₂) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ ξ₁ N u ω + ξ₂ N u ω)
      (fun N u ω ↦ ζ₁ N u ω + ζ₂ N u ω) := by
  refine h₁.of_event_subset_union h₂ id (fun hε ↦ hε) fun {_} _ ↦ ⟨0, fun {_} _ u _ ω hω ↦ ?_⟩
  simp only [id_eq, mem_ofPred_eq, mem_union] at hω ⊢
  have := norm_add_le (ξ₁ _ u ω) (ξ₂ _ u ω); by_contra hnot; push Not at hnot; linarith

private lemma const_le_rpow_half {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → c ≤ (N : ℝ) ^ (ε / 2) := by
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (c ^ (2 / ε)); refine ⟨N₂, fun N hN ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (by positivity)
    (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN)).le (half_pos hε).le
  rwa [← Real.rpow_mul hc, show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one] at hpow

/-- Additive closure with shared scale: `ξ₁ ≺ ζ` and `ξ₂ ≺ ζ` imply `ξ₁ + ξ₂ ≺ ζ`. -/
theorem IsAsymptoticallyDominated.add_same {E : Type*} [SeminormedAddCommGroup E]
    [∀ N, IsFiniteMeasure (P N)] {ξ₁ ξ₂ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h₁ : IsAsymptoticallyDominated P U ξ₁ ζ) (h₂ : IsAsymptoticallyDominated P U ξ₂ ζ) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ ξ₁ N u ω + ξ₂ N u ω) ζ := by
  refine h₁.of_event_subset_union h₂ (· / 2) half_pos fun {ε} hε ↦ ?_
  obtain ⟨N₂, hN₂⟩ := const_le_rpow_half zero_le_two hε
  refine ⟨max 1 N₂, fun {N} hN u _ ω hω ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  rcases le_or_gt 0 (ζ N u ω) with hζ | hζ
  · have h2 : 2 * ((N : ℝ) ^ (ε / 2) * ζ N u ω) ≤ (N : ℝ) ^ ε * ζ N u ω := by
      rw [show (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by
        rw [← Real.rpow_add hN_pos, add_halves], mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN₂ N ((le_max_right _ _).trans hN)) (by positivity)
    have := norm_add_le (ξ₁ N u ω) (ξ₂ N u ω); by_contra hnot; push Not at hnot; linarith
  · exact Or.inl (lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hζ) (norm_nonneg _))

private lemma IsAsymptoticallyDominated.const_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    [∀ N, IsFiniteMeasure (P N)] {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ) {c : ℝ} (hc : 0 ≤ c) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ c * ‖ξ N u ω‖) ζ := fun ε hε D hD ↦ by
  obtain ⟨N₁, hN₁⟩ := h (ε / 2) (half_pos hε) D hD
  obtain ⟨N₂, hN₂⟩ := const_le_rpow_half hc hε
  refine ⟨max 1 (max N₁ N₂), fun N hN u hu ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
  have hc_le := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) u hu)
  simp only [mem_ofPred_eq, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))] at hω ⊢
  rcases le_or_gt 0 (ζ N u ω) with hζ | hζ
  · have hprod : c * ((N : ℝ) ^ (ε / 2) * ζ N u ω) ≤ (N : ℝ) ^ ε * ζ N u ω := by
      rw [show (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by
        rw [← Real.rpow_add hN_pos, add_halves], mul_assoc]
      exact mul_le_mul_of_nonneg_right hc_le (by positivity)
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hprod hω) hc
  · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hζ) (norm_nonneg _)

/-- Scalar absorption: `ξ ≺ ζ` implies `c • ξ ≺ ζ` for every constant scalar `c`. -/
theorem IsAsymptoticallyDominated.const_smul {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P U ξ ζ) (c : 𝕜) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ c • ξ N u ω) ζ :=
  (h.const_mul_norm (norm_nonneg c)).mono (fun _ _ _ _ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg _))])
    (fun _ _ _ _ ↦ le_rfl)

/-- Multiplicative closure in any `SeminormedRing` (in particular `ℝ` and `ℂ`). -/
theorem IsAsymptoticallyDominated.mul {E : Type*} [SeminormedRing E] [∀ N, IsFiniteMeasure (P N)]
    {ξ₁ ξ₂ : ∀ N, ι N → Ω N → E} {ζ₁ ζ₂ : ∀ N, ι N → Ω N → ℝ}
    (h₁ : IsAsymptoticallyDominated P U ξ₁ ζ₁) (h₂ : IsAsymptoticallyDominated P U ξ₂ ζ₂) :
    IsAsymptoticallyDominated P U (fun N u ω ↦ ξ₁ N u ω * ξ₂ N u ω)
      (fun N u ω ↦ ζ₁ N u ω * ζ₂ N u ω) := by
  refine h₁.of_event_subset_union h₂ (· / 2) half_pos fun {ε} _ ↦ ⟨1, fun {N} hN u _ ω hω ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hnot; push Not at hnot
  have hsplit : (N : ℝ) ^ ε * (ζ₁ N u ω * ζ₂ N u ω) =
      ((N : ℝ) ^ (ε / 2) * ζ₁ N u ω) * ((N : ℝ) ^ (ε / 2) * ζ₂ N u ω) := by
    rw [show (N : ℝ) ^ ε = (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) by
      rw [← Real.rpow_add hN_pos, add_halves]]; ring
  have hmul : ‖ξ₁ N u ω‖ * ‖ξ₂ N u ω‖ ≤ (N : ℝ) ^ ε * (ζ₁ N u ω * ζ₂ N u ω) := by
    rw [hsplit]; exact mul_le_mul hnot.1 hnot.2 (norm_nonneg _) ((norm_nonneg _).trans hnot.1)
  linarith [norm_mul_le (ξ₁ N u ω) (ξ₂ N u ω)]

/-- Constant-scaled pullback transfer of `IsAsymptoticallyDominated` along index maps `g N`. -/
theorem IsAsymptoticallyDominated.of_norm_le_pullback {ι₁ ι₂ : ℕ → Type*} {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [∀ N, IsFiniteMeasure (P N)]
    {U₁ : ∀ N, Set (ι₁ N)} {V : ∀ N, Set (ι₂ N)}
    {ξ₁ : ∀ N, ι₁ N → Ω N → E₁} {ξ₂ : ∀ N, ι₂ N → Ω N → E₂}
    {ζ₁ : ∀ N, ι₁ N → Ω N → ℝ} {ζ₂ : ∀ N, ι₂ N → Ω N → ℝ}
    (h : IsAsymptoticallyDominated P V ξ₂ ζ₂) {c : ℝ} (hc : 0 ≤ c) (g : ∀ N, ι₁ N → ι₂ N)
    (hmem : ∀ N, 1 ≤ N → ∀ u ∈ U₁ N, g N u ∈ V N)
    (hξ : ∀ N, 1 ≤ N → ∀ u ∈ U₁ N, ∀ ω, ‖ξ₁ N u ω‖ ≤ c * ‖ξ₂ N (g N u) ω‖)
    (hζ : ∀ N, 1 ≤ N → ∀ u ∈ U₁ N, ∀ ω, ζ₂ N (g N u) ω ≤ ζ₁ N u ω) :
    IsAsymptoticallyDominated P U₁ ξ₁ ζ₁ := fun ε hε D hD ↦ by
  obtain ⟨N₀, hN₀⟩ := (h.const_mul_norm hc) ε hε D hD
  refine ⟨max 1 N₀, fun N hN u hu ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (hN₀ N ((le_max_right _ _).trans hN) (g N u) (hmem N hN1 u hu))
  simp only [mem_ofPred_eq, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))] at hω ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hζ N hN1 u hu ω) (by positivity))
    (lt_of_lt_of_le hω (hξ N hN1 u hu ω))

/-- **Convergence in probability from stochastic domination by a negative power of `N`.** -/
theorem IsAsymptoticallyDominated.tendsto_measureReal_gt_zero {E : Type*}
    [SeminormedAddCommGroup E] [∀ N, IsFiniteMeasure (P N)]
    {ξ : ∀ N, ι N → Ω N → E} {ζ : ∀ N, ι N → Ω N → ℝ} (h : IsAsymptoticallyDominated P U ξ ζ)
    {u : ∀ N, ι N} (hu : ∀ᶠ N in atTop, u N ∈ U N)
    {a : ℕ → ℝ} (hζ : ∀ᶠ N in atTop, ∀ ω, ζ N (u N) ω ≤ a N)
    (ha : ∃ α : ℝ, 0 < α ∧ ∀ᶠ N in atTop, a N ≤ (N : ℝ) ^ (-α)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P N).real {ω | δ < ‖ξ N (u N) ω‖}) atTop (𝓝 0) := by
  obtain ⟨α, hα, ha_le⟩ := ha
  obtain ⟨N₀, hN₀⟩ := h (α / 2) (half_pos hα) 1 zero_lt_one
  have hsmall : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(α / 2)) ≤ δ :=
    (((tendsto_rpow_neg_atTop (half_pos hα)).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hδ)).mono fun _ hlt ↦ hlt.le
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hu, hζ, ha_le, hsmall, eventually_ge_atTop (max 1 N₀)] with N huN hζN haN hsm hge
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_left _ _).trans hge)
  exact (measureReal_mono fun ω hω ↦ lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_left ((hζN ω).trans haN) (by positivity)).trans
      (by rw [← Real.rpow_add hN_pos, show α / 2 + -α = -(α / 2) by ring]; exact hsm)) hω).trans
    ((hN₀ N ((le_max_right _ _).trans hge) (u N) huN).trans_eq (Real.rpow_neg_one (N : ℝ)))
end StochDom

/-- **Positive witness on `rademacherMeasure`.** The Rademacher coordinate satisfies `x ≺ 1`. -/
theorem isAsymptoticallyDominated_rademacher_id :
    IsAsymptoticallyDominated (fun _ : ℕ ↦ rademacherMeasure) (fun _ ↦ (univ : Set Unit))
      (fun _ _ x ↦ x) (fun _ _ _ ↦ (1 : ℝ)) := fun ε hε _ _ ↦ ⟨1, fun N hN _ _ ↦ by
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
  have hm : MeasurableSet {x : ℝ | (N : ℝ) ^ ε * 1 < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [measureReal_def, show rademacherMeasure {x : ℝ | (N : ℝ) ^ ε * 1 < ‖x‖} = 0 by
    rw [rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]; simp [not_lt.mpr h1],
    ENNReal.toReal_zero]; positivity⟩

/-- **Negative witness on `rademacherMeasure`.** The constant `1` is not dominated by `N⁻¹`. -/
theorem not_isAsymptoticallyDominated_rademacher_one_inv :
    ¬ IsAsymptoticallyDominated (fun _ : ℕ ↦ rademacherMeasure) (fun _ ↦ (univ : Set Unit))
        (fun _ _ _ ↦ (1 : ℝ)) (fun N _ _ ↦ (N : ℝ)⁻¹) := by
  intro h; obtain ⟨N₀, hN₀⟩ := h (1 / 2) (by norm_num) 1 zero_lt_one
  let N : ℕ := max 2 N₀; have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_max_left 2 N₀
  have hbound := hN₀ N (le_max_right 2 N₀) () (mem_univ ())
  have hlt1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ)⁻¹ < 1 := by
    rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add (by linarith),
      show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  rw [show {x : ℝ | (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ)⁻¹ < ‖(1 : ℝ)‖} = univ by
      ext; simpa [norm_one] using hlt1, probReal_univ, Real.rpow_neg_one] at hbound
  linarith [inv_anti₀ zero_lt_two hN2]

/-! ### Uniform finite moments and standard Wigner matrices -/

section UniformMoments
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
/-- Uniform finite `L^p` moments of all orders `p ≥ 1` for rescaled entries `√N H_{ij}`. -/
def HasUniformMoments (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (P : ∀ N, Measure (Ω N))
    (μ : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → 0 < μ p ∧ ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
    MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) p (P N) ∧
    ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ p ∂(P N) ≤ μ p

/-- Definitional expansion of `ProbabilityTheory.HasUniformMoments`. -/
theorem hasUniformMoments_def (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (P : ∀ N, Measure (Ω N))
    (μ : ℕ → ℝ) : HasUniformMoments H P μ ↔
      ∀ p : ℕ, 1 ≤ p → 0 < μ p ∧ ∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) p (P N) ∧
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ p ∂(P N) ≤ μ p := Iff.rfl

/-- Negation preserves `ProbabilityTheory.HasUniformMoments`. -/
theorem HasUniformMoments.neg {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {P : ∀ N, Measure (Ω N)}
    {μ : ℕ → ℝ} (h : HasUniformMoments H P μ) : HasUniformMoments (fun N ω ↦ -H N ω) P μ :=
  fun p hp ↦ ⟨(h p hp).1, fun N hN i j ↦ by
    simp_rw [Matrix.neg_apply, mul_neg]
    exact ⟨((h p hp).2 N hN i j).1.neg, by simpa only [norm_neg] using ((h p hp).2 N hN i j).2⟩⟩

/-- **Subexponential-to-moment transfer.** Uniform subexponential tails on `√N H_{ij}` imply
`HasUniformMoments` with `μ p = B * Γ(p / ϑ + 1)`. -/
theorem hasUniformMoments_of_hasSubexpTail {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {ϑ B : ℝ}
    (hmeas : ∀ N, 1 ≤ N → ∀ i j : Fin N, AEMeasurable (fun ω ↦ H N ω i j) (P N))
    (htail : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) :
    HasUniformMoments H P (fun p ↦ B * Real.Gamma ((p : ℝ) / ϑ + 1)) := by
  have ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ _ _ _).mp (htail 1 le_rfl 0 0)
  intro p _
  refine ⟨mul_pos hB (Real.Gamma_pos_of_pos (by positivity)), fun N hN i j ↦ ?_⟩
  have hm := (hmeas N hN i j).const_mul ((Real.sqrt N : ℝ) : ℂ)
  exact ⟨(htail N hN i j).memLp_of_nat hm p, (htail N hN i j).integral_norm_pow_le hm p⟩
end UniformMoments

/-- GOE (`β = 1`) has uniform finite moments of all orders `p ≥ 1`. -/
theorem hasUniformMoments_gaussianEnsemble_one :
    HasUniformMoments (gaussianEnsemble 1) gaussianMatrixMeasure
      (fun p ↦ 2 * Real.exp 1 * Real.Gamma ((p : ℝ) + 1)) := by
  simpa only [div_one] using hasUniformMoments_of_hasSubexpTail (H := gaussianEnsemble 1)
    (P := gaussianMatrixMeasure) (ϑ := 1) (B := 2 * Real.exp 1)
    (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      (isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)).2.2.2.2.1 i j).aemeasurable)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_one N hN i j)

/-- GUE (`β = 2`) has uniform finite moments of all orders `p ≥ 1`. -/
theorem hasUniformMoments_gaussianEnsemble_two :
    HasUniformMoments (gaussianEnsemble 2) gaussianMatrixMeasure
      (fun p ↦ 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) := by
  simpa only [div_one] using hasUniformMoments_of_hasSubexpTail (H := gaussianEnsemble 2)
    (P := gaussianMatrixMeasure) (ϑ := 1) (B := 4 * Real.exp (1 / 2))
    (fun N hN i j ↦ (((isGeneralizedWignerMatrix_def _ _ _ _).mp
      (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN)).2.2.2.1 i j).aemeasurable)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_two N hN i j)

/-- Negative witness: the growing scalar ensemble `N • I_N` has no uniform moment bound `μ`. -/
theorem not_hasUniformMoments_scaling_diag (μ : ℕ → ℝ) :
    ¬ HasUniformMoments
      (fun N (_ : Fin N × Fin N → ℝ) ↦ (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
      gaussianMatrixMeasure μ := by
  intro h
  obtain ⟨_, h1⟩ := h 1 le_rfl
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (μ 1) 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    exact_mod_cast this.le
  have hbd := (h1 N hN1 ⟨0, hN1⟩ ⟨0, hN1⟩).2
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN1)
  have heval : ∫ _ : Fin N × Fin N → ℝ,
      ‖((Real.sqrt N : ℝ) : ℂ) *
        ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) ⟨0, hN1⟩ ⟨0, hN1⟩‖ ^ 1
      ∂gaussianMatrixMeasure N = Real.sqrt N * N := by
    simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [heval] at hbd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hμ_lt : μ 1 < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
  nlinarith

section StandardWigner
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
/-- Standard Wigner matrix predicate: an asymptotic Wigner matrix with profile `(1, c₂, c₂)` whose
off-diagonal entries all have exact variance `N⁻¹`. -/
def IsStandardWignerMatrix (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (c₂ : ℝ) : Prop :=
  IsAsymptoticWignerMatrix H P 1 c₂ c₂ ∧ ∀ i j : Fin N, i ≠ j → ∫ ω, ‖H ω i j‖ ^ 2 ∂P = (N : ℝ)⁻¹

/-- Definitional expansion of `ProbabilityTheory.IsStandardWignerMatrix`. -/
theorem isStandardWignerMatrix_def (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (c₂ : ℝ) :
    IsStandardWignerMatrix H P c₂ ↔ IsAsymptoticWignerMatrix H P 1 c₂ c₂ ∧
      ∀ i j : Fin N, i ≠ j → ∫ ω, ‖H ω i j‖ ^ 2 ∂P = (N : ℝ)⁻¹ := Iff.rfl

/-- Every standard Wigner matrix is pointwise Hermitian. -/
theorem IsStandardWignerMatrix.isHermitian {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₂ : ℝ} (h : IsStandardWignerMatrix H P c₂) (ω : Ω) : (H ω).IsHermitian := h.1.isHermitian ω

/-- Negation preserves `ProbabilityTheory.IsStandardWignerMatrix`. -/
theorem IsStandardWignerMatrix.neg {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₂ : ℝ}
    (h : IsStandardWignerMatrix H P c₂) : IsStandardWignerMatrix (fun ω ↦ -H ω) P c₂ :=
  ⟨h.1.neg, fun i j hij ↦ by simpa using h.2 i j hij⟩
end StandardWigner

/-- **GOE is a standard Wigner matrix** with upper variance bound `c₂ = 2`. -/
theorem isStandardWignerMatrix_gaussianEnsemble_one (N : ℕ) (hN : 0 < N) :
    IsStandardWignerMatrix (gaussianEnsemble 1 N) (gaussianMatrixMeasure N) 2 := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isAsymptoticWignerMatrix_gaussianEnsemble_one N hN) with
    ⟨h1, h2, _, hh, hm, hi, hlp, h0, hrow, hlo, hhi⟩
  refine ⟨(isAsymptoticWignerMatrix_def _ _ _ _ _).mpr
    ⟨h1, h2, by norm_num, hh, hm, hi, hlp, h0, fun i ↦
      (hrow i).trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)), hlo, hhi⟩,
    fun i j hij ↦ ?_⟩
  have hlt_int : ∀ a b : Fin N, a < b →
      ∫ g, ‖gaussianEnsemble 1 N g a b‖ ^ 2 ∂gaussianMatrixMeasure N = (N : ℝ)⁻¹ := fun a b hab ↦ by
    simp_rw [show ∀ g, ‖gaussianEnsemble 1 N g a b‖ ^ 2 = (N : ℝ)⁻¹ * g (a, b) ^ 2 from fun g ↦ by
      rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hab, norm_mul, mul_pow, norm_inv,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), sq_abs],
      integral_const_mul]
    have hsq : ∫ g, g (a, b) ^ 2 ∂gaussianMatrixMeasure N = 1 :=
      ((hasLaw_eval_gaussianMatrixMeasure N (a, b)).integral_comp (f := fun x : ℝ ↦ x ^ 2)
        (measurable_id.pow_const 2).aestronglyMeasurable).trans
        (by rw [integral_sq_gaussianReal]; simp)
    rw [hsq, mul_one]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_int i j hlt
  · simp_rw [show ∀ g, ‖gaussianEnsemble 1 N g i j‖ = ‖gaussianEnsemble 1 N g j i‖ from fun g ↦ by
      rw [← norm_star, show star (gaussianEnsemble 1 N g i j) = gaussianEnsemble 1 N g j i by
        simpa [Matrix.conjTranspose_apply] using
          congr_fun (congr_fun (isHermitian_gaussianEnsemble 1 N g) j) i]]
    exact hlt_int j i hgt

/-- **GUE is a standard Wigner matrix** with upper variance bound `c₂ = 1`. -/
theorem isStandardWignerMatrix_gaussianEnsemble_two (N : ℕ) (hN : 0 < N) :
    IsStandardWignerMatrix (gaussianEnsemble 2 N) (gaussianMatrixMeasure N) 1 := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix with
    ⟨h1, h2, _, hh, hm, hi, hlp, h0, hrow, hlo, hhi⟩
  refine ⟨(isAsymptoticWignerMatrix_def _ _ _ _ _).mpr
    ⟨h1, h2, zero_le_one, hh, hm, hi, hlp, h0, fun i ↦
      (hrow i).trans (div_le_div_of_nonneg_right zero_le_one (Nat.cast_nonneg N)), hlo, hhi⟩,
    fun i j hij ↦ by
      have hle := hhi i j; have hge := hlo i j hij; rw [one_div] at hle hge; linarith⟩

/-- Negative witness: for `2 ≤ N`, the zero matrix fails `IsStandardWignerMatrix` for every
`c₂`. -/
theorem not_isStandardWignerMatrix_zero {N : ℕ} (hN : 2 ≤ N) (c₂ : ℝ) :
    ¬ IsStandardWignerMatrix
      (fun _ : Fin N × Fin N → ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℂ))
      (gaussianMatrixMeasure N) c₂ := by
  intro h
  have hvar := h.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  simp only [Matrix.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero] at hvar
  exact (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < N))).ne hvar

/-! ### Semicircle symmetric rank, Kolmogorov--Smirnov distance, and edge density bound -/

/-- Symmetric distance `min (k + 1) (N - k)` of an index `k : Fin N` from the spectral edges. -/
def semicircleSymmetricRank (N : ℕ) (k : Fin N) : ℕ := min (k.val + 1) (N - k.val)

/-- Definitional expansion of `ProbabilityTheory.semicircleSymmetricRank`. -/
theorem semicircleSymmetricRank_def (N : ℕ) (k : Fin N) :
    semicircleSymmetricRank N k = min (k.val + 1) (N - k.val) := (rfl)

/-- Every index `k : Fin N` has symmetric edge rank at least `1`. -/
theorem one_le_semicircleSymmetricRank {N : ℕ} (k : Fin N) : 1 ≤ semicircleSymmetricRank N k :=
  le_min (Nat.succ_le_succ (Nat.zero_le _)) (Nat.sub_pos_of_lt k.isLt)

/-- Every index `k : Fin N` has symmetric edge rank at most `N`. -/
theorem semicircleSymmetricRank_le {N : ℕ} (k : Fin N) : semicircleSymmetricRank N k ≤ N :=
  (min_le_right _ _).trans (Nat.sub_le N k.val)

/-- Reflection invariance of `ProbabilityTheory.semicircleSymmetricRank` under `Fin.rev`. -/
@[simp] theorem semicircleSymmetricRank_rev {N : ℕ} (k : Fin N) :
    semicircleSymmetricRank N k.rev = semicircleSymmetricRank N k := by
  rw [semicircleSymmetricRank_def, semicircleSymmetricRank_def, Fin.val_rev]; have := k.isLt; omega

section KolmogorovDist
variable {N : ℕ} [NeZero N]
/-- Kolmogorov--Smirnov distance between the empirical spectral distribution of a Hermitian matrix
`A` and the standard variance-`1` semicircle law `semicircleReal 0 1`. -/
def semicircleKolmogorovDist (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) : ℝ :=
  ⨆ x : ℝ, |cdf (A.spectralMeasure hA : Measure ℝ) x - cdf (semicircleReal 0 1) x|

/-- Definitional expansion of `ProbabilityTheory.semicircleKolmogorovDist`. -/
theorem semicircleKolmogorovDist_def (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    semicircleKolmogorovDist A hA =
      ⨆ x : ℝ, |cdf (A.spectralMeasure hA : Measure ℝ) x - cdf (semicircleReal 0 1) x| := (rfl)

/-- `ProbabilityTheory.semicircleKolmogorovDist` is nonnegative. -/
theorem semicircleKolmogorovDist_nonneg (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    0 ≤ semicircleKolmogorovDist A hA := Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Pointwise CDF discrepancy is bounded above by `semicircleKolmogorovDist`. -/
theorem abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (x : ℝ) :
    |cdf (A.spectralMeasure hA : Measure ℝ) x - cdf (semicircleReal 0 1) x| ≤
      semicircleKolmogorovDist A hA :=
  le_ciSup (f := fun y : ℝ ↦
      |cdf (A.spectralMeasure hA : Measure ℝ) y - cdf (semicircleReal 0 1) y|)
    ⟨1, by rintro _ ⟨y, rfl⟩; rw [abs_le]; exact
      ⟨by linarith [cdf_nonneg (A.spectralMeasure hA : Measure ℝ) y,
          cdf_le_one (semicircleReal 0 1) y],
        by linarith [cdf_le_one (A.spectralMeasure hA : Measure ℝ) y,
          cdf_nonneg (semicircleReal 0 1) y]⟩⟩ x

/-- Universal characterization of upper bounds on `ProbabilityTheory.semicircleKolmogorovDist`. -/
theorem semicircleKolmogorovDist_le_iff (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    {r : ℝ} : semicircleKolmogorovDist A hA ≤ r ↔
      ∀ x : ℝ, |cdf (A.spectralMeasure hA : Measure ℝ) x - cdf (semicircleReal 0 1) x| ≤ r :=
  ⟨fun h x ↦ (abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist A hA x).trans h, ciSup_le⟩

private lemma cdf_spectralMeasure_eq_card_div (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (x : ℝ) : cdf (A.spectralMeasure hA : Measure ℝ) x =
      ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ k ≤ x).card : ℝ) /
        N := by
  rw [cdf_eq_real, hA.spectralMeasure_real_Iic]; congr 1; exact_mod_cast Fintype.card_fin N

private lemma semicircleKolmogorovDist_neg_le (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    semicircleKolmogorovDist (-A) hA.neg ≤ semicircleKolmogorovDist A hA := by
  rw [semicircleKolmogorovDist_le_iff]; intro x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set S : Finset (Fin (Fintype.card (Fin N))) := Finset.univ.filter fun k ↦ hA.eigenvalues₀ k < -x
  have hcdf_neg : cdf ((-A).spectralMeasure hA.neg : Measure ℝ) x = 1 - (S.card : ℝ) / N := by
    rw [cdf_spectralMeasure_eq_card_div (-A) hA.neg x]
    have hcard_eq : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
          hA.neg.eigenvalues₀ k ≤ x).card =
        (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦ -x ≤ hA.eigenvalues₀ k).card := by
      refine Finset.card_bij (fun k _ ↦ k.rev) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩) <;> simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at *
      · rw [hA.eigenvalues₀_neg] at hk; linarith
      · rw [hA.eigenvalues₀_neg, Fin.rev_rev]; linarith
    have hcomplN : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        -x ≤ hA.eigenvalues₀ k).card + S.card = N := by
      simpa only [not_le, Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun k : Fin (Fintype.card (Fin N)) ↦ -x ≤ hA.eigenvalues₀ k)
    have hcompl : ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        -x ≤ hA.eigenvalues₀ k).card : ℝ) + (S.card : ℝ) = N := by exact_mod_cast hcomplN
    rw [hcard_eq, show ((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
      -x ≤ hA.eigenvalues₀ k).card : ℝ) = N - S.card by linarith, sub_div, div_self hN_pos.ne']
  set δ : ℝ := if hS : S.Nonempty then (-x - S.sup' hS hA.eigenvalues₀) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hS
    · linarith [(Finset.sup'_lt_iff hS).mpr fun k hk ↦ (Finset.mem_filter.mp hk).2]
    · exact zero_lt_one
  let y : ℕ → ℝ := fun n ↦ -x - δ / ((n : ℝ) + 1)
  have hy_cdf : ∀ n, cdf (A.spectralMeasure hA : Measure ℝ) (y n) = (S.card : ℝ) / N := fun n ↦ by
    rw [cdf_spectralMeasure_eq_card_div A hA (y n)]
    refine congrArg (fun s : Finset _ ↦ (s.card : ℝ) / N) (Finset.filter_congr fun k _ ↦ ?_)
    have hyn_lt : y n < -x := by
      dsimp only [y]; linarith [div_pos hδ_pos (by positivity : (0 : ℝ) < n + 1)]
    refine ⟨fun hk ↦ hk.trans_lt hyn_lt, fun hk ↦ ?_⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hS : S.Nonempty := ⟨k, hkS⟩
    have hle_sup := Finset.le_sup' hA.eigenvalues₀ hkS
    have hδ_eq : δ = (-x - S.sup' hS hA.eigenvalues₀) / 2 := dite_eq_left hS
    have hdiv_le : δ / ((n : ℝ) + 1) ≤ δ :=
      div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [y]; linarith
  have hy_tendsto : Tendsto y atTop (𝓝 (-x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (show Tendsto
      (fun n : ℕ ↦ δ / ((n : ℝ) + 1)) atTop (𝓝 0) by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := δ)).mul (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
  have hle_lim := le_of_tendsto ((tendsto_const_nhds.sub ((hasDerivAt_cdf_semicircleReal_zero_one
    (-x)).continuousAt.tendsto.comp hy_tendsto)).abs) (Eventually.of_forall fun n ↦ by
      simpa only [Function.comp_def, hy_cdf n] using
        abs_cdf_spectralMeasure_sub_le_semicircleKolmogorovDist A hA (y n))
  rw [cdf_semicircleReal_zero_one_neg] at hle_lim; rw [hcdf_neg]
  simpa only [show 1 - (S.card : ℝ) / N - cdf (semicircleReal 0 1) x =
      -((S.card : ℝ) / N - (1 - cdf (semicircleReal 0 1) x)) by ring, abs_neg] using hle_lim

/-- Reflection symmetry of `semicircleKolmogorovDist` under matrix negation. -/
@[simp] theorem semicircleKolmogorovDist_neg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    semicircleKolmogorovDist (-A) hA.neg = semicircleKolmogorovDist A hA :=
  le_antisymm (semicircleKolmogorovDist_neg_le A hA)
    (by simpa only [neg_neg] using semicircleKolmogorovDist_neg_le (-A) hA.neg)
end KolmogorovDist

/-- Explicit semicircle edge-density comparison constant `π⁻¹ (3π / √2)^(1/3)`. -/
def semicircleEdgeDensityConst : ℝ := Real.pi⁻¹ * (3 * Real.pi / Real.sqrt 2) ^ ((1 : ℝ) / 3)

/-- Definitional expansion of `ProbabilityTheory.semicircleEdgeDensityConst`. -/
theorem semicircleEdgeDensityConst_def :
    semicircleEdgeDensityConst = Real.pi⁻¹ * (3 * Real.pi / Real.sqrt 2) ^ ((1 : ℝ) / 3) := (rfl)

/-- `ProbabilityTheory.semicircleEdgeDensityConst` is strictly positive. -/
theorem semicircleEdgeDensityConst_pos : 0 < semicircleEdgeDensityConst := by
  rw [semicircleEdgeDensityConst_def]; positivity

/-- Explicit rigidity-to-Kolmogorov--Smirnov constant
`max 4 ((4 * semicircleEdgeDensityConst)^(3/2))`. -/
def semicircleKolmogorovRigidityConst : ℝ :=
  max 4 ((4 * semicircleEdgeDensityConst) ^ ((3 : ℝ) / 2))

/-- Definitional expansion of `ProbabilityTheory.semicircleKolmogorovRigidityConst`. -/
theorem semicircleKolmogorovRigidityConst_def :
    semicircleKolmogorovRigidityConst =
      max 4 ((4 * semicircleEdgeDensityConst) ^ ((3 : ℝ) / 2)) := (rfl)

/-- `ProbabilityTheory.semicircleKolmogorovRigidityConst` is at least `4`. -/
theorem four_le_semicircleKolmogorovRigidityConst : 4 ≤ semicircleKolmogorovRigidityConst :=
  le_max_left _ _

/-- `ProbabilityTheory.semicircleKolmogorovRigidityConst` is strictly positive. -/
theorem semicircleKolmogorovRigidityConst_pos : 0 < semicircleKolmogorovRigidityConst :=
  lt_of_lt_of_le (by norm_num) four_le_semicircleKolmogorovRigidityConst

private lemma integral_stdSemicircleDensity_eq_cdf_sub (a b : ℝ) :
    ∫ s in a..b, stdSemicircleDensity s =
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x)
    (continuous_stdSemicircleDensity.intervalIntegrable a b)

private lemma sqrt_two_div_three_pi_mul_rpow_le_cdf_of_nonpos {y : ℝ}
    (hy_ge : -2 ≤ y) (hy_le : y ≤ 0) :
    Real.sqrt 2 / (3 * Real.pi) * (y + 2) ^ ((3 : ℝ) / 2) ≤ cdf (semicircleReal 0 1) y := by
  let dg : ℝ → ℝ := fun s ↦ Real.sqrt 2 / (2 * Real.pi) * Real.sqrt (s + 2)
  have hint_dg : IntervalIntegrable dg volume (-2) y :=
    Continuous.intervalIntegrable (by dsimp only [dg]; fun_prop) (-2) y
  rw [show cdf (semicircleReal 0 1) y = ∫ s in (-2 : ℝ)..y, stdSemicircleDensity s by
      rw [integral_stdSemicircleDensity_eq_cdf_sub,
        cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero],
    show Real.sqrt 2 / (3 * Real.pi) * (y + 2) ^ ((3 : ℝ) / 2) = ∫ s in (-2 : ℝ)..y, dg s by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy_ge
        ((continuous_const.mul ((continuous_id.add continuous_const).rpow_const
          (p := (3 : ℝ) / 2) fun _ ↦ Or.inr (by norm_num))).continuousOn) (fun s _ ↦ by
            refine (((hasDerivAt_id s).add_const 2).rpow_const (p := (3 : ℝ) / 2)
              (Or.inr (by norm_num)) |>.const_mul (Real.sqrt 2 / (3 * Real.pi))).congr_deriv ?_
            simp only [dg, Real.sqrt_eq_rpow]; norm_num; ring) hint_dg]; simp]
  refine intervalIntegral.integral_mono_on hy_ge hint_dg
    (continuous_stdSemicircleDensity.intervalIntegrable (-2) y) fun s hs ↦ ?_
  dsimp only [dg]
  rw [stdSemicircleDensity_def, div_mul_eq_mul_div, ← Real.sqrt_mul zero_le_two, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs.2.trans hy_le])) (by positivity)

/-- **Semicircle edge-density comparison inequality.** For all `y ∈ ℝ`,
`stdSemicircleDensity y ≤ semicircleEdgeDensityConst * (min (F_sc y) (1 - F_sc y)) ^ (1/3)`. -/
theorem stdSemicircleDensity_le_mul_min_cdf_rpow (y : ℝ) :
    stdSemicircleDensity y ≤
      semicircleEdgeDensityConst *
        (min (cdf (semicircleReal 0 1) y) (1 - cdf (semicircleReal 0 1) y)) ^ ((1 : ℝ) / 3) := by
  have hmin_nn : 0 ≤ min (cdf (semicircleReal 0 1) y) (1 - cdf (semicircleReal 0 1) y) :=
    le_min (cdf_nonneg _ y) (sub_nonneg.mpr (cdf_le_one _ y))
  by_cases hy : y ∈ Icc (-2 : ℝ) 2
  · have habs : |y| ≤ 2 := abs_le.mpr hy; have habs_nn : 0 ≤ 2 - |y| := by linarith
    have hlow : Real.sqrt 2 / (3 * Real.pi) * (2 - |y|) ^ ((3 : ℝ) / 2) ≤
        min (cdf (semicircleReal 0 1) y) (1 - cdf (semicircleReal 0 1) y) := by
      rcases le_total y 0 with hy0 | hy0
      · have : cdf (semicircleReal 0 1) y ≤ 1 / 2 := by
          simpa only [cdf_semicircleReal_zero_one_zero] using monotone_cdf (semicircleReal 0 1) hy0
        rw [min_eq_left (by linarith), abs_of_nonpos hy0]
        simpa [sub_neg_eq_add, add_comm] using
          sqrt_two_div_three_pi_mul_rpow_le_cdf_of_nonpos hy.1 hy0
      · have : 1 / 2 ≤ cdf (semicircleReal 0 1) y := by
          simpa only [cdf_semicircleReal_zero_one_zero] using monotone_cdf (semicircleReal 0 1) hy0
        rw [min_eq_right (by linarith), ← cdf_semicircleReal_zero_one_neg, abs_of_nonneg hy0]
        simpa [sub_eq_add_neg, add_comm] using
          sqrt_two_div_three_pi_mul_rpow_le_cdf_of_nonpos (by linarith [hy.2]) (by linarith)
    have hdiv : (2 - |y|) ^ ((3 : ℝ) / 2) ≤ (3 * Real.pi / Real.sqrt 2) *
        min (cdf (semicircleReal 0 1) y) (1 - cdf (semicircleReal 0 1) y) := by
      rw [show (2 - |y|) ^ ((3 : ℝ) / 2) = (3 * Real.pi / Real.sqrt 2) *
          (Real.sqrt 2 / (3 * Real.pi) * (2 - |y|) ^ ((3 : ℝ) / 2)) by
        have := Real.pi_ne_zero; have := (Real.sqrt_pos.mpr zero_lt_two).ne'; field_simp]
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_mul habs_nn, show ((3 : ℝ) / 2) * ((1 : ℝ) / 3) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hmin_nn] at hrpow
    calc stdSemicircleDensity y = (2 * Real.pi)⁻¹ * Real.sqrt (4 - y ^ 2) :=
            stdSemicircleDensity_def y
      _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (2 ^ 2 * (2 - |y|)) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by nlinarith [sq_abs y, abs_nonneg y])) (by positivity)
      _ = Real.pi⁻¹ * Real.sqrt (2 - |y|) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
          have := Real.pi_ne_zero; field_simp
      _ ≤ Real.pi⁻¹ * ((3 * Real.pi / Real.sqrt 2) ^ ((1 : ℝ) / 3) *
            (min (cdf (semicircleReal 0 1) y) (1 - cdf (semicircleReal 0 1) y)) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = _ := by rw [semicircleEdgeDensityConst_def]; ring
  · rw [show stdSemicircleDensity y = 0 by
      rw [stdSemicircleDensity_def, Real.sqrt_eq_zero_of_nonpos, mul_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hy; rcases hy with h | h <;> nlinarith]
    exact mul_nonneg semicircleEdgeDensityConst_pos.le (Real.rpow_nonneg hmin_nn _)

/-! ### Deterministic rigidity to optimal Kolmogorov--Smirnov rate -/

private lemma cdf_classicalLocation_rev {N : ℕ} (j : Fin N) :
    cdf (semicircleReal 0 1) (semicircleClassicalLocation N j.rev) = ((j.val : ℝ) + 1 / 2) / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hj_le : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  rw [semicircleClassicalLocation_def, show ((N : ℝ) - (j.rev.val : ℝ) - 1 / 2) / N =
      ((j.val : ℝ) + 1 / 2) / N by rw [Fin.val_rev, Nat.cast_sub j.isLt, Nat.cast_succ]; ring]
  exact cdf_semicircleQuantile ⟨div_pos (by linarith [Nat.cast_nonneg (α := ℝ) j.val]) hN,
    (div_lt_one hN).mpr (by linarith)⟩

private lemma min_cdf_le_symmRank_add {N : ℕ} (j : Fin N) {t η : ℝ}
    (ht_le : cdf (semicircleReal 0 1) t ≤
      cdf (semicircleReal 0 1) (semicircleClassicalLocation N j.rev))
    (ht_ge : cdf (semicircleReal 0 1) (semicircleClassicalLocation N j.rev) ≤
      cdf (semicircleReal 0 1) t + η) :
    min (cdf (semicircleReal 0 1) t) (1 - cdf (semicircleReal 0 1) t) ≤
      (semicircleSymmetricRank N j : ℝ) / N + η := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos; have hγ := cdf_classicalLocation_rev j
  have hb1 : cdf (semicircleReal 0 1) t ≤ ((j.val + 1 : ℕ) : ℝ) / N + η := by
    have : ((j.val : ℝ) + 1 / 2) / N ≤ ((j.val + 1 : ℕ) : ℝ) / N := by
      rw [Nat.cast_add, Nat.cast_one]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    linarith
  have hb2 : 1 - cdf (semicircleReal 0 1) t ≤ ((N - j.val : ℕ) : ℝ) / N + η := by
    have hsub : ((N - j.val : ℕ) : ℝ) / N = 1 - (j.val : ℝ) / N := by
      rw [Nat.cast_sub j.isLt.le, sub_div, div_self hN_pos.ne']
    have := div_le_div_of_nonneg_right (by linarith : (j.val : ℝ) ≤ (j.val : ℝ) + 1 / 2) hN_pos.le
    linarith
  rcases min_cases (j.val + 1) (N - j.val) with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact (min_le_left _ _).trans (by simpa only [semicircleSymmetricRank_def, hm] using hb1)
  · exact (min_le_right _ _).trans (by simpa only [semicircleSymmetricRank_def, hm] using hb2)

private lemma rigidityScale_mul_density_lt_step {N : ℕ} {ε : ℝ} (hε : 0 < ε) (j : Fin N) :
    (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
        (semicircleSymmetricRank N j : ℝ) ^ (-(1 : ℝ) / 3) *
      (semicircleEdgeDensityConst *
        ((semicircleSymmetricRank N j : ℝ) / N +
          2 * (semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹)) ^
          ((1 : ℝ) / 3)) <
      semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹ := by
  set Δ : ℝ := semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹
  set kh : ℝ := (semicircleSymmetricRank N j : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr j.pos
  have hkh_ge1 : (1 : ℝ) ≤ kh := Nat.one_le_cast.mpr (one_le_semicircleSymmetricRank j)
  have hkh_pos : 0 < kh := by linarith
  have hc_pos := semicircleEdgeDensityConst_pos
  have hs_pos := semicircleKolmogorovRigidityConst_pos
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  rcases le_or_gt (kh / N) (2 * Δ) with hcase | hcase
  · have h4c : (4 : ℝ) ^ ((1 : ℝ) / 3) * semicircleEdgeDensityConst <
        semicircleKolmogorovRigidityConst ^ ((2 : ℝ) / 3) := by
      have hr := Real.rpow_le_rpow (by positivity)
        (le_max_right (4 : ℝ) ((4 * semicircleEdgeDensityConst) ^ ((3 : ℝ) / 2)))
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) / 3)
      rw [← Real.rpow_mul (by positivity), show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num,
        Real.rpow_one, ← semicircleKolmogorovRigidityConst_def] at hr
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4)
          (by norm_num : ((1 : ℝ) / 3) < 1)
      nlinarith
    have hsum_le : (kh / N + 2 * Δ) ^ ((1 : ℝ) / 3) ≤
        (4 : ℝ) ^ ((1 : ℝ) / 3) * Δ ^ ((1 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by positivity) hΔ_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hΔ_eq : semicircleKolmogorovRigidityConst ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (4 * ε / 9) *
        (N : ℝ) ^ (-(2 : ℝ) / 3) * Δ ^ ((1 : ℝ) / 3) = Δ := by
      rw [show semicircleKolmogorovRigidityConst ^ ((2 : ℝ) / 3) * (N : ℝ) ^ (4 * ε / 9) *
          (N : ℝ) ^ (-(2 : ℝ) / 3) = Δ ^ ((2 : ℝ) / 3) by
        rw [show Δ = (semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3)) *
              (N : ℝ) ^ (-1 : ℝ) by simp [Δ, Real.rpow_neg_one, mul_assoc],
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hs_pos.le (by positivity),
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]; ring_nf,
        ← Real.rpow_add hΔ_pos]; norm_num
    have hstep1 : (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) * kh ^ (-(1 : ℝ) / 3) ≤
        (N : ℝ) ^ (4 * ε / 9) * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
      calc _ ≤ (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) * 1 := mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos hkh_ge1 (by norm_num)) (by positivity)
        _ ≤ _ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by positivity)
    calc _ ≤ ((N : ℝ) ^ (4 * ε / 9) * (N : ℝ) ^ (-(2 : ℝ) / 3)) *
            (((4 : ℝ) ^ ((1 : ℝ) / 3) * semicircleEdgeDensityConst) * Δ ^ ((1 : ℝ) / 3)) := by
          linarith [mul_le_mul hstep1 (mul_le_mul_of_nonneg_left hsum_le hc_pos.le)
            (by positivity) (by positivity)]
      _ < ((N : ℝ) ^ (4 * ε / 9) * (N : ℝ) ^ (-(2 : ℝ) / 3)) *
            (semicircleKolmogorovRigidityConst ^ ((2 : ℝ) / 3) * Δ ^ ((1 : ℝ) / 3)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h4c (by positivity)) (by positivity)
      _ = Δ := by linear_combination hΔ_eq
  · have h2c : (2 : ℝ) ^ ((1 : ℝ) / 3) * semicircleEdgeDensityConst <
        semicircleKolmogorovRigidityConst := by
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
          (by norm_num : ((1 : ℝ) / 3) < 1)
      rcases le_total semicircleEdgeDensityConst 1 with hle1 | hge1
      · linarith [mul_le_mul_of_nonneg_left hle1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3)),
          four_le_semicircleKolmogorovRigidityConst]
      · have hstep := (show 4 * semicircleEdgeDensityConst ≤
            (4 * semicircleEdgeDensityConst) ^ ((3 : ℝ) / 2) by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by linarith : (1 : ℝ) ≤ 4 * semicircleEdgeDensityConst)
            (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans (le_max_right (4 : ℝ) _)
        rw [← semicircleKolmogorovRigidityConst_def] at hstep; nlinarith
    have hsum_le : (kh / N + 2 * Δ) ^ ((1 : ℝ) / 3) ≤ (2 * (kh / N)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hcancel : (N : ℝ) ^ (-(2 : ℝ) / 3) * kh ^ (-(1 : ℝ) / 3) *
        (2 * (kh / N)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ)⁻¹ := by
      rw [Real.mul_rpow zero_le_two (by positivity), Real.div_rpow hkh_pos.le hN_pos.le]
      have hkh_mul : kh ^ (-(1 : ℝ) / 3) * kh ^ ((1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hkh_pos]; norm_num
      have hN_mul : (N : ℝ) ^ (-(2 : ℝ) / 3) / (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ)⁻¹ := by
        rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg_one (N : ℝ)]; congr 1; ring
      calc _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (kh ^ (-(1 : ℝ) / 3) * kh ^ ((1 : ℝ) / 3)) *
              ((N : ℝ) ^ (-(2 : ℝ) / 3) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = _ := by rw [hkh_mul, hN_mul]; ring
    calc _ ≤ semicircleEdgeDensityConst * (N : ℝ) ^ (ε / 3) *
            ((N : ℝ) ^ (-(2 : ℝ) / 3) * kh ^ (-(1 : ℝ) / 3) * (2 * (kh / N)) ^ ((1 : ℝ) / 3)) := by
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hc_pos.le)
            (by positivity : 0 ≤ (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
              kh ^ (-(1 : ℝ) / 3))]
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 3) * semicircleEdgeDensityConst) *
            (N : ℝ) ^ (ε / 3) * (N : ℝ)⁻¹ := by rw [hcancel]; ring
      _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3) * semicircleEdgeDensityConst) *
            (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by positivity)) (by positivity)
      _ < Δ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2c (by positivity)) (by positivity)

private lemma card_le_div_le_cdf_add {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    {lam : Fin N → ℝ} (hmono : Monotone lam)
    (hrig : ∀ j : Fin N, |lam j - semicircleClassicalLocation N j.rev| ≤
      (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
        (semicircleSymmetricRank N j : ℝ) ^ (-(1 : ℝ) / 3)) (x : ℝ) :
    ((Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card : ℝ) / N ≤
      cdf (semicircleReal 0 1) x +
        2 * (semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹) := by
  set Δ : ℝ := semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h1N_le_Δ : (N : ℝ)⁻¹ ≤ Δ := by
    have h4 := four_le_semicircleKolmogorovRigidityConst
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ε / 3) := Real.one_le_rpow hN_ge1 (by positivity)
    calc (N : ℝ)⁻¹ = 1 * 1 * (N : ℝ)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hpow zero_le_one (by linarith)) (by positivity)
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (inv_pos.mpr hN_pos) h1N_le_Δ
  have hhalf : (1 / 2 : ℝ) / N ≤ Δ := by rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hN_pos.le]
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦
    cdf (semicircleReal 0 1) x + Δ ≤ cdf (semicircleReal 0 1) (semicircleClassicalLocation N j.rev)
  by_cases hS : S.Nonempty
  · let j0 : Fin N := S.min' hS
    have hj0_mem : cdf (semicircleReal 0 1) x + Δ ≤
        cdf (semicircleReal 0 1) (semicircleClassicalLocation N j0.rev) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hupp : cdf (semicircleReal 0 1) (semicircleClassicalLocation N j0.rev) ≤
        cdf (semicircleReal 0 1) x + 2 * Δ ∧
        (j0.val : ℝ) / N ≤ cdf (semicircleReal 0 1) x + 2 * Δ := by
      rcases Nat.eq_zero_or_pos j0.val with hj0_zero | hj0_pos
      · have hcdf0 : cdf (semicircleReal 0 1) (semicircleClassicalLocation N j0.rev) =
            (1 / 2 : ℝ) / N := by rw [cdf_classicalLocation_rev, hj0_zero]; simp
        exact ⟨by linarith [cdf_nonneg (semicircleReal 0 1) x],
          by rw [hj0_zero]; simp; linarith [cdf_nonneg (semicircleReal 0 1) x]⟩
      · let jprev : Fin N := ⟨j0.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) j0.isLt⟩
        have hjprev_not : cdf (semicircleReal 0 1) (semicircleClassicalLocation N jprev.rev) <
            cdf (semicircleReal 0 1) x + Δ := by
          have hm : jprev ∉ S := fun hm ↦ (Finset.min'_le S jprev hm).not_gt
            (Fin.mk_lt_of_lt_val (Nat.sub_lt hj0_pos zero_lt_one))
          simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hm
        have hprev_val : (jprev.val : ℝ) + 1 = (j0.val : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hj0_pos
        have hdiff : cdf (semicircleReal 0 1) (semicircleClassicalLocation N j0.rev) -
            cdf (semicircleReal 0 1) (semicircleClassicalLocation N jprev.rev) = (N : ℝ)⁻¹ := by
          rw [cdf_classicalLocation_rev, cdf_classicalLocation_rev, ← hprev_val]
          field_simp [hN_pos.ne']; ring
        have hj0_div : (j0.val : ℝ) / N ≤
            cdf (semicircleReal 0 1) (semicircleClassicalLocation N jprev.rev) + (N : ℝ)⁻¹ := by
          rw [cdf_classicalLocation_rev, ← hprev_val, inv_eq_one_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        exact ⟨by linarith, by linarith⟩
    have hx_lt_γ : x < semicircleClassicalLocation N j0.rev := by
      by_contra hge; push Not at hge; linarith [monotone_cdf (semicircleReal 0 1) hge]
    set kh : ℝ := (semicircleSymmetricRank N j0 : ℝ)
    set c : ℝ := semicircleEdgeDensityConst * (kh / N + 2 * Δ) ^ ((1 : ℝ) / 3)
    have hc_pos : 0 < c := by
      have := semicircleEdgeDensityConst_pos
      have : (0 : ℝ) < kh := Nat.cast_pos.mpr (one_le_semicircleSymmetricRank j0); positivity
    have hpt : ∀ t ∈ Icc (max (-2 : ℝ) x) (semicircleClassicalLocation N j0.rev),
        stdSemicircleDensity t ≤ c := fun t ht ↦
      (stdSemicircleDensity_le_mul_min_cdf_rpow t).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_min (cdf_nonneg _ t) (sub_nonneg.mpr (cdf_le_one _ t)))
          (min_cdf_le_symmRank_add j0 (η := 2 * Δ) (monotone_cdf (semicircleReal 0 1) ht.2)
            (by linarith [monotone_cdf (semicircleReal 0 1) ((le_max_right _ _).trans ht.1)]))
          (by positivity)) semicircleEdgeDensityConst_pos.le)
    have hcdf_max : cdf (semicircleReal 0 1) (max (-2 : ℝ) x) = cdf (semicircleReal 0 1) x := by
      rcases le_total x (-2 : ℝ) with hx2 | hx2
      · rw [max_eq_left hx2, cdf_semicircleReal_zero_one_of_le_neg_two le_rfl,
          cdf_semicircleReal_zero_one_of_le_neg_two hx2]
      · rw [max_eq_right hx2]
    have hint_le : Δ ≤ (semicircleClassicalLocation N j0.rev - x) * c := by
      have hm := intervalIntegral.integral_mono_on (μ := volume)
        (max_le (semicircleClassicalLocation_mem_Ioo N j0.rev).1.le hx_lt_γ.le)
        (continuous_stdSemicircleDensity.intervalIntegrable _ _) intervalIntegrable_const hpt
      rw [integral_stdSemicircleDensity_eq_cdf_sub, hcdf_max, intervalIntegral.integral_const,
        smul_eq_mul] at hm
      exact (by linarith : Δ ≤ _).trans (hm.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_max_right (-2 : ℝ) x]) hc_pos.le))
    have hsp := lt_of_mul_lt_mul_right ((rigidityScale_mul_density_lt_step hε j0).trans_le hint_le)
      hc_pos.le
    have hx_lt_lam : x < lam j0 := by linarith [(abs_le.mp (hrig j0)).1]
    have hsub : (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x) ⊆ Finset.Iio j0 := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge; push Not at hge; exact (hx_lt_lam.trans_le (hmono hge)).not_ge hj
    exact (div_le_div_of_nonneg_right
      (by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)) hN_pos.le).trans hupp.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    let jmax : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hjmax_not : cdf (semicircleReal 0 1) (semicircleClassicalLocation N jmax.rev) <
        cdf (semicircleReal 0 1) x + Δ := by
      have : jmax ∉ S := by simp [hS]
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using this
    have hcdf_max : cdf (semicircleReal 0 1) (semicircleClassicalLocation N jmax.rev) =
        1 - (1 / 2 : ℝ) / N := by
      rw [cdf_classicalLocation_rev]; simp only [jmax]; rw [Nat.cast_sub hN, Nat.cast_one]
      field_simp [hN_pos.ne']; ring
    have hcard_N : ((Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card : ℝ) / N ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp))
    linarith

/-- **Deterministic rigidity-to-Kolmogorov--Smirnov transfer.** If all eigenvalues of an `N × N`
Hermitian matrix `A` satisfy `|λ_k - γ_{N,k}| ≤ N^{ε/3 - 2/3} (min(k + 1, N - k))^{-1/3}`, then
`semicircleKolmogorovDist A hA ≤ 2 * C * N^{2ε/3} * N⁻¹`. -/
theorem semicircleKolmogorovDist_le_of_eigenvalue_rigidity {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (hrig : ∀ k : Fin N,
      |hA.eigenvalues₀ (k.cast (Fintype.card_fin N).symm) - semicircleClassicalLocation N k| ≤
        (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
          (semicircleSymmetricRank N k : ℝ) ^ (-(1 : ℝ) / 3)) :
    semicircleKolmogorovDist A hA ≤
      2 * semicircleKolmogorovRigidityConst * (N : ℝ) ^ (2 * ε / 3) * (N : ℝ)⁻¹ := by
  have hN : 1 ≤ N := NeZero.one_le; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let lam : Fin N → ℝ := fun j ↦ hA.eigenvalues₀ (j.rev.cast (Fintype.card_fin N).symm)
  have hmono : Monotone lam := fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
  have hrig_inc : ∀ j : Fin N, |lam j - semicircleClassicalLocation N j.rev| ≤
      (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
        (semicircleSymmetricRank N j : ℝ) ^ (-(1 : ℝ) / 3) := fun j ↦ by
    simpa only [lam, semicircleSymmetricRank_rev] using hrig j.rev
  rw [semicircleKolmogorovDist_le_iff]; intro x
  have hcard_eq : (Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
      hA.eigenvalues₀ k ≤ x).card = (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card := by
    refine Finset.card_bij (fun k _ ↦ (k.cast (Fintype.card_fin N)).rev) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using Fin.rev_injective h))
      (fun j hj ↦ ⟨j.rev.cast (Fintype.card_fin N).symm, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lam, Fin.rev_rev,
        Fin.cast_cast, Fin.cast_refl] at hk ⊢; exact hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lam] at hj ⊢; exact hj
  rw [cdf_spectralMeasure_eq_card_div, hcard_eq, abs_sub_le_iff]
  refine ⟨by linarith [card_le_div_le_cdf_add hN hε hmono hrig_inc x], ?_⟩
  let tlam : Fin N → ℝ := fun j ↦ -lam j.rev
  have htmono : Monotone tlam := fun _ _ hij ↦ neg_le_neg (hmono (Fin.rev_le_rev.mpr hij))
  have htrig : ∀ j : Fin N, |tlam j - semicircleClassicalLocation N j.rev| ≤
      (N : ℝ) ^ (ε / 3) * (N : ℝ) ^ (-(2 : ℝ) / 3) *
        (semicircleSymmetricRank N j : ℝ) ^ (-(1 : ℝ) / 3) := fun j ↦ by
    rw [show |tlam j - semicircleClassicalLocation N j.rev| =
        |lam j.rev - semicircleClassicalLocation N j.rev.rev| by
      rw [semicircleClassicalLocation_rev, ← abs_neg]; congr 1; simp [tlam]; ring,
      ← semicircleSymmetricRank_rev j]
    exact hrig_inc j.rev
  have htupp := card_le_div_le_cdf_add hN hε htmono htrig (-x)
  rw [cdf_semicircleReal_zero_one_neg] at htupp
  have hcard_compl : N - (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card ≤
      (Finset.univ.filter fun j : Fin N ↦ tlam j ≤ -x).card := by
    have h1 : N - (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card =
        (Finset.univ.filter fun j : Fin N ↦ ¬ lam j ≤ x).card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (fun j : Fin N ↦ lam j ≤ x)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    rw [h1]
    refine Finset.card_le_card_of_injOn Fin.rev (fun j hj ↦ ?_)
      (fun _ _ _ _ hij ↦ Fin.rev_injective hij)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le, tlam,
      Fin.rev_rev] at hj ⊢; linarith
  have hdiv_compl : 1 - ((Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card : ℝ) / N ≤
      ((Finset.univ.filter fun j : Fin N ↦ tlam j ≤ -x).card : ℝ) / N := by
    have hle : (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simp)
    rw [show 1 - ((Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card : ℝ) / N =
        ((N - (Finset.univ.filter fun j : Fin N ↦ lam j ≤ x).card : ℕ) : ℝ) / N by
      rw [Nat.cast_sub hle, sub_div, div_self hN_pos.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_compl) hN_pos.le
  linarith

end ProbabilityTheory
