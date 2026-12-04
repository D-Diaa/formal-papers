/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.NormalFlowDecomposition.CurveMultiplicity
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Analysis.ConstantSpeed
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Smirnov's Full Decomposition of Normal $1$-Currents

This module formalizes the full Smirnov--Paolini--Stepanov decomposition theorem for
divergence-measure vector fields (normal $1$-currents) on $\mathbb{R}^n$ as a single canonical
`megatheorem` pillar (`PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`),
together with the zero-cancellation unit-speed curve superposition predicate
(`PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition`) and unconditional base cases and
hypothesis-sharpness witnesses proved under standard Lean axioms.

Every vector measure $F$ on $\mathbb{R}^n$ with distributional divergence
$\mathrm{div}(F) = \mu_+ - \mu_-$ decomposes without total-variation cancellation as
$F = F_0 + G$, $|F| = |F_0| + |G|$, where:
- $G$ is an acyclic flux with $\mathrm{div}(G) = \mu_+ - \mu_-$ represented without cancellation by
  a finite Borel measure $\eta$ on simple or constant constant-speed curves in
  $C([0, 1], \mathbb{R}^n)$ with endpoint marginals $\mu_+$ and $\mu_-$ (`IsCurveSuperposition`);
- $F_0$ is a divergence-free solenoidal flux ($\mathrm{div}(F_0) = 0$) represented without
  cancellation by a finite Borel measure $\nu_0$ on constant-speed-$1$ Lipschitz curves in
  $C([0, 1], \mathbb{R}^n)$ (`IsUnitSpeedCurveSuperposition`).

Both Smirnov's acyclic decomposition (`MeasureTheory.smirnov_acyclic_decomposition`) and Šilhavý's
rectifiable structure theorem (`MeasureTheory.silhavy_divergenceMeasure_decomposition`) follow as
corollaries of this single published theorem.

## Main definitions

- `PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition`

## Main results

- `PaperLib.Geometry.MeasureTheory.isUnitSpeedCurveSuperposition_def`
- `PaperLib.Geometry.MeasureTheory.isUnitSpeedCurveSuperposition_zero`
- `PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_zero_flux_base_case`
- `PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_unitSquare_solenoid_base_case`
- `PaperLib.Geometry.MeasureTheory.not_smirnov_normalFlow_without_hasDistDiv`
- `PaperLib.Geometry.MeasureTheory.smirnov_normalFlow_decomposition`

## References

- S. K. Smirnov, *Decomposition of solenoidal vector charges into elementary solenoids, and the
  structure of normal one-dimensional flows*, Algebra i Analiz **5** (1993), no. 4, 206–238;
  English transl. *St. Petersburg Math. J.* **5** (1994), no. 4, 841–867, Theorems B and C.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  *J. Funct. Anal.* **263** (2012), no. 11, 3358–3390, Theorem 5.5,
  doi:10.1016/j.jfa.2012.08.009.
- E. Paolini and E. Stepanov, *Structure of metric cycles and normal one-dimensional currents*,
  *J. Funct. Anal.* **264** (2013), no. 6, 1269–1295, Theorem 5.1 and Corollary 5.2,
  doi:10.1016/j.jfa.2012.12.007.
- M. Bernot, V. Caselles, and J.-M. Morel, *Optimal Transportation Networks*, Lecture Notes in
  Mathematics **1955**, Springer-Verlag, Berlin, 2008, doi:10.1007/978-3-540-69315-4.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.Geometry.MeasureTheory

/-! ### 1. Zero-Cancellation Unit-Speed Curve Superpositions -/

section UnitSpeedSuperposition

variable {n : ℕ}

/-- A finite Borel measure $\nu$ on $C([0, 1], \mathbb{R}^n)$ is a *zero-cancellation unit-speed
curve superposition* representing a vector measure $F_0$ if $\nu$-almost every curve $\alpha$ has
constant speed $1$ on $[0, 1]$, bounded Borel vector fields pair with $F_0$ by integrating curve
line integrals against $\nu$, and $|F_0|(B) = \int |F_{\widetilde{\alpha}}|(B)\,\mathrm{d}\nu$
for every Borel set $B \subseteq \mathbb{R}^n$. -/
def IsUnitSpeedCurveSuperposition
    (F₀ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (ν : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) : Prop :=
  IsFiniteMeasure ν ∧
    (∀ᵐ α ∂ν, HasConstantSpeedOnWith (clampUnitCurve α) (Set.Icc (0 : ℝ) 1) 1) ∧
    (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
      ∫ᵛ x, φ x ∂[innerSL ℝ; F₀] =
        ∫ α, (∫ t in Set.Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) ∂ν) ∧
    (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      F₀.variation B = ∫⁻ α, (curveVectorMeasure (clampUnitCurve α)).variation B ∂ν)

/-- Definitional unfolding of `PaperLib.Geometry.MeasureTheory.IsUnitSpeedCurveSuperposition`. -/
theorem isUnitSpeedCurveSuperposition_def
    (F₀ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (ν : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))) :
    IsUnitSpeedCurveSuperposition F₀ ν ↔
      IsFiniteMeasure ν ∧
        (∀ᵐ α ∂ν, HasConstantSpeedOnWith (clampUnitCurve α) (Set.Icc (0 : ℝ) 1) 1) ∧
        (∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Measurable φ → (∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) →
          ∫ᵛ x, φ x ∂[innerSL ℝ; F₀] =
            ∫ α, (∫ t in Set.Icc (0 : ℝ) 1,
              ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) ∂ν) ∧
        (∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
          F₀.variation B = ∫⁻ α, (curveVectorMeasure (clampUnitCurve α)).variation B ∂ν) :=
  Iff.rfl

/-- The zero measure on $C([0, 1], \mathbb{R}^n)$ represents the zero vector measure as a
zero-cancellation unit-speed curve superposition. -/
theorem isUnitSpeedCurveSuperposition_zero :
    IsUnitSpeedCurveSuperposition
      (0 : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) 0 :=
  ⟨inferInstance, by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end UnitSpeedSuperposition

/-! ### 2. Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section StandardLeanAxiomsWitnesses

private lemma lineMap_curve_hasConstantSpeed_one {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hdist : dist x y = 1) :
    let γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun t ↦ AffineMap.lineMap x y t.1,
        (lipschitzWith_lineMap x y).continuous.comp continuous_subtype_val⟩
    HasConstantSpeedOnWith (clampUnitCurve γ) (Set.Icc (0 : ℝ) 1) 1 := by
  intro γ
  have hclamp_eq : EqOn (clampUnitCurve γ) (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ by rw [clampUnitCurve_of_mem γ ht]; rfl
  have hderiv : ∀ t : ℝ,
      deriv (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin n)) t = y - x :=
    fun t ↦ (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t)).deriv
  have henorm : ‖y - x‖ₑ = 1 := by
    rw [← eDist_eq_eNorm_sub, edist_comm, edist_dist, hdist, ENNReal.ofReal_one]
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro a ha b hb hab
  rw [inter_eq_right.mpr (Icc_subset_Icc ha.1 hb.2),
    eVariationOn.congr (hclamp_eq.mono (Icc_subset_Icc ha.1 hb.2))]
  have hvar_eq := ((lipschitzWith_lineMap x y).lipschitzOnWith.absolutelyContinuousOnInterval
    (a := a) (b := b)).eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le hab, uIoc_of_le hab] at hvar_eq
  rw [hvar_eq]
  simp_rw [hderiv, henorm]
  rw [setLIntegral_const, Real.volume_Ioc, NNReal.coe_one, one_mul, one_mul]

private lemma variation_add_eq_of_mutuallySingular {n : ℕ}
    {F₁ F₂ : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (h1 : F₁.variation Aᶜ = 0) (h2 : F₂.variation A = 0) :
    (F₁ + F₂).variation = F₁.variation + F₂.variation := by
  have hF1_compl : F₁.restrict Aᶜ = 0 := by
    rw [← VectorMeasure.variation_eq_zero, VectorMeasure.variation_restrict hA.compl,
      Measure.restrict_eq_zero]
    exact h1
  have hF2_A : F₂.restrict A = 0 := by
    rw [← VectorMeasure.variation_eq_zero, VectorMeasure.variation_restrict hA,
      Measure.restrict_eq_zero]
    exact h2
  have hsum_A : (F₁ + F₂).restrict A = F₁ := by
    rw [VectorMeasure.restrict_add, hF2_A, add_zero]
    have hsplit := VectorMeasure.restrict_add_restrict_compl (v := F₁) hA
    rwa [hF1_compl, add_zero] at hsplit
  have hsum_compl : (F₁ + F₂).restrict Aᶜ = F₂ := by
    rw [VectorMeasure.restrict_add, hF1_compl, zero_add]
    have hsplit := VectorMeasure.restrict_add_restrict_compl (v := F₂) hA
    rwa [hF2_A, zero_add] at hsplit
  have hvar := (Measure.restrict_add_restrict_compl (μ := (F₁ + F₂).variation) hA).symm
  rw [← VectorMeasure.variation_restrict hA, ← VectorMeasure.variation_restrict hA.compl,
    hsum_A, hsum_compl] at hvar
  exact hvar

private lemma isCompact_segment_euc {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (lipschitzWith_lineMap a b).continuous

private lemma hausdorffMeasure_one_singleton {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    μHE[1] ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top
    (X := EuclideanSpace ℝ (Fin n)) (d₁ := 0) (d₂ := 1) Nat.zero_lt_one {x} with h | h
  · exact h
  · exfalso; simp at h

private lemma segment_curve_pair {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ z, ‖φ z‖ ≤ C) :
    let γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun t ↦ AffineMap.lineMap x y t.1,
        (lipschitzWith_lineMap x y).continuous.comp continuous_subtype_val⟩
    ∫ᵛ z, φ z ∂[innerSL ℝ; segmentVectorMeasure x y] =
      ∫ t in Set.Icc (0 : ℝ) 1, ⟪φ (clampUnitCurve γ t), deriv (clampUnitCurve γ) t⟫_ℝ := by
  intro γ
  have hclamp_eq : EqOn (clampUnitCurve γ) (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ by rw [clampUnitCurve_of_mem γ ht]; rfl
  have hlip : LipschitzOnWith (nndist x y) (clampUnitCurve γ) (Set.Icc (0 : ℝ) 1) :=
    fun s hs t ht ↦ by
      rw [hclamp_eq hs, hclamp_eq ht]
      exact lipschitzWith_lineMap x y s t
  have hF_eq : curveVectorMeasure (clampUnitCurve γ) = segmentVectorMeasure x y := by
    rw [segmentVectorMeasure_def]
    exact curveVectorMeasure_congr hclamp_eq
  obtain ⟨C, hC⟩ := hφb
  rw [← hF_eq, integral_curveVectorMeasure_of_measurable hlip hφm ⟨C, fun z _ ↦ hC z⟩]

/-- **Base Case 1 (Zero flux with arbitrary finite overlapping marginals, under standard Lean
axioms)**: for every $n \in \mathbb{N}$ and every finite Borel measure $\mu$ on $\mathbb{R}^n$,
the zero flux $F = 0$ with $\mathrm{div}(F) = \mu - \mu$ satisfies the full Smirnov decomposition
with $F_0 = G = 0$, $\nu_0 = 0$, and $\eta = (\mathrm{const})_\# \mu$. -/
theorem smirnov_normalFlow_zero_flux_base_case {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] :
    let F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := 0
    HasDistDiv F μ μ ∧
      ∃ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
        (ν₀ η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))),
        F = F₀ + G ∧
        HasDistDiv F₀ 0 0 ∧
        HasDistDiv G μ μ ∧
        F.variation = F₀.variation + G.variation ∧
        IsUnitSpeedCurveSuperposition F₀ ν₀ ∧
        IsCurveSuperposition G μ μ η := by
  intro F
  obtain ⟨hdiv, hfin, hsimp, h0, h1, hpair, hvar⟩ := smirnov_zero_flux_overlapping μ
  exact ⟨hdiv, 0, 0, 0, Measure.map (fun x ↦ ContinuousMap.const _ x) μ, by simp [F],
    HasDistDiv.zero, hdiv, by simp [F], isUnitSpeedCurveSuperposition_zero,
    (isCurveSuperposition_def _ _ _ _).mpr ⟨hfin, hsimp, h0, h1, hpair, hvar⟩⟩

/-- **Base Case 2 (Nonzero divergence-free unit square loop on $\mathbb{R}^2$, under standard Lean
axioms)**: the counterclockwise unit square loop $F_0 = F_{[p_0, p_1]} + F_{[p_1, p_2]} +
F_{[p_2, p_3]} + F_{[p_3, p_0]}$ satisfies $F_0 \neq 0$, $\mathrm{div}(F_0) = 0$, and admits an
explicit zero-cancellation unit-speed curve superposition $\nu_0 = \sum_{j=0}^3 \delta_{\alpha_j}$
supported on its four unit-length sides. -/
theorem smirnov_normalFlow_unitSquare_solenoid_base_case :
    ∃ (F₀ : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (ν₀ : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))),
      F₀ ≠ 0 ∧ HasDistDiv F₀ 0 0 ∧ IsUnitSpeedCurveSuperposition F₀ ν₀ := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let p₃ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let mkSeg (a b : EuclideanSpace ℝ (Fin 2)) : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun t ↦ AffineMap.lineMap a b t.1,
      (lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val⟩
  let γ₀ := mkSeg p₀ p₁
  let γ₁ := mkSeg p₁ p₂
  let γ₂ := mkSeg p₂ p₃
  let γ₃ := mkSeg p₃ p₀
  let F₁ := segmentVectorMeasure p₀ p₁
  let F₂ := segmentVectorMeasure p₁ p₂
  let F₃ := segmentVectorMeasure p₂ p₃
  let F₄ := segmentVectorMeasure p₃ p₀
  let F₀ := F₁ + F₂ + F₃ + F₄
  let ν₀ : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2)) :=
    Measure.dirac γ₀ + Measure.dirac γ₁ + Measure.dirac γ₂ + Measure.dirac γ₃
  have hd01 : dist p₀ p₁ = 1 := by
    rw [dist_eq_norm, zero_sub, norm_neg]; simp [p₁, PiLp.norm_single]
  have hd12 : dist p₁ p₂ = 1 := by
    rw [dist_eq_norm]
    have hsub : p₁ - p₂ = -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [p₁, p₂]
    rw [hsub, norm_neg]; simp [PiLp.norm_single]
  have hd23 : dist p₂ p₃ = 1 := by
    rw [dist_eq_norm]
    have hsub : p₂ - p₃ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [p₂, p₃]
    rw [hsub]; simp [PiLp.norm_single]
  have hd30 : dist p₃ p₀ = 1 := by
    rw [dist_eq_norm, sub_zero]; simp [p₃, PiLp.norm_single]
  have hdiv0 : HasDistDiv F₀ 0 0 := by
    have h12 := (hasDistDiv_segmentVectorMeasure p₀ p₁).add
      (hasDistDiv_segmentVectorMeasure p₁ p₂)
    have h123 := h12.add (hasDistDiv_segmentVectorMeasure p₂ p₃)
    have h1234 := h123.add (hasDistDiv_segmentVectorMeasure p₃ p₀)
    have hμeq : Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃ =
        Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃ + Measure.dirac p₀ := by
      ac_rfl
    exact (hμeq ▸ h1234).zero_of_eq
  have hseg_meas (a b : EuclideanSpace ℝ (Fin 2)) : MeasurableSet (segment ℝ a b) :=
    (isCompact_segment_euc a b).isClosed.measurableSet
  have hvar_zero_of_inter_sub {a b c d : EuclideanSpace ℝ (Fin 2)}
      {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite)
      (hinter : segment ℝ a b ∩ segment ℝ c d ⊆ S) :
      (segmentVectorMeasure c d).variation (segment ℝ a b) = 0 := by
    rw [variation_segmentVectorMeasure, Measure.restrict_apply (hseg_meas a b)]
    refine measure_mono_null hinter ?_
    rw [← biUnion_of_singleton S, measure_biUnion_null_iff hS.countable]
    exact fun x _ ↦ hausdorffMeasure_one_singleton x
  have h01_12 : segment ℝ p₀ p₁ ∩ segment ℝ p₁ p₂ ⊆ {p₁} := by
    rintro x ⟨⟨s₁, t₁, hs₁, ht₁, hst₁, hx₁⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hx₂⟩⟩
    have hx_0 : x 0 = t₁ := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₁
      simp [p₀, p₁] at this; linarith
    have hx_1 : x 1 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₁
      simp [p₀, p₁] at this; linarith
    have hx_0' : x 0 = 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₂
      simp [p₁, p₂] at this; linarith
    ext i; fin_cases i
    · simp [p₁, hx_0']
    · simp [p₁, hx_1]
  have h01_23 : segment ℝ p₀ p₁ ∩ segment ℝ p₂ p₃ ⊆ ∅ := by
    rintro x ⟨⟨s₁, t₁, _, _, _, hx₁⟩, ⟨s₂, t₂, hs₂, ht₂, hst₂, hx₂⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₁
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₂
    simp [p₀, p₁, p₂, p₃] at h1 h2
    linarith
  have h01_30 : segment ℝ p₀ p₁ ∩ segment ℝ p₃ p₀ ⊆ {p₀} := by
    rintro x ⟨⟨s₁, t₁, _, _, _, hx₁⟩, ⟨s₂, t₂, _, _, _, hx₂⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₁
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₂
    simp [p₀, p₁, p₃] at h1 h2
    ext i; fin_cases i <;> simp [p₀, ← h1, ← h2]
  have h12_23 : segment ℝ p₁ p₂ ∩ segment ℝ p₂ p₃ ⊆ {p₂} := by
    rintro x ⟨⟨s₁, t₁, _, _, hst₁, hx₁⟩, ⟨s₂, t₂, _, _, hst₂, hx₂⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₁
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₂
    simp [p₁, p₂, p₃] at h1 h2
    ext i; fin_cases i
    · simp [p₂]; linarith
    · simp [p₂]; linarith
  have h12_30 : segment ℝ p₁ p₂ ∩ segment ℝ p₃ p₀ ⊆ ∅ := by
    rintro x ⟨⟨s₁, t₁, _, _, hst₁, hx₁⟩, ⟨s₂, t₂, _, _, _, hx₂⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₁
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₂
    simp [p₁, p₂, p₃, p₀] at h1 h2
    linarith
  have h23_30 : segment ℝ p₂ p₃ ∩ segment ℝ p₃ p₀ ⊆ {p₃} := by
    rintro x ⟨⟨s₁, t₁, _, _, hst₁, hx₁⟩, ⟨s₂, t₂, _, _, _, hx₂⟩⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx₁
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx₂
    simp [p₂, p₃, p₀] at h1 h2
    ext i; fin_cases i
    · simp [p₃]; linarith
    · simp [p₃]; linarith
  have hF1_compl (a b : EuclideanSpace ℝ (Fin 2)) :
      (segmentVectorMeasure a b).variation (segment ℝ a b)ᶜ = 0 := by
    rw [variation_segmentVectorMeasure, Measure.restrict_apply (hseg_meas a b).compl,
      compl_inter_self, measure_empty]
  have hvar12 : (F₁ + F₂).variation = F₁.variation + F₂.variation :=
    variation_add_eq_of_mutuallySingular (hseg_meas p₀ p₁) (hF1_compl p₀ p₁)
      (hvar_zero_of_inter_sub (finite_singleton p₁) h01_12)
  have hvar123 : (F₁ + F₂ + F₃).variation = F₁.variation + F₂.variation + F₃.variation := by
    have hA : MeasurableSet (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂) :=
      (hseg_meas p₀ p₁).union (hseg_meas p₁ p₂)
    have h12_c : (F₁ + F₂).variation (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂)ᶜ = 0 := by
      rw [hvar12, add_apply, compl_union]
      have h1 : F₁.variation ((segment ℝ p₀ p₁)ᶜ ∩ (segment ℝ p₁ p₂)ᶜ) = 0 :=
        measure_mono_null inter_subset_left (hF1_compl p₀ p₁)
      have h2 : F₂.variation ((segment ℝ p₀ p₁)ᶜ ∩ (segment ℝ p₁ p₂)ᶜ) = 0 :=
        measure_mono_null inter_subset_right (hF1_compl p₁ p₂)
      simp [h1, h2]
    have h3_u : F₃.variation (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂) = 0 :=
      measure_union_null (hvar_zero_of_inter_sub finite_empty h01_23)
        (hvar_zero_of_inter_sub (finite_singleton p₂) h12_23)
    rw [variation_add_eq_of_mutuallySingular hA h12_c h3_u, hvar12]
  have hvar0 : F₀.variation = F₁.variation + F₂.variation + F₃.variation + F₄.variation := by
    have hA : MeasurableSet (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂ ∪ segment ℝ p₂ p₃) :=
      ((hseg_meas p₀ p₁).union (hseg_meas p₁ p₂)).union (hseg_meas p₂ p₃)
    have h123_c :
        (F₁ + F₂ + F₃).variation (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂ ∪ segment ℝ p₂ p₃)ᶜ = 0 := by
      rw [hvar123, add_apply, add_apply, compl_union, compl_union]
      have h1 : F₁.variation
          (((segment ℝ p₀ p₁)ᶜ ∩ (segment ℝ p₁ p₂)ᶜ) ∩ (segment ℝ p₂ p₃)ᶜ) = 0 :=
        measure_mono_null (inter_subset_left.trans inter_subset_left) (hF1_compl p₀ p₁)
      have h2 : F₂.variation
          (((segment ℝ p₀ p₁)ᶜ ∩ (segment ℝ p₁ p₂)ᶜ) ∩ (segment ℝ p₂ p₃)ᶜ) = 0 :=
        measure_mono_null (inter_subset_left.trans inter_subset_right) (hF1_compl p₁ p₂)
      have h3 : F₃.variation
          (((segment ℝ p₀ p₁)ᶜ ∩ (segment ℝ p₁ p₂)ᶜ) ∩ (segment ℝ p₂ p₃)ᶜ) = 0 :=
        measure_mono_null inter_subset_right (hF1_compl p₂ p₃)
      simp [h1, h2, h3]
    have h4_u : F₄.variation (segment ℝ p₀ p₁ ∪ segment ℝ p₁ p₂ ∪ segment ℝ p₂ p₃) = 0 :=
      measure_union_null
        (measure_union_null (hvar_zero_of_inter_sub (finite_singleton p₀) h01_30)
          (hvar_zero_of_inter_sub finite_empty h12_30))
        (hvar_zero_of_inter_sub (finite_singleton p₃) h23_30)
    rw [variation_add_eq_of_mutuallySingular hA h123_c h4_u, hvar123]
  have hF0_ne : F₀ ≠ 0 := by
    intro h0
    have hv := congrArg (fun v : VectorMeasure _ _ ↦ v.variation univ) h0
    rw [hvar0, VectorMeasure.variation_zero] at hv
    simp [F₁, F₂, F₃, F₄, variation_segmentVectorMeasure_univ, edist_dist, hd01, hd12, hd23, hd30]
      at hv
  have hF_clamp (a b : EuclideanSpace ℝ (Fin 2)) :
      curveVectorMeasure (clampUnitCurve (mkSeg a b)) = segmentVectorMeasure a b := by
    rw [segmentVectorMeasure_def]
    exact curveVectorMeasure_congr fun t ht ↦ by rw [clampUnitCurve_of_mem (mkSeg a b) ht]; rfl
  have hbv (a b : EuclideanSpace ℝ (Fin 2)) :
      VectorMeasure.HasBoundedVariation (segmentVectorMeasure a b) := by
    rw [segmentVectorMeasure_def]; infer_instance
  refine ⟨F₀, ν₀, hF0_ne, hdiv0, inferInstance, ?_, ?_, ?_⟩
  · have hae_dirac {γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))}
        (h : HasConstantSpeedOnWith (clampUnitCurve γ) (Set.Icc (0 : ℝ) 1) 1) :
        ∀ᵐ α ∂Measure.dirac γ, HasConstantSpeedOnWith (clampUnitCurve α) (Set.Icc (0 : ℝ) 1) 1 := by
      rw [ae_iff]
      exact measure_mono_null (t := ({γ} : Set _)ᶜ) (fun α hα hαγ ↦ hα (hαγ ▸ h)) (by simp)
    simp only [ν₀, ae_add_measure_iff]
    exact ⟨⟨⟨hae_dirac (lineMap_curve_hasConstantSpeed_one hd01),
      hae_dirac (lineMap_curve_hasConstantSpeed_one hd12)⟩,
      hae_dirac (lineMap_curve_hasConstantSpeed_one hd23)⟩,
      hae_dirac (lineMap_curve_hasConstantSpeed_one hd30)⟩
  · intro φ hφm ⟨C, hC⟩
    have hi (a b : EuclideanSpace ℝ (Fin 2)) : (segmentVectorMeasure a b).Integrable φ := by
      have := hbv a b
      exact Integrable.of_bound hφm.aestronglyMeasurable C (ae_of_all _ hC)
    have hi12 : (F₁ + F₂).Integrable φ := (hi p₀ p₁).add_vectorMeasure (hi p₁ p₂)
    have hi123 : (F₁ + F₂ + F₃).Integrable φ := hi12.add_vectorMeasure (hi p₂ p₃)
    have hL : ∫ᵛ x, φ x ∂[innerSL ℝ; F₀] =
        ∫ᵛ x, φ x ∂[innerSL ℝ; F₁] + ∫ᵛ x, φ x ∂[innerSL ℝ; F₂] +
        ∫ᵛ x, φ x ∂[innerSL ℝ; F₃] + ∫ᵛ x, φ x ∂[innerSL ℝ; F₄] := by
      rw [show F₀ = F₁ + F₂ + F₃ + F₄ from rfl,
        VectorMeasure.integral_add_vectorMeasure hi123 (hi p₃ p₀),
        VectorMeasure.integral_add_vectorMeasure hi12 (hi p₂ p₃),
        VectorMeasure.integral_add_vectorMeasure (hi p₀ p₁) (hi p₁ p₂)]
    have hR : ∫ α, (∫ t in Set.Icc (0 : ℝ) 1,
          ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) ∂ν₀ =
        (∫ t in Set.Icc (0 : ℝ) 1, ⟪φ (clampUnitCurve γ₀ t), deriv (clampUnitCurve γ₀) t⟫_ℝ) +
        (∫ t in Set.Icc (0 : ℝ) 1, ⟪φ (clampUnitCurve γ₁ t), deriv (clampUnitCurve γ₁) t⟫_ℝ) +
        (∫ t in Set.Icc (0 : ℝ) 1, ⟪φ (clampUnitCurve γ₂ t), deriv (clampUnitCurve γ₂) t⟫_ℝ) +
        (∫ t in Set.Icc (0 : ℝ) 1, ⟪φ (clampUnitCurve γ₃ t), deriv (clampUnitCurve γ₃) t⟫_ℝ) := by
      have hid (γ : C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))) :
          Integrable (fun α ↦ ∫ t in Set.Icc (0 : ℝ) 1,
            ⟪φ (clampUnitCurve α t), deriv (clampUnitCurve α) t⟫_ℝ) (Measure.dirac γ) :=
        integrable_dirac (by simp)
      dsimp only [ν₀]
      rw [integral_add_measure ((hid γ₀).add_measure (hid γ₁) |>.add_measure (hid γ₂)) (hid γ₃),
        integral_add_measure ((hid γ₀).add_measure (hid γ₁)) (hid γ₂),
        integral_add_measure (hid γ₀) (hid γ₁),
        integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    rw [hL, hR, segment_curve_pair p₀ p₁ φ hφm ⟨C, hC⟩, segment_curve_pair p₁ p₂ φ hφm ⟨C, hC⟩,
      segment_curve_pair p₂ p₃ φ hφm ⟨C, hC⟩, segment_curve_pair p₃ p₀ φ hφm ⟨C, hC⟩]
  · intro B _
    rw [hvar0, add_apply, add_apply, add_apply]
    dsimp only [ν₀]
    rw [lintegral_add_measure, lintegral_add_measure, lintegral_add_measure,
      lintegral_dirac, lintegral_dirac, lintegral_dirac, lintegral_dirac,
      hF_clamp p₀ p₁, hF_clamp p₁ p₂, hF_clamp p₂ p₃, hF_clamp p₃ p₀]

private lemma variation_curveVectorMeasure_eq_zero_of_hausdorffMeasure_inter_eq_zero {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Set.Icc (0 : ℝ) 1))
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hnull : μHE[1] (B ∩ γ '' Set.Icc (0 : ℝ) 1) = 0) :
    (curveVectorMeasure γ).variation B = 0 := by
  let γc : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ γ (max 0 (min 1 t))
  have hclamp_mem : ∀ t : ℝ, max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → max (0 : ℝ) (min 1 t) = t := fun ht ↦ by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hγc : Measurable γc :=
    (hγ.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp_mem).measurable
  have hderiv : Integrable (deriv γ) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    have hγu : LipschitzOnWith K γ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
    exact hγu.absolutelyContinuousOnInterval.integrableOn_deriv_Ioc
  have hmeas_g : Measurable (fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t)) :=
    (measurable_const.indicator hB).comp hγc
  let μ₀ := (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensityᵥ (deriv γ)
  have hle : (curveVectorMeasure γ).variation B ≤
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) := by
    rw [curveVectorMeasure_def]
    calc (μ₀.map γc).variation B
        ≤ (μ₀.variation.map γc) B := VectorMeasure.variation_map_le B
      _ = ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun t ↦ ‖deriv γ t‖ₑ) (γc ⁻¹' B) := by
            rw [Measure.map_apply hγc hB, Measure.variation_withDensityᵥ hderiv]
      _ = ∫⁻ t in γc ⁻¹' B, ‖deriv γ t‖ₑ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) :=
            withDensity_apply _ (hγc hB)
      _ = ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) := by
            rw [← lintegral_indicator (hγc hB)]
            congr 1; funext t; by_cases ht : γc t ∈ B <;> simp [ht]
  have hzero : ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ‖deriv γ t‖ₑ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t) = 0 := by
    rw [hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum hmeas_g]
    have hae : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑' t : ↥(Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γc t.1)) =ᵐ[μHE[1]]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
      by_cases hyimg : y ∈ γ '' Set.Icc (0 : ℝ) 1
      · have hyB : y ∉ B := fun h ↦ hy ⟨h, hyimg⟩
        refine tsum_eq_zero_iff.mpr fun t ↦ ?_
        have hγct : γc t.1 = y := by
          dsimp only [γc]
          rw [hclamp_eq t.2.1]
          exact t.2.2
        simp [hγct, hyB]
      · have : IsEmpty ↥(Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' {y}) :=
          ⟨fun ⟨t, ht, hgt⟩ ↦ hyimg ⟨t, ht, hgt⟩⟩
        exact tsum_empty
    simpa using lintegral_congr_ae hae
  exact le_antisymm (hle.trans_eq hzero) bot_le

/-- **Hypothesis-Sharpness Counterexample (under standard Lean axioms)**: on $\mathbb{R}^2$, the
nonzero Dirac vector measure $e_0 \cdot \delta_0$ has bounded variation, fails `IsDivMeasureField`
(hence fails `HasDistDiv` for all finite measures $\mu_+, \mu_-$), and admits no decomposition
$F = F_0 + G$ with `IsUnitSpeedCurveSuperposition F₀ ν₀` and `IsCurveSuperposition G μp μm η`. -/
theorem not_smirnov_normalFlow_without_hasDistDiv :
    ∃ F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      F ≠ 0 ∧ VectorMeasure.HasBoundedVariation F ∧
        (∀ μp μm : Measure (EuclideanSpace ℝ (Fin 2)), ¬ HasDistDiv F μp μm) ∧
        ∀ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
          (μp μm : Measure (EuclideanSpace ℝ (Fin 2)))
          (ν₀ η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 2))),
          F = F₀ + G →
          IsUnitSpeedCurveSuperposition F₀ ν₀ →
          IsCurveSuperposition G μp μm η → False := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let F : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    VectorMeasure.dirac 0 e₀
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : VectorMeasure _ _ ↦ v {0}) h0
    rw [VectorMeasure.dirac_apply_of_mem (measurableSet_singleton 0) (mem_singleton 0)] at hval
    exact he₀_ne hval
  have hF_bv : VectorMeasure.HasBoundedVariation F := by
    rw [VectorMeasure.hasBoundedVariation_iff_isFiniteMeasure_variation]
    refine ⟨?_⟩
    rw [VectorMeasure.variation_dirac, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ 0), mul_one]
    exact eNorm_lt_top
  have hF_not_div : ∀ μp μm, ¬ HasDistDiv F μp μm := by
    intro μp μm hdist
    have hfin_p := hdist.isFiniteMeasure_pos
    have hfin_m := hdist.isFiniteMeasure_neg
    let M : ℝ := (μp univ).toReal + (μm univ).toReal
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
    let k' : ℕ := max k 1
    have hk'_gt : 2 * M < (k' : ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_left k 1))
    have hk'_pos : (0 : ℝ) < k' :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right k 1))
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
      { rIn := 1 / (k' : ℝ), rOut := 2 / (k' : ℝ),
        rIn_pos := div_pos zero_lt_one hk'_pos,
        rIn_lt_rOut := div_lt_div_of_pos_right one_lt_two hk'_pos }
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * p₀ x
    have hφ_cd : ContDiff ℝ 1 φ := χ.contDiff.mul p₀.contDiff
    have hφ_cs : HasCompactSupport φ := χ.hasCompactSupport.mul_right
    have hgrad0 : gradient φ 0 = e₀ := by
      have hev : φ =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 2))] p₀ := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) χ.rIn_pos] with x hx
        simp [φ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
      rw [hev.gradient_eq]
      have hp₀_eq : (p₀ : EuclideanSpace ℝ (Fin 2) → ℝ) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀ :
            EuclideanSpace ℝ (Fin 2) → ℝ) := by
        funext x
        simp [p₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      rw [hp₀_eq]
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀).hasFDerivAt).gradient
    have hbound : ∀ x, |φ x| ≤ 2 / (k' : ℝ) := fun x ↦ by
      by_cases hx : ‖x‖ ≤ 2 / (k' : ℝ)
      · have hχ_le : |χ x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
        have hp₀_le : |p₀ x| ≤ ‖x‖ := PiLp.norm_apply_le x 0
        calc |φ x| = |χ x| * |p₀ x| := abs_mul _ _
          _ ≤ 1 * ‖x‖ := mul_le_mul hχ_le hp₀_le (abs_nonneg _) zero_le_one
          _ ≤ 2 / (k' : ℝ) := by linarith
      · push Not at hx
        have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hx.le)
        simp only [φ, hχ0, zero_mul, abs_zero]
        positivity
    have hint_bd : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))), IsFiniteMeasure μ →
        |∫ x, φ x ∂μ| ≤ (2 / (k' : ℝ)) * (μ univ).toReal := fun μ _ ↦ by
      calc |∫ x, φ x ∂μ| = ‖∫ x, φ x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖φ x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin 2), (2 / (k' : ℝ)) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
        _ = (2 / (k' : ℝ)) * (μ univ).toReal := by
            rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    have heq := hdist.integral_gradient_eq hφ_cd hφ_cs
    have hLHS : -(∫ᵛ x, gradient φ x ∂[innerSL ℝ; F]) = -1 := by
      have hdir : ∫ᵛ x, gradient φ x ∂[innerSL ℝ; F] = ⟪gradient φ 0, e₀⟫_ℝ := by
        rw [show F = VectorMeasure.dirac 0 e₀ from rfl, VectorMeasure.integral_dirac]; rfl
      rw [hdir, hgrad0]; simp [e₀]
    rw [hLHS] at heq
    have h1 : (1 : ℝ) ≤ (2 / (k' : ℝ)) * M := by
      have hneg := congrArg abs heq
      have hRHS : |∫ x, φ x ∂μp - ∫ x, φ x ∂μm| ≤ (2 / (k' : ℝ)) * M :=
        (abs_sub _ _).trans
          ((add_le_add (hint_bd μp hfin_p) (hint_bd μm hfin_m)).trans_eq (by ring))
      simpa using hneg.le.trans hRHS
    have h2 : (2 / (k' : ℝ)) * M < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hk'_pos]; exact hk'_gt
    linarith
  refine ⟨F, hF_ne, hF_bv, hF_not_div, ?_⟩
  intro F₀ G μp μm ν₀ η hFG hF₀ hG
  have hF0_0 : F₀.variation {0} = 0 := by
    rw [hF₀.2.2.2 {0} (measurableSet_singleton 0)]
    have hae : (fun α ↦ (curveVectorMeasure (clampUnitCurve α)).variation {0}) =ᵐ[ν₀]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hF₀.2.1] with α hα
      exact variation_curveVectorMeasure_eq_zero_of_hausdorffMeasure_inter_eq_zero
        hα.lipschitzOnWith (measurableSet_singleton 0)
        (measure_mono_null inter_subset_left (hausdorffMeasure_one_singleton 0))
    simpa using lintegral_congr_ae hae
  have hG_0 : G.variation {0} = 0 := by
    obtain ⟨_, hsimp, _, _, _, hvar⟩ := (isCurveSuperposition_def G μp μm η).mp hG
    rw [hvar {0} (measurableSet_singleton 0)]
    have hae : (fun α ↦ (curveVectorMeasure (clampUnitCurve α)).variation {0}) =ᵐ[η]
        fun _ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [hsimp] with α hα
      obtain ⟨⟨K, hK⟩, _⟩ := (isSimpleOrConstLipCurve_def α).mp hα
      exact variation_curveVectorMeasure_eq_zero_of_hausdorffMeasure_inter_eq_zero
        hK.lipschitzOnWith (measurableSet_singleton 0)
        (measure_mono_null inter_subset_left (hausdorffMeasure_one_singleton 0))
    simpa using lintegral_congr_ae hae
  have hF_0 : F.variation {0} = 0 := by
    refine le_antisymm ?_ bot_le
    calc F.variation {0} = (F₀ + G).variation {0} := by rw [hFG]
      _ ≤ F₀.variation {0} + G.variation {0} := VectorMeasure.variation_add_le {0}
      _ = 0 := by rw [hF0_0, hG_0, add_zero]
  have hF_0_pos : F.variation {0} = 1 := by
    rw [show F = VectorMeasure.dirac 0 e₀ from rfl, VectorMeasure.variation_dirac,
      smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_singleton 0), mul_one,
      eNorm_eq_nnNorm]
    simp [e₀]
  exact one_ne_zero (hF_0_pos.symm.trans hF_0)

end StandardLeanAxiomsWitnesses

/-! ### 3. Canonical Megatheorem: Smirnov's Full Decomposition of Normal $1$-Currents -/

/-- **Smirnov's Full Decomposition Theorem for Normal $1$-Currents** (S. K. Smirnov, *Algebra i
Analiz* **5** (1993), no. 4, 206–238; English transl. *St. Petersburg Math. J.* **5** (1994),
no. 4, 841–867, Theorems B and C; E. Paolini and E. Stepanov, *J. Funct. Anal.* **263** (2012),
no. 11, 3358–3390, Theorem 5.5, doi:10.1016/j.jfa.2012.08.009; E. Paolini and E. Stepanov,
*J. Funct. Anal.* **264** (2013), no. 6, 1269–1295, Theorem 5.1 and Corollary 5.2,
doi:10.1016/j.jfa.2012.12.007): every vector measure $F$ on $\mathbb{R}^n$ with distributional
divergence $\mathrm{div}(F) = \mu_+ - \mu_-$ splits without total-variation cancellation as
$F = F_0 + G$, $|F| = |F_0| + |G|$, with $\mathrm{div}(F_0) = 0$ represented by a
zero-cancellation unit-speed curve superposition $\nu_0$ and $\mathrm{div}(G) = \mu_+ - \mu_-$
represented by a zero-cancellation simple/constant curve superposition $\eta$ from $\mu_+$ to
$\mu_-$. -/
megatheorem smirnov_normalFlow_decomposition {n : ℕ}
    {F : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {μp μm : Measure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasDistDiv F μp μm) :
    ∃ (F₀ G : VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (ν₀ η : Measure C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin n))),
      F = F₀ + G ∧
      HasDistDiv F₀ 0 0 ∧
      HasDistDiv G μp μm ∧
      F.variation = F₀.variation + G.variation ∧
      IsUnitSpeedCurveSuperposition F₀ ν₀ ∧
      IsCurveSuperposition G μp μm η

end PaperLib.Geometry.MeasureTheory
