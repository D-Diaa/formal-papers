module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import PaperLib.Geometry.MetricMagnitude.Basic
public import PaperLib.Geometry.MetricMagnitude.PositiveDefinite
public import Mathlib.Data.EReal.Basic

import PaperLib.Geometry.MetricMagnitude.HeineBorel

/-!
# Compact Metric Space Magnitude, the One-Point Property, and Meckes' Extension Theorem

This module defines the magnitude of arbitrary (in particular compact) subsets of a pseudo-metric
space via the supremum over finite subsets, establishes the guarded real-valued and extended-real
APIs (finiteness, monotonicity, isometric invariance, and normed-space scaling), formalizes the
one-point property and its equivalence with `MagnitudeHomology.HasSmallScaleMagnitudeLimit` on
finite spaces, and proves Meckes' continuous-extension coincidence theorem in Lean with standard
axioms.

## Main declarations

* `Metric.hasMetricMagAt_of_isPosDefAt`, `Metric.finiteMagAt_mono_of_isPosDefAt`,
  `Metric.finiteMagAt_nonneg_of_isPosDefAt`, `Metric.one_le_finiteMagAt_of_isPosDefAt`:
  positive-definiteness bridges for `Metric.finiteMagAt` and `Metric.finiteMag`.
* `Metric.compactMagnitudeAt`, `Metric.compactMagnitude`, `Metric.HasFiniteMagAt`,
  `Metric.HasFiniteMag`, `Metric.compactMagAt`, `Metric.compactMag`: extended-real and guarded
  real magnitude of subsets, with bridge lemmas `Metric.compactMagnitudeAt_eq_of_hasFiniteMagAt`,
  `Metric.hasFiniteMagAt_iff_compactMagnitudeAt_lt_top`, empty/singleton/finset formulas
  (`Metric.compactMagAt_empty`, `Metric.compactMagAt_singleton`, `Metric.compactMagAt_finset`),
  lower bound `Metric.one_le_compactMagAt`, monotonicity (`Metric.hasFiniteMagAt_mono`,
  `Metric.compactMagAt_mono`), isometric invariance (`Isometry.hasFiniteMagAt_image`,
  `Isometry.compactMagAt_image`), and normed-space scaling (`Metric.hasFiniteMag_smul_iff`,
  `Metric.compactMag_smul`).
* `Metric.HasOnePointProperty`: the one-point property for subsets of a pseudo-metric space, with
  `Metric.hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit`,
  `Isometry.hasOnePointProperty_image_iff`, `Metric.hasOnePointProperty_smul_iff`,
  `Metric.hasOnePointProperty_mono`, `Metric.hasOnePointProperty_image_strictMono_real`, and
  `Metric.hasOnePointProperty_finset_real`.
* `Metric.hasFiniteMagAt_and_eq_compactMagAt_of_continuousAt`,
  `Metric.hasFiniteMag_and_eq_compactMag_of_continuousAt`,
  `Metric.forall_hasFiniteMag_and_eq_compactMag_of_continuous`: Meckes' continuous-extension
  coincidence theorem on `TopologicalSpace.NonemptyCompacts M`.
* `Metric.compactMag_zero_one_two`, `Metric.hasFiniteMagAt_Icc_zero_one`,
  `Metric.hasOnePointProperty_Icc_zero_one`, `Metric.not_hasFiniteMag_univ_real`,
  `Metric.compactMagnitude_univ_real`: finite, infinite-compact, and infinite-magnitude witnesses.
-/

@[expose] public section

open Filter Set PaperLib
open scoped Pointwise Topology

namespace Metric

/-! ### Positive-definiteness bridges for `Metric.finiteMagAt` -/

section PosDefFiniteBridges

variable {M : Type*} [PseudoMetricSpace M]

/-- Positive definiteness at scale `t` guarantees `Metric.HasMetricMagAt` for every finite
subset. -/
theorem hasMetricMagAt_of_isPosDefAt {t : ℝ} (hpd : IsPosDefAt M t) (F : Finset M) :
    HasMetricMagAt F t :=
  (hpd F).hasMagnitude

/-- Positive definiteness at scale `t` identifies `Metric.finiteMagAt` with
`MagnitudeHomology.metricMagnitude`. -/
theorem finiteMagAt_eq_metricMagnitude_of_isPosDefAt [DecidableEq M] {t : ℝ}
    (hpd : IsPosDefAt M t) (F : Finset M) :
    finiteMagAt F t = MagnitudeHomology.metricMagnitude (↥F) (Real.exp (-t)) :=
  finiteMagAt_eq_metricMagnitude_of_isUnit (hpd F).isUnit

/-- Inclusion-monotonicity of `Metric.finiteMagAt` on a space positive definite at scale `t`. -/
theorem finiteMagAt_mono_of_isPosDefAt {t : ℝ} (hpd : IsPosDefAt M t) {F₁ F₂ : Finset M}
    (hsub : F₁ ⊆ F₂) : finiteMagAt F₁ t ≤ finiteMagAt F₂ t := by
  classical
  rw [finiteMagAt_eq_metricMagnitude_of_isPosDefAt hpd F₁,
    finiteMagAt_eq_metricMagnitude_of_isPosDefAt hpd F₂]
  exact metricMagnitude_mono_of_isPosDefAt hpd hsub

/-- Inclusion-monotonicity of `Metric.finiteMag` on a positive definite space. -/
theorem finiteMag_mono_of_isPosDef (hpd : IsPosDef M) {F₁ F₂ : Finset M}
    (hsub : F₁ ⊆ F₂) : finiteMag F₁ ≤ finiteMag F₂ :=
  finiteMagAt_mono_of_isPosDefAt hpd hsub

/-- Nonnegativity of `Metric.finiteMagAt` on a space positive definite at scale `t`. -/
theorem finiteMagAt_nonneg_of_isPosDefAt {t : ℝ} (hpd : IsPosDefAt M t) (F : Finset M) :
    0 ≤ finiteMagAt F t := by
  rw [← finiteMagAt_empty (M := M) t]
  exact finiteMagAt_mono_of_isPosDefAt hpd (Finset.empty_subset F)

/-- On a space positive definite at scale `t`, every nonempty finite subset has magnitude at least
`1`. -/
theorem one_le_finiteMagAt_of_isPosDefAt {t : ℝ} (hpd : IsPosDefAt M t) {F : Finset M}
    (hF : F.Nonempty) : 1 ≤ finiteMagAt F t := by
  classical
  rw [finiteMagAt_eq_metricMagnitude_of_isPosDefAt hpd F]
  exact one_le_metricMagnitude_finset_of_isPosDefAt hpd hF

end PosDefFiniteBridges

/-! ### Compact metric space magnitude -/

section CompactMagDefs

variable {M : Type*} [PseudoMetricSpace M]

/-- Extended-real magnitude of a subset `K : Set M` at scale `t : ℝ`, defined as the supremum of
`finiteMagAt F t` over all finite subsets `F ⊆ K`. -/
noncomputable def compactMagnitudeAt (K : Set M) (t : ℝ) : EReal :=
  sSup ((fun F : Finset M ↦ (finiteMagAt F t : EReal)) '' {F : Finset M | (F : Set M) ⊆ K})

lemma compactMagnitudeAt_def (K : Set M) (t : ℝ) :
    compactMagnitudeAt K t =
      sSup ((fun F : Finset M ↦ (finiteMagAt F t : EReal)) ''
        {F : Finset M | (F : Set M) ⊆ K}) := rfl

/-- Unit-scale extended-real magnitude `compactMagnitude K := compactMagnitudeAt K 1`. -/
noncomputable def compactMagnitude (K : Set M) : EReal := compactMagnitudeAt K 1

lemma compactMagnitude_def (K : Set M) : compactMagnitude K = compactMagnitudeAt K 1 := rfl

@[simp] lemma compactMagnitude_eq_compactMagnitudeAt_one (K : Set M) :
    compactMagnitude K = compactMagnitudeAt K 1 := rfl

/-- Predicate stating that the finite-subset magnitudes of `K : Set M` at scale `t : ℝ` are
bounded above. -/
def HasFiniteMagAt (K : Set M) (t : ℝ) : Prop :=
  BddAbove ((fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K})

lemma hasFiniteMagAt_def (K : Set M) (t : ℝ) :
    HasFiniteMagAt K t ↔
      BddAbove ((fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K}) :=
  Iff.rfl

/-- Explicit upper-bound characterization of `Metric.HasFiniteMagAt`. -/
theorem hasFiniteMagAt_iff (K : Set M) (t : ℝ) :
    HasFiniteMagAt K t ↔
      ∃ C : ℝ, ∀ F : Finset M, (F : Set M) ⊆ K → finiteMagAt F t ≤ C := by
  rw [hasFiniteMagAt_def, bddAbove_def]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun F hF ↦ hC _ ⟨F, hF, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨F, hF, rfl⟩; exact hC F hF⟩⟩

/-- Predicate stating that `K : Set M` has finite magnitude at unit scale `t = 1`. -/
def HasFiniteMag (K : Set M) : Prop := HasFiniteMagAt K 1

lemma hasFiniteMag_def (K : Set M) : HasFiniteMag K ↔ HasFiniteMagAt K 1 := Iff.rfl

@[simp] lemma hasFiniteMag_iff_hasFiniteMagAt_one (K : Set M) :
    HasFiniteMag K ↔ HasFiniteMagAt K 1 := Iff.rfl

/-- Real-valued magnitude of `K : Set M` at scale `t : ℝ`, defined as the real supremum of
`finiteMagAt F t` over finite `F ⊆ K` (meaningful under `Metric.HasFiniteMagAt K t`). -/
noncomputable def compactMagAt (K : Set M) (t : ℝ) : ℝ :=
  sSup ((fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K})

lemma compactMagAt_def (K : Set M) (t : ℝ) :
    compactMagAt K t =
      sSup ((fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K}) := rfl

/-- Unit-scale real-valued magnitude `compactMag K := compactMagAt K 1`. -/
noncomputable def compactMag (K : Set M) : ℝ := compactMagAt K 1

lemma compactMag_def (K : Set M) : compactMag K = compactMagAt K 1 := rfl

@[simp] lemma compactMag_eq_compactMagAt_one (K : Set M) :
    compactMag K = compactMagAt K 1 := rfl

private lemma finiteMagAt_image_nonempty (K : Set M) (t : ℝ) :
    ((fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K}).Nonempty :=
  ⟨0, ∅, by simp, finiteMagAt_empty t⟩

/-- For any finite subset `F ⊆ K`, `(finiteMagAt F t : EReal) ≤ compactMagnitudeAt K t`. -/
theorem finiteMagAt_le_compactMagnitudeAt {K : Set M} {F : Finset M} (hFK : (F : Set M) ⊆ K)
    (t : ℝ) : (finiteMagAt F t : EReal) ≤ compactMagnitudeAt K t :=
  le_sSup ⟨F, hFK, rfl⟩

/-- The extended-real magnitude `compactMagnitudeAt K t` is always nonnegative. -/
theorem zero_le_compactMagnitudeAt (K : Set M) (t : ℝ) :
    (0 : EReal) ≤ compactMagnitudeAt K t := by
  simpa only [finiteMagAt_empty, EReal.coe_zero] using
    finiteMagAt_le_compactMagnitudeAt (K := K) (F := ∅) (by simp) t

/-- Upper-bound characterization of `Metric.compactMagnitudeAt`. -/
theorem compactMagnitudeAt_le_iff {K : Set M} {t : ℝ} {c : EReal} :
    compactMagnitudeAt K t ≤ c ↔
      ∀ F : Finset M, (F : Set M) ⊆ K → (finiteMagAt F t : EReal) ≤ c := by
  rw [compactMagnitudeAt_def, sSup_le_iff]
  constructor
  · intro h F hF
    exact h _ ⟨F, hF, rfl⟩
  · rintro h _ ⟨F, hF, rfl⟩
    exact h F hF

/-- Under `HasFiniteMagAt K t`, every finite subset `F ⊆ K` satisfies
`finiteMagAt F t ≤ compactMagAt K t`. -/
theorem finiteMagAt_le_compactMagAt {K : Set M} {t : ℝ} (hK : HasFiniteMagAt K t)
    {F : Finset M} (hFK : (F : Set M) ⊆ K) : finiteMagAt F t ≤ compactMagAt K t :=
  le_csSup hK ⟨F, hFK, rfl⟩

/-- Unit-scale specialization of `Metric.finiteMagAt_le_compactMagAt`. -/
theorem finiteMag_le_compactMag {K : Set M} (hK : HasFiniteMag K) {F : Finset M}
    (hFK : (F : Set M) ⊆ K) : finiteMag F ≤ compactMag K :=
  finiteMagAt_le_compactMagAt hK hFK

/-- Any uniform upper bound `c` on `finiteMagAt F t` for finite `F ⊆ K` bounds `compactMagAt K t`
from above. -/
theorem compactMagAt_le_of_forall {K : Set M} {t c : ℝ}
    (h : ∀ F : Finset M, (F : Set M) ⊆ K → finiteMagAt F t ≤ c) :
    compactMagAt K t ≤ c := by
  refine csSup_le (finiteMagAt_image_nonempty K t) ?_
  rintro _ ⟨F, hF, rfl⟩
  exact h F hF

/-- Under `HasFiniteMagAt K t`, `compactMagAt K t` is nonnegative. -/
theorem compactMagAt_nonneg {K : Set M} {t : ℝ} (hK : HasFiniteMagAt K t) :
    0 ≤ compactMagAt K t := by
  simpa only [finiteMagAt_empty] using
    finiteMagAt_le_compactMagAt hK (F := ∅) (by simp)

/-- Guarded bridge between `compactMagAt` and `compactMagnitudeAt`: when `HasFiniteMagAt K t`
holds, coercing `compactMagAt K t` to `EReal` recovers `compactMagnitudeAt K t`. -/
theorem compactMagnitudeAt_eq_of_hasFiniteMagAt {K : Set M} {t : ℝ} (hK : HasFiniteMagAt K t) :
    ((compactMagAt K t : ℝ) : EReal) = compactMagnitudeAt K t := by
  refine le_antisymm ?_ ?_
  · have hne : compactMagnitudeAt K t ≠ ⊤ := by
      obtain ⟨C, hC⟩ := (hasFiniteMagAt_iff K t).mp hK
      have hle : compactMagnitudeAt K t ≤ (C : EReal) :=
        compactMagnitudeAt_le_iff.mpr fun F hF ↦ EReal.coe_le_coe_iff.mpr (hC F hF)
      exact (hle.trans_lt (EReal.coe_lt_top C)).ne
    have hbot : compactMagnitudeAt K t ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le (zero_le_compactMagnitudeAt K t))
    rw [← EReal.coe_toReal hne hbot, EReal.coe_le_coe_iff]
    refine compactMagAt_le_of_forall fun F hF ↦ ?_
    have hle : (finiteMagAt F t : EReal) ≤ ((compactMagnitudeAt K t).toReal : EReal) := by
      rw [EReal.coe_toReal hne hbot]
      exact finiteMagAt_le_compactMagnitudeAt hF t
    exact EReal.coe_le_coe_iff.mp hle
  · refine compactMagnitudeAt_le_iff.mpr fun F hF ↦ ?_
    exact EReal.coe_le_coe_iff.mpr (finiteMagAt_le_compactMagAt hK hF)

/-- Unit-scale bridge between `compactMag` and `compactMagnitude`. -/
theorem compactMagnitude_eq_of_hasFiniteMag {K : Set M} (hK : HasFiniteMag K) :
    ((compactMag K : ℝ) : EReal) = compactMagnitude K :=
  compactMagnitudeAt_eq_of_hasFiniteMagAt hK

/-- A subset `K` has finite magnitude at scale `t` if and only if `compactMagnitudeAt K t < ⊤`. -/
theorem hasFiniteMagAt_iff_compactMagnitudeAt_lt_top (K : Set M) (t : ℝ) :
    HasFiniteMagAt K t ↔ compactMagnitudeAt K t < ⊤ := by
  constructor
  · intro hK
    rw [← compactMagnitudeAt_eq_of_hasFiniteMagAt hK]
    exact EReal.coe_lt_top _
  · intro hlt
    have hbot : compactMagnitudeAt K t ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le (zero_le_compactMagnitudeAt K t))
    refine (hasFiniteMagAt_iff K t).mpr ⟨(compactMagnitudeAt K t).toReal, fun F hF ↦ ?_⟩
    have hle : (finiteMagAt F t : EReal) ≤ ((compactMagnitudeAt K t).toReal : EReal) := by
      rw [EReal.coe_toReal hlt.ne hbot]
      exact finiteMagAt_le_compactMagnitudeAt hF t
    exact EReal.coe_le_coe_iff.mp hle

/-- Unit-scale equivalence between `HasFiniteMag K` and `compactMagnitude K < ⊤`. -/
theorem hasFiniteMag_iff_compactMagnitude_lt_top (K : Set M) :
    HasFiniteMag K ↔ compactMagnitude K < ⊤ :=
  hasFiniteMagAt_iff_compactMagnitudeAt_lt_top K 1

/-- Under `HasFiniteMagAt K t`, `compactMagAt K t` equals `(compactMagnitudeAt K t).toReal`. -/
theorem compactMagAt_eq_toReal_compactMagnitudeAt {K : Set M} {t : ℝ} (hK : HasFiniteMagAt K t) :
    compactMagAt K t = (compactMagnitudeAt K t).toReal := by
  rw [← compactMagnitudeAt_eq_of_hasFiniteMagAt hK, EReal.toReal_coe]

/-! ### Empty set, singletons, lower bounds, finite sets, and monotonicity -/

private lemma finiteMagAt_subset_empty_le {F : Finset M} (hF : (F : Set M) ⊆ ∅) (t : ℝ) :
    finiteMagAt F t ≤ 0 := by
  rw [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF), finiteMagAt_empty]

@[simp] theorem hasFiniteMagAt_empty (t : ℝ) : HasFiniteMagAt (∅ : Set M) t :=
  (hasFiniteMagAt_iff ∅ t).mpr ⟨0, fun _ hF ↦ finiteMagAt_subset_empty_le hF t⟩

@[simp] theorem compactMagAt_empty (t : ℝ) : compactMagAt (∅ : Set M) t = 0 :=
  le_antisymm (compactMagAt_le_of_forall fun _ hF ↦ finiteMagAt_subset_empty_le hF t)
    (compactMagAt_nonneg (hasFiniteMagAt_empty t))

@[simp] theorem compactMagnitudeAt_empty (t : ℝ) : compactMagnitudeAt (∅ : Set M) t = 0 := by
  rw [← compactMagnitudeAt_eq_of_hasFiniteMagAt (hasFiniteMagAt_empty t), compactMagAt_empty,
    EReal.coe_zero]

/-- The empty set has finite unit-scale magnitude. -/
theorem hasFiniteMag_empty : HasFiniteMag (∅ : Set M) := hasFiniteMagAt_empty 1

/-- The unit-scale compact magnitude of the empty set is `0`. -/
theorem compactMag_empty : compactMag (∅ : Set M) = 0 := compactMagAt_empty 1

/-- The extended-real unit-scale magnitude of the empty set is `0`. -/
theorem compactMagnitude_empty : compactMagnitude (∅ : Set M) = 0 := compactMagnitudeAt_empty 1

private lemma finiteMagAt_subset_singleton_le {x : M} {F : Finset M} (hF : (F : Set M) ⊆ {x})
    (t : ℝ) : finiteMagAt F t ≤ 1 := by
  rcases Set.subset_singleton_iff_eq.mp hF with hFe | hFx
  · rw [Finset.coe_eq_empty.mp hFe, finiteMagAt_empty]; exact zero_le_one
  · rw [Finset.coe_injective (by simpa using hFx : (F : Set M) = ({x} : Finset M)),
      finiteMagAt_singleton]

@[simp] theorem hasFiniteMagAt_singleton (x : M) (t : ℝ) : HasFiniteMagAt ({x} : Set M) t :=
  (hasFiniteMagAt_iff {x} t).mpr ⟨1, fun _ hF ↦ finiteMagAt_subset_singleton_le hF t⟩

@[simp] theorem compactMagAt_singleton (x : M) (t : ℝ) : compactMagAt ({x} : Set M) t = 1 :=
  le_antisymm (compactMagAt_le_of_forall fun _ hF ↦ finiteMagAt_subset_singleton_le hF t) <| by
    simpa only [finiteMagAt_singleton] using
      finiteMagAt_le_compactMagAt (hasFiniteMagAt_singleton x t)
        (F := ({x} : Finset M)) (by simp)

@[simp] theorem compactMagnitudeAt_singleton (x : M) (t : ℝ) :
    compactMagnitudeAt ({x} : Set M) t = 1 := by
  rw [← compactMagnitudeAt_eq_of_hasFiniteMagAt (hasFiniteMagAt_singleton x t),
    compactMagAt_singleton, EReal.coe_one]

/-- Every singleton has finite unit-scale magnitude. -/
theorem hasFiniteMag_singleton (x : M) : HasFiniteMag ({x} : Set M) := hasFiniteMagAt_singleton x 1

/-- The unit-scale compact magnitude of a singleton is `1`. -/
theorem compactMag_singleton (x : M) : compactMag ({x} : Set M) = 1 := compactMagAt_singleton x 1

/-- The extended-real unit-scale magnitude of a singleton is `1`. -/
theorem compactMagnitude_singleton (x : M) : compactMagnitude ({x} : Set M) = 1 :=
  compactMagnitudeAt_singleton x 1

/-- Every nonempty subset with finite magnitude at scale `t` has compact magnitude at least `1`. -/
theorem one_le_compactMagAt {K : Set M} {t : ℝ} (hKne : K.Nonempty) (hK : HasFiniteMagAt K t) :
    1 ≤ compactMagAt K t := by
  obtain ⟨x, hx⟩ := hKne
  simpa only [finiteMagAt_singleton] using
    finiteMagAt_le_compactMagAt hK (F := ({x} : Finset M)) (by simpa using hx)

/-- Unit-scale specialization of `Metric.one_le_compactMagAt`. -/
theorem one_le_compactMag {K : Set M} (hKne : K.Nonempty) (hK : HasFiniteMag K) :
    1 ≤ compactMag K :=
  one_le_compactMagAt hKne hK

/-- Every finite subset has finite compact magnitude at every scale `t`. -/
theorem hasFiniteMagAt_finset (F : Finset M) (t : ℝ) : HasFiniteMagAt (F : Set M) t := by
  have hfin : {G : Finset M | (G : Set M) ⊆ (F : Set M)}.Finite := by
    refine (F.powerset.finite_toSet).subset fun G hG ↦ ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.coe_subset.mp hG
  exact (hfin.image (fun G : Finset M ↦ finiteMagAt G t)).bddAbove

/-- On a space positive definite at scale `t`, the compact magnitude of a finite subset `F` is
finite and agrees with `Metric.finiteMagAt F t`. -/
theorem compactMagAt_finset {t : ℝ} (hpd : IsPosDefAt M t) (F : Finset M) :
    HasFiniteMagAt (F : Set M) t ∧ compactMagAt (F : Set M) t = finiteMagAt F t := by
  have hfin : HasFiniteMagAt (F : Set M) t := hasFiniteMagAt_finset F t
  refine ⟨hfin, le_antisymm ?_ (finiteMagAt_le_compactMagAt hfin Subset.rfl)⟩
  refine compactMagAt_le_of_forall fun G hG ↦ ?_
  exact finiteMagAt_mono_of_isPosDefAt hpd (Finset.coe_subset.mp hG)

/-- Unit-scale specialization of `Metric.compactMagAt_finset`. -/
theorem compactMag_finset (hpd : IsPosDef M) (F : Finset M) :
    HasFiniteMag (F : Set M) ∧ compactMag (F : Set M) = finiteMag F :=
  compactMagAt_finset hpd F

/-- Extended-real compact magnitude is inclusion-monotone. -/
theorem compactMagnitudeAt_mono {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (t : ℝ) :
    compactMagnitudeAt K₁ t ≤ compactMagnitudeAt K₂ t :=
  compactMagnitudeAt_le_iff.mpr fun _ hF ↦ finiteMagAt_le_compactMagnitudeAt (hF.trans hsub) t

/-- Finiteness of magnitude is inherited by subsets. -/
theorem hasFiniteMagAt_mono {K₁ K₂ : Set M} {t : ℝ} (hsub : K₁ ⊆ K₂)
    (hK₂ : HasFiniteMagAt K₂ t) : HasFiniteMagAt K₁ t :=
  hK₂.mono (Set.image_mono fun _ hF ↦ hF.trans hsub)

/-- Unit-scale specialization of `Metric.hasFiniteMagAt_mono`. -/
theorem hasFiniteMag_mono {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (hK₂ : HasFiniteMag K₂) :
    HasFiniteMag K₁ :=
  hasFiniteMagAt_mono hsub hK₂

/-- Real compact magnitude is inclusion-monotone whenever the larger set has finite magnitude. -/
theorem compactMagAt_mono {K₁ K₂ : Set M} {t : ℝ} (hsub : K₁ ⊆ K₂)
    (hK₂ : HasFiniteMagAt K₂ t) : compactMagAt K₁ t ≤ compactMagAt K₂ t :=
  csSup_le_csSup hK₂ (finiteMagAt_image_nonempty K₁ t)
    (Set.image_mono fun _ hF ↦ hF.trans hsub)

/-- Unit-scale specialization of `Metric.compactMagAt_mono`. -/
theorem compactMag_mono {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (hK₂ : HasFiniteMag K₂) :
    compactMag K₁ ≤ compactMag K₂ :=
  compactMagAt_mono hsub hK₂

end CompactMagDefs

/-! ### Isometric invariance and normed-space scaling -/

section IsometryAndScaling

private lemma finiteMagAt_image_set_eq_of_isometry {M N : Type*} [MetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (K : Set M) (t : ℝ) :
    (fun F : Finset N ↦ finiteMagAt F t) '' {F : Finset N | (F : Set N) ⊆ f '' K} =
      (fun F : Finset M ↦ finiteMagAt F t) '' {F : Finset M | (F : Set M) ⊆ K} := by
  ext r
  constructor
  · rintro ⟨F', hF', rfl⟩
    let F : Finset M := F'.preimage f hf.injective.injOn
    have hFK : (F : Set M) ⊆ K := by
      intro x hx
      have hfx : f x ∈ f '' K := hF' (Finset.mem_preimage.mp hx)
      rcases hfx with ⟨x', hx'K, hxx'⟩
      rwa [← hf.injective hxx']
    have hmap : F.map ⟨f, hf.injective⟩ = F' := by
      ext y
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, F, Finset.mem_preimage]
      constructor
      · rintro ⟨x, hfx, rfl⟩
        exact hfx
      · intro hy
        rcases hF' hy with ⟨x, _, rfl⟩
        exact ⟨x, hy, rfl⟩
    refine ⟨F, hFK, ?_⟩
    dsimp only
    rw [← hmap, hf.finiteMagAt_map hf.injective F t]
  · rintro ⟨F, hFK, rfl⟩
    refine ⟨F.map ⟨f, hf.injective⟩, ?_, hf.finiteMagAt_map hf.injective F t⟩
    change ((F.map ⟨f, hf.injective⟩ : Finset N) : Set N) ⊆ f '' K
    rw [Finset.coe_map]
    exact Set.image_mono hFK

/-- Isometric embeddings preserve `Metric.compactMagnitudeAt`. -/
theorem _root_.Isometry.compactMagnitudeAt_image {M N : Type*} [MetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (K : Set M) (t : ℝ) :
    compactMagnitudeAt (f '' K) t = compactMagnitudeAt K t := by
  rw [compactMagnitudeAt_def, compactMagnitudeAt_def]
  change sSup (((fun r : ℝ ↦ (r : EReal)) ∘ (fun F : Finset N ↦ finiteMagAt F t)) '' _) =
    sSup (((fun r : ℝ ↦ (r : EReal)) ∘ (fun F : Finset M ↦ finiteMagAt F t)) '' _)
  rw [Set.image_comp, Set.image_comp, finiteMagAt_image_set_eq_of_isometry hf K t]

/-- Isometric embeddings preserve `Metric.HasFiniteMagAt`. -/
theorem _root_.Isometry.hasFiniteMagAt_image {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) (K : Set M) (t : ℝ) :
    HasFiniteMagAt (f '' K) t ↔ HasFiniteMagAt K t := by
  rw [hasFiniteMagAt_def, hasFiniteMagAt_def, finiteMagAt_image_set_eq_of_isometry hf K t]

/-- Isometric embeddings preserve `Metric.compactMagAt`. -/
theorem _root_.Isometry.compactMagAt_image {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) (K : Set M) (t : ℝ) :
    compactMagAt (f '' K) t = compactMagAt K t := by
  rw [compactMagAt_def, compactMagAt_def, finiteMagAt_image_set_eq_of_isometry hf K t]

/-- Isometric embeddings preserve `Metric.HasFiniteMag`. -/
theorem _root_.Isometry.hasFiniteMag_image {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) (K : Set M) :
    HasFiniteMag (f '' K) ↔ HasFiniteMag K :=
  hf.hasFiniteMagAt_image K 1

/-- Isometric embeddings preserve `Metric.compactMag`. -/
theorem _root_.Isometry.compactMag_image {M N : Type*} [MetricSpace M] [PseudoMetricSpace N]
    {f : M → N} (hf : Isometry f) (K : Set M) :
    compactMag (f '' K) = compactMag K :=
  hf.compactMagAt_image K 1

private def smulEmb {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) : E ↪ E :=
  ⟨(c • ·), smul_right_injective E hc.ne'⟩

private noncomputable def smulMapSubtypeEquiv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (F : Finset E) :
    ↥F ≃ ↥(F.map (smulEmb hc)) where
  toFun x := ⟨c • x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
  left_inv x := Subtype.ext <| smul_right_injective E hc.ne' <|
    (Finset.mem_map.mp ((Finset.mem_map (s := F) (f := smulEmb hc)).mpr
      ⟨x.1, x.2, rfl⟩)).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2

private lemma finiteMagAt_map_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    finiteMagAt (F.map (smulEmb hc)) t = finiteMagAt F (c * t) := by
  rw [finiteMagAt_def, finiteMagAt_def]
  have hsub : (MagnitudeHomology.similarityMatrix
      (↥(F.map (smulEmb hc))) (Real.exp (-t))).submatrix
      (smulMapSubtypeEquiv hc F) (smulMapSubtypeEquiv hc F) =
      MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-(c * t))) := by
    ext x y
    simp only [Matrix.submatrix_apply, MagnitudeHomology.similarityMatrix_apply, Subtype.dist_eq,
      smulMapSubtypeEquiv]
    change (Real.exp (-t)) ^ dist (c • x.1) (c • y.1) = (Real.exp (-(c * t))) ^ dist x.1 y.1
    rw [dist_smul₀, Real.norm_of_nonneg hc.le, ← Real.exp_mul, ← Real.exp_mul]
    congr 1
    ring
  rw [← hsub]
  exact (Matrix.magnitude_submatrix_equiv (smulMapSubtypeEquiv hc F) _).symm

private lemma finiteMagAt_image_set_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Set E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (fun F : Finset E ↦ finiteMagAt F t) '' {F : Finset E | (F : Set E) ⊆ c • K} =
      (fun F : Finset E ↦ finiteMagAt F (c * t)) '' {F : Finset E | (F : Set E) ⊆ K} := by
  have hinj : Function.Injective (fun x : E ↦ c • x) := smul_right_injective E hc.ne'
  ext r
  constructor
  · rintro ⟨F', hF', rfl⟩
    let F : Finset E := F'.preimage (c • ·) hinj.injOn
    have hFK : (F : Set E) ⊆ K := by
      intro x hx
      have hcx : c • x ∈ c • K := hF' (Finset.mem_preimage.mp hx)
      rcases Set.mem_smul_set.mp hcx with ⟨x', hx'K, hxx'⟩
      rwa [← hinj hxx']
    have hmap : F.map (smulEmb hc) = F' := by
      ext y
      simp only [Finset.mem_map, smulEmb, Function.Embedding.coeFn_mk, F, Finset.mem_preimage]
      constructor
      · rintro ⟨x, hcx, rfl⟩
        exact hcx
      · intro hy
        rcases Set.mem_smul_set.mp (hF' hy) with ⟨x, _, rfl⟩
        exact ⟨x, hy, rfl⟩
    refine ⟨F, hFK, ?_⟩
    dsimp only
    rw [← hmap, finiteMagAt_map_smul F hc t]
  · rintro ⟨F, hFK, rfl⟩
    refine ⟨F.map (smulEmb hc), ?_, finiteMagAt_map_smul F hc t⟩
    change ((F.map (smulEmb hc) : Finset E) : Set E) ⊆ c • K
    rw [Finset.coe_map]
    exact Set.image_mono hFK

/-- Scaling a subset by `c > 0` in a real seminormed space multiplies the scale parameter of
`compactMagnitudeAt` by `c`. -/
theorem compactMagnitudeAt_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    compactMagnitudeAt (c • K) t = compactMagnitudeAt K (c * t) := by
  rw [compactMagnitudeAt_def, compactMagnitudeAt_def]
  change sSup (((fun r : ℝ ↦ (r : EReal)) ∘ (fun F : Finset E ↦ finiteMagAt F t)) '' _) =
    sSup (((fun r : ℝ ↦ (r : EReal)) ∘ (fun F : Finset E ↦ finiteMagAt F (c * t))) '' _)
  rw [Set.image_comp, Set.image_comp, finiteMagAt_image_set_smul K hc t]

/-- Scaling invariance of `Metric.HasFiniteMagAt` in a real seminormed space. -/
theorem hasFiniteMagAt_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasFiniteMagAt (c • K) t ↔ HasFiniteMagAt K (c * t) := by
  rw [hasFiniteMagAt_def, hasFiniteMagAt_def, finiteMagAt_image_set_smul K hc t]

/-- Scaling formula `compactMagAt (c • K) t = compactMagAt K (c * t)` for `c > 0`. -/
theorem compactMagAt_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    compactMagAt (c • K) t = compactMagAt K (c * t) := by
  rw [compactMagAt_def, compactMagAt_def, finiteMagAt_image_set_smul K hc t]

/-- Unit-scale finiteness of `t • K` (`t > 0`) is equivalent to `HasFiniteMagAt K t`. -/
theorem hasFiniteMag_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {t : ℝ} (ht : 0 < t) :
    HasFiniteMag (t • K) ↔ HasFiniteMagAt K t := by
  simpa only [hasFiniteMag_iff_hasFiniteMagAt_one, mul_one] using hasFiniteMagAt_smul_iff K ht 1

/-- In a real seminormed space, `compactMag (t • K) = compactMagAt K t` for every `t > 0`. -/
theorem compactMag_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {t : ℝ} (ht : 0 < t) :
    compactMag (t • K) = compactMagAt K t := by
  simpa only [compactMag_eq_compactMagAt_one, mul_one] using compactMagAt_smul K ht 1

/-- In a real seminormed space, `compactMagnitude (t • K) = compactMagnitudeAt K t` for every
`t > 0`. -/
theorem compactMagnitude_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {t : ℝ} (ht : 0 < t) :
    compactMagnitude (t • K) = compactMagnitudeAt K t := by
  simpa only [compactMagnitude_eq_compactMagnitudeAt_one, mul_one] using
    compactMagnitudeAt_smul K ht 1

end IsometryAndScaling

/-! ### The one-point property -/

section OnePointProperty

variable {M : Type*} [PseudoMetricSpace M]

/-- A subset `K : Set M` has the *one-point property* if it is nonempty, has finite magnitude at
all sufficiently small positive scales `t > 0`, and satisfies `compactMagAt K t → 1` as
`t → 0⁺`. -/
def HasOnePointProperty (K : Set M) : Prop :=
  K.Nonempty ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t) ∧
    Tendsto (fun t : ℝ ↦ compactMagAt K t) (𝓝[>] 0) (𝓝 1)

lemma hasOnePointProperty_def (K : Set M) :
    HasOnePointProperty K ↔
      K.Nonempty ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t) ∧
        Tendsto (fun t : ℝ ↦ compactMagAt K t) (𝓝[>] 0) (𝓝 1) := Iff.rfl

@[simp, grind =]
lemma hasOnePointProperty_iff (K : Set M) :
    HasOnePointProperty K ↔
      K.Nonempty ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t) ∧
        Tendsto (fun t : ℝ ↦ compactMagAt K t) (𝓝[>] 0) (𝓝 1) := Iff.rfl

/-- Every set satisfying `Metric.HasOnePointProperty` is nonempty. -/
theorem HasOnePointProperty.nonempty {K : Set M} (h : HasOnePointProperty K) : K.Nonempty :=
  h.1

/-- Every set satisfying `Metric.HasOnePointProperty` eventually has finite magnitude as
`t → 0⁺`. -/
theorem HasOnePointProperty.eventually_hasFiniteMagAt {K : Set M} (h : HasOnePointProperty K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t :=
  h.2.1

/-- Every set satisfying `Metric.HasOnePointProperty` has `compactMagAt K t → 1` as
`t → 0⁺`. -/
theorem HasOnePointProperty.tendsto_compactMagAt {K : Set M} (h : HasOnePointProperty K) :
    Tendsto (fun t : ℝ ↦ compactMagAt K t) (𝓝[>] 0) (𝓝 1) :=
  h.2.2

/-- Every singleton has the one-point property. -/
theorem hasOnePointProperty_singleton (x : M) : HasOnePointProperty ({x} : Set M) := by
  refine ⟨Set.singleton_nonempty x, Eventually.of_forall (hasFiniteMagAt_singleton x), ?_⟩
  simpa only [compactMagAt_singleton] using tendsto_const_nhds

/-- The empty set does not have the one-point property. -/
theorem not_hasOnePointProperty_empty : ¬ HasOnePointProperty (∅ : Set M) :=
  fun h ↦ Set.not_nonempty_empty h.1

/-- On a nonempty finite subset `F ⊆ M` of a space that is eventually positive definite as
`t → 0⁺`, `Metric.HasOnePointProperty` coincides with
`MagnitudeHomology.HasSmallScaleMagnitudeLimit (↥F) 1`. -/
theorem hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit [DecidableEq M]
    {F : Finset M} (hF : F.Nonempty) (hpd : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPosDefAt M t) :
    HasOnePointProperty (F : Set M) ↔ MagnitudeHomology.HasSmallScaleMagnitudeLimit (↥F) 1 := by
  have heq : (fun t : ℝ ↦ compactMagAt (F : Set M) t) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ MagnitudeHomology.metricMagnitude (↥F) (Real.exp (-t)) := by
    filter_upwards [hpd] with t ht
    rw [(compactMagAt_finset ht F).2, finiteMagAt_eq_metricMagnitude_of_isPosDefAt ht F]
  rw [hasOnePointProperty_iff, MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff,
    tendsto_congr' heq]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨Finset.coe_nonempty.mpr hF, Eventually.of_forall (hasFiniteMagAt_finset F), h⟩⟩

/-- Monotonicity of `Metric.HasOnePointProperty`: every nonempty subset of a set with the
one-point property also has the one-point property. -/
theorem hasOnePointProperty_mono {K₁ K₂ : Set M} (hsub : K₁ ⊆ K₂) (hK₁ : K₁.Nonempty)
    (hK₂ : HasOnePointProperty K₂) : HasOnePointProperty K₁ := by
  have hfin₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K₁ t := by
    filter_upwards [hK₂.2.1] with t ht
    exact hasFiniteMagAt_mono hsub ht
  refine ⟨hK₁, hfin₁, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK₂.2.2 ?_ ?_
  · filter_upwards [hfin₁] with t ht
    exact one_le_compactMagAt hK₁ ht
  · filter_upwards [hK₂.2.1] with t ht
    exact compactMagAt_mono hsub ht

end OnePointProperty

section OnePointPropertyTransfer

/-- Isometric embeddings preserve `Metric.HasOnePointProperty`. -/
theorem _root_.Isometry.hasOnePointProperty_image_iff {M N : Type*} [MetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (K : Set M) :
    HasOnePointProperty (f '' K) ↔ HasOnePointProperty K := by
  simp only [hasOnePointProperty_iff, Set.image_nonempty, hf.hasFiniteMagAt_image,
    hf.compactMagAt_image]

/-- Positive scalar multiplication in a real seminormed space preserves
`Metric.HasOnePointProperty`. -/
theorem hasOnePointProperty_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) {c : ℝ} (hc : 0 < c) :
    HasOnePointProperty (c • K) ↔ HasOnePointProperty K := by
  have hmul : ∀ a : ℝ, 0 < a →
      Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    intro a ha
    have hcont : Continuous (fun t : ℝ ↦ a * t) := continuous_const.mul continuous_id
    have h0 : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ha ht
  have hcomp_ev : (∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt (c • K) t) ↔
      (∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt K t) := by
    constructor
    · intro h
      filter_upwards [(hmul c⁻¹ (inv_pos.mpr hc)).eventually h] with t ht
      have h' := (hasFiniteMagAt_smul_iff K hc (c⁻¹ * t)).mp ht
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h'
    · intro h
      filter_upwards [(hmul c hc).eventually h] with t ht
      exact (hasFiniteMagAt_smul_iff K hc t).mpr ht
  have hcomp_lim : Tendsto (fun t : ℝ ↦ compactMagAt (c • K) t) (𝓝[>] 0) (𝓝 1) ↔
      Tendsto (fun t : ℝ ↦ compactMagAt K t) (𝓝[>] 0) (𝓝 1) := by
    simp_rw [compactMagAt_smul K hc]
    constructor
    · intro h
      refine (h.comp (hmul c⁻¹ (inv_pos.mpr hc))).congr fun t ↦ ?_
      simp [← mul_assoc, mul_inv_cancel₀ hc.ne']
    · intro h
      exact h.comp (hmul c hc)
  have hne : (c • K).Nonempty ↔ K.Nonempty :=
    ⟨fun ⟨_, ⟨x, hx, _⟩⟩ ↦ ⟨x, hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨c • x, Set.smul_mem_smul_set hx⟩⟩
  rw [hasOnePointProperty_iff, hasOnePointProperty_iff, hne, hcomp_ev, hcomp_lim]

/-- Every nonempty strictly increasing finite subset of `ℝ` has the one-point property. -/
theorem hasOnePointProperty_image_strictMono_real {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : StrictMono a) :
    HasOnePointProperty ((Finset.image a Finset.univ : Finset ℝ) : Set ℝ) := by
  let F : Finset ℝ := Finset.image a Finset.univ
  have hFne : (F : Set ℝ).Nonempty :=
    ⟨a ⟨0, hn⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ _))⟩
  refine ⟨hFne, Eventually.of_forall (hasFiniteMagAt_finset F), ?_⟩
  refine (tendsto_finiteMagAt_image_strictMono_real_nhdsGT_zero hn ha).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((compactMagAt_finset (isPosDefAt_real ht) F).2).symm

/-- Every nonempty finite subset of `ℝ` has the one-point property. -/
theorem hasOnePointProperty_finset_real {F : Finset ℝ} (hF : F.Nonempty) :
    HasOnePointProperty (F : Set ℝ) := by
  let a : Fin F.card → ℝ := F.orderEmbOfFin rfl
  have ha : StrictMono a := (F.orderEmbOfFin rfl).strictMono
  have himg : Finset.image a Finset.univ = F := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem F rfl i, fun hx ↦ ?_⟩
    have hmem : x ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact hmem
  rw [← himg]
  exact hasOnePointProperty_image_strictMono_real hF.card_pos ha

end OnePointPropertyTransfer

/-! ### Meckes' continuous-extension coincidence theorem -/

section MeckesExtension

private lemma exists_net_sequence {M : Type*} [MetricSpace M]
    (K : TopologicalSpace.NonemptyCompacts M) :
    ∃ E : ℕ → NonemptyFinset M,
      (∀ n, ((E n).1 : Set M) ⊆ (K : Set M)) ∧
      (∀ n (x : M), x ∈ (K : Set M) →
        ∃ y ∈ (E n).1, dist x y ≤ 1 / ((n : ℝ) + 1)) := by
  have hex : ∀ n : ℕ, ∃ F : NonemptyFinset M,
      ((F.1 : Set M) ⊆ (K : Set M)) ∧
      (∀ x : M, x ∈ (K : Set M) → ∃ y ∈ F.1, dist x y ≤ 1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨s, hsK, hs_fin, hs_cov⟩ :=
      K.isCompact.finite_cover_balls (e := 1 / ((n : ℝ) + 1)) (by positivity)
    have hs_ne : s.Nonempty := by
      obtain ⟨x, hxK⟩ := K.nonempty
      obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (hs_cov hxK)
      exact ⟨y, hy.1⟩
    let F : NonemptyFinset M := ⟨hs_fin.toFinset, hs_fin.toFinset_nonempty.mpr hs_ne⟩
    refine ⟨F, fun x hx ↦ hsK (hs_fin.mem_toFinset.mp hx), fun x hxK ↦ ?_⟩
    obtain ⟨y, hy_s, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov hxK)
    rw [Metric.mem_ball] at hyx
    exact ⟨y, hs_fin.mem_toFinset.mpr hy_s, hyx.le⟩
  choose E hEK hEcov using hex
  exact ⟨E, hEK, hEcov⟩

private lemma tendsto_union_net {M : Type*} [MetricSpace M] [DecidableEq M]
    (K : TopologicalSpace.NonemptyCompacts M) {E : ℕ → NonemptyFinset M}
    (hEK : ∀ n, ((E n).1 : Set M) ⊆ (K : Set M))
    (hEcov : ∀ n (x : M), x ∈ (K : Set M) →
      ∃ y ∈ (E n).1, dist x y ≤ 1 / ((n : ℝ) + 1))
    {F : Finset M} (hFK : (F : Set M) ⊆ (K : Set M)) :
    Tendsto
      (fun n : ℕ ↦ NonemptyFinset.toNonemptyCompacts
        ⟨F ∪ (E n).1, (E n).2.mono Finset.subset_union_right⟩)
      atTop (𝓝 K) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  let U : NonemptyFinset M := ⟨F ∪ (E n).1, (E n).2.mono Finset.subset_union_right⟩
  have hUK : (U.1 : Set M) ⊆ (K : Set M) := by
    rw [Finset.coe_union]
    exact Set.union_subset hFK (hEK n)
  have hhd : dist U.toNonemptyCompacts K ≤ 1 / ((n : ℝ) + 1) := by
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyFinset.toNonemptyCompacts_coe]
    refine hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact ⟨x, hUK hx, by rw [dist_self]; positivity⟩
    · obtain ⟨y, hyE, hxy⟩ := hEcov n x hx
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right F hyE), hxy⟩
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  exact hhd.trans_lt (hle.trans_lt hN)

/-- Meckes' continuous-extension coincidence theorem at scale `t`: on a metric space positive
definite at scale `t`, if `g : TopologicalSpace.NonemptyCompacts M → ℝ` agrees with
`Metric.finiteMagAt · t` on all nonempty finite subsets and is continuous at `K`, then `K` has
finite magnitude at scale `t` and `g K = Metric.compactMagAt (K : Set M) t`. -/
theorem hasFiniteMagAt_and_eq_compactMagAt_of_continuousAt {M : Type*} [MetricSpace M] {t : ℝ}
    (hpd : IsPosDefAt M t) (K : TopologicalSpace.NonemptyCompacts M)
    {g : TopologicalSpace.NonemptyCompacts M → ℝ} (hg : ContinuousAt g K)
    (hfg : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMagAt F.1 t) :
    HasFiniteMagAt (K : Set M) t ∧ g K = compactMagAt (K : Set M) t := by
  classical
  obtain ⟨E, hEK, hEcov⟩ := exists_net_sequence K
  have hbound : ∀ F : Finset M, (F : Set M) ⊆ (K : Set M) → finiteMagAt F t ≤ g K := by
    intro F hFK
    let U : ℕ → NonemptyFinset M := fun n ↦
      ⟨F ∪ (E n).1, (E n).2.mono Finset.subset_union_right⟩
    have hUtend : Tendsto (fun n ↦ (U n).toNonemptyCompacts) atTop (𝓝 K) :=
      tendsto_union_net K hEK hEcov hFK
    have hgUtend : Tendsto (fun n ↦ g (U n).toNonemptyCompacts) atTop (𝓝 (g K)) :=
      hg.tendsto.comp hUtend
    refine ge_of_tendsto' hgUtend fun n ↦ ?_
    rw [hfg (U n)]
    exact finiteMagAt_mono_of_isPosDefAt hpd Finset.subset_union_left
  have hfin : HasFiniteMagAt (K : Set M) t :=
    (hasFiniteMagAt_iff (K : Set M) t).mpr ⟨g K, hbound⟩
  have hle : compactMagAt (K : Set M) t ≤ g K := compactMagAt_le_of_forall hbound
  have hge : g K ≤ compactMagAt (K : Set M) t := by
    have hEtend : Tendsto (fun n ↦ (E n).toNonemptyCompacts) atTop (𝓝 K) := by
      refine (tendsto_union_net K hEK hEcov (F := (∅ : Finset M)) (by simp)).congr fun n ↦ ?_
      apply congrArg NonemptyFinset.toNonemptyCompacts
      exact Subtype.ext (Finset.empty_union (E n).1)
    refine le_of_tendsto' (hg.tendsto.comp hEtend) fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hfg (E n)]
    exact finiteMagAt_le_compactMagAt hfin (hEK n)
  exact ⟨hfin, le_antisymm hge hle⟩

/-- Meckes' continuous-extension coincidence theorem at unit scale: on a positive definite metric
space `M`, if `g : TopologicalSpace.NonemptyCompacts M → ℝ` agrees with `Metric.finiteMag` on
nonempty finite subsets and is continuous at `K`, then `HasFiniteMag (K : Set M)` and
`g K = Metric.compactMag (K : Set M)`. -/
theorem hasFiniteMag_and_eq_compactMag_of_continuousAt {M : Type*} [MetricSpace M]
    (hpd : IsPosDef M) (K : TopologicalSpace.NonemptyCompacts M)
    {g : TopologicalSpace.NonemptyCompacts M → ℝ} (hg : ContinuousAt g K)
    (hfg : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMag F.1) :
    HasFiniteMag (K : Set M) ∧ g K = compactMag (K : Set M) :=
  hasFiniteMagAt_and_eq_compactMagAt_of_continuousAt hpd K hg hfg

/-- Global Meckes continuous-extension coincidence theorem at scale `t`: a continuous extension of
`Metric.finiteMagAt · t` from nonempty finite subsets to `TopologicalSpace.NonemptyCompacts M`
certifies `Metric.HasFiniteMagAt` and agrees with `Metric.compactMagAt · t` everywhere. -/
theorem forall_hasFiniteMagAt_and_eq_compactMagAt_of_continuous {M : Type*} [MetricSpace M]
    {t : ℝ} (hpd : IsPosDefAt M t) {g : TopologicalSpace.NonemptyCompacts M → ℝ}
    (hg : Continuous g)
    (hfg : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMagAt F.1 t)
    (K : TopologicalSpace.NonemptyCompacts M) :
    HasFiniteMagAt (K : Set M) t ∧ g K = compactMagAt (K : Set M) t :=
  hasFiniteMagAt_and_eq_compactMagAt_of_continuousAt hpd K hg.continuousAt hfg

/-- Global Meckes continuous-extension coincidence theorem at unit scale: a continuous extension of
`Metric.finiteMag` from nonempty finite subsets to `TopologicalSpace.NonemptyCompacts M` certifies
`Metric.HasFiniteMag` and agrees with `Metric.compactMag` everywhere. -/
theorem forall_hasFiniteMag_and_eq_compactMag_of_continuous {M : Type*} [MetricSpace M]
    (hpd : IsPosDef M) {g : TopologicalSpace.NonemptyCompacts M → ℝ} (hg : Continuous g)
    (hfg : ∀ F : NonemptyFinset M, g F.toNonemptyCompacts = finiteMag F.1)
    (K : TopologicalSpace.NonemptyCompacts M) :
    HasFiniteMag (K : Set M) ∧ g K = compactMag (K : Set M) :=
  hasFiniteMag_and_eq_compactMag_of_continuousAt hpd K hg.continuousAt hfg

end MeckesExtension

/-! ### Concrete finite, infinite-compact, and infinite-magnitude witnesses -/

section Witnesses

/-- Finite positive witness: `{0, 1, 2} ⊆ ℝ` has compact magnitude
`1 + 2 * Real.tanh (1 / 2)`. -/
theorem compactMag_zero_one_two :
    compactMag (({0, 1, 2} : Finset ℝ) : Set ℝ) = 1 + 2 * Real.tanh (1 / 2) := by
  rw [(compactMag_finset isPosDef_real ({0, 1, 2} : Finset ℝ)).2, finiteMag_zero_one_two]

private lemma sum_adjacent_sub_fin {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) =
      a ⟨m, Nat.lt_succ_self m⟩ - a ⟨0, Nat.succ_pos m⟩ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun j : Fin (k + 1) ↦ a ⟨j.1, by omega⟩)
    dsimp only at hstep
    have heq : ∑ i : Fin k, (a ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩ -
          a ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩) =
        ∑ i : Fin k, (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_castSucc]
    rw [heq, hstep]
    simp only [Fin.val_last]
    ring

private lemma finiteMagAt_subset_Icc_zero_one_le {F : Finset ℝ}
    (hF : (F : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    finiteMagAt F t ≤ 1 + t / 2 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [finiteMagAt_empty]; linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hFne.card_pos.ne'
    let a : Fin (m + 1) → ℝ := F.orderEmbOfFin hm
    have ha : StrictMono a := (F.orderEmbOfFin hm).strictMono
    have himg : Finset.image a Finset.univ = F := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem F hm i, fun hx ↦ ?_⟩
      have hmem : x ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact hmem
    have hform : finiteMagAt F t = 1 + ∑ i : Fin m,
        Real.tanh (t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
      rw [← himg, finiteMagAt_image_strictMono_real (Nat.succ_pos m) ha t]
      rfl
    have hle_tanh : ∑ i : Fin m,
          Real.tanh (t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) ≤
        ∑ i : Fin m, t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Real.tanh_le_self ?_
      have hdiff : 0 ≤ a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩ :=
        sub_nonneg.mpr (ha (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))).le
      positivity
    have htele : ∑ i : Fin m, t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2 =
        t * (a ⟨m, Nat.lt_succ_self m⟩ - a ⟨0, Nat.succ_pos m⟩) / 2 := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      rw [sum_adjacent_sub_fin a]
    have h0 : 0 ≤ a ⟨0, Nat.succ_pos m⟩ :=
      (hF (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem F hm ⟨0, Nat.succ_pos m⟩))).1
    have h1 : a ⟨m, Nat.lt_succ_self m⟩ ≤ 1 :=
      (hF (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem F hm ⟨m, Nat.lt_succ_self m⟩))).2
    have hmul_le :
        t * (a ⟨m, Nat.lt_succ_self m⟩ - a ⟨0, Nat.succ_pos m⟩) / 2 ≤ t / 2 := by
      have := mul_le_mul_of_nonneg_left (show a ⟨m, Nat.lt_succ_self m⟩ -
        a ⟨0, Nat.succ_pos m⟩ ≤ 1 by linarith) ht
      linarith
    linarith [hform, hle_tanh, htele, hmul_le]

/-- Infinite-compact positive witness: `[0, 1] ⊆ ℝ` has finite magnitude at every scale
`t ≥ 0`. -/
theorem hasFiniteMagAt_Icc_zero_one {t : ℝ} (ht : 0 ≤ t) :
    HasFiniteMagAt (Set.Icc (0 : ℝ) 1) t :=
  (hasFiniteMagAt_iff (Set.Icc (0 : ℝ) 1) t).mpr
    ⟨1 + t / 2, fun _ hF ↦ finiteMagAt_subset_Icc_zero_one_le hF ht⟩

/-- Upper bound `compactMagAt [0, 1] t ≤ 1 + t / 2` for every `t ≥ 0`. -/
theorem compactMagAt_Icc_zero_one_le {t : ℝ} (ht : 0 ≤ t) :
    compactMagAt (Set.Icc (0 : ℝ) 1) t ≤ 1 + t / 2 :=
  compactMagAt_le_of_forall fun _ hF ↦ finiteMagAt_subset_Icc_zero_one_le hF ht

/-- Infinite-compact positive witness: the unit interval `[0, 1] ⊆ ℝ` has the one-point
property. -/
theorem hasOnePointProperty_Icc_zero_one : HasOnePointProperty (Set.Icc (0 : ℝ) 1) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasFiniteMagAt (Set.Icc (0 : ℝ) 1) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hasFiniteMagAt_Icc_zero_one (Set.mem_Ioi.mp ht).le
  refine ⟨hne, hfin, ?_⟩
  have hupper : Tendsto (fun t : ℝ ↦ 1 + t / 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 + t / 2) :=
      continuous_const.add (continuous_id.div_const 2)
    simpa only [zero_div, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hfin] with t ht
    exact one_le_compactMagAt hne ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact compactMagAt_Icc_zero_one_le (Set.mem_Ioi.mp ht).le

/-- Negative witness: the whole real line `Set.univ : Set ℝ` does not have finite magnitude. -/
theorem not_hasFiniteMag_univ_real : ¬ HasFiniteMag (Set.univ : Set ℝ) := by
  intro hfin
  obtain ⟨C, hC⟩ := (hasFiniteMagAt_iff (Set.univ : Set ℝ) 1).mp hfin
  have htanh : 0 < Real.tanh (1 / 2) := by
    rw [Real.tanh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.tanh (1 / 2))
  let a : Fin (n + 1) → ℝ := fun i ↦ (i : ℝ)
  have ha : StrictMono a := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hmag : finiteMag (Finset.image a Finset.univ) = 1 + (n : ℝ) * Real.tanh (1 / 2) := by
    have hform : finiteMag (Finset.image a Finset.univ) =
        1 + ∑ i : Fin n, Real.tanh ((a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
      rw [finiteMag_image_strictMono_real (Nat.succ_pos n) ha]; rfl
    rw [hform]
    have hterm : ∀ i : Fin n,
        Real.tanh ((a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) =
          Real.tanh (1 / 2) := by
      intro i; dsimp [a]; push_cast; ring_nf
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : finiteMag (Finset.image a Finset.univ) ≤ C :=
    hC (Finset.image a Finset.univ) (Set.subset_univ _)
  have hgt : C < (n : ℝ) * Real.tanh (1 / 2) := (div_lt_iff₀ htanh).mp hn
  linarith

/-- Infinite-magnitude witness: `compactMagnitude (Set.univ : Set ℝ) = ⊤`. -/
theorem compactMagnitude_univ_real : compactMagnitude (Set.univ : Set ℝ) = ⊤ := by
  by_contra hne
  exact not_hasFiniteMag_univ_real
    ((hasFiniteMag_iff_compactMagnitude_lt_top _).mpr (lt_top_iff_ne_top.mpr hne))

end Witnesses

end Metric
