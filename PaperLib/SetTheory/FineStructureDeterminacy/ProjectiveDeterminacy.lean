/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames
public import PaperLib.SetTheory.FineStructureDeterminacy.Wadge
import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
import PaperLib.SetTheory.FineStructureDeterminacy.AnalyticDeterminacy
import PaperLib.SetTheory.FineStructureDeterminacy.SharpDeterminacy

/-!
# Borel, Analytic, and Projective Determinacy

Determinacy theorems on Baire space $\mathbb{N}^\omega$ and their descriptive-set-theoretic
consequences, formalized under standard Lean axioms:

1. **Closed $\boldsymbol{\Sigma}^1_1$ determinacy and projective closure**:
   `PaperLib.Descriptive.isDetermined_isProjectiveSigma_one_of_isClosed` and projective closure of
   `lipschitzPayoff` (`PaperLib.Descriptive.IsProjectiveSet.lipschitzPayoff`).
2. **Borel determinacy and corollaries**: `PaperLib.Descriptive.martin_borel_determinacy`
   (Martin 1975), $\boldsymbol{\Delta}^1_1$ determinacy, Borel pointclass determinacy, existence of
   a non-Borel subset of Baire space, the Alexandrov–Hausdorff Borel perfect-set dichotomy, Borel
   Lipschitz and Wadge semi-linearity, and Martin–Monk well-foundedness on Borel sets.
3. **Analytic and coanalytic determinacy**: `PaperLib.Descriptive.martin_analytic_determinacy`
   (Martin 1970; Harrington 1978) and `PaperLib.Descriptive.martin_coanalytic_determinacy` from real
   sharps or a measurable cardinal, level-1 $\boldsymbol{\Sigma}^1_1$ and $\boldsymbol{\Pi}^1_1$
   determinacy specializations, and analytic and coanalytic perfect-set dichotomies.
4. **Conditional projective Wadge semi-linearity**: Lipschitz and Wadge semi-linearity for
   projective sets under `ProjectiveDeterminacy`.

## Main results

* `PaperLib.Descriptive.isDetermined_isProjectiveSigma_one_of_isClosed`,
  `PaperLib.Descriptive.IsProjectiveSet.lipschitzPayoff`.
* `PaperLib.Descriptive.martin_borel_determinacy`,
  `PaperLib.Descriptive.isDetermined_of_isProjectiveDelta_one`,
  `PaperLib.Descriptive.pointclassDeterminacy_measurableSet`,
  `PaperLib.Descriptive.exists_not_measurableSet_baire`,
  `PaperLib.Descriptive.countable_or_exists_cantor_isEmbedding_of_measurableSet`,
  `PaperLib.Descriptive.lipschitzReducible_or_compl_of_measurableSet`,
  `PaperLib.Descriptive.wadgeReducible_or_compl_of_measurableSet`,
  `PaperLib.Descriptive.wellFoundedOn_lipschitzStrictLT_measurableSet`.
* `PaperLib.Descriptive.martin_analytic_determinacy`,
  `PaperLib.Descriptive.martin_coanalytic_determinacy`,
  `PaperLib.Descriptive.isDetermined_isProjectiveSigma_one_of_isMeasurable`,
  `PaperLib.Descriptive.isDetermined_isProjectivePi_one_of_isMeasurable`,
  `PaperLib.Descriptive.isDetermined_isProjectiveSigma_one_of_forall_hasRealSharp`,
  `PaperLib.Descriptive.isDetermined_isProjectivePi_one_of_forall_hasRealSharp`,
  `PaperLib.Descriptive.countable_or_exists_cantor_isEmbedding_of_isProjectiveSigma_one`,
  `PaperLib.Descriptive.countable_or_exists_cantor_isEmbedding_of_isProjectivePi_one`.
* `PaperLib.Descriptive.ProjectiveDeterminacy.lipschitzReducible_or_compl`,
  `PaperLib.Descriptive.ProjectiveDeterminacy.wadgeReducible_or_compl`.

## References

* D. A. Martin, *Measurable cardinals and analytic games* (1970), Fundamenta Mathematicae 66(3),
  287–291, DOI 10.4064/fm-66-3-287-291.
* D. A. Martin, *Borel Determinacy* (1975), Annals of Mathematics 102(2), 363–371,
  DOI 10.2307/1971035.
* L. Harrington, *Analytic determinacy and 0#* (1978), Journal of Symbolic Logic 43(4), 685–693,
  DOI 10.2307/2273508.
* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Springer-Verlag, New York,
  Sections 20–21, DOI 10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
-/

public section

namespace PaperLib.Descriptive

open _root_.Descriptive
open Cardinal MeasureTheory Set TopologicalSpace Topology
open scoped Cardinal

/-! ### Closed $\boldsymbol{\Sigma}^1_1$ determinacy and projective closure -/

section ProjectiveClosure

/-- Every closed subset of Baire space `ℕ → ℕ` belongs to $\boldsymbol{\Sigma}^1_1$ and is
determined without large-cardinal assumptions. -/
theorem isDetermined_isProjectiveSigma_one_of_isClosed {A : Set (ℕ → ℕ)} (hA : IsClosed A) :
    IsProjectiveSigma 1 A ∧ IsDetermined A :=
  ⟨hA.isProjectiveSigma_one, hA.isDetermined⟩

/-- Projective subsets of Baire space `ℕ → ℕ` are closed under `lipschitzPayoff`. -/
theorem IsProjectiveSet.lipschitzPayoff {X Y : Set (ℕ → ℕ)}
    (hX : IsProjectiveSet X) (hY : IsProjectiveSet Y) :
    IsProjectiveSet (_root_.Descriptive.lipschitzPayoff X Y) := by
  obtain ⟨m, hm, hXm⟩ := hX
  obtain ⟨k, hk, hYk⟩ := hY
  let r : ℕ := max m k + 1
  have hr : 1 ≤ r := Nat.le_add_left 1 _
  have hXr : IsProjectiveDelta r X :=
    (hXm.mono (le_max_left m k)).isProjectiveDelta_succ (hm.trans (le_max_left m k))
  have hYr : IsProjectiveDelta r Y :=
    (hYk.mono (le_max_right m k)).isProjectiveDelta_succ (hk.trans (le_max_right m k))
  have hXe : IsProjectiveDelta r (evenSubseq ⁻¹' X) := hXr.preimage continuous_evenSubseq
  have hYo : IsProjectiveDelta r (oddSubseq ⁻¹' Y) := hYr.preimage continuous_oddSubseq
  have hsymm : _root_.Descriptive.lipschitzPayoff X Y =
      ((evenSubseq ⁻¹' X) ∩ (oddSubseq ⁻¹' Y)ᶜ) ∪
        ((oddSubseq ⁻¹' Y) ∩ (evenSubseq ⁻¹' X)ᶜ) := by
    rw [lipschitzPayoff_eq_symmDiff]
    ext z
    simp [Set.mem_symmDiff]
  rw [hsymm]
  exact ((hXe.inter hYo.compl).union (hYo.inter hXe.compl)).isProjectiveSet hr

end ProjectiveClosure

/-! ### Borel determinacy and descriptive consequences -/

section BorelDeterminacy

/-- **Martin's Borel Determinacy Theorem** (Martin 1975, *Ann. of Math.* 102(2), 363–371):
every Borel measurable subset of Baire space `ℕ → ℕ` is determined in $\mathrm{ZFC}$. -/
theorem martin_borel_determinacy {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) :
    IsDetermined A :=
  borel_determinacy hA

private lemma measurableSet_lipschitzPayoff {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet (lipschitzPayoff X Y) := by
  rw [lipschitzPayoff_eq_symmDiff]
  exact (hX.preimage continuous_evenSubseq.measurable).symmDiff
    (hY.preimage continuous_oddSubseq.measurable)

/-- Every $\boldsymbol{\Delta}^1_1$ subset of Baire space `ℕ → ℕ` is determined in $\mathrm{ZFC}$,
combining Suslin's theorem with Martin's Borel Determinacy Theorem. -/
theorem isDetermined_of_isProjectiveDelta_one {A : Set (ℕ → ℕ)} (hA : IsProjectiveDelta 1 A) :
    IsDetermined A :=
  martin_borel_determinacy (measurableSet_iff_isProjectiveDelta_one.mpr hA)

/-- Pointclass formulation of Martin's Borel Determinacy Theorem on Baire space `ℕ → ℕ`. -/
theorem pointclassDeterminacy_measurableSet :
    PointclassDeterminacy (MeasurableSet : Set (ℕ → ℕ) → Prop) :=
  fun _ hA ↦ martin_borel_determinacy hA

/-- Baire space `ℕ → ℕ` contains a non-Borel subset, deduced from Gale–Stewart's undetermined set
and Martin's Borel Determinacy Theorem. -/
theorem exists_not_measurableSet_baire : ∃ A : Set (ℕ → ℕ), ¬ MeasurableSet A :=
  let ⟨A, hA⟩ := exists_not_isDetermined_nat
  ⟨A, fun hmeas ↦ hA (martin_borel_determinacy hmeas)⟩

/-- **Alexandrov–Hausdorff Borel Perfect-Set Dichotomy**: every Borel subset `A ⊆ (ℕ → ℕ)` is
either countable (`#A ≤ ℵ₀`) or embeds Cantor space `2^ω ↪ A` (`#A = 𝔠`). -/
theorem countable_or_exists_cantor_isEmbedding_of_measurableSet
    {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨
      ∃ F : (ℕ → Bool) → (ℕ → ℕ),
        Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy
    (Γ := {B : Set (ℕ → ℕ) | MeasurableSet B})
    (fun hg hB ↦ hB.preimage hg.measurable)
    (fun hC hB ↦ hC.measurableSet.inter hB)
    (fun _ hB ↦ martin_borel_determinacy hB) hA

/-- **Wadge's Semi-Linear Ordering Lemma for Borel sets (Lipschitz form)**: any two Borel subsets
`X, Y ⊆ (ℕ → ℕ)` satisfy `LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ`. -/
theorem lipschitzReducible_or_compl_of_measurableSet {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  (martin_borel_determinacy (measurableSet_lipschitzPayoff hX hY)).lipschitzReducible_or_compl

/-- **Wadge's Semi-Linear Ordering Lemma for Borel sets (Wadge form)**: any two Borel subsets
`X, Y ⊆ (ℕ → ℕ)` satisfy `WadgeReducible X Y ∨ WadgeReducible Y Xᶜ`. -/
theorem wadgeReducible_or_compl_of_measurableSet {X Y : Set (ℕ → ℕ)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    WadgeReducible X Y ∨ WadgeReducible Y Xᶜ :=
  (martin_borel_determinacy (measurableSet_lipschitzPayoff hX hY)).wadgeReducible_or_compl

/-- **Martin–Monk Well-Foundedness for Borel sets**: strict Lipschitz reduction `<_L` is
well-founded on the collection of all Borel subsets of Baire space `ℕ → ℕ`. -/
theorem wellFoundedOn_lipschitzStrictLT_measurableSet :
    {U : Set (ℕ → ℕ) | MeasurableSet U}.WellFoundedOn LipschitzStrictLT :=
  wellFoundedOn_lipschitzStrictLT
    (fun _ hU _ hV ↦
      ⟨martin_borel_determinacy (measurableSet_lipschitzPayoff hU hV),
       martin_borel_determinacy (measurableSet_lipschitzPayoff hU.compl hV)⟩)
    (fun _ hU _ hΦ ↦ (hU.preimage hΦ.measurable).baireMeasurableSet)

end BorelDeterminacy

/-! ### Analytic and coanalytic determinacy -/

section AnalyticDeterminacy

/-- **Martin's Analytic Determinacy Theorem** (Martin 1970, *Fund. Math.* 66, 287–291;
Harrington 1978): if $x^\#$ exists for every Baire real `x : ℕ → ℕ` or there exists a measurable
cardinal, then every $\boldsymbol{\Sigma}^1_1$ subset of Baire space `ℕ → ℕ` is determined. -/
theorem martin_analytic_determinacy.{u}
    (h : (∀ x : ℕ → ℕ, HasRealSharp.{u} x) ∨ ∃ κ : Cardinal.{u}, κ.IsMeasurable)
    {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    IsDetermined A := by
  rcases h with hsharp | ⟨κ, hκ⟩
  · exact isDetermined_isProjectiveSigma_one_of_forall_hasRealSharp_core.{u} hsharp hA
  · exact isDetermined_isProjectiveSigma_one_of_isMeasurable_core.{u} hκ hA

/-- **Coanalytic Determinacy**: if $x^\#$ exists for every Baire real `x : ℕ → ℕ` or there exists
a measurable cardinal, then every $\boldsymbol{\Pi}^1_1$ subset of Baire space is determined. -/
theorem martin_coanalytic_determinacy.{u}
    (h : (∀ x : ℕ → ℕ, HasRealSharp.{u} x) ∨ ∃ κ : Cardinal.{u}, κ.IsMeasurable)
    {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) :
    IsDetermined A :=
  (forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma 1).mpr
    (fun _ hB ↦ martin_analytic_determinacy.{u} h hB) A hA

/-- Every $\boldsymbol{\Sigma}^1_1$ subset of Baire space is determined given a measurable
cardinal. -/
theorem isDetermined_isProjectiveSigma_one_of_isMeasurable.{u}
    {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    IsDetermined A :=
  martin_analytic_determinacy.{u} (Or.inr ⟨κ, hκ⟩) hA

/-- Every $\boldsymbol{\Pi}^1_1$ subset of Baire space is determined given a measurable
cardinal. -/
theorem isDetermined_isProjectivePi_one_of_isMeasurable.{u}
    {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) :
    IsDetermined A :=
  martin_coanalytic_determinacy.{u} (Or.inr ⟨κ, hκ⟩) hA

/-- Every $\boldsymbol{\Sigma}^1_1$ subset of Baire space is determined when $\forall x, x^\#$. -/
theorem isDetermined_isProjectiveSigma_one_of_forall_hasRealSharp.{u}
    (h : ∀ x : ℕ → ℕ, HasRealSharp.{u} x) {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    IsDetermined A :=
  martin_analytic_determinacy.{u} (Or.inl h) hA

/-- Every $\boldsymbol{\Pi}^1_1$ subset of Baire space is determined when $\forall x, x^\#$. -/
theorem isDetermined_isProjectivePi_one_of_forall_hasRealSharp.{u}
    (h : ∀ x : ℕ → ℕ, HasRealSharp.{u} x) {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) :
    IsDetermined A :=
  martin_coanalytic_determinacy.{u} (Or.inl h) hA

/-- Perfect-set dichotomy for $\boldsymbol{\Sigma}^1_1$ subsets of Baire space under
$\forall x, x^\#$ or a measurable cardinal. -/
theorem countable_or_exists_cantor_isEmbedding_of_isProjectiveSigma_one.{u}
    (h : (∀ x : ℕ → ℕ, HasRealSharp.{u} x) ∨ ∃ κ : Cardinal.{u}, κ.IsMeasurable)
    {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma 1 A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨
      ∃ F : (ℕ → Bool) → (ℕ → ℕ),
        Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_isProjectiveSigma_determinacy
    (fun _ hB ↦ martin_analytic_determinacy.{u} h hB) hA

/-- Perfect-set dichotomy for $\boldsymbol{\Pi}^1_1$ subsets of Baire space under
$\forall x, x^\#$ or a measurable cardinal. -/
theorem countable_or_exists_cantor_isEmbedding_of_isProjectivePi_one.{u}
    (h : (∀ x : ℕ → ℕ, HasRealSharp.{u} x) ∨ ∃ κ : Cardinal.{u}, κ.IsMeasurable)
    {A : Set (ℕ → ℕ)} (hA : IsProjectivePi 1 A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨
      ∃ F : (ℕ → Bool) → (ℕ → ℕ),
        Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_isProjectivePi_determinacy
    (fun _ hB ↦ martin_coanalytic_determinacy.{u} h hB) hA

end AnalyticDeterminacy

/-! ### Conditional projective Wadge semi-linearity -/

section ProjectiveWadge

/-- Conditional Wadge semi-linearity (Lipschitz form) for projective subsets of Baire space
`ℕ → ℕ` assuming `ProjectiveDeterminacy`. -/
theorem ProjectiveDeterminacy.lipschitzReducible_or_compl (hPD : ProjectiveDeterminacy)
    {X Y : Set (ℕ → ℕ)} (hX : IsProjectiveSet X) (hY : IsProjectiveSet Y) :
    LipschitzReducible X Y ∨ LipschitzReducible Y Xᶜ :=
  (hPD.isDetermined_of_isProjectiveSet
    (IsProjectiveSet.lipschitzPayoff hX hY)).lipschitzReducible_or_compl

/-- Conditional Wadge semi-linearity (Wadge form) for projective subsets of Baire space
`ℕ → ℕ` assuming `ProjectiveDeterminacy`. -/
theorem ProjectiveDeterminacy.wadgeReducible_or_compl (hPD : ProjectiveDeterminacy)
    {X Y : Set (ℕ → ℕ)} (hX : IsProjectiveSet X) (hY : IsProjectiveSet Y) :
    WadgeReducible X Y ∨ WadgeReducible Y Xᶜ :=
  (hPD.isDetermined_of_isProjectiveSet
    (IsProjectiveSet.lipschitzPayoff hX hY)).wadgeReducible_or_compl

end ProjectiveWadge

end PaperLib.Descriptive
