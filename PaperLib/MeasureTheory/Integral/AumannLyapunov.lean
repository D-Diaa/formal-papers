module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Integral.Aumann
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Almost-Everywhere Aumann Integrals, Lyapunov Partitioning, and Richter–Aumann Convexification

Extends `PaperLib.MeasureTheory.Integral.Aumann` with almost-everywhere integrable selections,
Lindenstrauss's functional-analytic proof of Lyapunov's simplex-partition theorem on finite
atomless measure spaces, and Richter–Aumann convexity and convex-hull invariance in Lean with
standard axioms.

## Main declarations

- Almost-everywhere integrable selections and Aumann integral:
  `MeasureTheory.IsAEIntegrableSelection`, `MeasureTheory.isAEIntegrableSelection_def`,
  `MeasureTheory.isAEIntegrableSelection_iff`, `MeasureTheory.aeAumannIntegral`,
  `MeasureTheory.aeAumannIntegral_def`, `MeasureTheory.mem_aeAumannIntegral_iff`,
  `MeasureTheory.aeAumannIntegral_mono_ae`, `MeasureTheory.aeAumannIntegral_mono`,
  `MeasureTheory.aeAumannIntegral_congr_ae`,
  `MeasureTheory.aumannIntegral_subset_aeAumannIntegral`,
  `MeasureTheory.convex_aeAumannIntegral`,
  `MeasureTheory.aeAumannIntegral_eq_aumannIntegral_of_nonempty`.
- Lindenstrauss's Lyapunov partitioning theorem and Richter–Aumann convexification:
  `MeasureTheory.IsAtomless.exists_measurableSet_setIntegral_eq`,
  `MeasureTheory.IsAtomless.exists_partition_setIntegral_eq`,
  `MeasureTheory.IsAtomless.convex_aeAumannIntegral`,
  `MeasureTheory.IsAtomless.convex_aumannIntegral`,
  `MeasureTheory.IsAtomless.aeAumannIntegral_convexHull_eq`,
  `MeasureTheory.IsAtomless.aumannIntegral_convexHull_eq`.
-/

@[expose] public section

namespace MeasureTheory

open Filter Function Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Part 1: Almost-everywhere integrable selections and Aumann integrals -/

section AESelections

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- A $\mu$-almost-everywhere integrable selection of a set-valued map $F : \Omega \to
\mathcal{P}(E)$ is a $\mu$-Bochner integrable function $f : \Omega \to E$ satisfying
$f(\omega) \in F(\omega)$ for $\mu$-almost every $\omega \in \Omega$. -/
def IsAEIntegrableSelection (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) : Prop :=
  Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω

lemma isAEIntegrableSelection_def (μ : Measure Ω) (F : Ω → Set E) (f : Ω → E) :
    IsAEIntegrableSelection μ F f = (Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω) := rfl

@[simp, grind =]
lemma isAEIntegrableSelection_iff {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E} :
    IsAEIntegrableSelection μ F f ↔ Integrable f μ ∧ ∀ᵐ ω ∂μ, f ω ∈ F ω := Iff.rfl

/-- Every $\mu$-almost-everywhere integrable selection is Bochner integrable. -/
lemma IsAEIntegrableSelection.integrable {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) : Integrable f μ := hf.1

/-- Every $\mu$-almost-everywhere integrable selection belongs to $F(\omega)$ $\mu$-almost
everywhere. -/
lemma IsAEIntegrableSelection.ae_mem {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) : ∀ᵐ ω ∂μ, f ω ∈ F ω := hf.2

/-- Almost-everywhere fiber inclusion preserves $\mu$-almost-everywhere integrable selections. -/
lemma IsAEIntegrableSelection.mono_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F₁ f) (hsub : ∀ᵐ ω ∂μ, F₁ ω ⊆ F₂ ω) :
    IsAEIntegrableSelection μ F₂ f :=
  ⟨hf.1, hf.2.and hsub |>.mono fun _ ⟨h₁, h₂⟩ ↦ h₂ h₁⟩

/-- Pointwise fiber inclusion preserves $\mu$-almost-everywhere integrable selections. -/
lemma IsAEIntegrableSelection.mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E} {f : Ω → E}
    (hf : IsAEIntegrableSelection μ F₁ f) (hsub : ∀ ω, F₁ ω ⊆ F₂ ω) :
    IsAEIntegrableSelection μ F₂ f :=
  hf.mono_ae (.of_forall hsub)

/-- Almost-everywhere equality of functions preserves `IsAEIntegrableSelection`. -/
lemma IsAEIntegrableSelection.congr {μ : Measure Ω} {F : Ω → Set E} {f g : Ω → E}
    (hf : IsAEIntegrableSelection μ F f) (hfg : f =ᵐ[μ] g) :
    IsAEIntegrableSelection μ F g :=
  ⟨hf.1.congr hfg, hf.2.and hfg |>.mono fun _ ⟨hmem, heq⟩ ↦ heq ▸ hmem⟩

/-- Every everywhere integrable selection is a $\mu$-almost-everywhere integrable selection. -/
lemma IsIntegrableSelection.isAEIntegrableSelection {μ : Measure Ω} {F : Ω → Set E} {f : Ω → E}
    (hf : IsIntegrableSelection μ F f) : IsAEIntegrableSelection μ F f := by
  rcases isIntegrableSelection_iff.mp hf with ⟨hint, hmem⟩
  exact ⟨hint, .of_forall hmem⟩

end AESelections

section AEAumannIntegral

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **almost-everywhere Aumann integral** $\int_\Omega^{\mathrm{ae}} F\,d\mu$ of a set-valued
map $F : \Omega \to \mathcal{P}(E)$, defined as the set of Bochner integrals of all
$\mu$-almost-everywhere integrable selections of $F$. -/
def aeAumannIntegral (μ : Measure Ω) (F : Ω → Set E) : Set E :=
  {y | ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y}

lemma aeAumannIntegral_def (μ : Measure Ω) (F : Ω → Set E) :
    aeAumannIntegral μ F = {y | ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y} := rfl

@[simp, grind =]
lemma mem_aeAumannIntegral_iff {μ : Measure Ω} {F : Ω → Set E} {y : E} :
    y ∈ aeAumannIntegral μ F ↔ ∃ f, IsAEIntegrableSelection μ F f ∧ (∫ ω, f ω ∂μ) = y := Iff.rfl

/-- Almost-everywhere fiber inclusion implies inclusion of almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_mono_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ᵐ ω ∂μ, F₁ ω ⊆ F₂ ω) :
    aeAumannIntegral μ F₁ ⊆ aeAumannIntegral μ F₂ := by
  rintro y ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono_ae h, rfl⟩

/-- Pointwise fiber inclusion implies inclusion of almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_mono {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ ω, F₁ ω ⊆ F₂ ω) :
    aeAumannIntegral μ F₁ ⊆ aeAumannIntegral μ F₂ :=
  aeAumannIntegral_mono_ae (.of_forall h)

/-- Almost-everywhere equal set-valued maps have identical almost-everywhere Aumann integrals. -/
theorem aeAumannIntegral_congr_ae {μ : Measure Ω} {F₁ F₂ : Ω → Set E}
    (h : ∀ᵐ ω ∂μ, F₁ ω = F₂ ω) :
    aeAumannIntegral μ F₁ = aeAumannIntegral μ F₂ :=
  Subset.antisymm
    (aeAumannIntegral_mono_ae (h.mono fun _ heq ↦ heq.subset))
    (aeAumannIntegral_mono_ae (h.mono fun _ heq ↦ heq.symm.subset))

/-- The everywhere Aumann integral is always contained in the almost-everywhere Aumann integral. -/
theorem aumannIntegral_subset_aeAumannIntegral {μ : Measure Ω} {F : Ω → Set E} :
    aumannIntegral μ F ⊆ aeAumannIntegral μ F := by
  intro y hy
  rcases mem_aumannIntegral_iff.mp hy with ⟨f, hf, rfl⟩
  exact ⟨f, hf.isAEIntegrableSelection, rfl⟩

/-- If $F(\omega)$ is convex for $\mu$-almost every $\omega$, then $\int_\Omega^{\mathrm{ae}}
F\,d\mu$ is convex. -/
theorem convex_aeAumannIntegral {μ : Measure Ω} {F : Ω → Set E}
    (hF : ∀ᵐ ω ∂μ, Convex ℝ (F ω)) :
    Convex ℝ (aeAumannIntegral μ F) := by
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  have ha₁ : Integrable (fun ω ↦ a • f₁ ω) μ := hf₁.smul a
  have hb₂ : Integrable (fun ω ↦ b • f₂ ω) μ := hf₂.smul b
  refine ⟨fun ω ↦ a • f₁ ω + b • f₂ ω, ⟨ha₁.add hb₂, ?_⟩, ?_⟩
  · filter_upwards [hF, hmem₁, hmem₂] with ω hconv h₁ h₂
    exact hconv h₁ h₂ ha hb hab
  · rw [integral_add ha₁ hb₂, integral_smul, integral_smul]

/-- When every fiber $F(\omega)$ is nonempty, modifying any almost-everywhere integrable selection
on the $\mu$-null set where it leaves $F$ yields exact equality
$\int_\Omega^{\mathrm{ae}} F\,d\mu = \int_\Omega F\,d\mu$. -/
theorem aeAumannIntegral_eq_aumannIntegral_of_nonempty {μ : Measure Ω} {F : Ω → Set E}
    (hF : ∀ ω, (F ω).Nonempty) :
    aeAumannIntegral μ F = aumannIntegral μ F := by
  classical
  refine Subset.antisymm ?_ aumannIntegral_subset_aeAumannIntegral
  rintro y ⟨f, ⟨hf, hmem⟩, rfl⟩
  let f' : Ω → E := fun ω ↦ if f ω ∈ F ω then f ω else (hF ω).some
  have hfg : f =ᵐ[μ] f' := hmem.mono fun ω hω ↦ (ite_eq_left_iff.mpr fun hc ↦ absurd hω hc).symm
  rw [mem_aumannIntegral_iff]
  refine ⟨f', isIntegrableSelection_iff.mpr ⟨hf.congr hfg, fun ω ↦ ?_⟩,
    integral_congr_ae hfg.symm⟩
  dsimp only [f']
  split_ifs with hω
  · exact hω
  · exact (hF ω).some_mem

end AEAumannIntegral

/-! ### Part 2: Lindenstrauss's Lyapunov partitioning theorem and Richter–Aumann convexity -/

section LyapunovAndRichterAumann

private lemma integrable_pi_of_forall {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : Ω → ι → E}
    (hg : ∀ i, Integrable (fun ω ↦ g ω i) μ) :
    Integrable g μ := by
  classical
  have h_eq : g = fun ω ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i (g ω i) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).integrable_comp (hg i)

private lemma exists_disjoint_subsets_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsAtomless μ] {D : Set Ω} (hD : MeasurableSet D) (hpos : 0 < μ D) (hfin : μ D < ∞) :
    ∀ n : ℕ, ∃ B : Fin n → Set Ω,
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ D) ∧
        Pairwise (Disjoint on B) ∧ ∀ j, 0 < μ (B j)
  | 0 => ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, Subsingleton.pairwise,
      fun j ↦ j.elim0⟩
  | 1 => ⟨fun _ ↦ D, fun _ ↦ hD, fun _ ↦ Subset.rfl, Subsingleton.pairwise, fun _ ↦ hpos⟩
  | m + 2 => by
      obtain ⟨B₀, hB₀_meas, hB₀_sub, hB₀_pos, hB₀_lt⟩ := IsAtomless.exists_lt_lt hD hpos
      have hrem_pos : 0 < μ (D \ B₀) := by
        rw [measure_sdiff hB₀_sub hB₀_meas.nullMeasurableSet (hB₀_lt.trans hfin).ne]
        exact tsub_pos_of_lt hB₀_lt
      have hrem_fin : μ (D \ B₀) < ∞ := (measure_mono sdiff_subset).trans_lt hfin
      obtain ⟨B', hB'_meas, hB'_sub, hB'_disj, hB'_pos⟩ :=
        exists_disjoint_subsets_pos (hD.diff hB₀_meas) hrem_pos hrem_fin (m + 1)
      refine ⟨Fin.cons B₀ B', Fin.cases hB₀_meas hB'_meas,
        Fin.cases hB₀_sub (fun j ↦ (hB'_sub j).trans sdiff_subset), ?_,
        Fin.cases hB₀_pos hB'_pos⟩
      intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        change Disjoint B₀ (B' j')
        exact disjoint_sdiff_self_right.mono_right (hB'_sub j')
      · intro i' _
        change Disjoint (B' i') B₀
        exact (disjoint_sdiff_self_right.mono_right (hB'_sub i')).symm
      · intro j' i' hij
        change Disjoint (B' i') (B' j')
        exact hB'_disj fun h ↦ hij (congrArg Fin.succ h)

private lemma ae_nonneg_of_measurable_setIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g μ)
    (h_nonneg : ∀ S, MeasurableSet S → 0 ≤ ∫ ω in S, g ω ∂μ) :
    0 ≤ᵐ[μ] g := by
  let S : Set Ω := {ω | g ω < (0 : ℝ)}
  have hS : MeasurableSet S := measurableSet_lt hg_meas measurable_const
  have h_neg_nn : 0 ≤ᵐ[μ.restrict S] (fun ω ↦ -g ω) :=
    (ae_restrict_iff' hS).mpr (.of_forall fun ω (hω : g ω < 0) ↦ neg_nonneg.mpr hω.le)
  have h_eq0 : ∫ ω in S, (-g ω) ∂μ = 0 := by
    have h1 : 0 ≤ ∫ ω in S, (-g ω) ∂μ := integral_nonneg_of_ae h_neg_nn
    have h2 : ∫ ω in S, (-g ω) ∂μ ≤ 0 := by
      rw [integral_neg]
      exact neg_nonpos.mpr (h_nonneg S hS)
    exact le_antisymm h2 h1
  have h_ae0 : (fun ω ↦ -g ω) =ᵐ[μ.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_neg_nn hg_int.neg.integrableOn).mp h_eq0
  have hS_ae : ∀ᵐ ω ∂μ, ω ∈ S → -g ω = (0 : ℝ) := (ae_restrict_iff' hS).mp h_ae0
  filter_upwards [hS_ae] with ω hω
  change (0 : ℝ) ≤ g ω
  by_contra! hlt
  have h0 : -g ω = (0 : ℝ) := hω hlt
  linarith

private lemma ae_mem_Icc_zero_one_of_setIntegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g) (hg : Integrable g μ)
    (h_int : ∀ S, MeasurableSet S → 0 ≤ (∫ ω in S, g ω ∂μ) ∧ (∫ ω in S, g ω ∂μ) ≤ μ.real S) :
    ∀ᵐ ω ∂μ, g ω ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[μ] g :=
    ae_nonneg_of_measurable_setIntegral_nonneg hg_meas hg fun S hS ↦ (h_int S hS).1
  have h1_int : Integrable (fun ω ↦ 1 - g ω) μ := (integrable_const (1 : ℝ)).sub hg
  have h1 : 0 ≤ᵐ[μ] (fun ω ↦ 1 - g ω) := by
    refine ae_nonneg_of_measurable_setIntegral_nonneg (measurable_const.sub hg_meas) h1_int
      fun S hS ↦ ?_
    rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hg.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, sub_nonneg]
    exact (h_int S hS).2
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, sub_nonneg.mp hω1⟩

private lemma exists_nontrivial_ker_fin_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : Fin (Module.finrank ℝ E + 1) → E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin (Module.finrank ℝ E + 1) → ℝ,
      (∃ j, c j ≠ 0) ∧ (∀ j, |c j| ≤ ε) ∧ ∑ j, c j • v j = 0 := by
  let N := Module.finrank ℝ E + 1
  let T : (Fin N → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ j, c j • v j
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [N] at hle
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := hnot_inj
  have hj₀ : ∃ j, c₀ j ≠ 0 := by
    by_contra! hall
    exact hc₀_ne (funext hall)
  let M : ℝ := ∑ j : Fin N, |c₀ j|
  have hM_pos : 0 < M := by
    obtain ⟨j₀, hj₀⟩ := hj₀
    exact lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c₀ j)) (Finset.mem_univ j₀))
  let s : ℝ := ε / M
  have hs_pos : 0 < s := div_pos hε hM_pos
  refine ⟨s • c₀, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hj₀
    exact ⟨j₀, mul_ne_zero hs_pos.ne' hj₀⟩
  · intro j
    have hj_le : |c₀ j| ≤ M :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (c₀ k)) (Finset.mem_univ j)
    calc |s * c₀ j| = (ε / M) * |c₀ j| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ (ε / M) * M := by gcongr
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  · have hTc₀ : T c₀ = 0 := hc₀_ker
    have hTs : T (s • c₀) = 0 := by rw [map_smul, hTc₀, smul_zero]
    exact hTs

/-- **Lindenstrauss's (1966) Lyapunov theorem (single-weight indicator form)**: on a finite
atomless measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, for
every $\mu$-integrable map $f : \Omega \to E$ and every $\mu$-almost-everywhere strongly measurable
weight $w : \Omega \to \mathbb{R}$ taking values $\mu$-almost everywhere in $[0, 1]$, there exists
a measurable set $A \subseteq \Omega$ with $\int_A f\,d\mu = \int_\Omega w(\omega) f(\omega)\,d\mu$.
-/
theorem IsAtomless.exists_measurableSet_setIntegral_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Ω → E} (hf : Integrable f μ) {w : Ω → ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_mem : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = ∫ ω, w ω • f ω ∂μ := by
  let X := Lp ℝ 1 μ
  let W := WeakDual ℝ X
  let : LocallyConvexSpace ℝ W := WeakBilin.locallyConvexSpace
  let indLp : ∀ (S : Set Ω), MeasurableSet S → X :=
    fun S hS ↦ indicatorConstLp 1 hS (measure_ne_top μ S) (1 : ℝ)
  let uLp : StrongDual ℝ E → X := fun ℓ ↦
    (memLp_one_iff_integrable.mpr (ℓ.integrable_comp hf)).toLp (fun ω ↦ ℓ (f ω))
  have hw_top : MemLp w ∞ μ := by
    refine memLp_top_of_bound hw_meas 1 (hw_mem.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hwf_int : Integrable (fun ω ↦ w ω • f ω) μ := by
    refine hf.norm.mono' (hw_meas.smul hf.aestronglyMeasurable) (hw_mem.mono fun ω hω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hω.2
  let K_ball : Set W := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1
  let K_box : Set W :=
    {φ : W | ∀ (S : Set Ω) (hS : MeasurableSet S),
      φ (indLp S hS) ∈ Icc (0 : ℝ) (μ.real S)}
  let K_lin : Set W :=
    {φ : W | ∀ ℓ : StrongDual ℝ E, φ (uLp ℓ) = ∫ ω, w ω * ℓ (f ω) ∂μ}
  let K : Set W := K_ball ∩ (K_box ∩ K_lin)
  have hK_box_closed : IsClosed K_box := by
    have heq : K_box = ⋂ (S : Set Ω) (hS : MeasurableSet S),
        (fun φ : W ↦ φ (indLp S hS)) ⁻¹' Icc (0 : ℝ) (μ.real S) := by
      ext φ; simp [K_box]
    rw [heq]
    exact isClosed_iInter fun S ↦ isClosed_iInter fun hS ↦
      isClosed_Icc.preimage (WeakDual.eval_continuous (indLp S hS))
  have hK_lin_closed : IsClosed K_lin := by
    have heq : K_lin = ⋂ ℓ : StrongDual ℝ E,
        (fun φ : W ↦ φ (uLp ℓ)) ⁻¹' {∫ ω, w ω * ℓ (f ω) ∂μ} := by
      ext φ; simp [K_lin]
    rw [heq]
    exact isClosed_iInter fun ℓ ↦ isClosed_singleton.preimage (WeakDual.eval_continuous (uLp ℓ))
  have hK_compact : IsCompact K :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1).inter_right
      (hK_box_closed.inter hK_lin_closed)
  have mem_K_of_density : ∀ (g : Lp ℝ ∞ μ),
      (∀ᵐ ω ∂μ, (g : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1) →
      (∀ ℓ : StrongDual ℝ E, ∫ ω, g ω * ℓ (f ω) ∂μ = ∫ ω, w ω * ℓ (f ω) ∂μ) →
      (Lp.toDual ℝ μ ∞ 1 g).toWeakDual ∈ K := by
    intro g hg_Icc hg_lin
    refine ⟨?_, ?_, ?_⟩
    · simp only [K_ball, mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff,
        LinearIsometry.norm_map]
      have hbound := Lp.norm_le_of_ae_bound (f := g) zero_le_one (hg_Icc.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
      simpa using hbound
    · intro S hS
      have heval : ((Lp.toDual ℝ μ ∞ 1 g).toWeakDual) (indLp S hS) = ∫ ω in S, g ω ∂μ := by
        simp [indLp]
      rw [heval]
      have hg_int : Integrable (g : Ω → ℝ) μ := (Lp.memLp g).integrable le_top
      refine ⟨setIntegral_nonneg_of_ae (hg_Icc.mono fun _ h ↦ h.1), ?_⟩
      have hle : ∫ ω in S, (g : Ω → ℝ) ω ∂μ ≤ ∫ ω in S, (1 : ℝ) ∂μ :=
        integral_mono_ae hg_int.integrableOn (integrableOn_const (measure_ne_top μ S))
          (ae_restrict_of_ae (hg_Icc.mono fun _ h ↦ h.2))
      simpa using hle
    · intro ℓ
      change Lp.toDual ℝ μ ∞ 1 g (uLp ℓ) = ∫ ω, w ω * ℓ (f ω) ∂μ
      rw [Lp.toDual_apply, ← hg_lin ℓ]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.mpr (ℓ.integrable_comp hf)).coeFn_toLp] with ω hω
      change g ω * uLp ℓ ω = g ω * ℓ (f ω)
      rw [hω]
  have hK_ne : K.Nonempty := by
    refine ⟨(Lp.toDual ℝ μ ∞ 1 (hw_top.toLp w)).toWeakDual, mem_K_of_density (hw_top.toLp w) ?_ ?_⟩
    · filter_upwards [hw_top.coeFn_toLp, hw_mem] with ω h₁ h₂
      rwa [h₁]
    · intro ℓ
      refine integral_congr_ae ?_
      filter_upwards [hw_top.coeFn_toLp] with ω hω
      rw [hω]
  obtain ⟨φ₀, hφ₀_ext⟩ := hK_compact.extremePoints_nonempty hK_ne
  have hφ₀_K : φ₀ ∈ K := extremePoints_subset hφ₀_ext
  let g₀ : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm φ₀.toStrongDual
  have hφ₀_eq : (Lp.toDual ℝ μ ∞ 1 g₀).toWeakDual = φ₀ :=
    (WeakDual.toStrongDual_inj _ _).mp (by simp [g₀])
  have hg₀_meas : Measurable (g₀ : Ω → ℝ) := (Lp.stronglyMeasurable g₀).measurable
  have hg₀_int : Integrable (g₀ : Ω → ℝ) μ := (Lp.memLp g₀).integrable le_top
  have hg₀_Icc : ∀ᵐ ω ∂μ, (g₀ : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := by
    refine ae_mem_Icc_zero_one_of_setIntegral hg₀_meas hg₀_int fun S hS ↦ ?_
    have heq : ∫ ω in S, g₀ ω ∂μ = φ₀ (indLp S hS) := by
      simpa [g₀, indLp] using Lp.setIntegral_dualOneEquiv_symm φ₀.toStrongDual hS
    rw [heq]
    exact hφ₀_K.2.1 S hS
  have hg₀_lin : ∀ ℓ : StrongDual ℝ E, ∫ ω, g₀ ω * ℓ (f ω) ∂μ = ∫ ω, w ω * ℓ (f ω) ∂μ := by
    intro ℓ
    calc ∫ ω, g₀ ω * ℓ (f ω) ∂μ
        = ∫ ω, g₀ ω * uLp ℓ ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_one_iff_integrable.mpr (ℓ.integrable_comp hf)).coeFn_toLp]
            with ω hω
          rw [hω]
      _ = φ₀.toStrongDual (uLp ℓ) := Lp.integral_dualOneEquiv_symm_mul φ₀.toStrongDual (uLp ℓ)
      _ = ∫ ω, w ω * ℓ (f ω) ∂μ := hφ₀_K.2.2 ℓ
  have hg₀_bin : ∀ᵐ ω ∂μ, (g₀ : Ω → ℝ) ω = 0 ∨ (g₀ : Ω → ℝ) ω = 1 := by
    have h_mid_null : μ {ω | 0 < (g₀ : Ω → ℝ) ω ∧ (g₀ : Ω → ℝ) ω < 1} = 0 := by
      by_contra hpos_mid
      have hcov : {ω | 0 < (g₀ : Ω → ℝ) ω ∧ (g₀ : Ω → ℝ) ω < 1} ⊆
          ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 3) ≤ g₀ ω ∧ g₀ ω ≤ 1 - 1 / ((n : ℝ) + 3)} := by
        intro ω ⟨h0, h1⟩
        let δ := min (g₀ ω) (1 - g₀ ω)
        have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
        have hinv : 1 / ((n : ℝ) + 3) < δ := by
          have hn' : 1 / δ < (n : ℝ) + 3 := by linarith
          exact (div_lt_iff₀ (by positivity)).mpr
            ((div_lt_iff₀ hδ).mp hn' |>.trans_eq (mul_comm _ _))
        have hle₁ : 1 / ((n : ℝ) + 3) ≤ g₀ ω := hinv.le.trans (min_le_left _ _)
        have hle₂ : 1 / ((n : ℝ) + 3) ≤ 1 - g₀ ω := hinv.le.trans (min_le_right _ _)
        exact mem_iUnion.mpr ⟨n, hle₁, by linarith⟩
      obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
        (fun hnull ↦ hpos_mid (measure_mono_null hcov hnull))
      let ε : ℝ := 1 / ((n : ℝ) + 3)
      have hε_pos : 0 < ε := by positivity
      let D : Set Ω := {ω | ε ≤ g₀ ω ∧ g₀ ω ≤ 1 - ε}
      have hD_meas : MeasurableSet D :=
        (measurableSet_le measurable_const hg₀_meas).inter
          (measurableSet_le hg₀_meas measurable_const)
      obtain ⟨B, hB_meas, hB_sub, hB_disj, hB_pos⟩ :=
        exists_disjoint_subsets_pos hD_meas hn_pos (measure_lt_top μ D) (Module.finrank ℝ E + 1)
      obtain ⟨c, ⟨j₀, hj₀⟩, hc_le, hc_sum⟩ :=
        exists_nontrivial_ker_fin_succ (fun j ↦ ∫ ω in B j, f ω ∂μ) hε_pos
      let h : Ω → ℝ := fun ω ↦ ∑ j, (B j).indicator (fun _ ↦ c j) ω
      have hh_meas : Measurable h :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hB_meas j)
      have hh_bound : ∀ ω, |h ω| ≤ ε ∧ (ω ∉ D → h ω = 0) := by
        intro ω
        by_cases hex : ∃ j, ω ∈ B j
        · obtain ⟨j₁, hj₁⟩ := hex
          have heq : h ω = c j₁ := by
            dsimp only [h]
            rw [Finset.sum_eq_single j₁]
            · exact indicator_of_mem hj₁ _
            · intro j _ hne
              exact indicator_of_notMem (disjoint_left.mp (hB_disj hne.symm) hj₁) _
            · intro habs; exact absurd (Finset.mem_univ j₁) habs
          exact ⟨heq ▸ hc_le j₁, fun hnotD ↦ absurd (hB_sub j₁ hj₁) hnotD⟩
        · push Not at hex
          have heq : h ω = 0 := by
            dsimp only [h]
            exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hex j) _
          exact ⟨by simp [heq, hε_pos.le], fun _ ↦ heq⟩
      have hh_top : MemLp h ∞ μ :=
        memLp_top_of_bound hh_meas.aestronglyMeasurable ε (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hh_bound ω).1)
      let hLp : Lp ℝ ∞ μ := hh_top.toLp h
      let ψ : W := (Lp.toDual ℝ μ ∞ 1 hLp).toWeakDual
      have hψ_ne : ψ ≠ 0 := by
        intro hψ0
        have heval : ψ (indLp (B j₀) (hB_meas j₀)) = 0 := by
          rw [hψ0]; rfl
        have heval2 : ψ (indLp (B j₀) (hB_meas j₀)) = c j₀ * μ.real (B j₀) := by
          have h1 : ψ (indLp (B j₀) (hB_meas j₀)) = ∫ ω in B j₀, hLp ω ∂μ := by
            change Lp.toDual ℝ μ ∞ 1 hLp (indLp (B j₀) (hB_meas j₀)) = ∫ ω in B j₀, hLp ω ∂μ
            simp [indLp]
          rw [h1]
          have hcongr : ∀ᵐ ω ∂(μ.restrict (B j₀)), (hLp : Ω → ℝ) ω = c j₀ := by
            filter_upwards [ae_restrict_of_ae hh_top.coeFn_toLp, ae_restrict_mem (hB_meas j₀)]
              with ω hcoe hωB
            rw [hcoe]
            dsimp only [h]
            rw [Finset.sum_eq_single j₀]
            · exact indicator_of_mem hωB _
            · intro j _ hne
              exact indicator_of_notMem (disjoint_left.mp (hB_disj hne.symm) hωB) _
            · intro habs; exact absurd (Finset.mem_univ j₀) habs
          rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, mul_comm]
        have hμ_pos : 0 < μ.real (B j₀) :=
          ENNReal.toReal_pos (hB_pos j₀).ne' (measure_ne_top μ (B j₀))
        exact mul_ne_zero hj₀ hμ_pos.ne' (heval2.symm.trans heval)
      have hh_orth : ∀ ℓ : StrongDual ℝ E, ∫ ω, hLp ω * ℓ (f ω) ∂μ = 0 := by
        intro ℓ
        have hcongr : (fun ω ↦ hLp ω * ℓ (f ω)) =ᵐ[μ]
            fun ω ↦ ∑ j, (B j).indicator (fun ω' ↦ c j * ℓ (f ω')) ω := by
          filter_upwards [hh_top.coeFn_toLp] with ω hcoe
          rw [hcoe]
          dsimp only [h]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hω : ω ∈ B j <;> simp [hω]
        rw [integral_congr_ae hcongr, integral_finsetSum Finset.univ fun j _ ↦
          ((ℓ.integrable_comp hf).const_mul (c j)).indicator (hB_meas j)]
        have hsum_eq : (∑ j, ∫ ω, (B j).indicator (fun ω' ↦ c j * ℓ (f ω')) ω ∂μ) =
            ℓ (∑ j, c j • ∫ ω in B j, f ω ∂μ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_indicator (hB_meas j), integral_const_mul, map_smul, smul_eq_mul,
            ← ContinuousLinearMap.integral_comp_comm ℓ hf.integrableOn]
        rw [hsum_eq, hc_sum, map_zero]
      have h_plus_Icc : ∀ᵐ ω ∂μ, (g₀ + hLp : Lp ℝ ∞ μ) ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [Lp.coeFn_add g₀ hLp, hh_top.coeFn_toLp, hg₀_Icc] with ω hadd hcoe hIcc
        rw [hadd, Pi.add_apply, hcoe]
        by_cases hωD : ω ∈ D
        · have habs := abs_le.mp (hh_bound ω).1
          exact ⟨by linarith [hωD.1, habs.1], by linarith [hωD.2, habs.2]⟩
        · rw [(hh_bound ω).2 hωD, add_zero]
          exact hIcc
      have h_sub_Icc : ∀ᵐ ω ∂μ, (g₀ - hLp : Lp ℝ ∞ μ) ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [Lp.coeFn_sub g₀ hLp, hh_top.coeFn_toLp, hg₀_Icc] with ω hsub hcoe hIcc
        rw [hsub, Pi.sub_apply, hcoe]
        by_cases hωD : ω ∈ D
        · have habs := abs_le.mp (hh_bound ω).1
          exact ⟨by linarith [hωD.1, habs.2], by linarith [hωD.2, habs.1]⟩
        · rw [(hh_bound ω).2 hωD, sub_zero]
          exact hIcc
      have h_int_pair : ∀ ℓ : StrongDual ℝ E,
          Integrable (fun ω ↦ g₀ ω * ℓ (f ω)) μ ∧
          Integrable (fun ω ↦ hLp ω * ℓ (f ω)) μ := by
        intro ℓ
        refine ⟨?_, ?_⟩
        · refine (ℓ.integrable_comp hf).norm.mono'
            (hg₀_meas.aestronglyMeasurable.mul (ℓ.integrable_comp hf).aestronglyMeasurable) ?_
          filter_upwards [hg₀_Icc] with ω hω
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hω.2
        · refine ((ℓ.integrable_comp hf).const_mul ε).norm.mono'
            ((Lp.aestronglyMeasurable hLp).mul (ℓ.integrable_comp hf).aestronglyMeasurable) ?_
          filter_upwards [hh_top.coeFn_toLp] with ω hcoe
          rw [norm_mul, norm_mul, hcoe, Real.norm_eq_abs, Real.norm_of_nonneg hε_pos.le]
          gcongr
          exact (hh_bound ω).1
      have h_plus_K : φ₀ + ψ ∈ K := by
        have heq_w : (Lp.toDual ℝ μ ∞ 1 (g₀ + hLp)).toWeakDual = φ₀ + ψ := by
          rw [map_add, map_add, hφ₀_eq]
        rw [← heq_w]
        refine mem_K_of_density (g₀ + hLp) h_plus_Icc fun ℓ ↦ ?_
        have hcongr : (fun ω ↦ (g₀ + hLp : Lp ℝ ∞ μ) ω * ℓ (f ω)) =ᵐ[μ]
            fun ω ↦ g₀ ω * ℓ (f ω) + hLp ω * ℓ (f ω) := by
          filter_upwards [Lp.coeFn_add g₀ hLp] with ω hadd
          rw [hadd, Pi.add_apply, add_mul]
        rw [integral_congr_ae hcongr, integral_add (h_int_pair ℓ).1 (h_int_pair ℓ).2,
          hh_orth ℓ, add_zero, hg₀_lin ℓ]
      have h_sub_K : φ₀ - ψ ∈ K := by
        have heq_w : (Lp.toDual ℝ μ ∞ 1 (g₀ - hLp)).toWeakDual = φ₀ - ψ := by
          rw [map_sub, map_sub, hφ₀_eq]
        rw [← heq_w]
        refine mem_K_of_density (g₀ - hLp) h_sub_Icc fun ℓ ↦ ?_
        have hcongr : (fun ω ↦ (g₀ - hLp : Lp ℝ ∞ μ) ω * ℓ (f ω)) =ᵐ[μ]
            fun ω ↦ g₀ ω * ℓ (f ω) - hLp ω * ℓ (f ω) := by
          filter_upwards [Lp.coeFn_sub g₀ hLp] with ω hsub
          rw [hsub, Pi.sub_apply, sub_mul]
        rw [integral_congr_ae hcongr, integral_sub (h_int_pair ℓ).1 (h_int_pair ℓ).2,
          hh_orth ℓ, sub_zero, hg₀_lin ℓ]
      have h_seg : φ₀ ∈ openSegment ℝ (φ₀ + ψ) (φ₀ - ψ) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      have heq_ext : φ₀ + ψ = φ₀ := hφ₀_ext.2 h_plus_K h_sub_K h_seg
      exact hψ_ne (add_eq_left.mp heq_ext)
    filter_upwards [hg₀_Icc, measure_eq_zero_iff_ae_notMem.mp h_mid_null] with ω hIcc hnot_mid
    rcases eq_or_lt_of_le hIcc.1 with h0 | h0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hIcc.2 with h1 | h1
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hnot_mid
  let A : Set Ω := {ω | (1 / 2 : ℝ) ≤ g₀ ω}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const hg₀_meas
  refine ⟨A, hA_meas, ?_⟩
  have h_ind_eq : A.indicator f =ᵐ[μ] fun ω ↦ g₀ ω • f ω := by
    filter_upwards [hg₀_bin] with ω hbin
    rcases hbin with h0 | h1
    · have hnotA : ω ∉ A := by simp [A, h0]
      simp [hnotA, h0]
    · have hmemA : ω ∈ A := by simp [A, h1]; norm_num
      simp [hmemA, h1]
  have hg₀f_int : Integrable (fun ω ↦ g₀ ω • f ω) μ := by
    refine hf.norm.mono' (hg₀_meas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (hg₀_Icc.mono fun ω hω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hω.2
  rw [← integral_indicator hA_meas, integral_congr_ae h_ind_eq]
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector'' ℝ
    ((∫ ω, g₀ ω • f ω ∂μ) - ∫ ω, w ω • f ω ∂μ)
  have hℓ_eq : ℓ (∫ ω, g₀ ω • f ω ∂μ) = ℓ (∫ ω, w ω • f ω ∂μ) := by
    rw [← ContinuousLinearMap.integral_comp_comm ℓ hg₀f_int,
      ← ContinuousLinearMap.integral_comp_comm ℓ hwf_int]
    simpa [map_smul, smul_eq_mul] using hg₀_lin ℓ
  rw [map_sub, hℓ_eq, sub_self] at hℓ
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hℓ.symm))

private lemma exists_partition_setIntegral_eq_succ :
    ∀ (k : ℕ) {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : Fin (k + 1) → Ω → E} (_ : ∀ j, Integrable (f j) μ)
      {w : Fin (k + 1) → Ω → ℝ} (_ : ∀ i, AEStronglyMeasurable (w i) μ)
      (_ : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (_ : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1),
      ∃ A : Fin (k + 1) → Set Ω,
        (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
          ∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ
  | 0, Ω, E, _, μ, _, _, _, _, _, f, hf, w, _, _, hw_sum => by
      let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have huniv : (⋃ _ : Fin (0 + 1), (univ : Set Ω)) = univ := iUnion_const univ
      refine ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, Subsingleton.pairwise, huniv, ?_⟩
      intro i j
      fin_cases i
      rw [setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hw_sum] with ω hsum
      have hw0 : w 0 ω = 1 := by simpa using hsum
      simp [hw0]
  | k + 1, Ω, E, _, μ, _, _, _, _, _, f, hf, w, hw_meas, hw_nn, hw_sum => by
      classical
      let wm : Fin (k + 2) → Ω → ℝ := fun i ↦ (hw_meas i).mk (w i)
      have hwm_meas : ∀ i, Measurable (wm i) := fun i ↦ (hw_meas i).stronglyMeasurable_mk.measurable
      have hwm_ae : ∀ i, w i =ᵐ[μ] wm i := fun i ↦ (hw_meas i).ae_eq_mk
      let r : Ω → ℝ := fun ω ↦ ∑ i : Fin (k + 1), wm i.succ ω
      have hr_meas : Measurable r :=
        Finset.measurable_sum Finset.univ fun i _ ↦ hwm_meas i.succ
      let good : Set Ω := {ω | 0 < r ω} ∩ ⋂ l : Fin (k + 1), {ω | 0 ≤ wm l.succ ω}
      have hgood_meas : MeasurableSet good :=
        (measurableSet_lt measurable_const hr_meas).inter
          (MeasurableSet.iInter fun l ↦ measurableSet_le measurable_const (hwm_meas l.succ))
      let v : Fin (k + 1) → Ω → ℝ := fun i ω ↦
        if ω ∈ good then wm i.succ ω / r ω else (if i = 0 then 1 else 0)
      have hv_meas : ∀ i, Measurable (v i) := fun i ↦
        Measurable.ite hgood_meas ((hwm_meas i.succ).div hr_meas) measurable_const
      have hv_Icc : ∀ i ω, v i ω ∈ Icc (0 : ℝ) 1 := by
        intro i ω
        dsimp only [v]
        split_ifs with hg hi0
        · rcases hg with ⟨hr_pos, hnn⟩
          have hl : ∀ l : Fin (k + 1), 0 ≤ wm l.succ ω := fun l ↦ mem_iInter.mp hnn l
          have hle_r : wm i.succ ω ≤ r ω :=
            Finset.single_le_sum (fun l _ ↦ hl l) (Finset.mem_univ i)
          exact ⟨div_nonneg (hl i) hr_pos.le, (div_le_one hr_pos).mpr hle_r⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have hv_sum : ∀ ω, ∑ i : Fin (k + 1), v i ω = 1 := by
        intro ω
        dsimp only [v]
        by_cases hg : ω ∈ good
        · simp only [hg, ↓reduceIte, ← Finset.sum_div]
          exact div_self hg.1.ne'
        · simp [hg]
      have hv_rel : ∀ i : Fin (k + 1),
          (fun ω ↦ (1 - w 0 ω) * v i ω) =ᵐ[μ] w i.succ := by
        intro i
        filter_upwards [eventually_all.mpr hwm_ae, eventually_all.mpr hw_nn, hw_sum]
          with ω heq hnn hsum
        have hsum_m : wm 0 ω + r ω = 1 := by
          have hsplit := Fin.sum_univ_succ (fun idx : Fin (k + 2) ↦ wm idx ω)
          have hsum' : ∑ idx : Fin (k + 2), wm idx ω = 1 := by simpa [heq] using hsum
          dsimp only [r]
          linarith
        have hr_eq : 1 - w 0 ω = r ω := by rw [heq 0]; linarith
        have hnn_m : ∀ l : Fin (k + 1), 0 ≤ wm l.succ ω := fun l ↦ heq l.succ ▸ hnn l.succ
        rw [hr_eq, heq i.succ]
        rcases eq_or_lt_of_le (Finset.sum_nonneg fun l _ ↦ hnn_m l : 0 ≤ r ω) with hr0 | hr_pos
        · have hr0' : r ω = 0 := hr0.symm
          have hwi0 : wm i.succ ω = 0 :=
            le_antisymm ((Finset.single_le_sum (fun l _ ↦ hnn_m l) (Finset.mem_univ i)).trans
              hr0'.le) (hnn_m i)
          rw [hr0', zero_mul, hwi0]
        · have hg : ω ∈ good := ⟨hr_pos, mem_iInter.mpr hnn_m⟩
          dsimp only [v]
          simp only [hg, ↓reduceIte]
          exact mul_div_cancel₀ _ hr_pos.ne'
      have hvf_int : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          Integrable (fun ω ↦ v i ω • f j ω) μ := by
        intro i j
        refine (hf j).norm.mono' ((hv_meas i).aestronglyMeasurable.smul (hf j).aestronglyMeasurable)
          (.of_forall fun ω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv_Icc i ω).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hv_Icc i ω).2
      let G : Ω → (Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E) :=
        fun ω ↦ (fun j ↦ f j ω, fun i j ↦ v i ω • f j ω)
      have hG_int : Integrable G μ :=
        (integrable_pi_of_forall hf).prodMk
          (integrable_pi_of_forall fun i ↦ integrable_pi_of_forall fun j ↦ hvf_int i j)
      have hw0_Icc : ∀ᵐ ω ∂μ, w 0 ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [eventually_all.mpr hw_nn, hw_sum] with ω hnn hsum
        exact ⟨hnn 0, hsum ▸ Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ 0)⟩
      obtain ⟨A₀, hA₀_meas, hA₀_eq⟩ :=
        IsAtomless.exists_measurableSet_setIntegral_eq hG_int (hw_meas 0) hw0_Icc
      have hG_smul_int : Integrable (fun ω ↦ w 0 ω • G ω) μ := by
        refine hG_int.norm.mono' ((hw_meas 0).smul hG_int.aestronglyMeasurable)
          (hw0_Icc.mono fun ω hω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hω.2
      have hA₀_f : ∀ j : Fin (k + 2), (∫ ω in A₀, f j ω ∂μ) = ∫ ω, w 0 ω • f j ω ∂μ := by
        intro j
        let π₁ : ((Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E)) →L[ℝ] E :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j).comp
            (ContinuousLinearMap.fst ℝ _ _)
        have h := congrArg π₁ hA₀_eq
        rwa [← ContinuousLinearMap.integral_comp_comm π₁ hG_int.integrableOn,
          ← ContinuousLinearMap.integral_comp_comm π₁ hG_smul_int] at h
      have hA₀_vf : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          (∫ ω in A₀, v i ω • f j ω ∂μ) = ∫ ω, w 0 ω • (v i ω • f j ω) ∂μ := by
        intro i j
        let π₂ : ((Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E)) →L[ℝ] E :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (k + 1) ↦ Fin (k + 2) → E) i).comp
              (ContinuousLinearMap.snd ℝ _ _))
        have h := congrArg π₂ hA₀_eq
        rwa [← ContinuousLinearMap.integral_comp_comm π₂ hG_int.integrableOn,
          ← ContinuousLinearMap.integral_comp_comm π₂ hG_smul_int] at h
      have hA₀c_vf : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          (∫ ω in A₀ᶜ, v i ω • f j ω ∂μ) = ∫ ω, w i.succ ω • f j ω ∂μ := by
        intro i j
        have hsplit := integral_add_compl hA₀_meas (hvf_int i j)
        have hw0_vf_int : Integrable (fun ω ↦ w 0 ω • (v i ω • f j ω)) μ := by
          refine (hvf_int i j).norm.mono'
            ((hw_meas 0).smul (hvf_int i j).aestronglyMeasurable) (hw0_Icc.mono fun ω hω ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hω.2
        have hrem : (∫ ω in A₀ᶜ, v i ω • f j ω ∂μ) =
            ∫ ω, (v i ω • f j ω - w 0 ω • (v i ω • f j ω)) ∂μ := by
          rw [integral_sub (hvf_int i j) hw0_vf_int, ← hA₀_vf i j, ← hsplit, add_sub_cancel_left]
        rw [hrem]
        refine integral_congr_ae ?_
        filter_upwards [hv_rel i] with ω hrel
        calc v i ω • f j ω - w 0 ω • (v i ω • f j ω)
            = ((1 - w 0 ω) * v i ω) • f j ω := by module
          _ = w i.succ ω • f j ω := by rw [hrel]
      let μ' : Measure Ω := μ.restrict A₀ᶜ
      have : IsAtomless μ' := IsAtomless.restrict hA₀_meas.compl
      let F_all : Fin (k + 1) → Ω → (Fin (k + 2) → E) := fun _ ω j ↦ f j ω
      have hF_all_int : ∀ i : Fin (k + 1), Integrable (F_all i) μ' :=
        fun _ ↦ integrable_pi_of_forall fun j ↦ (hf j).integrableOn
      obtain ⟨B, hB_meas, hB_disj, hB_univ, hB_eq⟩ :=
        exists_partition_setIntegral_eq_succ k hF_all_int
          (fun i ↦ (hv_meas i).aestronglyMeasurable)
          (fun i ↦ .of_forall fun ω ↦ (hv_Icc i ω).1)
          (.of_forall hv_sum)
      let A : Fin (k + 2) → Set Ω := Fin.cons A₀ (fun i ↦ A₀ᶜ ∩ B i)
      refine ⟨A, Fin.cases hA₀_meas (fun i ↦ hA₀_meas.compl.inter (hB_meas i)), ?_, ?_, ?_⟩
      · intro idx₁ idx₂
        refine Fin.cases ?_ ?_ idx₁ <;> refine Fin.cases ?_ ?_ idx₂
        · intro hne; exact absurd rfl hne
        · intro i₂ _
          change Disjoint A₀ (A₀ᶜ ∩ B i₂)
          exact disjoint_compl_right.mono_right inter_subset_left
        · intro i₁ _
          change Disjoint (A₀ᶜ ∩ B i₁) A₀
          exact disjoint_compl_left.mono_left inter_subset_left
        · intro i₂ i₁ hne
          change Disjoint (A₀ᶜ ∩ B i₁) (A₀ᶜ ∩ B i₂)
          exact (hB_disj fun h ↦ hne (congrArg Fin.succ h)).mono
            inter_subset_right inter_subset_right
      · ext ω
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hω : ω ∈ A₀
        · exact ⟨0, hω⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hB_univ.symm ▸ mem_univ ω)
          exact ⟨i.succ, hω, hi⟩
      · intro idx j
        refine Fin.cases ?_ ?_ idx
        · exact hA₀_f j
        · intro i
          change (∫ ω in A₀ᶜ ∩ B i, f j ω ∂μ) = ∫ ω, w i.succ ω • f j ω ∂μ
          let πj : (Fin (k + 2) → E) →L[ℝ] E :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j
          have h_proj := congrArg πj (hB_eq i i)
          have hvF_int : Integrable (fun ω ↦ v i ω • F_all i ω) μ' :=
            integrable_pi_of_forall fun l ↦ (hvf_int i l).integrableOn
          rw [← ContinuousLinearMap.integral_comp_comm πj (hF_all_int i).integrableOn,
            ← ContinuousLinearMap.integral_comp_comm πj hvF_int] at h_proj
          have h_rest : μ'.restrict (B i) = μ.restrict (A₀ᶜ ∩ B i) := by
            rw [Measure.restrict_restrict (hB_meas i), inter_comm]
          calc (∫ ω in A₀ᶜ ∩ B i, f j ω ∂μ)
              = ∫ ω in B i, f j ω ∂μ' := by rw [h_rest]
            _ = ∫ ω, v i ω • f j ω ∂μ' := h_proj
            _ = ∫ ω in A₀ᶜ, v i ω • f j ω ∂μ := rfl
            _ = ∫ ω, w i.succ ω • f j ω ∂μ := hA₀c_vf i j

/-- **Lindenstrauss's (1966) Lyapunov theorem (finite simplex-partition form)**: on a finite
atomless measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, for
any $m \ge 1$ (`[NeZero m]`), any $\mu$-integrable maps $f : \mathrm{Fin}\,m \to \Omega \to E$, and
any $\mu$-almost-everywhere strongly measurable nonnegative weights $w : \mathrm{Fin}\,m \to \Omega
\to \mathbb{R}$ summing $\mu$-almost everywhere to $1$, there exists a measurable partition
$A : \mathrm{Fin}\,m \to \mathcal{P}(\Omega)$ of $\Omega$ such that $\int_{A_i} f_j\,d\mu =
\int_\Omega w_i f_j\,d\mu$ for all $i, j$, and in particular
$\int_\Omega \bigl(\sum_i \mathbf{1}_{A_i} f_i\bigr)\,d\mu = \sum_i \int_\Omega w_i f_i\,d\mu$. -/
theorem IsAtomless.exists_partition_setIntegral_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} [NeZero m] {f : Fin m → Ω → E} (hf : ∀ j, Integrable (f j) μ)
    {w : Fin m → Ω → ℝ} (hw_meas : ∀ i, AEStronglyMeasurable (w i) μ)
    (hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1) :
    ∃ A : Fin m → Set Ω,
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
        (∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ) ∧
        (∫ ω, (∑ i, (A i).indicator (f i) ω) ∂μ) = ∑ i, ∫ ω, w i ω • f i ω ∂μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  obtain ⟨A, hA_meas, hA_disj, hA_univ, hA_eq⟩ :=
    exists_partition_setIntegral_eq_succ k hf hw_meas hw_nn hw_sum
  refine ⟨A, hA_meas, hA_disj, hA_univ, hA_eq, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hf i).indicator (hA_meas i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hA_meas i), hA_eq i i]

/-- **Richter–Aumann convexity theorem** (`aeAumannIntegral` form): on a finite atomless measure
space and a finite-dimensional real normed space $E$, the almost-everywhere Aumann integral
$\int_\Omega^{\mathrm{ae}} F\,d\mu$ is convex for **every** set-valued map $F : \Omega \to
\mathcal{P}(E)$ (without assuming convexity, closedness, or measurability of $F$). -/
theorem IsAtomless.convex_aeAumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) :
    Convex ℝ (aeAumannIntegral μ F) := by
  rintro y₁ ⟨f₁, ⟨hf₁, hmem₁⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂, hmem₂⟩, rfl⟩ a b ha hb hab
  have ha_Icc : ∀ᵐ _ ∂μ, a ∈ Icc (0 : ℝ) 1 := .of_forall fun _ ↦ ⟨ha, by linarith⟩
  obtain ⟨A, hA, hA_int⟩ :=
    IsAtomless.exists_measurableSet_setIntegral_eq (hf₁.sub hf₂) aestronglyMeasurable_const ha_Icc
  let g : Ω → E := fun ω ↦ f₂ ω + A.indicator (f₁ - f₂) ω
  have hg_int : Integrable g μ := hf₂.add ((hf₁.sub hf₂).indicator hA)
  refine ⟨g, ⟨hg_int, ?_⟩, ?_⟩
  · filter_upwards [hmem₁, hmem₂] with ω h₁ h₂
    dsimp only [g]
    by_cases hω : ω ∈ A <;> simp [hω, h₁, h₂]
  · calc ∫ ω, g ω ∂μ
        = (∫ ω, f₂ ω ∂μ) + ∫ ω in A, (f₁ - f₂) ω ∂μ := by
          rw [integral_add hf₂ ((hf₁.sub hf₂).indicator hA), integral_indicator hA]
      _ = (∫ ω, f₂ ω ∂μ) + a • ((∫ ω, f₁ ω ∂μ) - ∫ ω, f₂ ω ∂μ) := by
          rw [hA_int, integral_smul, integral_sub' hf₁ hf₂]
      _ = a • (∫ ω, f₁ ω ∂μ) + b • ∫ ω, f₂ ω ∂μ := by
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]; module

/-- **Richter–Aumann convexity theorem** (`aumannIntegral` form): on a finite atomless measure
space and a finite-dimensional real normed space $E$, the global Aumann integral $\int_\Omega
F\,d\mu$ is convex for **every** set-valued map $F : \Omega \to \mathcal{P}(E)$. -/
theorem IsAtomless.convex_aumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) :
    Convex ℝ (aumannIntegral μ F) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases mem_aumannIntegral_iff.mp hy₁ with ⟨f₁, hf₁, rfl⟩
  rcases mem_aumannIntegral_iff.mp hy₂ with ⟨f₂, hf₂, rfl⟩
  rcases isIntegrableSelection_iff.mp hf₁ with ⟨hf₁_int, hf₁_mem⟩
  rcases isIntegrableSelection_iff.mp hf₂ with ⟨hf₂_int, hf₂_mem⟩
  have ha_Icc : ∀ᵐ _ ∂μ, a ∈ Icc (0 : ℝ) 1 := .of_forall fun _ ↦ ⟨ha, by linarith⟩
  obtain ⟨A, hA, hA_int⟩ := IsAtomless.exists_measurableSet_setIntegral_eq
    (hf₁_int.sub hf₂_int) aestronglyMeasurable_const ha_Icc
  let g : Ω → E := fun ω ↦ f₂ ω + A.indicator (f₁ - f₂) ω
  rw [mem_aumannIntegral_iff]
  refine ⟨g, isIntegrableSelection_iff.mpr ⟨hf₂_int.add ((hf₁_int.sub hf₂_int).indicator hA),
      fun ω ↦ ?_⟩, ?_⟩
  · dsimp only [g]
    by_cases hω : ω ∈ A <;> simp [hω, hf₁_mem ω, hf₂_mem ω]
  · calc ∫ ω, g ω ∂μ
        = (∫ ω, f₂ ω ∂μ) + ∫ ω in A, (f₁ - f₂) ω ∂μ := by
          rw [integral_add hf₂_int ((hf₁_int.sub hf₂_int).indicator hA), integral_indicator hA]
      _ = (∫ ω, f₂ ω ∂μ) + a • ((∫ ω, f₁ ω ∂μ) - ∫ ω, f₂ ω ∂μ) := by
          rw [hA_int, integral_smul, integral_sub' hf₁_int hf₂_int]
      _ = a • (∫ ω, f₁ ω ∂μ) + b • ∫ ω, f₂ ω ∂μ := by
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]; module

/-- Taking fibrewise closures preserves Effros measurability. -/
lemma IsEffrosMeasurable.closure {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    {F : Ω → Set Y} (hF : IsEffrosMeasurable F) :
    IsEffrosMeasurable (fun ω ↦ _root_.closure (F ω)) := by
  intro U hU
  have heq : SetValuedMap.preimage (fun ω ↦ _root_.closure (F ω)) U =
      SetValuedMap.preimage F U := by
    ext ω
    simp [closure_inter_open_nonempty_iff hU]
  rw [heq]
  exact hF U hU

private lemma exists_caratheodory_fin_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ (w : Fin (Module.finrank ℝ E + 1) → ℝ) (z : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, w i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  classical
  let m := Module.finrank ℝ E + 1
  obtain ⟨ι, _, z₀, w₀, hzs, hz_ind, hw₀_pos, hw₀_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw₀_sum
  have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact hz_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hw₀_le : ∀ i : ι, w₀ i ≤ 1 := fun i ↦
    hw₀_sum ▸ Finset.single_le_sum (fun j _ ↦ (hw₀_pos j).le) (Finset.mem_univ i)
  refine ⟨Function.extend emb w₀ 0, Function.extend emb z₀ fun _ ↦ z₀ i₀,
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact ⟨(hw₀_pos i).le, hw₀_le i⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨le_rfl, zero_le_one⟩
  · rw [← hw₀_sum]
    exact (Fintype.sum_of_injective emb emb.injective w₀ (Function.extend emb w₀ 0)
      (fun j hj ↦ Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj)
      fun i ↦ (emb.injective.extend_apply w₀ 0 i).symm).symm
  · by_cases hj : ∃ i, emb i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [emb.injective.extend_apply]
      exact hzs (mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact hzs (mem_range_self i₀)
  · exact (Fintype.sum_of_injective emb emb.injective (fun i ↦ w₀ i • z₀ i)
      (fun j ↦ Function.extend emb w₀ 0 j • Function.extend emb z₀ (fun _ ↦ z₀ i₀) j)
      (fun j hj ↦ by
        simp only [Function.extend_apply' w₀ (0 : Fin m → ℝ) j hj, Pi.zero_apply, zero_smul])
      fun i ↦ by simp only [emb.injective.extend_apply]).symm

/-- **Richter–Aumann convexification theorem** (`aeAumannIntegral` form): on a finite atomless
measure space $(\Omega, \Sigma, \mu)$ and a finite-dimensional real normed space $E$, if
$F : \Omega \to \mathcal{P}(E)$ is Effros measurable, $\mu$-almost-everywhere closed-valued, and
integrably bounded, then
$\int_\Omega^{\mathrm{ae}} \mathrm{conv}(F(\omega))\,d\mu(\omega) =
\int_\Omega^{\mathrm{ae}} F\,d\mu$. -/
theorem IsAtomless.aeAumannIntegral_convexHull_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω)) (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    aeAumannIntegral μ (fun ω ↦ convexHull ℝ (F ω)) = aeAumannIntegral μ F := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let Fc : Ω → Set E := fun ω ↦ closure (F ω)
  have hFc_eq : ∀ᵐ ω ∂μ, Fc ω = F ω := hclosed.mono fun _ h ↦ h.closure_eq
  rw [← aeAumannIntegral_congr_ae hFc_eq,
    ← aeAumannIntegral_congr_ae (hFc_eq.mono fun ω h ↦ congrArg (convexHull ℝ) h)]
  refine Subset.antisymm ?_ (aeAumannIntegral_mono fun ω ↦ subset_convexHull ℝ (Fc ω))
  obtain ⟨ξ, hξ_int, hξ_le⟩ := hbdd
  have hFc_le : ∀ᵐ ω ∂μ, ∀ y ∈ Fc ω, ‖y‖ ≤ ξ ω := by
    filter_upwards [hFc_eq, hξ_le] with ω heq hle y hy
    exact hle y (heq ▸ hy)
  have hFc_graph : MeasurableSet (SetValuedMap.graph Fc) :=
    hmeas.closure.measurableSet_graph fun _ ↦ isClosed_closure
  rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  let fm : Ω → E := hf_int.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μ] fm := hf_int.aestronglyMeasurable.ae_eq_mk
  let m := Module.finrank ℝ E + 1
  let Φ : Ω → Set ((Fin m → ℝ) × (Fin m → E)) := fun ω ↦
    {p : (Fin m → ℝ) × (Fin m → E) | (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧ (∑ i, p.1 i = 1) ∧
      (∀ i, p.2 i ∈ Fc ω) ∧ ∑ i, p.1 i • p.2 i = fm ω}
  have hΦ_graph : MeasurableSet (SetValuedMap.graph Φ) := by
    have hS₁ : IsClosed {p : (Fin m → ℝ) × (Fin m → E) | ∀ i, p.1 i ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage
        ((continuous_apply i).comp continuous_fst)
    have hS₂ : IsClosed {p : (Fin m → ℝ) × (Fin m → E) | ∑ i, p.1 i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    let evalSum : Ω × ((Fin m → ℝ) × (Fin m → E)) → E × E :=
      fun q ↦ (∑ i, q.2.1 i • q.2.2 i, fm q.1)
    have h_sum_meas : Measurable evalSum := by fun_prop
    have heq : SetValuedMap.graph Φ =
        (univ ×ˢ {p : (Fin m → ℝ) × (Fin m → E) | ∀ i, p.1 i ∈ Icc (0 : ℝ) 1}) ∩
        (univ ×ˢ {p : (Fin m → ℝ) × (Fin m → E) | ∑ i, p.1 i = 1}) ∩
        (⋂ i : Fin m,
          (fun q : Ω × ((Fin m → ℝ) × (Fin m → E)) ↦ (q.1, q.2.2 i)) ⁻¹' SetValuedMap.graph Fc) ∩
        (evalSum ⁻¹' Set.diagonal E) := by
      ext ⟨ω, p⟩
      simp [Φ, evalSum, SetValuedMap.mem_graph_iff, and_assoc]
    rw [heq]
    refine (((MeasurableSet.univ.prod hS₁.measurableSet).inter
      (MeasurableSet.univ.prod hS₂.measurableSet)).inter ?_).inter
      (h_sum_meas isClosed_diagonal.measurableSet)
    exact MeasurableSet.iInter fun i ↦
      (by fun_prop : Measurable fun q : Ω × ((Fin m → ℝ) × (Fin m → E)) ↦ (q.1, q.2.2 i))
        hFc_graph
  have hΦ_ne : ∀ᵐ ω ∂μ, (Φ ω).Nonempty := by
    filter_upwards [hf_mem, hfm_ae] with ω hmem heq
    obtain ⟨w, z, hw_Icc, hw_sum, hz_mem, hz_sum⟩ :=
      exists_caratheodory_fin_succ (heq ▸ hmem)
    exact ⟨(w, z), hw_Icc, hw_sum, hz_mem, hz_sum⟩
  obtain ⟨sel, hsel_meas, hsel_ae⟩ := exists_measurable_ae_mem_of_measurableSet_graph μ hΦ_graph
    hΦ_ne
  let w : Fin m → Ω → ℝ := fun i ω ↦ (sel ω).1 i
  let z : Fin m → Ω → E := fun i ω ↦ (sel ω).2 i
  have hw_meas : ∀ i, AEStronglyMeasurable (w i) μ := fun i ↦
    (by fun_prop : Measurable (w i)).aestronglyMeasurable
  have hz_meas : ∀ i, AEStronglyMeasurable (z i) μ := fun i ↦
    (by fun_prop : Measurable (z i)).stronglyMeasurable.aestronglyMeasurable
  have hz_int : ∀ i, Integrable (z i) μ := by
    intro i
    refine hξ_int.mono' (hz_meas i) ?_
    filter_upwards [hsel_ae, hFc_le] with ω hsel_ω hle
    exact hle (z i ω) (hsel_ω.2.2.1 i)
  have hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω := fun i ↦ hsel_ae.mono fun ω h ↦ (h.1 i).1
  have hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1 := hsel_ae.mono fun ω h ↦ h.2.1
  obtain ⟨A, hA_meas, hA_disj, hA_univ, _, hA_sum_eq⟩ :=
    IsAtomless.exists_partition_setIntegral_eq hz_int hw_meas hw_nn hw_sum
  let g : Ω → E := fun ω ↦ ∑ i, (A i).indicator (z i) ω
  have hg_int : Integrable g μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hz_int i).indicator (hA_meas i)
  refine ⟨g, ⟨hg_int, ?_⟩, ?_⟩
  · filter_upwards [hsel_ae] with ω hsel_ω
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hA_univ.symm ▸ mem_univ ω)
    have h_single : g ω = z i₀ ω := by
      dsimp only [g]
      rw [Finset.sum_eq_single i₀]
      · exact indicator_of_mem hi₀ _
      · intro i _ hne
        exact indicator_of_notMem (disjoint_left.mp (hA_disj hne.symm) hi₀) _
      · intro habs; exact absurd (Finset.mem_univ i₀) habs
    rw [h_single]
    exact hsel_ω.2.2.1 i₀
  · rw [hA_sum_eq]
    have hwz_int : ∀ i, Integrable (fun ω ↦ w i ω • z i ω) μ := by
      intro i
      refine (hz_int i).norm.mono' ((hw_meas i).smul (hz_meas i)) ?_
      filter_upwards [hsel_ae] with ω h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.1 i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.1 i).2
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hwz_int i]
    refine integral_congr_ae ?_
    filter_upwards [hsel_ae, hfm_ae] with ω h heq
    exact h.2.2.2.trans heq.symm

/-- **Richter–Aumann convexification theorem** (`aumannIntegral` form): under the hypotheses of
`IsAtomless.aeAumannIntegral_convexHull_eq`, if every fiber $F(\omega)$ is nonempty, then
$\int_\Omega \mathrm{conv}(F(\omega))\,d\mu(\omega) = \int_\Omega F\,d\mu$. -/
theorem IsAtomless.aumannIntegral_convexHull_eq {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hne : ∀ ω, (F ω).Nonempty) (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω))
    (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    aumannIntegral μ (fun ω ↦ convexHull ℝ (F ω)) = aumannIntegral μ F := by
  rw [← aeAumannIntegral_eq_aumannIntegral_of_nonempty fun ω ↦ (hne ω).convexHull,
    ← aeAumannIntegral_eq_aumannIntegral_of_nonempty hne]
  exact IsAtomless.aeAumannIntegral_convexHull_eq hclosed hmeas hbdd

end LyapunovAndRichterAumann

end MeasureTheory
