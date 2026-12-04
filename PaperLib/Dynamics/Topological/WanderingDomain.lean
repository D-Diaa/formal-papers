module

public import PaperLib.Dynamics.BirkhoffSum.Defs
public import PaperLib.Dynamics.Ergodic.HopfDecomposition
public import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.Recurrence

import PaperLib.Dynamics.BirkhoffSum.Basic
import PaperLib.Dynamics.BirkhoffSum.IrregularSet
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Wandering Domains, Metric Contraction, and Historic Points

This module develops topological wandering domains, nontrivial and metrically contracting wandering
domains, historic (Birkhoff-irregular) points, weak-$*$ empirical occupation characterizations, and
historic wandering domain propagation for discrete-time dynamical systems $f : X \to X$:

1. **Open wandering domains** (`Dynamics.IsOpenWanderingDomain`): open connected subsets
   $D \subseteq X$ with
   pairwise disjoint forward-iterate images $\{f^{[n]}(D)\}_{n \in \mathbb{N}}$, disjointness from
   the nonwandering set `Dynamics.nonwanderingSet` and periodic points `Function.periodicPts`,
   bridges to `MeasureTheory.IsWanderingSet` (unconditional forward inclusion and full equivalence
   under injectivity of $f$), and topological conjugacy invariance under `Homeomorph`.
2. **Nontrivial wandering domains** (`Dynamics.IsNontrivialWanderingDomain`): wandering domains
   whose union of pointwise $\omega$-limit sets $\bigcup_{x \in D} \omega_f(x)$ does not reduce to
   the forward orbit of a single periodic point, together with homeomorphism conjugacy invariance.
3. **Contracting wandering domains** (`Dynamics.IsContractingWanderingDomain`): defined via extended
   diameter `Metric.ediam` tending to $0$ on `[PseudoEMetricSpace X]`, accompanied by the explicit
   eventual-boundedness guard `Dynamics.isContractingWanderingDomain_iff_metric_diam` for Mathlib's
   totalized `Metric.diam`, pairwise asymptotic orbit synchronization
   (`Dynamics.IsContractingWanderingDomain.tendsto_dist_iterate_zero`), coincidence of pointwise
   $\omega$-limit sets (`Dynamics.IsContractingWanderingDomain.omegaLimit_eq`), asymptotic
   synchronization of Birkhoff averages and `birkhoffIrregularSet` membership for continuous
   Banach-valued observables on compact spaces, and invariance under uniform equivalences and
   compact-space homeomorphisms.
4. **Historic points and historic wandering domains** (`Dynamics.IsHistoricPt`,
   `Dynamics.IsHistoricWanderingDomain`): orbit-shift invariance, periodic-point exclusion,
   subsequence divergence criteria for Birkhoff averages and empirical occupation measures, the
   exact weak-$*$ empirical occupation characterization
   `Dynamics.isHistoricPt_iff_not_exists_tendsto_occupationProbMeasure` on compact Hausdorff Borel
   spaces, automatic nontriviality of wandering domains admitting historic points on compact spaces
   (`Dynamics.IsOpenWanderingDomain.isNontrivialWanderingDomain_of_forall_isHistoricPt`), and
   single-witness historic propagation on contracting wandering domains
   (`Dynamics.IsContractingWanderingDomain.isHistoricWanderingDomain_of_exists_isHistoricPt`).
5. **Concrete positive and negative examples**: examples on $\mathbb{R}$
   under $x \mapsto x + 1$, on the compact unit interval $[0, 1]$ under $x \mapsto x^2$, and on the
   compact metric full shift $\mathbb{N} \to \mathrm{Bool}$.

## Main declarations

- `Dynamics.IsOpenWanderingDomain`, `Dynamics.IsOpenWanderingDomain.disjoint_nonwanderingSet`,
  `Dynamics.IsOpenWanderingDomain.disjoint_periodicPts`,
  `Dynamics.IsOpenWanderingDomain.isWanderingSet`,
  `Dynamics.isOpenWanderingDomain_iff_isWanderingSet_of_injective`,
  `Dynamics.isOpenWanderingDomain_image_homeomorph_iff`: wandering domains, nonwandering and
  measure-theoretic bridges, and homeomorphism conjugacy transfer.
- `Dynamics.IsNontrivialWanderingDomain`,
  `Dynamics.isNontrivialWanderingDomain_image_homeomorph_iff`: nontrivial wandering domains and
  conjugacy invariance.
- `Dynamics.IsContractingWanderingDomain`,
  `Dynamics.isContractingWanderingDomain_iff_metric_diam`,
  `Dynamics.isContractingWanderingDomain_iff_metric_diam_of_compactSpace`,
  `Dynamics.IsContractingWanderingDomain.tendsto_dist_iterate_zero`,
  `Dynamics.IsContractingWanderingDomain.omegaLimit_eq`,
  `Dynamics.IsContractingWanderingDomain.mem_birkhoffIrregularSet_iff`,
  `Dynamics.isContractingWanderingDomain_image_homeomorph_iff_of_compactSpace`: contracting
  wandering domains, real-diameter boundedness guard, orbit and Birkhoff synchronization, and
  compact conjugacy invariance.
- `Dynamics.IsHistoricPt`, `Dynamics.isHistoricPt_apply_iff`, `Dynamics.isHistoricPt_iterate_iff`,
  `Dynamics.not_isHistoricPt_of_mem_periodicPts`, `Dynamics.isHistoricPt_of_subseq_tendsto_ne`,
  `Dynamics.isHistoricPt_iff_not_exists_tendsto_occupationProbMeasure`: historic points and their
  weak-$*$ empirical occupation characterization.
- `Dynamics.IsHistoricWanderingDomain`,
  `Dynamics.IsOpenWanderingDomain.isNontrivialWanderingDomain_of_forall_isHistoricPt`,
  `Dynamics.IsOpenWanderingDomain.isHistoricWanderingDomain_of_forall_isHistoricPt`,
  `Dynamics.IsContractingWanderingDomain.isHistoricWanderingDomain_of_exists_isHistoricPt`:
  historic wandering domains, automatic nontriviality, and contracting propagation.
- `Dynamics.isOpenWanderingDomain_Ioo_add_one_real`,
  `Dynamics.not_isOpenWanderingDomain_univ_add_one_real`,
  `Dynamics.isHistoricWanderingDomain_Ioo_add_one_real`,
  `Dynamics.isContractingWanderingDomain_Ioo_unitIntervalSq`,
  `Dynamics.not_isNontrivialWanderingDomain_Ioo_unitIntervalSq`,
  `Dynamics.exists_isHistoricPt_oneSidedShift_bool`,
  `Dynamics.not_isHistoricPt_oneSidedShift_const_false`: concrete positive and negative examples.
-/

@[expose] public section

namespace Dynamics

open Filter Function Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Wandering domains -/

section WanderingDomain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open connected subset $D \subseteq X$ is a *wandering domain* for $f : X \to X$ if its
forward-iterate images $\{f^{[i]}(D)\}_{i \in \mathbb{N}}$ are pairwise disjoint. -/
def IsOpenWanderingDomain (f : X → X) (D : Set X) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Pairwise fun i j : ℕ ↦ Disjoint (f^[i] '' D) (f^[j] '' D)

/-- Definitional unfolding of `Dynamics.IsOpenWanderingDomain`. -/
lemma isOpenWanderingDomain_def (f : X → X) (D : Set X) :
    IsOpenWanderingDomain f D =
      (IsOpen D ∧ IsConnected D ∧ Pairwise fun i j : ℕ ↦ Disjoint (f^[i] '' D) (f^[j] '' D)) :=
  rfl

lemma isOpenWanderingDomain_iff {f : X → X} {D : Set X} :
    IsOpenWanderingDomain f D ↔
      IsOpen D ∧ IsConnected D ∧ Pairwise fun i j : ℕ ↦ Disjoint (f^[i] '' D) (f^[j] '' D) :=
  Iff.rfl

/-- Every wandering domain is open in $X$. -/
theorem IsOpenWanderingDomain.isOpen {f : X → X} {D : Set X} (hD : IsOpenWanderingDomain f D) :
    IsOpen D :=
  hD.1

/-- Every wandering domain is connected (hence nonempty and preconnected). -/
theorem IsOpenWanderingDomain.isConnected {f : X → X} {D : Set X} (hD : IsOpenWanderingDomain f D) :
    IsConnected D :=
  hD.2.1

/-- Every wandering domain is nonempty. -/
theorem IsOpenWanderingDomain.nonempty {f : X → X} {D : Set X} (hD : IsOpenWanderingDomain f D) :
    D.Nonempty :=
  hD.isConnected.nonempty

/-- Every wandering domain is preconnected. -/
theorem IsOpenWanderingDomain.isPreconnected {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) :
    IsPreconnected D :=
  hD.isConnected.isPreconnected

/-- Distinct forward-iterate images $f^{[i]}(D)$ and $f^{[j]}(D)$ ($i \neq j$) of a wandering
domain $D$ are disjoint. -/
theorem IsOpenWanderingDomain.disjoint_iterate_image {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (f^[i] '' D) (f^[j] '' D) :=
  hD.2.2 hij

/-- Strictly ordered forward-iterate images $f^{[i]}(D)$ and $f^{[j]}(D)$ ($i < j$) of a wandering
domain $D$ are disjoint. -/
theorem IsOpenWanderingDomain.disjoint_iterate_image_of_lt {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) {i j : ℕ} (hij : i < j) :
    Disjoint (f^[i] '' D) (f^[j] '' D) :=
  hD.disjoint_iterate_image hij.ne

/-- Every wandering domain $D$ for $f : X \to X$ is disjoint from the nonwandering set
$\Omega(f)$ (`Dynamics.nonwanderingSet`). -/
theorem IsOpenWanderingDomain.disjoint_nonwanderingSet {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) : Disjoint D (nonwanderingSet f) := by
  refine disjoint_left.mpr fun x hxD hxNW ↦ ?_
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_image] at hxNW
  obtain ⟨n, hn, z, hz1, hz2⟩ := hxNW D (hD.isOpen.mem_nhds hxD)
  have hdisj : Disjoint (f^[n] '' D) (f^[0] '' D) :=
    hD.disjoint_iterate_image (Nat.one_le_iff_ne_zero.mp hn)
  rw [Function.iterate_zero, image_id] at hdisj
  exact disjoint_left.mp hdisj hz1 hz2

/-- Every wandering domain $D$ for $f : X \to X$ is disjoint from the set of periodic points
`Function.periodicPts` $f$. -/
theorem IsOpenWanderingDomain.disjoint_periodicPts {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) : Disjoint D (Function.periodicPts f) :=
  hD.disjoint_nonwanderingSet.mono_right
    ((periodicPts_subset_uniformlyRecurrentSet f).trans
      ((uniformlyRecurrentSet_subset_recurrentSet f).trans (recurrentSet_subset_nonwanderingSet f)))

/-- Every wandering domain $D$ for $f : X \to X$ is a wandering set in the preimage sense
`MeasureTheory.IsWanderingSet` (requiring no injectivity on $f$). -/
theorem IsOpenWanderingDomain.isWanderingSet {f : X → X} {D : Set X}
    (hD : IsOpenWanderingDomain f D) :
    MeasureTheory.IsWanderingSet f D := by
  rw [MeasureTheory.isWanderingSet_iff_forall_iterate_notMem]
  intro x hxD n hn hmem
  have hdisj : Disjoint (f^[0] '' D) (f^[n] '' D) :=
    hD.disjoint_iterate_image (Nat.one_le_iff_ne_zero.mp hn).symm
  rw [Function.iterate_zero, image_id] at hdisj
  exact disjoint_left.mp hdisj hmem ⟨x, hxD, rfl⟩

/-- When $f : X \to X$ is injective, a subset $D \subseteq X$ is a wandering domain if and only if
$D$ is open, connected, and a wandering set (`MeasureTheory.IsWanderingSet` $f$ $D$). -/
theorem isOpenWanderingDomain_iff_isWanderingSet_of_injective {f : X → X}
    (hf : Function.Injective f) {D : Set X} :
    IsOpenWanderingDomain f D ↔ IsOpen D ∧ IsConnected D ∧ MeasureTheory.IsWanderingSet f D := by
  refine ⟨fun hD ↦ ⟨hD.isOpen, hD.isConnected, hD.isWanderingSet⟩,
    fun ⟨ho, hc, hw⟩ ↦ ⟨ho, hc, fun ⦃i j⦄ hij ↦ ?_⟩⟩
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hxD, rfl⟩ ⟨y, hyD, hyx⟩
  have hij_eq : f^[i] (f^[j - i] y) = f^[i] x := by
    rwa [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
  have hx_eq : f^[j - i] y = x := (hf.iterate i) hij_eq
  exact MeasureTheory.isWanderingSet_iff_forall_iterate_notMem.mp hw y hyD (j - i)
    (Nat.sub_pos_of_lt hlt) (hx_eq ▸ hxD)

private lemma image_iterate_semiconj {α β : Type*} {π : α → β} {f : α → α} {g : β → β}
    (hconj : Function.Semiconj π f g) (n : ℕ) (s : Set α) :
    g^[n] '' (π '' s) = π '' (f^[n] '' s) := by
  rw [← image_comp, ← image_comp]
  exact congrArg (· '' s) (funext fun x ↦ ((hconj.iterate_right n).eq x).symm)

private lemma isOpenWanderingDomain_image_of_homeomorph {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} (hD : IsOpenWanderingDomain f D) :
    IsOpenWanderingDomain g (h '' D) := by
  refine ⟨h.isOpen_image.mpr hD.isOpen, hD.isConnected.image h h.continuous.continuousOn,
    fun ⦃i j⦄ hij ↦ ?_⟩
  dsimp only
  rw [image_iterate_semiconj hconj i D, image_iterate_semiconj hconj j D]
  exact (Set.disjoint_image_iff h.injective).mpr (hD.disjoint_iterate_image hij)

/-- Homeomorphism conjugacy invariance of `Dynamics.IsOpenWanderingDomain`: if $h : X \simeq_t Y$
conjugates $f$ to $g$, then $h(D)$ is a wandering domain for $g$ if and only if $D$ is a wandering
domain for $f$. -/
theorem isOpenWanderingDomain_image_homeomorph_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} :
    IsOpenWanderingDomain g (h '' D) ↔ IsOpenWanderingDomain f D := by
  refine ⟨fun hD ↦ ?_, isOpenWanderingDomain_image_of_homeomorph hconj⟩
  have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
  rw [← h.toEquiv.symm_image_image D]
  exact isOpenWanderingDomain_image_of_homeomorph hsymm hD

end WanderingDomain

/-! ### 2. Nontrivial wandering domains -/

section NontrivialWanderingDomain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A wandering domain $D \subseteq X$ for $f : X \to X$ is *nontrivial* if the union of pointwise
$\omega$-limit sets $\bigcup_{x \in D} \omega_f(x)$ does not coincide with the forward orbit of any
single periodic point $p \in \mathrm{Per}(f)$. -/
def IsNontrivialWanderingDomain (f : X → X) (D : Set X) : Prop :=
  IsOpenWanderingDomain f D ∧
    ¬ ∃ p ∈ Function.periodicPts f,
      (⋃ x ∈ D, omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) =
        Set.range fun n : ℕ ↦ f^[n] p

/-- Definitional unfolding of `Dynamics.IsNontrivialWanderingDomain`. -/
lemma isNontrivialWanderingDomain_def (f : X → X) (D : Set X) :
    IsNontrivialWanderingDomain f D =
      (IsOpenWanderingDomain f D ∧
        ¬ ∃ p ∈ Function.periodicPts f,
          (⋃ x ∈ D, omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) =
            Set.range fun n : ℕ ↦ f^[n] p) :=
  rfl

lemma isNontrivialWanderingDomain_iff {f : X → X} {D : Set X} :
    IsNontrivialWanderingDomain f D ↔
      IsOpenWanderingDomain f D ∧
        ¬ ∃ p ∈ Function.periodicPts f,
          (⋃ x ∈ D, omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) =
            Set.range fun n : ℕ ↦ f^[n] p :=
  Iff.rfl

/-- Every nontrivial wandering domain is a wandering domain. -/
theorem IsNontrivialWanderingDomain.isOpenWanderingDomain {f : X → X} {D : Set X}
    (hD : IsNontrivialWanderingDomain f D) : IsOpenWanderingDomain f D :=
  hD.1

private lemma image_omegaLimit_singleton_subset {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {e : A ≃ₜ B} {u : A → A} {v : B → B}
    (he : Function.Semiconj e u v) (a : A) :
    e '' omegaLimit Filter.atTop (fun n w ↦ u^[n] w) {a} ⊆
      omegaLimit Filter.atTop (fun n w ↦ v^[n] w) {e a} :=
  image_subset_iff.mpr <|
    mapsTo_omegaLimit {a} (mapsTo_singleton.mpr rfl)
      (fun n w ↦ (he.iterate_right n).eq w) e.continuous

private lemma image_omegaLimit_singleton_homeomorph {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) (x : X) :
    h '' omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} =
      omegaLimit Filter.atTop (fun n z ↦ g^[n] z) {h x} := by
  refine Subset.antisymm (image_omegaLimit_singleton_subset hconj x) fun y hy ↦ ?_
  have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
  refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
  simpa only [h.symm_apply_apply] using image_omegaLimit_singleton_subset hsymm (h x) ⟨y, hy, rfl⟩

private lemma isNontrivialWanderingDomain_image_of_homeomorph {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} (hD : IsNontrivialWanderingDomain f D) :
    IsNontrivialWanderingDomain g (h '' D) := by
  refine ⟨(isOpenWanderingDomain_image_homeomorph_iff hconj).mpr hD.1, ?_⟩
  rintro ⟨q, ⟨k, hk, hqper⟩, hqeq⟩
  apply hD.2
  have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
  refine ⟨h.symm q, ⟨k, hk, hqper.map hsymm⟩, ?_⟩
  apply (Set.image_eq_image h.injective).mp
  have hlhs : h '' (⋃ x ∈ D, omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) =
      ⋃ y ∈ h '' D, omegaLimit Filter.atTop (fun n z ↦ g^[n] z) {y} := by
    rw [biUnion_image, image_iUnion₂]
    exact iUnion₂_congr fun x _ ↦ image_omegaLimit_singleton_homeomorph hconj x
  have hrhs : h '' (Set.range fun n : ℕ ↦ f^[n] (h.symm q)) = Set.range fun n : ℕ ↦ g^[n] q := by
    ext y
    simp only [mem_image, mem_range]
    refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨f^[n] (h.symm q), ⟨n, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [(hconj.iterate_right n).eq, h.apply_symm_apply]⟩
    · rw [(hconj.iterate_right n).eq, h.apply_symm_apply, hn]
  rw [hlhs, hrhs, hqeq]

/-- Homeomorphism conjugacy invariance of `Dynamics.IsNontrivialWanderingDomain`. -/
theorem isNontrivialWanderingDomain_image_homeomorph_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} :
    IsNontrivialWanderingDomain g (h '' D) ↔ IsNontrivialWanderingDomain f D := by
  refine ⟨fun hD ↦ ?_, isNontrivialWanderingDomain_image_of_homeomorph hconj⟩
  have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
  rw [← h.toEquiv.symm_image_image D]
  exact isNontrivialWanderingDomain_image_of_homeomorph hsymm hD

end NontrivialWanderingDomain

/-! ### 3. Contracting wandering domains -/

section ContractingWanderingDomain

section PseudoEMetric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- A wandering domain $D \subseteq X$ in an extended pseudometric space is *contracting* for
$f : X \to X$ if the extended diameters `Metric.ediam (f^[n] '' D)` converge to $0$ as
$n \to \infty$ (avoiding Mathlib's totalized convention `Metric.diam = 0` on unbounded sets). -/
def IsContractingWanderingDomain (f : X → X) (D : Set X) : Prop :=
  IsOpenWanderingDomain f D ∧ Tendsto (fun n : ℕ ↦ Metric.ediam (f^[n] '' D)) atTop (𝓝 0)

/-- Definitional unfolding of `Dynamics.IsContractingWanderingDomain`. -/
lemma isContractingWanderingDomain_def (f : X → X) (D : Set X) :
    IsContractingWanderingDomain f D =
      (IsOpenWanderingDomain f D ∧ Tendsto (fun n : ℕ ↦ Metric.ediam (f^[n] '' D)) atTop (𝓝 0)) :=
  rfl

lemma isContractingWanderingDomain_iff {f : X → X} {D : Set X} :
    IsContractingWanderingDomain f D ↔
      IsOpenWanderingDomain f D ∧ Tendsto (fun n : ℕ ↦ Metric.ediam (f^[n] '' D)) atTop (𝓝 0) :=
  Iff.rfl

/-- Every contracting wandering domain is a wandering domain. -/
theorem IsContractingWanderingDomain.isOpenWanderingDomain {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) : IsOpenWanderingDomain f D :=
  hD.1

/-- The extended diameters `Metric.ediam (f^[n] '' D)` of a contracting wandering domain converge
to $0$ along `Filter.atTop`. -/
theorem IsContractingWanderingDomain.tendsto_ediam_zero {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) :
    Tendsto (fun n : ℕ ↦ Metric.ediam (f^[n] '' D)) atTop (𝓝 0) :=
  hD.2

/-- Pairwise extended-distance orbit synchronization on a contracting wandering domain: for any
$x, y \in D$, `edist (f^[n] x) (f^[n] y) → 0` as $n \to \infty$. -/
theorem IsContractingWanderingDomain.tendsto_edist_iterate_zero {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    Tendsto (fun n : ℕ ↦ edist (f^[n] x) (f^[n] y)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hD.tendsto_ediam_zero ε hε] with n hn
  exact (Metric.edist_le_ediam_of_mem (s := f^[n] '' D) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans hn

private lemma tendsto_ediam_image_zero_of_uniformContinuous {h : X → Y} (huc : UniformContinuous h)
    {A : ℕ → Set X} (hA : Tendsto (fun n ↦ Metric.ediam (A n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.ediam (h '' A n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := EMetric.uniformContinuous_iff_le.mp huc ε hε
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hA δ hδ] with n hn
  exact Metric.ediam_image_le_iff.mpr fun x hx y hy ↦
    hle (Metric.edist_le_of_ediam_le hx hy hn)

/-- Uniform-equivalence conjugacy invariance of `Dynamics.IsContractingWanderingDomain`. -/
theorem isContractingWanderingDomain_image_uniformEquiv_iff {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) {D : Set X} :
    IsContractingWanderingDomain g (e '' D) ↔ IsContractingWanderingDomain f D := by
  have hw := isOpenWanderingDomain_image_homeomorph_iff (h := e.toHomeomorph) hconj (D := D)
  refine ⟨fun ⟨hW, hd⟩ ↦ ⟨hw.mp hW, ?_⟩, fun ⟨hW, hd⟩ ↦ ⟨hw.mpr hW, ?_⟩⟩
  · have himg := tendsto_ediam_image_zero_of_uniformContinuous e.symm.uniformContinuous hd
    refine himg.congr fun n ↦ ?_
    rw [image_iterate_semiconj hconj n D]
    exact congrArg Metric.ediam (e.toEquiv.symm_image_image _)
  · refine (tendsto_ediam_image_zero_of_uniformContinuous e.uniformContinuous hd).congr fun n ↦ ?_
    exact congrArg Metric.ediam (image_iterate_semiconj hconj n D).symm

/-- On compact extended pseudometric spaces (in particular compact metric spaces), contracting
wandering domains are invariant under topological conjugacy by a homeomorphism $h : X \simeq_t Y$.
-/
theorem isContractingWanderingDomain_image_homeomorph_iff_of_compactSpace
    [CompactSpace X] [CompactSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} :
    IsContractingWanderingDomain g (h '' D) ↔ IsContractingWanderingDomain f D := by
  let e : X ≃ᵤ Y :=
    { toEquiv := h.toEquiv
      uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
      uniformContinuous_invFun := CompactSpace.uniformContinuous_of_continuous h.symm.continuous }
  exact isContractingWanderingDomain_image_uniformEquiv_iff (e := e) hconj

end PseudoEMetric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Real-diameter characterization of `Dynamics.IsContractingWanderingDomain` on a pseudometric
space, explicitly guarding Mathlib's convention `Metric.diam s = 0` on unbounded sets via eventual
boundedness `∀ᶠ n in atTop, Bornology.IsBounded (f^[n] '' D)`. -/
theorem isContractingWanderingDomain_iff_metric_diam {f : X → X} {D : Set X} :
    IsContractingWanderingDomain f D ↔
      IsOpenWanderingDomain f D ∧
        (∀ᶠ n in atTop, Bornology.IsBounded (f^[n] '' D)) ∧
        Tendsto (fun n : ℕ ↦ Metric.diam (f^[n] '' D)) atTop (𝓝 0) := by
  rw [isContractingWanderingDomain_iff]
  refine and_congr_right' ⟨fun hediam ↦ ?_, fun ⟨hbdd, hdiam⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · filter_upwards [hediam.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with n hn
      exact Metric.isBounded_iff_ediam_ne_top.mpr hn.ne
    · have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hediam
      rw [ENNReal.toReal_zero] at ht
      exact ht.congr fun _ ↦ rfl
  · have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Metric.diam (f^[n] '' D))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdiam
    refine hofReal.congr' ?_
    filter_upwards [hbdd] with n hn
    exact ENNReal.ofReal_toReal hn.ediam_ne_top

/-- On a compact pseudometric space, every subset is metrically bounded, so
`Dynamics.IsContractingWanderingDomain` is equivalent to `Dynamics.IsOpenWanderingDomain` together
with `Metric.diam (f^[n] '' D) → 0`. -/
theorem isContractingWanderingDomain_iff_metric_diam_of_compactSpace [CompactSpace X]
    {f : X → X} {D : Set X} :
    IsContractingWanderingDomain f D ↔
      IsOpenWanderingDomain f D ∧ Tendsto (fun n : ℕ ↦ Metric.diam (f^[n] '' D)) atTop (𝓝 0) := by
  rw [isContractingWanderingDomain_iff_metric_diam]
  have hbdd : ∀ᶠ n : ℕ in atTop, Bornology.IsBounded (f^[n] '' D) :=
    Eventually.of_forall fun n ↦ isCompact_univ.isBounded.subset (subset_univ _)
  exact and_congr_right' (and_iff_right hbdd)

/-- Pairwise real-distance orbit synchronization on a contracting wandering domain: for any
$x, y \in D$, `dist (f^[n] x) (f^[n] y) → 0` as $n \to \infty$. -/
theorem IsContractingWanderingDomain.tendsto_dist_iterate_zero {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0) := by
  obtain ⟨_, hbdd, hdiam⟩ := isContractingWanderingDomain_iff_metric_diam.mp hD
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hdiam
  filter_upwards [hbdd] with n hn
  exact Metric.dist_le_diam_of_mem hn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma omegaLimit_subset_of_tendsto_dist_zero {f : X → X} {x y : X}
    (hdist : Tendsto (fun n : ℕ ↦ dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) :
    omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} ⊆
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {y} := by
  intro z hz
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hz ⊢
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hf := hz (Metric.ball z (ε / 2)) (Metric.ball_mem_nhds z (half_pos hε))
  have he : ∀ᶠ n : ℕ in atTop, dist (f^[n] x) (f^[n] y) < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hdist (ε / 2) (half_pos hε)] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
  refine (hf.and_eventually he).mono fun n ⟨hnx, hnxy⟩ ↦ hball (Metric.mem_ball.mpr ?_)
  calc dist (f^[n] y) z
      ≤ dist (f^[n] y) (f^[n] x) + dist (f^[n] x) z := dist_triangle _ _ _
    _ = dist (f^[n] x) (f^[n] y) + dist (f^[n] x) z := by rw [dist_comm (f^[n] y)]
    _ < ε / 2 + ε / 2 := add_lt_add hnxy (Metric.mem_ball.mp hnx)
    _ = ε := add_halves ε

/-- Any two points $x, y \in D$ in a contracting wandering domain share the exact same pointwise
$\omega$-limit set. -/
theorem IsContractingWanderingDomain.omegaLimit_eq {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} =
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {y} :=
  Subset.antisymm
    (omegaLimit_subset_of_tendsto_dist_zero (hD.tendsto_dist_iterate_zero hx hy))
    (omegaLimit_subset_of_tendsto_dist_zero (hD.tendsto_dist_iterate_zero hy hx))

/-- For any base point $x_0 \in D$ in a contracting wandering domain $D$, the union
$\bigcup_{x \in D} \omega_f(x)$ collapses to the single $\omega$-limit set $\omega_f(x_0)$. -/
theorem IsContractingWanderingDomain.biUnion_omegaLimit_eq {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) {x₀ : X} (hx₀ : x₀ ∈ D) :
    (⋃ x ∈ D, omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x}) =
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x₀} := by
  refine Subset.antisymm (iUnion₂_subset fun x hx ↦ (hD.omegaLimit_eq hx hx₀).le) ?_
  exact subset_biUnion_of_mem (u := fun x ↦ omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x}) hx₀

end PseudoMetric

section CompactBirkhoffSync

variable {X E : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_cesaro_nonneg_zero {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  set M : ℝ := ∑ t ∈ Finset.range N₀, a t
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hn))
  have hsum_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, a t :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun t _ ↦ ha0 t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg,
    ← Finset.sum_range_add_sum_Ico a hnN₀, mul_add]
  have hhead : (n : ℝ)⁻¹ * M < ε / 2 := by
    have hgt : 2 * M / ε < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hnN₁)
    rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hmul : 2 * M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    linarith
  have htail : (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N₀ n, a t ≤ ε / 2 := by
    calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico N₀ n, a t
        ≤ (n : ℝ)⁻¹ * ∑ _t ∈ Finset.Ico N₀ n, (ε / 2) := by
          gcongr with t ht
          have hlt := hN₀ t (Finset.mem_Ico.mp ht).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 t)] at hlt
          exact hlt.le
      _ = (n : ℝ)⁻¹ * (((n - N₀ : ℕ) : ℝ) * (ε / 2)) := by simp
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (ε / 2)) := by
          gcongr
          exact Nat.cast_le.mpr (Nat.sub_le n N₀)
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  linarith

/-- On a compact pseudometric space, for any continuous observable $\varphi : C(X, E)$ into a real
seminormed space and any $x, y \in D$ in a contracting wandering domain $D$, the difference of
their Birkhoff averages converges to $0$. -/
theorem IsContractingWanderingDomain.tendsto_birkhoffAverage_sub_zero {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) (φ : C(X, E)) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    Tendsto (fun n ↦ birkhoffAverage ℝ f φ n x - birkhoffAverage ℝ f φ n y) atTop (𝓝 0) := by
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  have hdiff : Tendsto (fun t ↦ ‖φ (f^[t] x) - φ (f^[t] y)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hD.tendsto_dist_iterate_zero hx hy) δ hδ] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact hucδ ht
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_cesaro_nonneg_zero (fun _ ↦ norm_nonneg _) hdiff)
  rw [birkhoffAverage, birkhoffAverage, ← smul_sub, birkhoffSum, birkhoffSum,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- On a compact pseudometric space, any two points $x, y \in D$ in a contracting wandering domain
simultaneously belong or fail to belong to `birkhoffIrregularSet` $f$ $\varphi$ for every
continuous observable $\varphi : C(X, E)$. -/
theorem IsContractingWanderingDomain.mem_birkhoffIrregularSet_iff {f : X → X} {D : Set X}
    (hD : IsContractingWanderingDomain f D) (φ : C(X, E)) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    x ∈ birkhoffIrregularSet f φ ↔ y ∈ birkhoffIrregularSet f φ := by
  simp only [mem_birkhoffIrregularSet]
  refine forall_congr' fun α ↦ not_congr ⟨fun hxα ↦ ?_, fun hyα ↦ ?_⟩
  · simpa only [sub_zero, sub_sub_cancel] using
      hxα.sub (hD.tendsto_birkhoffAverage_sub_zero φ hx hy)
  · simpa only [zero_add, sub_add_cancel] using
      (hD.tendsto_birkhoffAverage_sub_zero φ hx hy).add hyα

end CompactBirkhoffSync

end ContractingWanderingDomain

/-! ### 4. Historic points and historic wandering domains -/

section HistoricPoints

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A point $x \in X$ is *historic* (or *Birkhoff irregular*) for $f : X \to X$ if there exists a
continuous real-valued observable $\varphi \in C(X, \mathbb{R})$ whose Birkhoff averages along the
forward orbit of $x$ fail to converge in $\mathbb{R}$. -/
def IsHistoricPt (f : X → X) (x : X) : Prop :=
  ∃ φ : C(X, ℝ), x ∈ birkhoffIrregularSet f φ

/-- Definitional unfolding of `Dynamics.IsHistoricPt`. -/
lemma isHistoricPt_def (f : X → X) (x : X) :
    IsHistoricPt f x = ∃ φ : C(X, ℝ), x ∈ birkhoffIrregularSet f φ :=
  rfl

lemma isHistoricPt_iff {f : X → X} {x : X} :
    IsHistoricPt f x ↔ ∃ φ : C(X, ℝ), x ∈ birkhoffIrregularSet f φ :=
  Iff.rfl

/-- Strict one-step invariance of historicity: $f(x)$ is historic for $f$ if and only if $x$ is
historic for $f$ (holding unconditionally for every self-map $f : X \to X$). -/
theorem isHistoricPt_apply_iff {f : X → X} {x : X} :
    IsHistoricPt f (f x) ↔ IsHistoricPt f x :=
  exists_congr fun _ ↦ mem_birkhoffIrregularSet_apply_iff

/-- Strict $k$-step iterate invariance of historicity: $f^{[k]}(x)$ is historic for $f$ if and only
if $x$ is historic for $f$. -/
theorem isHistoricPt_iterate_iff {f : X → X} (k : ℕ) {x : X} :
    IsHistoricPt f (f^[k] x) ↔ IsHistoricPt f x :=
  exists_congr fun _ ↦ mem_birkhoffIrregularSet_iterate_iff k

/-- No periodic point of $f : X \to X$ is historic. -/
theorem not_isHistoricPt_of_mem_periodicPts {f : X → X} {x : X} (hx : x ∈ Function.periodicPts f) :
    ¬ IsHistoricPt f x := by
  rintro ⟨φ, hφ⟩
  exact Set.disjoint_left.mp (disjoint_periodicPts_birkhoffIrregularSet f φ) hx hφ

/-- Pullback of `Dynamics.IsHistoricPt` along a continuous semiconjugacy $\pi : X \to Y$. -/
theorem IsHistoricPt.of_semiconj {π : X → Y} (hπ : Continuous π) {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj π f g) {x : X} (hx : IsHistoricPt g (π x)) :
    IsHistoricPt f x := by
  obtain ⟨ψ, hψ⟩ := hx
  refine ⟨ψ.comp ⟨π, hπ⟩, ?_⟩
  change x ∈ birkhoffIrregularSet f (ψ ∘ π)
  rwa [hconj.birkhoffIrregularSet_comp ψ, mem_preimage]

/-- Homeomorphism conjugacy invariance of `Dynamics.IsHistoricPt`. -/
theorem isHistoricPt_homeomorph_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {x : X} :
    IsHistoricPt g (h x) ↔ IsHistoricPt f x := by
  refine ⟨fun hx ↦ hx.of_semiconj h.continuous hconj, fun hx ↦ ?_⟩
  have hsymm : Function.Semiconj h.symm g f := hconj.inverse_left h.left_inv h.right_inv
  have hx' : IsHistoricPt f (h.symm (h x)) := by rwa [h.symm_apply_apply]
  exact hx'.of_semiconj h.symm.continuous hsymm

/-- Subsequence divergence criterion for `Dynamics.IsHistoricPt` via `birkhoffAverage`: if for some
$\varphi \in C(X, \mathbb{R})$ and two subsequences $N_1, N_2 \to \infty$ the Birkhoff averages at
$x$ converge to distinct limits $\alpha_1 \neq \alpha_2$, then $x$ is historic for $f$. -/
theorem isHistoricPt_of_subseq_tendsto_ne {f : X → X} {x : X} (φ : C(X, ℝ))
    {N₁ N₂ : ℕ → ℕ} (hN₁ : Tendsto N₁ atTop atTop) (hN₂ : Tendsto N₂ atTop atTop)
    {α₁ α₂ : ℝ}
    (h₁ : Tendsto (fun s ↦ birkhoffAverage ℝ f φ (N₁ s) x) atTop (𝓝 α₁))
    (h₂ : Tendsto (fun s ↦ birkhoffAverage ℝ f φ (N₂ s) x) atTop (𝓝 α₂))
    (hne : α₁ ≠ α₂) : IsHistoricPt f x :=
  ⟨φ, mem_birkhoffIrregularSet_of_subseq_tendsto_ne hN₁ hN₂ h₁ h₂ hne⟩

/-- Explicit Cesàro-sum subsequence divergence criterion for `Dynamics.IsHistoricPt`: if along two
subsequences $N_1, N_2 \to \infty$ the normalized finite sums
$(N_j(s))^{-1} \sum_{i=0}^{N_j(s)-1} \varphi(f^{[i]}(x))$ converge to distinct real limits, then
$x$ is historic for $f$. -/
theorem isHistoricPt_of_subseq_tendsto_sum_ne {f : X → X} {x : X} (φ : C(X, ℝ))
    {N₁ N₂ : ℕ → ℕ} (hN₁ : Tendsto N₁ atTop atTop) (hN₂ : Tendsto N₂ atTop atTop)
    {α₁ α₂ : ℝ}
    (h₁ : Tendsto (fun s ↦ (N₁ s : ℝ)⁻¹ * ∑ i ∈ Finset.range (N₁ s), φ (f^[i] x)) atTop (𝓝 α₁))
    (h₂ : Tendsto (fun s ↦ (N₂ s : ℝ)⁻¹ * ∑ i ∈ Finset.range (N₂ s), φ (f^[i] x)) atTop (𝓝 α₂))
    (hne : α₁ ≠ α₂) : IsHistoricPt f x := by
  refine isHistoricPt_of_subseq_tendsto_ne φ hN₁ hN₂ ?_ ?_ hne
  · exact h₁.congr fun s ↦ rfl
  · exact h₂.congr fun s ↦ rfl

/-- A subset $D \subseteq X$ is a *historic wandering domain* for $f : X \to X$ if $D$ is a
nontrivial wandering domain and every point $x \in D$ is historic for $f$. -/
def IsHistoricWanderingDomain (f : X → X) (D : Set X) : Prop :=
  IsNontrivialWanderingDomain f D ∧ ∀ x ∈ D, IsHistoricPt f x

/-- Definitional unfolding of `Dynamics.IsHistoricWanderingDomain`. -/
lemma isHistoricWanderingDomain_def (f : X → X) (D : Set X) :
    IsHistoricWanderingDomain f D =
      (IsNontrivialWanderingDomain f D ∧ ∀ x ∈ D, IsHistoricPt f x) :=
  rfl

lemma isHistoricWanderingDomain_iff {f : X → X} {D : Set X} :
    IsHistoricWanderingDomain f D ↔
      IsNontrivialWanderingDomain f D ∧ ∀ x ∈ D, IsHistoricPt f x :=
  Iff.rfl

/-- Every historic wandering domain is a nontrivial wandering domain. -/
theorem IsHistoricWanderingDomain.isNontrivialWanderingDomain {f : X → X} {D : Set X}
    (hD : IsHistoricWanderingDomain f D) : IsNontrivialWanderingDomain f D :=
  hD.1

/-- Every historic wandering domain is a wandering domain. -/
theorem IsHistoricWanderingDomain.isOpenWanderingDomain {f : X → X} {D : Set X}
    (hD : IsHistoricWanderingDomain f D) : IsOpenWanderingDomain f D :=
  hD.1.isOpenWanderingDomain

/-- Every point of a historic wandering domain is historic. -/
theorem IsHistoricWanderingDomain.isHistoricPt {f : X → X} {D : Set X}
    (hD : IsHistoricWanderingDomain f D) {x : X} (hx : x ∈ D) : IsHistoricPt f x :=
  hD.2 x hx

/-- Homeomorphism conjugacy invariance of `Dynamics.IsHistoricWanderingDomain`. -/
theorem isHistoricWanderingDomain_image_homeomorph_iff {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj h f g) {D : Set X} :
    IsHistoricWanderingDomain g (h '' D) ↔ IsHistoricWanderingDomain f D := by
  simp only [isHistoricWanderingDomain_iff, isNontrivialWanderingDomain_image_homeomorph_iff hconj,
    forall_mem_image, isHistoricPt_homeomorph_iff hconj]

end Topological

section OccupationCharacterization

/-- Empirical occupation subsequence divergence criterion on a Borel metric space: if along two
subsequences $N_1, N_2 \to \infty$ the empirical occupation probability measures
`MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (N_j s)` converge weakly to distinct Borel
probability measures $\nu_1 \neq \nu_2$, then $x$ is historic for $f$. -/
theorem isHistoricPt_of_subseq_tendsto_occupationProbMeasure_ne {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} {x : X}
    {N₁ N₂ : ℕ → ℕ} (hN₁ : Tendsto N₁ atTop atTop) (hN₂ : Tendsto N₂ atTop atTop)
    {ν₁ ν₂ : MeasureTheory.ProbabilityMeasure X}
    (h₁ : Tendsto (fun s ↦ MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (N₁ s))
      atTop (𝓝 ν₁))
    (h₂ : Tendsto (fun s ↦ MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (N₂ s))
      atTop (𝓝 ν₂))
    (hne : ν₁ ≠ ν₂) : IsHistoricPt f x := by
  have hex : ∃ g : X →ᵇ ℝ,
      ∫ z, g z ∂(ν₁ : MeasureTheory.Measure X) ≠ ∫ z, g z ∂(ν₂ : MeasureTheory.Measure X) := by
    by_contra! hall
    exact hne (MeasureTheory.ProbabilityMeasure.eq_of_forall_integral_eq hall)
  obtain ⟨g, hgne⟩ := hex
  have hN₁' : Tendsto (fun s ↦ N₁ s + 1) atTop atTop :=
    tendsto_atTop_mono (fun s ↦ Nat.le_succ (N₁ s)) hN₁
  have hN₂' : Tendsto (fun s ↦ N₂ s + 1) atTop atTop :=
    tendsto_atTop_mono (fun s ↦ Nat.le_succ (N₂ s)) hN₂
  have h_eq : ∀ T : ℕ,
      ∫ z, g z ∂(MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) T :
        MeasureTheory.Measure X) =
        birkhoffAverage ℝ f g.toContinuousMap (T + 1) x := fun T ↦ by
    rw [MeasureTheory.coe_occupationProbMeasure]
    exact MeasureTheory.integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (T + 1)
      g.continuous.stronglyMeasurable
  have hg₁ :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h₁ g).congr
      fun s ↦ h_eq (N₁ s)
  have hg₂ :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h₂ g).congr
      fun s ↦ h_eq (N₂ s)
  exact isHistoricPt_of_subseq_tendsto_ne g.toContinuousMap hN₁' hN₂' hg₁ hg₂ hgne

/-- **Weak-$*$ empirical occupation characterization of historic points**: on a compact Hausdorff
space $X$ equipped with its Borel $\sigma$-algebra (in particular any compact metric Borel space),
a point $x \in X$ is historic for $f : X \to X$ if and only if the empirical occupation probability
measures `MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (n + 1)` fail to converge weakly to
any Borel probability measure $\nu$ as $n \to \infty$. -/
theorem isHistoricPt_iff_not_exists_tendsto_occupationProbMeasure
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} {x : X} :
    IsHistoricPt f x ↔
      ¬ ∃ ν : MeasureTheory.ProbabilityMeasure X,
        Tendsto (fun n : ℕ ↦ MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (n + 1))
          atTop (𝓝 ν) := by
  rw [isHistoricPt_iff]
  simp only [mem_birkhoffIrregularSet_iff_not_exists]
  rw [← not_forall]
  refine not_congr ⟨fun hconv ↦ ?_, fun ⟨ν, hν⟩ φ ↦ ?_⟩
  · let u : ℕ → MeasureTheory.ProbabilityMeasure X :=
      fun n ↦ MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (n + 1)
    obtain ⟨ν, hcl⟩ : ∃ ν : MeasureTheory.ProbabilityMeasure X,
        ClusterPt ν (Filter.map u atTop) :=
      exists_clusterPt_of_compactSpace (Filter.map u atTop)
    refine ⟨ν, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
    obtain ⟨l, hl⟩ := hconv g.toContinuousMap
    have h_eq : (fun n : ℕ ↦ ∫ z, g z ∂(u n : MeasureTheory.Measure X)) =
        fun n : ℕ ↦ birkhoffAverage ℝ f g.toContinuousMap (n + 2) x := by
      ext n
      exact MeasureTheory.integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (n + 2)
        g.continuous.stronglyMeasurable
    have hl2 : Tendsto (fun n : ℕ ↦ ∫ z, g z ∂(u n : MeasureTheory.Measure X)) atTop (𝓝 l) := by
      rw [h_eq]
      exact (tendsto_add_atTop_iff_nat 2).mpr hl
    have hcont : Continuous (fun μ : MeasureTheory.ProbabilityMeasure X ↦
        ∫ z, g z ∂(μ : MeasureTheory.Measure X)) :=
      MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
    have hcl_int : ClusterPt (∫ z, g z ∂(ν : MeasureTheory.Measure X))
        (Filter.map (fun n ↦ ∫ z, g z ∂(u n : MeasureTheory.Measure X)) atTop) := by
      have hmap_eq : Filter.map (fun n ↦ ∫ z, g z ∂(u n : MeasureTheory.Measure X)) atTop =
          Filter.map (fun μ : MeasureTheory.ProbabilityMeasure X ↦
            ∫ z, g z ∂(μ : MeasureTheory.Measure X)) (Filter.map u atTop) :=
        (Filter.map_map (m := u)
          (m' := fun μ : MeasureTheory.ProbabilityMeasure X ↦
            ∫ z, g z ∂(μ : MeasureTheory.Measure X))).symm
      rw [hmap_eq]
      exact hcl.map hcont.continuousAt tendsto_map
    have heq : ∫ z, g z ∂(ν : MeasureTheory.Measure X) = l :=
      tendsto_nhds_unique' hcl_int inf_le_left (inf_le_right.trans hl2)
    rwa [heq]
  · let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
    have hg := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν g
    have h_eq : (fun n : ℕ ↦
        ∫ z, g z ∂(MeasureTheory.occupationProbMeasure (fun i ↦ f^[i] x) (n + 1) :
          MeasureTheory.Measure X)) =
        fun n : ℕ ↦ birkhoffAverage ℝ f φ (n + 2) x := by
      ext n
      exact MeasureTheory.integral_occupationMeasure_orbit_eq_birkhoffAverage f id x (n + 2)
        g.continuous.stronglyMeasurable
    rw [h_eq] at hg
    exact ⟨∫ z, g z ∂(ν : MeasureTheory.Measure X), (tendsto_add_atTop_iff_nat 2).mp hg⟩

end OccupationCharacterization

section AutomaticNontrivialityAndPropagation

private lemma birkhoffSum_periodic_orbit_eq {X : Type*} {f : X → X} {p : X} {k : ℕ}
    (hp : Function.IsPeriodicPt f k p) (φ : X → ℝ) (r : ℕ) :
    birkhoffSum f φ k (f^[r] p) = birkhoffSum f φ k p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 := birkhoffSum_succ_apply f φ k (f^[r] p)
    have h2 := birkhoffSum_succ_apply' f φ k (f^[r] p)
    have hper : f^[k] (f^[r] p) = f^[r] p := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp.eq]
    rw [hper] at h1
    linarith

/-- On a compact topological space $X$, if $f : X \to X$ is continuous and the $\omega$-limit set
of $x \in X$ is contained in the forward orbit of a periodic point $p \in \mathrm{Per}(f)$, then
$x$ is not historic for $f$ (every continuous observable's Birkhoff averages at $x$ converge to the
periodic-orbit average at $p$). -/
theorem not_isHistoricPt_of_omegaLimit_subset_periodic_orbit {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) {p x : X} (hp : p ∈ Function.periodicPts f)
    (hω : omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} ⊆ Set.range fun n : ℕ ↦ f^[n] p) :
    ¬ IsHistoricPt f x := by
  obtain ⟨k, hk, hper⟩ := hp
  rintro ⟨φ, hxφ⟩
  apply hxφ (birkhoffAverage ℝ f φ k p)
  set α : ℝ := birkhoffAverage ℝ f φ k p
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Ψ : X → ℝ := fun z ↦ birkhoffAverage ℝ f φ k z
  have hΨ_cont : Continuous Ψ := by
    unfold Ψ birkhoffAverage birkhoffSum
    simp only [smul_eq_mul]
    have hsum_cont : Continuous (fun z : X ↦ ∑ j ∈ Finset.range k, φ (f^[j] z)) := by
      fun_prop
    exact continuous_const.mul hsum_cont
  let U : Set X := Ψ ⁻¹' Metric.ball α (ε / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hΨ_cont
  have hω_sub : omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} ⊆ U := by
    refine hω.trans ?_
    rintro _ ⟨r, rfl⟩
    change dist (birkhoffAverage ℝ f φ k (f^[r] p)) α < ε / 2
    have heq : birkhoffAverage ℝ f φ k (f^[r] p) = α := by
      simp only [α, birkhoffAverage, birkhoffSum_periodic_orbit_eq hper φ r]
    rw [heq, dist_self]
    exact half_pos hε
  have hev := eventually_mapsTo_of_isOpen_of_omegaLimit_subset Filter.atTop
    (fun n y ↦ f^[n] y) {x} hU_open hω_sub
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
  set M : ℝ := ‖g‖ + |α|
  have hM_nonneg : 0 ≤ M := by positivity
  have hterm_le : ∀ z : X, |φ z - α| ≤ M := fun z ↦
    (abs_sub _ _).trans (add_le_add (g.norm_coe_le_norm z) le_rfl)
  set C : ℝ := (N₀ : ℝ) * M + (k : ℝ) * M
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (max N₀ N₁) 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hn)
  have hnN₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hn)
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hn))
  let m : ℕ := (n - N₀) / k
  let r : ℕ := (n - N₀) % k
  have hn_decomp : n = N₀ + k * m + r := by
    dsimp only [m, r]
    have hdiv := Nat.div_add_mod (n - N₀) k
    omega
  have hr_lt : r < k := Nat.mod_lt (n - N₀) hk
  have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : k * m ≤ n)
  have hsum_decomp :
      birkhoffSum f (fun z ↦ φ z - α) n x =
        birkhoffSum f (fun z ↦ φ z - α) N₀ x +
        (∑ s ∈ Finset.range m, birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x)) +
        birkhoffSum f (fun z ↦ φ z - α) r (f^[N₀ + k * m] x) := by
    conv_lhs => rw [hn_decomp]
    rw [birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
    congr 1
    congr 1
    clear hn_decomp hkm_le
    induction m with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, birkhoffSum_add_right_apply, Finset.sum_range_succ, ih,
        ← Function.iterate_add_apply, Nat.add_comm (k * q) N₀]
  have hhead_le : |birkhoffSum f (fun z ↦ φ z - α) N₀ x| ≤ (N₀ : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range N₀, |φ (f^[i] x) - α|
        ≤ ∑ _i ∈ Finset.range N₀, M := Finset.sum_le_sum fun i _ ↦ hterm_le (f^[i] x)
      _ = (N₀ : ℝ) * M := by simp
  have hrem_le : |birkhoffSum f (fun z ↦ φ z - α) r (f^[N₀ + k * m] x)| ≤ (k : ℝ) * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range r, |φ (f^[i] (f^[N₀ + k * m] x)) - α|
        ≤ ∑ _i ∈ Finset.range r, M := Finset.sum_le_sum fun i _ ↦ hterm_le _
      _ = (r : ℝ) * M := by simp
      _ ≤ (k : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) hM_nonneg
  have hblocks_le :
      |∑ s ∈ Finset.range m, birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x)| ≤
        (n : ℝ) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ Finset.range m, |birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x)|
        ≤ ∑ _s ∈ Finset.range m, (k : ℝ) * (ε / 2) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hmemU : f^[N₀ + k * s] x ∈ U :=
            hN₀ (N₀ + k * s) (Nat.le_add_right N₀ (k * s)) (mem_singleton x)
          have hball : |birkhoffAverage ℝ f φ k (f^[N₀ + k * s] x) - α| < ε / 2 := by
            simpa only [U, mem_preimage, Metric.mem_ball, Real.dist_eq] using hmemU
          have hsum_eq : birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x) =
              (k : ℝ) * (birkhoffAverage ℝ f φ k (f^[N₀ + k * s] x) - α) := by
            rw [mul_sub, mul_birkhoffAverage_eq_birkhoffSum f (⇑φ) hk_pos.ne',
              show (fun z ↦ φ z - α) = (φ : X → ℝ) - fun _ ↦ α from rfl, birkhoffSum_sub_apply,
              birkhoffSum_const_apply, nsmul_eq_mul]
          rw [hsum_eq, abs_mul, abs_of_pos hk_pos]
          exact mul_le_mul_of_nonneg_left hball.le hk_pos.le
      _ = (m : ℝ) * ((k : ℝ) * (ε / 2)) := by simp
      _ = ((k : ℝ) * (m : ℝ)) * (ε / 2) := by ring
      _ ≤ (n : ℝ) * (ε / 2) := mul_le_mul_of_nonneg_right hkm_le (half_pos hε).le
  have havg_eq : birkhoffAverage ℝ f φ n x - α =
      (n : ℝ)⁻¹ * birkhoffSum f (fun z ↦ φ z - α) n x := by
    rw [show (fun z ↦ φ z - α) = (φ : X → ℝ) - fun _ ↦ α from rfl, birkhoffSum_sub_apply,
      birkhoffSum_const_apply, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne',
      birkhoffAverage, smul_eq_mul]
  have hC_div : (n : ℝ)⁻¹ * C < ε / 2 := by
    have hgt : 2 * C / ε < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr hnN₁)
    rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hmul : 2 * C < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.dist_eq, havg_eq, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have htot : |birkhoffSum f (fun z ↦ φ z - α) n x| ≤ C + (n : ℝ) * (ε / 2) := by
    rw [hsum_decomp]
    calc |birkhoffSum f (fun z ↦ φ z - α) N₀ x +
            (∑ s ∈ Finset.range m, birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x)) +
            birkhoffSum f (fun z ↦ φ z - α) r (f^[N₀ + k * m] x)|
        ≤ |birkhoffSum f (fun z ↦ φ z - α) N₀ x| +
            |∑ s ∈ Finset.range m, birkhoffSum f (fun z ↦ φ z - α) k (f^[N₀ + k * s] x)| +
            |birkhoffSum f (fun z ↦ φ z - α) r (f^[N₀ + k * m] x)| := by
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (N₀ : ℝ) * M + (n : ℝ) * (ε / 2) + (k : ℝ) * M :=
          add_le_add (add_le_add hhead_le hblocks_le) hrem_le
      _ = C + (n : ℝ) * (ε / 2) := by simp only [C]; ring
  calc (n : ℝ)⁻¹ * |birkhoffSum f (fun z ↦ φ z - α) n x|
      ≤ (n : ℝ)⁻¹ * (C + (n : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * C + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- On a compact topological space, any wandering domain $D$ for a continuous map $f : X \to X$
containing at least one historic point $x_0 \in D$ is automatically a nontrivial wandering domain.
-/
theorem IsOpenWanderingDomain.isNontrivialWanderingDomain_of_exists_isHistoricPt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) {D : Set X}
    (hD : IsOpenWanderingDomain f D) (hex : ∃ x₀ ∈ D, IsHistoricPt f x₀) :
    IsNontrivialWanderingDomain f D := by
  obtain ⟨x₀, hx₀, hh₀⟩ := hex
  refine ⟨hD, ?_⟩
  rintro ⟨p, hp, hω_eq⟩
  have hsub : omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x₀} ⊆
      Set.range fun n : ℕ ↦ f^[n] p :=
    hω_eq ▸ subset_biUnion_of_mem (u := fun x ↦ omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) hx₀
  exact not_isHistoricPt_of_omegaLimit_subset_periodic_orbit hf hp hsub hh₀

/-- **Automatic nontriviality of historic wandering domains**: on a compact topological space
(in particular any compact metric space), if $f : X \to X$ is continuous, $D$ is a wandering
domain, and every point of $D$ is historic for $f$, then $D$ is automatically a nontrivial
wandering domain. -/
theorem IsOpenWanderingDomain.isNontrivialWanderingDomain_of_forall_isHistoricPt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) {D : Set X}
    (hD : IsOpenWanderingDomain f D) (hh : ∀ x ∈ D, IsHistoricPt f x) :
    IsNontrivialWanderingDomain f D := by
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  exact hD.isNontrivialWanderingDomain_of_exists_isHistoricPt hf ⟨x₀, hx₀, hh x₀ hx₀⟩

/-- On a compact topological space, a wandering domain $D$ for a continuous map $f : X \to X$ all
of whose points are historic is a historic wandering domain. -/
theorem IsOpenWanderingDomain.isHistoricWanderingDomain_of_forall_isHistoricPt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) {D : Set X}
    (hD : IsOpenWanderingDomain f D) (hh : ∀ x ∈ D, IsHistoricPt f x) :
    IsHistoricWanderingDomain f D :=
  ⟨hD.isNontrivialWanderingDomain_of_forall_isHistoricPt hf hh, hh⟩

/-- On a compact pseudometric space, any two points $x, y \in D$ in a contracting wandering domain
have the same historicity status. -/
theorem IsContractingWanderingDomain.isHistoricPt_iff {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {f : X → X} {D : Set X} (hD : IsContractingWanderingDomain f D)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    IsHistoricPt f x ↔ IsHistoricPt f y :=
  exists_congr fun φ ↦ hD.mem_birkhoffIrregularSet_iff φ hx hy

/-- **Contracting historic propagation**: on a compact pseudometric space (in particular any
compact metric space), if $f : X \to X$ is continuous and $D \subseteq X$ is a contracting
wandering domain containing at least one historic point $x_0 \in D$, then $D$ is a historic
wandering domain. -/
theorem IsContractingWanderingDomain.isHistoricWanderingDomain_of_exists_isHistoricPt {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) {D : Set X}
    (hD : IsContractingWanderingDomain f D) (hex : ∃ x₀ ∈ D, IsHistoricPt f x₀) :
    IsHistoricWanderingDomain f D := by
  obtain ⟨x₀, hx₀, hh₀⟩ := hex
  exact hD.isOpenWanderingDomain.isHistoricWanderingDomain_of_forall_isHistoricPt hf
    fun x hx ↦ (hD.isHistoricPt_iff hx hx₀).mpr hh₀

end AutomaticNontrivialityAndPropagation

end HistoricPoints

/-! ### 5. Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma iterate_add_one_real (n : ℕ) (x : ℝ) :
    (fun y : ℝ ↦ y + 1)^[n] x = x + (n : ℝ) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Positive `[Nontrivial]` witness for `Dynamics.IsOpenWanderingDomain`: on $\mathbb{R}$, the open
unit interval $(0, 1)$ is a wandering domain for unit translation $x \mapsto x + 1$. -/
theorem isOpenWanderingDomain_Ioo_add_one_real :
    IsOpenWanderingDomain (fun x : ℝ ↦ x + 1) (Set.Ioo 0 1) := by
  refine ⟨isOpen_Ioo, isConnected_Ioo zero_lt_one, fun ⦃i j⦄ hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  refine disjoint_left.mpr ?_
  rintro _ ⟨x₁, ⟨hx₁0, hx₁1⟩, rfl⟩ ⟨x₂, ⟨hx₂0, hx₂1⟩, heq⟩
  rw [iterate_add_one_real, iterate_add_one_real] at heq
  have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
  linarith

/-- Negative `[Nontrivial]` witness for `Dynamics.IsOpenWanderingDomain`: on $\mathbb{R}$,
`Set.univ` is open and connected yet not a wandering domain for $x \mapsto x + 1$. -/
theorem not_isOpenWanderingDomain_univ_add_one_real :
    ¬ IsOpenWanderingDomain (fun x : ℝ ↦ x + 1) (Set.univ : Set ℝ) := by
  intro h
  have hdisj := h.disjoint_iterate_image (by decide : 0 ≠ 1)
  have h0 : (0 : ℝ) ∈ (fun x : ℝ ↦ x + 1)^[0] '' Set.univ := ⟨0, mem_univ 0, rfl⟩
  have h1 : (0 : ℝ) ∈ (fun x : ℝ ↦ x + 1)^[1] '' Set.univ :=
    ⟨-1, mem_univ (-1), by norm_num⟩
  exact disjoint_left.mp hdisj h0 h1

/-- Negative `[Nontrivial]` witness for `Dynamics.IsContractingWanderingDomain` among wandering
domains: $(0, 1) \subseteq \mathbb{R}$ is a wandering domain for $x \mapsto x + 1$ whose iterate
diameters remain bounded away from $0$, so it is not contracting. -/
theorem not_isContractingWanderingDomain_Ioo_add_one_real :
    ¬ IsContractingWanderingDomain (fun x : ℝ ↦ x + 1) (Set.Ioo 0 1) := by
  intro h
  have hd := h.tendsto_dist_iterate_zero
    (x := (1 / 4 : ℝ)) (y := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hconst : (fun n : ℕ ↦ dist ((fun z : ℝ ↦ z + 1)^[n] (1 / 4))
      ((fun z : ℝ ↦ z + 1)^[n] (3 / 4))) = fun _ ↦ (1 / 2 : ℝ) := by
    ext n
    rw [iterate_add_one_real, iterate_add_one_real, Real.dist_eq]
    norm_num
  rw [hconst] at hd
  have heq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hd tendsto_const_nhds
  norm_num at heq

/-- Positive `[Nontrivial]` witness for `Dynamics.IsNontrivialWanderingDomain`: on $\mathbb{R}$,
$(0, 1)$ is a nontrivial wandering domain for $x \mapsto x + 1$. -/
theorem isNontrivialWanderingDomain_Ioo_add_one_real :
    IsNontrivialWanderingDomain (fun x : ℝ ↦ x + 1) (Set.Ioo 0 1) := by
  refine ⟨isOpenWanderingDomain_Ioo_add_one_real, ?_⟩
  rintro ⟨p, ⟨k, hk, hper⟩, _⟩
  have heq : p + (k : ℝ) = p := by simpa only [Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_add_one_real] using hper
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  linarith

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHistoricWanderingDomain`: on $\mathbb{R}$,
$(0, 1)$ is a historic wandering domain for $x \mapsto x + 1$ (every forward orbit's Birkhoff
averages under $\mathrm{id}_{\mathbb{R}}$ diverge to $+\infty$). -/
theorem isHistoricWanderingDomain_Ioo_add_one_real :
    IsHistoricWanderingDomain (fun x : ℝ ↦ x + 1) (Set.Ioo 0 1) := by
  refine ⟨isNontrivialWanderingDomain_Ioo_add_one_real, fun x _ ↦ ⟨ContinuousMap.id ℝ, ?_⟩⟩
  rw [mem_birkhoffIrregularSet]
  intro α hα
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|α| + |x| + 1))
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hα (1 / 2) (by norm_num)
  let K : ℕ := max N M₀
  have hK_gt : 2 * (|α| + |x| + 1) < K := hN.trans_le (Nat.cast_le.mpr (le_max_left N M₀))
  have h2K_ge : M₀ ≤ 2 * (K + 1) := by
    have := le_max_right N M₀
    omega
  have hclose := hM₀ (2 * (K + 1)) h2K_ge
  rw [Real.dist_eq] at hclose
  have hgeK : |α| + 1 ≤
      birkhoffAverage ℝ (fun y : ℝ ↦ y + 1) (ContinuousMap.id ℝ) (2 * (K + 1)) x := by
    have hsum_ge : (2 * (K + 1 : ℝ)) * (|α| + 1) ≤
        birkhoffSum (fun y : ℝ ↦ y + 1) (ContinuousMap.id ℝ) (2 * (K + 1)) x := by
      rw [birkhoffSum, ← Finset.sum_range_add_sum_Ico _ (by omega : K + 1 ≤ 2 * (K + 1))]
      have h1 : -((K : ℝ) + 1) * |x| ≤
          ∑ i ∈ Finset.range (K + 1), (ContinuousMap.id ℝ) ((fun y : ℝ ↦ y + 1)^[i] x) := by
        calc -((K : ℝ) + 1) * |x|
            = ∑ _i ∈ Finset.range (K + 1), (-|x|) := by simp [Finset.sum_const]; ring
          _ ≤ ∑ i ∈ Finset.range (K + 1), (x + (i : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              linarith [neg_abs_le x, Nat.cast_nonneg (α := ℝ) i]
          _ = ∑ i ∈ Finset.range (K + 1),
                (ContinuousMap.id ℝ) ((fun y : ℝ ↦ y + 1)^[i] x) :=
              Finset.sum_congr rfl fun i _ ↦ by simp [iterate_add_one_real]
      have h2 : ((K : ℝ) + 1) * (x + (K : ℝ) + 1) ≤
          ∑ i ∈ Finset.Ico (K + 1) (2 * (K + 1)),
            (ContinuousMap.id ℝ) ((fun y : ℝ ↦ y + 1)^[i] x) := by
        calc ((K : ℝ) + 1) * (x + (K : ℝ) + 1)
            = ∑ _i ∈ Finset.Ico (K + 1) (2 * (K + 1)), (x + (K : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              have hcard : 2 * (K + 1) - (K + 1) = K + 1 := by omega
              rw [hcard, Nat.cast_add, Nat.cast_one]
          _ ≤ ∑ i ∈ Finset.Ico (K + 1) (2 * (K + 1)),
                (ContinuousMap.id ℝ) ((fun y : ℝ ↦ y + 1)^[i] x) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              simp only [ContinuousMap.id_apply, iterate_add_one_real]
              have hi_ge : (K : ℝ) + 1 ≤ (i : ℝ) := by
                exact_mod_cast (Finset.mem_Ico.mp hi).1
              linarith
      nlinarith [neg_abs_le x]
    have h2K_pos : (0 : ℝ) < (2 * (K + 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [birkhoffAverage, smul_eq_mul, le_inv_mul_iff₀ h2K_pos]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hsum_ge
  linarith [le_abs_self α, (abs_lt.mp hclose).2]

/-- The squaring map $x \mapsto x^2$ on the compact unit interval `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalSq (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 ^ 2, sq_nonneg x.1, pow_le_one₀ x.2.1 x.2.2⟩

/-- Definitional unfolding of `Dynamics.unitIntervalSq`. -/
lemma unitIntervalSq_def (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalSq x = ⟨x.1 ^ 2, sq_nonneg x.1, pow_le_one₀ x.2.1 x.2.2⟩ :=
  rfl

@[simp, grind =]
lemma coe_unitIntervalSq (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalSq x : ℝ) = x.1 ^ 2 :=
  rfl

private lemma coe_iterate_unitIntervalSq (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ((unitIntervalSq^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) = x.1 ^ (2 ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_unitIntervalSq, ih, ← pow_mul, pow_succ]

private lemma isOpenWanderingDomain_Ioo_unitIntervalSq :
    IsOpenWanderingDomain unitIntervalSq
      (Set.Ioo ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) := by
  set a : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  set b : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpre : Set.Ioo a b = (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' Set.Ioo (1 / 4) (1 / 2) := by
    ext x
    rfl
  have hopen : IsOpen (Set.Ioo a b) := by
    rw [hpre]
    exact isOpen_Ioo.preimage continuous_subtype_val
  have himg : Set.projIcc (0 : ℝ) 1 zero_le_one '' Set.Ioo (1 / 4) (1 / 2) = Set.Ioo a b := by
    ext x
    simp only [mem_image, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ⟨x.1, ⟨hx1, hx2⟩, ?_⟩⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [Set.projIcc_of_mem zero_le_one ht_mem]
      exact ⟨ht1, ht2⟩
    · exact Set.projIcc_val zero_le_one x
  have hconn : IsConnected (Set.Ioo a b) := by
    rw [← himg]
    exact (isConnected_Ioo (by norm_num : (1 / 4 : ℝ) < 1 / 2)).image _
      continuous_projIcc.continuousOn
  refine ⟨hopen, hconn, fun ⦃i j⦄ hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  refine disjoint_left.mpr ?_
  rintro _ ⟨x₁, ⟨hx₁a, hx₁b⟩, rfl⟩ ⟨x₂, ⟨_, hx₂b⟩, heq⟩
  have hval := congrArg Subtype.val heq
  rw [coe_iterate_unitIntervalSq, coe_iterate_unitIntervalSq] at hval
  have hx₁_gt : ((1 / 2 : ℝ) ^ 2) ^ (2 ^ i) < x₁.1 ^ (2 ^ i) := by
    have h14 : (1 / 2 : ℝ) ^ 2 < x₁.1 := by
      change (1 / 4 : ℝ) < x₁.1 at hx₁a
      linarith
    exact pow_lt_pow_left₀ h14 (by positivity) (pow_ne_zero i (by decide))
  have hx₂_lt : x₂.1 ^ (2 ^ j) < (1 / 2 : ℝ) ^ (2 ^ j) :=
    pow_lt_pow_left₀ hx₂b x₂.2.1 (pow_ne_zero j (by decide))
  have hpow_le : (1 / 2 : ℝ) ^ (2 ^ j) ≤ ((1 / 2 : ℝ) ^ 2) ^ (2 ^ i) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.pow_le_pow_right (by norm_num) hlt)
  linarith

/-- Positive `[Nontrivial]` witness for `Dynamics.IsContractingWanderingDomain`: on the compact
unit interval $[0, 1]$, $(1/4, 1/2)$ is a contracting wandering domain for $x \mapsto x^2$. -/
theorem isContractingWanderingDomain_Ioo_unitIntervalSq :
    IsContractingWanderingDomain unitIntervalSq
      (Set.Ioo ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [isContractingWanderingDomain_iff_metric_diam_of_compactSpace]
  refine ⟨isOpenWanderingDomain_Ioo_unitIntervalSq, ?_⟩
  refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨x, ⟨_, hxb⟩, rfl⟩ _ ⟨y, ⟨_, hyb⟩, rfl⟩
  rw [Subtype.dist_eq, Real.dist_eq, coe_iterate_unitIntervalSq, coe_iterate_unitIntervalSq]
  have hn_le : n ≤ 2 ^ n := (Nat.lt_pow_self (by norm_num)).le
  have hx_le : x.1 ^ (2 ^ n) ≤ (1 / 2 : ℝ) ^ n :=
    (pow_le_pow_left₀ x.2.1 hxb.le (2 ^ n)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le)
  have hy_le : y.1 ^ (2 ^ n) ≤ (1 / 2 : ℝ) ^ n :=
    (pow_le_pow_left₀ y.2.1 hyb.le (2 ^ n)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_le)
  have hx_nonneg : 0 ≤ x.1 ^ (2 ^ n) := pow_nonneg x.2.1 _
  have hy_nonneg : 0 ≤ y.1 ^ (2 ^ n) := pow_nonneg y.2.1 _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsNontrivialWanderingDomain`: on $[0, 1]$ under
$x \mapsto x^2$, the contracting wandering domain $(1/4, 1/2)$ has $\omega$-limit union equal to
the fixed-point orbit $\{0\}$, so it is not a nontrivial wandering domain. -/
theorem not_isNontrivialWanderingDomain_Ioo_unitIntervalSq :
    ¬ IsNontrivialWanderingDomain unitIntervalSq
      (Set.Ioo ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro h
  apply h.2
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hp₀_fix : Function.IsFixedPt unitIntervalSq p₀ := by
    ext
    simp [p₀]
  refine ⟨p₀, ⟨1, zero_lt_one, hp₀_fix⟩, ?_⟩
  have hrange : (Set.range fun n : ℕ ↦ unitIntervalSq^[n] p₀) = {p₀} := by
    ext z
    simp only [mem_range, mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hp₀_fix.iterate n, fun hz ↦ ⟨0, hz.symm⟩⟩
  rw [hrange]
  have hω_single : ∀ x ∈ Set.Ioo (⟨1 / 4, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
      ⟨1 / 2, by norm_num, by norm_num⟩,
      omegaLimit Filter.atTop (fun n y ↦ unitIntervalSq^[n] y) {x} = {p₀} := fun x ⟨_, hxb⟩ ↦ by
    have htend : Tendsto (fun n : ℕ ↦ unitIntervalSq^[n] x) atTop (𝓝 p₀) := by
      refine tendsto_subtype_rng.mpr ?_
      refine squeeze_zero (fun n ↦ (unitIntervalSq^[n] x).2.1) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      change ((unitIntervalSq^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) ≤ (1 / 2 : ℝ) ^ n
      rw [coe_iterate_unitIntervalSq]
      exact (pow_le_pow_left₀ x.2.1 hxb.le (2 ^ n)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by norm_num)).le)
    ext q
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
    refine ⟨fun hcl ↦ tendsto_nhds_unique' hcl inf_le_left (inf_le_right.trans htend), ?_⟩
    rintro rfl
    exact ClusterPt.of_le_nhds htend
  refine Subset.antisymm (iUnion₂_subset fun x hx ↦ (hω_single x hx).le) ?_
  have hx₀ : (⟨3 / 8, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      Set.Ioo ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩ :=
    ⟨by change (1 / 4 : ℝ) < 3 / 8; norm_num, by change (3 / 8 : ℝ) < 1 / 2; norm_num⟩
  exact (hω_single _ hx₀).ge.trans
    (subset_biUnion_of_mem
      (u := fun x ↦ omegaLimit Filter.atTop (fun n y ↦ unitIntervalSq^[n] y) {x}) hx₀)

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHistoricWanderingDomain`: on $[0, 1]$ under
$x \mapsto x^2$, the contracting wandering domain $(1/4, 1/2)$ is not a historic wandering domain.
-/
theorem not_isHistoricWanderingDomain_Ioo_unitIntervalSq :
    ¬ IsHistoricWanderingDomain unitIntervalSq
      (Set.Ioo ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩) :=
  fun h ↦ not_isNontrivialWanderingDomain_Ioo_unitIntervalSq h.isNontrivialWanderingDomain

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHistoricPt` on the compact metric full shift
$\mathbb{N} \to \mathrm{Bool}$ (`Dynamics.oneSidedShiftMetricSpace`): there exists a sequence that
is historic under `Dynamics.oneSidedShift`. -/
theorem exists_isHistoricPt_oneSidedShift_bool :
    ∃ s : ℕ → Bool, IsHistoricPt (oneSidedShift (A := Bool)) s := by
  obtain ⟨s, hs⟩ := exists_mem_birkhoffIrregularSet_shift_bool
  let φ : C(ℕ → Bool, ℝ) :=
    ⟨fun x ↦ if x 0 then (1 : ℝ) else 0,
      (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (continuous_apply 0)⟩
  exact ⟨s, φ, hs⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHistoricPt` on the compact metric full shift
$\mathbb{N} \to \mathrm{Bool}$: the constant `false` sequence is fixed by `Dynamics.oneSidedShift`
and therefore not historic. -/
theorem not_isHistoricPt_oneSidedShift_const_false :
    ¬ IsHistoricPt (oneSidedShift (A := Bool)) (fun _ : ℕ ↦ false) :=
  not_isHistoricPt_of_mem_periodicPts ⟨1, zero_lt_one, rfl⟩

end Witnesses

end Dynamics
