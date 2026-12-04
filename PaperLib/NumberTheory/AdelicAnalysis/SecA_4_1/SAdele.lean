/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.Support
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The $S$-adele ring, $S$-idele group, and $S$-unit box

For a number field $F$ and a finite set $S$ of finite places of $F$ (elements of
`IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)`), this file sets up the
$S$-adele ring
$$
A_{F, S} = F_\infty \times \prod_{v \in S} F_v
$$
and its unit group $\mathrm{GL}_1(A_{F, S}) = A_{F, S}^\times$, together with:

1. The archimedean hypercube $Q = \{x \in F_\infty : |x_w|_w \le 1 \ \forall w \mid \infty\}$,
   the $S$-unit box $Q \times \prod_{v \in S} \mathcal{O}_{F_v}$, and its indicator function $u$,
   along with compactness, closedness, nonempty interior, compact support, and Borel measurability.
2. The diagonal embeddings of $F$, $F^\times$, and the $S$-unit group $\mathcal{O}_{F, S}^\times$.
3. The $S$-idelic norm $|\cdot|_{F, S} : A_{F, S}^\times \to \mathbb{R}_{>0}$, its continuous
   diagonal section $\tau : \mathbb{R}_{>0} \to A_{F, S}^\times$ placing $t^{1/[F:\mathbb{Q}]}$ at
   every infinite place and $1$ at every place in $S$, and the continuous logarithm homomorphism
   $L_S : A_{F, S}^\times \to \mathbb{R}^{\infty_F \sqcup S}$.
4. Compact-subset domination by an $S$-idele into the $S$-unit box, and the projection bridge from
   `TauCeti.GlobalNumberFields.sIdeles` together with the full adele box
   $Q \times \prod_{v < \infty} \mathcal{O}_{F_v}$.

## Main declarations

* `NumberField.AdelicAnalysis.SAdeleRing`, `NumberField.AdelicAnalysis.SIdeleGroup`:
  the $S$-adele ring $A_{F, S}$ and $S$-idele group $A_{F, S}^\times$.
* `NumberField.AdelicAnalysis.archHypercube`, `NumberField.AdelicAnalysis.sUnitBox`,
  `NumberField.AdelicAnalysis.sUnitBoxIndicator`: the archimedean hypercube, the $S$-unit box,
  and its indicator function.
* `NumberField.AdelicAnalysis.sAdeleEmbedding`, `NumberField.AdelicAnalysis.sIdeleEmbedding`,
  `NumberField.AdelicAnalysis.sUnitEmbedding`: diagonal embeddings of $F$, $F^\times$, and
  $\mathcal{O}_{F, S}^\times$.
* `NumberField.AdelicAnalysis.sIdeleNorm`, `NumberField.AdelicAnalysis.sIdeleDiagonalSection`,
  `NumberField.AdelicAnalysis.sIdeleLog`: the $S$-idelic norm, diagonal norm section, and
  logarithm map.
* `NumberField.AdelicAnalysis.exists_sIdele_mul_subset_sUnitBox`: every compact subset of
  $A_{F, S}$ can be scaled into the $S$-unit box by an $S$-idele.
* `NumberField.AdelicAnalysis.sIdelesToSIdeleGroup`, `NumberField.AdelicAnalysis.fullAdeleBox`,
  `NumberField.AdelicAnalysis.fullAdeleBoxIndicator`: bridge to full $S$-ideles and the full
  adelic unit box.
-/

public section

namespace NumberField.AdelicAnalysis

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open scoped NNReal NumberField.AdeleRing

section Archimedean

variable (F : Type*) [Field F]

/-! ### The archimedean hypercube -/

/-- The archimedean hypercube $Q = \{x \in F_\infty : |x_w|_w \le 1 \ \forall w \mid \infty\}$. -/
noncomputable def archHypercube : Set (InfiniteAdeleRing F) :=
  {x | ∀ w : InfinitePlace F, completionNormalizedAbsValue w (x w) ≤ 1}

variable {F}

@[simp, grind =]
theorem mem_archHypercube_iff {x : InfiniteAdeleRing F} :
    x ∈ archHypercube F ↔ ∀ w : InfinitePlace F, completionNormalizedAbsValue w (x w) ≤ 1 :=
  Iff.rfl

/-- Membership in the archimedean hypercube is equivalent to having ordinary completion norm
at most $1$ at every infinite place. -/
theorem mem_archHypercube_iff_norm_le_one {x : InfiniteAdeleRing F} :
    x ∈ archHypercube F ↔ ∀ w : InfinitePlace F, ‖x w‖ ≤ 1 := by
  simp only [mem_archHypercube_iff, completionNormalizedAbsValue_apply]
  refine forall_congr' fun w ↦ ?_
  exact pow_le_one_iff_of_nonneg (norm_nonneg _) (InfinitePlace.mult_ne_zero (w := w))

/-- The archimedean hypercube is closed in $F_\infty$. -/
theorem isClosed_archHypercube : IsClosed (archHypercube F) := by
  have hEq : archHypercube F =
      ⋂ w : InfinitePlace F,
        (fun x : InfiniteAdeleRing F ↦ completionNormalizedAbsValue w (x w)) ⁻¹' Set.Iic 1 := by
    ext x
    simp [mem_archHypercube_iff]
  rw [hEq]
  refine isClosed_iInter fun w ↦ isClosed_Iic.preimage ?_
  exact (continuous_completionNormalizedAbsValue w).comp (continuous_apply w)

/-- Each archimedean completion has compact closed unit ball, since it is isometric to $\mathbb{R}$
or $\mathbb{C}$. -/
private lemma isCompact_closedBall_zero_one (w : InfinitePlace F) :
    IsCompact (Metric.closedBall (0 : w.Completion) 1) := by
  by_cases hw : w.IsReal
  · let e := Completion.isometryEquivRealOfIsReal hw
    have hnorm : ∀ y : w.Completion, ‖e y‖ = ‖y‖ := fun y ↦
      e.isometry.norm_map_of_map_zero (map_zero (Completion.extensionEmbeddingOfIsReal hw)) y
    have hEq : Metric.closedBall (0 : w.Completion) 1 = e ⁻¹' Metric.closedBall (0 : ℝ) 1 := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hnorm]
    rw [hEq]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : ℝ) 1)
  · let e := Completion.isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
    have hnorm : ∀ y : w.Completion, ‖e y‖ = ‖y‖ := fun y ↦
      e.isometry.norm_map_of_map_zero (map_zero (Completion.extensionEmbedding w)) y
    have hEq : Metric.closedBall (0 : w.Completion) 1 = e ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hnorm]
    rw [hEq]
    exact e.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)

/-- The archimedean hypercube is compact in $F_\infty$. -/
theorem isCompact_archHypercube : IsCompact (archHypercube F) := by
  have hEq : archHypercube F =
      Set.pi Set.univ fun w : InfinitePlace F ↦ Metric.closedBall (0 : w.Completion) 1 := by
    ext x
    rw [mem_archHypercube_iff_norm_le_one, Set.mem_univ_pi]
    exact forall_congr' fun w ↦ by rw [Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact isCompact_univ_pi fun w ↦ isCompact_closedBall_zero_one w

/-- Zero lies in the interior of the archimedean hypercube. -/
theorem zero_mem_interior_archHypercube [NumberField F] :
    (0 : InfiniteAdeleRing F) ∈ interior (archHypercube F) := by
  let U : Set (InfiniteAdeleRing F) :=
    Set.pi Set.univ fun w : InfinitePlace F ↦ Metric.ball (0 : w.Completion) 1
  have hU_open : IsOpen U :=
    isOpen_set_pi Set.finite_univ fun w _ ↦ Metric.isOpen_ball
  have hU_sub : U ⊆ archHypercube F := by
    intro x hx
    rw [mem_archHypercube_iff_norm_le_one]
    intro w
    have hw : x w ∈ Metric.ball (0 : w.Completion) 1 := hx w (Set.mem_univ w)
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hw.le
  have h0U : (0 : InfiniteAdeleRing F) ∈ U := fun w _ ↦ Metric.mem_ball_self zero_lt_one
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, h0U⟩

/-- The interior of the archimedean hypercube is nonempty. -/
theorem nonempty_interior_archHypercube [NumberField F] :
    (interior (archHypercube F)).Nonempty :=
  ⟨0, zero_mem_interior_archHypercube⟩

end Archimedean

section SAdele

variable (F : Type*) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

/-! ### The $S$-adele ring and $S$-idele group -/

/-- The $S$-adele ring $A_{F, S} = F_\infty \times \prod_{v \in S} F_v$ associated to a finite
set $S$ of finite places of $F$. -/
abbrev SAdeleRing : Type _ :=
  InfiniteAdeleRing F × (∀ v : S, v.1.adicCompletion F)

/-- The $S$-idele group $\mathrm{GL}_1(A_{F, S}) = A_{F, S}^\times$. -/
abbrev SIdeleGroup : Type _ :=
  (SAdeleRing F S)ˣ

variable {F S}

/-- Every archimedean coordinate of an $S$-idele is nonzero. -/
theorem sIdele_fst_ne_zero (g : SIdeleGroup F S) (w : InfinitePlace F) :
    (g : SAdeleRing F S).1 w ≠ 0 := by
  have hg := congrArg (fun a : SAdeleRing F S ↦ a.1 w) g.val_inv
  exact left_ne_zero_of_mul_eq_one hg

/-- Every non-archimedean coordinate of an $S$-idele at $v \in S$ is nonzero. -/
theorem sIdele_snd_ne_zero (g : SIdeleGroup F S) (v : S) :
    (g : SAdeleRing F S).2 v ≠ 0 := by
  have hg := congrArg (fun a : SAdeleRing F S ↦ a.2 v) g.val_inv
  exact left_ne_zero_of_mul_eq_one hg

/-! ### The $S$-unit box and its indicator -/

variable (F S) in
/-- The $S$-unit box $Q \times \prod_{v \in S} \mathcal{O}_{F_v}$ inside the $S$-adele ring
$A_{F, S}$. -/
noncomputable def sUnitBox : Set (SAdeleRing F S) :=
  archHypercube F ×ˢ {y | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F}

@[simp, grind =]
theorem mem_sUnitBox_iff {x : SAdeleRing F S} :
    x ∈ sUnitBox F S ↔
      (∀ w : InfinitePlace F, completionNormalizedAbsValue w (x.1 w) ≤ 1) ∧
        (∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F) :=
  Iff.rfl

/-- Membership in the $S$-unit box expressed via local norms at all places in $\infty_F \cup S$. -/
theorem mem_sUnitBox_iff_norm_le_one {x : SAdeleRing F S} :
    x ∈ sUnitBox F S ↔
      (∀ w : InfinitePlace F, ‖x.1 w‖ ≤ 1) ∧ (∀ v : S, ‖x.2 v‖ ≤ 1) := by
  rw [mem_sUnitBox_iff, ← mem_archHypercube_iff, mem_archHypercube_iff_norm_le_one]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

/-- The $S$-unit box is closed in $A_{F, S}$. -/
theorem isClosed_sUnitBox : IsClosed (sUnitBox F S) := by
  refine isClosed_archHypercube.prod ?_
  have hEq : {y : ∀ v : S, v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} =
      Set.pi Set.univ fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
    ext y
    simp
  rw [hEq]
  refine isClosed_set_pi fun v _ ↦ ?_
  have hOpen : IsOpen (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) :=
    Valued.isOpen_valuationSubring (v.1.adicCompletion F)
  exact AddSubgroup.isClosed_of_isOpen (v.1.adicCompletionIntegers F).toSubring.toAddSubgroup hOpen

/-- The $S$-unit box is compact in $A_{F, S}$. -/
theorem isCompact_sUnitBox : IsCompact (sUnitBox F S) := by
  refine isCompact_archHypercube.prod ?_
  have hEq : {y : ∀ v : S, v.1.adicCompletion F | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F} =
      Set.pi Set.univ fun v : S ↦ (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
    ext y
    simp
  rw [hEq]
  refine isCompact_univ_pi fun v ↦ ?_
  exact isCompact_iff_compactSpace.mpr (v.1.compactSpace_adicCompletionIntegers (K := F))

/-- Zero lies in the interior of the $S$-unit box. -/
theorem zero_mem_interior_sUnitBox :
    (0 : SAdeleRing F S) ∈ interior (sUnitBox F S) := by
  let V : Set (∀ v : S, v.1.adicCompletion F) :=
    {y | ∀ v : S, y v ∈ v.1.adicCompletionIntegers F}
  have hV_open : IsOpen V := by
    have hEq : V = Set.pi Set.univ fun v : S ↦
        (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
      ext y
      simp [V]
    rw [hEq]
    exact isOpen_set_pi Set.finite_univ fun v _ ↦
      Valued.isOpen_valuationSubring (v.1.adicCompletion F)
  have h0V : (0 : ∀ v : S, v.1.adicCompletion F) ∈ V := fun v ↦ zero_mem _
  have h0 : (0 : SAdeleRing F S) ∈ interior (archHypercube F) ×ˢ V :=
    ⟨zero_mem_interior_archHypercube, h0V⟩
  exact mem_interior.mpr ⟨interior (archHypercube F) ×ˢ V,
    Set.prod_mono interior_subset Set.Subset.rfl, isOpen_interior.prod hV_open, h0⟩

/-- The interior of the $S$-unit box is nonempty. -/
theorem nonempty_interior_sUnitBox :
    (interior (sUnitBox F S)).Nonempty :=
  ⟨0, zero_mem_interior_sUnitBox⟩

variable (F S) in
/-- The indicator function of the $S$-unit box $Q \times \prod_{v \in S} \mathcal{O}_{F_v}$ on
$A_{F, S}$. -/
noncomputable def sUnitBoxIndicator : SAdeleRing F S → ℝ :=
  (sUnitBox F S).indicator 1

/-- Definitional expansion of `sUnitBoxIndicator`. -/
theorem sUnitBoxIndicator_def :
    sUnitBoxIndicator F S = (sUnitBox F S).indicator 1 := by
  rfl

@[simp]
theorem sUnitBoxIndicator_apply_of_mem {x : SAdeleRing F S} (hx : x ∈ sUnitBox F S) :
    sUnitBoxIndicator F S x = 1 :=
  Set.indicator_of_mem hx 1

@[simp]
theorem sUnitBoxIndicator_apply_of_notMem {x : SAdeleRing F S} (hx : x ∉ sUnitBox F S) :
    sUnitBoxIndicator F S x = 0 :=
  Set.indicator_of_notMem hx 1

/-- The indicator of the $S$-unit box factors as the product of the archimedean hypercube indicator
and the local integral-ring indicators over $v \in S$. -/
theorem sUnitBoxIndicator_eq_mul_prod (x : SAdeleRing F S) :
    sUnitBoxIndicator F S x =
      (archHypercube F).indicator (1 : InfiniteAdeleRing F → ℝ) x.1 *
        ∏ v : S, (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)).indicator
          1 (x.2 v) := by
  by_cases h1 : x.1 ∈ archHypercube F
  · by_cases h2 : ∀ v : S, x.2 v ∈ v.1.adicCompletionIntegers F
    · rw [sUnitBoxIndicator_apply_of_mem (mem_sUnitBox_iff.mpr ⟨h1, h2⟩),
        Set.indicator_of_mem h1, Pi.one_apply, one_mul, Finset.prod_eq_one]
      intro v _
      exact Set.indicator_of_mem (h2 v) 1
    · have hx : x ∉ sUnitBox F S := fun h ↦ h2 (mem_sUnitBox_iff.mp h).2
      push Not at h2
      obtain ⟨v₀, hv₀⟩ := h2
      rw [sUnitBoxIndicator_apply_of_notMem hx,
        Finset.prod_eq_zero (Finset.mem_univ v₀) (Set.indicator_of_notMem hv₀ 1), mul_zero]
  · have hx : x ∉ sUnitBox F S := fun h ↦ h1 (mem_sUnitBox_iff.mp h).1
    rw [sUnitBoxIndicator_apply_of_notMem hx, Set.indicator_of_notMem h1, zero_mul]

/-- The indicator of the $S$-unit box is everywhere nonnegative. -/
theorem sUnitBoxIndicator_nonneg (x : SAdeleRing F S) :
    0 ≤ sUnitBoxIndicator F S x := by
  by_cases hx : x ∈ sUnitBox F S
  · rw [sUnitBoxIndicator_apply_of_mem hx]
    exact zero_le_one
  · rw [sUnitBoxIndicator_apply_of_notMem hx]

/-- The indicator of the $S$-unit box is everywhere at most $1$. -/
theorem sUnitBoxIndicator_le_one (x : SAdeleRing F S) :
    sUnitBoxIndicator F S x ≤ 1 := by
  by_cases hx : x ∈ sUnitBox F S
  · rw [sUnitBoxIndicator_apply_of_mem hx]
  · rw [sUnitBoxIndicator_apply_of_notMem hx]
    exact zero_le_one

/-- The indicator of the $S$-unit box is nonzero precisely on `sUnitBox F S`. -/
theorem sUnitBoxIndicator_ne_zero_iff (x : SAdeleRing F S) :
    sUnitBoxIndicator F S x ≠ 0 ↔ x ∈ sUnitBox F S := by
  by_cases hx : x ∈ sUnitBox F S
  · simp [hx]
  · simp [hx]

/-- The indicator of the $S$-unit box has compact support in $A_{F, S}$. -/
theorem hasCompactSupport_sUnitBoxIndicator :
    HasCompactSupport (sUnitBoxIndicator F S) := by
  have hsupp : Function.support (sUnitBoxIndicator F S) = sUnitBox F S := by
    ext x
    simp [Function.mem_support, sUnitBoxIndicator_ne_zero_iff]
  change IsCompact (tsupport (sUnitBoxIndicator F S))
  rw [tsupport, hsupp, isClosed_sUnitBox.closure_eq]
  exact isCompact_sUnitBox

/-- The indicator of the $S$-unit box is measurable with respect to any measurable space structure
in which open sets are measurable (in particular, the Borel $\sigma$-algebra). -/
theorem measurable_sUnitBoxIndicator [MeasurableSpace (SAdeleRing F S)]
    [OpensMeasurableSpace (SAdeleRing F S)] :
    Measurable (sUnitBoxIndicator F S) :=
  measurable_const.indicator isClosed_sUnitBox.measurableSet

/-! ### Diagonal embeddings of $F$, $F^\times$, and $\mathcal{O}_{F, S}^\times$ -/

variable (F S) in
/-- The diagonal ring embedding $F \hookrightarrow A_{F, S}$. -/
noncomputable def sAdeleEmbedding : F →+* SAdeleRing F S :=
  RingHom.prod (algebraMap F (InfiniteAdeleRing F))
    (RingHom.pi fun v : S ↦ algebraMap F (v.1.adicCompletion F))

@[simp]
theorem sAdeleEmbedding_fst (x : F) (w : InfinitePlace F) :
    (sAdeleEmbedding F S x).1 w = algebraMap F w.Completion x := by
  change algebraMap F (InfiniteAdeleRing F) x w = algebraMap F w.Completion x
  rw [InfiniteAdeleRing.algebraMap_apply, Completion.algebraMap_apply_eq_coe]

@[simp]
theorem sAdeleEmbedding_snd (x : F) (v : S) :
    (sAdeleEmbedding F S x).2 v = algebraMap F (v.1.adicCompletion F) x := by
  rfl

variable (F S) in
/-- The diagonal group embedding $F^\times \hookrightarrow A_{F, S}^\times$. -/
noncomputable def sIdeleEmbedding : Fˣ →* SIdeleGroup F S :=
  Units.map (sAdeleEmbedding F S).toMonoidHom

@[simp]
theorem coe_sIdeleEmbedding_fst (x : Fˣ) (w : InfinitePlace F) :
    ((sIdeleEmbedding F S x : SAdeleRing F S).1 w) = algebraMap F w.Completion (x : F) :=
  sAdeleEmbedding_fst (x : F) w

@[simp]
theorem coe_sIdeleEmbedding_snd (x : Fˣ) (v : S) :
    ((sIdeleEmbedding F S x : SAdeleRing F S).2 v) =
      algebraMap F (v.1.adicCompletion F) (x : F) := by
  rfl

variable (F S) in
/-- The diagonal embedding of the $S$-unit group $\mathcal{O}_{F, S}^\times \hookrightarrow
A_{F, S}^\times$. -/
noncomputable def sUnitEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* SIdeleGroup F S :=
  (sIdeleEmbedding F S).comp ((S : Set (HeightOneSpectrum (𝓞 F))).unit F).subtype

@[simp]
theorem coe_sUnitEmbedding_fst (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (w : InfinitePlace F) :
    ((sUnitEmbedding F S u : SAdeleRing F S).1 w) = algebraMap F w.Completion ((u : Fˣ) : F) :=
  coe_sIdeleEmbedding_fst (u : Fˣ) w

@[simp]
theorem coe_sUnitEmbedding_snd (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (v : S) :
    ((sUnitEmbedding F S u : SAdeleRing F S).2 v) =
      algebraMap F (v.1.adicCompletion F) ((u : Fˣ) : F) := by
  rfl

/-! ### The $S$-idelic norm, diagonal norm section, and logarithm map -/

variable (F S) in
/-- Auxiliary real-valued $S$-idelic norm before packaging into $\mathbb{R}_{>0}$. -/
private noncomputable def sIdeleNormAux (g : SIdeleGroup F S) : ℝ :=
  (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w)) *
    ∏ v : S, ‖(g : SAdeleRing F S).2 v‖

private lemma sIdeleNormAux_pos (g : SIdeleGroup F S) : 0 < sIdeleNormAux F S g := by
  refine mul_pos (Finset.prod_pos fun w _ ↦ ?_) (Finset.prod_pos fun v _ ↦ ?_)
  · rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sIdele_fst_ne_zero g w)) _
  · exact norm_pos_iff.mpr (sIdele_snd_ne_zero g v)

private lemma sIdeleNormAux_one : sIdeleNormAux F S 1 = 1 := by
  have h1 : ∀ w : InfinitePlace F, (1 : InfiniteAdeleRing F) w = 1 := fun _ ↦ rfl
  simp [sIdeleNormAux, h1]

private lemma sIdeleNormAux_mul (g h : SIdeleGroup F S) :
    sIdeleNormAux F S (g * h) = sIdeleNormAux F S g * sIdeleNormAux F S h := by
  have hfst : ∀ w : InfinitePlace F,
      completionNormalizedAbsValue w (((g * h : SIdeleGroup F S) : SAdeleRing F S).1 w) =
        completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w) *
          completionNormalizedAbsValue w ((h : SAdeleRing F S).1 w) := fun w ↦ by
    change completionNormalizedAbsValue w
      ((g : SAdeleRing F S).1 w * (h : SAdeleRing F S).1 w) = _
    exact map_mul _ _ _
  have hsnd : ∀ v : S,
      ‖((g * h : SIdeleGroup F S) : SAdeleRing F S).2 v‖ =
        ‖(g : SAdeleRing F S).2 v‖ * ‖(h : SAdeleRing F S).2 v‖ := fun v ↦
    norm_mul ((g : SAdeleRing F S).2 v) ((h : SAdeleRing F S).2 v)
  simp only [sIdeleNormAux, hfst, hsnd, Finset.prod_mul_distrib]
  ring

variable (F S) in
/-- The $S$-idelic norm $|\cdot|_{F, S} : A_{F, S}^\times \to \mathbb{R}_{>0}$, defined as the
product of the normalized local absolute values over all infinite places and all finite places
in $S$. -/
noncomputable def sIdeleNorm : SIdeleGroup F S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sIdeleNormAux F S g).toNNReal
      map_one' := by simp [sIdeleNormAux_one]
      map_mul' g h := by
        rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_pos g).le] }

/-- Explicit product formula for the real value of the $S$-idelic norm. -/
theorem coe_sIdeleNorm (g : SIdeleGroup F S) :
    ((sIdeleNorm F S g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w)) *
        ∏ v : S, ‖(g : SAdeleRing F S).2 v‖ :=
  Real.coe_toNNReal _ (sIdeleNormAux_pos g).le

/-- The $S$-idelic norm of any $S$-idele is strictly positive. -/
theorem coe_sIdeleNorm_pos (g : SIdeleGroup F S) :
    0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) := by
  rw [coe_sIdeleNorm]
  exact sIdeleNormAux_pos g

/-- The $S$-idelic norm is continuous on $A_{F, S}^\times$. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm F S) := by
  have haux : Continuous (sIdeleNormAux F S) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun w _ ↦ ?_
      exact (continuous_completionNormalizedAbsValue w).comp
        (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
    · refine continuous_finsetProd _ fun v _ ↦ ?_
      exact continuous_norm.comp
        (((continuous_apply v).comp continuous_snd).comp Units.continuous_val)
  have hnn : Continuous fun g : SIdeleGroup F S ↦ (sIdeleNorm F S g : ℝ≥0) :=
    continuous_real_toNNReal.comp haux
  exact Units.continuous_iff.mpr ⟨hnn, (hnn.comp continuous_inv).congr fun g ↦ by simp⟩

/-- The norm of `algebraMap F (v.adicCompletion F) x` agrees with `FinitePlace.mk v x`. -/
private lemma norm_algebraMap_adicCompletion_eq_finitePlace
    (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    ‖algebraMap F (v.adicCompletion F) x‖ = FinitePlace.mk v x := by
  rw [FinitePlace.mk_apply, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply, ← FinitePlace.embedding_apply]

/-- The product formula for $S$-units: every $S$-unit has $S$-idelic norm $1$. -/
@[simp]
theorem sIdeleNorm_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleNorm F S (sUnitEmbedding F S u) = 1 := by
  have hpos := coe_sIdeleNorm_pos (sUnitEmbedding F S u)
  apply Units.ext
  apply NNReal.eq
  rw [Units.val_one, NNReal.coe_one]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr zero_lt_one)
  rw [Real.log_one, coe_sIdeleNorm]
  have hinf_pos : ∀ w : InfinitePlace F,
      0 < completionNormalizedAbsValue w ((sUnitEmbedding F S u : SAdeleRing F S).1 w) := by
    intro w
    rw [coe_sUnitEmbedding_fst, completionNormalizedAbsValue_algebraMap]
    exact pow_pos (InfinitePlace.pos_iff.mpr (u : Fˣ).ne_zero) _
  have hfin_pos : ∀ v : S, 0 < ‖(sUnitEmbedding F S u : SAdeleRing F S).2 v‖ := by
    intro v
    exact norm_pos_iff.mpr (sIdele_snd_ne_zero (sUnitEmbedding F S u) v)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hinf_pos w).ne')
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hfin_pos v).ne'),
    Real.log_prod fun w _ ↦ (hinf_pos w).ne',
    Real.log_prod fun v _ ↦ (hfin_pos v).ne']
  have h1 : ∀ w : InfinitePlace F,
      Real.log (completionNormalizedAbsValue w ((sUnitEmbedding F S u : SAdeleRing F S).1 w)) =
        (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) := by
    intro w
    rw [coe_sUnitEmbedding_fst, completionNormalizedAbsValue_algebraMap, Real.log_pow]
  have h2 : ∀ v : S,
      Real.log ‖(sUnitEmbedding F S u : SAdeleRing F S).2 v‖ =
        Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) := fun v ↦ by
    rw [coe_sUnitEmbedding_snd, norm_algebraMap_adicCompletion_eq_finitePlace]
  simp_rw [h1, h2]
  exact TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S u

variable (F S) in
/-- The continuous diagonal section $\tau : \mathbb{R}_{>0} \to A_{F, S}^\times$ placing the
positive real scalar $t^{1/[F:\mathbb{Q}]}$ at every infinite place and $1$ at every finite place
in $S$. -/
noncomputable def sIdeleDiagonalSection : ℝ≥0ˣ →ₜ* SIdeleGroup F S :=
  let exp : ℝ := ((Module.finrank ℚ F : ℝ))⁻¹
  let toRing : ℝ≥0 →* SAdeleRing F S :=
    MonoidHom.prod
      (MonoidHom.pi fun w : InfinitePlace F ↦
        ((Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
          (NNReal.rpowMonoidHom exp))
      1
  { toMonoidHom := Units.map toRing
    continuous_toFun := by
      refine Continuous.units_map toRing (Continuous.prodMk ?_ continuous_const)
      refine continuous_pi fun w ↦ ?_
      exact (Completion.continuous_ofReal w).comp
        (NNReal.continuous_coe.comp (NNReal.continuous_rpow_const (by positivity))) }

@[simp]
theorem coe_sIdeleDiagonalSection_fst (t : ℝ≥0ˣ) (w : InfinitePlace F) :
    ((sIdeleDiagonalSection F S t : SAdeleRing F S).1 w) =
      Completion.ofReal w (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ))⁻¹) := by
  change Completion.ofReal w ((((t : ℝ≥0) ^ ((Module.finrank ℚ F : ℝ))⁻¹ : ℝ≥0) : ℝ)) = _
  rw [NNReal.coe_rpow]

@[simp]
theorem coe_sIdeleDiagonalSection_snd (t : ℝ≥0ˣ) (v : S) :
    ((sIdeleDiagonalSection F S t : SAdeleRing F S).2 v) = 1 := by
  rfl

/-- The diagonal section is a right inverse to the $S$-idelic norm. -/
@[simp]
theorem sIdeleNorm_sIdeleDiagonalSection (t : ℝ≥0ˣ) :
    sIdeleNorm F S (sIdeleDiagonalSection F S t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm]
  simp only [coe_sIdeleDiagonalSection_fst, coe_sIdeleDiagonalSection_snd, norm_one,
    Finset.prod_const_one, mul_one, completionNormalizedAbsValue_ofReal]
  have ht0 : (0 : ℝ) ≤ (t : ℝ≥0) := NNReal.coe_nonneg _
  have hterm : ∀ w : InfinitePlace F,
      |((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ F : ℝ))⁻¹| ^ w.mult =
        ((t : ℝ≥0) : ℝ) ^ ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ)) := by
    intro w
    rw [abs_of_nonneg (Real.rpow_nonneg ht0 _), ← Real.rpow_natCast, ← Real.rpow_mul ht0,
      inv_mul_eq_div]
  simp_rw [hterm]
  have htpos : (0 : ℝ) < (t : ℝ≥0) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  rw [← Real.rpow_sum_of_pos htpos, ← Finset.sum_div, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq,
    div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]

/-- The $S$-idelic norm is surjective onto $\mathbb{R}_{>0}$. -/
theorem sIdeleNorm_surjective : Function.Surjective (sIdeleNorm F S) :=
  Function.RightInverse.surjective (sIdeleNorm_sIdeleDiagonalSection (F := F) (S := S))

/-- At every infinite place $w$, the absolute value of the logarithm of the normalized local
value of $\tau(t)$ is bounded by $|\log t|$. -/
theorem abs_log_sIdeleDiagonalSection_fst_le (t : ℝ≥0ˣ) (w : InfinitePlace F) :
    |Real.log (completionNormalizedAbsValue w
        ((sIdeleDiagonalSection F S t : SAdeleRing F S).1 w))| ≤
      |Real.log ((t : ℝ≥0) : ℝ)| := by
  have ht0 : (0 : ℝ) ≤ (t : ℝ≥0) := NNReal.coe_nonneg _
  rw [coe_sIdeleDiagonalSection_fst, completionNormalizedAbsValue_ofReal,
    abs_of_nonneg (Real.rpow_nonneg ht0 _), Real.log_pow, Real.log_rpow (NNReal.coe_pos.mpr
      t.ne_zero.bot_lt), ← mul_assoc, abs_mul]
  have hle : (w.mult : ℝ) * ((Module.finrank ℚ F : ℝ))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), one_mul]
    exact_mod_cast (Finset.single_le_sum (fun w' _ ↦ Nat.zero_le w'.mult) (Finset.mem_univ w)).trans
      (InfinitePlace.sum_mult_eq (K := F)).le
  have hnonneg : 0 ≤ (w.mult : ℝ) * ((Module.finrank ℚ F : ℝ))⁻¹ := by positivity
  rw [abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) hle

variable (F S) in
/-- The logarithm homomorphism $L_S : A_{F, S}^\times \to \mathbb{R}^{\infty_F \sqcup S}$, taking
$\log |g_w|_w$ at each infinite place $w$ and $\log \|g_v\|_v$ at each finite place $v \in S$. -/
noncomputable def sIdeleLog :
    Additive (SIdeleGroup F S) →+ (InfinitePlace F ⊕ S → ℝ) where
  toFun g := Sum.elim
    (fun w ↦ Real.log (completionNormalizedAbsValue w ((g.toMul : SAdeleRing F S).1 w)))
    (fun v ↦ Real.log ‖(g.toMul : SAdeleRing F S).2 v‖)
  map_zero' := by
    ext i
    cases i with
    | inl w =>
      change Real.log (completionNormalizedAbsValue w (1 : w.Completion)) = 0
      simp
    | inr v =>
      simp
  map_add' g h := by
    ext i
    cases i with
    | inl w =>
      have hg : completionNormalizedAbsValue w ((g.toMul : SAdeleRing F S).1 w) ≠ 0 := by
        rw [completionNormalizedAbsValue_apply]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdele_fst_ne_zero g.toMul w))
      have hh : completionNormalizedAbsValue w ((h.toMul : SAdeleRing F S).1 w) ≠ 0 := by
        rw [completionNormalizedAbsValue_apply]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdele_fst_ne_zero h.toMul w))
      have hmul : (((g + h).toMul : SAdeleRing F S).1 w) =
          (g.toMul : SAdeleRing F S).1 w * (h.toMul : SAdeleRing F S).1 w :=
        rfl
      simp only [Sum.elim_inl, Pi.add_apply, hmul, map_mul, Real.log_mul hg hh]
    | inr v =>
      have hg : ‖(g.toMul : SAdeleRing F S).2 v‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sIdele_snd_ne_zero g.toMul v)
      have hh : ‖(h.toMul : SAdeleRing F S).2 v‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sIdele_snd_ne_zero h.toMul v)
      simp only [Sum.elim_inr, Pi.add_apply, toMul_add, Units.val_mul, Prod.snd_mul, Pi.mul_apply,
        norm_mul, Real.log_mul hg hh]

@[simp, grind =]
theorem sIdeleLog_apply_inl (g : SIdeleGroup F S) (w : InfinitePlace F) :
    sIdeleLog F S (Additive.ofMul g) (Sum.inl w) =
      Real.log (completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w)) := by
  rfl

@[simp, grind =]
theorem sIdeleLog_apply_inr (g : SIdeleGroup F S) (v : S) :
    sIdeleLog F S (Additive.ofMul g) (Sum.inr v) =
      Real.log ‖(g : SAdeleRing F S).2 v‖ := by
  rfl

/-- The logarithm map $L_S$ is continuous on `Additive (SIdeleGroup F S)`. -/
@[continuity, fun_prop]
theorem continuous_sIdeleLog : Continuous (sIdeleLog F S) := by
  refine continuous_pi fun i ↦ ?_
  cases i with
  | inl w =>
    have hf : Continuous fun g : Additive (SIdeleGroup F S) ↦
        completionNormalizedAbsValue w ((g.toMul : SAdeleRing F S).1 w) :=
      (continuous_completionNormalizedAbsValue w).comp
        ((((continuous_apply w).comp continuous_fst).comp Units.continuous_val).comp
          continuous_toMul)
    refine hf.log fun g ↦ ?_
    rw [completionNormalizedAbsValue_apply]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdele_fst_ne_zero g.toMul w))
  | inr v =>
    have hf : Continuous fun g : Additive (SIdeleGroup F S) ↦
        ‖(g.toMul : SAdeleRing F S).2 v‖ :=
      continuous_norm.comp
        ((((continuous_apply v).comp continuous_snd).comp Units.continuous_val).comp
          continuous_toMul)
    exact hf.log fun g ↦ norm_ne_zero_iff.mpr (sIdele_snd_ne_zero g.toMul v)

/-- The sum of all coordinates of $L_S(g)$ equals $\log |g|_{F, S}$. -/
theorem sum_sIdeleLog (g : SIdeleGroup F S) :
    ∑ i : InfinitePlace F ⊕ S, sIdeleLog F S (Additive.ofMul g) i =
      Real.log ((sIdeleNorm F S g : ℝ≥0) : ℝ) := by
  rw [Fintype.sum_sum_type]
  simp_rw [sIdeleLog_apply_inl, sIdeleLog_apply_inr]
  rw [coe_sIdeleNorm]
  have hinf : ∀ w : InfinitePlace F,
      completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w) ≠ 0 := by
    intro w
    rw [completionNormalizedAbsValue_apply]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sIdele_fst_ne_zero g w))
  have hfin : ∀ v : S, ‖(g : SAdeleRing F S).2 v‖ ≠ 0 :=
    fun v ↦ norm_ne_zero_iff.mpr (sIdele_snd_ne_zero g v)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ hinf w)
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hfin v),
    Real.log_prod fun w _ ↦ hinf w, Real.log_prod fun v _ ↦ hfin v]

/-- Archimedean coordinates of $L_S$ on an embedded $S$-unit. -/
theorem sIdeleLog_sUnitEmbedding_inl (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (w : InfinitePlace F) :
    sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S u)) (Sum.inl w) =
      (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) := by
  rw [sIdeleLog_apply_inl, coe_sUnitEmbedding_fst, completionNormalizedAbsValue_algebraMap,
    Real.log_pow]

/-- Non-archimedean coordinates of $L_S$ on an embedded $S$-unit. -/
theorem sIdeleLog_sUnitEmbedding_inr (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (v : S) :
    sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S u)) (Sum.inr v) =
      Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) := by
  rw [sIdeleLog_apply_inr, coe_sUnitEmbedding_snd, norm_algebraMap_adicCompletion_eq_finitePlace]

/-- The sum of the $S$-logarithmic coordinates of an $S$-unit vanishes. -/
theorem sum_sIdeleLog_sUnitEmbedding (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ∑ i : InfinitePlace F ⊕ S, sIdeleLog F S (Additive.ofMul (sUnitEmbedding F S u)) i = 0 := by
  rw [sum_sIdeleLog, sIdeleNorm_sUnitEmbedding, Units.val_one, NNReal.coe_one, Real.log_one]

/-- An $S$-idele lies in the $S$-unit box if and only if every coordinate of its logarithm is
nonpositive. -/
theorem mem_sUnitBox_iff_forall_sIdeleLog_nonpos (g : SIdeleGroup F S) :
    (g : SAdeleRing F S) ∈ sUnitBox F S ↔
      ∀ i : InfinitePlace F ⊕ S, sIdeleLog F S (Additive.ofMul g) i ≤ 0 := by
  rw [mem_sUnitBox_iff, Sum.forall]
  refine and_congr (forall_congr' fun w ↦ ?_) (forall_congr' fun v ↦ ?_)
  · have hpos : 0 < completionNormalizedAbsValue w ((g : SAdeleRing F S).1 w) := by
      rw [completionNormalizedAbsValue_apply]
      exact pow_pos (norm_pos_iff.mpr (sIdele_fst_ne_zero g w)) _
    rw [sIdeleLog_apply_inl, Real.log_nonpos_iff hpos.le]
  · have hpos : 0 < ‖(g : SAdeleRing F S).2 v‖ :=
      norm_pos_iff.mpr (sIdele_snd_ne_zero g v)
    rw [sIdeleLog_apply_inr, Real.log_nonpos_iff hpos.le,
      HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

/-! ### Compact-subset domination and bridge to full $S$-ideles -/

/-- Every compact subset of $A_{F, S}$ can be scaled into the $S$-unit box by a suitable
$S$-idele. -/
theorem exists_sIdele_mul_subset_sUnitBox {K : Set (SAdeleRing F S)} (hK : IsCompact K) :
    ∃ h : SIdeleGroup F S, ∀ x ∈ K, (h : SAdeleRing F S) * x ∈ sUnitBox F S := by
  classical
  have harch : ∀ w : InfinitePlace F,
      ∃ c : w.Completionˣ, ∀ x ∈ K, ‖(c : w.Completion) * x.1 w‖ ≤ 1 := by
    intro w
    have hcomp : IsCompact ((fun x : SAdeleRing F S ↦ ‖x.1 w‖) '' K) :=
      hK.image (continuous_norm.comp ((continuous_apply w).comp continuous_fst))
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max M 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let c0 : w.Completion := Completion.ofReal w R⁻¹
    have hc0 : c0 ≠ 0 := by
      intro h0
      have := congrArg (‖·‖) h0
      rw [Completion.norm_ofReal, norm_zero, abs_of_pos (inv_pos.mpr hR)] at this
      exact (inv_pos.mpr hR).ne' this
    refine ⟨Units.mk0 c0 hc0, fun x hx ↦ ?_⟩
    rw [Units.val_mk0, norm_mul, Completion.norm_ofReal, abs_of_pos (inv_pos.mpr hR)]
    have hxM : ‖x.1 w‖ ≤ M := by
      have hmem := hM ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
      exact hmem
    calc
      R⁻¹ * ‖x.1 w‖ ≤ R⁻¹ * R :=
        mul_le_mul_of_nonneg_left (hxM.trans (le_max_left M 1)) (inv_pos.mpr hR).le
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hfin : ∀ v : S,
      ∃ c : (v.1.adicCompletion F)ˣ, ∀ x ∈ K, ‖(c : v.1.adicCompletion F) * x.2 v‖ ≤ 1 := by
    intro v
    have hcomp : IsCompact ((fun x : SAdeleRing F S ↦ ‖x.2 v‖) '' K) :=
      hK.image (continuous_norm.comp ((continuous_apply v).comp continuous_snd))
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨π, hπ⟩ := v.1.valuation_exists_uniformizer F
    let πc : v.1.adicCompletion F := algebraMap F (v.1.adicCompletion F) π
    have hvalπ : Valued.v πc = WithZero.exp (-1) := by
      simpa only [πc, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
        using hπ
    have hπ0 : πc ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hvalπ
      exact WithZero.exp_ne_zero hvalπ.symm
    have hnormπ : ‖πc‖ = (v.1.asIdeal.absNorm : ℝ)⁻¹ := by
      rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v.1 hπ0, hvalπ, WithZero.log_exp,
        zpow_neg_one]
    have hlt1 : ‖πc‖ < 1 := by
      rw [hnormπ]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.1)
    have hR : 0 < (max M 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg πc) hlt1).eventually
        (ge_mem_nhds hR) |>.exists
    refine ⟨Units.mk0 (πc ^ n) (pow_ne_zero n hπ0), fun x hx ↦ ?_⟩
    rw [Units.val_mk0, norm_mul, norm_pow]
    have hxM : ‖x.2 v‖ ≤ M := by
      have hmem := hM ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
      exact hmem
    have hRpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    calc
      ‖πc‖ ^ n * ‖x.2 v‖ ≤ (max M 1)⁻¹ * max M 1 :=
        mul_le_mul hn (hxM.trans (le_max_left M 1)) (norm_nonneg _) hR.le
      _ = 1 := inv_mul_cancel₀ hRpos.ne'
  choose carch hcarch using harch
  choose cfin hcfin using hfin
  refine ⟨MulEquiv.prodUnits.symm (MulEquiv.piUnits.symm carch, MulEquiv.piUnits.symm cfin), ?_⟩
  intro x hx
  rw [mem_sUnitBox_iff_norm_le_one]
  exact ⟨fun w ↦ hcarch w x hx, fun v ↦ hcfin v x hx⟩

variable (F S) in
/-- Projection from TauCeti's subgroup of full $S$-ideles `TauCeti.GlobalNumberFields.sIdeles`
to the finite-product $S$-idele group `SIdeleGroup F S`. -/
noncomputable def sIdelesToSIdeleGroup :
    TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))) →*
      SIdeleGroup F S :=
  let proj : AdeleRing (𝓞 F) F →* SAdeleRing F S :=
    MonoidHom.prod
      (MonoidHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
      (MonoidHom.pi fun v : S ↦
        (RestrictedProduct.evalMonoidHom _ v.1).comp
          (MonoidHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))
  (Units.map proj).comp
    (TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))).subtype

@[simp]
theorem coe_sIdelesToSIdeleGroup_fst
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))))
    (w : InfinitePlace F) :
    ((sIdelesToSIdeleGroup F S x : SAdeleRing F S).1 w) =
      ((x.1 : AdeleRing (𝓞 F) F).1 w) := by
  rfl

@[simp]
theorem coe_sIdelesToSIdeleGroup_snd
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F))))
    (v : S) :
    ((sIdelesToSIdeleGroup F S x : SAdeleRing F S).2 v) =
      ((x.1 : AdeleRing (𝓞 F) F).2 v.1) := by
  rfl

/-- The projection from full $S$-ideles to `SIdeleGroup F S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdelesToSIdeleGroup :
    Continuous (sIdelesToSIdeleGroup F S) := by
  have hproj : Continuous
      (fun a : AdeleRing (𝓞 F) F ↦
        ((a.1, fun v : S ↦ a.2 v.1) : SAdeleRing F S)) := by
    refine Continuous.prodMk continuous_fst (continuous_pi fun v ↦ ?_)
    exact (RestrictedProduct.continuous_eval v.1).comp continuous_snd
  exact (Continuous.units_map _ hproj).comp continuous_subtype_val

/-- The $S$-idelic norm of the projection of a full $S$-idele equals its global idele norm. -/
@[simp]
theorem sIdeleNorm_sIdelesToSIdeleGroup
    (x : TauCeti.GlobalNumberFields.sIdeles F (S : Set (HeightOneSpectrum (𝓞 F)))) :
    sIdeleNorm F S (sIdelesToSIdeleGroup F S x) = TauCeti.GlobalNumberFields.ideleNorm x.1 := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm, TauCeti.GlobalNumberFields.coe_ideleNorm]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [coe_sIdelesToSIdeleGroup_fst, InfinitePlace.coe_ideleInfiniteCoord]
  · have hsupp : Function.mulSupport
        (fun v : HeightOneSpectrum (𝓞 F) ↦
          ‖(v.ideleFiniteCoord x.1 : v.adicCompletion F)‖) ⊆ S := by
      intro v hv
      by_contra hvS
      have hval1 : Valued.v (v.ideleFiniteCoord x.1 : v.adicCompletion F) = 1 := by
        refine (TauCeti.GlobalNumberFields.mem_sIdeles_iff.mp x.2) v ?_
        convert hvS
        ext a
        exact Iff.rfl
      exact hv (Valued.toNormedField.norm_eq_one_iff.mpr hval1)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
      ← Finset.prod_coe_sort S fun v ↦ ‖(v.ideleFiniteCoord x.1 : v.adicCompletion F)‖]
    exact Fintype.prod_congr _ _ fun v ↦ by
      rw [coe_sIdelesToSIdeleGroup_snd, HeightOneSpectrum.coe_ideleFiniteCoord]

/-- On an embedded $S$-unit, projecting from `sIdeles` agrees with `sUnitEmbedding`. -/
theorem sIdelesToSIdeleGroup_unitEmbedding
    (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdelesToSIdeleGroup F S
        ⟨IdeleGroup.unitEmbedding (𝓞 F) F u.1,
          (TauCeti.GlobalNumberFields.unitEmbedding_mem_sIdeles_iff
            (K := F) (L := F) (S : Set (HeightOneSpectrum (𝓞 F))) u.1).mpr
            (by
              intro v hv
              have hv' : v ∉ (S : Set (HeightOneSpectrum (𝓞 F))) := fun hmem ↦ hv <| by
                rw [HeightOneSpectrum.mem_primesAbove_iff]
                convert hmem
                ext a
                exact Iff.rfl
              exact u.2 v hv')⟩ =
      sUnitEmbedding F S u := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_))
  · rw [coe_sIdelesToSIdeleGroup_fst, coe_sUnitEmbedding_fst]
    exact (AdeleRing.algebraMap_fst_apply (𝓞 F) F (u.1 : F) w).trans
      (Completion.algebraMap_apply_eq_coe w (u.1 : F)).symm
  · rw [coe_sIdelesToSIdeleGroup_snd, coe_sUnitEmbedding_snd]
    rfl

variable (F) in
/-- The full adelic unit box $Q \times \prod_{v < \infty} \mathcal{O}_{F_v}$ inside the full
adele ring $\mathbb{A}_F$. -/
noncomputable def fullAdeleBox : Set (AdeleRing (𝓞 F) F) :=
  archHypercube F ×ˢ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))

@[simp, grind =]
theorem mem_fullAdeleBox_iff {a : AdeleRing (𝓞 F) F} :
    a ∈ fullAdeleBox F ↔
      (∀ w : InfinitePlace F, completionNormalizedAbsValue w (a.1 w) ≤ 1) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), a.2 v ∈ v.adicCompletionIntegers F) := by
  rw [fullAdeleBox, Set.mem_prod, mem_archHypercube_iff, SetLike.mem_coe,
    FiniteAdeleRing.mem_integralAdeles]

variable (F) in
/-- The indicator function of the full adelic unit box on $\mathbb{A}_F$. -/
noncomputable def fullAdeleBoxIndicator : AdeleRing (𝓞 F) F → ℝ :=
  (fullAdeleBox F).indicator 1

/-- Definitional expansion of `fullAdeleBoxIndicator`. -/
theorem fullAdeleBoxIndicator_def :
    fullAdeleBoxIndicator F = (fullAdeleBox F).indicator 1 := by
  rfl

@[simp]
theorem fullAdeleBoxIndicator_apply_of_mem {a : AdeleRing (𝓞 F) F} (ha : a ∈ fullAdeleBox F) :
    fullAdeleBoxIndicator F a = 1 :=
  Set.indicator_of_mem ha 1

@[simp]
theorem fullAdeleBoxIndicator_apply_of_notMem {a : AdeleRing (𝓞 F) F} (ha : a ∉ fullAdeleBox F) :
    fullAdeleBoxIndicator F a = 0 :=
  Set.indicator_of_notMem ha 1

/-- On any full adele that is integral outside $S$, the full adelic unit box indicator agrees with
the $S$-unit box indicator evaluated on its $S$-adele projection. -/
theorem fullAdeleBoxIndicator_eq_sUnitBoxIndicator {a : AdeleRing (𝓞 F) F}
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → a.2 v ∈ v.adicCompletionIntegers F) :
    fullAdeleBoxIndicator F a = sUnitBoxIndicator F S (a.1, fun v : S ↦ a.2 v.1) := by
  have hiff : a ∈ fullAdeleBox F ↔
      ((a.1, fun v : S ↦ a.2 v.1) : SAdeleRing F S) ∈ sUnitBox F S := by
    rw [mem_fullAdeleBox_iff, mem_sUnitBox_iff]
    refine and_congr_right fun _ ↦ ⟨fun h v ↦ h v.1, fun h v ↦ ?_⟩
    by_cases hv : v ∈ S
    · exact h ⟨v, hv⟩
    · exact ha v hv
  by_cases hmem : a ∈ fullAdeleBox F
  · rw [fullAdeleBoxIndicator_apply_of_mem hmem, sUnitBoxIndicator_apply_of_mem (hiff.mp hmem)]
  · rw [fullAdeleBoxIndicator_apply_of_notMem hmem,
      sUnitBoxIndicator_apply_of_notMem (mt hiff.mpr hmem)]

end SAdele

end NumberField.AdelicAnalysis

end
