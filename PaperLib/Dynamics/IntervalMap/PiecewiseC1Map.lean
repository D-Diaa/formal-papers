module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.IntervalMap.MonotoneBranch
public import PaperLib.Probability.Copula.Measure
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Piecewise $C^1$ Measure-Preserving Interval Maps

This module develops the foundational theory of piecewise $C^1$ transformations of $[0, 1]$
preserving Lebesgue probability measure (`ProbabilityTheory.unitUniformMeasure`), under standard
Lean axioms:

1. **Unit-interval measure and entropy bridge**: equivalence of measure-preservation and equality
   of Kolmogorov–Sinai entropy between $([0, 1], \mathrm{volume})$ and
   $(\mathbb{R}, \mathrm{unitUniformMeasure})$ for measurable self-maps of $[0, 1]$.
2. **Piecewise $C^1$ maps (`Dynamics.IsPiecewiseC1OnIcc`, `Dynamics.IsPiecewiseC1`)**: automatic
   interior expansion $1 \le |f'|$, strict branch monotonicity, integrability of $\log |f'|$ with
   $0 \le \int \log |f'| \le \log \kappa$, branch preimage length, and closure under composition
   and positive iteration with the additive chain rule for $\int \log |f'|$.
3. **Canonical witnesses**: piecewise $C^1$ and measure-preservation witnesses for the identity map
   and the symmetric tent map.

## Main declarations

* `Dynamics.measurePreserving_coe_unitInterval`,
  `Dynamics.unitUniformMeasure_apply_of_subset`,
  `Dynamics.unitUniformMeasure_real_of_subset`,
  `Dynamics.measurePreserving_unitUniformMeasure_iff_restrict`,
  `Dynamics.kolmogorovSinaiEntropy_unitUniformMeasure_eq_restrict`
* `Dynamics.IsPiecewiseC1OnIcc`, `Dynamics.IsPiecewiseC1`,
  `Dynamics.IsPiecewiseC1OnIcc.one_le_abs_deriv_of_mem_Ioo`,
  `Dynamics.IsPiecewiseC1OnIcc.one_le_deriv_or_deriv_le_neg_one`,
  `Dynamics.IsPiecewiseC1OnIcc.strictMonoOn_or_strictAntiOn_Ioo`,
  `Dynamics.IsPiecewiseC1OnIcc.integrable_log_abs_deriv`,
  `Dynamics.IsPiecewiseC1OnIcc.integral_log_abs_deriv_le_log`,
  `Dynamics.IsPiecewiseC1OnIcc.integral_log_abs_deriv_nonneg`,
  `Dynamics.IsPiecewiseC1.comp`, `Dynamics.IsPiecewiseC1.iterate`
* `Dynamics.isPiecewiseC1OnIcc_id`, `Dynamics.isPiecewiseC1_id`,
  `Dynamics.tentMapGrid`, `Dynamics.isPiecewiseC1OnIcc_tentMap`,
  `Dynamics.isPiecewiseC1_tentMap`, `Dynamics.measurePreserving_tentMap_unitUniformMeasure`
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace Dynamics

/-! ### 1. Unit-Interval Measure and Entropy Bridge -/

private def unitFinpartitionOfDisjoint {X ι : Type*} [Fintype ι] (S : ι → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint S)) : Finpartition (Set.univ : Set X) := by
  classical
  refine Finpartition.ofErase (Finset.univ.image (Option.elim · (⋃ i, S i)ᶜ S)) ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ ?_
    obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    cases o₁ <;> cases o₂
    · exact absurd rfl hAB
    · exact disjoint_compl_left.mono_right (Set.subset_iUnion S _)
    · exact disjoint_compl_right.mono_left (Set.subset_iUnion S _)
    · exact hdisj fun hij ↦ hAB (by rw [hij])
  · rw [Finset.sup_id_set_eq_sUnion]; ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; exact ⟨S i, ⟨some i, rfl⟩, hi⟩
    · exact ⟨(⋃ i, S i)ᶜ, ⟨none, rfl⟩, hx⟩

private lemma mem_parts_unitFinpartitionOfDisjoint_iff {X ι : Type*} [Fintype ι] (S : ι → Set X)
    (hdisj : Pairwise (Function.onFun Disjoint S)) {A : Set X} :
    A ∈ (unitFinpartitionOfDisjoint S hdisj).parts ↔
      A ≠ ∅ ∧ ((A = (⋃ i, S i)ᶜ) ∨ ∃ i, A = S i) := by
  classical
  change A ∈ (Finset.univ.image (Option.elim · (⋃ i, S i)ᶜ S)).erase ∅ ↔ _
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, ne_eq]
  refine ⟨fun ⟨h, o, ho⟩ ↦ ⟨h, ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  · rcases o with _ | i
    · exact Or.inl ho.symm
    · exact Or.inr ⟨i, ho.symm⟩
  · rcases h' with rfl | ⟨i, rfl⟩
    · exact ⟨h, none, rfl⟩
    · exact ⟨h, some i, rfl⟩

private lemma sum_negMulLog_le_log_card {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤ Real.log s.card := by
  have hpos : 0 < (s.card : ℝ) := by
    by_contra h0
    have hc : s.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp h0)
    rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at hp1; exact zero_ne_one hp1
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := p)
    (fun _ _ ↦ inv_nonneg.mpr hpos.le) (by rw [Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']) hp0
  simp only [smul_eq_mul, ← Finset.mul_sum, hp1, mul_one] at hj
  rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hpos)).mp hj

/-- The canonical inclusion `unitInterval → ℝ` preserves Lebesgue probability measure. -/
theorem measurePreserving_coe_unitInterval :
    MeasurePreserving ((↑) : I → ℝ) (volume : Measure I) unitUniformMeasure :=
  unitUniformMeasure_def ▸ unitInterval.measurePreserving_coe

/-- On subsets of `[0, 1]`, `unitUniformMeasure` agrees with Lebesgue `volume`. -/
theorem unitUniformMeasure_apply_of_subset {s : Set ℝ} (hs : s ⊆ Set.Icc 0 1) :
    unitUniformMeasure s = volume s := by
  rw [unitUniformMeasure_def, Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hs]

/-- On subsets of `[0, 1]`, `unitUniformMeasure.real` agrees with `volume.real`. -/
theorem unitUniformMeasure_real_of_subset {s : Set ℝ} (hs : s ⊆ Set.Icc 0 1) :
    unitUniformMeasure.real s = volume.real s := by
  rw [Measure.real, unitUniformMeasure_apply_of_subset hs, Measure.real]

/-- A measurable map `f : ℝ → ℝ` sending `[0, 1]` into `[0, 1]` preserves `unitUniformMeasure` if
and only if its restriction to `unitInterval` preserves `volume`. -/
theorem measurePreserving_unitUniformMeasure_iff_restrict {f : ℝ → ℝ} (hf : Measurable f)
    (hmaps : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1)) :
    MeasurePreserving f unitUniformMeasure unitUniformMeasure ↔
      MeasurePreserving (hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1))
        (volume : Measure I) volume := by
  let fI : I → I := hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1)
  have hfI_meas : Measurable fI := (hf.comp measurable_subtype_coe).subtype_mk
  have hcoe := measurePreserving_coe_unitInterval
  have hcomp : ((↑) : I → ℝ) ∘ fI = f ∘ ((↑) : I → ℝ) := rfl
  refine ⟨fun hmp ↦ ⟨hfI_meas, unitInterval.measurableEmbedding_coe.map_injective ?_⟩,
    fun hmpI ↦ ⟨hf, ?_⟩⟩
  · rw [Measure.map_map measurable_subtype_coe hfI_meas, hcomp,
      ← Measure.map_map hf measurable_subtype_coe, hcoe.map_eq, hmp.map_eq, ← hcoe.map_eq]
  · rw [← hcoe.map_eq, Measure.map_map hf measurable_subtype_coe, ← hcomp,
      ← Measure.map_map measurable_subtype_coe hfI_meas, hmpI.map_eq]

/-- For any measurable self-map `f` of `[0, 1]` preserving `unitUniformMeasure`, the
Kolmogorov–Sinai entropy on `(ℝ, unitUniformMeasure)` equals that of its restriction to
`(unitInterval, volume)`. -/
theorem kolmogorovSinaiEntropy_unitUniformMeasure_eq_restrict {f : ℝ → ℝ}
    (hmaps : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    kolmogorovSinaiEntropy f unitUniformMeasure =
      kolmogorovSinaiEntropy (hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1))
        (volume : Measure I) := by
  classical
  let fI : I → I := hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1)
  have hcoe := measurePreserving_coe_unitInterval
  have hconj : Function.Semiconj ((↑) : I → ℝ) fI f := fun _ ↦ rfl
  refine le_antisymm (hmp.kolmogorovSinaiEntropy_le_of_semiconj hcoe hconj) ?_
  rw [kolmogorovSinaiEntropy_def]; refine iSup₂_le fun P hP ↦ ?_
  let S : P.parts → Set ℝ := fun A ↦ ((↑) : I → ℝ) '' A.1
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun A₁ A₂ hne ↦
    Set.disjoint_image_of_injective Subtype.val_injective
      (P.disjoint A₁.2 A₂.2 fun h ↦ hne (Subtype.ext h))
  let Q := unitFinpartitionOfDisjoint S hdisj
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := fun B hB ↦ by
    rcases (mem_parts_unitFinpartitionOfDisjoint_iff S hdisj).mp hB with ⟨-, rfl | ⟨A, rfl⟩⟩
    · exact (MeasurableSet.iUnion fun A : P.parts ↦
        unitInterval.measurableEmbedding_coe.measurableSet_image.mpr (hP A.1 A.2)).compl
    · exact unitInterval.measurableEmbedding_coe.measurableSet_image.mpr (hP A.1 A.2)
  have hpre : Q.preimage ((↑) : I → ℝ) = P := by
    ext C; rw [Finpartition.mem_parts_preimage_iff]; constructor
    · rintro ⟨hCne, B, hB, rfl⟩
      rcases (mem_parts_unitFinpartitionOfDisjoint_iff S hdisj).mp hB with ⟨-, rfl | ⟨A, rfl⟩⟩
      · exfalso; apply hCne; ext x
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx; have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
        exact hx (Set.mem_iUnion.mpr ⟨⟨A, hA⟩, x, hxA, rfl⟩)
      · rw [Set.preimage_image_eq _ Subtype.val_injective]; exact A.2
    · intro hC; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
      exact ⟨P.ne_bot hC, S ⟨C, hC⟩, (mem_parts_unitFinpartitionOfDisjoint_iff S hdisj).mpr
        ⟨Set.nonempty_iff_ne_empty.mp ⟨x.1, x, hx, rfl⟩, Or.inr ⟨⟨C, hC⟩, rfl⟩⟩,
        Set.preimage_image_eq _ Subtype.val_injective⟩
  rw [← hpre, ← hmp.dynamicalPartitionEntropy_semiconj hcoe hconj hQ_meas,
    kolmogorovSinaiEntropy_def]
  exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set ℝ))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy f unitUniformMeasure P₁)) Q hQ_meas

/-! ### 2. Piecewise $C^1$ Interval Maps, Interior Expansion, and Integrability -/

/-- A map `f : ℝ → ℝ` is piecewise $C^1$ on `[0, 1]` with respect to a strictly increasing
grid `0 = a 0 < a 1 < ... < a κ = 1` if `f` maps `[0, 1]` into `[0, 1]` and is $C^1$ on every
open subinterval `(a i.castSucc, a i.succ)`. -/
def IsPiecewiseC1OnIcc (f : ℝ → ℝ) {κ : ℕ} (a : Fin (κ + 1) → ℝ) : Prop :=
  a 0 = 0 ∧ a (Fin.last κ) = 1 ∧ StrictMono a ∧ MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
    ∀ i : Fin κ, ContDiffOn ℝ 1 f (Set.Ioo (a i.castSucc) (a i.succ))

/-- Definitional unfolding of `Dynamics.IsPiecewiseC1OnIcc`. -/
theorem isPiecewiseC1OnIcc_def (f : ℝ → ℝ) {κ : ℕ} (a : Fin (κ + 1) → ℝ) :
    IsPiecewiseC1OnIcc f a =
      (a 0 = 0 ∧ a (Fin.last κ) = 1 ∧ StrictMono a ∧ MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
        ∀ i : Fin κ, ContDiffOn ℝ 1 f (Set.Ioo (a i.castSucc) (a i.succ))) := by rfl

/-- Logical characterization of `Dynamics.IsPiecewiseC1OnIcc`. -/
@[simp, grind =]
theorem isPiecewiseC1OnIcc_iff {f : ℝ → ℝ} {κ : ℕ} {a : Fin (κ + 1) → ℝ} :
    IsPiecewiseC1OnIcc f a ↔
      a 0 = 0 ∧ a (Fin.last κ) = 1 ∧ StrictMono a ∧ MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
        ∀ i : Fin κ, ContDiffOn ℝ 1 f (Set.Ioo (a i.castSucc) (a i.succ)) := by rfl

/-- Unbundled predicate asserting that `f : ℝ → ℝ` is piecewise $C^1$ on `[0, 1]` with respect
to some finite strictly increasing partition of `[0, 1]`. -/
def IsPiecewiseC1 (f : ℝ → ℝ) : Prop :=
  ∃ (κ : ℕ) (a : Fin (κ + 1) → ℝ), IsPiecewiseC1OnIcc f a

/-- Definitional unfolding of `Dynamics.IsPiecewiseC1`. -/
theorem isPiecewiseC1_def (f : ℝ → ℝ) :
    IsPiecewiseC1 f = ∃ (κ : ℕ) (a : Fin (κ + 1) → ℝ), IsPiecewiseC1OnIcc f a := by rfl

/-- Logical characterization of `Dynamics.IsPiecewiseC1`. -/
@[simp, grind =]
theorem isPiecewiseC1_iff {f : ℝ → ℝ} :
    IsPiecewiseC1 f ↔ ∃ (κ : ℕ) (a : Fin (κ + 1) → ℝ), IsPiecewiseC1OnIcc f a := by rfl

namespace IsPiecewiseC1OnIcc

variable {f : ℝ → ℝ} {κ : ℕ} {a : Fin (κ + 1) → ℝ}

/-- The initial breakpoint of an `IsPiecewiseC1OnIcc` grid is `0`. -/
theorem apply_zero (hf : IsPiecewiseC1OnIcc f a) : a 0 = 0 := hf.1

/-- The terminal breakpoint of an `IsPiecewiseC1OnIcc` grid is `1`. -/
theorem apply_last (hf : IsPiecewiseC1OnIcc f a) : a (Fin.last κ) = 1 := hf.2.1

/-- The breakpoint grid of an `IsPiecewiseC1OnIcc` map is strictly increasing. -/
theorem strictMono (hf : IsPiecewiseC1OnIcc f a) : StrictMono a := hf.2.2.1

/-- An `IsPiecewiseC1OnIcc` map sends `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_Icc (hf : IsPiecewiseC1OnIcc f a) : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) :=
  hf.2.2.2.1

/-- An `IsPiecewiseC1OnIcc` map is $C^1$ on each open subinterval `(a i.castSucc, a i.succ)`. -/
theorem contDiffOn_Ioo (hf : IsPiecewiseC1OnIcc f a) (i : Fin κ) :
    ContDiffOn ℝ 1 f (Set.Ioo (a i.castSucc) (a i.succ)) := hf.2.2.2.2 i

/-- Every `IsPiecewiseC1OnIcc` witness yields `IsPiecewiseC1`. -/
theorem isPiecewiseC1 (hf : IsPiecewiseC1OnIcc f a) : IsPiecewiseC1 f := ⟨κ, a, hf⟩

/-- Any strictly increasing grid from `0` to `1` has at least one open piece (`0 < κ`). -/
theorem branches_pos (hf : IsPiecewiseC1OnIcc f a) : 0 < κ := by
  rcases Nat.eq_zero_or_pos κ with rfl | hpos
  · exact absurd (hf.apply_zero.symm.trans hf.apply_last) zero_ne_one
  · exact hpos

/-- Every breakpoint of the grid lies in `[0, 1]`. -/
theorem grid_mem_Icc (hf : IsPiecewiseC1OnIcc f a) (j : Fin (κ + 1)) :
    a j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hf.apply_zero ▸ hf.strictMono.monotone (Fin.zero_le j),
    hf.apply_last ▸ hf.strictMono.monotone (Fin.le_last j)⟩

/-- Each open piece `(a i.castSucc, a i.succ)` is contained in `(0, 1)`. -/
theorem Ioo_subset_Ioo (hf : IsPiecewiseC1OnIcc f a) (i : Fin κ) :
    Set.Ioo (a i.castSucc) (a i.succ) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨(hf.grid_mem_Icc i.castSucc).1.trans_lt hx.1, hx.2.trans_le (hf.grid_mem_Icc i.succ).2⟩

/-- Each open piece `(a i.castSucc, a i.succ)` is contained in `[0, 1]`. -/
theorem Ioo_subset_Icc (hf : IsPiecewiseC1OnIcc f a) (i : Fin κ) :
    Set.Ioo (a i.castSucc) (a i.succ) ⊆ Set.Icc (0 : ℝ) 1 :=
  (hf.Ioo_subset_Ioo i).trans Set.Ioo_subset_Icc_self

/-- An `IsPiecewiseC1OnIcc` map is differentiable at every interior point of each branch. -/
theorem differentiableAt_of_mem_Ioo (hf : IsPiecewiseC1OnIcc f a) {i : Fin κ} {x : ℝ}
    (hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ)) : DifferentiableAt ℝ f x :=
  ((hf.contDiffOn_Ioo i).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero

/-- The derivative `deriv f` is continuous on every open branch `(a i.castSucc, a i.succ)`. -/
theorem continuousOn_deriv_Ioo (hf : IsPiecewiseC1OnIcc f a) (i : Fin κ) :
    ContinuousOn (deriv f) (Set.Ioo (a i.castSucc) (a i.succ)) :=
  (hf.contDiffOn_Ioo i).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- Distinct open branches `(a i.castSucc, a i.succ)` are pairwise disjoint. -/
theorem pairwise_disjoint_Ioo (hf : IsPiecewiseC1OnIcc f a) :
    Pairwise (Function.onFun Disjoint fun i : Fin κ ↦ Set.Ioo (a i.castSucc) (a i.succ)) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hf.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt), hxi.2, hxj.1]
  · linarith [hf.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt), hxj.2, hxi.1]

private lemma mem_iUnion_Ioo_of_notMem_range {N : ℕ} {d : Fin (N + 1) → ℝ} (hd0 : d 0 = 0)
    (hdl : d (Fin.last N) = 1) (_hdm : StrictMono d) {W : Set ℝ} (hW_conn : IsPreconnected W)
    (hW_ne : W.Nonempty) (hW_sub : W ⊆ Set.Icc 0 1) (hW_disj : ∀ k, d k ∉ W) :
    ∃ i : Fin N, W ⊆ Set.Ioo (d i.castSucc) (d i.succ) := by
  obtain ⟨x₀, hx₀⟩ := hW_ne
  have hx₀_0 : 0 < x₀ := lt_of_le_of_ne (hW_sub hx₀).1 fun h ↦ hW_disj 0 (hd0.trans h ▸ hx₀)
  let Tset : Finset (Fin (N + 1)) := Finset.univ.filter fun k ↦ d k < x₀
  have hTne : Tset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0 ▸ hx₀_0⟩⟩
  let k₀ := Tset.max' hTne
  have hk₀_lt : d k₀ < x₀ := (Finset.mem_filter.mp (Finset.max'_mem Tset hTne)).2
  have hk₀_ne : k₀ ≠ Fin.last N := fun h ↦ by linarith [h ▸ hk₀_lt, hdl, (hW_sub hx₀).2]
  obtain ⟨i, hi_eq⟩ := Fin.eq_castSucc_of_ne_last hk₀_ne
  have hi_lt : d i.castSucc < x₀ := hi_eq ▸ hk₀_lt
  have hx₀_le : x₀ ≤ d i.succ := by
    by_contra hgt; push Not at hgt
    have hmax := Finset.le_max' Tset i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    exact absurd (hi_eq ▸ hmax : i.succ ≤ i.castSucc) (not_le.mpr Fin.castSucc_lt_succ)
  have hx₀_lt : x₀ < d i.succ := lt_of_le_of_ne hx₀_le fun h ↦ hW_disj i.succ (h ▸ hx₀)
  refine ⟨i, fun x hx ↦ ⟨?_, ?_⟩⟩
  · by_contra hle; push Not at hle
    exact hW_disj i.castSucc (hW_conn.Icc_subset hx hx₀
      ⟨(lt_of_le_of_ne hle fun h ↦ hW_disj i.castSucc (h.symm ▸ hx)).le, hi_lt.le⟩)
  · by_contra hge; push Not at hge
    exact hW_disj i.succ (hW_conn.Icc_subset hx₀ hx
      ⟨hx₀_lt.le, (lt_of_le_of_ne hge fun h ↦ hW_disj i.succ (h ▸ hx)).le⟩)

/-- The complement of the union of open branches has zero `unitUniformMeasure`. -/
theorem measure_compl_iUnion_Ioo (hf : IsPiecewiseC1OnIcc f a) :
    unitUniformMeasure (⋃ i : Fin κ, Set.Ioo (a i.castSucc) (a i.succ))ᶜ = 0 := by
  have hsub : Set.Icc (0 : ℝ) 1 \ (⋃ i : Fin κ, Set.Ioo (a i.castSucc) (a i.succ)) ⊆
      Set.range a := fun x ⟨hxIcc, hxnot⟩ ↦ by
    by_contra hxa
    obtain ⟨i, hi⟩ := mem_iUnion_Ioo_of_notMem_range hf.apply_zero hf.apply_last hf.strictMono
      isPreconnected_singleton ⟨x, rfl⟩ (Set.singleton_subset_iff.mpr hxIcc)
      fun k hk ↦ hxa ⟨k, hk⟩
    exact hxnot (Set.mem_iUnion.mpr ⟨i, hi rfl⟩)
  rw [unitUniformMeasure_def, Measure.restrict_apply
    (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo).compl, Set.inter_comm]
  exact measure_mono_null hsub ((Set.finite_range a).measure_zero _)

/-- Automatic interior expansion: if a piecewise $C^1$ map `f` preserves `unitUniformMeasure`,
then `1 ≤ |deriv f x|` at every point of every open branch `(a i.castSucc, a i.succ)`. -/
theorem one_le_abs_deriv_of_mem_Ioo (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) {i : Fin κ} {x : ℝ}
    (hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ)) : 1 ≤ |deriv f x| := by
  by_contra hlt; push Not at hlt
  let c : ℝ := (|deriv f x| + 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity [abs_nonneg (deriv f x)]
  have hc_lt : c < 1 := by dsimp [c]; linarith
  have hxc : |deriv f x| < c := by dsimp [c]; linarith
  have hcontAt : ContinuousAt (fun z ↦ |deriv f z|) x :=
    continuous_abs.continuousAt.comp
      ((hf.continuousOn_deriv_Ioo i).continuousAt (isOpen_Ioo.mem_nhds hx))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hcontAt.eventually (gt_mem_nhds hxc)) (isOpen_Ioo.mem_nhds hx))
  have hsub_ball : Set.Icc (x - r / 2) (x + r / 2) ⊆ Metric.ball x r := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub_U : Set.Icc (x - r / 2) (x + r / 2) ⊆ Set.Ioo (a i.castSucc) (a i.succ) :=
    fun z hz ↦ (hr_ball z (hsub_ball hz)).2
  have hcont_uv : ContinuousOn f (Set.Icc (x - r / 2) (x + r / 2)) :=
    (hf.contDiffOn_Ioo i).continuousOn.mono hsub_U
  have hne_uv : (Set.Icc (x - r / 2) (x + r / 2)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne_uv hcont_uv
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne_uv hcont_uv
  have hlip := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ hf.differentiableAt_of_mem_Ioo (hsub_U hz))
    (fun z hz ↦ (hr_ball z (hsub_ball hz)).1.le) hxmin_mem hxmax_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  have hlen_J : f xmax - f xmin ≤ c * r := by
    have hdx : |xmax - xmin| ≤ r :=
      abs_sub_le_iff.mpr ⟨by linarith [hxmax_mem.2, hxmin_mem.1],
        by linarith [hxmin_mem.2, hxmax_mem.1]⟩
    exact (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hdx hc_pos.le))
  have hineq : ENNReal.ofReal r ≤ ENNReal.ofReal (c * r) := by
    calc ENNReal.ofReal r
        = volume (Set.Icc (x - r / 2) (x + r / 2)) := by rw [Real.volume_Icc]; ring_nf
      _ = unitUniformMeasure (Set.Icc (x - r / 2) (x + r / 2)) :=
          (unitUniformMeasure_apply_of_subset (hsub_U.trans (hf.Ioo_subset_Icc i))).symm
      _ ≤ unitUniformMeasure (f ⁻¹' Set.Icc (f xmin) (f xmax)) :=
          measure_mono fun z hz ↦ ⟨hxmin hz, hxmax hz⟩
      _ = unitUniformMeasure (Set.Icc (f xmin) (f xmax)) :=
          hmp.measure_preimage measurableSet_Icc.nullMeasurableSet
      _ ≤ volume (Set.Icc (f xmin) (f xmax)) := by
          rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc]
          exact measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (f xmax - f xmin) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (c * r) := ENNReal.ofReal_le_ofReal hlen_J
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc_pos.le hr_pos.le)).mp hineq
  nlinarith

/-- On each open branch `(a i.castSucc, a i.succ)`, either `1 ≤ deriv f x` everywhere or
`deriv f x ≤ -1` everywhere. -/
theorem one_le_deriv_or_deriv_le_neg_one (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) :
    (∀ x ∈ Set.Ioo (a i.castSucc) (a i.succ), 1 ≤ deriv f x) ∨
      (∀ x ∈ Set.Ioo (a i.castSucc) (a i.succ), deriv f x ≤ -1) := by
  let U := Set.Ioo (a i.castSucc) (a i.succ)
  have hm : (a i.castSucc + a i.succ) / 2 ∈ U := by
    have hlt := hf.strictMono (Fin.castSucc_lt_succ (i := i)); exact ⟨by linarith, by linarith⟩
  have hsign : ∀ x ∈ U, 1 ≤ deriv f x ∨ deriv f x ≤ -1 := fun x hx ↦
    (le_abs.mp (hf.one_le_abs_deriv_of_mem_Ioo hmp hx)).imp id fun h ↦ by linarith
  have hno0 : ∀ x ∈ U, ∀ y ∈ U, 1 ≤ deriv f x → deriv f y ≤ -1 → False := fun x hx y hy h1 h2 ↦ by
    obtain ⟨z, hzU, hz0⟩ := isPreconnected_Ioo.intermediate_value hy hx
      (hf.continuousOn_deriv_Ioo i) (show (0 : ℝ) ∈ Set.Icc (deriv f y) (deriv f x) from
        ⟨by linarith, by linarith⟩)
    have hz1 := hf.one_le_abs_deriv_of_mem_Ioo hmp hzU; rw [hz0, abs_zero] at hz1; linarith
  rcases hsign _ hm with hm_pos | hm_neg
  · exact Or.inl fun x hx ↦ (hsign x hx).elim id fun hneg ↦
      False.elim (hno0 _ hm x hx hm_pos hneg)
  · exact Or.inr fun x hx ↦ (hsign x hx).elim
      (fun hpos ↦ False.elim (hno0 x hx _ hm hpos hm_neg)) id

/-- A `unitUniformMeasure`-preserving piecewise $C^1$ map is strictly monotone or strictly
antitone on every open branch `(a i.castSucc, a i.succ)`. -/
theorem strictMonoOn_or_strictAntiOn_Ioo (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) :
    StrictMonoOn f (Set.Ioo (a i.castSucc) (a i.succ)) ∨
      StrictAntiOn f (Set.Ioo (a i.castSucc) (a i.succ)) := by
  have hcont : ContinuousOn f (Set.Ioo (a i.castSucc) (a i.succ)) :=
    (hf.contDiffOn_Ioo i).continuousOn
  rcases hf.one_le_deriv_or_deriv_le_neg_one hmp i with hpos | hneg
  · exact Or.inl <| strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont fun x hx ↦ by
      rw [interior_Ioo] at hx; linarith [hpos x hx]
  · exact Or.inr <| strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont fun x hx ↦ by
      rw [interior_Ioo] at hx; linarith [hneg x hx]

/-- A `unitUniformMeasure`-preserving piecewise $C^1$ map is injective on every open branch. -/
theorem injOn_Ioo (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) :
    Set.InjOn f (Set.Ioo (a i.castSucc) (a i.succ)) :=
  (hf.strictMonoOn_or_strictAntiOn_Ioo hmp i).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Non-contraction on open branches: `|x - y| ≤ |f x - f y|` for all `x, y` in the same open
branch `(a i.castSucc, a i.succ)`. -/
theorem abs_sub_le_abs_apply_sub (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) {i : Fin κ} {x y : ℝ}
    (hx : x ∈ Set.Ioo (a i.castSucc) (a i.succ)) (hy : y ∈ Set.Ioo (a i.castSucc) (a i.succ)) :
    |x - y| ≤ |f x - f y| := by
  rcases eq_or_ne x y with rfl | hne; · simp
  wlog hlt : x < y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (f x)]
    exact this hy hx hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hsub : Set.Icc x y ⊆ Set.Ioo (a i.castSucc) (a i.succ) := Set.Icc_subset_Ioo hx.1 hy.2
  have hdiff : DifferentiableOn ℝ f (Set.Ioo x y) := fun z hz ↦
    (hf.differentiableAt_of_mem_Ioo (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt
    ((hf.contDiffOn_Ioo i).continuousOn.mono hsub) hdiff
  have h1 : 1 ≤ |deriv f ξ| :=
    hf.one_le_abs_deriv_of_mem_Ioo hmp (hsub (Set.Ioo_subset_Icc_self hξ))
  have hxy_pos : 0 < y - x := sub_pos.mpr hlt
  have hmul : f y - f x = deriv f ξ * (y - x) := ((eq_div_iff hxy_pos.ne').mp hslope).symm
  rw [abs_sub_comm, abs_of_pos hxy_pos, abs_sub_comm (f x), hmul, abs_mul, abs_of_pos hxy_pos]
  exact le_mul_of_one_le_left hxy_pos.le h1

/-- Even without bounded derivative, `x ↦ Real.log |deriv f x|` is integrable with respect to
`unitUniformMeasure` for any piecewise $C^1$ measure-preserving map `f`, and its integral is
bounded above by `Real.log κ`. -/
theorem integrable_log_abs_deriv_and_le_log (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    Integrable (fun x ↦ Real.log |deriv f x|) unitUniformMeasure ∧
      ∫ x, Real.log |deriv f x| ∂unitUniformMeasure ≤ Real.log κ := by
  classical
  let U : Fin κ → Set ℝ := fun i ↦ Set.Ioo (a i.castSucc) (a i.succ)
  let J : Fin κ → Set ℝ := fun i ↦ f '' U i
  let φ : Fin κ → ℝ → ℝ := fun i y ↦ if y ∈ J i then Function.invFunOn f (U i) y else 0
  let w : Fin κ → ℝ → ℝ := fun i y ↦ if y ∈ J i then |deriv f (φ i y)|⁻¹ else 0
  have hJ_meas (i : Fin κ) : MeasurableSet (J i) :=
    (isPreconnected_Ioo.image f (hf.contDiffOn_Ioo i).continuousOn).ordConnected.measurableSet
  have hJ_sub (i : Fin κ) : J i ⊆ Set.Icc 0 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact hf.mapsTo_Icc (hf.Ioo_subset_Icc i hx)
  have hφ_left (i : Fin κ) {x : ℝ} (hx : x ∈ U i) : φ i (f x) = x := by
    have hfx : f x ∈ J i := ⟨x, hx, rfl⟩
    dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hfx h]
    exact (hf.injOn_Ioo hmp i).leftInvOn_invFunOn hx
  have hφ_mem (i : Fin κ) {y : ℝ} (hy : y ∈ J i) : φ i y ∈ U i := by
    dsimp only [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]; exact Function.invFunOn_mem hy
  have hw_nn (i : Fin κ) (y : ℝ) : 0 ≤ w i y := by dsimp only [w]; split_ifs <;> positivity
  have hw_le1 (i : Fin κ) (y : ℝ) : w i y ≤ 1 := by
    dsimp only [w]; split_ifs with hy
    · exact inv_le_one_of_one_le₀ (hf.one_le_abs_deriv_of_mem_Ioo hmp (hφ_mem i hy))
    · exact zero_le_one
  have hw_at (i : Fin κ) {x : ℝ} (hx : x ∈ U i) : w i (f x) = |deriv f x|⁻¹ := by
    have hfx : f x ∈ J i := ⟨x, hx, rfl⟩
    dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hfx h, hφ_left i hx]
  have hw_meas (i : Fin κ) : Measurable (w i) := by
    have hφ_meas : Measurable (φ i) := measurable_of_Ioi fun c ↦ by
      have hinter : MeasurableSet (J i ∩ φ i ⁻¹' Set.Ioi c) := by
        rcases hf.strictMonoOn_or_strictAntiOn_Ioo hmp i with hmono | hanti
        · have hm : MonotoneOn (φ i) (J i) := fun _ ⟨x₁, hx₁, h1⟩ _ ⟨x₂, hx₂, h2⟩ h12 ↦ by
            rw [← h1, ← h2, hφ_left i hx₁, hφ_left i hx₂]
            exact (hmono.le_iff_le hx₁ hx₂).mp (h1 ▸ h2 ▸ h12)
          rw [show J i ∩ φ i ⁻¹' Set.Ioi c = J i ∩ {z | ∃ y ∈ J i, c < φ i y ∧ y ≤ z} from
            Set.ext fun z ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, z, h1, h2, le_rfl⟩,
              fun ⟨h1, y, hyJ, hcy, hyz⟩ ↦ ⟨h1, hcy.trans_le (hm hyJ h1 hyz)⟩⟩]
          refine (hJ_meas i).inter
            (Set.ordConnected_def.mpr fun _ hx₁ _ _ _ hz ↦ ?_).measurableSet
          obtain ⟨y, hyJ, hcy, hyu⟩ := hx₁; exact ⟨y, hyJ, hcy, hyu.trans hz.1⟩
        · have ha : AntitoneOn (φ i) (J i) := fun _ ⟨x₁, hx₁, h1⟩ _ ⟨x₂, hx₂, h2⟩ h12 ↦ by
            rw [← h1, ← h2, hφ_left i hx₁, hφ_left i hx₂]
            exact (hanti.le_iff_ge hx₁ hx₂).mp (h1 ▸ h2 ▸ h12)
          rw [show J i ∩ φ i ⁻¹' Set.Ioi c = J i ∩ {z | ∃ y ∈ J i, c < φ i y ∧ z ≤ y} from
            Set.ext fun z ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, z, h1, h2, le_rfl⟩,
              fun ⟨h1, y, hyJ, hcy, hzy⟩ ↦ ⟨h1, hcy.trans_le (ha h1 hyJ hzy)⟩⟩]
          refine (hJ_meas i).inter
            (Set.ordConnected_def.mpr fun _ _ _ hx₂ _ hz ↦ ?_).measurableSet
          obtain ⟨y, hyJ, hcy, hvy⟩ := hx₂; exact ⟨y, hyJ, hcy, hz.2.trans hvy⟩
      by_cases hc : c < 0
      · rw [show φ i ⁻¹' Set.Ioi c = (J i)ᶜ ∪ (J i ∩ φ i ⁻¹' Set.Ioi c) from Set.ext fun y ↦ by
          by_cases hy : y ∈ J i <;> simp [φ, hy, hc]]; exact (hJ_meas i).compl.union hinter
      · rw [show φ i ⁻¹' Set.Ioi c = J i ∩ φ i ⁻¹' Set.Ioi c from Set.ext fun y ↦ by
          by_cases hy : y ∈ J i <;> simp [φ, hy, hc]]; exact hinter
    rw [show w i = Set.indicator (J i) (fun y ↦ |deriv f (φ i y)|⁻¹) from
      funext fun y ↦ by by_cases hy : y ∈ J i <;> simp [w, hy]]
    exact (continuous_abs.measurable.comp ((measurable_deriv f).comp hφ_meas)).inv.indicator
      (hJ_meas i)
  have hjac_branch (i : Fin κ) {B : Set ℝ} (hB : MeasurableSet B) (F : ℝ → ℝ≥0∞) (hF0 : F 0 = 0) :
      ∫⁻ y in B, F (w i y) ∂unitUniformMeasure =
        ∫⁻ x in U i ∩ f ⁻¹' B, ENNReal.ofReal |deriv f x| * F |deriv f x|⁻¹ := by
    have hs : MeasurableSet (U i ∩ f ⁻¹' B) := measurableSet_Ioo.inter (hmp.measurable hB)
    have himg : f '' (U i ∩ f ⁻¹' B) = J i ∩ B := Set.ext fun y ↦
      ⟨fun ⟨x, ⟨hxU, hxB⟩, hfx⟩ ↦ ⟨⟨x, hxU, hfx⟩, hfx ▸ hxB⟩,
        fun ⟨⟨x, hxU, hfx⟩, hyB⟩ ↦ ⟨x, ⟨hxU, show f x ∈ B from hfx.symm ▸ hyB⟩, hfx⟩⟩
    have hlhs : ∫⁻ y in f '' (U i ∩ f ⁻¹' B), F (w i y) =
        ∫⁻ y in B, F (w i y) ∂unitUniformMeasure := by
      rw [himg, unitUniformMeasure_def, Measure.restrict_restrict hB,
        ← lintegral_indicator ((hJ_meas i).inter hB),
        ← lintegral_indicator (hB.inter measurableSet_Icc)]
      congr 1; ext y; by_cases hyJ : y ∈ J i
      · have hy01 := hJ_sub i hyJ; by_cases hyB : y ∈ B <;> simp [hyJ, hyB, hy01]
      · by_cases hyB : y ∈ B ∩ Set.Icc 0 1 <;> simp [hyJ, hyB, w, hF0]
    rw [← hlhs, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x hx ↦ (hf.differentiableAt_of_mem_Ioo hx.1).hasDerivAt.hasDerivWithinAt)
      ((hf.injOn_Ioo hmp i).mono Set.inter_subset_left)]
    exact setLIntegral_congr_fun hs fun x hx ↦ by rw [hw_at i hx.1]
  have hjac_set (i : Fin κ) {B : Set ℝ} (hB : MeasurableSet B) :
      ∫⁻ y in B, ENNReal.ofReal (w i y) ∂unitUniformMeasure =
        unitUniformMeasure (U i ∩ f ⁻¹' B) := by
    rw [hjac_branch i hB ENNReal.ofReal ENNReal.ofReal_zero]
    have hs : MeasurableSet (U i ∩ f ⁻¹' B) := measurableSet_Ioo.inter (hmp.measurable hB)
    rw [setLIntegral_congr_fun hs fun x hx ↦ by
        have hd : 0 < |deriv f x| :=
          lt_of_lt_of_le zero_lt_one (hf.one_le_abs_deriv_of_mem_Ioo hmp hx.1)
        rw [← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one],
      lintegral_const, one_mul, Measure.restrict_apply .univ, Set.univ_inter,
      unitUniformMeasure_apply_of_subset (Set.inter_subset_left.trans (hf.Ioo_subset_Icc i))]
  have hjac_log (i : Fin κ) :
      ∫⁻ x in U i, ENNReal.ofReal (Real.log |deriv f x|) ∂unitUniformMeasure =
        ∫⁻ y, ENNReal.ofReal (Real.negMulLog (w i y)) ∂unitUniformMeasure := by
    have h := hjac_branch i .univ (fun t ↦ ENNReal.ofReal (Real.negMulLog t)) (by simp)
    rw [Measure.restrict_univ, Set.preimage_univ, Set.inter_univ] at h
    rw [h, unitUniformMeasure_def, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (hf.Ioo_subset_Icc i)]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).symm
    have hd : 0 < |deriv f x| :=
      lt_of_lt_of_le zero_lt_one (hf.one_le_abs_deriv_of_mem_Ioo hmp hx)
    rw [← ENNReal.ofReal_mul hd.le]; congr 1
    rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul]
  have hsum_w_ae : ∀ᵐ y ∂unitUniformMeasure, ∑ i : Fin κ, w i y = 1 := by
    have hU_meas : MeasurableSet (⋃ i : Fin κ, U i) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    have hae_enn := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Finset.measurable_sum _ fun i _ ↦ (hw_meas i).ennreal_ofReal) measurable_const
      fun B hB _ ↦ by
        rw [lintegral_finsetSum Finset.univ fun i _ ↦ (hw_meas i).ennreal_ofReal,
          Finset.sum_congr rfl fun i _ ↦ hjac_set i hB, lintegral_const, one_mul,
          Measure.restrict_apply .univ, Set.univ_inter, ← measure_biUnion_finset
            (fun i _ j _ hij ↦ (hf.pairwise_disjoint_Ioo hij).mono
              Set.inter_subset_left Set.inter_subset_left)
            (fun _ _ ↦ measurableSet_Ioo.inter (hmp.measurable hB)),
          show (⋃ i ∈ (Finset.univ : Finset (Fin κ)), U i ∩ f ⁻¹' B) =
            (⋃ i : Fin κ, U i) ∩ f ⁻¹' B by ext; simp]
        rw [← hmp.measure_preimage hB.nullMeasurableSet,
          ← measure_inter_add_sdiff (f ⁻¹' B) hU_meas,
          measure_mono_null (show f ⁻¹' B \ ⋃ i, U i ⊆ (⋃ i, U i)ᶜ from fun _ hx ↦ hx.2)
            hf.measure_compl_iUnion_Ioo, add_zero, Set.inter_comm]
    filter_upwards [hae_enn] with y hy
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i y] at hy
    exact ENNReal.ofReal_eq_one.mp hy
  have hae_U : ∀ᵐ x ∂unitUniformMeasure, x ∈ ⋃ i : Fin κ, U i :=
    ae_iff.mpr hf.measure_compl_iUnion_Ioo
  have hae_nn : ∀ᵐ x ∂unitUniformMeasure, 0 ≤ Real.log |deriv f x| := hae_U.mono fun x hx ↦
    let ⟨_, hi⟩ := Set.mem_iUnion.mp hx; Real.log_nonneg (hf.one_le_abs_deriv_of_mem_Ioo hmp hi)
  have hlint_U : ∫⁻ x, ENNReal.ofReal (Real.log |deriv f x|) ∂unitUniformMeasure =
      ∑ i : Fin κ, ∫⁻ x in U i, ENNReal.ofReal (Real.log |deriv f x|) ∂unitUniformMeasure := by
    conv_lhs => rw [(Measure.restrict_eq_self_of_ae_mem hae_U).symm]
    rw [show (⋃ i : Fin κ, U i) = ⋃ i ∈ (Finset.univ : Finset (Fin κ)), U i by simp,
      lintegral_biUnion_finset (fun i _ j _ hij ↦ hf.pairwise_disjoint_Ioo hij)
        (fun _ _ ↦ measurableSet_Ioo)]
  have hnl_le1 (i : Fin κ) (y : ℝ) : Real.negMulLog (w i y) ≤ 1 :=
    (Real.negMulLog_le_one_sub_self (hw_nn i y)).trans (by linarith [hw_nn i y])
  have hnl_nn (i : Fin κ) (y : ℝ) : 0 ≤ Real.negMulLog (w i y) :=
    Real.negMulLog_nonneg (hw_nn i y) (hw_le1 i y)
  have hnl_int (i : Fin κ) : Integrable (fun y ↦ Real.negMulLog (w i y)) unitUniformMeasure :=
    Integrable.of_bound
      (Real.continuous_negMulLog.measurable.comp (hw_meas i)).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnl_nn i y)]; exact hnl_le1 i y)
  have hlint_lt (i : Fin κ) :
      ∫⁻ y, ENNReal.ofReal (Real.negMulLog (w i y)) ∂unitUniformMeasure < ⊤ :=
    (lintegral_mono fun y ↦ ENNReal.ofReal_le_one.mpr (hnl_le1 i y)).trans_lt (by simp)
  have hmeas_log : Measurable (fun x ↦ Real.log |deriv f x|) :=
    Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_deriv f))
  refine ⟨⟨hmeas_log.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def,
      lintegral_congr_ae (hae_nn.mono fun x hx ↦ Real.eNorm_eq_ofReal hx), hlint_U]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ hjac_log i ▸ hlint_lt i
  · have hterm_eq (i : Fin κ) :
        (∫⁻ x in U i, ENNReal.ofReal (Real.log |deriv f x|) ∂unitUniformMeasure).toReal =
          ∫ y, Real.negMulLog (w i y) ∂unitUniformMeasure := by
      rw [hjac_log i]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnl_nn i))
        (hnl_int i).aestronglyMeasurable).symm
    rw [integral_eq_lintegral_of_nonneg_ae hae_nn hmeas_log.aestronglyMeasurable, hlint_U,
      ENNReal.toReal_sum fun i _ ↦ (hjac_log i ▸ hlint_lt i).ne,
      Finset.sum_congr rfl fun i _ ↦ hterm_eq i,
      ← integral_finsetSum Finset.univ fun i _ ↦ hnl_int i]
    exact (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hnl_int i)
      (integrable_const (Real.log κ)) (hsum_w_ae.mono fun y hy ↦
        (sum_negMulLog_le_log_card Finset.univ (fun i _ ↦ hw_nn i y) hy).trans_eq (by simp))
      ).trans_eq (by simp [Measure.real])

/-- `x ↦ Real.log |deriv f x|` is integrable under `unitUniformMeasure` for any piecewise $C^1$
measure-preserving map `f`. -/
theorem integrable_log_abs_deriv (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    Integrable (fun x ↦ Real.log |deriv f x|) unitUniformMeasure :=
  (hf.integrable_log_abs_deriv_and_le_log hmp).1

/-- Upper bound `∫ log |deriv f| ∂unitUniformMeasure ≤ Real.log κ` for a `κ`-branch piecewise
$C^1$ measure-preserving map. -/
theorem integral_log_abs_deriv_le_log (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    ∫ x, Real.log |deriv f x| ∂unitUniformMeasure ≤ Real.log κ :=
  (hf.integrable_log_abs_deriv_and_le_log hmp).2

/-- Nonnegativity `0 ≤ ∫ log |deriv f| ∂unitUniformMeasure` for any piecewise $C^1$
measure-preserving map `f`. -/
theorem integral_log_abs_deriv_nonneg (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    0 ≤ ∫ x, Real.log |deriv f x| ∂unitUniformMeasure :=
  integral_nonneg_of_ae ((ae_iff.mpr hf.measure_compl_iUnion_Ioo).mono fun _ hx ↦
    let ⟨_, hi⟩ := Set.mem_iUnion.mp hx; Real.log_nonneg (hf.one_le_abs_deriv_of_mem_Ioo hmp hi))

/-- Any `unitUniformMeasure`-integrable function splits its integral over the open branches. -/
theorem integral_iUnion_Ioo_eq (hf : IsPiecewiseC1OnIcc f a) {g : ℝ → ℝ}
    (hg : Integrable g unitUniformMeasure) :
    ∑ i : Fin κ, ∫ x in Set.Ioo (a i.castSucc) (a i.succ), g x ∂unitUniformMeasure =
      ∫ x, g x ∂unitUniformMeasure := by
  rw [← integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo)
    (fun i _ j _ hij ↦ hf.pairwise_disjoint_Ioo hij) (fun _ _ ↦ hg.integrableOn),
    show (⋃ i ∈ (Finset.univ : Finset (Fin κ)), Set.Ioo (a i.castSucc) (a i.succ)) =
      ⋃ i : Fin κ, Set.Ioo (a i.castSucc) (a i.succ) by simp,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hf.measure_compl_iUnion_Ioo)]

/-- On any compact subinterval `[u, v]` inside an open branch, `x ↦ Real.log |deriv f x|` is
continuous. -/
theorem continuousOn_log_abs_deriv (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) {u v : ℝ}
    (hsub : Set.Icc u v ⊆ Set.Ioo (a i.castSucc) (a i.succ)) :
    ContinuousOn (fun x ↦ Real.log |deriv f x|) (Set.Icc u v) := fun x hx ↦
  (Real.continuousAt_log (by linarith [hf.one_le_abs_deriv_of_mem_Ioo hmp (hsub hx)])
    ).comp_continuousWithinAt ((continuous_abs.continuousOn.comp
      ((hf.continuousOn_deriv_Ioo i).mono hsub) (mapsTo_image _ _)).continuousWithinAt hx)

/-- Branch preimage measure of a half-open interval `[c, d)` whose endpoints are achieved inside
a compact subinterval of an open branch. -/
theorem preimage_Ico_inter_Ioo (hf : IsPiecewiseC1OnIcc f a)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (i : Fin κ) {u v : ℝ}
    (hK_sub : Set.Icc u v ⊆ Set.Ioo (a i.castSucc) (a i.succ)) {w₁ w₂ c d : ℝ}
    (hw₁ : w₁ ∈ Set.Icc u v) (hw₂ : w₂ ∈ Set.Icc u v) (hfw₁ : f w₁ = c) (hfw₂ : f w₂ = d)
    (hcd : c < d) :
    unitUniformMeasure.real (Set.Ioo (a i.castSucc) (a i.succ) ∩ f ⁻¹' Set.Ico c d) =
        |w₂ - w₁| ∧ Set.Ioo (a i.castSucc) (a i.succ) ∩ f ⁻¹' Set.Ico c d ⊆ Set.uIcc w₁ w₂ := by
  rcases hf.strictMonoOn_or_strictAntiOn_Ioo hmp i with hmono | hanti
  · have hw12 : w₁ < w₂ := (hmono.lt_iff_lt (hK_sub hw₁) (hK_sub hw₂)).mp (hfw₁ ▸ hfw₂ ▸ hcd)
    have hset : Set.Ioo (a i.castSucc) (a i.succ) ∩ f ⁻¹' Set.Ico c d = Set.Ico w₁ w₂ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      refine ⟨fun ⟨hxU, h1, h2⟩ ↦ ⟨(hmono.le_iff_le (hK_sub hw₁) hxU).mp (hfw₁.symm ▸ h1),
          (hmono.lt_iff_lt hxU (hK_sub hw₂)).mp (hfw₂.symm ▸ h2)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      have hxU := hK_sub ⟨hw₁.1.trans h1, h2.le.trans hw₂.2⟩
      exact ⟨hxU, hfw₁ ▸ hmono.monotoneOn (hK_sub hw₁) hxU h1, hfw₂ ▸ hmono hxU (hK_sub hw₂) h2⟩
    have hsub01 : Set.Ico w₁ w₂ ⊆ Set.Icc 0 1 := Set.Ico_subset_Icc_self.trans
      ((Set.uIcc_of_le hw12.le).symm.subset.trans
        ((Set.uIcc_subset_Icc hw₁ hw₂).trans (hK_sub.trans (hf.Ioo_subset_Icc i))))
    refine ⟨?_, hset ▸ Set.Ico_subset_Icc_self.trans (Set.uIcc_of_le hw12.le).symm.subset⟩
    rw [hset, unitUniformMeasure_real_of_subset hsub01, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_pos.mpr hw12).le, abs_of_pos (sub_pos.mpr hw12)]
  · have hw21 : w₂ < w₁ := (hanti.lt_iff_gt (hK_sub hw₁) (hK_sub hw₂)).mp (hfw₁ ▸ hfw₂ ▸ hcd)
    have hset : Set.Ioo (a i.castSucc) (a i.succ) ∩ f ⁻¹' Set.Ico c d = Set.Ioc w₂ w₁ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      refine ⟨fun ⟨hxU, h1, h2⟩ ↦ ⟨(hanti.lt_iff_gt hxU (hK_sub hw₂)).mp (hfw₂.symm ▸ h2),
          (hanti.le_iff_ge (hK_sub hw₁) hxU).mp (hfw₁.symm ▸ h1)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      have hxU := hK_sub ⟨hw₂.1.trans h1.le, h2.trans hw₁.2⟩
      exact ⟨hxU, hfw₁ ▸ hanti.antitoneOn hxU (hK_sub hw₁) h2, hfw₂ ▸ hanti (hK_sub hw₂) hxU h1⟩
    have hsub01 : Set.Ioc w₂ w₁ ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self.trans
      (((Set.uIcc_comm w₁ w₂).trans (Set.uIcc_of_le hw21.le)).symm.subset.trans
        ((Set.uIcc_subset_Icc hw₁ hw₂).trans (hK_sub.trans (hf.Ioo_subset_Icc i))))
    refine ⟨?_, hset ▸ Set.Ioc_subset_Icc_self.trans
      ((Set.uIcc_comm w₁ w₂).trans (Set.uIcc_of_le hw21.le)).symm.subset⟩
    rw [hset, unitUniformMeasure_real_of_subset hsub01, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_pos.mpr hw21).le, abs_sub_comm, abs_of_pos (sub_pos.mpr hw21)]

end IsPiecewiseC1OnIcc

namespace IsPiecewiseC1

/-- `x ↦ Real.log |deriv f x|` is integrable under `unitUniformMeasure` for any unbundled
piecewise $C^1$ measure-preserving map `f`. -/
theorem integrable_log_abs_deriv {f : ℝ → ℝ} (hf : IsPiecewiseC1 f)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    Integrable (fun x ↦ Real.log |deriv f x|) unitUniformMeasure :=
  let ⟨_, _, hfa⟩ := hf; hfa.integrable_log_abs_deriv hmp

/-- Nonnegativity `0 ≤ ∫ log |deriv f| ∂unitUniformMeasure` for any unbundled piecewise $C^1$
measure-preserving map `f`. -/
theorem integral_log_abs_deriv_nonneg {f : ℝ → ℝ} (hf : IsPiecewiseC1 f)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    0 ≤ ∫ x, Real.log |deriv f x| ∂unitUniformMeasure :=
  let ⟨_, _, hfa⟩ := hf; hfa.integral_log_abs_deriv_nonneg hmp

/-- Composition of two `unitUniformMeasure`-preserving piecewise $C^1$ maps is piecewise $C^1$,
and its integrated log-derivative is the sum of their integrated log-derivatives. -/
theorem comp {f g : ℝ → ℝ} (hf : IsPiecewiseC1 f) (hg : IsPiecewiseC1 g)
    (hmp_f : MeasurePreserving f unitUniformMeasure unitUniformMeasure)
    (hmp_g : MeasurePreserving g unitUniformMeasure unitUniformMeasure) :
    IsPiecewiseC1 (f ∘ g) ∧
      ∫ x, Real.log |deriv (f ∘ g) x| ∂unitUniformMeasure =
        (∫ x, Real.log |deriv f x| ∂unitUniformMeasure) +
          ∫ x, Real.log |deriv g x| ∂unitUniformMeasure := by
  classical
  obtain ⟨κf, a, hfa⟩ := hf; obtain ⟨κg, b, hgb⟩ := hg
  let V : Fin κg → Set ℝ := fun j ↦ Set.Ioo (b j.castSucc) (b j.succ)
  have hS_fin : (Set.range b ∪ ⋃ j : Fin κg, (V j ∩ g ⁻¹' Set.range a)).Finite :=
    (Set.finite_range b).union (Set.finite_iUnion fun j ↦ Set.Finite.of_finite_image
      ((Set.finite_range a).subset (by rintro _ ⟨_, ⟨-, hx⟩, rfl⟩; exact hx))
      ((hgb.injOn_Ioo hmp_g j).mono Set.inter_subset_left))
  let S : Finset ℝ := hS_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ S := hS_fin.mem_toFinset.mpr (Or.inl ⟨0, hgb.apply_zero⟩)
  have h1_mem : (1 : ℝ) ∈ S := hS_fin.mem_toFinset.mpr (Or.inl ⟨Fin.last κg, hgb.apply_last⟩)
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc 0 1 := fun x hx ↦ by
    rcases hS_fin.mem_toFinset.mp hx with ⟨j, rfl⟩ | hxU
    · exact hgb.grid_mem_Icc j
    · obtain ⟨j, hxj, -⟩ := Set.mem_iUnion.mp hxU; exact hgb.Ioo_subset_Icc j hxj
  have hcard_ge2 : 2 ≤ S.card := (by norm_num : ({0, 1} : Finset ℝ).card = 2) ▸
    Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | h1
      · exact h0_mem
      · rw [Finset.mem_singleton.mp h1]; exact h1_mem
  let κc : ℕ := S.card - 1
  have hScard : S.card = κc + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S.card)).symm
  let c : Fin (κc + 1) → ℝ := S.orderEmbOfFin hScard
  have hc_mono : StrictMono c := (S.orderEmbOfFin hScard).strictMono
  have hc_range : Set.range c = (S : Set ℝ) := Finset.range_orderEmbOfFin S hScard
  have hc0 : c 0 = 0 := le_antisymm
    ((Finset.orderEmbOfFin_zero hScard (by omega)).trans_le (Finset.min'_le S 0 h0_mem))
    (hS_sub (hc_range ▸ Set.mem_range_self 0)).1
  have hclast : c (Fin.last κc) = 1 := le_antisymm
    (hS_sub (hc_range ▸ Set.mem_range_self (Fin.last κc))).2
    (le_trans (Finset.le_max' S 1 h1_mem)
      (by
        have hlast := Finset.orderEmbOfFin_last hScard (by omega)
        exact le_of_eq (show S.max' _ = c (Fin.last κc) from hlast.symm)))
  have hW_not_S (r : Fin κc) {x : ℝ} (hx : x ∈ Set.Ioo (c r.castSucc) (c r.succ)) :
      x ∉ (S : Set ℝ) := by
    rw [← hc_range]; rintro ⟨k, rfl⟩
    rcases le_or_gt k r.castSucc with hle | hgt
    · linarith [hc_mono.monotone hle, hx.1]
    · exact absurd hx.2 (not_lt.mpr (hc_mono.monotone (show r.succ ≤ k from hgt)))
  have hbranch (r : Fin κc) : ∃ (j : Fin κg) (i : Fin κf),
      Set.Ioo (c r.castSucc) (c r.succ) ⊆ V j ∧
        MapsTo g (Set.Ioo (c r.castSucc) (c r.succ)) (Set.Ioo (a i.castSucc) (a i.succ)) := by
    let W := Set.Ioo (c r.castSucc) (c r.succ)
    have hW_ne : W.Nonempty := Set.nonempty_Ioo.mpr (hc_mono Fin.castSucc_lt_succ)
    have hW_sub01 : W ⊆ Set.Icc 0 1 := fun x hx ↦
      ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le r.castSucc)).trans hx.1.le,
        hx.2.le.trans (hclast ▸ hc_mono.monotone (Fin.le_last r.succ))⟩
    obtain ⟨j, hj⟩ := IsPiecewiseC1OnIcc.mem_iUnion_Ioo_of_notMem_range hgb.apply_zero
      hgb.apply_last hgb.strictMono isPreconnected_Ioo hW_ne hW_sub01
      fun k hkW ↦ hW_not_S r hkW (hS_fin.mem_toFinset.mpr (Or.inl ⟨k, rfl⟩))
    obtain ⟨i, hi⟩ := IsPiecewiseC1OnIcc.mem_iUnion_Ioo_of_notMem_range hfa.apply_zero
      hfa.apply_last hfa.strictMono
      (isPreconnected_Ioo.image g ((hgb.contDiffOn_Ioo j).continuousOn.mono hj))
      (hW_ne.image g) (by rintro _ ⟨x, hx, rfl⟩; exact hgb.mapsTo_Icc (hW_sub01 hx))
      fun k ⟨x, hxW, hgx⟩ ↦ hW_not_S r hxW (hS_fin.mem_toFinset.mpr
        (Or.inr (Set.mem_iUnion.mpr ⟨j, hj hxW, k, hgx.symm⟩)))
    exact ⟨j, i, hj, fun x hx ↦ hi ⟨x, hx, rfl⟩⟩
  have hfg_c : IsPiecewiseC1OnIcc (f ∘ g) c := ⟨hc0, hclast, hc_mono,
    hfa.mapsTo_Icc.comp hgb.mapsTo_Icc, fun r ↦
      let ⟨j, i, hj, hm⟩ := hbranch r
      (hfa.contDiffOn_Ioo i).comp ((hgb.contDiffOn_Ioo j).mono hj) hm⟩
  refine ⟨⟨κc, c, hfg_c⟩, ?_⟩
  have hae_chain : ∀ᵐ x ∂unitUniformMeasure,
      Real.log |deriv (f ∘ g) x| = Real.log |deriv f (g x)| + Real.log |deriv g x| := by
    filter_upwards [ae_iff.mpr hfg_c.measure_compl_iUnion_Ioo] with x hx
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hx; obtain ⟨j, i, hj, hm⟩ := hbranch r
    have hdg : |deriv g x| ≠ 0 := by linarith [hgb.one_le_abs_deriv_of_mem_Ioo hmp_g (hj hxr)]
    have hdf : |deriv f (g x)| ≠ 0 := by linarith [hfa.one_le_abs_deriv_of_mem_Ioo hmp_f (hm hxr)]
    rw [deriv_comp x (hfa.differentiableAt_of_mem_Ioo (hm hxr))
      (hgb.differentiableAt_of_mem_Ioo (hj hxr)), abs_mul, Real.log_mul hdf hdg]
  have hint_f := hfa.integrable_log_abs_deriv hmp_f
  have hint_fg : Integrable (fun x ↦ Real.log |deriv f (g x)|) unitUniformMeasure := by
    have hmap_int : Integrable (fun y ↦ Real.log |deriv f y|) (unitUniformMeasure.map g) := by
      rw [hmp_g.map_eq]; exact hint_f
    exact (integrable_map_measure hmap_int.aestronglyMeasurable
      hmp_g.measurable.aemeasurable).mp hmap_int
  rw [integral_congr_ae hae_chain,
    integral_add hint_fg (hgb.integrable_log_abs_deriv hmp_g)]
  congr 1
  have hmap := integral_map (μ := unitUniformMeasure) (φ := g) (f := fun y ↦ Real.log |deriv f y|)
    hmp_g.measurable.aemeasurable (by rw [hmp_g.map_eq]; exact hint_f.aestronglyMeasurable)
  rw [hmp_g.map_eq] at hmap; exact hmap.symm

/-- Every positive iterate `f^[q]` (`1 ≤ q`) of a `unitUniformMeasure`-preserving piecewise $C^1$
map is piecewise $C^1$, with integrated log-derivative `q * ∫ log |deriv f|`. -/
theorem iterate {f : ℝ → ℝ} (hf : IsPiecewiseC1 f)
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) {q : ℕ} (hq : 1 ≤ q) :
    IsPiecewiseC1 (f^[q]) ∧
      ∫ x, Real.log |deriv (f^[q]) x| ∂unitUniformMeasure =
        (q : ℝ) * ∫ x, Real.log |deriv f x| ∂unitUniformMeasure := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  induction k with
  | zero => exact ⟨hf, by simp⟩
  | succ k ih =>
    obtain ⟨hk_pw, hk_int⟩ := ih (Nat.le_add_left 1 k)
    rw [Function.iterate_succ' f (k + 1)]
    obtain ⟨hcomp_pw, hcomp_int⟩ := hf.comp hk_pw hmp (hmp.iterate (k + 1))
    refine ⟨hcomp_pw, ?_⟩
    rw [hcomp_int, hk_int]; push_cast; ring

end IsPiecewiseC1

/-! ### 3. Canonical Witnesses: Identity Map and Symmetric Tent Map -/

/-- The identity map on `ℝ` is piecewise $C^1$ on `[0, 1]` with a single branch `(0, 1)`. -/
theorem isPiecewiseC1OnIcc_id : IsPiecewiseC1OnIcc (id : ℝ → ℝ) ![0, 1] := by
  refine ⟨rfl, rfl, ?_, mapsTo_id _, fun _ ↦ contDiff_id.contDiffOn⟩
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Unbundled `IsPiecewiseC1` witness for the identity map. -/
theorem isPiecewiseC1_id : IsPiecewiseC1 (id : ℝ → ℝ) := isPiecewiseC1OnIcc_id.isPiecewiseC1

/-- Breakpoint grid `0 < 1/2 < 1` for the symmetric tent map on `[0, 1]`. -/
def tentMapGrid : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- Definitional unfolding of `Dynamics.tentMapGrid`. -/
theorem tentMapGrid_def : tentMapGrid = ![0, 1 / 2, 1] := by rfl

/-- The symmetric tent map `x ↦ 1 - |2x - 1|` is piecewise $C^1$ on `[0, 1]` with respect to
`tentMapGrid`. -/
theorem isPiecewiseC1OnIcc_tentMap : IsPiecewiseC1OnIcc tentMap tentMapGrid := by
  refine ⟨rfl, rfl, ?_, mapsTo_tentMap_Icc, fun i ↦ ?_⟩
  · intro j₁ j₂ h12
    fin_cases j₁ <;> fin_cases j₂ <;> simp [tentMapGrid] at h12 ⊢ ; norm_num
  · fin_cases i
    · exact (contDiff_const.mul contDiff_id).contDiffOn.congr fun x hx ↦ by
        change x ∈ Set.Ioo (0 : ℝ) (1 / 2) at hx
        change tentMap x = 2 * x; rw [tentMap_apply, abs_of_neg (by linarith [hx.2])]; ring
    · exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn.congr fun x hx ↦ by
        change x ∈ Set.Ioo (1 / 2 : ℝ) 1 at hx
        change tentMap x = 2 - 2 * x; rw [tentMap_apply, abs_of_pos (by linarith [hx.1])]; ring

/-- Unbundled `IsPiecewiseC1` witness for the symmetric tent map. -/
theorem isPiecewiseC1_tentMap : IsPiecewiseC1 tentMap := isPiecewiseC1OnIcc_tentMap.isPiecewiseC1

/-- The symmetric tent map preserves `unitUniformMeasure`. -/
theorem measurePreserving_tentMap_unitUniformMeasure :
    MeasurePreserving tentMap unitUniformMeasure unitUniformMeasure := by
  refine ⟨continuous_tentMap.measurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply continuous_tentMap.measurable measurableSet_Iic, unitUniformMeasure_def,
    Measure.restrict_apply (continuous_tentMap.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_trichotomy y 0 with hy0 | rfl | hy_pos
  · have hL : tentMap ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxy, hx01⟩ ↦ by
        have h : tentMap x ≤ y := hxy; linarith [(mapsTo_tentMap_Icc hx01).1]
    have hR : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxy, hx0, _⟩ ↦ by
        have h : x ≤ y := hxy; linarith
    rw [hL, hR]
  · have h1 : tentMap ⁻¹' Set.Iic 0 ∩ Set.Icc (0 : ℝ) 1 ⊆ ({1, 0} : Set ℝ) :=
      fun x ⟨hx, h0, h1⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic, tentMap_apply] at hx
        rcases le_abs.mp (by linarith : 1 ≤ |2 * x - 1|) with ha | hb
        · exact Or.inl (le_antisymm h1 (by linarith))
        · exact Or.inr (le_antisymm (by linarith) h0)
    have h2 : Set.Iic (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0} : Set ℝ) :=
      fun x ⟨h1, h0, _⟩ ↦ le_antisymm h1 h0
    rw [measure_mono_null h1 ((Set.finite_singleton 0 |>.insert 1).measure_zero _),
      measure_mono_null h2 (measure_singleton 0)]
  · by_cases hy1 : 1 ≤ y
    · have hL : Set.Icc (0 : ℝ) 1 ⊆ tentMap ⁻¹' Set.Iic y :=
        fun x hx ↦ (mapsTo_tentMap_Icc hx).2.trans hy1
      have hR : Set.Icc (0 : ℝ) 1 ⊆ Set.Iic y := fun x hx ↦ hx.2.trans hy1
      rw [Set.inter_eq_right.mpr hL, Set.inter_eq_right.mpr hR]
    · push Not at hy1
      have hpre : tentMap ⁻¹' Set.Iic y ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc 0 (y / 2) ∪ Set.Icc (1 - y / 2) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, tentMap_apply,
          Set.mem_Icc, Set.mem_union]
        refine ⟨fun ⟨hxy, hx0, hx1⟩ ↦ (le_abs.mp (by linarith : 1 - y ≤ |2 * x - 1|)).elim
            (fun _ ↦ Or.inr ⟨by linarith, hx1⟩) (fun _ ↦ Or.inl ⟨hx0, by linarith⟩), ?_⟩
        rintro (⟨hx0, hxy⟩ | ⟨hxy, hx1⟩)
        · exact ⟨by rw [abs_of_neg (by linarith)]; linarith, hx0, by linarith⟩
        · exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith, hx1⟩
      have hdisj : Disjoint (Set.Icc (0 : ℝ) (y / 2)) (Set.Icc (1 - y / 2) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have hIic : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 y := Set.ext fun _ ↦
        ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans hy1.le⟩⟩
      rw [hpre, hIic, measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
        Real.volume_Icc, sub_zero, ← ENNReal.ofReal_add (by positivity) (by linarith)]
      congr 1; ring

end Dynamics
