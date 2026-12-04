/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Complex Carathéodory Sturm–Liouville Equations, Quasi-Wronskians, and Green Identities

Analytical foundation on half-open Sturm intervals `[a, b) = ODE.sturmInterval a b`
(`a : ℝ`, `b : WithTop ℝ`) for non-self-adjoint second-order complex Carathéodory quasi-derivative
equations `(p y')' = s y + f` and complex Sturm–Liouville eigenvalue equations
`-(p y')' + q y = λ w y` with locally integrable coefficients `1 / p, s, q, w, f ∈ L¹_loc([a, b))`.

## Main declarations

* `ODE.sturmInterval`, `ODE.sturmOpenInterval`, `ODE.sturmEndpointFilter`: half-open Sturm
  intervals `[a, b)`, open interiors `(a, b)` with
  `ODE.restrict_sturmOpenInterval_eq_restrict_sturmInterval`, compact-interval characterizations
  `ODE.locallyIntegrableOn_sturmInterval_iff_Icc` and
  `ODE.locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc`, and right-endpoint filters with
  exhaustion sequences `ODE.exists_seq_strictMono_tendsto_sturmEndpointFilter`.
* `ODE.IsComplexQuasiDerivPairOn`, `ODE.IsComplexQuasiDerivSolOn`, `ODE.IsComplexSLPairOn`,
  `ODE.IsComplexSLSolOn`: complex Carathéodory quasi-derivative and Sturm–Liouville predicates,
  with `ODE.isComplexQuasiDerivPairOn_iff_deriv`,
  `ODE.isComplexQuasiDerivPairOn_iff_eq_add_intervalIntegral`, vector-space closure, `Set.EqOn`
  congruence, and quasi-derivative uniqueness `ODE.eqOn_of_ae_derivWithin_div_eq` /
  `ODE.IsComplexQuasiDerivPairOn.eqOn_snd`.
* `ODE.complexQuasiDerivIVP`, `ODE.isComplexQuasiDerivPairOn_complexQuasiDerivIVP`,
  `ODE.eqOn_of_isComplexQuasiDerivPairOn_ivp`, `ODE.complexQuasiDerivBasis₁`,
  `ODE.complexQuasiDerivBasis₁Deriv`, `ODE.complexQuasiDerivBasis₂`,
  `ODE.complexQuasiDerivBasis₂Deriv`: global Carathéodory IVP existence, uniqueness, and canonical
  fundamental basis anchored at `a`.
* `ODE.scalarWronskian_eq_of_isComplexQuasiDerivPairOn`,
  `ODE.scalarWronskian_complexQuasiDerivBasis`,
  `ODE.eq_linear_combination_complexQuasiDerivBasis`,
  `ODE.isComplexQuasiDerivPairOn_variationOfParameters`,
  `ODE.eq_variationOfParameters_of_isComplexQuasiDerivPairOn`,
  `ODE.sub_mul_conj_eq_integral_of_isComplexQuasiDerivPairOn`,
  `ODE.sub_mul_conj_self_eq_integral_of_isComplexQuasiDerivPairOn`: constancy of the complex
  quasi-Wronskian, 2D basis expansion, variation of parameters, and sesquilinear Green identities.
* `ODE.isComplexQuasiDerivPairOn_exp`, `ODE.isComplexQuasiDerivPairOn_exp_neg`,
  `ODE.scalarWronskian_exp_exp_neg`, `ODE.not_isComplexQuasiDerivSolOn_const_one`: concrete
  witnesses on `[0, ∞)`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Half-open Sturm intervals, open interiors, and right-endpoint filters -/

section SturmIntervals

/-- The half-open Sturm interval `[a, b) = {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b}`, equal to
`Set.Ici a` when `b = ⊤` and `Set.Ico a b'` when `b = (b' : WithTop ℝ)`. -/
def sturmInterval (a : ℝ) (b : WithTop ℝ) : Set ℝ := {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b}

theorem sturmInterval_def (a : ℝ) (b : WithTop ℝ) :
    sturmInterval a b = {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) < b} := by rfl
@[simp, grind =] theorem mem_sturmInterval {a : ℝ} {b : WithTop ℝ} {x : ℝ} :
    x ∈ sturmInterval a b ↔ a ≤ x ∧ (x : WithTop ℝ) < b := Iff.rfl
@[simp] theorem sturmInterval_top (a : ℝ) : sturmInterval a ⊤ = Ici a := by
  ext x; simp [WithTop.coe_lt_top]
@[simp] theorem sturmInterval_coe (a b' : ℝ) : sturmInterval a (b' : WithTop ℝ) = Ico a b' := by
  ext x; simp

theorem left_mem_sturmInterval {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b) :
    a ∈ sturmInterval a b := ⟨le_rfl, hab⟩

theorem sturmInterval_eq_empty_of_le {a : ℝ} {b : WithTop ℝ} (hba : b ≤ (a : WithTop ℝ)) :
    sturmInterval a b = ∅ := by
  ext x; simp only [mem_sturmInterval, mem_empty_iff_false, iff_false, not_and]
  exact fun hax ↦ not_lt_of_ge (hba.trans (WithTop.coe_le_coe.mpr hax))

theorem measurableSet_sturmInterval (a : ℝ) (b : WithTop ℝ) :
    MeasurableSet (sturmInterval a b) := by
  cases b <;> simp [measurableSet_Ici, measurableSet_Ico]

theorem isLocallyClosed_sturmInterval (a : ℝ) (b : WithTop ℝ) :
    IsLocallyClosed (sturmInterval a b) := by
  cases b with
  | top => simp [isClosed_Ici.isLocallyClosed]
  | coe b' =>
    rw [sturmInterval_coe, ← Ici_inter_Iio]
    exact isClosed_Ici.isLocallyClosed.inter isOpen_Iio.isLocallyClosed

theorem ordConnected_sturmInterval (a : ℝ) (b : WithTop ℝ) : (sturmInterval a b).OrdConnected := by
  cases b <;> simp [ordConnected_Ici, ordConnected_Ico]

theorem convex_sturmInterval (a : ℝ) (b : WithTop ℝ) : Convex ℝ (sturmInterval a b) :=
  (ordConnected_sturmInterval a b).convex

theorem uniqueDiffOn_sturmInterval (a : ℝ) (b : WithTop ℝ) :
    UniqueDiffOn ℝ (sturmInterval a b) := by
  cases b <;> simp [uniqueDiffOn_Ici, uniqueDiffOn_Ico]

theorem Icc_subset_sturmInterval_iff {a c : ℝ} {b : WithTop ℝ} (hac : a ≤ c) :
    Icc a c ⊆ sturmInterval a b ↔ (c : WithTop ℝ) < b :=
  ⟨fun h ↦ (h ⟨hac, le_rfl⟩).2, fun hcb _ hx ↦ ⟨hx.1, (WithTop.coe_le_coe.mpr hx.2).trans_lt hcb⟩⟩

theorem Icc_subset_sturmInterval {a c : ℝ} {b : WithTop ℝ} (hc : c ∈ sturmInterval a b) :
    Icc a c ⊆ sturmInterval a b := (Icc_subset_sturmInterval_iff hc.1).mpr hc.2

private lemma exists_gt_mem_sturmInterval {a x : ℝ} {b : WithTop ℝ}
    (hx : x ∈ sturmInterval a b) : ∃ c ∈ sturmInterval a b, x < c := by
  cases b with
  | top => exact ⟨x + 1, ⟨by linarith [hx.1], WithTop.coe_lt_top _⟩, by linarith⟩
  | coe b' =>
    have hxb : x < b' := WithTop.coe_lt_coe.mp hx.2
    exact ⟨(x + b') / 2, ⟨by linarith [hx.1], WithTop.coe_lt_coe.mpr (by linarith)⟩, by linarith⟩

/-- Compact-subinterval characterization of `LocallyIntegrableOn` on `ODE.sturmInterval a b`. -/
theorem locallyIntegrableOn_sturmInterval_iff_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a : ℝ} {b : WithTop ℝ} :
    LocallyIntegrableOn g (sturmInterval a b) volume ↔
      ∀ c ∈ sturmInterval a b, IntegrableOn g (Icc a c) volume := by
  refine ⟨fun hg c hc ↦ hg.integrableOn_compact_subset (Icc_subset_sturmInterval hc) isCompact_Icc,
    fun h x hx ↦ ?_⟩
  obtain ⟨c, hc, hxc⟩ := exists_gt_mem_sturmInterval hx
  exact ⟨Icc a c, mem_nhdsWithin.mpr
    ⟨Iio c, isOpen_Iio, hxc, fun _ ⟨hy_lt, hy_mem⟩ ↦ ⟨hy_mem.1, hy_lt.le⟩⟩, h c hc⟩

/-- Compact-subinterval characterization of `LocallyAbsolutelyContinuousOn` on
`ODE.sturmInterval a b`. -/
theorem locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc {E : Type*} [PseudoMetricSpace E]
    {u : ℝ → E} {a : ℝ} {b : WithTop ℝ} :
    LocallyAbsolutelyContinuousOn u (sturmInterval a b) ↔
      ∀ c ∈ sturmInterval a b, AbsolutelyContinuousOnInterval u a c := by
  rw [locallyAbsolutelyContinuousOn_iff]
  refine ⟨fun hu c hc ↦ hu hc.1 (Icc_subset_sturmInterval hc), fun h α β hαβ hsub ↦ ?_⟩
  have hα : α ∈ sturmInterval a b := hsub ⟨le_rfl, hαβ⟩
  have hβ : β ∈ sturmInterval a b := hsub ⟨hαβ, le_rfl⟩
  exact (h β hβ).mono (by rw [uIcc_of_le hαβ, uIcc_of_le hβ.1]; exact Icc_subset_Icc_left hα.1)

/-- Continuity on `ODE.sturmInterval a b` from `LocallyAbsolutelyContinuousOn`. -/
theorem continuousOn_of_locallyAbsolutelyContinuousOn_sturmInterval {E : Type*}
    [SeminormedAddCommGroup E] {u : ℝ → E} {a : ℝ} {b : WithTop ℝ}
    (hu : LocallyAbsolutelyContinuousOn u (sturmInterval a b)) :
    ContinuousOn u (sturmInterval a b) := by
  rw [locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc] at hu
  intro x hx
  obtain ⟨c, hc, hxc⟩ := exists_gt_mem_sturmInterval hx
  have hcont : ContinuousOn u (uIcc a c) := (hu c hc).continuousOn
  rw [uIcc_of_le hc.1] at hcont
  exact (hcont x ⟨hx.1, hxc.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hxc, fun _ ⟨hy_lt, hy_mem⟩ ↦ ⟨hy_mem.1, hy_lt.le⟩⟩)

/-- The open Sturm interior `(a, b) = {x : ℝ | a < x ∧ (x : WithTop ℝ) < b}`, equal to `Set.Ioi a`
when `b = ⊤` and `Set.Ioo a b'` when `b = (b' : WithTop ℝ)`. -/
def sturmOpenInterval (a : ℝ) (b : WithTop ℝ) : Set ℝ := {x : ℝ | a < x ∧ (x : WithTop ℝ) < b}

theorem sturmOpenInterval_def (a : ℝ) (b : WithTop ℝ) :
    sturmOpenInterval a b = {x : ℝ | a < x ∧ (x : WithTop ℝ) < b} := by rfl
@[simp, grind =] theorem mem_sturmOpenInterval {a : ℝ} {b : WithTop ℝ} {x : ℝ} :
    x ∈ sturmOpenInterval a b ↔ a < x ∧ (x : WithTop ℝ) < b := Iff.rfl
@[simp] theorem sturmOpenInterval_top (a : ℝ) : sturmOpenInterval a ⊤ = Ioi a := by
  ext x; simp [WithTop.coe_lt_top]
@[simp] theorem sturmOpenInterval_coe (a b' : ℝ) :
    sturmOpenInterval a (b' : WithTop ℝ) = Ioo a b' := by ext x; simp

theorem isOpen_sturmOpenInterval (a : ℝ) (b : WithTop ℝ) : IsOpen (sturmOpenInterval a b) := by
  cases b <;> simp [isOpen_Ioi, isOpen_Ioo]
theorem measurableSet_sturmOpenInterval (a : ℝ) (b : WithTop ℝ) :
    MeasurableSet (sturmOpenInterval a b) := (isOpen_sturmOpenInterval a b).measurableSet
theorem sturmOpenInterval_subset_sturmInterval (a : ℝ) (b : WithTop ℝ) :
    sturmOpenInterval a b ⊆ sturmInterval a b := fun _ hx ↦ ⟨hx.1.le, hx.2⟩
theorem sturmInterval_mem_nhds {a : ℝ} {b : WithTop ℝ} {x : ℝ}
    (hx : x ∈ sturmOpenInterval a b) : sturmInterval a b ∈ 𝓝 x :=
  Filter.mem_of_superset ((isOpen_sturmOpenInterval a b).mem_nhds hx)
    (sturmOpenInterval_subset_sturmInterval a b)

/-- Restricted Lebesgue measure coincidence on `(a, b)` and `[a, b)`. -/
theorem restrict_sturmOpenInterval_eq_restrict_sturmInterval (a : ℝ) (b : WithTop ℝ) :
    volume.restrict (sturmOpenInterval a b) = volume.restrict (sturmInterval a b) := by
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
  · exact measure_mono_null
      (fun _ hx ↦ False.elim (hx.2 (sturmOpenInterval_subset_sturmInterval a b hx.1)))
      measure_empty
  · refine measure_mono_null (fun x ⟨hx_cl, hx_not_op⟩ ↦ ?_) (measure_singleton a)
    exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun hlt ↦ hx_not_op ⟨hlt, hx_cl.2⟩) hx_cl.1)

/-- Almost-everywhere equality of `derivWithin` on `sturmInterval a b` and ambient `deriv`. -/
theorem ae_derivWithin_sturmInterval_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (a : ℝ) (b : WithTop ℝ) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), derivWithin u (sturmInterval a b) x = deriv u x := by
  rw [← restrict_sturmOpenInterval_eq_restrict_sturmInterval]
  filter_upwards [ae_restrict_mem (measurableSet_sturmOpenInterval a b)] with x hx
  exact derivWithin_of_mem_nhds (sturmInterval_mem_nhds hx)

/-- The right-endpoint approach filter at `b : WithTop ℝ`: `Filter.atTop` when `b = ⊤` and
`𝓝[<] b'` when `b = (b' : WithTop ℝ)`. -/
def sturmEndpointFilter (b : WithTop ℝ) : Filter ℝ :=
  b.recOn Filter.atTop (fun b' ↦ nhdsWithin b' (Iio b'))

/-- Definitional unfolding of `ODE.sturmEndpointFilter`. -/
theorem sturmEndpointFilter_def (b : WithTop ℝ) :
    sturmEndpointFilter b = b.recOn Filter.atTop (fun b' ↦ nhdsWithin b' (Iio b')) := by rfl

@[simp, grind =] theorem sturmEndpointFilter_top : sturmEndpointFilter ⊤ = Filter.atTop := by rfl
@[simp, grind =] theorem sturmEndpointFilter_coe (b' : ℝ) :
    sturmEndpointFilter (b' : WithTop ℝ) = nhdsWithin b' (Iio b') := by rfl

/-- Properness (`Filter.NeBot`) of `ODE.sturmEndpointFilter b`. -/
theorem neBot_sturmEndpointFilter (b : WithTop ℝ) : (sturmEndpointFilter b).NeBot := by
  cases b with
  | top => rw [sturmEndpointFilter_top]; exact atTop_neBot
  | coe b' => rw [sturmEndpointFilter_coe]; exact nhdsLT_neBot b'

instance instNeBotSturmEndpointFilter (b : WithTop ℝ) : (sturmEndpointFilter b).NeBot :=
  neBot_sturmEndpointFilter b

/-- Eventual membership in `ODE.sturmOpenInterval a b` along `ODE.sturmEndpointFilter b`. -/
theorem eventually_mem_sturmOpenInterval_sturmEndpointFilter {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) :
    ∀ᶠ x in sturmEndpointFilter b, x ∈ sturmOpenInterval a b := by
  cases b with
  | top =>
    simpa only [sturmEndpointFilter_top, sturmOpenInterval_top, eventually_mem_set] using
      Ioi_mem_atTop a
  | coe b' =>
    simpa only [sturmEndpointFilter_coe, sturmOpenInterval_coe, eventually_mem_set] using
      Ioo_mem_nhdsLT (WithTop.coe_lt_coe.mp hab)

/-- Eventual membership in `ODE.sturmInterval a b` along `ODE.sturmEndpointFilter b`. -/
theorem eventually_mem_sturmInterval_sturmEndpointFilter {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) :
    ∀ᶠ x in sturmEndpointFilter b, x ∈ sturmInterval a b :=
  (eventually_mem_sturmOpenInterval_sturmEndpointFilter hab).mono fun _ hx ↦
    sturmOpenInterval_subset_sturmInterval a b hx

/-- Existence of a strictly increasing exhaustion sequence in `(a, b)` tending to
`ODE.sturmEndpointFilter b`. -/
theorem exists_seq_strictMono_tendsto_sturmEndpointFilter {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) :
    ∃ c : ℕ → ℝ, StrictMono c ∧ (∀ n, a < c n ∧ c n ∈ sturmInterval a b) ∧
      Tendsto c atTop (sturmEndpointFilter b) := by
  cases b with
  | top =>
    refine ⟨fun n ↦ a + (n : ℝ) + 1, fun m n hmn ↦ ?_, fun n ↦ ?_, ?_⟩
    · linarith [show (m : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hmn]
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact ⟨by linarith, ⟨by linarith, WithTop.coe_lt_top _⟩⟩
    · rw [sturmEndpointFilter_top]
      exact (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))
  | coe b' =>
    have hpos : 0 < b' - a := sub_pos.mpr (WithTop.coe_lt_coe.mp hab)
    let c : ℕ → ℝ := fun n ↦ b' - (b' - a) / ((n : ℝ) + 2)
    refine ⟨c, fun m n hmn ↦ ?_, fun n ↦ ?_, ?_⟩
    · have hm : 0 < (m : ℝ) + 2 := by positivity
      have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
      dsimp only [c]; linarith [div_lt_div_of_pos_left hpos hm hlt]
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (b' - a) / ((n : ℝ) + 2) := by positivity
      have hdiv_le := div_le_div_of_nonneg_left hpos.le zero_lt_two hn2
      exact ⟨by dsimp only [c]; linarith,
        ⟨by dsimp only [c]; linarith, WithTop.coe_lt_coe.mpr (by dsimp only [c]; linarith)⟩⟩
    · rw [sturmEndpointFilter_coe]
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c ?_
        (Eventually.of_forall fun n ↦ ?_)
      · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := b')).sub ((tendsto_const_nhds (x := b' - a)).div_atTop hden)
      · rw [mem_Iio]; dsimp only [c]
        linarith [div_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]

/-- Exhaustion identity `⋃ n, Icc a (c n) = sturmInterval a b` for any sequence `c` in
`sturmInterval a b` converging along `sturmEndpointFilter b`. -/
theorem iUnion_Icc_eq_sturmInterval {a : ℝ} {b : WithTop ℝ} {c : ℕ → ℝ}
    (hc_mem : ∀ n, c n ∈ sturmInterval a b) (hc_tend : Tendsto c atTop (sturmEndpointFilter b)) :
    (⋃ n : ℕ, Icc a (c n)) = sturmInterval a b := by
  refine Subset.antisymm (iUnion_subset fun n ↦ Icc_subset_sturmInterval (hc_mem n)) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ :=
    (hc_tend.eventually (eventually_mem_sturmOpenInterval_sturmEndpointFilter hx.2)).exists
  exact mem_iUnion.mpr ⟨n, hx.1, hn.1.le⟩

/-- Exhaustion identity `⋃ n, Ioc a (c n) = sturmOpenInterval a b` for any sequence `c` in
`sturmInterval a b` converging along `sturmEndpointFilter b`. -/
theorem iUnion_Ioc_eq_sturmOpenInterval {a : ℝ} {b : WithTop ℝ} {c : ℕ → ℝ}
    (hc_mem : ∀ n, c n ∈ sturmInterval a b) (hc_tend : Tendsto c atTop (sturmEndpointFilter b)) :
    (⋃ n : ℕ, Ioc a (c n)) = sturmOpenInterval a b := by
  refine Subset.antisymm (iUnion_subset fun n _ hy ↦
    ⟨hy.1, (WithTop.coe_le_coe.mpr hy.2).trans_lt (hc_mem n).2⟩) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ :=
    (hc_tend.eventually (eventually_mem_sturmOpenInterval_sturmEndpointFilter hx.2)).exists
  exact mem_iUnion.mpr ⟨n, hx.1, hn.1.le⟩

private lemma ae_restrict_sturmInterval_of_Icc {a : ℝ} {b : WithTop ℝ} {P : ℝ → Prop}
    (hP : ∀ c ∈ sturmInterval a b, ∀ᵐ x ∂volume.restrict (Icc a c), P x) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), P x := by
  rcases lt_or_ge (a : WithTop ℝ) b with hab | hba
  · obtain ⟨c, _, hc_mem, hc_tend⟩ := exists_seq_strictMono_tendsto_sturmEndpointFilter hab
    have hcov := iUnion_Icc_eq_sturmInterval (fun n ↦ (hc_mem n).2) hc_tend
    have hall : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ Icc a (c n) → P x := by
      rw [ae_all_iff]; intro n
      exact (ae_restrict_iff' measurableSet_Icc).mp (hP (c n) (hc_mem n).2)
    rw [ae_restrict_iff' (measurableSet_sturmInterval a b)]
    filter_upwards [hall] with x hx hx_mem
    rw [← hcov, mem_iUnion] at hx_mem; obtain ⟨n, hn⟩ := hx_mem; exact hx n hn
  · simp [sturmInterval_eq_empty_of_le hba]

/-- Every finite-dimensional curve locally absolutely continuous on `ODE.sturmInterval a b` is
almost everywhere differentiable on `ODE.sturmInterval a b`. -/
theorem ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {u : ℝ → F}
    {a : ℝ} {b : WithTop ℝ} (hu : LocallyAbsolutelyContinuousOn u (sturmInterval a b)) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), DifferentiableAt ℝ u x := by
  rw [locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc] at hu
  refine ae_restrict_sturmInterval_of_Icc fun c hc ↦ ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(hu c hc).boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with x hx hmem
  exact hx (uIcc_of_le hc.1 ▸ hmem)

end SturmIntervals

/-! ### 2. Complex Carathéodory quasi-derivative and Sturm–Liouville predicates -/

section QuasiDerivPredicates

/-- A pair `(y, y₁)` of maps `ℝ → ℂ` is a **complex Carathéodory quasi-derivative pair** for
`(p y')' = s y + f` on `sturmInterval a b` if both `y` and `y₁` are locally absolutely continuous
on `sturmInterval a b` and satisfy `derivWithin y (sturmInterval a b) x = y₁ x / p x` and
`derivWithin y₁ (sturmInterval a b) x = s x * y x + f x` a.e. on `sturmInterval a b`. -/
def IsComplexQuasiDerivPairOn (p s f : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) (y y₁ : ℝ → ℂ) : Prop :=
  LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
    LocallyAbsolutelyContinuousOn y₁ (sturmInterval a b) ∧
    (∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y (sturmInterval a b) x = y₁ x / p x) ∧
    (∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y₁ (sturmInterval a b) x = s x * y x + f x)

/-- Definitional unfolding of `ODE.IsComplexQuasiDerivPairOn`. -/
theorem isComplexQuasiDerivPairOn_def (p s f : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) (y y₁ : ℝ → ℂ) :
    IsComplexQuasiDerivPairOn p s f a b y y₁ =
      (LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
        LocallyAbsolutelyContinuousOn y₁ (sturmInterval a b) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b),
          derivWithin y (sturmInterval a b) x = y₁ x / p x) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b),
          derivWithin y₁ (sturmInterval a b) x = s x * y x + f x)) := by rfl

@[simp, grind =]
theorem isComplexQuasiDerivPairOn_iff {p s f : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ} :
    IsComplexQuasiDerivPairOn p s f a b y y₁ ↔
      LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
        LocallyAbsolutelyContinuousOn y₁ (sturmInterval a b) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b),
          derivWithin y (sturmInterval a b) x = y₁ x / p x) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b),
          derivWithin y₁ (sturmInterval a b) x = s x * y x + f x) := Iff.rfl

/-- Homogeneous complex Carathéodory quasi-derivative solution predicate on `sturmInterval a b`. -/
def IsComplexQuasiDerivSolOn (p s : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) : Prop :=
  ∃ y₁, IsComplexQuasiDerivPairOn p s 0 a b y y₁

theorem isComplexQuasiDerivSolOn_def (p s : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) (y : ℝ → ℂ) :
    IsComplexQuasiDerivSolOn p s a b y = ∃ y₁, IsComplexQuasiDerivPairOn p s 0 a b y y₁ := by rfl
@[simp, grind =] theorem isComplexQuasiDerivSolOn_iff {p s : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    {y : ℝ → ℂ} :
    IsComplexQuasiDerivSolOn p s a b y ↔ ∃ y₁, IsComplexQuasiDerivPairOn p s 0 a b y y₁ := Iff.rfl

/-- Complex Sturm–Liouville pair predicate for `-(p y')' + q y = λ w y` on `sturmInterval a b`. -/
def IsComplexSLPairOn (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ)
    (y y₁ : ℝ → ℂ) : Prop :=
  IsComplexQuasiDerivPairOn p (fun x ↦ q x - (w x : ℂ) * lam) 0 a b y y₁

theorem isComplexSLPairOn_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ)
    (y y₁ : ℝ → ℂ) :
    IsComplexSLPairOn p q w lam a b y y₁ =
      IsComplexQuasiDerivPairOn p (fun x ↦ q x - (w x : ℂ) * lam) 0 a b y y₁ := by rfl
@[simp, grind =] theorem isComplexSLPairOn_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ}
    {b : WithTop ℝ} {y y₁ : ℝ → ℂ} :
    IsComplexSLPairOn p q w lam a b y y₁ ↔
      IsComplexQuasiDerivPairOn p (fun x ↦ q x - (w x : ℂ) * lam) 0 a b y y₁ := Iff.rfl

/-- Complex Sturm–Liouville solution predicate for `-(p y')' + q y = λ w y` on `[a, b)`. -/
def IsComplexSLSolOn (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ)
    (y : ℝ → ℂ) : Prop :=
  IsComplexQuasiDerivSolOn p (fun x ↦ q x - (w x : ℂ) * lam) a b y

theorem isComplexSLSolOn_def (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ)
    (y : ℝ → ℂ) :
    IsComplexSLSolOn p q w lam a b y =
      IsComplexQuasiDerivSolOn p (fun x ↦ q x - (w x : ℂ) * lam) a b y := by rfl
@[simp, grind =] theorem isComplexSLSolOn_iff {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ}
    {b : WithTop ℝ} {y : ℝ → ℂ} :
    IsComplexSLSolOn p q w lam a b y ↔
      ∃ y₁, IsComplexQuasiDerivPairOn p (fun x ↦ q x - (w x : ℂ) * lam) 0 a b y y₁ := Iff.rfl
theorem isComplexSLSolOn_iff_exists_isComplexSLPairOn {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y : ℝ → ℂ} :
    IsComplexSLSolOn p q w lam a b y ↔ ∃ y₁, IsComplexSLPairOn p q w lam a b y y₁ := Iff.rfl

/-- Equivalence of `ODE.IsComplexQuasiDerivPairOn` with ambient `deriv` a.e. on
`sturmInterval a b`. -/
theorem isComplexQuasiDerivPairOn_iff_deriv {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ} :
    IsComplexQuasiDerivPairOn p s f a b y y₁ ↔
      LocallyAbsolutelyContinuousOn y (sturmInterval a b) ∧
        LocallyAbsolutelyContinuousOn y₁ (sturmInterval a b) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b), deriv y x = y₁ x / p x) ∧
        (∀ᵐ x ∂volume.restrict (sturmInterval a b), deriv y₁ x = s x * y x + f x) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (eventually_congr ?_)
    (eventually_congr ?_)
  · filter_upwards [ae_derivWithin_sturmInterval_eq_deriv y a b] with x hx; rw [hx]
  · filter_upwards [ae_derivWithin_sturmInterval_eq_deriv y₁ a b] with x hx; rw [hx]

section AccessorsAndContinuity

variable {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}

theorem IsComplexQuasiDerivPairOn.locallyAbsolutelyContinuousOn_fst
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    LocallyAbsolutelyContinuousOn y (sturmInterval a b) := h.1
theorem IsComplexQuasiDerivPairOn.locallyAbsolutelyContinuousOn_snd
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    LocallyAbsolutelyContinuousOn y₁ (sturmInterval a b) := h.2.1
theorem IsComplexQuasiDerivPairOn.ae_derivWithin_fst
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y (sturmInterval a b) x = y₁ x / p x := h.2.2.1
theorem IsComplexQuasiDerivPairOn.ae_derivWithin_snd
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y₁ (sturmInterval a b) x = s x * y x + f x := h.2.2.2
theorem IsComplexQuasiDerivPairOn.ae_deriv_fst (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), deriv y x = y₁ x / p x :=
  (isComplexQuasiDerivPairOn_iff_deriv.mp h).2.2.1
theorem IsComplexQuasiDerivPairOn.ae_deriv_snd (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), deriv y₁ x = s x * y x + f x :=
  (isComplexQuasiDerivPairOn_iff_deriv.mp h).2.2.2
theorem IsComplexQuasiDerivPairOn.continuousOn_fst (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ContinuousOn y (sturmInterval a b) :=
  continuousOn_of_locallyAbsolutelyContinuousOn_sturmInterval h.1
theorem IsComplexQuasiDerivPairOn.continuousOn_snd (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ContinuousOn y₁ (sturmInterval a b) :=
  continuousOn_of_locallyAbsolutelyContinuousOn_sturmInterval h.2.1

/-- Almost-everywhere `HasDerivAt` for `y` on `sturmInterval a b`. -/
theorem IsComplexQuasiDerivPairOn.ae_hasDerivAt_fst (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), HasDerivAt y (y₁ x / p x) x := by
  filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval h.1,
    h.ae_deriv_fst] with x hd heq using heq ▸ hd.hasDerivAt

/-- Almost-everywhere `HasDerivAt` for `y₁` on `sturmInterval a b`. -/
theorem IsComplexQuasiDerivPairOn.ae_hasDerivAt_snd (h : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    ∀ᵐ x ∂volume.restrict (sturmInterval a b), HasDerivAt y₁ (s x * y x + f x) x := by
  filter_upwards [ae_differentiableAt_of_locallyAbsolutelyContinuousOn_sturmInterval h.2.1,
    h.ae_deriv_snd] with x hd heq using heq ▸ hd.hasDerivAt

/-- Continuity of any homogeneous solution `IsComplexQuasiDerivSolOn p s a b y` on `[a, b)`. -/
theorem IsComplexQuasiDerivSolOn.continuousOn (h : IsComplexQuasiDerivSolOn p s a b y) :
    ContinuousOn y (sturmInterval a b) := let ⟨_, hy⟩ := h; hy.continuousOn_fst

/-- Continuity of any Sturm–Liouville solution `IsComplexSLSolOn p q w lam a b y` on `[a, b)`. -/
theorem IsComplexSLSolOn.continuousOn {q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ}
    (h : IsComplexSLSolOn p q w lam a b y) : ContinuousOn y (sturmInterval a b) :=
  IsComplexQuasiDerivSolOn.continuousOn h

/-- Forward integral equations on `[a, c] ⊆ sturmInterval a b` for `IsComplexQuasiDerivPairOn`. -/
theorem IsComplexQuasiDerivPairOn.eq_add_intervalIntegral
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁) {c x : ℝ}
    (hc : c ∈ sturmInterval a b) (hx : x ∈ Icc a c) :
    y x = y a + (∫ t in a..x, y₁ t / p t) ∧
      y₁ x = y₁ a + ∫ t in a..x, (s t * y t + f t) := by
  have hsub : Icc a x ⊆ sturmInterval a b :=
    (Icc_subset_Icc_right hx.2).trans (Icc_subset_sturmInterval hc)
  have hsub_uIoc : uIoc a x ⊆ sturmInterval a b := by
    rw [uIoc_of_le hx.1]; exact Ioc_subset_Icc_self.trans hsub
  have hy_ac := (locallyAbsolutelyContinuousOn_iff.mp h.1) hx.1 hsub
  have hy₁_ac := (locallyAbsolutelyContinuousOn_iff.mp h.2.1) hx.1 hsub
  have hd_y : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt y (y₁ t / p t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp h.ae_hasDerivAt_fst]
      with t ht hmem using ht (hsub_uIoc hmem)
  have hd_y₁ : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt y₁ (s t * y t + f t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp h.ae_hasDerivAt_snd]
      with t ht hmem using ht (hsub_uIoc hmem)
  exact ⟨eq_add_of_sub_eq' (hy_ac.integral_eq_sub_of_ae_hasDerivAt hd_y).symm,
    eq_add_of_sub_eq' (hy₁_ac.integral_eq_sub_of_ae_hasDerivAt hd_y₁).symm⟩

end AccessorsAndContinuity

section CaratheodoryCore

private noncomputable def quasiDerivField (p s f : ℝ → ℂ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2 / p t, s t * z.1 + f t)

private lemma isCaratheodoryLipschitzOn_quasiDerivField {p s f : ℝ → ℂ} {a c : ℝ}
    (hac : a ≤ c) (hp : IntegrableOn (fun t ↦ (p t)⁻¹) (Icc a c) volume)
    (hs : IntegrableOn s (Icc a c) volume) (hf : IntegrableOn f (Icc a c) volume) :
    IsCaratheodoryLipschitzOn (quasiDerivField p s f) a c (fun t ↦ ‖(p t)⁻¹‖ + ‖s t‖) := by
  rw [isCaratheodoryLipschitzOn_iff]
  refine ⟨hac, hp.norm.add hs.norm,
    Eventually.of_forall fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _),
    fun z ↦ ?_, ?_, Eventually.of_forall fun t z w ↦ ?_⟩
  · have hdiv : (fun t ↦ quasiDerivField p s f t z) =
        fun t ↦ (z.2 * (p t)⁻¹, s t * z.1 + f t) := by
      ext t <;> simp [quasiDerivField, div_eq_mul_inv]
    rw [hdiv]
    exact (hp.aestronglyMeasurable.const_mul z.2).prodMk
      ((hs.aestronglyMeasurable.mul_const z.1).add hf.aestronglyMeasurable)
  · have h0 : (fun t ↦ quasiDerivField p s f t 0) = fun t ↦ ((0 : ℂ), f t) := by
      ext t <;> simp [quasiDerivField]
    rw [h0]; exact (ContinuousLinearMap.inr ℝ ℂ ℂ).integrable_comp hf
  · dsimp only [quasiDerivField]
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [Prod.fst_sub]
      rw [← sub_div, div_eq_mul_inv, norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_snd_le (z - w)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
    · dsimp only [Prod.snd_sub]
      rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_fst_le (z - w)) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))

private lemma integrableOn_div_and_affine_of_continuousOn {p s f y y₁ : ℝ → ℂ} {a c : ℝ}
    (hp : IntegrableOn (fun x ↦ (p x)⁻¹) (Icc a c) volume)
    (hs : IntegrableOn s (Icc a c) volume) (hf : IntegrableOn f (Icc a c) volume)
    (hy : ContinuousOn y (Icc a c)) (hy₁ : ContinuousOn y₁ (Icc a c)) :
    IntegrableOn (fun t ↦ y₁ t / p t) (Icc a c) volume ∧
      IntegrableOn (fun t ↦ s t * y t + f t) (Icc a c) volume := by
  have hdiv : (fun t ↦ y₁ t / p t) = fun t ↦ y₁ t * (p t)⁻¹ := by ext t; exact div_eq_mul_inv _ _
  rw [hdiv]
  exact ⟨hp.continuousOn_mul hy₁ isCompact_Icc, (hs.mul_continuousOn hy isCompact_Icc).add hf⟩

private lemma eqOn_forwardSol_of_continuousOn_and_eq_add_intervalIntegral
    {p s f y y₁ : ℝ → ℂ} {a c : ℝ} (hac : a ≤ c)
    (hp : IntegrableOn (fun x ↦ (p x)⁻¹) (Icc a c) volume)
    (hs : IntegrableOn s (Icc a c) volume) (hf : IntegrableOn f (Icc a c) volume)
    (hy : ContinuousOn y (Icc a c)) (hy₁ : ContinuousOn y₁ (Icc a c))
    (heq : ∀ x ∈ Icc a c,
      y x = y a + (∫ t in a..x, y₁ t / p t) ∧ y₁ x = y₁ a + ∫ t in a..x, (s t * y t + f t)) :
    EqOn (fun x ↦ (y x, y₁ x))
      ((isCaratheodoryLipschitzOn_quasiDerivField hac hp hs hf).forwardSol (y a, y₁ a))
      (Icc a c) := by
  set hLip := isCaratheodoryLipschitzOn_quasiDerivField hac hp hs hf
  refine hLip.eqOn_forwardSol_of_eq_add_intervalIntegral (hy.prodMk hy₁) fun x hx ↦ ?_
  have hint : IntervalIntegrable (fun t ↦ quasiDerivField p s f t (y t, y₁ t)) volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((hLip.integrableOn_comp (hy.prodMk hy₁)).mono_set (Icc_subset_Icc_right hx.2))
  have hc₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint
  have hc₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint
  ext
  · simpa only [Prod.fst_add, ContinuousLinearMap.coe_fst', Function.comp_def, quasiDerivField]
      using (heq x hx).1.trans (congrArg (y a + ·) hc₁)
  · simpa only [Prod.snd_add, ContinuousLinearMap.coe_snd', Function.comp_def, quasiDerivField]
      using (heq x hx).2.trans (congrArg (y₁ a + ·) hc₂)

/-- Equivalence of `ODE.IsComplexQuasiDerivPairOn` with continuity and compact-interval integral
equations when `1 / p, s, f ∈ L¹_loc(sturmInterval a b)`. -/
theorem isComplexQuasiDerivPairOn_iff_continuousOn_and_eq_add_intervalIntegral
    {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume) :
    IsComplexQuasiDerivPairOn p s f a b y y₁ ↔
      ContinuousOn y (sturmInterval a b) ∧ ContinuousOn y₁ (sturmInterval a b) ∧
        ∀ c ∈ sturmInterval a b, ∀ x ∈ Icc a c,
          y x = y a + (∫ t in a..x, y₁ t / p t) ∧
            y₁ x = y₁ a + ∫ t in a..x, (s t * y t + f t) := by
  refine ⟨fun h ↦ ⟨h.continuousOn_fst, h.continuousOn_snd,
    fun c hc x hx ↦ h.eq_add_intervalIntegral hc hx⟩, fun ⟨hy_c, hy₁_c, heq⟩ ↦ ?_⟩
  rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hp hs hf
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  have hper_c : ∀ c ∈ sturmInterval a b,
      (AbsolutelyContinuousOnInterval y a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c), HasDerivAt y (y₁ t / p t) t) ∧
      (AbsolutelyContinuousOnInterval y₁ a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c), HasDerivAt y₁ (s t * y t + f t) t) := by
    intro c hc
    have hsub := Icc_subset_sturmInterval hc
    obtain ⟨hint₁, hint₂⟩ := integrableOn_div_and_affine_of_continuousOn
      (hp c hc) (hs c hc) (hf c hc) (hy_c.mono hsub) (hy₁_c.mono hsub)
    exact ⟨(absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hc.1 hint₁).mpr fun x hx ↦ (heq c hc x hx).1,
      (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hc.1 hint₂).mpr fun x hx ↦ (heq c hc x hx).2⟩
  refine ⟨locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mpr fun c hc ↦ (hper_c c hc).1.1,
    locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mpr fun c hc ↦ (hper_c c hc).2.1,
    ae_restrict_sturmInterval_of_Icc fun c hc ↦ (hper_c c hc).1.2.mono fun _ hx ↦ hx.deriv,
    ae_restrict_sturmInterval_of_Icc fun c hc ↦ (hper_c c hc).2.2.mono fun _ hx ↦ hx.deriv⟩

private lemma continuousOn_bootstrap_of_eq_add_intervalIntegral {p s f y y₁ : ℝ → ℂ} {a c : ℝ}
    (hac : a ≤ c)
    (hp : IntegrableOn (fun x ↦ (p x)⁻¹) (Icc a c) volume)
    (hs : IntegrableOn s (Icc a c) volume) (hf : IntegrableOn f (Icc a c) volume)
    (heq : ∀ x ∈ Icc a c,
      y x = y a + (∫ t in a..x, y₁ t / p t) ∧ y₁ x = y₁ a + ∫ t in a..x, (s t * y t + f t)) :
    ContinuousOn y (Icc a c) ∧ ContinuousOn y₁ (Icc a c) := by
  let g₁ : ℝ → ℂ := fun t ↦ y₁ t / p t
  let g₂ : ℝ → ℂ := fun t ↦ s t * y t + f t
  let S₁ : Set ℝ := {r ∈ Icc a c | IntegrableOn g₁ (Icc a r) volume}
  let S₂ : Set ℝ := {r ∈ Icc a c | IntegrableOn g₂ (Icc a r) volume}
  let S : Set ℝ := S₁ ∩ S₂
  have ha_mem : a ∈ S := by
    refine ⟨⟨⟨le_rfl, hac⟩, ?_⟩, ⟨⟨le_rfl, hac⟩, ?_⟩⟩ <;> simp [IntegrableOn, Icc_self]
  have hS_bdd : BddAbove S := ⟨c, fun _ hr ↦ hr.1.1.2⟩
  have hS₁_bdd : BddAbove S₁ := ⟨c, fun _ hr ↦ hr.1.2⟩
  have hS₂_bdd : BddAbove S₂ := ⟨c, fun _ hr ↦ hr.1.2⟩
  let x₀ : ℝ := sSup S
  have hx₀_ge : a ≤ x₀ := le_csSup hS_bdd ha_mem
  have hx₀_le : x₀ ≤ c := csSup_le ⟨a, ha_mem⟩ fun _ hr ↦ hr.1.1.2
  have hcont_of_int₁ : ∀ {r : ℝ}, r ∈ Icc a c → IntegrableOn g₁ (Icc a r) volume →
      ContinuousOn y (Icc a r) := by
    intro r hr hi
    have hc₁ := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hr.1 ▸ hi)
    rw [uIcc_of_le hr.1] at hc₁
    exact (continuousOn_const.add hc₁).congr fun x hx ↦ (heq x ⟨hx.1, hx.2.trans hr.2⟩).1
  have hcont_of_int₂ : ∀ {r : ℝ}, r ∈ Icc a c → IntegrableOn g₂ (Icc a r) volume →
      ContinuousOn y₁ (Icc a r) := by
    intro r hr hi
    have hc₂ := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hr.1 ▸ hi)
    rw [uIcc_of_le hr.1] at hc₂
    exact (continuousOn_const.add hc₂).congr fun x hx ↦ (heq x ⟨hx.1, hx.2.trans hr.2⟩).2
  have hx₀_mem : x₀ ∈ S := by
    rcases hx₀_ge.eq_or_lt with heq_a | hlt_a
    · exact heq_a ▸ ha_mem
    · set hLip := isCaratheodoryLipschitzOn_quasiDerivField hac hp hs hf
      let U : ℝ → ℂ × ℂ := hLip.forwardSol (y a, y₁ a)
      have hU_cont : ContinuousOn U (Icc a c) := hLip.continuousOn_forwardSol (y a, y₁ a)
      have heq_Ico : ∀ r ∈ Ico a x₀, (y r, y₁ r) = U r := by
        intro r hr
        obtain ⟨u, huS, hru⟩ := (lt_csSup_iff hS_bdd ⟨a, ha_mem⟩).mp hr.2
        have hr_sub : Icc a r ⊆ Icc a c := Icc_subset_Icc_right (hr.2.le.trans hx₀_le)
        have hr_int₁ := huS.1.2.mono_set (Icc_subset_Icc_right hru.le)
        have hr_int₂ := huS.2.2.mono_set (Icc_subset_Icc_right hru.le)
        have hsol_r := eqOn_forwardSol_of_continuousOn_and_eq_add_intervalIntegral hr.1
          (hp.mono_set hr_sub) (hs.mono_set hr_sub) (hf.mono_set hr_sub)
          (hcont_of_int₁ ⟨hr.1, hr.2.le.trans hx₀_le⟩ hr_int₁)
          (hcont_of_int₂ ⟨hr.1, hr.2.le.trans hx₀_le⟩ hr_int₂)
          (fun x hx ↦ heq x (hr_sub hx)) ⟨hr.1, le_rfl⟩
        set hLip_r := isCaratheodoryLipschitzOn_quasiDerivField hr.1
          (hp.mono_set hr_sub) (hs.mono_set hr_sub) (hf.mono_set hr_sub)
        have hU_r := hLip_r.eqOn_forwardSol_of_eq_add_intervalIntegral (hU_cont.mono hr_sub)
          (fun x hx ↦ hLip.forwardSol_eq_add_intervalIntegral (y a, y₁ a) x (hr_sub hx))
          ⟨hr.1, le_rfl⟩
        exact hsol_r.trans hU_r.symm
      have hsub₀ : Icc a x₀ ⊆ Icc a c := Icc_subset_Icc_right hx₀_le
      obtain ⟨hUg₁, hUg₂⟩ := integrableOn_div_and_affine_of_continuousOn
        (hp.mono_set hsub₀) (hs.mono_set hsub₀) (hf.mono_set hsub₀)
        ((continuous_fst.comp_continuousOn hU_cont).mono hsub₀)
        ((continuous_snd.comp_continuousOn hU_cont).mono hsub₀)
      have hmeas : volume.restrict (Ico a x₀) = volume.restrict (Icc a x₀) :=
        Measure.restrict_congr_set Ico_ae_eq_Icc
      have hg₁_ico : IntegrableOn g₁ (Ico a x₀) volume :=
        (hUg₁.mono_set Ico_subset_Icc_self).congr_fun (fun r hr ↦ by
          dsimp only [g₁, Function.comp_def]; rw [← congrArg Prod.snd (heq_Ico r hr)])
          measurableSet_Ico
      have hg₂_ico : IntegrableOn g₂ (Ico a x₀) volume :=
        (hUg₂.mono_set Ico_subset_Icc_self).congr_fun (fun r hr ↦ by
          dsimp only [g₂, Function.comp_def]; rw [← congrArg Prod.fst (heq_Ico r hr)])
          measurableSet_Ico
      exact ⟨⟨⟨hx₀_ge, hx₀_le⟩, by simpa only [IntegrableOn, hmeas] using hg₁_ico⟩,
        ⟨⟨hx₀_ge, hx₀_le⟩, by simpa only [IntegrableOn, hmeas] using hg₂_ico⟩⟩
  suffices hx₀_eq : x₀ = c by
    rw [← hx₀_eq]
    exact ⟨hcont_of_int₁ hx₀_mem.1.1 hx₀_mem.1.2, hcont_of_int₂ hx₀_mem.2.1 hx₀_mem.2.2⟩
  by_contra hne
  have hlt : x₀ < c := lt_of_le_of_ne hx₀_le hne
  let r₁ : ℝ := sSup S₁
  let r₂ : ℝ := sSup S₂
  have hmin_le : r₁ ≤ x₀ ∨ r₂ ≤ x₀ := by
    by_contra! hgt
    let u : ℝ := (x₀ + min r₁ r₂) / 2
    have hlt_min : x₀ < min r₁ r₂ := lt_min hgt.1 hgt.2
    have hux₀ : x₀ < u := by dsimp only [u]; linarith
    obtain ⟨w₁, hw₁, huw₁⟩ := (lt_csSup_iff hS₁_bdd ⟨a, ha_mem.1⟩).mp
      (show u < r₁ by dsimp only [u]; linarith [min_le_left r₁ r₂])
    obtain ⟨w₂, hw₂, huw₂⟩ := (lt_csSup_iff hS₂_bdd ⟨a, ha_mem.2⟩).mp
      (show u < r₂ by dsimp only [u]; linarith [min_le_right r₁ r₂])
    exact not_le_of_gt hux₀ (le_csSup hS_bdd
      ⟨⟨⟨hx₀_ge.trans hux₀.le, huw₁.le.trans hw₁.1.2⟩,
          hw₁.2.mono_set (Icc_subset_Icc_right huw₁.le)⟩,
        ⟨⟨hx₀_ge.trans hux₀.le, huw₂.le.trans hw₂.1.2⟩,
          hw₂.2.mono_set (Icc_subset_Icc_right huw₂.le)⟩⟩)
  have hsub_tail : Ioc x₀ c ⊆ Icc a c := fun _ hx ↦ ⟨hx₀_ge.trans hx.1.le, hx.2⟩
  rcases hmin_le with hr₁_le | hr₂_le
  · have hy_tail : ∀ x ∈ Ioc x₀ c, y x = y a := by
      intro x hx
      have hnot_ioc : ¬ Integrable g₁ (volume.restrict (Ioc a x)) := fun hi ↦ by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hi
        exact not_lt_of_ge (le_csSup hS₁_bdd ⟨⟨hx₀_ge.trans hx.1.le, hx.2⟩, hi⟩)
          (hr₁_le.trans_lt hx.1)
      rw [(heq x (hsub_tail hx)).1,
        intervalIntegral.integral_of_le (hx₀_ge.trans hx.1.le), integral_undef hnot_ioc, add_zero]
    have hg₂_tail : IntegrableOn g₂ (Ioc x₀ c) volume :=
      (show IntegrableOn (fun x ↦ s x * y a + f x) (Ioc x₀ c) volume from
        ((hs.mono_set hsub_tail).mul_const (y a)).add (hf.mono_set hsub_tail)).congr_fun
        (fun x hx ↦ by dsimp only [g₂]; rw [hy_tail x hx]) measurableSet_Ioc
    have hg₂_all : IntegrableOn g₂ (Icc a c) volume :=
      Icc_union_Ioc_eq_Icc hx₀_ge hx₀_le ▸ hx₀_mem.2.2.union hg₂_tail
    have hg₁_all : IntegrableOn g₁ (Icc a c) volume := by
      have hdiv : g₁ = fun t ↦ y₁ t * (p t)⁻¹ := by ext t; exact div_eq_mul_inv _ _
      rw [hdiv]; exact hp.continuousOn_mul (hcont_of_int₂ ⟨hac, le_rfl⟩ hg₂_all) isCompact_Icc
    exact not_lt_of_ge (le_csSup hS₁_bdd ⟨⟨hac, le_rfl⟩, hg₁_all⟩) (hr₁_le.trans_lt hlt)
  · have hy₁_tail : ∀ x ∈ Ioc x₀ c, y₁ x = y₁ a := by
      intro x hx
      have hnot_ioc : ¬ Integrable g₂ (volume.restrict (Ioc a x)) := fun hi ↦ by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hi
        exact not_lt_of_ge (le_csSup hS₂_bdd ⟨⟨hx₀_ge.trans hx.1.le, hx.2⟩, hi⟩)
          (hr₂_le.trans_lt hx.1)
      rw [(heq x (hsub_tail hx)).2,
        intervalIntegral.integral_of_le (hx₀_ge.trans hx.1.le), integral_undef hnot_ioc, add_zero]
    have hg₁_tail : IntegrableOn g₁ (Ioc x₀ c) volume :=
      (show IntegrableOn (fun x ↦ y₁ a * (p x)⁻¹) (Ioc x₀ c) volume from
        (hp.mono_set hsub_tail).const_mul (y₁ a)).congr_fun
        (fun x hx ↦ by dsimp only [g₁]; rw [hy₁_tail x hx, div_eq_mul_inv]) measurableSet_Ioc
    have hg₁_all : IntegrableOn g₁ (Icc a c) volume :=
      Icc_union_Ioc_eq_Icc hx₀_ge hx₀_le ▸ hx₀_mem.1.2.union hg₁_tail
    have hg₂_all : IntegrableOn g₂ (Icc a c) volume :=
      (hs.mul_continuousOn (hcont_of_int₁ ⟨hac, le_rfl⟩ hg₁_all) isCompact_Icc).add hf
    exact not_lt_of_ge (le_csSup hS₂_bdd ⟨⟨hac, le_rfl⟩, hg₂_all⟩) (hr₂_le.trans_lt hlt)

/-- **Compact-interval integral characterization of `ODE.IsComplexQuasiDerivPairOn`.**
When `1 / p, s, f ∈ L¹_loc(sturmInterval a b)`, `(y, y₁)` is a complex Carathéodory
quasi-derivative pair on `sturmInterval a b` iff it satisfies the integral equations on every
compact `[a, c] ⊆ sturmInterval a b`. -/
theorem isComplexQuasiDerivPairOn_iff_eq_add_intervalIntegral
    {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume) :
    IsComplexQuasiDerivPairOn p s f a b y y₁ ↔
      ∀ c ∈ sturmInterval a b, ∀ x ∈ Icc a c,
        y x = y a + (∫ t in a..x, y₁ t / p t) ∧
          y₁ x = y₁ a + ∫ t in a..x, (s t * y t + f t) := by
  rw [isComplexQuasiDerivPairOn_iff_continuousOn_and_eq_add_intervalIntegral hp hs hf]
  refine ⟨fun h ↦ h.2.2, fun heq ↦ ⟨?_, ?_, heq⟩⟩ <;>
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := exists_gt_mem_sturmInterval hx
    have hcont := continuousOn_bootstrap_of_eq_add_intervalIntegral hc.1
      (hp.integrableOn_compact_subset (Icc_subset_sturmInterval hc) isCompact_Icc)
      (hs.integrableOn_compact_subset (Icc_subset_sturmInterval hc) isCompact_Icc)
      (hf.integrableOn_compact_subset (Icc_subset_sturmInterval hc) isCompact_Icc) (heq c hc)
    first
    | exact (hcont.1 x ⟨hx.1, hxc.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hxc, fun _ ⟨hz₁, hz₂⟩ ↦ ⟨hz₂.1, hz₁.le⟩⟩)
    | exact (hcont.2 x ⟨hx.1, hxc.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, hxc, fun _ ⟨hz₁, hz₂⟩ ↦ ⟨hz₂.1, hz₁.le⟩⟩)

end CaratheodoryCore

section CongruenceAndLinearity

/-- `Set.EqOn` congruence of `ODE.IsComplexQuasiDerivPairOn` on `sturmInterval a b`. -/
theorem IsComplexQuasiDerivPairOn.congr {p s f y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (h : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hy : EqOn y z (sturmInterval a b)) (hy₁ : EqOn y₁ z₁ (sturmInterval a b)) :
    IsComplexQuasiDerivPairOn p s f a b z z₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [locallyAbsolutelyContinuousOn_iff]; intro α β hαβ hsub
    exact ((locallyAbsolutelyContinuousOn_iff.mp h.1) hαβ hsub).congr
      (by rw [uIcc_of_le hαβ]; exact fun t ht ↦ hy (hsub ht))
  · rw [locallyAbsolutelyContinuousOn_iff]; intro α β hαβ hsub
    exact ((locallyAbsolutelyContinuousOn_iff.mp h.2.1) hαβ hsub).congr
      (by rw [uIcc_of_le hαβ]; exact fun t ht ↦ hy₁ (hsub ht))
  · filter_upwards [h.ae_derivWithin_fst, ae_restrict_mem (measurableSet_sturmInterval a b)]
      with x hdx hx using by rw [derivWithin_congr hy.symm (hy hx).symm, hdx, hy₁ hx]
  · filter_upwards [h.ae_derivWithin_snd, ae_restrict_mem (measurableSet_sturmInterval a b)]
      with x hdx hx using by rw [derivWithin_congr hy₁.symm (hy₁ hx).symm, hdx, hy hx]

/-- `Set.EqOn` congruence of `ODE.IsComplexQuasiDerivSolOn` on `sturmInterval a b`. -/
theorem IsComplexQuasiDerivSolOn.congr {p s y z : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (h : IsComplexQuasiDerivSolOn p s a b y) (hy : EqOn y z (sturmInterval a b)) :
    IsComplexQuasiDerivSolOn p s a b z :=
  let ⟨y₁, hy₁⟩ := h; ⟨y₁, hy₁.congr hy (eqOn_refl y₁ _)⟩

/-- `Set.EqOn` congruence of `ODE.IsComplexSLSolOn` on `sturmInterval a b`. -/
theorem IsComplexSLSolOn.congr {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    {y z : ℝ → ℂ} (h : IsComplexSLSolOn p q w lam a b y) (hy : EqOn y z (sturmInterval a b)) :
    IsComplexSLSolOn p q w lam a b z :=
  IsComplexQuasiDerivSolOn.congr h hy

/-- Almost-everywhere coefficient congruence of `ODE.IsComplexQuasiDerivPairOn`. -/
theorem IsComplexQuasiDerivPairOn.congr_ae_coeffs {p p' s s' f f' y y₁ : ℝ → ℂ}
    {a : ℝ} {b : WithTop ℝ} (h : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hp : p =ᵐ[volume.restrict (sturmInterval a b)] p')
    (hs : s =ᵐ[volume.restrict (sturmInterval a b)] s')
    (hf : f =ᵐ[volume.restrict (sturmInterval a b)] f') :
    IsComplexQuasiDerivPairOn p' s' f' a b y y₁ := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · filter_upwards [h.ae_derivWithin_fst, hp] with x hdx hpx; rw [hdx, hpx]
  · filter_upwards [h.ae_derivWithin_snd, hs, hf] with x hdx hsx hfx; rw [hdx, hsx, hfx]

/-- The zero pair `(0, 0)` solves the homogeneous quasi-derivative equation on `[a, b)`. -/
theorem isComplexQuasiDerivPairOn_zero (p s : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) :
    IsComplexQuasiDerivPairOn p s 0 a b 0 0 := by
  have hac : LocallyAbsolutelyContinuousOn (0 : ℝ → ℂ) (sturmInterval a b) :=
    (LipschitzWith.const (0 : ℂ)).locallyAbsolutelyContinuousOn (sturmInterval a b)
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  exact ⟨hac, hac, Eventually.of_forall fun _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp⟩

/-- The zero function solves `IsComplexQuasiDerivSolOn p s a b 0`. -/
theorem isComplexQuasiDerivSolOn_zero (p s : ℝ → ℂ) (a : ℝ) (b : WithTop ℝ) :
    IsComplexQuasiDerivSolOn p s a b 0 := ⟨0, isComplexQuasiDerivPairOn_zero p s a b⟩

/-- The zero function solves `IsComplexSLSolOn p q w lam a b 0`. -/
theorem isComplexSLSolOn_zero (p q : ℝ → ℂ) (w : ℝ → ℝ) (lam : ℂ) (a : ℝ) (b : WithTop ℝ) :
    IsComplexSLSolOn p q w lam a b 0 := isComplexQuasiDerivSolOn_zero p _ a b

private lemma locallyAbsolutelyContinuousOn_add {E : Type*} [NormedAddCommGroup E]
    {u v : ℝ → E} {U : Set ℝ} (hu : LocallyAbsolutelyContinuousOn u U)
    (hv : LocallyAbsolutelyContinuousOn v U) :
    LocallyAbsolutelyContinuousOn (u + v) U := by
  rw [locallyAbsolutelyContinuousOn_iff] at hu hv ⊢
  exact fun _ _ hab hsub ↦ (hu hab hsub).add (hv hab hsub)

private lemma locallyAbsolutelyContinuousOn_const_mul {c : ℂ} {u : ℝ → ℂ} {U : Set ℝ}
    (hu : LocallyAbsolutelyContinuousOn u U) :
    LocallyAbsolutelyContinuousOn (fun x ↦ c * u x) U := by
  rw [locallyAbsolutelyContinuousOn_iff] at hu ⊢
  intro α β hαβ hsub
  have hlip : LipschitzWith ‖c‖₊ (fun z : ℂ ↦ c * z) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by simp [dist_eq_norm, ← mul_sub]
  exact hlip.comp_absolutelyContinuousOnInterval (hu hαβ hsub)

/-- Addition of `ODE.IsComplexQuasiDerivPairOn` pairs on `sturmInterval a b`. -/
theorem IsComplexQuasiDerivPairOn.add {p s f g y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s g a b z z₁) :
    IsComplexQuasiDerivPairOn p s (f + g) a b (y + z) (y₁ + z₁) := by
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  refine ⟨locallyAbsolutelyContinuousOn_add hy.1 hz.1,
    locallyAbsolutelyContinuousOn_add hy.2.1 hz.2.1, ?_, ?_⟩
  · filter_upwards [hy.ae_hasDerivAt_fst, hz.ae_hasDerivAt_fst] with x hdy hdz
    simpa only [Pi.add_apply, add_div] using (hdy.add hdz).deriv
  · filter_upwards [hy.ae_hasDerivAt_snd, hz.ae_hasDerivAt_snd] with x hdy hdz
    have hd := (hdy.add hdz).deriv
    change deriv (fun t ↦ y₁ t + z₁ t) x = _ at hd
    change deriv (y₁ + z₁) x = s x * (y x + z x) + (f x + g x)
    rw [Pi.add_def, hd]; ring

/-- `ℂ`-module scalar multiplication `c • y` on `ODE.IsComplexQuasiDerivPairOn`. -/
theorem IsComplexQuasiDerivPairOn.smul {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (c : ℂ) (hy : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    IsComplexQuasiDerivPairOn p s (c • f) a b (c • y) (c • y₁) := by
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  refine ⟨locallyAbsolutelyContinuousOn_const_mul hy.1,
    locallyAbsolutelyContinuousOn_const_mul hy.2.1, ?_, ?_⟩
  · filter_upwards [hy.ae_hasDerivAt_fst] with x hdy
    have hd := (hdy.const_mul c).deriv
    change deriv (fun t ↦ c * y t) x = c * y₁ x / p x
    rw [hd, mul_div_assoc]
  · filter_upwards [hy.ae_hasDerivAt_snd] with x hdy
    have hd := (hdy.const_mul c).deriv
    change deriv (fun t ↦ c * y₁ t) x = s x * (c * y x) + c * f x
    rw [hd]; ring

theorem IsComplexQuasiDerivPairOn.neg {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁) :
    IsComplexQuasiDerivPairOn p s (-f) a b (-y) (-y₁) := by
  simpa only [neg_one_smul] using hy.smul (-1 : ℂ)

theorem IsComplexQuasiDerivPairOn.sub {p s f g y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s g a b z z₁) :
    IsComplexQuasiDerivPairOn p s (f - g) a b (y - z) (y₁ - z₁) := by
  simpa only [sub_eq_add_neg] using hy.add hz.neg

theorem IsComplexQuasiDerivPairOn.add_homogeneous {p s y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s 0 a b z z₁) :
    IsComplexQuasiDerivPairOn p s 0 a b (y + z) (y₁ + z₁) := by
  simpa only [add_zero] using hy.add hz

theorem IsComplexQuasiDerivPairOn.sub_homogeneous {p s y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s 0 a b z z₁) :
    IsComplexQuasiDerivPairOn p s 0 a b (y - z) (y₁ - z₁) := by
  simpa only [sub_zero] using hy.sub hz

theorem IsComplexQuasiDerivPairOn.smul_homogeneous {p s y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (c : ℂ) (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁) :
    IsComplexQuasiDerivPairOn p s 0 a b (c • y) (c • y₁) := by
  simpa only [smul_zero] using hy.smul c
theorem IsComplexQuasiDerivSolOn.add {p s y z : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivSolOn p s a b y) (hz : IsComplexQuasiDerivSolOn p s a b z) :
    IsComplexQuasiDerivSolOn p s a b (y + z) :=
  let ⟨y₁, hy₁⟩ := hy; let ⟨z₁, hz₁⟩ := hz; ⟨y₁ + z₁, hy₁.add_homogeneous hz₁⟩
theorem IsComplexQuasiDerivSolOn.sub {p s y z : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivSolOn p s a b y) (hz : IsComplexQuasiDerivSolOn p s a b z) :
    IsComplexQuasiDerivSolOn p s a b (y - z) :=
  let ⟨y₁, hy₁⟩ := hy; let ⟨z₁, hz₁⟩ := hz; ⟨y₁ - z₁, hy₁.sub_homogeneous hz₁⟩
theorem IsComplexQuasiDerivSolOn.smul {p s y : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (c : ℂ) (hy : IsComplexQuasiDerivSolOn p s a b y) :
    IsComplexQuasiDerivSolOn p s a b (c • y) :=
  let ⟨y₁, hy₁⟩ := hy; ⟨c • y₁, hy₁.smul_homogeneous c⟩
theorem IsComplexSLSolOn.add {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    {y z : ℝ → ℂ} (hy : IsComplexSLSolOn p q w lam a b y)
    (hz : IsComplexSLSolOn p q w lam a b z) :
    IsComplexSLSolOn p q w lam a b (y + z) := IsComplexQuasiDerivSolOn.add hy hz
theorem IsComplexSLSolOn.smul {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam : ℂ} {a : ℝ} {b : WithTop ℝ}
    {y : ℝ → ℂ} (c : ℂ) (hy : IsComplexSLSolOn p q w lam a b y) :
    IsComplexSLSolOn p q w lam a b (c • y) := IsComplexQuasiDerivSolOn.smul c hy

/-- Spectral-parameter shift rewriting `IsComplexSLPairOn` at `lam` as an inhomogeneous pair at
`lam₀`. -/
theorem IsComplexSLPairOn.to_inhomogeneous_shift {p q : ℝ → ℂ} {w : ℝ → ℝ} {lam lam₀ : ℂ}
    {a : ℝ} {b : WithTop ℝ} {y y₁ : ℝ → ℂ} (h : IsComplexSLPairOn p q w lam a b y y₁) :
    IsComplexQuasiDerivPairOn p (fun x ↦ q x - (w x : ℂ) * lam₀)
      (fun x ↦ (lam₀ - lam) * (w x : ℂ) * y x) a b y y₁ := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  filter_upwards [h.ae_derivWithin_snd] with x hdx; rw [hdx, Pi.zero_apply, add_zero]; ring

/-- **Uniqueness of continuous quasi-derivatives** when `p ≠ 0` a.e. on `sturmInterval a b`. -/
theorem eqOn_of_ae_derivWithin_div_eq {p y y₁ z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hy₁ : ContinuousOn y₁ (sturmInterval a b)) (hz₁ : ContinuousOn z₁ (sturmInterval a b))
    (hd₁ : ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y (sturmInterval a b) x = y₁ x / p x)
    (hd₂ : ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      derivWithin y (sturmInterval a b) x = z₁ x / p x) :
    EqOn y₁ z₁ (sturmInterval a b) := by
  have hae_eq : ∀ᵐ x ∂volume.restrict (sturmInterval a b), y₁ x - z₁ x = 0 := by
    filter_upwards [hp₀, hd₁, hd₂] with x hpx hx₁ hx₂
    exact (div_eq_zero_iff.mp (by rw [sub_div, ← hx₁, ← hx₂, sub_self])).resolve_right hpx
  have hnull : volume ({x ∈ sturmInterval a b | y₁ x - z₁ x ≠ 0}) = 0 := by
    simpa only [ae_iff, not_imp] using
      (ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hae_eq
  intro x hx
  by_contra hne
  have hpos : 0 < ‖y₁ x - z₁ x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨c, hc, hxc⟩ := exists_gt_mem_sturmInterval hx
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (((hy₁.sub hz₁).mono (Icc_subset_sturmInterval hc)) x ⟨hx.1, hxc.le⟩)
    (‖y₁ x - z₁ x‖ / 2) (half_pos hpos)
  let r : ℝ := min (x + δ / 2) c
  have hxr : x < r := lt_min (by linarith) hxc
  have hsub_null : Icc x r ⊆ {t ∈ sturmInterval a b | y₁ t - z₁ t ≠ 0} := by
    intro t ht
    have htc : t ∈ Icc a c := ⟨hx.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩
    refine ⟨Icc_subset_sturmInterval hc htc, fun hzero ↦ ?_⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2.trans (min_le_left (x + δ / 2) c)]
    have hlt := hδ htc hdist
    rw [dist_eq_norm, Pi.sub_apply, Pi.sub_apply, hzero, zero_sub, norm_neg] at hlt; linarith
  have hvol_zero : volume (Icc x r) = 0 := measure_mono_null hsub_null hnull
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol_zero; linarith

/-- Uniqueness of the continuous quasi-derivative component when `p ≠ 0` a.e. on `[a, b)`. -/
theorem IsComplexQuasiDerivPairOn.eqOn_snd {p s₁ f₁ s₂ f₂ y y₁ z₁ : ℝ → ℂ}
    {a : ℝ} {b : WithTop ℝ} (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hy : IsComplexQuasiDerivPairOn p s₁ f₁ a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s₂ f₂ a b y z₁) :
    EqOn y₁ z₁ (sturmInterval a b) :=
  eqOn_of_ae_derivWithin_div_eq hp₀ hy.continuousOn_snd hz.continuousOn_snd
    hy.ae_derivWithin_fst hz.ae_derivWithin_fst

end CongruenceAndLinearity

end QuasiDerivPredicates

/-! ### 3. Global Carathéodory IVP, Wronskian, fundamental basis, variation of parameters, Green -/

section IVPAndWronskian

/-- Global Carathéodory initial-value trajectory `x ↦ (y x, y₁ x)` for `(p y')' = s y + f`
anchored at `x = a` with initial data `(v₀, v₁) ∈ ℂ × ℂ`. -/
noncomputable def complexQuasiDerivIVP (p s f : ℝ → ℂ) (a : ℝ) (v₀ v₁ : ℂ) (x : ℝ) : ℂ × ℂ :=
  @dite _ (a ≤ x ∧ IntegrableOn (fun t ↦ (p t)⁻¹) (Icc a x) volume ∧
      IntegrableOn s (Icc a x) volume ∧ IntegrableOn f (Icc a x) volume)
    (Classical.propDecidable _)
    (fun h ↦
      (isCaratheodoryLipschitzOn_quasiDerivField h.1 h.2.1 h.2.2.1 h.2.2.2).forwardSol (v₀, v₁) x)
    (fun _ ↦ (v₀, v₁))

private lemma complexQuasiDerivIVP_eq_on_Icc {p s f : ℝ → ℂ} {a c : ℝ} (v₀ v₁ : ℂ)
    (hac : a ≤ c) (hp : IntegrableOn (fun t ↦ (p t)⁻¹) (Icc a c) volume)
    (hs : IntegrableOn s (Icc a c) volume) (hf : IntegrableOn f (Icc a c) volume) :
    EqOn (complexQuasiDerivIVP p s f a v₀ v₁)
      ((isCaratheodoryLipschitzOn_quasiDerivField hac hp hs hf).forwardSol (v₀, v₁)) (Icc a c) := by
  intro x hx
  have hsub : Icc a x ⊆ Icc a c := Icc_subset_Icc_right hx.2
  have hx_cond : a ≤ x ∧ IntegrableOn (fun t ↦ (p t)⁻¹) (Icc a x) volume ∧
      IntegrableOn s (Icc a x) volume ∧ IntegrableOn f (Icc a x) volume :=
    ⟨hx.1, hp.mono_set hsub, hs.mono_set hsub, hf.mono_set hsub⟩
  dsimp only [complexQuasiDerivIVP]
  rw [dite_eq_left_of_eq_true (eq_true hx_cond)]
  set hLip_c := isCaratheodoryLipschitzOn_quasiDerivField hac hp hs hf
  set hLip_x := isCaratheodoryLipschitzOn_quasiDerivField hx_cond.1 hx_cond.2.1
    hx_cond.2.2.1 hx_cond.2.2.2
  exact (hLip_x.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hLip_c.continuousOn_forwardSol (v₀, v₁)).mono hsub)
    (fun t ht ↦ hLip_c.forwardSol_eq_add_intervalIntegral (v₀, v₁) t (hsub ht))
    ⟨hx.1, le_rfl⟩).symm

@[simp, grind =]
theorem complexQuasiDerivIVP_initial (p s f : ℝ → ℂ) (a : ℝ) (v₀ v₁ : ℂ) :
    complexQuasiDerivIVP p s f a v₀ v₁ a = (v₀, v₁) := by
  have ha_cond : a ≤ a ∧ IntegrableOn (fun t ↦ (p t)⁻¹) (Icc a a) volume ∧
      IntegrableOn s (Icc a a) volume ∧ IntegrableOn f (Icc a a) volume := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> simp [IntegrableOn, Icc_self]
  dsimp only [complexQuasiDerivIVP]
  rw [dite_eq_left_of_eq_true (eq_true ha_cond)]
  exact (isCaratheodoryLipschitzOn_quasiDerivField ha_cond.1 ha_cond.2.1 ha_cond.2.2.1
    ha_cond.2.2.2).forwardSol_initial (v₀, v₁)

/-- **Global Carathéodory IVP existence.** When `1 / p, s, f ∈ L¹_loc(sturmInterval a b)`, the
components of `ODE.complexQuasiDerivIVP p s f a v₀ v₁` form a global `IsComplexQuasiDerivPairOn`
pair on `sturmInterval a b`. -/
theorem isComplexQuasiDerivPairOn_complexQuasiDerivIVP {p s f : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume) (v₀ v₁ : ℂ) :
    IsComplexQuasiDerivPairOn p s f a b
      (fun x ↦ (complexQuasiDerivIVP p s f a v₀ v₁ x).1)
      (fun x ↦ (complexQuasiDerivIVP p s f a v₀ v₁ x).2) := by
  rw [isComplexQuasiDerivPairOn_iff_eq_add_intervalIntegral hp hs hf]
  rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hp hs hf
  intro c hc x hx
  set hLip := isCaratheodoryLipschitzOn_quasiDerivField hc.1 (hp c hc) (hs c hc) (hf c hc)
  have heq_on := complexQuasiDerivIVP_eq_on_Icc v₀ v₁ hc.1 (hp c hc) (hs c hc) (hf c hc)
  have hsol := hLip.forwardSol_eq_add_intervalIntegral (v₀, v₁) x hx
  have hint : IntervalIntegrable (fun t ↦ quasiDerivField p s f t (hLip.forwardSol (v₀, v₁) t))
      volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      ((hLip.integrableOn_comp (hLip.continuousOn_forwardSol (v₀, v₁))).mono_set
        (Icc_subset_Icc_right hx.2))
  have hpt : ∀ t ∈ uIoc a x,
      quasiDerivField p s f t (complexQuasiDerivIVP p s f a v₀ v₁ t) =
        quasiDerivField p s f t (hLip.forwardSol (v₀, v₁) t) := by
    intro t ht; rw [uIoc_of_le hx.1] at ht; rw [heq_on ⟨ht.1.le, ht.2.trans hx.2⟩]
  have hint_ivp : IntervalIntegrable
      (fun t ↦ quasiDerivField p s f t (complexQuasiDerivIVP p s f a v₀ v₁ t)) volume a x :=
    hint.congr fun t ht ↦ (hpt t ht).symm
  have hivp_x : complexQuasiDerivIVP p s f a v₀ v₁ x =
      (v₀, v₁) + ∫ t in a..x, quasiDerivField p s f t (complexQuasiDerivIVP p s f a v₀ v₁ t) := by
    rw [heq_on hx, intervalIntegral.integral_congr_ae (Eventually.of_forall hpt), hsol]
  have hcomm₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint_ivp
  have hcomm₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint_ivp
  simp only [complexQuasiDerivIVP_initial]
  exact ⟨by simpa only [Prod.fst_add, ContinuousLinearMap.coe_fst', Function.comp_def,
      quasiDerivField] using (congrArg Prod.fst hivp_x).trans (congrArg (v₀ + ·) hcomm₁.symm),
    by simpa only [Prod.snd_add, ContinuousLinearMap.coe_snd', Function.comp_def,
      quasiDerivField] using (congrArg Prod.snd hivp_x).trans (congrArg (v₁ + ·) hcomm₂.symm)⟩

/-- **Global Carathéodory IVP uniqueness.** When `1 / p, s ∈ L¹_loc(sturmInterval a b)`, any two
`IsComplexQuasiDerivPairOn p s f a b` pairs with equal initial values at `a` agree on `[a, b)`. -/
theorem eqOn_of_isComplexQuasiDerivPairOn_ivp {p s f y y₁ z z₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s f a b z z₁)
    (h₀ : y a = z a) (h₁ : y₁ a = z₁ a) :
    EqOn y z (sturmInterval a b) ∧ EqOn y₁ z₁ (sturmInterval a b) := by
  have hd : IsComplexQuasiDerivPairOn p s 0 a b (y - z) (y₁ - z₁) := by
    simpa only [sub_self] using hy.sub hz
  have hz₀ := isComplexQuasiDerivPairOn_zero p s a b
  rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hp hs
  have hzero : ∀ c ∈ sturmInterval a b, ((y - z) c, (y₁ - z₁) c) = (0, 0) := by
    intro c hc
    have hsub := Icc_subset_sturmInterval hc
    have he₁ := eqOn_forwardSol_of_continuousOn_and_eq_add_intervalIntegral hc.1 (hp c hc) (hs c hc)
      integrableOn_zero (hd.continuousOn_fst.mono hsub) (hd.continuousOn_snd.mono hsub)
      (fun x hx ↦ hd.eq_add_intervalIntegral hc hx) ⟨hc.1, le_rfl⟩
    have he₂ := eqOn_forwardSol_of_continuousOn_and_eq_add_intervalIntegral hc.1 (hp c hc) (hs c hc)
      integrableOn_zero (hz₀.continuousOn_fst.mono hsub) (hz₀.continuousOn_snd.mono hsub)
      (fun x hx ↦ hz₀.eq_add_intervalIntegral hc hx) ⟨hc.1, le_rfl⟩
    have hinit : ((y - z) a, (y₁ - z₁) a) = ((0 : ℝ → ℂ) a, (0 : ℝ → ℂ) a) := by
      simp [sub_eq_zero.mpr h₀, sub_eq_zero.mpr h₁]
    rw [hinit] at he₁
    exact he₁.trans he₂.symm
  exact ⟨fun c hc ↦ sub_eq_zero.mp (congrArg Prod.fst (hzero c hc)),
    fun c hc ↦ sub_eq_zero.mp (congrArg Prod.snd (hzero c hc))⟩

/-- First canonical fundamental basis solution `φ` of `(p y')' = s y` anchored at `a`. -/
noncomputable def complexQuasiDerivBasis₁ (p s : ℝ → ℂ) (a x : ℝ) : ℂ :=
  (complexQuasiDerivIVP p s 0 a 1 0 x).1

/-- Quasi-derivative `φ₁` of `ODE.complexQuasiDerivBasis₁` anchored at `a`. -/
noncomputable def complexQuasiDerivBasis₁Deriv (p s : ℝ → ℂ) (a x : ℝ) : ℂ :=
  (complexQuasiDerivIVP p s 0 a 1 0 x).2

/-- Second canonical fundamental basis solution `ψ` of `(p y')' = s y` anchored at `a`. -/
noncomputable def complexQuasiDerivBasis₂ (p s : ℝ → ℂ) (a x : ℝ) : ℂ :=
  (complexQuasiDerivIVP p s 0 a 0 1 x).1

/-- Quasi-derivative `ψ₁` of `ODE.complexQuasiDerivBasis₂` anchored at `a`. -/
noncomputable def complexQuasiDerivBasis₂Deriv (p s : ℝ → ℂ) (a x : ℝ) : ℂ :=
  (complexQuasiDerivIVP p s 0 a 0 1 x).2

theorem complexQuasiDerivBasis₁_def (p s : ℝ → ℂ) (a x : ℝ) :
    complexQuasiDerivBasis₁ p s a x = (complexQuasiDerivIVP p s 0 a 1 0 x).1 := by rfl
theorem complexQuasiDerivBasis₁Deriv_def (p s : ℝ → ℂ) (a x : ℝ) :
    complexQuasiDerivBasis₁Deriv p s a x = (complexQuasiDerivIVP p s 0 a 1 0 x).2 := by rfl
theorem complexQuasiDerivBasis₂_def (p s : ℝ → ℂ) (a x : ℝ) :
    complexQuasiDerivBasis₂ p s a x = (complexQuasiDerivIVP p s 0 a 0 1 x).1 := by rfl
theorem complexQuasiDerivBasis₂Deriv_def (p s : ℝ → ℂ) (a x : ℝ) :
    complexQuasiDerivBasis₂Deriv p s a x = (complexQuasiDerivIVP p s 0 a 0 1 x).2 := by rfl

@[simp, grind =] theorem complexQuasiDerivBasis₁_initial (p s : ℝ → ℂ) (a : ℝ) :
    complexQuasiDerivBasis₁ p s a a = 1 := by simp [complexQuasiDerivBasis₁_def]
@[simp, grind =] theorem complexQuasiDerivBasis₁Deriv_initial (p s : ℝ → ℂ) (a : ℝ) :
    complexQuasiDerivBasis₁Deriv p s a a = 0 := by simp [complexQuasiDerivBasis₁Deriv_def]
@[simp, grind =] theorem complexQuasiDerivBasis₂_initial (p s : ℝ → ℂ) (a : ℝ) :
    complexQuasiDerivBasis₂ p s a a = 0 := by simp [complexQuasiDerivBasis₂_def]
@[simp, grind =] theorem complexQuasiDerivBasis₂Deriv_initial (p s : ℝ → ℂ) (a : ℝ) :
    complexQuasiDerivBasis₂Deriv p s a a = 1 := by simp [complexQuasiDerivBasis₂Deriv_def]

/-- `(complexQuasiDerivBasis₁, complexQuasiDerivBasis₁Deriv)` solves `(p y')' = s y` on `[a, b)`. -/
theorem isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ {p s : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume) :
    IsComplexQuasiDerivPairOn p s 0 a b
      (complexQuasiDerivBasis₁ p s a) (complexQuasiDerivBasis₁Deriv p s a) :=
  isComplexQuasiDerivPairOn_complexQuasiDerivIVP hp hs locallyIntegrableOn_zero 1 0

/-- `(complexQuasiDerivBasis₂, complexQuasiDerivBasis₂Deriv)` solves `(p y')' = s y` on `[a, b)`. -/
theorem isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ {p s : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume) :
    IsComplexQuasiDerivPairOn p s 0 a b
      (complexQuasiDerivBasis₂ p s a) (complexQuasiDerivBasis₂Deriv p s a) :=
  isComplexQuasiDerivPairOn_complexQuasiDerivIVP hp hs locallyIntegrableOn_zero 0 1

/-- **Constancy of the complex quasi-Wronskian** on `sturmInterval a b`. -/
theorem scalarWronskian_eq_of_isComplexQuasiDerivPairOn {p s y y₁ z z₁ : ℝ → ℂ}
    {a : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s 0 a b z z₁)
    {x : ℝ} (hx : x ∈ sturmInterval a b) :
    TauCeti.scalarWronskian y y₁ z z₁ x = TauCeti.scalarWronskian y y₁ z z₁ a := by
  have hsub := Icc_subset_sturmInterval hx
  have hsub_uIoc : uIoc a x ⊆ sturmInterval a b := by
    rw [uIoc_of_le hx.1]; exact Ioc_subset_Icc_self.trans hsub
  have hy_ac := (locallyAbsolutelyContinuousOn_iff.mp hy.1) hx.1 hsub
  have hy₁_ac := (locallyAbsolutelyContinuousOn_iff.mp hy.2.1) hx.1 hsub
  have hz_ac := (locallyAbsolutelyContinuousOn_iff.mp hz.1) hx.1 hsub
  have hz₁_ac := (locallyAbsolutelyContinuousOn_iff.mp hz.2.1) hx.1 hsub
  have hdy : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt y (y₁ t / p t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy.ae_hasDerivAt_fst]
      with t ht hmem using ht (hsub_uIoc hmem)
  have hdy₁ : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt y₁ (s t * y t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy.ae_hasDerivAt_snd]
      with t ht hmem using by simpa only [Pi.zero_apply, add_zero] using ht (hsub_uIoc hmem)
  have hdz : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt z (z₁ t / p t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hz.ae_hasDerivAt_fst]
      with t ht hmem using ht (hsub_uIoc hmem)
  have hdz₁ : ∀ᵐ t, t ∈ uIoc a x → HasDerivAt z₁ (s t * z t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hz.ae_hasDerivAt_snd]
      with t ht hmem using by simpa only [Pi.zero_apply, add_zero] using ht (hsub_uIoc hmem)
  have hibp₁ := hy_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hz₁_ac hdy hdz₁
  have hibp₂ := hy₁_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hz_ac hdy₁ hdz
  have hint_eq₁ : (∫ t in a..x, y t * (s t * z t)) = ∫ t in a..x, (s t * y t) * z t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hint_eq₂ : (∫ t in a..x, (y₁ t / p t) * z₁ t) = ∫ t in a..x, y₁ t * (z₁ t / p t) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [div_eq_mul_inv]; ring
  rw [hint_eq₁, hint_eq₂] at hibp₁
  rw [TauCeti.scalarWronskian_apply, TauCeti.scalarWronskian_apply]
  linear_combination hibp₂ - hibp₁

/-- Unit quasi-Wronskian `W(φ, ψ) ≡ 1` of the canonical fundamental basis on `sturmInterval a b`. -/
theorem scalarWronskian_complexQuasiDerivBasis {p s : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    {x : ℝ} (hx : x ∈ sturmInterval a b) :
    TauCeti.scalarWronskian
      (complexQuasiDerivBasis₁ p s a) (complexQuasiDerivBasis₁Deriv p s a)
      (complexQuasiDerivBasis₂ p s a) (complexQuasiDerivBasis₂Deriv p s a) x = 1 := by
  rw [scalarWronskian_eq_of_isComplexQuasiDerivPairOn
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs)
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs) hx]
  simp [TauCeti.scalarWronskian_apply]

/-- **Two-dimensional homogeneous basis expansion** on `sturmInterval a b`. -/
theorem eq_linear_combination_complexQuasiDerivBasis {p s y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    {x : ℝ} (hx : x ∈ sturmInterval a b) :
    y x = y a * complexQuasiDerivBasis₁ p s a x + y₁ a * complexQuasiDerivBasis₂ p s a x ∧
      y₁ x = y a * complexQuasiDerivBasis₁Deriv p s a x +
        y₁ a * complexQuasiDerivBasis₂Deriv p s a x := by
  have hlin := ((isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs).smul_homogeneous (y a))
    |>.add_homogeneous
    ((isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs).smul_homogeneous (y₁ a))
  obtain ⟨heq, heq₁⟩ := eqOn_of_isComplexQuasiDerivPairOn_ivp hp hs hy hlin (by simp) (by simp)
  exact ⟨heq hx, heq₁ hx⟩

private lemma locallyAbsolutelyContinuousOn_mul_complex {u v : ℝ → ℂ} {U : Set ℝ}
    (hu : LocallyAbsolutelyContinuousOn u U) (hv : LocallyAbsolutelyContinuousOn v U) :
    LocallyAbsolutelyContinuousOn (fun x ↦ u x * v x) U := by
  rw [locallyAbsolutelyContinuousOn_iff] at hu hv ⊢
  intro α β hαβ hsub
  have hmul : ContDiff ℝ 1 (fun q : ℂ × ℂ ↦ q.1 * q.2) := contDiff_mul
  exact ((hu hαβ hsub).prodMk (hv hαβ hsub)).comp_of_contDiffAt
    (φ := fun q : ℂ × ℂ ↦ q.1 * q.2) fun _ _ ↦ hmul.contDiffAt

/-- **Carathéodory variation of parameters (forward construction)** on `sturmInterval a b`. -/
theorem isComplexQuasiDerivPairOn_variationOfParameters {p s f φ φ₁ ψ ψ₁ : ℝ → ℂ}
    {a : ℝ} {b : WithTop ℝ} (c₁ c₂ : ℂ)
    (hφ : IsComplexQuasiDerivPairOn p s 0 a b φ φ₁)
    (hψ : IsComplexQuasiDerivPairOn p s 0 a b ψ ψ₁)
    (hW : TauCeti.scalarWronskian φ φ₁ ψ ψ₁ a = 1)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume) :
    IsComplexQuasiDerivPairOn p s f a b
      (fun x ↦ (c₁ - ∫ t in a..x, ψ t * f t) * φ x + (c₂ + ∫ t in a..x, φ t * f t) * ψ x)
      (fun x ↦ (c₁ - ∫ t in a..x, ψ t * f t) * φ₁ x + (c₂ + ∫ t in a..x, φ t * f t) * ψ₁ x) := by
  let U₁ : ℝ → ℂ := fun x ↦ c₁ - ∫ t in a..x, ψ t * f t
  let U₂ : ℝ → ℂ := fun x ↦ c₂ + ∫ t in a..x, φ t * f t
  rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hf
  have hU_c : ∀ c ∈ sturmInterval a b,
      (AbsolutelyContinuousOnInterval U₁ a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c), HasDerivAt U₁ (-(ψ t * f t)) t) ∧
      (AbsolutelyContinuousOnInterval U₂ a c ∧
        ∀ᵐ t ∂volume.restrict (Icc a c), HasDerivAt U₂ (φ t * f t) t) := by
    intro c hc
    have hi₁ : IntegrableOn (fun t ↦ -(ψ t * f t)) (Icc a c) volume :=
      ((hf c hc).continuousOn_mul (hψ.continuousOn_fst.mono (Icc_subset_sturmInterval hc))
        isCompact_Icc).neg
    have hi₂ : IntegrableOn (fun t ↦ φ t * f t) (Icc a c) volume :=
      (hf c hc).continuousOn_mul (hφ.continuousOn_fst.mono (Icc_subset_sturmInterval hc))
        isCompact_Icc
    refine ⟨(absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hc.1 hi₁).mpr fun x _ ↦ ?_,
      (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hc.1 hi₂).mpr fun x _ ↦ ?_⟩
    · dsimp only [U₁]
      rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_neg, sub_eq_add_neg]
    · dsimp only [U₂]; rw [intervalIntegral.integral_same, add_zero]
  have hU₁_ac : LocallyAbsolutelyContinuousOn U₁ (sturmInterval a b) :=
    locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mpr fun c hc ↦ (hU_c c hc).1.1
  have hU₂_ac : LocallyAbsolutelyContinuousOn U₂ (sturmInterval a b) :=
    locallyAbsolutelyContinuousOn_sturmInterval_iff_Icc.mpr fun c hc ↦ (hU_c c hc).2.1
  have hU_deriv : ∀ᵐ x ∂volume.restrict (sturmInterval a b),
      HasDerivAt U₁ (-(ψ x * f x)) x ∧ HasDerivAt U₂ (φ x * f x) x :=
    ae_restrict_sturmInterval_of_Icc fun c hc ↦ (hU_c c hc).1.2.and (hU_c c hc).2.2
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  refine ⟨locallyAbsolutelyContinuousOn_add (locallyAbsolutelyContinuousOn_mul_complex hU₁_ac hφ.1)
      (locallyAbsolutelyContinuousOn_mul_complex hU₂_ac hψ.1),
    locallyAbsolutelyContinuousOn_add (locallyAbsolutelyContinuousOn_mul_complex hU₁_ac hφ.2.1)
      (locallyAbsolutelyContinuousOn_mul_complex hU₂_ac hψ.2.1), ?_, ?_⟩
  · filter_upwards [hU_deriv, hφ.ae_hasDerivAt_fst, hψ.ae_hasDerivAt_fst] with x hdU hdφ hdψ
    have hd := ((hdU.1.mul hdφ).add (hdU.2.mul hdψ)).deriv
    change deriv (U₁ * φ + U₂ * ψ) x = (U₁ x * φ₁ x + U₂ x * ψ₁ x) / p x
    rw [hd]; simp only [div_eq_mul_inv]; ring
  · filter_upwards [hU_deriv, hφ.ae_hasDerivAt_snd, hψ.ae_hasDerivAt_snd,
      ae_restrict_mem (measurableSet_sturmInterval a b)] with x hdU hdφ₁ hdψ₁ hx
    have hWx : φ x * ψ₁ x - φ₁ x * ψ x = 1 := by
      simpa only [TauCeti.scalarWronskian_apply] using
        (scalarWronskian_eq_of_isComplexQuasiDerivPairOn hφ hψ hx).trans hW
    have hd := ((hdU.1.mul hdφ₁).add (hdU.2.mul hdψ₁)).deriv
    change deriv (U₁ * φ₁ + U₂ * ψ₁) x = s x * (U₁ x * φ x + U₂ x * ψ x) + f x
    rw [hd]; simp only [Pi.zero_apply, add_zero]; linear_combination f x * hWx

/-- **Carathéodory variation of parameters (representation formula)** on `sturmInterval a b`. -/
theorem eq_variationOfParameters_of_isComplexQuasiDerivPairOn
    {p s f φ φ₁ ψ ψ₁ y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume)
    (hφ : IsComplexQuasiDerivPairOn p s 0 a b φ φ₁)
    (hψ : IsComplexQuasiDerivPairOn p s 0 a b ψ ψ₁)
    (hW : TauCeti.scalarWronskian φ φ₁ ψ ψ₁ a = 1)
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    {x : ℝ} (hx : x ∈ sturmInterval a b) :
    y x = ((y a * ψ₁ a - y₁ a * ψ a) - ∫ t in a..x, ψ t * f t) * φ x +
        ((φ a * y₁ a - φ₁ a * y a) + ∫ t in a..x, φ t * f t) * ψ x ∧
      y₁ x = ((y a * ψ₁ a - y₁ a * ψ a) - ∫ t in a..x, ψ t * f t) * φ₁ x +
        ((φ a * y₁ a - φ₁ a * y a) + ∫ t in a..x, φ t * f t) * ψ₁ x := by
  let c₁ : ℂ := y a * ψ₁ a - y₁ a * ψ a
  let c₂ : ℂ := φ a * y₁ a - φ₁ a * y a
  have hvop := isComplexQuasiDerivPairOn_variationOfParameters c₁ c₂ hφ hψ hW hf
  have hWa : φ a * ψ₁ a - φ₁ a * ψ a = 1 := by
    simpa only [TauCeti.scalarWronskian_apply] using hW
  obtain ⟨heq, heq₁⟩ := eqOn_of_isComplexQuasiDerivPairOn_ivp hp hs hy hvop
    (by simp only [intervalIntegral.integral_same, sub_zero, add_zero, c₁, c₂]
        linear_combination -y a * hWa)
    (by simp only [intervalIntegral.integral_same, sub_zero, add_zero, c₁, c₂]
        linear_combination -y₁ a * hWa)
  exact ⟨heq hx, heq₁ hx⟩

/-- Specialized Carathéodory variation of parameters with respect to the canonical fundamental
basis `(complexQuasiDerivBasis₁, complexQuasiDerivBasis₂)`, where `c₁ = y a` and `c₂ = y₁ a`. -/
theorem eq_variationOfParameters_complexQuasiDerivBasis
    {p s f y y₁ : ℝ → ℂ} {a : ℝ} {b : WithTop ℝ}
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hs : LocallyIntegrableOn s (sturmInterval a b) volume)
    (hf : LocallyIntegrableOn f (sturmInterval a b) volume)
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    {x : ℝ} (hx : x ∈ sturmInterval a b) :
    y x = (y a - ∫ t in a..x, complexQuasiDerivBasis₂ p s a t * f t) *
          complexQuasiDerivBasis₁ p s a x +
        (y₁ a + ∫ t in a..x, complexQuasiDerivBasis₁ p s a t * f t) *
          complexQuasiDerivBasis₂ p s a x ∧
      y₁ x = (y a - ∫ t in a..x, complexQuasiDerivBasis₂ p s a t * f t) *
          complexQuasiDerivBasis₁Deriv p s a x +
        (y₁ a + ∫ t in a..x, complexQuasiDerivBasis₁ p s a t * f t) *
          complexQuasiDerivBasis₂Deriv p s a x := by
  have hres := eq_variationOfParameters_of_isComplexQuasiDerivPairOn hp hs hf
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs)
    (isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs)
    (by simp [TauCeti.scalarWronskian_apply]) hy hx
  simpa only [complexQuasiDerivBasis₁_initial, complexQuasiDerivBasis₁Deriv_initial,
    complexQuasiDerivBasis₂_initial, complexQuasiDerivBasis₂Deriv_initial, mul_one, one_mul,
    mul_zero, sub_zero, zero_mul] using hres

/-- **Sesquilinear Lagrange / Green identity on `[a, c] ⊆ sturmInterval a b`.** -/
theorem sub_mul_conj_eq_integral_of_isComplexQuasiDerivPairOn
    {p s f s₂ g y y₁ z z₁ : ℝ → ℂ} {a c : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s f a b y y₁)
    (hz : IsComplexQuasiDerivPairOn p s₂ g a b z z₁)
    (hc : c ∈ sturmInterval a b) :
    y₁ c * starRingEnd ℂ (z c) - y₁ a * starRingEnd ℂ (z a) =
      (∫ t in a..c, (starRingEnd ℂ (p t))⁻¹ * y₁ t * starRingEnd ℂ (z₁ t)) +
        ∫ t in a..c, (s t * y t + f t) * starRingEnd ℂ (z t) := by
  have hsub := Icc_subset_sturmInterval hc
  have hsub_uIoc : uIoc a c ⊆ sturmInterval a b := by
    rw [uIoc_of_le hc.1]; exact Ioc_subset_Icc_self.trans hsub
  have hy₁_ac := (locallyAbsolutelyContinuousOn_iff.mp hy.2.1) hc.1 hsub
  have hz_ac := (locallyAbsolutelyContinuousOn_iff.mp hz.1) hc.1 hsub
  have hconj_ac : AbsolutelyContinuousOnInterval (fun t ↦ starRingEnd ℂ (z t)) a c :=
    Complex.conjCLE.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval hz_ac
  have hdy₁ : ∀ᵐ t, t ∈ uIoc a c → HasDerivAt y₁ (s t * y t + f t) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy.ae_hasDerivAt_snd]
      with t ht hmem using ht (hsub_uIoc hmem)
  have hdz_conj : ∀ᵐ t, t ∈ uIoc a c →
      HasDerivAt (fun τ ↦ starRingEnd ℂ (z τ))
        ((starRingEnd ℂ (p t))⁻¹ * starRingEnd ℂ (z₁ t)) t := by
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hz.ae_hasDerivAt_fst]
      with t ht hmem
    refine (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ht (hsub_uIoc hmem))).congr_deriv ?_
    change starRingEnd ℂ (z₁ t / p t) = _; rw [map_div₀, div_eq_inv_mul]
  have hibp := hy₁_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hconj_ac hdy₁ hdz_conj
  have hint_eq : (∫ t in a..c, y₁ t * ((starRingEnd ℂ (p t))⁻¹ * starRingEnd ℂ (z₁ t))) =
      ∫ t in a..c, (starRingEnd ℂ (p t))⁻¹ * y₁ t * starRingEnd ℂ (z₁ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint_eq] at hibp; linear_combination -hibp

/-- **Diagonal sesquilinear energy identity on `[a, c] ⊆ sturmInterval a b`** when `p ≠ 0` a.e. -/
theorem sub_mul_conj_self_eq_integral_of_isComplexQuasiDerivPairOn
    {p s y y₁ : ℝ → ℂ} {a c : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hc : c ∈ sturmInterval a b) :
    y₁ c * starRingEnd ℂ (y c) - y₁ a * starRingEnd ℂ (y a) =
      (∫ t in a..c, p t * ((‖derivWithin y (sturmInterval a b) t‖ : ℝ) ^ 2 : ℂ)) +
        ∫ t in a..c, s t * ((‖y t‖ : ℝ) ^ 2 : ℂ) := by
  rw [sub_mul_conj_eq_integral_of_isComplexQuasiDerivPairOn hy hy hc]
  have hsub_uIoc : uIoc a c ⊆ sturmInterval a b := by
    rw [uIoc_of_le hc.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hc)
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hp₀,
      (ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hy.ae_derivWithin_fst]
      with t hpt hdt hmem
    have hp_ne : p t ≠ 0 := hpt (hsub_uIoc hmem)
    have hconj_ne : starRingEnd ℂ (p t) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hp_ne
    have hy₁_eq : y₁ t = p t * derivWithin y (sturmInterval a b) t := by
      rw [hdt (hsub_uIoc hmem), mul_div_cancel₀ _ hp_ne]
    set d : ℂ := derivWithin y (sturmInterval a b) t
    have hd_sq : d * starRingEnd ℂ d = ((‖d‖ : ℝ) ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hy₁_eq, map_mul]
    calc (starRingEnd ℂ (p t))⁻¹ * (p t * d) * (starRingEnd ℂ (p t) * starRingEnd ℂ d)
      _ = ((starRingEnd ℂ (p t))⁻¹ * starRingEnd ℂ (p t)) * p t * (d * starRingEnd ℂ d) := by ring
      _ = p t * ((‖d‖ : ℝ) ^ 2 : ℂ) := by rw [inv_mul_cancel₀ hconj_ne, one_mul, hd_sq]
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Pi.zero_apply, add_zero, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]

/-- Ambient-derivative form of `ODE.sub_mul_conj_self_eq_integral_of_isComplexQuasiDerivPairOn`. -/
theorem sub_mul_conj_self_eq_integral_deriv_of_isComplexQuasiDerivPairOn
    {p s y y₁ : ℝ → ℂ} {a c : ℝ} {b : WithTop ℝ}
    (hy : IsComplexQuasiDerivPairOn p s 0 a b y y₁)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hc : c ∈ sturmInterval a b) :
    y₁ c * starRingEnd ℂ (y c) - y₁ a * starRingEnd ℂ (y a) =
      (∫ t in a..c, p t * ((‖deriv y t‖ : ℝ) ^ 2 : ℂ)) +
        ∫ t in a..c, s t * ((‖y t‖ : ℝ) ^ 2 : ℂ) := by
  rw [sub_mul_conj_self_eq_integral_of_isComplexQuasiDerivPairOn hy hp₀ hc]
  congr 1
  have hsub_uIoc : uIoc a c ⊆ sturmInterval a b := by
    rw [uIoc_of_le hc.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hc)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp
    (ae_derivWithin_sturmInterval_eq_deriv y a b)] with t ht hmem
  rw [ht (hsub_uIoc hmem)]

end IVPAndWronskian

/-! ### 4. Concrete standard Lean axioms nontrivial witnesses -/

section Witnesses

/-- Positive witness 1: `(x ↦ Complex.exp x, x ↦ Complex.exp x)` is a homogeneous complex
Carathéodory quasi-derivative pair for `y'' = y` (`p = 1, s = 1`) on `[0, ∞)`. -/
theorem isComplexQuasiDerivPairOn_exp :
    IsComplexQuasiDerivPairOn 1 1 0 0 ⊤
      (fun x : ℝ ↦ Complex.exp x) (fun x : ℝ ↦ Complex.exp x) := by
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ Complex.exp x) :=
    Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff
  have hac : LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ Complex.exp x) (sturmInterval 0 ⊤) := by
    rw [locallyAbsolutelyContinuousOn_iff]
    exact fun _ _ _ _ ↦ hc1.contDiffOn.absolutelyContinuousOnInterval
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ Complex.exp t) x = Complex.exp x := fun x ↦ by
    simpa using ((Complex.hasDerivAt_exp (x : ℂ)).comp_ofReal).deriv
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  exact ⟨hac, hac, Eventually.of_forall fun x ↦ by simp [hderiv x],
    Eventually.of_forall fun x ↦ by simp [hderiv x]⟩

/-- Positive witness 2: `(x ↦ Complex.exp (-x), x ↦ -Complex.exp (-x))` is a homogeneous complex
Carathéodory quasi-derivative pair for `y'' = y` (`p = 1, s = 1`) on `[0, ∞)`. -/
theorem isComplexQuasiDerivPairOn_exp_neg :
    IsComplexQuasiDerivPairOn 1 1 0 0 ⊤
      (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) (fun x : ℝ ↦ -Complex.exp (-(x : ℂ))) := by
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ Complex.exp (-(x : ℂ))) :=
    Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff.neg
  have hac : LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ Complex.exp (-(x : ℂ)))
      (sturmInterval 0 ⊤) := by
    rw [locallyAbsolutelyContinuousOn_iff]
    exact fun _ _ _ _ ↦ hc1.contDiffOn.absolutelyContinuousOnInterval
  have hac_neg : LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ -Complex.exp (-(x : ℂ)))
      (sturmInterval 0 ⊤) := by
    simpa only [neg_one_mul] using locallyAbsolutelyContinuousOn_const_mul (c := -1) hac
  have hhd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ)))
      (-Complex.exp (-(x : ℂ))) x := fun x ↦ by
    simpa only [Function.comp_def, mul_neg_one] using
      ((Complex.hasDerivAt_exp (-(x : ℂ))).comp (x : ℂ) (hasDerivAt_neg (x : ℂ))).comp_ofReal
  rw [isComplexQuasiDerivPairOn_iff_deriv]
  refine ⟨hac, hac_neg, Eventually.of_forall fun x ↦ by simp [(hhd x).deriv],
    Eventually.of_forall fun x ↦ ?_⟩
  have h2 := (hhd x).neg.deriv
  change deriv (fun t : ℝ ↦ -Complex.exp (-(t : ℂ))) x = _ at h2
  simp [h2]

/-- The exponential pairs `Complex.exp` and `x ↦ Complex.exp (-x)` have constant nonzero complex
quasi-Wronskian `-2` across `ℝ`. -/
theorem scalarWronskian_exp_exp_neg (x : ℝ) :
    TauCeti.scalarWronskian
      (fun t : ℝ ↦ Complex.exp t) (fun t : ℝ ↦ Complex.exp t)
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (fun t : ℝ ↦ -Complex.exp (-(t : ℂ))) x = -2 := by
  rw [TauCeti.scalarWronskian_apply]
  have hprod : Complex.exp (x : ℂ) * Complex.exp (-(x : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination -2 * hprod

/-- Negative witness: on `[0, ∞)` with `p = 1, s = 1`, the constant function `1` is not a
homogeneous complex quasi-derivative solution (`¬ IsComplexQuasiDerivSolOn 1 1 0 ⊤ 1`). -/
theorem not_isComplexQuasiDerivSolOn_const_one :
    ¬ IsComplexQuasiDerivSolOn 1 1 0 ⊤ 1 := by
  rintro ⟨y₁, hy⟩
  have hd_zero : ∀ᵐ x ∂volume.restrict (sturmInterval 0 ⊤),
      derivWithin (1 : ℝ → ℂ) (sturmInterval 0 ⊤) x = (0 : ℝ → ℂ) x / (1 : ℝ → ℂ) x := by
    filter_upwards [ae_derivWithin_sturmInterval_eq_deriv (1 : ℝ → ℂ) 0 ⊤] with x hx
    rw [hx]; exact (deriv_const x (1 : ℂ)).trans (by simp)
  have hy₁_eq : EqOn y₁ 0 (sturmInterval 0 ⊤) :=
    eqOn_of_ae_derivWithin_div_eq (Eventually.of_forall fun _ ↦ one_ne_zero)
      hy.continuousOn_snd continuousOn_const hy.ae_derivWithin_fst hd_zero
  have hmem0 : (0 : ℝ) ∈ sturmInterval 0 ⊤ := ⟨le_rfl, WithTop.coe_lt_top 0⟩
  have hmem1 : (1 : ℝ) ∈ sturmInterval 0 ⊤ := ⟨zero_le_one, WithTop.coe_lt_top 1⟩
  have hint := (hy.eq_add_intervalIntegral hmem1 ⟨zero_le_one, le_rfl⟩).2
  rw [hy₁_eq hmem1, hy₁_eq hmem0] at hint
  simp only [Pi.zero_apply, Pi.one_apply, mul_one, add_zero, zero_add,
    intervalIntegral.integral_const, sub_zero, one_smul] at hint
  exact one_ne_zero hint.symm

end Witnesses

end ODE

end
