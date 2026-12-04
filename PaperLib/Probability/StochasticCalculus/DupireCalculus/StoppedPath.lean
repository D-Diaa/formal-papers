module

public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.ProjIcc

/-!
# Stopped Paths, Càdlàg Paths on `[0, T]`, and the Stopped-Path Metric Space

Foundational layer for Dupire's functional calculus on càdlàg trajectories over a finite horizon
`[0, T]` with values in a real normed space `E`:

1. **Stopped paths, vertical perturbations, and path concatenation**:
   `stopPath`, `vertPerturb`, `pathConcat`, and `IsCadlagIcc` with closure under stopping,
   vertical perturbation, concatenation, and uniform norm boundedness on `[0, T]`.
2. **Stopped-path metric `d_∞`, `StoppedPath T E` ($\Lambda_T$), and non-anticipativity**:
   `supDistIcc`, `stoppedPathDist`, the quotient metric space `StoppedPath T E` (complete when
   `[CompleteSpace E]`), and `IsNonAnticipative` with its equivalence to functions on
   `StoppedPath T E`.

## Main declarations

* `ProbabilityTheory.stopPath`, `ProbabilityTheory.vertPerturb`, `ProbabilityTheory.pathConcat`,
  `ProbabilityTheory.IsCadlagIcc`.
* `ProbabilityTheory.supDistIcc`, `ProbabilityTheory.stoppedPathDist`,
  `ProbabilityTheory.StoppedPath`, `ProbabilityTheory.IsNonAnticipative`,
  `ProbabilityTheory.IsNonAnticipative.toStoppedPath`,
  `ProbabilityTheory.isNonAnticipative_iff_factors_through_stoppedPath`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Set TopologicalSpace Metric
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Stopped Paths, Vertical Perturbations, Concatenation, and Càdlàg Paths -/

section StoppedAndPerturbedPaths

variable {E : Type*}

/-- Path `x` stopped at time `t`, given by `s ↦ x (min s t)`. -/
def stopPath (t : ℝ) (x : ℝ → E) : ℝ → E :=
  fun s ↦ x (min s t)

theorem stopPath_def (t : ℝ) (x : ℝ → E) :
    stopPath t x = fun s ↦ x (min s t) := rfl

@[simp, grind =]
theorem stopPath_apply (t : ℝ) (x : ℝ → E) (s : ℝ) :
    stopPath t x s = x (min s t) := rfl

@[simp]
theorem stopPath_stopPath (s t : ℝ) (x : ℝ → E) :
    stopPath s (stopPath t x) = stopPath (min s t) x := by
  ext u
  simp only [stopPath_apply, min_assoc]

theorem stopPath_eq_of_le {t s : ℝ} (hts : t ≤ s) (x : ℝ → E) :
    stopPath t x s = x t := by
  simp [stopPath_apply, min_eq_right hts]

theorem stopPath_eq_of_ge {t s : ℝ} (hst : s ≤ t) (x : ℝ → E) :
    stopPath t x s = x s := by
  simp [stopPath_apply, min_eq_left hst]

theorem stopPath_eqOn (t : ℝ) (x : ℝ → E) :
    EqOn (stopPath t x) x (Iic t) :=
  fun _ hs ↦ stopPath_eq_of_ge hs x

theorem stopPath_congr {t : ℝ} {x y : ℝ → E} (h : EqOn x y (Iic t)) :
    stopPath t x = stopPath t y := by
  ext s
  exact h (min_le_right s t)

theorem stopPath_congr_Icc {t : ℝ} (ht : 0 ≤ t) {x y : ℝ → E} (h : EqOn x y (Icc 0 t)) :
    EqOn (stopPath t x) (stopPath t y) (Ici 0) :=
  fun _ hs ↦ h ⟨le_min hs ht, min_le_right _ _⟩

/-- Vertical perturbation of `x` at time `t` by `e`, given by `x_t + e · 1_{[t, ∞)}`. -/
def vertPerturb [Add E] [Zero E] (t : ℝ) (e : E) (x : ℝ → E) : ℝ → E :=
  fun s ↦ stopPath t x s + if t ≤ s then e else 0

theorem vertPerturb_def [Add E] [Zero E] (t : ℝ) (e : E) (x : ℝ → E) :
    vertPerturb t e x = fun s ↦ stopPath t x s + if t ≤ s then e else 0 := rfl

@[simp, grind =]
theorem vertPerturb_apply [Add E] [Zero E] (t : ℝ) (e : E) (x : ℝ → E) (s : ℝ) :
    vertPerturb t e x s = stopPath t x s + if t ≤ s then e else 0 := rfl

@[simp]
theorem vertPerturb_zero [AddMonoid E] (t : ℝ) (x : ℝ → E) :
    vertPerturb t 0 x = stopPath t x := by
  ext s
  simp [vertPerturb_apply]

theorem vertPerturb_eq_left [AddMonoid E] {t s : ℝ} (hst : s < t) (e : E) (x : ℝ → E) :
    vertPerturb t e x s = x s := by
  simp [vertPerturb_apply, min_eq_left hst.le, not_le.mpr hst]

theorem vertPerturb_eq_right [Add E] [Zero E] {t s : ℝ} (hts : t ≤ s) (e : E) (x : ℝ → E) :
    vertPerturb t e x s = x t + e := by
  simp [vertPerturb_apply, hts]

theorem vertPerturb_self [Add E] [Zero E] (t : ℝ) (e : E) (x : ℝ → E) :
    vertPerturb t e x t = x t + e :=
  vertPerturb_eq_right le_rfl e x

theorem vertPerturb_add [AddMonoid E] (t : ℝ) (e₁ e₂ : E) (x : ℝ → E) :
    vertPerturb t e₂ (vertPerturb t e₁ x) = vertPerturb t (e₁ + e₂) x := by
  ext s
  rcases lt_or_ge s t with hst | hts
  · simp [not_le.mpr hst]
  · simp [hts, add_assoc]

theorem stopPath_vertPerturb_of_le [AddMonoid E] {r t : ℝ} (hrt : r ≤ t) (e : E) (x : ℝ → E) :
    stopPath r (vertPerturb t e x) =
      if r = t then vertPerturb t e x else stopPath r x := by
  split_ifs with h
  · subst h
    ext s
    rcases lt_or_ge s r with hsr | hrs
    · simp [hsr.le, not_le.mpr hsr]
    · simp [hrs]
  · have hlt : r < t := lt_of_le_of_ne hrt h
    ext s
    rw [stopPath_apply, vertPerturb_eq_left ((min_le_right s r).trans_lt hlt), stopPath_apply]

theorem stopPath_vertPerturb_of_ge [Add E] [Zero E] {t r : ℝ} (htr : t ≤ r) (e : E) (x : ℝ → E) :
    stopPath r (vertPerturb t e x) = vertPerturb t e x := by
  ext s
  rcases lt_or_ge s t with hst | hts
  · have hsr : min s r < t := (min_le_left s r).trans_lt hst
    simp [not_le.mpr hst, min_eq_left hst.le, min_eq_left (hst.le.trans htr)]
  · rw [stopPath_apply, vertPerturb_eq_right (le_min hts htr), vertPerturb_eq_right hts]

/-- Concatenation of a past path `η` on `(-∞, s]` and a future path `z` on `(s, ∞)`. -/
def pathConcat (s : ℝ) (η z : ℝ → E) : ℝ → E :=
  fun r ↦ if r ≤ s then η r else z r

theorem pathConcat_def (s : ℝ) (η z : ℝ → E) :
    pathConcat s η z = fun r ↦ if r ≤ s then η r else z r := rfl

@[simp, grind =]
theorem pathConcat_apply (s : ℝ) (η z : ℝ → E) (r : ℝ) :
    pathConcat s η z r = if r ≤ s then η r else z r := rfl

theorem pathConcat_eq_left {s r : ℝ} (hrs : r ≤ s) (η z : ℝ → E) :
    pathConcat s η z r = η r := by
  simp [pathConcat_apply, hrs]

theorem pathConcat_eq_right {s r : ℝ} (hsr : s < r) (η z : ℝ → E) :
    pathConcat s η z r = z r := by
  simp [pathConcat_apply, not_le.mpr hsr]

/-- Concatenating two continuous paths on `[0, s]` and `[s, T]` that agree at `s` yields a
continuous path on `[0, T]`. -/
theorem ContinuousOn.pathConcat [TopologicalSpace E] {s T : ℝ}
    {η z : ℝ → E} (hη : ContinuousOn η (Icc 0 s)) (hz : ContinuousOn z (Icc s T))
    (hmatch : η s = z s) :
    ContinuousOn (pathConcat s η z) (Icc 0 T) := by
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 s ∪ Icc s T := fun r hr ↦ by
    rcases le_total r s with hrs | hsr
    · exact Or.inl ⟨hr.1, hrs⟩
    · exact Or.inr ⟨hsr, hr.2⟩
  refine ContinuousOn.mono ?_ hsub
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hη.congr fun r hr ↦ pathConcat_eq_left hr.2 η z
  · refine hz.congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hsr
    · rw [pathConcat_eq_left le_rfl, hmatch]
    · exact pathConcat_eq_right hsr η z

end StoppedAndPerturbedPaths

section CadlagOnIcc

variable {E : Type*}

/-- Predicate asserting `x : ℝ → E` is càdlàg (right-continuous with left limits) on `[0, T]`. -/
def IsCadlagIcc [TopologicalSpace E] (T : ℝ) (x : ℝ → E) : Prop :=
  IsCadlag (fun u : Icc (0 : ℝ) T ↦ x u)

theorem isCadlagIcc_iff [TopologicalSpace E] (T : ℝ) (x : ℝ → E) :
    IsCadlagIcc T x ↔ IsCadlag (fun u : Icc (0 : ℝ) T ↦ x u) := Iff.rfl

theorem IsCadlagIcc.congr [TopologicalSpace E] {T : ℝ} {x y : ℝ → E}
    (hx : IsCadlagIcc T x) (hxy : EqOn x y (Icc 0 T)) :
    IsCadlagIcc T y := by
  have heq : (fun u : Icc (0 : ℝ) T ↦ x u) = (fun u : Icc (0 : ℝ) T ↦ y u) :=
    funext fun u ↦ hxy u.2
  rwa [IsCadlagIcc, ← heq]

theorem ContinuousOn.isCadlagIcc [TopologicalSpace E] {T : ℝ} {x : ℝ → E}
    (hx : ContinuousOn x (Icc 0 T)) : IsCadlagIcc T x :=
  (continuousOn_iff_continuous_domRestrict.mp hx).isCadlag

@[simp]
theorem IsCadlagIcc.const [TopologicalSpace E] (T : ℝ) (c : E) :
    IsCadlagIcc T (fun _ ↦ c) :=
  IsCadlag.const

theorem IsCadlagIcc.add [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {T : ℝ} {x y : ℝ → E} (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) :
    IsCadlagIcc T (fun s ↦ x s + y s) :=
  IsCadlag.add hx hy

theorem IsCadlagIcc.sub [TopologicalSpace E] [Sub E] [ContinuousSub E]
    {T : ℝ} {x y : ℝ → E} (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) :
    IsCadlagIcc T (fun s ↦ x s - y s) :=
  IsCadlag.sub hx hy

theorem IsCadlagIcc.smul [TopologicalSpace E] {R : Type*} [SMul R E]
    [ContinuousConstSMul R E] {T : ℝ} (c : R) {x : ℝ → E} (hx : IsCadlagIcc T x) :
    IsCadlagIcc T (fun s ↦ c • x s) :=
  IsCadlag.const_smul c hx

/-- Stopping a càdlàg path on `[0, T]` at any time `t` preserves the càdlàg property on `[0, T]`. -/
theorem IsCadlagIcc.stopPath [TopologicalSpace E] {T : ℝ} {x : ℝ → E}
    (hx : IsCadlagIcc T x) (t : ℝ) : IsCadlagIcc T (ProbabilityTheory.stopPath t x) := by
  constructor
  · intro a
    rcases le_or_gt t a.1 with hta | hat
    · have heq : EqOn (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.stopPath t x u)
          (fun _ ↦ x t) (Ioi a) :=
        fun u hu ↦ stopPath_eq_of_le (hta.trans (Subtype.coe_lt_coe.mpr hu).le) x
      exact continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall heq)
        (stopPath_eq_of_le hta x)
    · have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.stopPath t x u) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ x u) := by
        have hopen : IsOpen {u : Icc (0 : ℝ) T | u.1 < t} :=
          isOpen_Iio.preimage continuous_subtype_val
        have hmem : {u : Icc (0 : ℝ) T | u.1 < t} ∈ 𝓝 a := hopen.mem_nhds hat
        filter_upwards [nhdsWithin_le_nhds hmem] with u hu
        exact stopPath_eq_of_ge (le_of_lt hu) x
      exact (hx.isRightContinuous a).congr_of_eventuallyEq hev (stopPath_eq_of_ge hat.le x)
  · intro a
    rcases le_or_gt a.1 t with hat | hta
    · have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.stopPath t x u) =ᶠ[𝓝[<] a]
          (fun u : Icc (0 : ℝ) T ↦ x u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact stopPath_eq_of_ge ((Subtype.coe_lt_coe.mpr hu).le.trans hat) x
      obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT a
      exact ⟨l, hl.congr' hev.symm⟩
    · refine ⟨x t, ?_⟩
      have hopen : IsOpen {u : Icc (0 : ℝ) T | t < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hmem : {u : Icc (0 : ℝ) T | t < u.1} ∈ 𝓝 a := hopen.mem_nhds hta
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.stopPath t x u) =ᶠ[𝓝[<] a]
          fun _ ↦ x t := by
        filter_upwards [nhdsWithin_le_nhds hmem] with u hu
        exact stopPath_eq_of_le (le_of_lt hu) x
      exact tendsto_const_nhds.congr' hev.symm

private lemma isCadlagIcc_indicator_Ici [TopologicalSpace E] [Zero E]
    (T t : ℝ) (e : E) :
    IsCadlagIcc T (fun s ↦ if t ≤ s then e else 0) := by
  constructor
  · intro a
    rcases le_or_gt t a.1 with hta | hat
    · refine (continuousWithinAt_const (b := e)).congr_of_eventuallyEq ?_ (by simp [hta])
      filter_upwards [self_mem_nhdsWithin] with u hu
      have htu : t ≤ u.1 := hta.trans (Subtype.coe_lt_coe.mpr hu).le
      simp [htu]
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | u.1 < t} :=
        isOpen_Iio.preimage continuous_subtype_val
      have hmem : {u : Icc (0 : ℝ) T | u.1 < t} ∈ 𝓝 a := hopen.mem_nhds hat
      refine (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq ?_
        (by simp [not_le.mpr hat])
      filter_upwards [nhdsWithin_le_nhds hmem] with u hu
      simp [not_le.mpr hu]
  · intro a
    rcases le_or_gt a.1 t with hat | hta
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hut : u.1 < t := (Subtype.coe_lt_coe.mpr hu).trans_le hat
      simp [not_le.mpr hut]
    · refine ⟨e, tendsto_const_nhds.congr' ?_⟩
      have hopen : IsOpen {u : Icc (0 : ℝ) T | t < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hta)] with u hu
      simp [le_of_lt hu]

/-- Vertical perturbation of a càdlàg path on `[0, T]` remains càdlàg on `[0, T]`. -/
theorem IsCadlagIcc.vertPerturb [TopologicalSpace E] [AddMonoid E] [ContinuousAdd E]
    {T : ℝ} {x : ℝ → E} (hx : IsCadlagIcc T x) (t : ℝ) (e : E) :
    IsCadlagIcc T (ProbabilityTheory.vertPerturb t e x) :=
  (hx.stopPath t).add (isCadlagIcc_indicator_Ici T t e)

/-- Concatenation of a càdlàg past `η` and a càdlàg future `z` matching at `s` is càdlàg on
`[0, T]`. -/
theorem IsCadlagIcc.pathConcat [TopologicalSpace E] {T s : ℝ} {η z : ℝ → E}
    (hη : IsCadlagIcc T η) (hz : IsCadlagIcc T z)
    (hmatch : s ∈ Icc 0 T → η s = z s) :
    IsCadlagIcc T (ProbabilityTheory.pathConcat s η z) := by
  constructor
  · intro a
    rcases lt_trichotomy a.1 s with has | has | hsa
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | u.1 < s} :=
        isOpen_Iio.preimage continuous_subtype_val
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.pathConcat s η z u) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ η u) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds has)] with u hu
        exact pathConcat_eq_left (le_of_lt hu) η z
      exact (hη.isRightContinuous a).congr_of_eventuallyEq hev (pathConcat_eq_left has.le η z)
    · have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.pathConcat s η z u) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ z u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hsu : s < u.1 := has ▸ Subtype.coe_lt_coe.mpr hu
        exact pathConcat_eq_right hsu η z
      have hval : ProbabilityTheory.pathConcat s η z a.1 = z a.1 := by
        rw [pathConcat_eq_left has.le, has, hmatch (has ▸ a.2)]
      exact (hz.isRightContinuous a).congr_of_eventuallyEq hev hval
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | s < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.pathConcat s η z u) =ᶠ[𝓝[>] a]
          (fun u : Icc (0 : ℝ) T ↦ z u) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hsa)] with u hu
        exact pathConcat_eq_right hu η z
      exact (hz.isRightContinuous a).congr_of_eventuallyEq hev (pathConcat_eq_right hsa η z)
  · intro a
    rcases le_or_gt a.1 s with has | hsa
    · have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.pathConcat s η z u) =ᶠ[𝓝[<] a]
          (fun u : Icc (0 : ℝ) T ↦ η u) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact pathConcat_eq_left ((Subtype.coe_lt_coe.mpr hu).le.trans has) η z
      obtain ⟨l, hl⟩ := hη.tendsto_nhdsLT a
      exact ⟨l, hl.congr' hev.symm⟩
    · have hopen : IsOpen {u : Icc (0 : ℝ) T | s < u.1} :=
        isOpen_Ioi.preimage continuous_subtype_val
      have hev : (fun u : Icc (0 : ℝ) T ↦ ProbabilityTheory.pathConcat s η z u) =ᶠ[𝓝[<] a]
          (fun u : Icc (0 : ℝ) T ↦ z u) := by
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hsa)] with u hu
        exact pathConcat_eq_right hu η z
      obtain ⟨l, hl⟩ := hz.tendsto_nhdsLT a
      exact ⟨l, hl.congr' hev.symm⟩

/-- Concatenation of a càdlàg past `η` on `[0, T]` and a continuous path `z` on `[s, T]` agreeing
at `s` is càdlàg on `[0, T]`. -/
theorem IsCadlagIcc.pathConcat_of_continuousOn [TopologicalSpace E] {T s : ℝ}
    (hsT : s ≤ T) {η z : ℝ → E}
    (hη : IsCadlagIcc T η) (hz : ContinuousOn z (Icc s T)) (hmatch : η s = z s) :
    IsCadlagIcc T (ProbabilityTheory.pathConcat s η z) := by
  let z' : ℝ → E := Set.IccExtend hsT (domRestrict (Icc s T) z)
  have hz'cont : Continuous z' := hz.domRestrict.Icc_extend'
  have hz'cad : IsCadlagIcc T z' := ContinuousOn.isCadlagIcc hz'cont.continuousOn
  have hz'eq : EqOn z' z (Icc s T) := fun r hr ↦ IccExtend_of_mem hsT _ hr
  refine (hη.pathConcat (s := s) hz'cad fun _ ↦ ?_).congr fun r hr ↦ ?_
  · rw [hz'eq ⟨le_rfl, hsT⟩, hmatch]
  · rcases le_or_gt r s with hrs | hsr
    · simp [hrs]
    · simp [not_le.mpr hsr, hz'eq ⟨hsr.le, hr.2⟩]

/-- A càdlàg path on `[0, T]` has bounded norm on `[0, T]`. -/
theorem IsCadlagIcc.bddAbove_norm_Icc [SeminormedAddCommGroup E] {T : ℝ} {x : ℝ → E}
    (hx : IsCadlagIcc T x) :
    BddAbove (range fun u : Icc (0 : ℝ) T ↦ ‖x u‖) := by
  have hbd : IsBounded (range fun u : Icc (0 : ℝ) T ↦ x u) := by
    simpa only [image_univ] using
      isBounded_image_of_isCadlag_of_isCompact hx (isCompact_univ (X := Icc (0 : ℝ) T))
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbd
  exact ⟨C, by rintro _ ⟨u, rfl⟩; exact hC _ ⟨u, rfl⟩⟩

theorem IsCadlagIcc.bddAbove_norm_sub_Icc [SeminormedAddCommGroup E] {T : ℝ} {x y : ℝ → E}
    (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) :
    BddAbove (range fun u : Icc (0 : ℝ) T ↦ ‖x u - y u‖) :=
  (hx.sub hy).bddAbove_norm_Icc

end CadlagOnIcc

/-! ### 2. Stopped-Path Metric `d_∞`, `StoppedPath`, and Non-Anticipativity -/

section StoppedPathMetric

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform distance between two paths on `[0, T]`, defined by `sup_{u ∈ [0, T]} ‖x u - y u‖`. -/
def supDistIcc (T : ℝ) (x y : ℝ → E) : ℝ :=
  ⨆ u : Icc (0 : ℝ) T, ‖x u - y u‖

theorem supDistIcc_def (T : ℝ) (x y : ℝ → E) :
    supDistIcc T x y = ⨆ u : Icc (0 : ℝ) T, ‖x u - y u‖ := rfl

theorem supDistIcc_nonneg (T : ℝ) (x y : ℝ → E) :
    0 ≤ supDistIcc T x y :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

@[simp]
theorem supDistIcc_self (T : ℝ) (x : ℝ → E) :
    supDistIcc T x x = 0 := by
  simp [supDistIcc_def]

theorem supDistIcc_comm (T : ℝ) (x y : ℝ → E) :
    supDistIcc T x y = supDistIcc T y x := by
  simp only [supDistIcc_def, norm_sub_rev]

theorem norm_sub_le_supDistIcc {T : ℝ} {x y : ℝ → E}
    (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ‖x u - y u‖ ≤ supDistIcc T x y :=
  le_ciSup (hx.bddAbove_norm_sub_Icc hy) ⟨u, hu⟩

theorem supDistIcc_le_iff {T C : ℝ} (hT : 0 ≤ T) {x y : ℝ → E}
    (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) :
    supDistIcc T x y ≤ C ↔ ∀ u ∈ Icc 0 T, ‖x u - y u‖ ≤ C := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  rw [supDistIcc_def, ciSup_le_iff (hx.bddAbove_norm_sub_Icc hy)]
  exact ⟨fun h u hu ↦ h ⟨u, hu⟩, fun h u ↦ h u.1 u.2⟩

theorem supDistIcc_triangle {T : ℝ} (hT : 0 ≤ T) {x y z : ℝ → E}
    (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y) (hz : IsCadlagIcc T z) :
    supDistIcc T x z ≤ supDistIcc T x y + supDistIcc T y z := by
  refine (supDistIcc_le_iff hT hx hz).mpr fun u hu ↦ ?_
  calc ‖x u - z u‖
      ≤ ‖x u - y u‖ + ‖y u - z u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ supDistIcc T x y + supDistIcc T y z :=
        add_le_add (norm_sub_le_supDistIcc hx hy hu) (norm_sub_le_supDistIcc hy hz hu)

theorem supDistIcc_congr {T : ℝ} {x x' y y' : ℝ → E}
    (hx : EqOn x x' (Icc 0 T)) (hy : EqOn y y' (Icc 0 T)) :
    supDistIcc T x y = supDistIcc T x' y' := by
  simp only [supDistIcc_def]
  congr 1
  ext u
  rw [hx u.2, hy u.2]

/-- Dupire's stopped-path distance `d_∞((t, x), (t', x')) := ‖x_t - x'_{t'}‖_∞ + |t - t'|` on
`[0, T]`. -/
def stoppedPathDist (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) : ℝ :=
  supDistIcc T (stopPath t x) (stopPath t' x') + |t - t'|

theorem stoppedPathDist_def (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) :
    stoppedPathDist T t x t' x' = supDistIcc T (stopPath t x) (stopPath t' x') + |t - t'| := rfl

theorem stoppedPathDist_nonneg (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) :
    0 ≤ stoppedPathDist T t x t' x' :=
  add_nonneg (supDistIcc_nonneg _ _ _) (abs_nonneg _)

@[simp]
theorem stoppedPathDist_self (T t : ℝ) (x : ℝ → E) :
    stoppedPathDist T t x t x = 0 := by
  simp [stoppedPathDist_def]

theorem stoppedPathDist_comm (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) :
    stoppedPathDist T t x t' x' = stoppedPathDist T t' x' t x := by
  rw [stoppedPathDist_def, stoppedPathDist_def, supDistIcc_comm, abs_sub_comm]

theorem stoppedPathDist_triangle {T : ℝ} (hT : 0 ≤ T) {t₁ t₂ t₃ : ℝ} {x₁ x₂ x₃ : ℝ → E}
    (hx₁ : IsCadlagIcc T x₁) (hx₂ : IsCadlagIcc T x₂) (hx₃ : IsCadlagIcc T x₃) :
    stoppedPathDist T t₁ x₁ t₃ x₃ ≤
      stoppedPathDist T t₁ x₁ t₂ x₂ + stoppedPathDist T t₂ x₂ t₃ x₃ := by
  simp only [stoppedPathDist_def]
  have h1 := supDistIcc_triangle hT (hx₁.stopPath t₁) (hx₂.stopPath t₂) (hx₃.stopPath t₃)
  have h2 := abs_sub_le t₁ t₂ t₃
  linarith

theorem stoppedPathDist_eq_of_eqOn {T t t' : ℝ} {x x' y y' : ℝ → E}
    (hx : EqOn (stopPath t x) (stopPath t x') (Icc 0 T))
    (hy : EqOn (stopPath t' y) (stopPath t' y') (Icc 0 T)) :
    stoppedPathDist T t x t' y = stoppedPathDist T t x' t' y' := by
  simp only [stoppedPathDist_def]
  rw [supDistIcc_congr hx hy]

@[simp]
theorem stoppedPathDist_same_time (T t : ℝ) (x y : ℝ → E) :
    stoppedPathDist T t x t y = supDistIcc T (stopPath t x) (stopPath t y) := by
  simp [stoppedPathDist_def]

theorem supDistIcc_stopPath_le_stoppedPathDist (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) :
    supDistIcc T (stopPath t x) (stopPath t' x') ≤ stoppedPathDist T t x t' x' :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem abs_sub_le_stoppedPathDist (T t : ℝ) (x : ℝ → E) (t' : ℝ) (x' : ℝ → E) :
    |t - t'| ≤ stoppedPathDist T t x t' x' :=
  le_add_of_nonneg_left (supDistIcc_nonneg _ _ _)

theorem stoppedPathDist_vertPerturb_le {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (e : E)
    {x : ℝ → E} (hx : IsCadlagIcc T x) :
    stoppedPathDist T t (vertPerturb t e x) t x ≤ ‖e‖ := by
  rw [stoppedPathDist_same_time]
  refine (supDistIcc_le_iff hT ((hx.vertPerturb t e).stopPath t) (hx.stopPath t)).mpr fun u _ ↦ ?_
  rw [stopPath_vertPerturb_of_ge le_rfl e x, vertPerturb_apply]
  split_ifs <;> simp

end StoppedPathMetric

section StoppedPathSpace

variable (T : ℝ) (E : Type*)

/-- Representative type `{p : [0, T] × (ℝ → E) // IsCadlagIcc T p.2}` for stopped paths. -/
def StoppedPathRep [TopologicalSpace E] : Type _ :=
  {p : Icc (0 : ℝ) T × (ℝ → E) // IsCadlagIcc T p.2}

/-- Equivalence relation `(t, x) ~ (t', x')` iff `t = t'` and `x_t = x'_{t'}` on `[0, T]`. -/
def stoppedPathRel [TopologicalSpace E] (p q : StoppedPathRep T E) : Prop :=
  p.1.1 = q.1.1 ∧ EqOn (stopPath p.1.1.1 p.1.2) (stopPath q.1.1.1 q.1.2) (Icc 0 T)

/-- Setoid of stopped càdlàg paths on `[0, T]`. -/
def stoppedPathSetoid [TopologicalSpace E] : Setoid (StoppedPathRep T E) where
  r := stoppedPathRel T E
  iseqv :=
    ⟨fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩,
     fun h ↦ ⟨h.1.symm, h.2.symm⟩,
     fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

/-- Space `Λ_T` of stopped càdlàg paths `(t, x_t)` on `[0, T]`. -/
def StoppedPath [TopologicalSpace E] : Type _ :=
  Quotient (stoppedPathSetoid T E)

namespace StoppedPath

variable {T E}

/-- Canonical projection `(t, x) ↦ [(t, x)]` into `StoppedPath T E`. -/
def mk [TopologicalSpace E] (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x) :
    StoppedPath T E :=
  Quotient.mk (stoppedPathSetoid T E) ⟨(t, x), hx⟩

/-- Time coordinate `t ∈ [0, T]` of a stopped path `[(t, x)]`. -/
def time [TopologicalSpace E] (p : StoppedPath T E) : Icc (0 : ℝ) T :=
  Quotient.lift (fun q ↦ q.1.1) (fun _ _ (h : stoppedPathRel T E _ _) ↦ h.1) p

@[simp]
theorem time_mk [TopologicalSpace E] (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x) :
    (mk t x hx).time = t := rfl

/-- Evaluation `x_t(s)` of a stopped path `[(t, x)]` at `s ∈ [0, T]`. -/
def eval [TopologicalSpace E] (p : StoppedPath T E) (s : Icc (0 : ℝ) T) : E :=
  Quotient.lift (fun q ↦ stopPath q.1.1.1 q.1.2 s.1)
    (fun _ _ (h : stoppedPathRel T E _ _) ↦ h.2 s.2) p

@[simp]
theorem eval_mk [TopologicalSpace E] (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x)
    (s : Icc (0 : ℝ) T) :
    (mk t x hx).eval s = stopPath t.1 x s.1 := rfl

theorem mk_eq_mk_iff [TopologicalSpace E] {t t' : Icc (0 : ℝ) T} {x x' : ℝ → E}
    (hx : IsCadlagIcc T x) (hx' : IsCadlagIcc T x') :
    mk t x hx = mk t' x' hx' ↔
      t = t' ∧ EqOn (stopPath t.1 x) (stopPath t'.1 x') (Icc 0 T) :=
  Quotient.eq (r := stoppedPathSetoid T E)

@[simp]
theorem mk_stopPath [TopologicalSpace E] (t : Icc (0 : ℝ) T) (x : ℝ → E)
    (hx : IsCadlagIcc T x) :
    mk t (stopPath t.1 x) (hx.stopPath t.1) = mk t x hx :=
  (mk_eq_mk_iff (hx.stopPath t.1) hx).mpr ⟨rfl, fun s _ ↦ by simp⟩

@[elab_as_elim]
theorem ind [TopologicalSpace E] {motive : StoppedPath T E → Prop}
    (h : ∀ (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x), motive (mk t x hx))
    (p : StoppedPath T E) : motive p :=
  Quotient.ind (fun q ↦ h q.1.1 q.1.2 q.2) p

/-- Metric distance function on `StoppedPath T E`. -/
def qdist [NormedAddCommGroup E] (p q : StoppedPath T E) : ℝ :=
  Quotient.lift₂ (fun a b ↦ stoppedPathDist T a.1.1.1 a.1.2 b.1.1.1 b.1.2)
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have hta0 : a₁.1.1 = a₂.1.1 := ha.1
      have htb0 : b₁.1.1 = b₂.1.1 := hb.1
      have hta : a₁.1.1.1 = a₂.1.1.1 := congrArg Subtype.val hta0
      have htb : b₁.1.1.1 = b₂.1.1.1 := congrArg Subtype.val htb0
      have h1 : EqOn (stopPath a₁.1.1.1 a₁.1.2) (stopPath a₁.1.1.1 a₂.1.2) (Icc 0 T) :=
        fun s hs ↦ by simpa only [hta] using ha.2 hs
      have h2 : EqOn (stopPath b₁.1.1.1 b₁.1.2) (stopPath b₁.1.1.1 b₂.1.2) (Icc 0 T) :=
        fun s hs ↦ by simpa only [htb] using hb.2 hs
      have heq := stoppedPathDist_eq_of_eqOn h1 h2
      simpa only [hta, htb] using heq)
    p q

/-- `StoppedPath T E` is a metric space under
`d_∞((t, x), (t', x')) = ‖x_t - x'_{t'}‖_∞ + |t - t'|`. -/
instance instMetricSpace [NormedAddCommGroup E] : MetricSpace (StoppedPath T E) where
  dist := qdist
  dist_self p := ind (fun t x _ ↦ stoppedPathDist_self T t.1 x) p
  dist_comm p q := ind (fun t x _ ↦ ind (fun t' x' _ ↦ stoppedPathDist_comm T t.1 x t'.1 x') q) p
  dist_triangle p q r := by
    induction p using ind with | h t₁ x₁ hx₁ =>
    induction q using ind with | h t₂ x₂ hx₂ =>
    induction r using ind with | h t₃ x₃ hx₃ =>
    have hT : 0 ≤ T := t₁.2.1.trans t₁.2.2
    exact stoppedPathDist_triangle hT hx₁ hx₂ hx₃
  eq_of_dist_eq_zero {p q} hpq := by
    induction p using ind with | h t x hx =>
    induction q using ind with | h t' x' hx' =>
    have hpq' : stoppedPathDist T t.1 x t'.1 x' = 0 := hpq
    have h1 : supDistIcc T (stopPath t.1 x) (stopPath t'.1 x') = 0 :=
      le_antisymm ((supDistIcc_stopPath_le_stoppedPathDist T t.1 x t'.1 x').trans hpq'.le)
        (supDistIcc_nonneg _ _ _)
    have h2 : |t.1 - t'.1| = 0 :=
      le_antisymm ((abs_sub_le_stoppedPathDist T t.1 x t'.1 x').trans hpq'.le) (abs_nonneg _)
    have ht : t = t' := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h2))
    refine (mk_eq_mk_iff hx hx').mpr ⟨ht, fun s hs ↦ ?_⟩
    have hnorm : ‖stopPath t.1 x s - stopPath t'.1 x' s‖ ≤ 0 :=
      (norm_sub_le_supDistIcc (hx.stopPath t.1) (hx'.stopPath t'.1) hs).trans h1.le
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

@[simp]
theorem dist_mk [NormedAddCommGroup E] (t t' : Icc (0 : ℝ) T) (x x' : ℝ → E)
    (hx : IsCadlagIcc T x) (hx' : IsCadlagIcc T x') :
    dist (mk t x hx) (mk t' x' hx') = stoppedPathDist T t.1 x t'.1 x' := rfl

private lemma isCadlag_of_tendstoUniformly [NormedAddCommGroup E] [CompleteSpace E]
    {X : Type*} [TopologicalSpace X] [LinearOrder X]
    {y : ℕ → X → E} {yLim : X → E}
    (hy : ∀ n, IsCadlag (y n))
    (hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, ‖y n s - yLim s‖ < ε) :
    IsCadlag yLim := by
  constructor
  · intro a
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
    have hrc : Tendsto (y N) (𝓝[>] a) (𝓝 (y N a)) := (hy N).isRightContinuous a
    have hball : ∀ᶠ s in 𝓝[>] a, dist (y N s) (y N a) < ε / 3 :=
      Metric.tendsto_nhds.mp hrc (ε / 3) (by positivity)
    filter_upwards [hball] with s hs
    have h1 : ‖yLim s - y N s‖ < ε / 3 := by
      rw [norm_sub_rev]; exact hN N le_rfl s
    have h2 : ‖y N s - y N a‖ < ε / 3 := by simpa [dist_eq_norm] using hs
    have h3 := hN N le_rfl a
    rw [dist_eq_norm]
    have ha1 := norm_sub_le_norm_sub_add_norm_sub (yLim s) (y N s) (yLim a)
    have ha2 := norm_sub_le_norm_sub_add_norm_sub (y N s) (y N a) (yLim a)
    linarith
  · intro a
    by_cases hbot : (𝓝[<] a) = ⊥
    · exact ⟨yLim a, by simp [hbot]⟩
    · have : (𝓝[<] a).NeBot := neBot_iff.mpr hbot
      have hcauchy : Cauchy (Filter.map yLim (𝓝[<] a)) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
        obtain ⟨l, hl⟩ := (hy N).tendsto_nhdsLT a
        have hmem : {s | s < a ∧ ‖y N s - l‖ < ε / 6} ∈ 𝓝[<] a := by
          have hb : (y N) ⁻¹' Metric.ball l (ε / 6) ∈ 𝓝[<] a :=
            hl (Metric.ball_mem_nhds l (by positivity))
          filter_upwards [self_mem_nhdsWithin, hb] with s hs1 hs2
          exact ⟨hs1, by simpa [Metric.mem_ball, dist_eq_norm] using hs2⟩
        refine ⟨yLim '' {s | s < a ∧ ‖y N s - l‖ < ε / 6}, image_mem_map hmem, ?_⟩
        rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
        rw [dist_eq_norm]
        have ha1 := norm_sub_le_norm_sub_add_norm_sub (yLim s) (y N s) (yLim s')
        have ha2 := norm_sub_le_norm_sub_add_norm_sub (y N s) (y N s') (yLim s')
        have ha3 := norm_sub_le_norm_sub_add_norm_sub (y N s) l (y N s')
        have h1 : ‖yLim s - y N s‖ < ε / 3 := by
          rw [norm_sub_rev]; exact hN N le_rfl s
        have h2 := hN N le_rfl s'
        have h3 : ‖l - y N s'‖ < ε / 6 := by
          rw [norm_sub_rev]; exact hs'.2
        linarith [hs.2]
      exact CompleteSpace.complete hcauchy

/-- `StoppedPath T E` is a complete metric space whenever `E` is complete. -/
instance instCompleteSpace [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (StoppedPath T E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let r : ℕ → StoppedPathRep T E := fun n ↦ Quotient.out (u n)
  have hr : ∀ n, u n = Quotient.mk (stoppedPathSetoid T E) (r n) :=
    fun n ↦ (Quotient.out_eq (u n)).symm
  let t : ℕ → ℝ := fun n ↦ (r n).1.1.1
  have ht : ∀ n, t n ∈ Icc 0 T := fun n ↦ (r n).1.1.2
  have hT : 0 ≤ T := (ht 0).1.trans (ht 0).2
  let x : ℕ → ℝ → E := fun n ↦ (r n).1.2
  have hx : ∀ n, IsCadlagIcc T (x n) := fun n ↦ (r n).2
  have hdist : ∀ n m, dist (u n) (u m) = stoppedPathDist T (t n) (x n) (t m) (x m) := by
    intro n m; rw [hr n, hr m]; rfl
  have htc : CauchySeq t := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle := abs_sub_le_stoppedPathDist T (t m) (x m) (t n) (x n)
    rw [← hdist m n] at hle
    exact hle.trans_lt (hN m hm n hn)
  obtain ⟨tLim, htLim_lim⟩ := cauchySeq_tendsto_of_complete htc
  have htLim : tLim ∈ Icc 0 T := isClosed_Icc.mem_of_tendsto htLim_lim (Eventually.of_forall ht)
  let y : ℕ → Icc (0 : ℝ) T → E := fun n s ↦ stopPath (t n) (x n) s.1
  have hy_cauchy : ∀ s, CauchySeq (fun n ↦ y n s) := by
    intro s
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 : dist (y m s) (y n s) ≤
        supDistIcc T (stopPath (t m) (x m)) (stopPath (t n) (x n)) := by
      simpa [y, dist_eq_norm] using
        norm_sub_le_supDistIcc ((hx m).stopPath _) ((hx n).stopPath _) s.2
    have h2 : supDistIcc T (stopPath (t m) (x m)) (stopPath (t n) (x n)) ≤
        stoppedPathDist T (t m) (x m) (t n) (x n) :=
      supDistIcc_stopPath_le_stoppedPathDist _ _ _ _ _
    rw [← hdist m n] at h2
    exact (h1.trans h2).trans_lt (hN m hm n hn)
  have hy_lim_ex : ∀ s, ∃ l, Tendsto (fun n ↦ y n s) atTop (𝓝 l) :=
    fun s ↦ cauchySeq_tendsto_of_complete (hy_cauchy s)
  let yLim : Icc (0 : ℝ) T → E := fun s ↦ Classical.choose (hy_lim_ex s)
  have hyLim_lim : ∀ s, Tendsto (fun n ↦ y n s) atTop (𝓝 (yLim s)) :=
    fun s ↦ Classical.choose_spec (hy_lim_ex s)
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, ‖y n s - yLim s‖ < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
    refine ⟨N, fun n hn s ↦ ?_⟩
    have hle : ∀ m ≥ N, ‖y n s - y m s‖ ≤ ε / 2 := fun m hm ↦ by
      have h1 : ‖y n s - y m s‖ ≤ supDistIcc T (stopPath (t n) (x n)) (stopPath (t m) (x m)) :=
        norm_sub_le_supDistIcc ((hx n).stopPath _) ((hx m).stopPath _) s.2
      have h2 : supDistIcc T (stopPath (t n) (x n)) (stopPath (t m) (x m)) ≤ dist (u n) (u m) := by
        rw [hdist n m]; exact supDistIcc_stopPath_le_stoppedPathDist _ _ _ _ _
      exact (h1.trans h2).trans (hN n hn m hm).le
    have htend : Tendsto (fun m ↦ ‖y n s - y m s‖) atTop (𝓝 ‖y n s - yLim s‖) :=
      (tendsto_const_nhds.sub (hyLim_lim s)).norm
    have hbound : ‖y n s - yLim s‖ ≤ ε / 2 :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨N, hle⟩)
    linarith
  have hyLim_cad : IsCadlag yLim :=
    isCadlag_of_tendstoUniformly (fun n ↦ (hx n).stopPath (t n)) hunif
  let xLim : ℝ → E := fun s ↦ yLim (projIcc 0 T hT s)
  have hxLim_eq : ∀ s : Icc (0 : ℝ) T, xLim s.1 = yLim s := fun s ↦ by
    simp only [xLim, projIcc_of_mem hT s.2, Subtype.coe_eta]
  have hxLim_cad : IsCadlagIcc T xLim := by
    simpa only [IsCadlagIcc, hxLim_eq] using hyLim_cad
  have hyLim_const : ∀ u : Icc (0 : ℝ) T, tLim ≤ u.1 → yLim u = yLim ⟨tLim, htLim⟩ := by
    intro u htu
    rcases eq_or_lt_of_le htu with rfl | hlt
    · rfl
    · have hconst : ∀ v : Icc (0 : ℝ) T, tLim < v.1 → yLim v = yLim ⟨T, right_mem_Icc.mpr hT⟩ := by
        intro v htv
        have hev : ∀ᶠ n in atTop, y n v = y n ⟨T, right_mem_Icc.mpr hT⟩ := by
          filter_upwards [(tendsto_order.1 htLim_lim).2 v.1 htv] with n htn
          simp only [y, stopPath_eq_of_le htn.le, stopPath_eq_of_le (htn.le.trans v.2.2)]
        exact tendsto_nhds_unique (hyLim_lim v) ((hyLim_lim ⟨T, right_mem_Icc.mpr hT⟩).congr'
          (hev.mono fun _ h ↦ h.symm))
      have hTgt : tLim < T := hlt.trans_le u.2.2
      have : (𝓝[>] (⟨tLim, htLim⟩ : Icc (0 : ℝ) T)).NeBot :=
        nhdsGT_neBot_of_exists_gt ⟨⟨T, right_mem_Icc.mpr hT⟩, Subtype.coe_lt_coe.mp hTgt⟩
      have hrc := hyLim_cad.isRightContinuous ⟨tLim, htLim⟩
      have hev_rc : yLim =ᶠ[𝓝[>] (⟨tLim, htLim⟩ : Icc (0 : ℝ) T)]
          fun _ ↦ yLim ⟨T, right_mem_Icc.mpr hT⟩ := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact hconst v (Subtype.coe_lt_coe.mpr hv)
      have ht_eq : yLim ⟨tLim, htLim⟩ = yLim ⟨T, right_mem_Icc.mpr hT⟩ :=
        tendsto_nhds_unique hrc.tendsto (tendsto_const_nhds.congr' hev_rc.symm)
      rw [hconst u hlt, ht_eq]
  have hxLim_stop : EqOn (stopPath tLim xLim) xLim (Icc 0 T) := by
    intro s hs
    rcases le_or_gt s tLim with hst | hts
    · rw [stopPath_eq_of_ge hst]
    · rw [stopPath_eq_of_le hts.le, hxLim_eq ⟨tLim, htLim⟩, hxLim_eq ⟨s, hs⟩,
        hyLim_const ⟨s, hs⟩ hts.le]
  refine ⟨mk ⟨tLim, htLim⟩ xLim hxLim_cad, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hunif (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htLim_lim (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [hr n, show Quotient.mk (stoppedPathSetoid T E) (r n) =
      mk ⟨t n, ht n⟩ (x n) (hx n) from rfl, dist_mk]
  have hsup : supDistIcc T (stopPath (t n) (x n)) (stopPath tLim xLim) ≤ ε / 2 := by
    rw [supDistIcc_congr (fun _ _ ↦ rfl) hxLim_stop]
    refine (supDistIcc_le_iff hT ((hx n).stopPath _) hxLim_cad).mpr fun s hs ↦ ?_
    have h1 := hN₁ n ((le_max_left N₁ N₂).trans hn) ⟨s, hs⟩
    simpa only [y, hxLim_eq ⟨s, hs⟩] using h1.le
  have htime : |t n - tLim| < ε / 2 := by
    simpa [Real.dist_eq] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  rw [stoppedPathDist_def]
  linarith

end StoppedPath

end StoppedPathSpace

section NonAnticipative

variable {E G : Type*}

/-- A functional `F : ℝ → (ℝ → E) → G` is non-anticipative on `[0, T]` if `F t x` depends only on
the restriction of `x` to `[0, t]` for càdlàg paths on `[0, T]`. -/
def IsNonAnticipative [TopologicalSpace E] (T : ℝ) (F : ℝ → (ℝ → E) → G) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x y, IsCadlagIcc T x → IsCadlagIcc T y → EqOn x y (Icc 0 t) → F t x = F t y

theorem isNonAnticipative_iff [TopologicalSpace E] (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsNonAnticipative T F ↔
      ∀ t ∈ Icc 0 T, ∀ x y, IsCadlagIcc T x → IsCadlagIcc T y → EqOn x y (Icc 0 t) →
        F t x = F t y := Iff.rfl

theorem IsNonAnticipative.eq_stopPath [TopologicalSpace E] {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsNonAnticipative T F) {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ → E}
    (hx : IsCadlagIcc T x) :
    F t x = F t (stopPath t x) :=
  hF t ht x (stopPath t x) hx (hx.stopPath t) fun _ hs ↦ (stopPath_eq_of_ge hs.2 x).symm

theorem IsNonAnticipative.eq_of_eqOn_stopPath [TopologicalSpace E] {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsNonAnticipative T F) {t : ℝ} (ht : t ∈ Icc 0 T) {x y : ℝ → E}
    (hx : IsCadlagIcc T x) (hy : IsCadlagIcc T y)
    (heq : EqOn (stopPath t x) (stopPath t y) (Icc 0 T)) :
    F t x = F t y := by
  rw [hF.eq_stopPath ht hx, hF.eq_stopPath ht hy]
  exact hF t ht (stopPath t x) (stopPath t y) (hx.stopPath t) (hy.stopPath t)
    (heq.mono (Icc_subset_Icc_right ht.2))

/-- Canonical lift of a non-anticipative functional `F` to the quotient space `StoppedPath T E`. -/
def IsNonAnticipative.toStoppedPath [TopologicalSpace E] {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsNonAnticipative T F) : StoppedPath T E → G :=
  Quotient.lift (fun p ↦ F p.1.1.1 p.1.2) fun p q h ↦ by
    rcases h with ⟨ht0, hq⟩
    have ht : p.1.1.1 = q.1.1.1 := congrArg Subtype.val ht0
    rw [ht]
    rw [ht] at hq
    exact hF.eq_of_eqOn_stopPath q.1.1.2 p.2 q.2 hq

@[simp]
theorem IsNonAnticipative.toStoppedPath_mk [TopologicalSpace E] {T : ℝ} {F : ℝ → (ℝ → E) → G}
    (hF : IsNonAnticipative T F) (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x) :
    hF.toStoppedPath (StoppedPath.mk t x hx) = F t.1 x := rfl

/-- Non-anticipativity on `[0, T]` is equivalent to factoring through `StoppedPath T E`. -/
theorem isNonAnticipative_iff_factors_through_stoppedPath [TopologicalSpace E]
    (T : ℝ) (F : ℝ → (ℝ → E) → G) :
    IsNonAnticipative T F ↔
      ∃ f : StoppedPath T E → G,
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ → E) (hx : IsCadlagIcc T x),
          F t.1 x = f (StoppedPath.mk t x hx) := by
  constructor
  · intro hF
    exact ⟨hF.toStoppedPath, fun _ _ _ ↦ rfl⟩
  · rintro ⟨f, hf⟩ t ht x y hx hy heq
    rw [hf ⟨t, ht⟩ x hx, hf ⟨t, ht⟩ y hy]
    congr 1
    refine (StoppedPath.mk_eq_mk_iff hx hy).mpr ⟨rfl, fun s hs ↦ ?_⟩
    exact stopPath_congr_Icc ht.1 heq hs.1

theorem IsNonAnticipative.const [TopologicalSpace E] (T : ℝ) (c : G) :
    IsNonAnticipative T (fun _ _ ↦ c : ℝ → (ℝ → E) → G) :=
  fun _ _ _ _ _ _ _ ↦ rfl

end NonAnticipative

end ProbabilityTheory
