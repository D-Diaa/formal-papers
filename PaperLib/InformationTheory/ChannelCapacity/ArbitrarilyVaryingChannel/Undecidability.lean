module

public import PaperLib.Computability.ComputableAnalysis.BanachMazur
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.Computability.Halting.Completeness
public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Basic

import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.MaxCapacity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Algorithmic Undecidability of Denial-of-Service Detection for AVCs

Turing-machine undecidability of Denial-of-Service (DoS) attack detection for discrete memoryless
arbitrarily varying channels (AVCs) $W : X \times S \to \mathrm{PMF}\,Y$ under partial jammer
knowledge ($C_{\mathrm{avg}}(W) = 0$, equivalently symmetrizability) and full jammer knowledge
($C_{\max}(W) = 0$, equivalently pairwise-intersecting output convex hulls), following Boche,
Schaefer, and Poor (2020), Ahlswede (1978), and Csiszár–Narayan (1988):

- `avcRepresentation` equips finite-alphabet AVCs with the canonical Cauchy-real representation
  induced via `Weihrauch.Representation.piFintype` along `avcToVec`.
- `paramAVC` builds a computable one-parameter family $W_\alpha$ ($0 \le \alpha \le 1$) bridging
  symmetrizable zero-capacity channels ($\alpha = 0$) and non-symmetrizable positive-capacity
  channels ($\alpha > 0$), while `haltingCodeReal` and `haltingAVC` encode stagewise bounded halting
  `Nat.Partrec.Code.evaln` to rule out `ComputablePred`, `Computability.IsBanachMazurComputable`,
  and `Computability.IsComputableMap` DoS detectors when $|X|, |Y| \ge 2$ and $|S| \ge 1$.

## Main declarations

- `PaperLib.InformationTheory.avcToVec`, `PaperLib.InformationTheory.avcToVec_injective`,
  `PaperLib.InformationTheory.avcRepresentation`,
  `PaperLib.InformationTheory.isName_avcRepresentation_iff`,
  `PaperLib.InformationTheory.isComputableMap_avcRepresentation_iff`,
  `PaperLib.InformationTheory.twoPointPMF`, `PaperLib.InformationTheory.paramAVC`,
  `PaperLib.InformationTheory.isSymmetrizable_paramAVC_iff`,
  `PaperLib.InformationTheory.disjoint_outputConvexHull_paramAVC_iff`,
  `PaperLib.InformationTheory.avcMaxCapacity_paramAVC_eq_zero_iff`,
  `PaperLib.InformationTheory.avcAvgCapacity_paramAVC_eq_zero_iff`,
  `PaperLib.InformationTheory.isComputableMap_paramAVC`,
  `PaperLib.InformationTheory.haltingCodeReal`,
  `PaperLib.InformationTheory.haltingCodeReal_bounds`,
  `PaperLib.InformationTheory.haltingCodeReal_eq_zero_iff`,
  `PaperLib.InformationTheory.isComputableMap_haltingCodeReal`,
  `PaperLib.InformationTheory.haltingAVC`,
  `PaperLib.InformationTheory.isComputableMap_haltingAVC`,
  `PaperLib.InformationTheory.not_computablePred_isSymmetrizable_haltingAVC`,
  `PaperLib.InformationTheory.not_computablePred_avcMaxCapacity_eq_zero_haltingAVC`,
  `PaperLib.InformationTheory.not_computablePred_avcAvgCapacity_eq_zero_haltingAVC`,
  `PaperLib.InformationTheory.not_isBanachMazurComputable_isSymmetrizable`,
  `PaperLib.InformationTheory.not_isBanachMazurComputable_avcMaxCapacity_eq_zero`,
  `PaperLib.InformationTheory.not_isBanachMazurComputable_avcAvgCapacity_eq_zero`,
  `PaperLib.InformationTheory.not_isComputableMap_isSymmetrizable`,
  `PaperLib.InformationTheory.not_isComputableMap_avcMaxCapacity_eq_zero`,
  `PaperLib.InformationTheory.not_isComputableMap_avcAvgCapacity_eq_zero`,
  `PaperLib.InformationTheory.not_isComputableMap_isSymmetrizable_bool`,
  `PaperLib.InformationTheory.not_isComputableMap_avcMaxCapacity_eq_zero_bool`.
-/

public section

open scoped BigOperators ENNReal
open Weihrauch InformationTheory

namespace PaperLib.InformationTheory

variable {X Y S : Type*}

/-! ### Canonical Cauchy-real representation of finite-alphabet AVCs -/

section AVCRepresentation

/-- Real-valued transition-probability vector `(W x s y).toReal` of an AVC `W : AVC X Y S`. -/
@[expose] def avcToVec (W : AVC X Y S) : X × S × Y → ℝ := fun z ↦ (W z.1 z.2.1 z.2.2).toReal

/-- The coordinate vector map `avcToVec : AVC X Y S → (X × S × Y → ℝ)` is injective. -/
theorem avcToVec_injective : Function.Injective (avcToVec (X := X) (Y := Y) (S := S)) := by
  intro W₁ W₂ h; funext x s; ext y
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top (W₁ x s) y)
    (PMF.apply_ne_top (W₂ x s) y)).mp (congr_fun h (x, s, y))

/-- Canonical Cauchy-real representation of `AVC X Y S` induced via `Representation.piFintype`. -/
noncomputable def avcRepresentation [Fintype X] [Fintype Y] [Fintype S] :
    Representation (AVC X Y S) where
  toPFun w :=
    ⟨∃ h : w ∈ (Representation.piFintype (fun _ : X × S × Y ↦ Computability.cauchyRepReal)).dom,
      ∃ W : AVC X Y S, avcToVec W =
        (Representation.piFintype (fun _ : X × S × Y ↦ Computability.cauchyRepReal)).eval w h,
     fun h ↦ Classical.choose h.2⟩
  surjective W := by
    let δVec := Representation.piFintype (fun _ : X × S × Y ↦ Computability.cauchyRepReal)
    obtain ⟨w, hw⟩ := δVec.exists_isName (avcToVec W)
    have hdom : ∃ h : w ∈ δVec.dom, ∃ W' : AVC X Y S, avcToVec W' = δVec.eval w h :=
      ⟨hw.mem_dom, W, (hw.eval_eq hw.mem_dom).symm⟩
    exact ⟨w, hdom, avcToVec_injective ((Classical.choose_spec hdom.2).trans
      (hw.eval_eq hw.mem_dom))⟩

/-- Coordinatewise naming characterization for `avcRepresentation`. -/
@[grind =]
theorem isName_avcRepresentation_iff [Fintype X] [Fintype Y] [Fintype S]
    {w : ℕ → ℕ} {W : AVC X Y S} :
    avcRepresentation.IsName w W ↔
      ∀ x s y, Computability.cauchyRepReal.IsName
        (unpairSeq w (Fintype.equivFin (X × S × Y) (x, s, y)).1) (W x s y).toReal := by
  let δVec := Representation.piFintype (fun _ : X × S × Y ↦ Computability.cauchyRepReal)
  have hvec : avcRepresentation.IsName w W ↔ δVec.IsName w (avcToVec W) := by
    rw [Representation.isName_def]
    refine ⟨fun ⟨h, hW⟩ ↦ ⟨h.1, (Classical.choose_spec h.2).symm.trans (congrArg avcToVec hW)⟩,
      fun hw ↦ ?_⟩
    have hdom : ∃ h₀ : w ∈ δVec.dom, ∃ W' : AVC X Y S, avcToVec W' = δVec.eval w h₀ :=
      ⟨hw.mem_dom, W, (hw.eval_eq hw.mem_dom).symm⟩
    exact ⟨hdom, avcToVec_injective ((Classical.choose_spec hdom.2).trans
      (hw.eval_eq hw.mem_dom))⟩
  rw [hvec, Representation.isName_piFintype_iff]
  exact ⟨fun h x s y ↦ h (x, s, y), fun h ⟨x, s, y⟩ ↦ h x s y⟩

/-- Coordinatewise characterization of `(δZ, avcRepresentation)`-computable AVC families. -/
theorem isComputableMap_avcRepresentation_iff [Fintype X] [Fintype Y] [Fintype S]
    {Z : Type*} {δZ : Representation Z} {g : Z → AVC X Y S} :
    Computability.IsComputableMap δZ avcRepresentation (g : Z →. AVC X Y S) ↔
      ∀ x s y, Computability.IsComputableMap δZ Computability.cauchyRepReal
        (((fun z : Z ↦ (g z x s y).toReal) : Z → ℝ) : Z →. ℝ) := by
  let δVec := Representation.piFintype (fun _ : X × S × Y ↦ Computability.cauchyRepReal)
  have hbridge : Computability.IsComputableMap δZ avcRepresentation (g : Z →. AVC X Y S) ↔
      Computability.IsComputableMap δZ δVec
        (((fun z : Z ↦ avcToVec (g z)) : Z → X × S × Y → ℝ) : Z →. (X × S × Y → ℝ)) := by
    rw [Computability.isComputableMap_iff, Computability.isComputableMap_iff]
    simp_rw [Computability.isRealizer_lift_iff]
    constructor <;> rintro ⟨F, hF, hreal⟩ <;> refine ⟨F, hF, fun p z hz ↦ ?_⟩ <;>
    · obtain ⟨q, hqF, hqg⟩ := hreal hz
      exact ⟨q, hqF, by
        first
        | exact Representation.mem_piFintype_iff.mpr fun ⟨x, s, y⟩ ↦
            (isName_avcRepresentation_iff.mp hqg) x s y
        | exact isName_avcRepresentation_iff.mpr fun x s y ↦
            (Representation.mem_piFintype_iff.mp hqg) (x, s, y)⟩
  rw [hbridge, Computability.isComputableMap_piFintype_lift_iff]
  exact ⟨fun h x s y ↦ h (x, s, y), fun h ⟨x, s, y⟩ ↦ h x s y⟩

end AVCRepresentation

/-! ### One-parameter bridging family of AVCs -/

section ParametricAVC

private lemma ite_eq_left_cls {c : Prop} {α : Sort*} {a b : α} (h : c) :
    @ite α c (Classical.propDecidable c) a b = a := by
  classical
  exact ite_eq_left h

private lemma ite_eq_right_cls {c : Prop} {α : Sort*} {a b : α} (h : ¬ c) :
    @ite α c (Classical.propDecidable c) a b = b := by
  classical
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- Two-point probability mass function on `Y` placing mass `1 - α` at `y₀` and `α` at `y₁`. -/
noncomputable def twoPointPMF [Fintype Y] (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : PMF Y :=
  let f : Y → ℝ≥0∞ := fun y ↦ @ite ℝ≥0∞ (y = y₀) (Classical.propDecidable (y = y₀))
    (ENNReal.ofReal (1 - α))
    (@ite ℝ≥0∞ (y = y₁) (Classical.propDecidable (y = y₁)) (ENNReal.ofReal α) 0)
  PMF.ofFintype f (by
    classical
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀),
      ← Finset.add_sum_erase (Finset.univ.erase y₀) _
        (Finset.mem_erase.mpr ⟨hy.symm, Finset.mem_univ y₁⟩)]
    have hzero : ∑ y ∈ (Finset.univ.erase y₀).erase y₁, f y = 0 := Finset.sum_eq_zero fun y hy' ↦ by
      dsimp only [f]
      rw [ite_eq_right_cls (Finset.mem_erase.mp (Finset.mem_erase.mp hy').2).1,
        ite_eq_right_cls (Finset.mem_erase.mp hy').1]
    dsimp only [f]
    rw [ite_eq_left_cls rfl, ite_eq_right_cls hy.symm, ite_eq_left_cls rfl, hzero,
      add_zero, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one])

@[simp, grind =]
theorem twoPointPMF_apply_left [Fintype Y] (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    twoPointPMF y₀ y₁ hy α h0 h1 y₀ = ENNReal.ofReal (1 - α) :=
  (PMF.ofFintype_apply _ _).trans (ite_eq_left_cls rfl)

@[simp, grind =]
theorem twoPointPMF_apply_right [Fintype Y] (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    twoPointPMF y₀ y₁ hy α h0 h1 y₁ = ENNReal.ofReal α :=
  (PMF.ofFintype_apply _ _).trans ((ite_eq_right_cls hy.symm).trans (ite_eq_left_cls rfl))

private lemma twoPointPMF_apply_of_ne [Fintype Y] {y₀ y₁ y : Y} (hy : y₀ ≠ y₁)
    (h₀ : y ≠ y₀) (h₁ : y ≠ y₁) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    twoPointPMF y₀ y₁ hy α h0 h1 y = 0 :=
  (PMF.ofFintype_apply _ _).trans ((ite_eq_right_cls h₀).trans (ite_eq_right_cls h₁))

@[simp]
theorem twoPointPMF_zero [Fintype Y] (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    twoPointPMF y₀ y₁ hy 0 h0 h1 = PMF.pure y₀ := by
  classical
  ext y
  by_cases hy0 : y = y₀
  · rw [hy0]; simp
  · by_cases hy1 : y = y₁
    · rw [hy1]; simp [hy.symm]
    · rw [twoPointPMF_apply_of_ne hy hy0 hy1, PMF.pure_apply, ite_eq_right_cls hy0]

/-- One-parameter family of state-independent AVCs `W_α : AVC X Y S` transmitting
`twoPointPMF y₀ y₁ hy α h0 h1` at `x = x₀` and `PMF.pure y₀` at all other inputs `x ≠ x₀`. -/
noncomputable def paramAVC [Fintype Y] (x₀ : X) (y₀ y₁ : Y)
    (hy : y₀ ≠ y₁) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : AVC X Y S :=
  fun x _ ↦ @ite (PMF Y) (x = x₀) (Classical.propDecidable (x = x₀))
    (twoPointPMF y₀ y₁ hy α h0 h1) (PMF.pure y₀)

@[simp, grind =]
theorem paramAVC_apply_left [Fintype Y] (x₀ : X) (y₀ y₁ : Y)
    (hy : y₀ ≠ y₁) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (s : S) :
    (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) x₀ s = twoPointPMF y₀ y₁ hy α h0 h1 :=
  ite_eq_left_cls rfl

private lemma paramAVC_apply_of_ne [Fintype Y] {x₀ x : X} (hx : x ≠ x₀)
    (y₀ y₁ : Y) (hy : y₀ ≠ y₁) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (s : S) :
    (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) x s = PMF.pure y₀ :=
  ite_eq_right_cls hx

@[simp]
theorem paramAVC_zero [Fintype Y] (x₀ : X) (y₀ y₁ : Y)
    (hy : y₀ ≠ y₁) (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    (paramAVC x₀ y₀ y₁ hy 0 h0 h1 : AVC X Y S) = constAVC (PMF.pure y₀) := by
  funext x s; by_cases hx : x = x₀
  · rw [hx, paramAVC_apply_left, twoPointPMF_zero, constAVC_apply]
  · rw [paramAVC_apply_of_ne hx, constAVC_apply]

private lemma bind_const_pmf (q : PMF S) (p : PMF Y) : q.bind (fun _ : S ↦ p) = p := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

private lemma bind_const_avc_row {W : AVC X Y S} {x : X} {p : PMF Y}
    (h : ∀ s : S, W x s = p) (q : PMF S) : q.bind (W x) = p := by
  rw [show W x = fun _ : S ↦ p from funext h, bind_const_pmf]

private lemma twoPointPMF_ne_pure_of_pos [Fintype Y] (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    {α : ℝ} (hpos : 0 < α) (h1 : α ≤ 1) :
    twoPointPMF y₀ y₁ hy α hpos.le h1 ≠ PMF.pure y₀ := fun heq ↦ by
  have hy1 := congrArg (fun p : PMF Y ↦ (p y₁).toReal) heq
  rw [twoPointPMF_apply_right, ENNReal.toReal_ofReal hpos.le,
    PMF.pure_apply, ite_eq_right_cls hy.symm, ENNReal.toReal_zero] at hy1
  linarith

private lemma twoPointPMF_ne_bind_paramAVC_of_ne [Fintype Y]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    {α : ℝ} (hpos : 0 < α) (h1 : α ≤ 1) (q₀ q₁ : PMF S) :
    q₀.bind ((paramAVC x₀ y₀ y₁ hy α hpos.le h1 : AVC X Y S) x₀) ≠
      q₁.bind ((paramAVC x₀ y₀ y₁ hy α hpos.le h1 : AVC X Y S) x₁) := by
  rw [bind_const_avc_row (paramAVC_apply_left x₀ y₀ y₁ hy α hpos.le h1),
    bind_const_avc_row (paramAVC_apply_of_ne hx.symm y₀ y₁ hy α hpos.le h1)]
  exact twoPointPMF_ne_pure_of_pos y₀ y₁ hy hpos h1

/-- `paramAVC x₀ y₀ y₁ hy α h0 h1` is symmetrizable if and only if `α = 0`. -/
theorem isSymmetrizable_paramAVC_iff [Fintype Y] [Fintype S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsSymmetrizable (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) ↔ α = 0 := by
  refine ⟨fun hsymm ↦ ?_, fun hα ↦ ?_⟩
  · obtain ⟨U, hU⟩ := isSymmetrizable_iff.mp hsymm
    exact by_contra fun hne ↦ twoPointPMF_ne_bind_paramAVC_of_ne hx hy
      (lt_of_le_of_ne h0 (Ne.symm hne)) h1 (U x₁) (U x₀) (mem_symmetrizerSet_iff_bind.mp hU x₀ x₁)
  · subst hα; rw [paramAVC_zero]; exact isSymmetrizable_constAVC (PMF.pure y₀)

/-- Every pair of inputs of `paramAVC x₀ y₀ y₁ hy α h0 h1` has non-disjoint output convex hulls
if and only if `α = 0`. -/
theorem disjoint_outputConvexHull_paramAVC_iff [Fintype Y] [Finite S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (∀ x x' : X, ¬ Disjoint (outputConvexHull (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) x)
      (outputConvexHull (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) x')) ↔ α = 0 := by
  have _ : Fintype S := Fintype.ofFinite S
  refine ⟨fun hall ↦ by_contra fun hne ↦ hall x₀ x₁ (Set.disjoint_left.mpr ?_), fun hα x x' ↦ ?_⟩
  · intro p hp₀ hp₁
    obtain ⟨q₀, rfl⟩ := mem_outputConvexHull_iff.mp hp₀
    obtain ⟨q₁, hq₁⟩ := mem_outputConvexHull_iff.mp hp₁
    exact twoPointPMF_ne_bind_paramAVC_of_ne hx hy
      (lt_of_le_of_ne h0 (Ne.symm hne)) h1 q₀ q₁ hq₁.symm
  · subst hα; rw [paramAVC_zero]
    have hmem : ∀ z : X, PMF.pure y₀ ∈ outputConvexHull (constAVC (PMF.pure y₀) : AVC X Y S) z :=
      fun z ↦ mem_outputConvexHull_iff.mpr
        ⟨PMF.uniformFintype S, bind_const_avc_row (constAVC_apply (PMF.pure y₀) z) _⟩
    exact Set.not_disjoint_iff.mpr ⟨PMF.pure y₀, hmem x, hmem x'⟩

/-- `avcMaxCapacity (paramAVC x₀ y₀ y₁ hy α h0 h1) = 0` holds if and only if `α = 0`. -/
theorem avcMaxCapacity_paramAVC_eq_zero_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    avcMaxCapacity (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) = 0 ↔ α = 0 := by
  rw [avcMaxCapacity_eq_zero_iff, disjoint_outputConvexHull_paramAVC_iff hx hy α h0 h1]

/-- `avcAvgCapacity (paramAVC x₀ y₀ y₁ hy α h0 h1) = 0` holds if and only if `α = 0`. -/
theorem avcAvgCapacity_paramAVC_eq_zero_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    avcAvgCapacity (paramAVC x₀ y₀ y₁ hy α h0 h1 : AVC X Y S) = 0 ↔ α = 0 := by
  refine ⟨fun havg ↦ (avcMaxCapacity_paramAVC_eq_zero_iff hx hy α h0 h1).mp
      (le_antisymm ((avcMaxCapacity_le_avcAvgCapacity _).trans_eq havg) (avcMaxCapacity_nonneg _)),
    fun hα ↦ ?_⟩
  subst hα; rw [paramAVC_zero]; exact avcAvgCapacity_constAVC (PMF.pure y₀)

/-- Any `(δZ, cauchyRepReal)`-computable parameter family `f : Z → [0, 1]` induces a
`(δZ, avcRepresentation)`-computable AVC family via `paramAVC`. -/
theorem isComputableMap_paramAVC [Fintype X] [Fintype Y] [Fintype S]
    {Z : Type*} {δZ : Representation Z} (x₀ : X) (y₀ y₁ : Y) (hy : y₀ ≠ y₁)
    {f : Z → ℝ} (hf_bnds : ∀ z : Z, 0 ≤ f z ∧ f z ≤ 1)
    (hf : Computability.IsComputableMap δZ Computability.cauchyRepReal (f : Z →. ℝ)) :
    Computability.IsComputableMap δZ avcRepresentation
      (((fun z : Z ↦ (paramAVC x₀ y₀ y₁ hy (f z) (hf_bnds z).1 (hf_bnds z).2 : AVC X Y S)) :
        Z → AVC X Y S) : Z →. AVC X Y S) := by
  classical
  rw [isComputableMap_avcRepresentation_iff]
  intro x s y
  let g : Z → ℝ := fun z ↦
    ((paramAVC x₀ y₀ y₁ hy (f z) (hf_bnds z).1 (hf_bnds z).2 : AVC X Y S) x s y).toReal
  change Computability.IsComputableMap δZ Computability.cauchyRepReal (g : Z →. ℝ)
  have hconst : ∀ q : ℚ, (∀ z : Z, g z = (q : ℝ)) →
      Computability.IsComputableMap δZ Computability.cauchyRepReal (g : Z →. ℝ) :=
    fun q hq ↦ (funext hq : g = fun _ ↦ (q : ℝ)) ▸
      Computability.IsComputableMap.const δZ (Computability.isComputablePoint_cauchyRepReal_rat q)
  by_cases hx : x = x₀
  · by_cases hy0 : y = y₀
    · have h1 := Computability.IsComputableMap.const (X := Z) δZ
        (Computability.isComputablePoint_cauchyRepReal_rat 1)
      have heq : ((fun xy : ℝ × ℝ ↦ xy.1 - xy.2) ∘ fun z : Z ↦ (((1 : ℚ) : ℝ), f z)) = g :=
        funext fun z ↦ by
          dsimp only [Function.comp_def, g]
          rw [hx, hy0, paramAVC_apply_left, twoPointPMF_apply_left,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_bnds z).2), Rat.cast_one]
      exact heq ▸ Computability.isComputableMap_realSub.comp_total (h1.prodMk_total hf)
    · by_cases hy1 : y = y₁
      · exact (funext fun z ↦ by
          dsimp only [g]; rw [hx, hy1, paramAVC_apply_left, twoPointPMF_apply_right,
            ENNReal.toReal_ofReal (hf_bnds z).1] : g = f) ▸ hf
      · exact hconst 0 fun z ↦ by
          dsimp only [g]; rw [hx, paramAVC_apply_left,
            twoPointPMF_apply_of_ne hy hy0 hy1, ENNReal.toReal_zero, Rat.cast_zero]
  · by_cases hy0 : y = y₀
    · exact hconst 1 fun z ↦ by
        dsimp only [g]
        rw [hy0, paramAVC_apply_of_ne hx, PMF.pure_apply_self, ENNReal.toReal_one, Rat.cast_one]
    · exact hconst 0 fun z ↦ by
        dsimp only [g]; rw [paramAVC_apply_of_ne hx, PMF.pure_apply,
          ite_eq_right_cls hy0, ENNReal.toReal_zero, Rat.cast_zero]

end ParametricAVC

/-! ### Diagonal halting sequence of computable AVCs -/

section HaltingAVC

/-- Stagewise bounded-halting ternary real `haltingCodeReal c ∈ [0, 1 / 2]` encoding bounded
halting of program `c` on input `c`. -/
noncomputable def haltingCodeReal (c : ℕ) : ℝ :=
  Computability.haltingTernaryReal
    (fun k : ℕ ↦ (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code c) c).isSome)

/-- Interval bounds `0 ≤ haltingCodeReal c ∧ haltingCodeReal c ≤ 1 / 2`. -/
theorem haltingCodeReal_bounds (c : ℕ) : 0 ≤ haltingCodeReal c ∧ haltingCodeReal c ≤ 1 / 2 :=
  Computability.haltingTernaryReal_bounds _

/-- `haltingCodeReal c = 0` holds if and only if program `c` diverges on input `c`. -/
theorem haltingCodeReal_eq_zero_iff (c : ℕ) :
    haltingCodeReal c = 0 ↔ c ∉ Nat.Partrec.diagonalHaltingSet := by
  let P : ℕ → Prop := fun k ↦
    (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code c) c).isSome = true
  change Computability.haltingTernaryReal P = 0 ↔ c ∉ Nat.Partrec.diagonalHaltingSet
  refine ⟨fun h0 hdiag ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Nat.Partrec.mem_diagonalHaltingSet.mp hdiag)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    have hle : (@ite ℝ (P k) (Classical.propDecidable (P k)) 1 0 * ((3 : ℝ)⁻¹) ^ (k + 1)) ≤
        Computability.haltingTernaryReal P := by
      rw [Computability.haltingTernaryReal_def]
      exact le_hasSum (Computability.summable_haltingTernaryReal P).hasSum k
        fun _ _ ↦ by split_ifs <;> positivity
    rw [ite_eq_left_cls (Option.isSome_iff_exists.mpr ⟨y, hk⟩), one_mul] at hle
    linarith [hle.trans_eq h0, pow_pos (by positivity : (0 : ℝ) < (3 : ℝ)⁻¹) (k + 1)]
  · rw [show P = fun _ ↦ False from funext fun k ↦ propext ⟨fun hPk ↦ ?_, False.elim⟩,
      Computability.haltingTernaryReal_false]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hPk
    exact hnot (Nat.Partrec.mem_diagonalHaltingSet.mpr
      (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨k, hy⟩⟩))

private def stageHaltingTerm (c k : ℕ) : ℚ :=
  bif (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code c) c).isSome then
    (3⁻¹ : ℚ) ^ (k + 1)
  else 0

private lemma computable₂_stageHaltingTerm : Computable₂ stageHaltingTerm := by
  have hevaln : Primrec fun p : ℕ × ℕ ↦
      (Nat.Partrec.Code.evaln p.2 (Denumerable.ofNat Nat.Partrec.Code p.1) p.1).isSome :=
    Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
      (Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair Primrec.fst
  exact (Computable.cond hevaln.to_comp
    (Computability.computable_rat_pow.comp (Computable.const (3⁻¹ : ℚ))
      (Computable.succ.comp Computable.snd)) (Computable.const 0)).to₂

private def stageHaltingPartialSum (c : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => stageHaltingPartialSum c n + stageHaltingTerm c n

private lemma computable₂_stageHaltingPartialSum : Computable₂ stageHaltingPartialSum := by
  have hstep : Computable fun p : (ℕ × ℕ) × (ℕ × ℚ) ↦ p.2.2 + stageHaltingTerm p.1.1 p.2.1 :=
    Computability.computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable₂_stageHaltingTerm.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  refine ((Computable.nat_rec (α := ℕ × ℕ) Computable.snd (Computable.const 0) hstep.to₂).of_eq
    (g := fun p : ℕ × ℕ ↦ stageHaltingPartialSum p.1 p.2) fun ⟨c, n⟩ ↦ ?_).to₂
  induction n with | zero => rfl | succ n ih => dsimp only [stageHaltingPartialSum] at ih ⊢; rw [ih]

private lemma haltingCodeReal_sub_partialSum_le (c m : ℕ) :
    |haltingCodeReal c - (stageHaltingPartialSum c (m + 2) : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  let P : ℕ → Prop := fun k ↦
    (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code c) c).isSome = true
  let t : ℕ → ℝ := fun k ↦
    @ite ℝ (P k) (Classical.propDecidable (P k)) 1 0 * ((3 : ℝ)⁻¹) ^ (k + 1)
  have ht_sum : Summable t := Computability.summable_haltingTernaryReal P
  have hsum : ∀ n, stageHaltingPartialSum c n = ∑ k ∈ Finset.range n, stageHaltingTerm c k :=
    fun n ↦ Nat.rec (by simp [stageHaltingPartialSum])
      (fun k ih ↦ by simp [stageHaltingPartialSum, Finset.sum_range_succ, ih]) n
  have hpart : (stageHaltingPartialSum c (m + 2) : ℝ) = ∑ k ∈ Finset.range (m + 2), t k := by
    rw [hsum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [stageHaltingTerm, t]
    cases h : (Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code c) c).isSome <;>
      simp [P, h]
  have hdiff : haltingCodeReal c - (stageHaltingPartialSum c (m + 2) : ℝ) =
      ∑' j : ℕ, t (j + (m + 2)) := by
    change Computability.haltingTernaryReal P - (stageHaltingPartialSum c (m + 2) : ℝ) = _
    rw [Computability.haltingTernaryReal_def, hpart, ← ht_sum.sum_add_tsum_nat_add (m + 2)]; ring
  have htail_sum : Summable fun j : ℕ ↦ t (j + (m + 2)) :=
    (summable_nat_add_iff (m + 2)).mpr ht_sum
  have hdom : HasSum (fun j : ℕ ↦ ((3 : ℝ)⁻¹) ^ (m + 2) * ((3 : ℝ)⁻¹) ^ (j + 1))
      (((3 : ℝ)⁻¹) ^ (m + 2) * ((1 : ℝ) / 2)) := by
    have hg := (hasSum_geometric_of_lt_one (r := (3 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_left
      (3 : ℝ)⁻¹
    rw [show (fun j : ℕ ↦ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ j) = fun j : ℕ ↦ ((3 : ℝ)⁻¹) ^ (j + 1) from
        funext fun _ ↦ (pow_succ' _ _).symm,
      show (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹)⁻¹ = (1 : ℝ) / 2 by norm_num] at hg
    exact hg.mul_left (((3 : ℝ)⁻¹) ^ (m + 2))
  have htail_le : ∑' j : ℕ, t (j + (m + 2)) ≤ ((3 : ℝ)⁻¹) ^ (m + 2) := by
    refine ((htail_sum.tsum_le_tsum (fun j ↦ ?_) hdom.summable).trans_eq hdom.tsum_eq).trans ?_
    · rw [show ((3 : ℝ)⁻¹) ^ (m + 2) * ((3 : ℝ)⁻¹) ^ (j + 1) =
        ((3 : ℝ)⁻¹) ^ (j + (m + 2) + 1) by rw [← pow_add]; congr 1; omega]
      dsimp only [t]; split_ifs <;> simp
    · nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ)⁻¹) (m + 2)]
  rw [hdiff, abs_of_nonneg (htail_sum.hasSum.nonneg fun _ ↦
    by dsimp only [t]; split_ifs <;> positivity), zpow_neg, zpow_natCast, ← inv_pow]
  exact htail_le.trans ((pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)).trans
    (pow_le_pow_left₀ (by positivity) (by norm_num) m))

/-- `haltingCodeReal : ℕ → ℝ` is `(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableMap_haltingCodeReal :
    Computability.IsComputableMap Representation.natRep Computability.cauchyRepReal
      (haltingCodeReal : ℕ →. ℝ) := by
  have haRat : Computable₂ (fun c m : ℕ ↦ stageHaltingPartialSum c (m + 2)) :=
    (computable₂_stageHaltingPartialSum.comp Computable.fst
      (Computable.succ.comp (Computable.succ.comp Computable.snd))).to₂
  exact Computability.isComputableMap_nat_cauchyRepReal_of_abs_sub_le
    (Computability.isComputableMap_nat_prod_cauchyRepReal_iff.mpr
      ⟨fun c m _ ↦ stageHaltingPartialSum c (m + 2),
        haRat.comp Computable.fst (Computable.fst.comp Computable.snd),
        fun c m _ ↦ by dsimp only; rw [sub_self, abs_zero]; exact zpow_nonneg (by norm_num) _⟩)
    haltingCodeReal_sub_partialSum_le

/-- Computable sequence of AVCs `c ↦ paramAVC x₀ y₀ y₁ hy (haltingCodeReal c)` encoding the
diagonal halting problem `Nat.Partrec.diagonalHaltingSet`. -/
noncomputable def haltingAVC [Fintype Y] (x₀ : X) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (c : ℕ) :
    AVC X Y S :=
  paramAVC x₀ y₀ y₁ hy (haltingCodeReal c) (haltingCodeReal_bounds c).1
    ((haltingCodeReal_bounds c).2.trans (by norm_num))

@[simp, grind =]
theorem haltingAVC_apply_left [Fintype Y] (x₀ : X) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (c : ℕ) (s : S) :
    (haltingAVC x₀ hy c : AVC X Y S) x₀ s =
      twoPointPMF y₀ y₁ hy (haltingCodeReal c) (haltingCodeReal_bounds c).1
        ((haltingCodeReal_bounds c).2.trans (by norm_num)) :=
  paramAVC_apply_left x₀ y₀ y₁ hy _ _ _ s

/-- `haltingAVC x₀ hy c` is symmetrizable iff `c ∉ Nat.Partrec.diagonalHaltingSet`. -/
theorem isSymmetrizable_haltingAVC_iff [Fintype Y] [Fintype S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (c : ℕ) :
    IsSymmetrizable (haltingAVC x₀ hy c : AVC X Y S) ↔ c ∉ Nat.Partrec.diagonalHaltingSet := by
  rw [haltingAVC, isSymmetrizable_paramAVC_iff hx hy, haltingCodeReal_eq_zero_iff]

/-- `avcMaxCapacity (haltingAVC x₀ hy c) = 0` iff `c ∉ Nat.Partrec.diagonalHaltingSet`. -/
theorem avcMaxCapacity_haltingAVC_eq_zero_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (c : ℕ) :
    avcMaxCapacity (haltingAVC x₀ hy c : AVC X Y S) = 0 ↔ c ∉ Nat.Partrec.diagonalHaltingSet := by
  rw [haltingAVC, avcMaxCapacity_paramAVC_eq_zero_iff hx hy, haltingCodeReal_eq_zero_iff]

/-- `avcAvgCapacity (haltingAVC x₀ hy c) = 0` iff `c ∉ Nat.Partrec.diagonalHaltingSet`. -/
theorem avcAvgCapacity_haltingAVC_eq_zero_iff [Finite X] [Fintype Y] [Finite S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) (c : ℕ) :
    avcAvgCapacity (haltingAVC x₀ hy c : AVC X Y S) = 0 ↔ c ∉ Nat.Partrec.diagonalHaltingSet := by
  rw [haltingAVC, avcAvgCapacity_paramAVC_eq_zero_iff hx hy, haltingCodeReal_eq_zero_iff]

/-- `(Representation.natRep, avcRepresentation)`-computability of `haltingAVC x₀ hy`. -/
theorem isComputableMap_haltingAVC [Fintype X] [Fintype Y] [Fintype S]
    (x₀ : X) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    Computability.IsComputableMap Representation.natRep avcRepresentation
      ((haltingAVC x₀ hy : ℕ → AVC X Y S) : ℕ →. AVC X Y S) :=
  isComputableMap_paramAVC x₀ y₀ y₁ hy
    (fun c ↦ ⟨(haltingCodeReal_bounds c).1, (haltingCodeReal_bounds c).2.trans (by norm_num)⟩)
    isComputableMap_haltingCodeReal

end HaltingAVC

/-! ### Undecidability of DoS attack detection (Turing, Banach–Mazur, and Type-2) -/

section Undecidability

private lemma not_computablePred_compl_diagonalHaltingSet :
    ¬ ComputablePred (fun c : ℕ ↦ c ∉ Nat.Partrec.diagonalHaltingSet) := by
  intro hnot
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hnot
  refine Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    (ComputablePred.computable_iff.mpr ⟨fun c ↦ !f c, Primrec.not.to_comp.comp hf, ?_⟩)
  funext c; have hc := congr_fun hfeq c; dsimp only
  cases hfc : f c
  · simp only [Bool.not_false, eq_iff_iff, iff_true]; by_contra hmem
    exact Bool.false_ne_true ((hfc ▸ hc).mp hmem)
  · simp only [Bool.not_true, Bool.false_eq_true, eq_iff_iff, iff_false]; exact (hfc ▸ hc).mpr rfl

/-- Discrete halting reduction for `IsSymmetrizable (haltingAVC x₀ hy c)`. -/
theorem not_computablePred_isSymmetrizable_haltingAVC [Fintype Y] [Fintype S] [Nonempty S]
    {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    ¬ ComputablePred (fun c : ℕ ↦ IsSymmetrizable (haltingAVC x₀ hy c : AVC X Y S)) :=
  fun hcomp ↦ not_computablePred_compl_diagonalHaltingSet
    (hcomp.of_eq fun c ↦ isSymmetrizable_haltingAVC_iff hx hy c)

/-- Discrete halting reduction for `avcMaxCapacity (haltingAVC x₀ hy c) = 0`. -/
theorem not_computablePred_avcMaxCapacity_eq_zero_haltingAVC [Finite X] [Fintype Y] [Finite S]
    [Nonempty S] {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    ¬ ComputablePred (fun c : ℕ ↦ avcMaxCapacity (haltingAVC x₀ hy c : AVC X Y S) = 0) :=
  fun hcomp ↦ not_computablePred_compl_diagonalHaltingSet
    (hcomp.of_eq fun c ↦ avcMaxCapacity_haltingAVC_eq_zero_iff hx hy c)

/-- Discrete halting reduction for `avcAvgCapacity (haltingAVC x₀ hy c) = 0`. -/
theorem not_computablePred_avcAvgCapacity_eq_zero_haltingAVC [Finite X] [Fintype Y] [Finite S]
    [Nonempty S] {x₀ x₁ : X} (hx : x₀ ≠ x₁) {y₀ y₁ : Y} (hy : y₀ ≠ y₁) :
    ¬ ComputablePred (fun c : ℕ ↦ avcAvgCapacity (haltingAVC x₀ hy c : AVC X Y S) = 0) :=
  fun hcomp ↦ not_computablePred_compl_diagonalHaltingSet
    (hcomp.of_eq fun c ↦ avcAvgCapacity_haltingAVC_eq_zero_iff hx hy c)

private lemma not_isBanachMazurComputable_of_haltingAVC
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y]
    {P : AVC X Y S → Prop}
    (hred : ∀ {x₀ x₁ : X} {y₀ y₁ : Y}, x₀ ≠ x₁ → ∀ hy : y₀ ≠ y₁,
      ¬ ComputablePred (fun c : ℕ ↦ P (haltingAVC x₀ hy c : AVC X Y S))) :
    ¬ ∃ f : AVC X Y S → Bool,
      Computability.IsBanachMazurComputable avcRepresentation Representation.boolRep
        (f : AVC X Y S →. Bool) ∧ ∀ W : AVC X Y S, f W = true ↔ P W := by
  rintro ⟨f, hbm, hf⟩
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_ne X
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  obtain ⟨ψ, hψ, hmem⟩ := Computability.isComputableMap_natRep_iff.mp
    (Computability.isBanachMazurComputable_lift_iff.mp hbm
      (isComputableMap_haltingAVC x₀ hy (S := S)))
  exact hred hx hy ((ComputablePred.computable_iff.mpr ⟨fun c ↦ decide (ψ c 0 = 0),
    Primrec.eq.decide.to_comp.comp (hψ.comp Computable.id (Computable.const 0))
      (Computable.const 0), rfl⟩).of_eq fun c ↦ by
    dsimp only; rw [Representation.isName_boolRep_iff.mp (hmem c), hf])

/-- Banach–Mazur sequential non-computability of `IsSymmetrizable W`. -/
theorem not_isBanachMazurComputable_isSymmetrizable
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsBanachMazurComputable avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ IsSymmetrizable W :=
  not_isBanachMazurComputable_of_haltingAVC fun hx hy ↦
    not_computablePred_isSymmetrizable_haltingAVC hx hy

/-- Banach–Mazur sequential non-computability of `avcMaxCapacity W = 0`. -/
theorem not_isBanachMazurComputable_avcMaxCapacity_eq_zero
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsBanachMazurComputable avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ avcMaxCapacity W = 0 :=
  not_isBanachMazurComputable_of_haltingAVC fun hx hy ↦
    not_computablePred_avcMaxCapacity_eq_zero_haltingAVC hx hy

/-- Banach–Mazur sequential non-computability of `avcAvgCapacity W = 0`. -/
theorem not_isBanachMazurComputable_avcAvgCapacity_eq_zero
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsBanachMazurComputable avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ avcAvgCapacity W = 0 :=
  not_isBanachMazurComputable_of_haltingAVC fun hx hy ↦
    not_computablePred_avcAvgCapacity_eq_zero_haltingAVC hx hy

/-- Type-2 Borel–Turing non-computability of `IsSymmetrizable W`. -/
theorem not_isComputableMap_isSymmetrizable
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsComputableMap avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ IsSymmetrizable W :=
  fun ⟨f, hc, hf⟩ ↦ not_isBanachMazurComputable_isSymmetrizable ⟨f, hc.isBanachMazurComputable, hf⟩

/-- Type-2 Borel–Turing non-computability of `avcMaxCapacity W = 0`. -/
theorem not_isComputableMap_avcMaxCapacity_eq_zero
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsComputableMap avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ avcMaxCapacity W = 0 :=
  fun ⟨f, hc, hf⟩ ↦
    not_isBanachMazurComputable_avcMaxCapacity_eq_zero ⟨f, hc.isBanachMazurComputable, hf⟩

/-- Type-2 Borel–Turing non-computability of `avcAvgCapacity W = 0`. -/
theorem not_isComputableMap_avcAvgCapacity_eq_zero
    [Fintype X] [Fintype Y] [Fintype S] [Nontrivial X] [Nontrivial Y] [Nonempty S] :
    ¬ ∃ f : AVC X Y S → Bool, Computability.IsComputableMap avcRepresentation
      Representation.boolRep (f : AVC X Y S →. Bool) ∧ ∀ W, f W = true ↔ avcAvgCapacity W = 0 :=
  fun ⟨f, hc, hf⟩ ↦
    not_isBanachMazurComputable_avcAvgCapacity_eq_zero ⟨f, hc.isBanachMazurComputable, hf⟩

/-- Binary alphabet witness: symmetrizability on `AVC Bool Bool Bool` is not Type-2 computable. -/
theorem not_isComputableMap_isSymmetrizable_bool :
    ¬ ∃ f : AVC Bool Bool Bool → Bool,
      Computability.IsComputableMap avcRepresentation Representation.boolRep
        (f : AVC Bool Bool Bool →. Bool) ∧ ∀ W, f W = true ↔ IsSymmetrizable W :=
  not_isComputableMap_isSymmetrizable

/-- Binary alphabet witness: vanishing maximum-error capacity on `AVC Bool Bool Bool` is not
Type-2 computable. -/
theorem not_isComputableMap_avcMaxCapacity_eq_zero_bool :
    ¬ ∃ f : AVC Bool Bool Bool → Bool,
      Computability.IsComputableMap avcRepresentation Representation.boolRep
        (f : AVC Bool Bool Bool →. Bool) ∧ ∀ W, f W = true ↔ avcMaxCapacity W = 0 :=
  not_isComputableMap_avcMaxCapacity_eq_zero

/-- Joint intended-domain non-vacuity witness for `haltingAVC` on `Bool`. -/
theorem exists_haltingAVC_zero_and_pos :
    ∃ c₀ c₁ : ℕ,
      IsSymmetrizable (haltingAVC false (by decide : false ≠ true) c₀ : AVC Bool Bool Bool) ∧
      avcMaxCapacity (haltingAVC false (by decide : false ≠ true) c₀ : AVC Bool Bool Bool) = 0 ∧
      avcAvgCapacity (haltingAVC false (by decide : false ≠ true) c₀ : AVC Bool Bool Bool) = 0 ∧
      ¬ IsSymmetrizable (haltingAVC false (by decide : false ≠ true) c₁ : AVC Bool Bool Bool) ∧
      0 < avcMaxCapacity (haltingAVC false (by decide : false ≠ true) c₁ : AVC Bool Bool Bool) ∧
      0 < avcAvgCapacity (haltingAVC false (by decide : false ≠ true) c₁ : AVC Bool Bool Bool) := by
  have hne : (false : Bool) ≠ true := by decide
  obtain ⟨c₁, hc₁⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_pos
  obtain ⟨c₀, hc₀⟩ := Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.exists_neg
  exact ⟨c₀, c₁, (isSymmetrizable_haltingAVC_iff hne hne c₀).mpr hc₀,
    (avcMaxCapacity_haltingAVC_eq_zero_iff hne hne c₀).mpr hc₀,
    (avcAvgCapacity_haltingAVC_eq_zero_iff hne hne c₀).mpr hc₀,
    fun h ↦ ((isSymmetrizable_haltingAVC_iff hne hne c₁).mp h) hc₁,
    lt_of_le_of_ne (avcMaxCapacity_nonneg _)
      (Ne.symm fun h ↦ ((avcMaxCapacity_haltingAVC_eq_zero_iff hne hne c₁).mp h) hc₁),
    lt_of_le_of_ne (avcAvgCapacity_nonneg _)
      (Ne.symm fun h ↦ ((avcAvgCapacity_haltingAVC_eq_zero_iff hne hne c₁).mp h) hc₁)⟩

end Undecidability

end PaperLib.InformationTheory
