module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Arc-Length Parametrized Lipschitz Curves, Cyclic Shifts, Length Measures, and Unit Subcurves

This module formalizes parametrized Lipschitz curves, equivalence modulo increasing
reparametrization, the canonical space `PaperLib.MeasureTheory.ArcLengthCurve E` ($\Theta(E)$) of
arc-length parametrized Lipschitz curves in a pseudometric space $E$, uniqueness of arc-length
representatives, subinterval restrictions, orientation reversal, compatible concatenation, closed
loops and cyclic basepoint shifts, pushforward length measures, and unit-length subcurve
extraction.

## Main definitions

- `PaperLib.MeasureTheory.curveLengthOn`, `PaperLib.MeasureTheory.ParamLipschitzCurve`,
  `PaperLib.MeasureTheory.IncreasingReparam`, `PaperLib.MeasureTheory.IncreasingReparamEquiv`.
- `PaperLib.MeasureTheory.ArcLengthCurve`, `PaperLib.MeasureTheory.ArcLengthCurve.startPt`,
  `PaperLib.MeasureTheory.ArcLengthCurve.endPt`, `PaperLib.MeasureTheory.ArcLengthCurve.const`,
  `PaperLib.MeasureTheory.ArcLengthCurve.restrictSubinterval`,
  `PaperLib.MeasureTheory.ArcLengthCurve.reverse`, `PaperLib.MeasureTheory.ArcLengthCurve.append`,
  `PaperLib.MeasureTheory.ArcLengthCurve.CompatibleCurveList`,
  `PaperLib.MeasureTheory.ArcLengthCurve.concatCurveList`.
- `PaperLib.MeasureTheory.ArcLengthCurve.IsClosed`,
  `PaperLib.MeasureTheory.ArcLengthCurve.cyclicShift`,
  `PaperLib.MeasureTheory.ArcLengthCurve.lengthMeasure`,
  `PaperLib.MeasureTheory.ArcLengthCurve.unitSubcurve`.

## Main results

- `PaperLib.MeasureTheory.curveLengthOn_comp_eq_of_increasingReparam`: curve length is invariant
  under increasing reparametrization.
- `PaperLib.MeasureTheory.ArcLengthCurve.increasingReparam_eq_id`,
  `PaperLib.MeasureTheory.ArcLengthCurve.eq_of_increasingReparamEquiv`,
  `PaperLib.MeasureTheory.ArcLengthCurve.increasingReparamEquiv_iff`: uniqueness of arc-length
  representatives modulo increasing reparametrization.
- `PaperLib.MeasureTheory.ArcLengthCurve.restrictSubinterval_append_restrictSubinterval`,
  `PaperLib.MeasureTheory.ArcLengthCurve.restrictSubinterval_restrictSubinterval`,
  `PaperLib.MeasureTheory.ArcLengthCurve.reverse_restrictSubinterval`: subinterval restriction,
  concatenation, and reversal algebra.
- `PaperLib.MeasureTheory.ArcLengthCurve.lengthMeasure_reverse`,
  `PaperLib.MeasureTheory.ArcLengthCurve.lengthMeasure_append`,
  `PaperLib.MeasureTheory.ArcLengthCurve.lengthMeasure_concatCurveList`,
  `PaperLib.MeasureTheory.ArcLengthCurve.cyclicShift_lengthMeasure`,
  `PaperLib.MeasureTheory.ArcLengthCurve.cyclicShift_image_Icc`: length-measure additivity and
  invariance under reversal and cyclic shifts.

## References

- L. Ambrosio and B. Kirchheim, *Currents in metric spaces*, Acta Math. 185 (2000), 1–80.
  DOI: `10.1007/bf02392711`.
- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. 263 (2012), 3358–3390. DOI: `10.1016/j.jfa.2012.08.009`.
- E. Paolini and E. Stepanov, *Structure of metric cycles and normal one-dimensional currents*,
  J. Funct. Anal. 264 (2013), 1269–1295. DOI: `10.1016/j.jfa.2012.12.007`.
-/

namespace PaperLib.MeasureTheory

public section

open _root_.MeasureTheory Set
open scoped ENNReal NNReal

section ParamLipschitzCurves
variable {E : Type*} [PseudoMetricSpace E]

private lemma boundedVariationOn_of_lipschitzOnWith {K : ℝ≥0} {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith K f (Icc a b)) : BoundedVariationOn f (Icc a b) := by
  simpa [inter_self] using hf.locallyBoundedVariationOn a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

private lemma bvo_Icc_of_lip {K : ℝ≥0} {f : ℝ → E} (hf : LipschitzWith K f) (a b : ℝ) :
    BoundedVariationOn f (Icc a b) := by
  simpa [univ_inter] using hf.locallyBoundedVariationOn univ a b (mem_univ a) (mem_univ b)

private lemma eVariationOn_Icc_add (f : ℝ → E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)

private lemma abs_clamp_sub_le (L s t : ℝ) :
    |max 0 (min s L) - max 0 (min t L)| ≤ |s - t| := by
  refine (abs_max_sub_max_le_max 0 (min s L) 0 (min t L)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (abs_min_sub_min_le_max s L t L).trans
    (by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)])

/-- Variation length $\ell(\gamma|_{[a, b]}) :=
(\mathrm{eVariationOn}\;\gamma\;[a, b]).\mathrm{toReal}$. -/
@[expose] noncomputable def curveLengthOn (γ : ℝ → E) (a b : ℝ) : ℝ :=
  (eVariationOn γ (Icc a b)).toReal

lemma curveLengthOn_def (γ : ℝ → E) (a b : ℝ) :
    curveLengthOn γ a b = (eVariationOn γ (Icc a b)).toReal := rfl

lemma curveLengthOn_nonneg (γ : ℝ → E) (a b : ℝ) : 0 ≤ curveLengthOn γ a b := ENNReal.toReal_nonneg

variable (E) in
/-- A parametrized Lipschitz curve $\gamma : [a, b] \to E$ on a non-empty closed interval. -/
structure ParamLipschitzCurve where
  /-- Left endpoint of the parameter interval. -/
  a : ℝ
  /-- Right endpoint of the parameter interval. -/
  b : ℝ
  /-- Non-emptiness of the interval ($a \le b$). -/
  hab : a ≤ b
  /-- The underlying map $\mathbb{R} \to E$. -/
  toFun : ℝ → E
  /-- Proof that the curve is Lipschitz on $[a, b]$. -/
  lipschitzOn : ∃ K : ℝ≥0, LipschitzOnWith K toFun (Icc a b)

namespace ParamLipschitzCurve

/-- Coercion of a `ParamLipschitzCurve` to its underlying function $\mathbb{R} \to E$. -/
instance instCoeFun : CoeFun (ParamLipschitzCurve E) (fun _ ↦ ℝ → E) := ⟨ParamLipschitzCurve.toFun⟩

lemma boundedVariationOn (γ : ParamLipschitzCurve E) : BoundedVariationOn γ.toFun (Icc γ.a γ.b) :=
  let ⟨_, hK⟩ := γ.lipschitzOn; boundedVariationOn_of_lipschitzOnWith γ.hab hK

lemma eVariationOn_lt_top (γ : ParamLipschitzCurve E) : eVariationOn γ.toFun (Icc γ.a γ.b) < ⊤ :=
  lt_top_iff_ne_top.mpr γ.boundedVariationOn

/-- The total length $\ell(\gamma)$ of a parametrized Lipschitz curve on $[a, b]$. -/
@[expose] noncomputable def length (γ : ParamLipschitzCurve E) : ℝ :=
  curveLengthOn γ.toFun γ.a γ.b

lemma length_def (γ : ParamLipschitzCurve E) : γ.length = curveLengthOn γ.toFun γ.a γ.b := rfl

lemma length_nonneg (γ : ParamLipschitzCurve E) : 0 ≤ γ.length := curveLengthOn_nonneg _ _ _

end ParamLipschitzCurve

/-- An increasing reparametrization from $[a_1, b_1]$ onto $[a_2, b_2]$. -/
structure IncreasingReparam (a₁ b₁ a₂ b₂ : ℝ) where
  /-- The reparametrization map $\phi : \mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Monotonicity on $[a_1, b_1]$. -/
  monotoneOn : MonotoneOn toFun (Icc a₁ b₁)
  /-- Surjective image property $\phi([a_1, b_1]) = [a_2, b_2]$. -/
  image_Icc : toFun '' Icc a₁ b₁ = Icc a₂ b₂

/-- The identity increasing reparametrization of $[a, b]$ onto itself. -/
@[expose] def IncreasingReparam.id (a b : ℝ) : IncreasingReparam a b a b :=
  ⟨_root_.id, monotoneOn_id, image_id _⟩

@[simp] lemma IncreasingReparam.id_toFun (a b : ℝ) :
    (IncreasingReparam.id a b).toFun = _root_.id := rfl

lemma IncreasingReparam.image_Icc_zero {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁)
    (φ : IncreasingReparam 0 L₁ 0 L₂) {t : ℝ} (ht : t ∈ Icc 0 L₁) :
    φ.toFun '' Icc 0 t = Icc 0 (φ.toFun t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 L₁ := ⟨le_rfl, hL₁⟩
  have hφ0_mem : φ.toFun 0 ∈ Icc 0 L₂ := φ.image_Icc ▸ ⟨0, h0, rfl⟩
  have hφt_mem : φ.toFun t ∈ Icc 0 L₂ := φ.image_Icc ▸ ⟨t, ht, rfl⟩
  have hφ0 : φ.toFun 0 = 0 := by
    obtain ⟨s, hs, hs0⟩ : (0 : ℝ) ∈ φ.toFun '' Icc 0 L₁ :=
      φ.image_Icc.symm ▸ ⟨le_rfl, hφ0_mem.1.trans hφ0_mem.2⟩
    exact le_antisymm (by linarith [φ.monotoneOn h0 hs hs.1]) hφ0_mem.1
  ext y; simp only [mem_image, mem_Icc]
  refine ⟨fun ⟨s, ⟨hs0, hst⟩, hsy⟩ ↦ ?_, fun ⟨hy0, hyt⟩ ↦ ?_⟩
  · have hs : s ∈ Icc 0 L₁ := ⟨hs0, hst.trans ht.2⟩
    exact ⟨by linarith [φ.monotoneOn h0 hs hs0], hsy ▸ φ.monotoneOn hs ht hst⟩
  · obtain ⟨s, hs, rfl⟩ : y ∈ φ.toFun '' Icc 0 L₁ :=
      φ.image_Icc.symm ▸ ⟨hy0, hyt.trans hφt_mem.2⟩
    exact (le_total s t).elim (fun h ↦ ⟨s, ⟨hs.1, h⟩, rfl⟩)
      (fun h ↦ ⟨t, ⟨ht.1, le_rfl⟩, le_antisymm (φ.monotoneOn ht hs h) hyt⟩)

/-- Equivalence of parametrized Lipschitz curves modulo increasing reparametrization. -/
@[expose] def IncreasingReparamEquiv (γ₁ γ₂ : ParamLipschitzCurve E) : Prop :=
  ∃ φ : IncreasingReparam γ₁.a γ₁.b γ₂.a γ₂.b,
    ∀ t ∈ Icc γ₁.a γ₁.b, γ₁.toFun t = γ₂.toFun (φ.toFun t)

lemma increasingReparamEquiv_iff {γ₁ γ₂ : ParamLipschitzCurve E} :
    IncreasingReparamEquiv γ₁ γ₂ ↔
      ∃ φ : IncreasingReparam γ₁.a γ₁.b γ₂.a γ₂.b,
        ∀ t ∈ Icc γ₁.a γ₁.b, γ₁.toFun t = γ₂.toFun (φ.toFun t) := Iff.rfl

lemma IncreasingReparamEquiv.refl (γ : ParamLipschitzCurve E) : IncreasingReparamEquiv γ γ :=
  ⟨IncreasingReparam.id γ.a γ.b, fun _ _ ↦ rfl⟩

/-- Curve length is invariant under increasing reparametrization. -/
theorem curveLengthOn_comp_eq_of_increasingReparam {γ₁ γ₂ : ParamLipschitzCurve E}
    (h : IncreasingReparamEquiv γ₁ γ₂) : γ₁.length = γ₂.length := by
  rcases h with ⟨φ, hφ⟩
  simp only [ParamLipschitzCurve.length, curveLengthOn]
  rw [eVariationOn.eq_of_eqOn (f' := γ₂.toFun ∘ φ.toFun) (fun t ht ↦ hφ t ht),
    eVariationOn.comp_eq_of_monotoneOn γ₂.toFun _ φ.monotoneOn, φ.image_Icc]

lemma ParamLipschitzCurve.exists_increasingReparamEquiv_ne :
    ∃ γ₁ : ParamLipschitzCurve ℝ, ∃ γ₂ ≠ γ₁, IncreasingReparamEquiv γ₁ γ₂ := by
  let γ₁ : ParamLipschitzCurve ℝ := ⟨0, 1, zero_le_one, id, ⟨1, LipschitzWith.id.lipschitzOnWith⟩⟩
  let γ₂ : ParamLipschitzCurve ℝ := ⟨1, 2, by norm_num, fun t ↦ t - 1,
    ⟨1, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [Real.dist_eq]⟩⟩
  refine ⟨γ₁, γ₂, fun h ↦ by simpa [γ₁, γ₂] using congrArg ParamLipschitzCurve.a h,
    ⟨⟨(· + 1), fun _ _ _ _ hst ↦ by linarith, ?_⟩, fun t _ ↦ by simp [γ₁, γ₂]⟩⟩
  change (· + (1 : ℝ)) '' Icc (0 : ℝ) 1 = Icc 1 2; rw [image_add_const_Icc]; norm_num

lemma ParamLipschitzCurve.exists_not_increasingReparamEquiv :
    ∃ γ₁ γ₂ : ParamLipschitzCurve ℝ, ¬ IncreasingReparamEquiv γ₁ γ₂ := by
  let γ₁ : ParamLipschitzCurve ℝ :=
    ⟨0, 0, le_rfl, fun _ ↦ 0, ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩⟩
  let γ₂ : ParamLipschitzCurve ℝ :=
    ⟨0, 0, le_rfl, fun _ ↦ 1, ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩⟩
  exact ⟨γ₁, γ₂, fun ⟨_, hφ⟩ ↦ by simpa [γ₁, γ₂] using hφ 0 ⟨le_rfl, le_rfl⟩⟩

end ParamLipschitzCurves

section ArcLengthCurves

/-- An arc-length parametrized Lipschitz curve in $E$, representing an element of $\Theta(E)$.
The map $\mathbb{R} \to E$ is clamped outside $[0, \ell(\gamma)]$ and satisfies
$\ell(\gamma|_{[0, t]}) = t$ for all $t \in [0, \ell(\gamma)]$. -/
structure ArcLengthCurve (E : Type*) [PseudoMetricSpace E] where
  /-- The arc length $\ell(\gamma)$ of the curve. -/
  length : ℝ
  /-- Non-negativity of the arc length. -/
  length_nonneg : 0 ≤ length
  /-- The underlying map $\mathbb{R} \to E$. -/
  toFun : ℝ → E
  /-- Clamping below $0$: $\gamma(t) = \gamma(0)$ for $t \le 0$. -/
  toFun_of_le_zero : ∀ t ≤ 0, toFun t = toFun 0
  /-- Clamping above $\ell(\gamma)$: $\gamma(t) = \gamma(\ell(\gamma))$ for $t \ge \ell(\gamma)$. -/
  toFun_of_length_le : ∀ t ≥ length, toFun t = toFun length
  /-- Bounded variation on $[0, \ell(\gamma)]$. -/
  bvo : BoundedVariationOn toFun (Icc 0 length)
  /-- Arc-length parametrization: $\ell(\gamma|_{[0, t]}) = t$ for all $t \in [0, \ell(\gamma)]$. -/
  arcLength_Icc : ∀ t ∈ Icc 0 length, (eVariationOn toFun (Icc 0 t)).toReal = t

namespace ArcLengthCurve
variable {E : Type*} [PseudoMetricSpace E]

/-- Coercion of an `ArcLengthCurve` to its underlying function $\mathbb{R} \to E$. -/
instance instCoeFun : CoeFun (ArcLengthCurve E) (fun _ ↦ ℝ → E) := ⟨ArcLengthCurve.toFun⟩

@[ext] lemma ext {γ₁ γ₂ : ArcLengthCurve E} (hlen : γ₁.length = γ₂.length)
    (hfun : ∀ t, γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; simp only [mk.injEq]; exact ⟨hlen, funext hfun⟩

/-- The starting point $\gamma(0)$ of an arc-length curve. -/
@[expose] def startPt (γ : ArcLengthCurve E) : E := γ 0

/-- The ending point $\gamma(\ell(\gamma))$ of an arc-length curve. -/
@[expose] def endPt (γ : ArcLengthCurve E) : E := γ γ.length

lemma startPt_def (γ : ArcLengthCurve E) : γ.startPt = γ 0 := rfl

lemma endPt_def (γ : ArcLengthCurve E) : γ.endPt = γ γ.length := rfl

lemma apply_of_le_zero (γ : ArcLengthCurve E) {t : ℝ} (ht : t ≤ 0) : γ t = γ 0 :=
  γ.toFun_of_le_zero t ht

lemma apply_of_length_le (γ : ArcLengthCurve E) {t : ℝ} (ht : γ.length ≤ t) :
    γ t = γ γ.length := γ.toFun_of_length_le t ht

lemma eVariationOn_Icc_zero (γ : ArcLengthCurve E) {t : ℝ} (ht : t ∈ Icc 0 γ.length) :
    eVariationOn γ (Icc 0 t) = ENNReal.ofReal t := by
  rw [← ENNReal.ofReal_toReal (γ.bvo.mono (Icc_subset_Icc_right ht.2)), γ.arcLength_Icc t ht]

lemma eVariationOn_Icc (γ : ArcLengthCurve E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ γ.length) : eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s) := by
  have hadd := eVariationOn_Icc_add γ hs hst
  rw [γ.eVariationOn_Icc_zero ⟨hs, hst.trans ht⟩, γ.eVariationOn_Icc_zero ⟨hs.trans hst, ht⟩,
    show ENNReal.ofReal t = ENNReal.ofReal s + ENNReal.ofReal (t - s) by
      rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hst), add_sub_cancel]] at hadd
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hadd

lemma eVariationOn_Icc_toReal (γ : ArcLengthCurve E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ γ.length) : (eVariationOn γ (Icc s t)).toReal = t - s := by
  rw [γ.eVariationOn_Icc hs hst ht, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

lemma dist_le_sub (γ : ArcLengthCurve E) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ γ.length) : dist (γ s) (γ t) ≤ t - s := by
  have hed : edist (γ s) (γ t) ≤ eVariationOn γ (Icc s t) :=
    eVariationOn.edist_le γ ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  rw [γ.eVariationOn_Icc hs hst ht] at hed
  rw [dist_edist]
  exact ((ENNReal.toReal_le_toReal (edist_ne_top _ _) ENNReal.ofReal_ne_top).mpr hed).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hst))

lemma apply_clamp (γ : ArcLengthCurve E) (t : ℝ) : γ (max 0 (min t γ.length)) = γ t := by
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_left (ht0.trans γ.length_nonneg), max_eq_left ht0, γ.apply_of_le_zero ht0]
  · rcases le_total t γ.length with htl | htl
    · rw [min_eq_left htl, max_eq_right ht0]
    · rw [min_eq_right htl, max_eq_right γ.length_nonneg, γ.apply_of_length_le htl]

/-- Every arc-length curve is $1$-Lipschitz on $\mathbb{R}$:
$d(\gamma(s), \gamma(t)) \le |s - t|$. -/
lemma dist_apply_le (γ : ArcLengthCurve E) (s t : ℝ) : dist (γ s) (γ t) ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · simpa [dist_comm, abs_sub_comm] using this t s (le_of_not_ge hst)
  let s' := max 0 (min s γ.length)
  let t' := max 0 (min t γ.length)
  have hle : s' ≤ t' := max_le_max_left 0 (min_le_min_right γ.length hst)
  rw [← γ.apply_clamp s, ← γ.apply_clamp t]
  calc dist (γ s') (γ t')
      ≤ t' - s' := γ.dist_le_sub (le_max_left 0 _) hle
        (max_le γ.length_nonneg (min_le_right t γ.length))
    _ ≤ |s' - t'| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    _ ≤ |s - t| := abs_clamp_sub_le γ.length s t

lemma lipschitzWith_one (γ : ArcLengthCurve E) : LipschitzWith 1 γ :=
  LipschitzWith.of_dist_le_mul fun s t ↦ by simpa [Real.dist_eq] using γ.dist_apply_le s t

lemma continuous (γ : ArcLengthCurve E) : Continuous γ := γ.lipschitzWith_one.continuous

lemma isCompact_image_Icc (γ : ArcLengthCurve E) : IsCompact (γ '' Icc 0 γ.length) :=
  isCompact_Icc.image γ.continuous

lemma isBounded_image_Icc (γ : ArcLengthCurve E) : Bornology.IsBounded (γ '' Icc 0 γ.length) :=
  γ.isCompact_image_Icc.isBounded

/-- Canonical inclusion of an arc-length curve into `ParamLipschitzCurve E`. -/
@[expose] def toParamLipschitzCurve (γ : ArcLengthCurve E) : ParamLipschitzCurve E :=
  ⟨0, γ.length, γ.length_nonneg, γ, ⟨1, γ.lipschitzWith_one.lipschitzOnWith⟩⟩

@[simp] lemma toParamLipschitzCurve_a (γ : ArcLengthCurve E) : γ.toParamLipschitzCurve.a = 0 := rfl

@[simp] lemma toParamLipschitzCurve_b (γ : ArcLengthCurve E) :
    γ.toParamLipschitzCurve.b = γ.length := rfl

@[simp] lemma toParamLipschitzCurve_toFun (γ : ArcLengthCurve E) :
    γ.toParamLipschitzCurve.toFun = γ := rfl

@[simp] lemma toParamLipschitzCurve_length (γ : ArcLengthCurve E) :
    γ.toParamLipschitzCurve.length = γ.length :=
  γ.arcLength_Icc γ.length ⟨γ.length_nonneg, le_rfl⟩

/-- Any increasing reparametrization between two arc-length curves is the identity on
$[0, \ell(\gamma_1)]$. -/
theorem increasingReparam_eq_id {γ₁ γ₂ : ArcLengthCurve E}
    (φ : IncreasingReparam 0 γ₁.length 0 γ₂.length)
    (hφ : ∀ t ∈ Icc 0 γ₁.length, γ₁ t = γ₂ (φ.toFun t)) :
    ∀ t ∈ Icc 0 γ₁.length, φ.toFun t = t := by
  intro t ht
  have hφt : φ.toFun t ∈ Icc 0 γ₂.length := φ.image_Icc ▸ ⟨t, ht, rfl⟩
  have hvar := congrArg ENNReal.toReal
    (eVariationOn.eq_of_eqOn (s := Icc 0 t) (f := γ₁) (f' := γ₂ ∘ φ.toFun)
      fun s hs ↦ hφ s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [γ₁.arcLength_Icc t ht,
    eVariationOn.comp_eq_of_monotoneOn γ₂ _ (φ.monotoneOn.mono (Icc_subset_Icc_right ht.2)),
    φ.image_Icc_zero γ₁.length_nonneg ht, γ₂.arcLength_Icc (φ.toFun t) hφt] at hvar
  exact hvar.symm

/-- Uniqueness of the arc-length representative in $\Theta(E)$ modulo increasing
reparametrization. -/
theorem eq_of_increasingReparamEquiv {γ₁ γ₂ : ArcLengthCurve E}
    (h : IncreasingReparamEquiv γ₁.toParamLipschitzCurve γ₂.toParamLipschitzCurve) : γ₁ = γ₂ := by
  have hlen : γ₁.length = γ₂.length := by simpa using curveLengthOn_comp_eq_of_increasingReparam h
  rcases h with ⟨φ, hφ⟩
  have hid := increasingReparam_eq_id φ hφ
  refine ext hlen fun t ↦ ?_
  rw [← γ₁.apply_clamp t, ← γ₂.apply_clamp t, ← hlen]
  have hm : max 0 (min t γ₁.length) ∈ Icc 0 γ₁.length :=
    ⟨le_max_left 0 _, max_le γ₁.length_nonneg (min_le_right t γ₁.length)⟩
  have h1 : γ₁ (max 0 (min t γ₁.length)) = γ₂ (φ.toFun (max 0 (min t γ₁.length))) := hφ _ hm
  rw [h1, hid _ hm]

/-- Two arc-length curves are equivalent modulo increasing reparametrization iff they are equal. -/
theorem increasingReparamEquiv_iff {γ₁ γ₂ : ArcLengthCurve E} :
    IncreasingReparamEquiv γ₁.toParamLipschitzCurve γ₂.toParamLipschitzCurve ↔ γ₁ = γ₂ :=
  ⟨eq_of_increasingReparamEquiv, fun h ↦ h ▸ IncreasingReparamEquiv.refl _⟩

/-- The constant arc-length curve of length $0$ at $x_0 \in E$. -/
def const (x₀ : E) : ArcLengthCurve E where
  length := 0
  length_nonneg := le_rfl
  toFun := fun _ ↦ x₀
  toFun_of_le_zero := fun _ _ ↦ rfl
  toFun_of_length_le := fun _ _ ↦ rfl
  bvo := bvo_Icc_of_lip (LipschitzWith.const x₀) 0 0
  arcLength_Icc := fun t ht ↦ by obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp

@[simp] lemma length_const (x₀ : E) : (const x₀).length = 0 := by rfl

@[simp] lemma const_apply (x₀ : E) (t : ℝ) : const x₀ t = x₀ := by rfl

@[simp] lemma startPt_const (x₀ : E) : (const x₀).startPt = x₀ := by rfl

@[simp] lemma endPt_const (x₀ : E) : (const x₀).endPt = x₀ := by rfl

/-- Restriction $\gamma|_{[t, t']}$ of an arc-length curve to $[t, t'] \subseteq [0, \ell(\gamma)]$,
reparametrized on $[0, t' - t]$ by $s \mapsto \gamma(t + s)$. -/
noncomputable def restrictSubinterval (γ : ArcLengthCurve E) (t t' : ℝ)
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) : ArcLengthCurve E where
  length := t' - t
  length_nonneg := sub_nonneg.mpr htt'
  toFun := fun s ↦ γ (t + max 0 (min s (t' - t)))
  toFun_of_le_zero := fun s hs ↦ by
    simp [min_eq_left (hs.trans (sub_nonneg.mpr htt')), max_eq_left hs]
  toFun_of_length_le := fun s hs ↦ by simp [min_eq_right hs, max_eq_right (sub_nonneg.mpr htt')]
  bvo := bvo_Icc_of_lip (LipschitzWith.of_dist_le_mul (K := 1) fun s₁ s₂ ↦ by
    have h1 := γ.dist_apply_le (t + max 0 (min s₁ (t' - t))) (t + max 0 (min s₂ (t' - t)))
    rw [add_sub_add_left_eq_sub] at h1
    simpa [Real.dist_eq] using h1.trans (abs_clamp_sub_le (t' - t) s₁ s₂)) 0 (t' - t)
  arcLength_Icc := fun s hs ↦ by
    have heq : EqOn (fun u ↦ γ (t + max 0 (min u (t' - t)))) (γ ∘ fun u ↦ t + u) (Icc 0 s) :=
      fun u hu ↦ by dsimp; rw [min_eq_left (hu.2.trans hs.2), max_eq_right hu.1]
    have hts : t + s ≤ γ.length := by linarith [hs.2]
    rw [eVariationOn.eq_of_eqOn heq,
      eVariationOn.comp_eq_of_monotoneOn γ _ (fun _ _ _ _ hu ↦ by linarith),
      image_const_add_Icc, add_zero, γ.eVariationOn_Icc_toReal ht (le_add_of_nonneg_right hs.1) hts,
      add_sub_cancel_left]

@[simp] lemma length_restrictSubinterval (γ : ArcLengthCurve E) (t t' : ℝ)
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) :
    (γ.restrictSubinterval t t' ht htt' ht').length = t' - t := by rfl

lemma restrictSubinterval_apply (γ : ArcLengthCurve E) (t t' : ℝ)
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) {s : ℝ} (hs : s ∈ Icc 0 (t' - t)) :
    γ.restrictSubinterval t t' ht htt' ht' s = γ (t + s) := by
  change γ (t + max 0 (min s (t' - t))) = γ (t + s); rw [min_eq_left hs.2, max_eq_right hs.1]

@[simp] lemma startPt_restrictSubinterval (γ : ArcLengthCurve E) (t t' : ℝ)
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) :
    (γ.restrictSubinterval t t' ht htt' ht').startPt = γ t := by
  rw [startPt_def, restrictSubinterval_apply γ t t' ht htt' ht' ⟨le_rfl, sub_nonneg.mpr htt'⟩,
    add_zero]

@[simp] lemma endPt_restrictSubinterval (γ : ArcLengthCurve E) (t t' : ℝ)
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) :
    (γ.restrictSubinterval t t' ht htt' ht').endPt = γ t' := by
  rw [endPt_def, length_restrictSubinterval,
    restrictSubinterval_apply γ t t' ht htt' ht' ⟨sub_nonneg.mpr htt', le_rfl⟩, add_sub_cancel]

/-- The reversal of an arc-length curve, defined by
$\tilde{\gamma}(s) = \gamma(\ell(\gamma) - s)$. -/
noncomputable def reverse (γ : ArcLengthCurve E) : ArcLengthCurve E where
  length := γ.length
  length_nonneg := γ.length_nonneg
  toFun := fun s ↦ γ (γ.length - s)
  toFun_of_le_zero := fun s hs ↦ by rw [sub_zero, γ.apply_of_length_le (by linarith)]
  toFun_of_length_le := fun s hs ↦ by rw [sub_self, γ.apply_of_le_zero (by linarith)]
  bvo := bvo_Icc_of_lip (LipschitzWith.of_dist_le_mul (K := 1) fun s₁ s₂ ↦ by
    have h1 := γ.dist_apply_le (γ.length - s₁) (γ.length - s₂)
    rw [sub_sub_sub_cancel_left, abs_sub_comm] at h1; simpa [Real.dist_eq] using h1) 0 γ.length
  arcLength_Icc := fun t ht ↦ by
    change (eVariationOn (γ ∘ fun s ↦ γ.length - s) (Icc 0 t)).toReal = t
    rw [eVariationOn.comp_eq_of_antitoneOn γ _ (fun _ _ _ _ hs ↦ sub_le_sub_left hs γ.length),
      image_const_sub_Icc, sub_zero,
      γ.eVariationOn_Icc_toReal (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) le_rfl, sub_sub_cancel]

@[simp] lemma reverse_apply (γ : ArcLengthCurve E) (s : ℝ) :
    γ.reverse s = γ (γ.length - s) := by rfl

@[simp] lemma length_reverse (γ : ArcLengthCurve E) : γ.reverse.length = γ.length := by rfl

@[simp] lemma startPt_reverse (γ : ArcLengthCurve E) : γ.reverse.startPt = γ.endPt := by
  simp [startPt, endPt]

@[simp] lemma endPt_reverse (γ : ArcLengthCurve E) : γ.reverse.endPt = γ.startPt := by
  simp [startPt, endPt]

@[simp] lemma reverse_reverse (γ : ArcLengthCurve E) : γ.reverse.reverse = γ :=
  ext rfl fun t ↦ by simp

private lemma lipschitzWith_one_appendFun (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    LipschitzWith 1 (fun t : ℝ ↦ if t ≤ γ₁.length then γ₁ t else γ₂ (t - γ₁.length)) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · simpa [dist_comm] using this t s (le_of_not_ge hst)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  by_cases hs : s ≤ γ₁.length <;> by_cases ht : t ≤ γ₁.length
  · simpa [hs, ht] using γ₁.dist_apply_le s t
  · simp only [hs, ↓reduceIte, ht]
    calc dist (γ₁ s) (γ₂ (t - γ₁.length))
        ≤ dist (γ₁ s) (γ₁ γ₁.length) + dist (γ₂ 0) (γ₂ (t - γ₁.length)) := by
          rw [← startPt_def γ₂, ← h, endPt_def]; exact dist_triangle _ _ _
      _ ≤ |s - γ₁.length| + |0 - (t - γ₁.length)| :=
          add_le_add (γ₁.dist_apply_le s γ₁.length) (γ₂.dist_apply_le 0 (t - γ₁.length))
      _ = |s - t| := by
          rw [abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hs), abs_sub_comm 0, sub_zero,
            abs_of_nonneg (by linarith [not_le.mp ht]), abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)]; ring
  · exact absurd (hst.trans ht) hs
  · simp only [hs, ↓reduceIte, ht]
    simpa [sub_sub_sub_cancel_right] using γ₂.dist_apply_le (s - γ₁.length) (t - γ₁.length)

private lemma arcLength_Icc_appendFun (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt)
    {t : ℝ} (ht : t ∈ Icc 0 (γ₁.length + γ₂.length)) :
    (eVariationOn (fun s ↦ if s ≤ γ₁.length then γ₁ s else γ₂ (s - γ₁.length))
      (Icc 0 t)).toReal = t := by
  by_cases htl : t ≤ γ₁.length
  · rw [eVariationOn.eq_of_eqOn (f' := γ₁) fun s hs ↦ by simp [hs.2.trans htl]]
    exact γ₁.arcLength_Icc t ⟨ht.1, htl⟩
  · push Not at htl
    have hsplit := eVariationOn_Icc_add
      (fun s ↦ if s ≤ γ₁.length then γ₁ s else γ₂ (s - γ₁.length)) γ₁.length_nonneg (le_of_lt htl)
    have hv1 : eVariationOn (fun s ↦ if s ≤ γ₁.length then γ₁ s else γ₂ (s - γ₁.length))
        (Icc 0 γ₁.length) = ENNReal.ofReal γ₁.length := by
      rw [eVariationOn.eq_of_eqOn (f' := γ₁) fun s hs ↦ by simp [hs.2]]
      exact γ₁.eVariationOn_Icc_zero ⟨γ₁.length_nonneg, le_rfl⟩
    have hv2 : eVariationOn (fun s ↦ if s ≤ γ₁.length then γ₁ s else γ₂ (s - γ₁.length))
        (Icc γ₁.length t) = ENNReal.ofReal (t - γ₁.length) := by
      rw [eVariationOn.eq_of_eqOn (f' := γ₂ ∘ fun s ↦ s - γ₁.length) (fun s hs ↦ by
          dsimp; rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · have h12 : γ₁ γ₁.length = γ₂ 0 := h; simp [h12]
          · simp [not_le.mpr hlt]),
        eVariationOn.comp_eq_of_monotoneOn γ₂ _ (fun _ _ _ _ hs ↦ sub_le_sub_right hs γ₁.length),
        image_sub_const_Icc, sub_self]
      exact γ₂.eVariationOn_Icc_zero ⟨by linarith, by linarith [ht.2]⟩
    rw [hv1, hv2, ← ENNReal.ofReal_add γ₁.length_nonneg (by linarith), add_sub_cancel] at hsplit
    rw [← hsplit, ENNReal.toReal_ofReal ht.1]

/-- Concatenation of two arc-length curves with compatible endpoints
$\gamma_1(\ell(\gamma_1)) = \gamma_2(0)$. -/
noncomputable def append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    ArcLengthCurve E where
  length := γ₁.length + γ₂.length
  length_nonneg := add_nonneg γ₁.length_nonneg γ₂.length_nonneg
  toFun := fun t ↦ if t ≤ γ₁.length then γ₁ t else γ₂ (t - γ₁.length)
  toFun_of_le_zero := fun t ht ↦ by
    simp [ht.trans γ₁.length_nonneg, γ₁.length_nonneg, γ₁.apply_of_le_zero ht]
  toFun_of_length_le := fun t ht ↦ by
    have h2 : γ₂ (t - γ₁.length) = γ₂ γ₂.length := γ₂.apply_of_length_le (by linarith)
    have h12 : γ₁ γ₁.length = γ₂ 0 := h
    rcases eq_or_lt_of_le γ₂.length_nonneg with h₂ | h₂
    · by_cases h1 : t ≤ γ₁.length
      · simp [show t = γ₁.length by linarith, ← h₂]
      · simp [h1, ← h₂, h2, h12]
    · simp [show ¬ t ≤ γ₁.length by linarith,
        show ¬ γ₁.length + γ₂.length ≤ γ₁.length by linarith, h2]
  bvo := bvo_Icc_of_lip (lipschitzWith_one_appendFun γ₁ γ₂ h) 0 (γ₁.length + γ₂.length)
  arcLength_Icc := fun _ ht ↦ arcLength_Icc_appendFun γ₁ γ₂ h ht

@[simp] lemma length_append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    (γ₁.append γ₂ h).length = γ₁.length + γ₂.length := by rfl

lemma append_apply_left (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt)
    {t : ℝ} (ht : t ≤ γ₁.length) : (γ₁.append γ₂ h) t = γ₁ t := by
  change (if t ≤ γ₁.length then γ₁ t else γ₂ (t - γ₁.length)) = γ₁ t; simp [ht]

lemma append_apply_right (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt)
    {t : ℝ} (ht : γ₁.length ≤ t) : (γ₁.append γ₂ h) t = γ₂ (t - γ₁.length) := by
  change (if t ≤ γ₁.length then γ₁ t else γ₂ (t - γ₁.length)) = γ₂ (t - γ₁.length)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have h12 : γ₁ γ₁.length = γ₂ 0 := h; simp [h12]
  · simp [not_le.mpr hlt]

@[simp] lemma startPt_append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    (γ₁.append γ₂ h).startPt = γ₁.startPt := by
  rw [startPt_def, append_apply_left γ₁ γ₂ h γ₁.length_nonneg, startPt_def]

@[simp] lemma endPt_append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    (γ₁.append γ₂ h).endPt = γ₂.endPt := by
  rw [endPt_def, length_append,
    append_apply_right γ₁ γ₂ h (le_add_of_nonneg_right γ₂.length_nonneg),
    add_sub_cancel_left, endPt_def]

/-- Endpoint compatibility for a list of arc-length curves. -/
@[expose] def CompatibleCurveList (L : List (ArcLengthCurve E)) : Prop :=
  L.IsChain (fun γ₁ γ₂ ↦ γ₁.endPt = γ₂.startPt)

@[simp] lemma compatibleCurveList_iff (L : List (ArcLengthCurve E)) :
    CompatibleCurveList L ↔ L.IsChain (fun γ₁ γ₂ ↦ γ₁.endPt = γ₂.startPt) := Iff.rfl

private noncomputable def concatCurveListAux (x₀ : E) :
    (L : List (ArcLengthCurve E)) → CompatibleCurveList L →
      { c : ArcLengthCurve E // ∀ γ rest, L = γ :: rest → c.startPt = γ.startPt }
  | [], _ => ⟨const x₀, fun _ _ h ↦ nomatch h⟩
  | [γ], _ => ⟨γ, fun _ _ h ↦ by cases h; rfl⟩
  | γ₁ :: γ₂ :: rest, h =>
    let tail := concatCurveListAux x₀ (γ₂ :: rest) (List.IsChain.tail h)
    ⟨γ₁.append tail.1 ((List.isChain_cons_cons.mp h).1.trans (tail.2 γ₂ rest rfl).symm),
      fun _ _ h' ↦ by cases h'; exact startPt_append γ₁ tail.1 _⟩

/-- Concatenation of a finite compatible list of arc-length curves, returning `const x₀` on `[]`. -/
noncomputable def concatCurveList (x₀ : E) (L : List (ArcLengthCurve E))
    (h : CompatibleCurveList L) : ArcLengthCurve E :=
  (concatCurveListAux x₀ L h).1

@[simp] lemma concatCurveList_nil (x₀ : E)
    (h : CompatibleCurveList ([] : List (ArcLengthCurve E))) :
    concatCurveList x₀ [] h = const x₀ := by rfl

@[simp] lemma concatCurveList_singleton (x₀ : E) (γ : ArcLengthCurve E)
    (h : CompatibleCurveList [γ]) : concatCurveList x₀ [γ] h = γ := by rfl

@[simp] lemma startPt_concatCurveList_cons (x₀ : E) (γ : ArcLengthCurve E)
    (L : List (ArcLengthCurve E)) (h : CompatibleCurveList (γ :: L)) :
    (concatCurveList x₀ (γ :: L) h).startPt = γ.startPt :=
  (concatCurveListAux x₀ (γ :: L) h).2 γ L rfl

lemma concatCurveList_cons_cons (x₀ : E) (γ₁ γ₂ : ArcLengthCurve E)
    (rest : List (ArcLengthCurve E)) (h : CompatibleCurveList (γ₁ :: γ₂ :: rest)) :
    concatCurveList x₀ (γ₁ :: γ₂ :: rest) h =
      γ₁.append (concatCurveList x₀ (γ₂ :: rest) (List.IsChain.tail h))
        ((List.isChain_cons_cons.mp h).1.trans
          (startPt_concatCurveList_cons x₀ γ₂ rest (List.IsChain.tail h)).symm) := by rfl

@[simp] lemma endPt_concatCurveList_cons (x₀ : E) (γ : ArcLengthCurve E)
    (L : List (ArcLengthCurve E)) (h : CompatibleCurveList (γ :: L)) :
    (concatCurveList x₀ (γ :: L) h).endPt = ((γ :: L).getLast (List.cons_ne_nil γ L)).endPt := by
  induction L generalizing γ with
  | nil => rfl
  | cons γ₂ rest ih =>
    rw [concatCurveList_cons_cons, endPt_append, ih γ₂ (List.IsChain.tail h)]; rfl

@[simp] lemma length_concatCurveList (x₀ : E) (L : List (ArcLengthCurve E))
    (h : CompatibleCurveList L) :
    (concatCurveList x₀ L h).length = (L.map ArcLengthCurve.length).sum := by
  match L with
  | [] | [_] => simp
  | γ₁ :: γ₂ :: rest =>
    rw [concatCurveList_cons_cons, length_append,
      length_concatCurveList x₀ (γ₂ :: rest) (List.IsChain.tail h)]; simp

end ArcLengthCurve
end ArcLengthCurves

section LengthMeasureAndMorreyNorm
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

namespace ArcLengthCurve

/-- The length measure $\mu_\gamma := \gamma_\#(\mathcal{L}^1 \llcorner [0, \ell(\gamma)])$. -/
@[expose] noncomputable def lengthMeasure (γ : ArcLengthCurve E) : Measure E :=
  (volume.restrict (Icc 0 γ.length)).map γ

lemma lengthMeasure_def (γ : ArcLengthCurve E) :
    γ.lengthMeasure = (volume.restrict (Icc 0 γ.length)).map γ := rfl

section Borel
variable [BorelSpace E]

lemma lengthMeasure_apply (γ : ArcLengthCurve E) {A : Set E} (hA : MeasurableSet A) :
    γ.lengthMeasure A = volume (γ ⁻¹' A ∩ Icc 0 γ.length) := by
  rw [lengthMeasure, Measure.map_apply γ.continuous.measurable hA,
    Measure.restrict_apply (γ.continuous.measurable hA)]

@[simp] lemma lengthMeasure_univ (γ : ArcLengthCurve E) :
    γ.lengthMeasure univ = ENNReal.ofReal γ.length := by
  rw [lengthMeasure_apply γ MeasurableSet.univ, preimage_univ, univ_inter, Real.volume_Icc,
    sub_zero]

/-- The length measure $\mu_\gamma$ is a finite Borel measure on $E$. -/
instance instIsFiniteMeasureLengthMeasure (γ : ArcLengthCurve E) :
    IsFiniteMeasure γ.lengthMeasure :=
  ⟨by rw [lengthMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

@[simp] lemma lengthMeasure_const (x₀ : E) : (const x₀).lengthMeasure = 0 := by
  ext A hA; rw [lengthMeasure_apply _ hA, length_const, Icc_self]
  exact le_antisymm ((measure_mono inter_subset_right).trans (by simp)) zero_le

/-- Reversing an arc-length curve preserves its length measure:
$\mu_{\tilde{\gamma}} = \mu_\gamma$. -/
theorem lengthMeasure_reverse (γ : ArcLengthCurve E) :
    γ.reverse.lengthMeasure = γ.lengthMeasure := by
  ext A hA
  rw [lengthMeasure_apply _ hA, lengthMeasure_apply _ hA, length_reverse]
  have hpre : γ.reverse ⁻¹' A ∩ Icc 0 γ.length =
      ((-1 : ℝ) * ·) ⁻¹' ((· + γ.length) ⁻¹' (γ ⁻¹' A ∩ Icc 0 γ.length)) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Icc, reverse_apply]
    rw [show -1 * t + γ.length = γ.length - t by ring]
    exact and_congr_right fun _ ↦ ⟨fun ⟨h0, hl⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, hl⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
    measure_preimage_add_right]; simp

private lemma volume_inter_Ioc_eq_Icc (S : Set ℝ) (a b : ℝ) :
    volume (S ∩ Ioc a b) = volume (S ∩ Icc a b) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right S Ioc_subset_Icc_self)) ?_
  have hsub : S ∩ Icc a b ⊆ (S ∩ Ioc a b) ∪ {a} := fun t ⟨htS, hat, htb⟩ ↦
    (eq_or_lt_of_le hat).elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl ⟨htS, h, htb⟩)
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by simp)

/-- The length measure of a concatenation $\gamma_1 + \gamma_2$ is
$\mu_{\gamma_1} + \mu_{\gamma_2}$. -/
theorem lengthMeasure_append (γ₁ γ₂ : ArcLengthCurve E) (h : γ₁.endPt = γ₂.startPt) :
    (γ₁.append γ₂ h).lengthMeasure = γ₁.lengthMeasure + γ₂.lengthMeasure := by
  ext A hA
  have hIcc := Icc_union_Ioc_eq_Icc γ₁.length_nonneg (le_add_of_nonneg_right γ₂.length_nonneg)
  rw [add_apply, lengthMeasure_apply _ hA, lengthMeasure_apply _ hA, lengthMeasure_apply _ hA,
    length_append, ← hIcc, inter_union_distrib_left]
  have hdisj : Disjoint ((γ₁.append γ₂ h) ⁻¹' A ∩ Icc 0 γ₁.length)
      ((γ₁.append γ₂ h) ⁻¹' A ∩ Ioc γ₁.length (γ₁.length + γ₂.length)) :=
    Disjoint.mono inter_subset_right inter_subset_right
      (disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1)
  rw [measure_union hdisj (((γ₁.append γ₂ h).continuous.measurable hA).inter measurableSet_Ioc)]
  have hS₁ : (γ₁.append γ₂ h) ⁻¹' A ∩ Icc 0 γ₁.length = γ₁ ⁻¹' A ∩ Icc 0 γ₁.length := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact and_congr_left fun ht ↦ by rw [append_apply_left _ _ _ ht.2]
  have hS₂ : (γ₁.append γ₂ h) ⁻¹' A ∩ Ioc γ₁.length (γ₁.length + γ₂.length) =
      (· + (-γ₁.length)) ⁻¹' (γ₂ ⁻¹' A ∩ Ioc 0 γ₂.length) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioc, ← sub_eq_add_neg]
    exact ⟨fun ⟨htA, ht1, ht2⟩ ↦ ⟨by rwa [append_apply_right _ _ _ (le_of_lt ht1)] at htA,
        sub_pos.mpr ht1, sub_le_iff_le_add'.mpr ht2⟩,
      fun ⟨htA, ht1, ht2⟩ ↦ ⟨by rwa [append_apply_right _ _ _ (le_of_lt (sub_pos.mp ht1))],
        sub_pos.mp ht1, sub_le_iff_le_add'.mp ht2⟩⟩
  rw [hS₁, hS₂, measure_preimage_add_right, volume_inter_Ioc_eq_Icc]

/-- The length measure of `concatCurveList x₀ L h` is the sum of the length measures in `L`. -/
theorem lengthMeasure_concatCurveList (x₀ : E) (L : List (ArcLengthCurve E))
    (h : CompatibleCurveList L) :
    (concatCurveList x₀ L h).lengthMeasure = (L.map ArcLengthCurve.lengthMeasure).sum := by
  match L with
  | [] | [_] => simp
  | γ₁ :: γ₂ :: rest =>
    rw [concatCurveList_cons_cons, lengthMeasure_append,
      lengthMeasure_concatCurveList x₀ (γ₂ :: rest) (List.IsChain.tail h)]; simp

end Borel
end ArcLengthCurve
end LengthMeasureAndMorreyNorm

section SubintervalAlgebraAndClosed
variable {E : Type*} [PseudoMetricSpace E]

namespace ArcLengthCurve

private lemma restrictSubinterval_apply_eq (γ : ArcLengthCurve E) {t t' s : ℝ}
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ γ.length) :
    γ.restrictSubinterval t t' ht htt' ht' s = γ (t + max 0 (min s (t' - t))) := by
  rcases le_total s 0 with hs0 | hs0
  · rw [apply_of_le_zero _ hs0, ← startPt_def, startPt_restrictSubinterval,
      min_eq_left (hs0.trans (sub_nonneg.mpr htt')), max_eq_left hs0, add_zero]
  · rcases le_total s (t' - t) with hsl | hsl
    · rw [restrictSubinterval_apply γ t t' ht htt' ht' ⟨hs0, hsl⟩,
        min_eq_left hsl, max_eq_right hs0]
    · rw [apply_of_length_le _ (by rw [length_restrictSubinterval]; exact hsl), ← endPt_def,
        endPt_restrictSubinterval, min_eq_right hsl, max_eq_right (sub_nonneg.mpr htt'),
        add_sub_cancel]

@[simp] lemma restrictSubinterval_zero_length (γ : ArcLengthCurve E) :
    γ.restrictSubinterval 0 γ.length le_rfl γ.length_nonneg le_rfl = γ :=
  ext (by simp) fun s ↦ by rw [restrictSubinterval_apply_eq, zero_add, sub_zero, γ.apply_clamp]

@[simp] lemma restrictSubinterval_self (γ : ArcLengthCurve E) (t : ℝ)
    (ht0 : 0 ≤ t) (htL : t ≤ γ.length) :
    γ.restrictSubinterval t t ht0 le_rfl htL = const (γ t) :=
  ext (by simp) fun s ↦ by rw [restrictSubinterval_apply_eq]; simp

lemma restrictSubinterval_congr (γ : ArcLengthCurve E) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ γ.length)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ γ.length) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    γ.restrictSubinterval a₁ b₁ ha₁ hab₁ hb₁ = γ.restrictSubinterval a₂ b₂ ha₂ hab₂ hb₂ := by
  subst ha hb; rfl

lemma append_congr {γ₁ γ₁' γ₂ γ₂' : ArcLengthCurve E}
    (h : γ₁.endPt = γ₂.startPt) (h' : γ₁'.endPt = γ₂'.startPt)
    (h₁ : γ₁ = γ₁') (h₂ : γ₂ = γ₂') : γ₁.append γ₂ h = γ₁'.append γ₂' h' := by
  subst h₁ h₂; rfl

/-- Concatenating $\gamma|_{[a, b]}$ and $\gamma|_{[b, c]}$ for
$0 \le a \le b \le c \le \ell(\gamma)$ yields $\gamma|_{[a, c]}$. -/
theorem restrictSubinterval_append_restrictSubinterval (γ : ArcLengthCurve E)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ γ.length) :
    (γ.restrictSubinterval a b ha hab (hbc.trans hc)).append
      (γ.restrictSubinterval b c (ha.trans hab) hbc hc) (by simp) =
      γ.restrictSubinterval a c ha (hab.trans hbc) hc := by
  refine ext (by simp) fun s ↦ ?_
  by_cases hsb : s ≤ b - a
  · rw [append_apply_left _ _ _ (by rw [length_restrictSubinterval]; exact hsb),
      restrictSubinterval_apply_eq, restrictSubinterval_apply_eq, min_eq_left hsb,
      min_eq_left (by linarith)]
  · push Not at hsb
    rw [append_apply_right _ _ _ (by rw [length_restrictSubinterval]; exact le_of_lt hsb),
      length_restrictSubinterval, restrictSubinterval_apply_eq, restrictSubinterval_apply_eq]
    rcases le_total s (c - a) with hsc | hsc
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hsc,
        max_eq_right (by linarith)]; congr 1; ring
    · rw [min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr hbc), min_eq_right hsc,
        max_eq_right (sub_nonneg.mpr (hab.trans hbc))]; congr 1; ring

/-- Restricting $\gamma|_{[a, b]}$ to $[u, v] \subseteq [0, b - a]$ yields
$\gamma|_{[a + u, a + v]}$. -/
theorem restrictSubinterval_restrictSubinterval (γ : ArcLengthCurve E)
    {a b u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ γ.length)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b - a) :
    (γ.restrictSubinterval a b ha hab hb).restrictSubinterval u v hu huv
        (by rw [length_restrictSubinterval]; exact hv) =
      γ.restrictSubinterval (a + u) (a + v) (add_nonneg ha hu) (by linarith) (by linarith) := by
  refine ext (by simp) fun s ↦ ?_
  rw [restrictSubinterval_apply_eq, restrictSubinterval_apply_eq, restrictSubinterval_apply_eq,
    show a + v - (a + u) = v - u by ring,
    min_eq_left (by have := max_le (sub_nonneg.mpr huv) (min_le_right s (v - u)); linarith),
    max_eq_right (add_nonneg hu (le_max_left 0 _)), add_assoc]

/-- Reversing a restriction $\gamma|_{[a, b]}$ equals restricting $\gamma^{\mathrm{rev}}$ to
$[\ell(\gamma) - b, \ell(\gamma) - a]$. -/
theorem reverse_restrictSubinterval (γ : ArcLengthCurve E)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ γ.length) :
    (γ.restrictSubinterval a b ha hab hb).reverse =
      γ.reverse.restrictSubinterval (γ.length - b) (γ.length - a)
        (sub_nonneg.mpr hb) (sub_le_sub_left hab γ.length)
        (by rw [length_reverse]; exact sub_le_self γ.length ha) := by
  refine ext (by simp) fun s ↦ ?_
  rw [reverse_apply, length_restrictSubinterval, restrictSubinterval_apply_eq,
    restrictSubinterval_apply_eq, reverse_apply, show γ.length - a - (γ.length - b) = b - a by ring]
  rcases le_total s 0 with hs0 | hs0
  · rw [min_eq_left (hs0.trans (sub_nonneg.mpr hab)), max_eq_left hs0, add_zero,
      min_eq_right (by linarith), max_eq_right (sub_nonneg.mpr hab)]; congr 1; ring
  · rcases le_total s (b - a) with hsl | hsl
    · rw [min_eq_left hsl, max_eq_right hs0, min_eq_left (by linarith),
        max_eq_right (by linarith)]; congr 1; ring
    · rw [min_eq_right hsl, max_eq_right (sub_nonneg.mpr hab), min_eq_left (by linarith),
        max_eq_left (by linarith)]; congr 1; ring


/-- An arc-length curve $\gamma \in \Theta(E)$ is closed if $\gamma(\ell(\gamma)) = \gamma(0)$. -/
@[expose] def IsClosed (γ : ArcLengthCurve E) : Prop := γ.endPt = γ.startPt

@[simp] lemma isClosed_iff {γ : ArcLengthCurve E} : γ.IsClosed ↔ γ.endPt = γ.startPt := Iff.rfl

lemma isClosed_const (x₀ : E) : (const x₀).IsClosed := by simp [isClosed_iff]

lemma IsClosed.reverse {γ : ArcLengthCurve E} (h : γ.IsClosed) : γ.reverse.IsClosed := by
  rw [isClosed_iff, endPt_reverse, startPt_reverse]; exact h.symm

lemma isClosed_reverse {γ : ArcLengthCurve E} : γ.reverse.IsClosed ↔ γ.IsClosed :=
  ⟨fun h ↦ γ.reverse_reverse ▸ h.reverse, IsClosed.reverse⟩

/-- Cyclic reparametrization of a closed curve $\gamma \in \Theta_c(E)$ shifting its basepoint
from $\gamma(0)$ to $\gamma(t)$ by concatenating $\gamma|_{[t, \ell(\gamma)]}$ and
$\gamma|_{[0, t]}$. -/
@[expose] noncomputable def cyclicShift (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) : ArcLengthCurve E :=
  (γ.restrictSubinterval t γ.length ht.1 ht.2 le_rfl).append
    (γ.restrictSubinterval 0 t le_rfl ht.1 ht.2)
    (by rw [endPt_restrictSubinterval, startPt_restrictSubinterval]; exact hclosed)

lemma cyclicShift_def (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) :
    γ.cyclicShift hclosed t ht =
      (γ.restrictSubinterval t γ.length ht.1 ht.2 le_rfl).append
        (γ.restrictSubinterval 0 t le_rfl ht.1 ht.2)
        (by rw [endPt_restrictSubinterval, startPt_restrictSubinterval]; exact hclosed) := rfl

@[simp] lemma length_cyclicShift (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) : (γ.cyclicShift hclosed t ht).length = γ.length := by
  dsimp [cyclicShift]; rw [length_append, length_restrictSubinterval, length_restrictSubinterval]
  ring

@[simp] lemma startPt_cyclicShift (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) : (γ.cyclicShift hclosed t ht).startPt = γ t := by
  dsimp [cyclicShift]; simp

@[simp] lemma endPt_cyclicShift (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) : (γ.cyclicShift hclosed t ht).endPt = γ t := by
  dsimp [cyclicShift]; simp

lemma cyclicShift_isClosed (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    (t : ℝ) (ht : t ∈ Icc 0 γ.length) : (γ.cyclicShift hclosed t ht).IsClosed := by
  rw [isClosed_iff, endPt_cyclicShift, startPt_cyclicShift]

lemma cyclicShift_apply_first (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    {t : ℝ} (ht : t ∈ Icc 0 γ.length) {s : ℝ} (hs : s ∈ Icc 0 (γ.length - t)) :
    γ.cyclicShift hclosed t ht s = γ (t + s) := by
  dsimp [cyclicShift]
  rw [append_apply_left _ _ _ (by rw [length_restrictSubinterval]; exact hs.2),
    restrictSubinterval_apply γ t γ.length ht.1 ht.2 le_rfl hs]

lemma cyclicShift_apply_second (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    {t : ℝ} (ht : t ∈ Icc 0 γ.length) {s : ℝ} (hs : s ∈ Icc (γ.length - t) γ.length) :
    γ.cyclicShift hclosed t ht s = γ (s - γ.length + t) := by
  dsimp [cyclicShift]
  rw [append_apply_right _ _ _ (by rw [length_restrictSubinterval]; exact hs.1),
    length_restrictSubinterval,
    restrictSubinterval_apply γ 0 t le_rfl ht.1 ht.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  congr 1; ring

/-- Shifting the basepoint of a closed curve preserves its length measure. -/
theorem cyclicShift_lengthMeasure [MeasurableSpace E] [BorelSpace E]
    (γ : ArcLengthCurve E) (hclosed : γ.IsClosed) {t : ℝ} (ht : t ∈ Icc 0 γ.length) :
    (γ.cyclicShift hclosed t ht).lengthMeasure = γ.lengthMeasure := by
  dsimp [cyclicShift]
  rw [lengthMeasure_append, add_comm, ← lengthMeasure_append _ _ (by simp),
    γ.restrictSubinterval_append_restrictSubinterval le_rfl ht.1 ht.2 le_rfl,
    restrictSubinterval_zero_length]


/-- Shifting the basepoint of a closed curve preserves its image. -/
theorem cyclicShift_image_Icc (γ : ArcLengthCurve E) (hclosed : γ.IsClosed)
    {t : ℝ} (ht : t ∈ Icc 0 γ.length) :
    (γ.cyclicShift hclosed t ht) '' Icc 0 γ.length = γ '' Icc 0 γ.length := by
  ext x; constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_total s (γ.length - t) with h1 | h2
    · exact ⟨t + s, ⟨by linarith [ht.1, hs.1], by linarith⟩,
        (cyclicShift_apply_first γ hclosed ht ⟨hs.1, h1⟩).symm⟩
    · exact ⟨s - γ.length + t, ⟨by linarith, by linarith [hs.2, ht.2]⟩,
        (cyclicShift_apply_second γ hclosed ht ⟨h2, hs.2⟩).symm⟩
  · rintro ⟨s, hs, rfl⟩
    rcases le_total t s with h1 | h2
    · refine ⟨s - t, ⟨by linarith, by linarith [hs.2, ht.1]⟩, ?_⟩
      rw [cyclicShift_apply_first γ hclosed ht ⟨by linarith, by linarith [hs.2]⟩, add_sub_cancel]
    · refine ⟨γ.length - t + s, ⟨by linarith [ht.2, hs.1], by linarith⟩, ?_⟩
      rw [cyclicShift_apply_second γ hclosed ht ⟨by linarith [hs.1], by linarith⟩]; congr 1; ring


/-- Unit-length subcurve $\gamma|_{[j, j + 1]}$ (reparametrized on $[0, 1]$) when
$j + 1 \le \ell(\gamma)$, defaulting to $\mathrm{const}(\gamma(0))$ otherwise. -/
@[expose] noncomputable def unitSubcurve (γ : ArcLengthCurve E) (j : ℕ) : ArcLengthCurve E :=
  if h : (j : ℝ) + 1 ≤ γ.length then
    γ.restrictSubinterval (j : ℝ) ((j : ℝ) + 1) (Nat.cast_nonneg j) (by linarith) h
  else const (γ 0)

lemma unitSubcurve_length (γ : ArcLengthCurve E) {j : ℕ} (h : (j : ℝ) + 1 ≤ γ.length) :
    (γ.unitSubcurve j).length = 1 := by simp [unitSubcurve, h]

lemma unitSubcurve_apply (γ : ArcLengthCurve E) {j : ℕ} (h : (j : ℝ) + 1 ≤ γ.length)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ.unitSubcurve j t = γ ((j : ℝ) + t) := by
  simp only [unitSubcurve, h, ↓reduceDIte]
  exact γ.restrictSubinterval_apply (j : ℝ) ((j : ℝ) + 1) (Nat.cast_nonneg j) (by linarith) h
    ⟨ht.1, by linarith [ht.2]⟩

lemma unitSubcurve_of_not_le (γ : ArcLengthCurve E) {j : ℕ} (h : ¬ (j : ℝ) + 1 ≤ γ.length) :
    γ.unitSubcurve j = const (γ 0) := by simp [unitSubcurve, h]


end ArcLengthCurve
end SubintervalAlgebraAndClosed

end

end PaperLib.MeasureTheory
