module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DepauwTiledVortex
public import PaperLib.Analysis.NonlinearKineticDecoupling.DepauwVortex
public import PaperLib.Analysis.NonlinearKineticDecoupling.DiPernaLions
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation

/-! # Depauw Counterexample: Non-Uniqueness for Bounded Divergence-Free 2D Transport
Explicit, formalization under standard Lean axioms of Depauw's (2003) non-uniqueness construction
for the 2D linear transport equation $\partial_t u + \langle b, \nabla_x u \rangle = 0$ on
$(0, 1) \times \mathbb{R}^2$ with a uniformly bounded, divergence-free velocity field $b$ that
fails $L^1(0, 1; \mathrm{BV}_{\mathrm{loc}}(\mathbb{R}^2))$ and hence fails the DiPerna–Lions
$L^1_t W^{1,1}_{\mathrm{loc}}$ hypothesis.

## Main declarations
- `MeasureTheory.depauwField`, `MeasureTheory.depauwSolution`, `MeasureTheory.depauwTestBox`.
- `MeasureTheory.norm_depauwField_le`: uniform $L^\infty$ bound $\|b(t, x)\| \le 4$.
- `MeasureTheory.measurable_depauwField`: joint measurability of `depauwField`.
- `MeasureTheory.hasWeakDivergence_depauwField`: $\mathrm{div}_x b(t, \cdot) = 0$ weakly for every
  $t \in \mathbb{R}$.
- `MeasureTheory.isWeakTransportSolution_depauwSolution`: $u$ is a weak transport solution with
  initial datum $0$.
- `MeasureTheory.not_ae_eq_zero_depauwSolution`: $u$ is not a.e. zero on
  $(0, 1) \times \mathbb{R}^2$.
- `MeasureTheory.not_isRenormalizedTransportSolution_depauwSolution`: $u$ is not a renormalized
  transport solution with initial datum $0$.
- `MeasureTheory.lintegral_totalVariationOn_depauwField_eq_top`: proved in Lean with standard
  axioms, failure of $L^1(0, 1; \mathrm{BV}_{\mathrm{loc}}(\mathbb{R}^2))$ on `depauwTestBox`.
- `MeasureTheory.not_isDiPernaLionsField_depauwField`: proved under standard Lean axioms, failure
  of `IsDiPernaLionsField`.
- `MeasureTheory.exists_divFree_bounded_nonunique_weakTransportSolution`: packaged summary theorem.
-/

public section

open Filter Function Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Dyadic Depauw Velocity Field and Checkerboard Solution -/

section DyadicDepauw

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def e2Mk (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma e2Mk_apply_zero (a b : ℝ) : e2Mk a b 0 = a := rfl

private lemma e2Mk_apply_one (a b : ℝ) : e2Mk a b 1 = b := rfl

private lemma integrableOn_Ioo_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hm : Measurable f)
    (hb : ∀ x ∈ Set.Ioo a b, |f x| ≤ C) : IntegrableOn f (Set.Ioo a b) volume :=
  Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C))
    hm.aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hb x hx)

private noncomputable def depauwStage (t : ℝ) : ℕ := ⌊-Real.logb 2 t⌋.toNat

private lemma measurable_depauwStage : Measurable depauwStage :=
  measurable_from_top.comp (Int.measurable_floor.comp
    (Real.measurable_log.div_const (Real.log 2)).neg)

private lemma depauwStage_eq_of_mem {k : ℕ} {t : ℝ}
    (hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < t) (hhi : t ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    depauwStage t = k := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have h1 : (1 : ℝ) < 2 := by norm_num
  have hlog_gt : -((k : ℝ) + 1) < Real.logb 2 t := (Real.lt_logb_iff_rpow_lt h1 ht0).mpr <| by
    rw [show -((k : ℝ) + 1) = ((-(k + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact hlo
  have hlog_le : Real.logb 2 t ≤ -(k : ℝ) := (Real.logb_le_iff_le_rpow h1 ht0).mpr <| by
    rw [show -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]
    exact hhi
  have hfl : ⌊-Real.logb 2 t⌋ = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp [depauwStage, hfl]

private noncomputable def dyadicOrigin1 (k : ℕ) : E2 := e2Mk 0 (-(2 : ℝ) ^ (-(k + 1 : ℤ)))

private def depauwSign1 (m _n : ℤ) : ℝ := if Even m then 1 else -1

private def depauwSign2 (_m n : ℤ) : ℝ := if Even n then 1 else 0

private lemma abs_depauwSign1_le (m n : ℤ) : |depauwSign1 m n| ≤ 1 := by
  unfold depauwSign1; split_ifs <;> norm_num

private lemma abs_depauwSign2_le (m n : ℤ) : |depauwSign2 m n| ≤ 1 := by
  unfold depauwSign2; split_ifs <;> norm_num

private noncomputable def checkerboard (x : E2) : ℝ :=
  if Even (⌊x 0⌋ + ⌊x 1⌋) then 1 else -1

private noncomputable def checkerboardMid (x : E2) : ℝ :=
  if Even (⌊2 * x 0⌋ + ⌊x 1 + 1 / 2⌋) then 1 else -1

private def stageSign (k : ℕ) : ℝ := if Even k then 1 else -1

private lemma abs_checkerboard (x : E2) : |checkerboard x| = 1 := by
  unfold checkerboard; split_ifs <;> norm_num

private lemma abs_checkerboardMid (x : E2) : |checkerboardMid x| = 1 := by
  unfold checkerboardMid; split_ifs <;> norm_num

private lemma abs_stageSign (k : ℕ) : |stageSign k| = 1 := by
  unfold stageSign; split_ifs <;> norm_num

private lemma stageSign_succ (k : ℕ) : stageSign (k + 1) = -stageSign k := by
  unfold stageSign; by_cases hk : Even k
  · simp [hk, show ¬ Even (k + 1) by rwa [Nat.even_add_one, not_not]]
  · simp [hk, show Even (k + 1) by rwa [Nat.even_add_one]]

private lemma measurable_checkerboard : Measurable checkerboard := by
  have hm : Measurable (fun x : E2 ↦ ⌊x 0⌋ + ⌊x 1⌋) :=
    (Int.measurable_floor.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).add
    (Int.measurable_floor.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  exact (measurable_of_countable (fun z : ℤ ↦ if Even z then (1 : ℝ) else -1)).comp hm

private lemma measurable_checkerboardMid : Measurable checkerboardMid := by
  have hm : Measurable (fun x : E2 ↦ ⌊2 * x 0⌋ + ⌊x 1 + 1 / 2⌋) :=
    (Int.measurable_floor.comp
      (measurable_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable)).add
    (Int.measurable_floor.comp
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable.add measurable_const))
  exact (measurable_of_countable (fun z : ℤ ↦ if Even z then (1 : ℝ) else -1)).comp hm

/-- Depauw's (2003) dyadic cellular vortex velocity field
$b : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^2$: on each dyadic interval
$I_k = (2^{-(k+1)}, 2^{-k}]$, $b$ alternates between two half-interval divergence-free tiled
cellular vortices of scale $2^{-k}$ and speed bound $4$, and vanishes outside $(0, 1]$. -/
noncomputable def depauwField (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < p.1 ∧ p.1 ≤ 1 then
    let k := depauwStage p.1
    if 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < p.1 then
      depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
        (-8 * (2 : ℝ) ^ k) p.2
    else
      depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2 (-8 * (2 : ℝ) ^ k) p.2
  else 0

/-- Depauw's (2003) bounded mixing checkerboard weak solution
$u : \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}$ transported by `depauwField`, satisfying
$|u(t, x)| = 1$ on $(0, 1] \times \mathbb{R}^2$ and converging weakly to $0$ as $t \to 0^+$. -/
noncomputable def depauwSolution (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < p.1 ∧ p.1 ≤ 1 then
    let k := depauwStage p.1
    if 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < p.1 then
      stageSign k * checkerboard ((2 : ℝ) ^ k •
        depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
          (-8 * (2 : ℝ) ^ k) ((2 : ℝ) ^ (-(k : ℤ)) - p.1) p.2)
    else
      stageSign k * checkerboardMid ((2 : ℝ) ^ k •
        depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2
          (-8 * (2 : ℝ) ^ k) (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - p.1) p.2)
  else 0

/-- The open test box $(-2, 2)^2 \subset \mathbb{R}^2$ on which the spatial total variation of
`depauwField` fails to lie in $L^1(0, 1)$. -/
@[expose] def depauwTestBox : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | |x 0| < 2 ∧ |x 1| < 2},
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
      continuous_const)⟩

/-- Definitional characterization of membership in `depauwTestBox`. -/
@[simp]
theorem mem_depauwTestBox_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ depauwTestBox ↔ |x 0| < 2 ∧ |x 1| < 2 := Iff.rfl

/-- Uniform pointwise bound $\|b(t, x)\| \le 4$ for Depauw's dyadic cellular vortex field. -/
theorem norm_depauwField_le (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ‖depauwField p‖ ≤ 4 := by
  unfold depauwField; dsimp only; split_ifs with h1 h2
  · refine (norm_depauwTiledField_le (by positivity) abs_depauwSign1_le p.2).trans_eq ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ depauwStage p.1), zpow_neg, zpow_natCast]
    field_simp; ring
  · refine (norm_depauwTiledField_le (by positivity) abs_depauwSign2_le p.2).trans_eq ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ depauwStage p.1), zpow_neg, zpow_natCast]
    field_simp; ring
  · norm_num

private lemma measurable_of_countable_pieces {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {idx : α → ι} (hidx : Measurable idx) {F : ι → α → β} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun x ↦ F (idx x) x) := by
  intro s hs
  rw [show (fun x ↦ F (idx x) x) ⁻¹' s = ⋃ i : ι, (idx ⁻¹' {i}) ∩ (F i ⁻¹' s) by ext x; simp]
  exact MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i)).inter (hF i hs)

/-- Joint measurability of Depauw's velocity field `depauwField`. -/
theorem measurable_depauwField : Measurable depauwField := by
  have hdom : MeasurableSet {p : ℝ × E2 | 0 < p.1 ∧ p.1 ≤ 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)
  have hpiece : ∀ k : ℕ, Measurable (fun p : ℝ × E2 ↦
      if 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < p.1 then
        depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
          (-8 * (2 : ℝ) ^ k) p.2
      else
        depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2 (-8 * (2 : ℝ) ^ k) p.2) := fun k ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_depauwTiledField _ _ _ _).comp measurable_snd)
      ((measurable_depauwTiledField _ _ _ _).comp measurable_snd)
  exact Measurable.ite hdom
    (measurable_of_countable_pieces (measurable_depauwStage.comp measurable_fst) hpiece)
    measurable_const

/-- On $(0, 1] \times \mathbb{R}^2$, Depauw's solution satisfies $|u(t, x)| = 1$ everywhere. -/
theorem abs_depauwSolution_eq_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : |depauwSolution (t, x)| = 1 := by
  unfold depauwSolution
  simp only [ht0, ht1, and_self, ↓reduceIte]
  split_ifs <;> rw [abs_mul, abs_stageSign, one_mul]
  · exact abs_checkerboard _
  · exact abs_checkerboardMid _

/-- Uniform pointwise bound $|u(t, x)| \le 1$ for Depauw's solution on
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem abs_depauwSolution_le_one (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    |depauwSolution p| ≤ 1 := by
  by_cases h : 0 < p.1 ∧ p.1 ≤ 1
  · exact (abs_depauwSolution_eq_one h.1 h.2 p.2).le
  · unfold depauwSolution; simp [h]

/-- Joint measurability of Depauw's solution `depauwSolution`. -/
theorem measurable_depauwSolution : Measurable depauwSolution := by
  have hdom : MeasurableSet {p : ℝ × E2 | 0 < p.1 ∧ p.1 ≤ 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)
  have hpiece : ∀ k : ℕ, Measurable (fun p : ℝ × E2 ↦
      if 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < p.1 then
        stageSign k * checkerboard ((2 : ℝ) ^ k •
          depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
            (-8 * (2 : ℝ) ^ k) ((2 : ℝ) ^ (-(k : ℤ)) - p.1) p.2)
      else
        stageSign k * checkerboardMid ((2 : ℝ) ^ k •
          depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2
            (-8 * (2 : ℝ) ^ k) (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - p.1) p.2)) := fun k ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_const.mul (measurable_checkerboard.comp
        ((continuous_const_smul ((2 : ℝ) ^ k)).measurable.comp
          ((measurable_depauwTiledFlow _ _ _ _).comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd)))))
      (measurable_const.mul (measurable_checkerboardMid.comp
        ((continuous_const_smul ((2 : ℝ) ^ k)).measurable.comp
          ((measurable_depauwTiledFlow _ _ _ _).comp
            ((measurable_const.sub measurable_fst).prodMk measurable_snd)))))
  exact Measurable.ite hdom
    (measurable_of_countable_pieces (measurable_depauwStage.comp measurable_fst) hpiece)
    measurable_const

/-- For every time $t \in \mathbb{R}$, `depauwField (t, ·)` has weak divergence $0$ on
$\mathbb{R}^2$. -/
theorem hasWeakDivergence_depauwField (t : ℝ) :
    HasWeakDivergence volume (fun x ↦ depauwField (t, x)) 0 := by
  by_cases h : 0 < t ∧ t ≤ 1
  · unfold depauwField; simp only [h, and_self, ↓reduceIte]
    split_ifs
    · exact hasWeakDivergence_depauwTiledField (by positivity) abs_depauwSign1_le
    · exact hasWeakDivergence_depauwTiledField (by positivity) abs_depauwSign2_le
  · convert hasWeakDivergence_zero (E := E2) volume using 1
    ext x; simp [depauwField, h]

private lemma dyadic_quarter_lt (k : ℕ) :
    (2 : ℝ) ^ (-(k + 1 : ℤ)) < 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
  have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
    rw [show (-(k + 1 : ℤ)) = 1 + -(k + 2 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
  linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 2 : ℤ))]

private lemma dyadic_three_quarter_le (k : ℕ) :
    3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 4 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
    rw [show (-(k : ℤ)) = 2 + -(k + 2 : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
  linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 2 : ℤ))]

private lemma depauwField_eq_upper {k : ℕ} {t : ℝ}
    (hlo : 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < t) (hhi : t ≤ (2 : ℝ) ^ (-(k : ℤ))) (x : E2) :
    depauwField (t, x) =
      depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
        (-8 * (2 : ℝ) ^ k) x := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have ht1 : t ≤ 1 := hhi.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hst : depauwStage t = k := depauwStage_eq_of_mem ((dyadic_quarter_lt k).trans hlo) hhi
  simp only [depauwField, ht0, ht1, and_self, ↓reduceIte, hst, hlo]

private lemma depauwField_eq_lower {k : ℕ} {t : ℝ}
    (hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < t) (hhi : t ≤ 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) (x : E2) :
    depauwField (t, x) =
      depauwTiledField ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2 (-8 * (2 : ℝ) ^ k) x := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have hle := hhi.trans (dyadic_three_quarter_le k)
  have ht1 : t ≤ 1 := hle.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hst : depauwStage t = k := depauwStage_eq_of_mem hlo hle
  simp only [depauwField, ht0, ht1, and_self, ↓reduceIte, hst, not_lt.mpr hhi]

private lemma depauwSolution_eq_upper {k : ℕ} {t : ℝ}
    (hlo : 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) < t) (hhi : t ≤ (2 : ℝ) ^ (-(k : ℤ))) (x : E2) :
    depauwSolution (t, x) = stageSign k * checkerboard ((2 : ℝ) ^ k •
      depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
        (-8 * (2 : ℝ) ^ k) ((2 : ℝ) ^ (-(k : ℤ)) - t) x) := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have ht1 : t ≤ 1 := hhi.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hst : depauwStage t = k := depauwStage_eq_of_mem ((dyadic_quarter_lt k).trans hlo) hhi
  simp only [depauwSolution, ht0, ht1, and_self, ↓reduceIte, hst, hlo]

private lemma depauwSolution_eq_lower {k : ℕ} {t : ℝ}
    (hlo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < t) (hhi : t ≤ 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) (x : E2) :
    depauwSolution (t, x) = stageSign k * checkerboardMid ((2 : ℝ) ^ k •
      depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2
        (-8 * (2 : ℝ) ^ k) (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - t) x) := by
  have ht0 : 0 < t := lt_trans (by positivity) hlo
  have hle := hhi.trans (dyadic_three_quarter_le k)
  have ht1 : t ≤ 1 := hle.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hst : depauwStage t = k := depauwStage_eq_of_mem hlo hle
  simp only [depauwSolution, ht0, ht1, and_self, ↓reduceIte, hst, not_lt.mpr hhi]

end DyadicDepauw

/-! ### Section 2: Weak Transport Solution, Non-Uniqueness, and Non-Renormalization -/

section WeakSolution

private lemma pow_two_mul_zpow_neg (k : ℕ) : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
  rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]

private lemma pow_two_mul_zpow_neg_succ (k : ℕ) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 1 : ℤ)) = 1 / 2 := by
  rw [show (-(k + 1 : ℤ)) = -(k : ℤ) + (-1 : ℤ) by omega, zpow_add₀ (by norm_num), ← mul_assoc,
    pow_two_mul_zpow_neg, one_mul]; norm_num

private lemma pow_two_mul_zpow_neg_add_two (k : ℕ) :
    (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 2 : ℤ)) = 1 / 4 := by
  rw [show (-(k + 2 : ℤ)) = -(k : ℤ) + (-2 : ℤ) by omega, zpow_add₀ (by norm_num), ← mul_assoc,
    pow_two_mul_zpow_neg, one_mul]; norm_num

private lemma int_even_iff_mod_two (z : ℤ) : Even z ↔ z % 2 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩; omega
  · intro h; exact ⟨z / 2, by omega⟩

private lemma dyadic_grid_ae (k : ℕ) :
    ∀ᵐ x : E2 ∂volume,
      (∀ z : ℤ, (2 : ℝ) ^ (k + 1) * x 0 ≠ (z : ℝ)) ∧
      (∀ z : ℤ, (2 : ℝ) ^ (k + 1) * x 1 ≠ (z : ℝ)) := by
  set U : Set E2 := (⋃ z : ℤ, {x : E2 | x 0 = (z : ℝ) / (2 : ℝ) ^ (k + 1)}) ∪
      (⋃ z : ℤ, {x : E2 | x 1 = (z : ℝ) / (2 : ℝ) ^ (k + 1)})
  have hun : volume U = 0 := measure_union_null
    (measure_iUnion_null fun _ ↦ volume_coord_eq_zero_e2 0 _)
    (measure_iUnion_null fun _ ↦ volume_coord_eq_zero_e2 1 _)
  have hae : ∀ᵐ x : E2 ∂volume, x ∉ U :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hun)
  filter_upwards [hae] with x hx
  have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  refine ⟨fun z heq ↦ hx (Or.inl (Set.mem_iUnion.mpr ⟨z, ?_⟩)),
          fun z heq ↦ hx (Or.inr (Set.mem_iUnion.mpr ⟨z, ?_⟩))⟩
  · change x 0 = (z : ℝ) / (2 : ℝ) ^ (k + 1); exact eq_div_of_mul_eq hp.ne' (by linarith)
  · change x 1 = (z : ℝ) / (2 : ℝ) ^ (k + 1); exact eq_div_of_mul_eq hp.ne' (by linarith)

private lemma checkerboard_step1_ae (k : ℕ) :
    (fun x : E2 ↦ checkerboard ((2 : ℝ) ^ k •
      depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) (dyadicOrigin1 k) depauwSign1
        (-8 * (2 : ℝ) ^ k) ((2 : ℝ) ^ (-(k : ℤ)) - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) x)) =ᵐ[volume]
    (fun x : E2 ↦ checkerboardMid ((2 : ℝ) ^ k • x)) := by
  filter_upwards [dyadic_grid_ae k] with x ⟨hx0, hx1⟩
  set L : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hL : 0 < L := by positivity
  have h2L : (2 : ℝ) ^ k * L = 1 := pow_two_mul_zpow_neg k
  have ho0 : dyadicOrigin1 k 0 = 0 := rfl
  have ho1 : dyadicOrigin1 k 1 = -(2 : ℝ) ^ (-(k + 1 : ℤ)) := rfl
  set m : ℤ := depauwTileIdx0 L (dyadicOrigin1 k) x
  set n : ℤ := depauwTileIdx1 L (dyadicOrigin1 k) x
  set y : E2 := depauwTileLoc L (dyadicOrigin1 k) x
  have hdiv0 : (x 0 - dyadicOrigin1 k 0) / L = (2 : ℝ) ^ k * x 0 := by
    rw [ho0, sub_zero, div_eq_iff hL.ne', mul_right_comm, h2L, one_mul]
  have hdiv1 : (x 1 - dyadicOrigin1 k 1) / L = (2 : ℝ) ^ k * x 1 + 1 / 2 := by
    rw [ho1, sub_neg_eq_add, div_eq_iff hL.ne', add_mul, mul_right_comm, h2L, one_mul,
      show (1 / 2 : ℝ) * L = (2 : ℝ) ^ (-(k + 1 : ℤ)) by
        dsimp only [L]; rw [show (-(k + 1 : ℤ)) = -(k : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ (by norm_num)]; norm_num; ring]
  have hy0 : y 0 = (2 : ℝ) ^ k * x 0 - (m : ℝ) - 1 / 2 := by
    simp only [y, depauwTileLoc_apply_zero, hdiv0, m]
  have hy1 : y 1 = (2 : ℝ) ^ k * x 1 - (n : ℝ) := by
    change (x 1 - dyadicOrigin1 k 1) / L - (n : ℝ) - 1 / 2 = _; rw [hdiv1]; ring
  have hy0_abs : |y 0| < 1 / 2 := by
    have hfl : (m : ℝ) ≤ (2 : ℝ) ^ k * x 0 := by rw [← hdiv0]; exact Int.floor_le _
    have hlt : (2 : ℝ) ^ k * x 0 < (m : ℝ) + 1 := by rw [← hdiv0]; exact Int.lt_floor_add_one _
    have hne : (2 : ℝ) ^ k * x 0 ≠ (m : ℝ) := fun heq ↦
      hx0 (2 * m) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, heq]; push_cast; ring)
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hfl hne.symm], by linarith⟩
  have hy1_abs : |y 1| < 1 / 2 := by
    have hfl : (n : ℝ) ≤ (2 : ℝ) ^ k * x 1 + 1 / 2 := by rw [← hdiv1]; exact Int.floor_le _
    have hlt : (2 : ℝ) ^ k * x 1 + 1 / 2 < (n : ℝ) + 1 := by
      rw [← hdiv1]; exact Int.lt_floor_add_one _
    have hne : (2 : ℝ) ^ k * x 1 + 1 / 2 ≠ (n : ℝ) := fun heq ↦
      hx1 (2 * n - 1) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]; push_cast; linarith)
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hfl hne.symm], by linarith⟩
  have hy0_ne : y 0 ≠ 0 := fun h0 ↦
    hx0 (2 * m + 1) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]; push_cast; linarith)
  have hmax : max |y 0| |y 1| ≤ 1 / 2 := max_le hy0_abs.le hy1_abs.le
  have hdt : (-8 * (2 : ℝ) ^ k) * (L - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) = -2 := by
    rw [mul_sub, show -8 * (2 : ℝ) ^ k * L = -8 * ((2 : ℝ) ^ k * L) by ring, h2L,
      show -8 * (2 : ℝ) ^ k * (3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) =
        -24 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 2 : ℤ))) by ring,
      pow_two_mul_zpow_neg_add_two]; norm_num
  have hfl_eq : depauwTiledFlow L (dyadicOrigin1 k) depauwSign1 (-8 * (2 : ℝ) ^ k)
      (L - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) x =
      depauwTileAff L (dyadicOrigin1 k) m n (depauwUnitFlow (depauwSign1 m n * (-2)) y) := by
    rw [depauwTiledFlow_def, mul_assoc, hdt]
  rw [hfl_eq]
  have hscale : ∀ z : E2, ((2 : ℝ) ^ k • depauwTileAff L (dyadicOrigin1 k) m n z) 0 =
      (m : ℝ) + 1 / 2 + z 0 ∧
      ((2 : ℝ) ^ k • depauwTileAff L (dyadicOrigin1 k) m n z) 1 = (n : ℝ) + z 1 := fun z ↦ by
    refine ⟨?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, depauwTileAff_apply_zero, ho0, zero_add]
      rw [mul_left_comm, h2L, mul_one]
    · simp only [PiLp.smul_apply, smul_eq_mul, depauwTileAff_apply_one, ho1, mul_add, mul_neg,
        pow_two_mul_zpow_neg_succ, mul_left_comm ((2 : ℝ) ^ k) _ L, h2L, mul_one]; ring
  have hmid1 : ⌊((2 : ℝ) ^ k • x) 1 + 1 / 2⌋ = n := Int.floor_eq_iff.mpr
    ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; linarith [(abs_lt.mp hy1_abs).1],
     by simp only [PiLp.smul_apply, smul_eq_mul]; linarith [(abs_lt.mp hy1_abs).2]⟩
  have hmid0_lt : y 0 < 0 → ⌊2 * ((2 : ℝ) ^ k • x) 0⌋ = 2 * m := fun hlt ↦ Int.floor_eq_iff.mpr
    ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; linarith [(abs_lt.mp hy0_abs).1],
     by simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; linarith⟩
  have hmid0_gt : 0 < y 0 → ⌊2 * ((2 : ℝ) ^ k • x) 0⌋ = 2 * m + 1 := fun hgt ↦ Int.floor_eq_iff.mpr
    ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; linarith,
     by simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; linarith [(abs_lt.mp hy0_abs).2]⟩
  have hiff : ∀ a b : ℤ, (Even a ↔ Even b) →
      (if Even a then (1 : ℝ) else -1) = if Even b then 1 else -1 := fun _ _ h ↦ by simp [h]
  by_cases hm : Even m
  · have hrot : depauwUnitFlow (depauwSign1 m n * (-2)) y = e2Mk (y 1) (-y 0) := by
      simp only [depauwSign1, hm, ↓reduceIte, one_mul]; exact depauwUnitFlow_neg_two hmax
    rw [hrot]
    set P : E2 := (2 : ℝ) ^ k • depauwTileAff L (dyadicOrigin1 k) m n (e2Mk (y 1) (-y 0))
    have h0' : ⌊P 0⌋ = m := by
      rw [(hscale _).1, e2Mk_apply_zero]
      exact Int.floor_eq_iff.mpr
        ⟨by linarith [(abs_lt.mp hy1_abs).1], by linarith [(abs_lt.mp hy1_abs).2]⟩
    rcases lt_or_gt_of_ne hy0_ne with hlt | hgt
    · have h1' : ⌊P 1⌋ = n := by
        rw [(hscale _).2, e2Mk_apply_one]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith [(abs_lt.mp hy0_abs).1]⟩
      unfold checkerboard checkerboardMid; rw [h0', h1', hmid0_lt hlt, hmid1]
      exact hiff _ _ (by rw [int_even_iff_mod_two] at hm ⊢; rw [int_even_iff_mod_two]; omega)
    · have h1' : ⌊P 1⌋ = n - 1 := by
        rw [(hscale _).2, e2Mk_apply_one]
        exact Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [(abs_lt.mp hy0_abs).2], by push_cast; linarith⟩
      unfold checkerboard checkerboardMid; rw [h0', h1', hmid0_gt hgt, hmid1]
      exact hiff _ _ (by rw [int_even_iff_mod_two] at hm ⊢; rw [int_even_iff_mod_two]; omega)
  · have hrot : depauwUnitFlow (depauwSign1 m n * (-2)) y = e2Mk (-y 1) (y 0) := by
      simp only [depauwSign1, hm, ↓reduceIte, neg_one_mul, neg_neg]
      exact depauwUnitFlow_two hmax
    rw [hrot]
    set Q : E2 := (2 : ℝ) ^ k • depauwTileAff L (dyadicOrigin1 k) m n (e2Mk (-y 1) (y 0))
    have h0' : ⌊Q 0⌋ = m := by
      rw [(hscale _).1, e2Mk_apply_zero]
      exact Int.floor_eq_iff.mpr
        ⟨by linarith [(abs_lt.mp hy1_abs).2], by linarith [(abs_lt.mp hy1_abs).1]⟩
    rcases lt_or_gt_of_ne hy0_ne with hlt | hgt
    · have h1' : ⌊Q 1⌋ = n - 1 := by
        rw [(hscale _).2, e2Mk_apply_one]
        exact Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith [(abs_lt.mp hy0_abs).1], by push_cast; linarith⟩
      unfold checkerboard checkerboardMid; rw [h0', h1', hmid0_lt hlt, hmid1]
      exact hiff _ _ (by rw [int_even_iff_mod_two] at hm ⊢; rw [int_even_iff_mod_two]; omega)
    · have h1' : ⌊Q 1⌋ = n := by
        rw [(hscale _).2, e2Mk_apply_one]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith [(abs_lt.mp hy0_abs).2]⟩
      unfold checkerboard checkerboardMid; rw [h0', h1', hmid0_gt hgt, hmid1]
      exact hiff _ _ (by rw [int_even_iff_mod_two] at hm ⊢; rw [int_even_iff_mod_two]; omega)

private lemma checkerboard_step2_ae (k : ℕ) :
    (fun x : E2 ↦ checkerboardMid ((2 : ℝ) ^ k •
      depauwTiledFlow ((2 : ℝ) ^ (-(k : ℤ))) 0 depauwSign2 (-8 * (2 : ℝ) ^ k)
        (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - (2 : ℝ) ^ (-(k + 1 : ℤ))) x)) =ᵐ[volume]
    (fun x : E2 ↦ -checkerboard ((2 : ℝ) ^ (k + 1) • x)) := by
  filter_upwards [dyadic_grid_ae k] with x ⟨hx0, hx1⟩
  set L : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hL : 0 < L := by positivity
  have h2L : (2 : ℝ) ^ k * L = 1 := pow_two_mul_zpow_neg k
  set m : ℤ := depauwTileIdx0 L 0 x
  set n : ℤ := depauwTileIdx1 L 0 x
  set y : E2 := depauwTileLoc L 0 x
  have hdiv0 : (x 0 - (0 : E2) 0) / L = (2 : ℝ) ^ k * x 0 := by
    simp only [PiLp.zero_apply, sub_zero]; rw [div_eq_iff hL.ne', mul_right_comm, h2L, one_mul]
  have hdiv1 : (x 1 - (0 : E2) 1) / L = (2 : ℝ) ^ k * x 1 := by
    simp only [PiLp.zero_apply, sub_zero]; rw [div_eq_iff hL.ne', mul_right_comm, h2L, one_mul]
  have hy0 : y 0 = (2 : ℝ) ^ k * x 0 - (m : ℝ) - 1 / 2 := by
    change (x 0 - (0 : E2) 0) / L - (m : ℝ) - 1 / 2 = _; rw [hdiv0]
  have hy1 : y 1 = (2 : ℝ) ^ k * x 1 - (n : ℝ) - 1 / 2 := by
    change (x 1 - (0 : E2) 1) / L - (n : ℝ) - 1 / 2 = _; rw [hdiv1]
  have hy0_abs : |y 0| < 1 / 2 := by
    have hfl : (m : ℝ) ≤ (2 : ℝ) ^ k * x 0 := by rw [← hdiv0]; exact Int.floor_le _
    have hlt : (2 : ℝ) ^ k * x 0 < (m : ℝ) + 1 := by rw [← hdiv0]; exact Int.lt_floor_add_one _
    have hne : (2 : ℝ) ^ k * x 0 ≠ (m : ℝ) := fun heq ↦
      hx0 (2 * m) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, heq]; push_cast; ring)
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hfl hne.symm], by linarith⟩
  have hy1_abs : |y 1| < 1 / 2 := by
    have hfl : (n : ℝ) ≤ (2 : ℝ) ^ k * x 1 := by rw [← hdiv1]; exact Int.floor_le _
    have hlt : (2 : ℝ) ^ k * x 1 < (n : ℝ) + 1 := by rw [← hdiv1]; exact Int.lt_floor_add_one _
    have hne : (2 : ℝ) ^ k * x 1 ≠ (n : ℝ) := fun heq ↦
      hx1 (2 * n) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, heq]; push_cast; ring)
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hfl hne.symm], by linarith⟩
  have hy0_ne : y 0 ≠ 0 := fun h0 ↦
    hx0 (2 * m + 1) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]; push_cast; linarith)
  have hy1_ne : y 1 ≠ 0 := fun h0 ↦
    hx1 (2 * n + 1) (by rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]; push_cast; linarith)
  have hmax : max |y 0| |y 1| ≤ 1 / 2 := max_le hy0_abs.le hy1_abs.le
  have hdt : (-8 * (2 : ℝ) ^ k) *
      (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - (2 : ℝ) ^ (-(k + 1 : ℤ))) = -2 := by
    rw [mul_sub,
      show -8 * (2 : ℝ) ^ k * (3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) =
        -24 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 2 : ℤ))) by ring,
      pow_two_mul_zpow_neg_add_two,
      show -8 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 1 : ℤ)) =
        -8 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 1 : ℤ))) by ring,
      pow_two_mul_zpow_neg_succ]; norm_num
  have hfl_eq : depauwTiledFlow L 0 depauwSign2 (-8 * (2 : ℝ) ^ k)
      (3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - (2 : ℝ) ^ (-(k + 1 : ℤ))) x =
      depauwTileAff L 0 m n (depauwUnitFlow (depauwSign2 m n * (-2)) y) := by
    rw [depauwTiledFlow_def, mul_assoc, hdt]
  rw [hfl_eq]
  have hscale : ∀ z : E2, ((2 : ℝ) ^ k • depauwTileAff L 0 m n z) 0 = (m : ℝ) + 1 / 2 + z 0 ∧
      ((2 : ℝ) ^ k • depauwTileAff L 0 m n z) 1 = (n : ℝ) + 1 / 2 + z 1 := fun z ↦ by
    refine ⟨?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, depauwTileAff_apply_zero, PiLp.zero_apply, zero_add]
      rw [mul_left_comm, h2L, mul_one]
    · simp only [PiLp.smul_apply, smul_eq_mul, depauwTileAff_apply_one, PiLp.zero_apply, zero_add]
      rw [mul_left_comm, h2L, mul_one]
  have hfl2x : ∀ (c : ℝ) (z : ℤ) (w : ℝ), w = c - (z : ℝ) - 1 / 2 → |w| < 1 / 2 → w ≠ 0 →
      ⌊2 * c⌋ = if w < 0 then 2 * z else 2 * z + 1 := fun c z w hw habs hne ↦ by
    split_ifs with hlt
    · exact Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [(abs_lt.mp habs).1], by push_cast; linarith⟩
    · have hgt : 0 < w := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith [(abs_lt.mp habs).2]⟩
  have hfl_x0 : ⌊((2 : ℝ) ^ (k + 1) • x) 0⌋ = if y 0 < 0 then 2 * m else 2 * m + 1 := by
    simpa only [PiLp.smul_apply, smul_eq_mul, pow_succ, mul_comm _ (2 : ℝ), mul_assoc] using
      hfl2x ((2 : ℝ) ^ k * x 0) m (y 0) hy0 hy0_abs hy0_ne
  have hfl_x1 : ⌊((2 : ℝ) ^ (k + 1) • x) 1⌋ = if y 1 < 0 then 2 * n else 2 * n + 1 := by
    simpa only [PiLp.smul_apply, smul_eq_mul, pow_succ, mul_comm _ (2 : ℝ), mul_assoc] using
      hfl2x ((2 : ℝ) ^ k * x 1) n (y 1) hy1 hy1_abs hy1_ne
  have hfl_shift : ∀ (z : ℤ) (w : ℝ), |w| < 1 / 2 → w ≠ 0 →
      ⌊(z : ℝ) + 1 / 2 + w + 1 / 2⌋ = if w < 0 then z else z + 1 := fun z w habs hne ↦ by
    split_ifs with hlt
    · exact Int.floor_eq_iff.mpr ⟨by linarith [(abs_lt.mp habs).1], by linarith⟩
    · have hgt : 0 < w := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith [(abs_lt.mp habs).2]⟩
  have hpar : ∀ (a b : ℤ), (Even a ↔ ¬ Even b) →
      (if Even a then (1 : ℝ) else -1) = -(if Even b then (1 : ℝ) else -1) := fun a b h ↦ by
    by_cases hb : Even b <;> simp [h, hb]
  by_cases hn : Even n
  · have hrot : depauwUnitFlow (depauwSign2 m n * (-2)) y = e2Mk (y 1) (-y 0) := by
      simp only [depauwSign2, hn, ↓reduceIte, one_mul]; exact depauwUnitFlow_neg_two hmax
    rw [hrot]
    have h0' : ⌊2 * ((2 : ℝ) ^ k • depauwTileAff L 0 m n (e2Mk (y 1) (-y 0))) 0⌋ =
        if y 1 < 0 then 2 * m else 2 * m + 1 := by
      rw [(hscale _).1, e2Mk_apply_zero]
      exact hfl2x ((m : ℝ) + 1 / 2 + y 1) m (y 1) (by ring) hy1_abs hy1_ne
    have h1' : ⌊((2 : ℝ) ^ k • depauwTileAff L 0 m n (e2Mk (y 1) (-y 0))) 1 + 1 / 2⌋ =
        if 0 < y 0 then n else n + 1 := by
      rw [(hscale _).2, e2Mk_apply_one]
      have := hfl_shift n (-y 0) (by simpa using hy0_abs) (neg_ne_zero.mpr hy0_ne)
      simpa only [neg_lt_zero] using this
    unfold checkerboardMid checkerboard; rw [h0', h1', hfl_x0, hfl_x1]
    apply hpar; rw [int_even_iff_mod_two] at hn
    rcases lt_or_gt_of_ne hy0_ne with h0 | h0 <;> rcases lt_or_gt_of_ne hy1_ne with h1 | h1 <;>
      simp only [h0, h1, not_lt.mpr h0.le, not_lt.mpr h1.le, ↓reduceIte, int_even_iff_mod_two] <;>
      omega
  · have hrot : depauwUnitFlow (depauwSign2 m n * (-2)) y = y := by
      simp only [depauwSign2, hn, ↓reduceIte, zero_mul]; exact depauwUnitFlow_zero y
    rw [hrot]
    have h0' : ⌊2 * ((2 : ℝ) ^ k • depauwTileAff L 0 m n y) 0⌋ =
        if y 0 < 0 then 2 * m else 2 * m + 1 := by
      rw [(hscale _).1]
      exact hfl2x ((m : ℝ) + 1 / 2 + y 0) m (y 0) (by ring) hy0_abs hy0_ne
    have h1' : ⌊((2 : ℝ) ^ k • depauwTileAff L 0 m n y) 1 + 1 / 2⌋ =
        if y 1 < 0 then n else n + 1 := by
      rw [(hscale _).2]; exact hfl_shift n (y 1) hy1_abs hy1_ne
    unfold checkerboardMid checkerboard; rw [h0', h1', hfl_x0, hfl_x1]
    apply hpar; rw [int_even_iff_mod_two] at hn
    rcases lt_or_gt_of_ne hy0_ne with h0 | h0 <;> rcases lt_or_gt_of_ne hy1_ne with h1 | h1 <;>
      simp only [h0, h1, not_lt.mpr h0.le, not_lt.mpr h1.le, ↓reduceIte, int_even_iff_mod_two] <;>
      omega

private lemma depauw_stage_slab_eq (φ : 𝓓(transportTestDomain (E := E2) 1, ℝ)) (k : ℕ) :
    ∫ t in Set.Ioo ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ))),
      ∫ x : E2, depauwSolution (t, x) *
        (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
          ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
      (∫ x : E2, stageSign k * checkerboard ((2 : ℝ) ^ k • x) *
        (φ : ℝ × E2 → ℝ) ((2 : ℝ) ^ (-(k : ℤ)), x)) -
      ∫ x : E2, stageSign (k + 1) * checkerboard ((2 : ℝ) ^ (k + 1) • x) *
        (φ : ℝ × E2 → ℝ) ((2 : ℝ) ^ (-(k + 1 : ℤ)), x) := by
  set t₀ : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  set tm : ℝ := 3 * (2 : ℝ) ^ (-(k + 2 : ℤ))
  set t₁ : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have ht0m : t₀ < tm := by
    have hpow : t₀ = 2 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
      simp only [t₀]; rw [show (-(k + 1 : ℤ)) = 1 + -(k + 2 : ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_one]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 2 : ℤ))]
  have htm1 : tm < t₁ := by
    have hpow : t₁ = 4 * (2 : ℝ) ^ (-(k + 2 : ℤ)) := by
      simp only [t₁]; rw [show (-(k : ℤ)) = 2 + -(k + 2 : ℤ) by omega, zpow_add₀ (by norm_num)]
      norm_num
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 2 : ℤ))]
  obtain ⟨R, hR⟩ := (φ.hasCompactSupport.image continuous_snd).isBounded.subset_closedBall (0 : E2)
  have hφ_supp : ∀ t : ℝ, ∀ x : E2, max R 0 < max |x 0| |x 1| → (φ : ℝ × E2 → ℝ) (t, x) = 0 :=
    fun t x hx ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hxb := hR ⟨(t, x), hmem, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at hxb
      have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
      linarith [max_le h0 h1, le_max_left R 0]
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ × E2 → ℝ) := φ.contDiff.of_le (by simp)
  have hup := depauwTiled_slab_transport_eq (a := tm) (b := t₁) (L := t₁) (o := dyadicOrigin1 k)
    (σ := depauwSign1) (α := -8 * (2 : ℝ) ^ k) (Cg := 1) (R := max R 0) htm1.le
    (by positivity) abs_depauwSign1_le
    (g := fun x ↦ stageSign k * checkerboard ((2 : ℝ) ^ k • x))
    (measurable_const.mul
      (measurable_checkerboard.comp (continuous_const_smul ((2 : ℝ) ^ k)).measurable))
    (fun x ↦ by rw [abs_mul, abs_stageSign, abs_checkerboard, mul_one]) hφ_cd
    (fun t _ x hx ↦ hφ_supp t x hx)
  have hlo := depauwTiled_slab_transport_eq (a := t₀) (b := tm) (L := t₁) (o := 0)
    (σ := depauwSign2) (α := -8 * (2 : ℝ) ^ k) (Cg := 1) (R := max R 0) ht0m.le
    (by positivity) abs_depauwSign2_le
    (g := fun x ↦ stageSign k * checkerboardMid ((2 : ℝ) ^ k • x))
    (measurable_const.mul
      (measurable_checkerboardMid.comp (continuous_const_smul ((2 : ℝ) ^ k)).measurable))
    (fun x ↦ by rw [abs_mul, abs_stageSign, abs_checkerboardMid, mul_one]) hφ_cd
    (fun t _ x hx ↦ hφ_supp t x hx)
  have hup_eq : ∫ t in Set.Ioo tm t₁, ∫ x : E2, depauwSolution (t, x) *
      (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
        ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
      (∫ x : E2, stageSign k * checkerboard ((2 : ℝ) ^ k • x) * (φ : ℝ × E2 → ℝ) (t₁, x)) -
      ∫ x : E2, stageSign k * checkerboardMid ((2 : ℝ) ^ k • x) * (φ : ℝ × E2 → ℝ) (tm, x) := by
    have hrew : ∫ t in Set.Ioo tm t₁, ∫ x : E2, depauwSolution (t, x) *
        (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
          ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
        ∫ t in Set.Ioo tm t₁, ∫ x : E2, stageSign k * checkerboard ((2 : ℝ) ^ k •
          depauwTiledFlow t₁ (dyadicOrigin1 k) depauwSign1 (-8 * (2 : ℝ) ^ k) (t₁ - t) x) *
          (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
            ⟪depauwTiledField t₁ (dyadicOrigin1 k) depauwSign1 (-8 * (2 : ℝ) ^ k) x,
              ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        simp_rw [depauwSolution_eq_upper ht.1 ht.2.le, depauwField_eq_upper ht.1 ht.2.le]; rfl
    rw [hrew, hup]; congr 1
    refine integral_congr_ae ((checkerboard_step1_ae k).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [hx]
  have hlo_eq : ∫ t in Set.Ioo t₀ tm, ∫ x : E2, depauwSolution (t, x) *
      (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
        ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
      (∫ x : E2, stageSign k * checkerboardMid ((2 : ℝ) ^ k • x) * (φ : ℝ × E2 → ℝ) (tm, x)) -
      ∫ x : E2, stageSign (k + 1) * checkerboard ((2 : ℝ) ^ (k + 1) • x) *
        (φ : ℝ × E2 → ℝ) (t₀, x) := by
    have hrew : ∫ t in Set.Ioo t₀ tm, ∫ x : E2, depauwSolution (t, x) *
        (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
          ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
        ∫ t in Set.Ioo t₀ tm, ∫ x : E2, stageSign k * checkerboardMid ((2 : ℝ) ^ k •
          depauwTiledFlow t₁ 0 depauwSign2 (-8 * (2 : ℝ) ^ k) (tm - t) x) *
          (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
            ⟪depauwTiledField t₁ 0 depauwSign2 (-8 * (2 : ℝ) ^ k) x,
              ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        simp_rw [depauwSolution_eq_lower ht.1 ht.2.le, depauwField_eq_lower ht.1 ht.2.le]; rfl
    rw [hrew, hlo]; congr 1
    refine integral_congr_ae ((checkerboard_step2_ae k).mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [hx, stageSign_succ]; ring
  set F : ℝ → ℝ := fun t ↦ ∫ x : E2, depauwSolution (t, x) *
    (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
      ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ)
  have hint : IntegrableOn F (Set.Ioo t₀ t₁) volume := by
    obtain ⟨_, hdt_cont, _, hgrad_cont⟩ := contDiff_spacetime_derivs_e2 hφ_cd
    have hK := φ.hasCompactSupport
    obtain ⟨Mdt, hMdt⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
    obtain ⟨Mgr, hMgr⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
    have hFm : Measurable (fun p : ℝ × E2 ↦ depauwSolution p *
        (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1 +
          ⟪depauwField p, ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2⟫_ℝ)) :=
      measurable_depauwSolution.mul (hdt_cont.measurable.add
        (continuous_inner.measurable.comp (measurable_depauwField.prodMk hgrad_cont.measurable)))
    have hsupp : ∀ p : ℝ × E2, p ∉ tsupport (φ : ℝ × E2 → ℝ) →
        deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1 = 0 ∧
        ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2 = 0 := fun p hp ↦ by
      have h1 : (fun s : ℝ ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      have h2 : (fun z : E2 ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      exact ⟨by rw [h1.deriv_eq]; simp, by simp [gradient, h2.fderiv_eq]⟩
    set B : Set E2 := Metric.closedBall 0 (max R 0)
    have hB_fin : volume B < ∞ := (isCompact_closedBall (0 : E2) (max R 0)).measure_lt_top
    set C0 : ℝ := max Mdt 0 + 4 * max Mgr 0
    refine integrableOn_Ioo_of_bound (C := C0 * volume.real B)
      hFm.stronglyMeasurable.integral_prod_right'.measurable fun t _ ↦ ?_
    rw [← Real.norm_eq_abs]
    have hF_eq : F t = ∫ x in B, depauwSolution (t, x) *
        (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
          ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : (t, x) ∉ tsupport (φ : ℝ × E2 → ℝ) := fun hmem ↦ hx <| by
          have hxb := hR ⟨(t, x), hmem, rfl⟩
          exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hxb).trans (le_max_left R 0))
        obtain ⟨h1, h2⟩ := hsupp (t, x) hnot; simp [h1, h2]).symm
    rw [hF_eq]
    refine norm_setIntegral_le_of_norm_le_const (hs := hB_fin) (C := C0) fun x _ ↦ ?_
    by_cases hp : (t, x) ∈ tsupport (φ : ℝ × E2 → ℝ)
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t| ≤ max Mdt 0 :=
        (by simpa [Real.norm_eq_abs] using hMdt _ hp :
          |deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t| ≤ Mdt).trans (le_max_left _ _)
      have h2 : |⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ| ≤
          4 * max Mgr 0 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_depauwField_le _)
          ((hMgr _ hp).trans (le_max_left _ _)) (norm_nonneg _) (by norm_num))
      exact (mul_le_mul (abs_depauwSolution_le_one _) ((abs_add_le _ _).trans (add_le_add h1 h2))
        (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · obtain ⟨h1, h2⟩ := hsupp (t, x) hp
      simp only [h1, h2, inner_zero_right, add_zero, mul_zero, norm_zero]
      exact add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (le_max_right _ _))
  have hsplit : ∫ t in Set.Ioo t₀ t₁, F t =
      (∫ t in Set.Ioo t₀ tm, F t) + ∫ t in Set.Ioo tm t₁, F t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc ht0m.le htm1.le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint.mono_set (Set.Ioo_subset_Ioo_right htm1.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)
        ((hint.mono_set (Set.Ioo_subset_Ioo_left ht0m.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)]
  change ∫ t in Set.Ioo t₀ t₁, F t = _
  rw [hsplit, hlo_eq, hup_eq]; ring

private lemma tendsto_checkerboard_integral (φ : 𝓓(transportTestDomain (E := E2) 1, ℝ)) :
    Tendsto (fun K : ℕ ↦
      ∫ x : E2, stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
        (φ : ℝ × E2 → ℝ) ((2 : ℝ) ^ (-(K : ℤ)), x)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := (φ.hasCompactSupport.image continuous_snd).isBounded.subset_closedBall (0 : E2)
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ × E2 → ℝ) := φ.contDiff.of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ (φ : ℝ × E2 → ℝ)) := hφ_cd.continuous_fderiv one_ne_zero
  obtain ⟨L, hL⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hfd_cont.continuousOn
  have hLip : ∀ p q : ℝ × E2, ‖(φ : ℝ × E2 → ℝ) p - (φ : ℝ × E2 → ℝ) q‖ ≤
      max L 0 * ‖p - q‖ := fun p q ↦
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := (φ : ℝ × E2 → ℝ)) (f' := fderiv ℝ (φ : ℝ × E2 → ℝ)) (s := Set.univ) (C := max L 0)
      (fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun x _ ↦ by
        by_cases hx : x ∈ tsupport (φ : ℝ × E2 → ℝ)
        · exact (hL x hx).trans (le_max_left _ _)
        · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]; exact le_max_right _ _)
      convex_univ (Set.mem_univ q) (Set.mem_univ p)
  set B : Set E2 := Metric.closedBall 0 (max R 0 + 1)
  have hB_fin : volume B < ∞ := (isCompact_closedBall (0 : E2) (max R 0 + 1)).measure_lt_top
  have hbd : ∀ K : ℕ,
      |∫ x : E2, stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
        (φ : ℝ × E2 → ℝ) ((2 : ℝ) ^ (-(K : ℤ)), x)| ≤
      (1 / 2) * max L 0 * volume.real B * (2 : ℝ) ^ (-(K : ℤ)) := fun K ↦ by
    set hK : E2 := e2Mk ((2 : ℝ) ^ (-(K : ℤ))) 0
    have hhK_norm : ‖hK‖ = (2 : ℝ) ^ (-(K : ℤ)) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [hK, e2Mk]
    have hflip : ∀ x : E2, checkerboard ((2 : ℝ) ^ K • (x + hK)) =
        -checkerboard ((2 : ℝ) ^ K • x) := fun x ↦ by
      have h0 : ((2 : ℝ) ^ K • (x + hK)) 0 = ((2 : ℝ) ^ K • x) 0 + 1 := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hK, e2Mk_apply_zero, mul_add,
          pow_two_mul_zpow_neg]
      have h1 : ((2 : ℝ) ^ K • (x + hK)) 1 = ((2 : ℝ) ^ K • x) 1 := by simp [hK, e2Mk]
      unfold checkerboard; rw [h0, h1, Int.floor_add_one, add_right_comm]
      set z : ℤ := ⌊((2 : ℝ) ^ K • x) 0⌋ + ⌊((2 : ℝ) ^ K • x) 1⌋
      have hz : Even (z + 1) ↔ ¬ Even z := by rw [int_even_iff_mod_two, int_even_iff_mod_two]; omega
      by_cases h : Even z <;> simp [hz, h]
    set tK : ℝ := (2 : ℝ) ^ (-(K : ℤ))
    let f₁ : E2 → ℝ := fun x ↦ stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
      (φ : ℝ × E2 → ℝ) (tK, x)
    let f₂ : E2 → ℝ := fun x ↦ stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
      (φ : ℝ × E2 → ℝ) (tK, x + hK)
    have hf2_eq : f₂ = fun x ↦ -f₁ (x + hK) := funext fun x ↦ by simp only [f₁, f₂, hflip]; ring
    have hshift : ∫ x : E2, f₁ x = -∫ x : E2, f₂ x := by
      rw [hf2_eq, integral_neg, integral_add_right_eq_self f₁ hK, neg_neg]
    have hint1 : Integrable f₁ volume := by
      have hφt : Continuous (fun x : E2 ↦ (φ : ℝ × E2 → ℝ) (tK, x)) :=
        φ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
      have hcs : HasCompactSupport (fun x : E2 ↦ (φ : ℝ × E2 → ℝ) (tK, x)) :=
        HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_snd)
          fun x hx ↦ ⟨(tK, x), subset_tsupport _ hx, rfl⟩
      refine Integrable.mono' (hφt.integrable_of_hasCompactSupport hcs).norm
        ((measurable_const.mul (measurable_checkerboard.comp
          (continuous_const_smul ((2 : ℝ) ^ K)).measurable)).mul
          hφt.measurable).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_stageSign, abs_checkerboard, one_mul,
            one_mul, Real.norm_eq_abs])
    have hint2 : Integrable f₂ volume := by rw [hf2_eq]; exact (hint1.comp_add_right hK).neg
    have h2eq : 2 * ∫ x : E2, f₁ x = ∫ x : E2, (f₁ x - f₂ x) := by
      rw [integral_sub hint1 hint2]; linarith
    have hsupp_diff : ∀ x : E2, x ∉ B → f₁ x - f₂ x = 0 := fun x hx ↦ by
      have h1 : (φ : ℝ × E2 → ℝ) (tK, x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR ⟨(tK, x), hmem, rfl⟩)).trans
          (by linarith [le_max_left R 0])))
      have h2 : (φ : ℝ × E2 → ℝ) (tK, x + hK) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx <| Metric.mem_closedBall.mpr <| by
          have hxb := Metric.mem_closedBall.mp (hR ⟨(tK, x + hK), hmem, rfl⟩)
          rw [dist_zero_right] at hxb ⊢
          have hhK1 : ‖hK‖ ≤ 1 :=
            hhK_norm.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
          have htri : ‖x‖ ≤ ‖x + hK‖ + ‖hK‖ := by
            calc ‖x‖ = ‖(x + hK) - hK‖ := by simp
              _ ≤ ‖x + hK‖ + ‖hK‖ := norm_sub_le _ _
          linarith [le_max_left R 0]
      simp [f₁, f₂, h1, h2]
    have hB_eq : ∫ x : E2, (f₁ x - f₂ x) = ∫ x in B, (f₁ x - f₂ x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff).symm
    have hnorm_le : |2 * ∫ x : E2, f₁ x| ≤ max L 0 * tK * volume.real B := by
      rw [h2eq, hB_eq, ← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const (hs := hB_fin) (C := max L 0 * tK) fun x _ ↦ ?_
      rw [show f₁ x - f₂ x = stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
        ((φ : ℝ × E2 → ℝ) (tK, x) - (φ : ℝ × E2 → ℝ) (tK, x + hK)) by simp only [f₁, f₂]; ring,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_stageSign, abs_checkerboard, one_mul, one_mul,
        ← Real.norm_eq_abs]
      refine (hLip (tK, x) (tK, x + hK)).trans ?_
      have hdn : ‖((tK, x) : ℝ × E2) - (tK, x + hK)‖ = tK := by
        rw [Prod.norm_def]
        simp only [Prod.mk_sub_mk, sub_self, sub_add_cancel_left, norm_zero, norm_neg, hhK_norm]
        exact max_eq_right (zpow_nonneg (by norm_num) _)
      rw [hdn]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm_le; linarith
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun K ↦ by
    simpa [Real.norm_eq_abs] using hbd K) ?_
  have hpow : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ (-(K : ℤ))) atTop (𝓝 0) := by
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul ((1 / 2) * max L 0 * volume.real B)

/-- Depauw's mixing checkerboard function `depauwSolution` is a weak transport solution on
$(0, 1) \times \mathbb{R}^2$ with drift `depauwField`, divergence $0$, and initial datum $0$. -/
theorem isWeakTransportSolution_depauwSolution :
    IsWeakTransportSolution volume 1 depauwField 0 0 depauwSolution := by
  refine ⟨MemLp.zero,
    memLp_top_of_bound measurable_depauwSolution.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using abs_depauwSolution_le_one p),
    fun φ ↦ ?_⟩
  set G : ℝ × E2 → ℝ := fun p ↦ depauwSolution p *
    (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1 +
      ⟪depauwField p, ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2⟫_ℝ)
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ × E2 → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨_, hdt_cont, _, hgrad_cont⟩ := contDiff_spacetime_derivs_e2 hφ_cd
  have hGm : Measurable G :=
    measurable_depauwSolution.mul (hdt_cont.measurable.add
      (continuous_inner.measurable.comp (measurable_depauwField.prodMk hgrad_cont.measurable)))
  have hG_int : Integrable G ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    have hK := φ.hasCompactSupport
    obtain ⟨Mdt, hMdt⟩ := hK.exists_bound_of_continuousOn hdt_cont.continuousOn
    obtain ⟨Mgr, hMgr⟩ := hK.exists_bound_of_continuousOn hgrad_cont.continuousOn
    obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : E2)
    set B : Set E2 := Metric.closedBall 0 (max R 0)
    have hsupp : ∀ p : ℝ × E2, p ∉ tsupport (φ : ℝ × E2 → ℝ) → G p = 0 := fun p hp ↦ by
      have h1 : (fun s : ℝ ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      have h2 : (fun z : E2 ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [G, h1.deriv_eq, gradient, h2.fderiv_eq]
    have hB_fin : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) (Set.univ ×ˢ B) < ∞ := by
      rw [Measure.prod_prod, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top (isCompact_closedBall _ _).measure_lt_top
    set C0 : ℝ := max Mdt 0 + 4 * max Mgr 0
    refine (integrableOn_iff_integrable_of_support_subset (s := Set.univ ×ˢ B) fun p hp ↦
      ⟨trivial, by
        by_contra hnot
        exact hp (hsupp p fun hmem ↦ hnot (Metric.mem_closedBall.mpr
          ((Metric.mem_closedBall.mp (hR ⟨p, hmem, rfl⟩)).trans (le_max_left R 0))))⟩).mp ?_
    refine Integrable.mono' (integrableOn_const (hs := hB_fin.ne) (C := C0))
      hGm.aestronglyMeasurable.restrict (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ tsupport (φ : ℝ × E2 → ℝ)
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1| ≤ max Mdt 0 :=
        (by simpa [Real.norm_eq_abs] using hMdt _ hp :
          |deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1| ≤ Mdt).trans (le_max_left _ _)
      have h2 : |⟪depauwField p, ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2⟫_ℝ| ≤
          4 * max Mgr 0 :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_depauwField_le _)
          ((hMgr _ hp).trans (le_max_left _ _)) (norm_nonneg _) (by norm_num))
      exact (mul_le_mul (abs_depauwSolution_le_one _) ((abs_add_le _ _).trans (add_le_add h1 h2))
        (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    · rw [hsupp p hp, norm_zero]
      exact add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (le_max_right _ _))
  refine ⟨by simpa [G, IntegrableOn, Measure.restrict_prod_eq_prod_univ] using hG_int, by simp, ?_⟩
  simp only [Pi.zero_apply, zero_mul, add_zero, integral_zero]
  set H : ℝ → ℝ := fun t ↦ ∫ x : E2, G (t, x)
  have hH_int : IntegrableOn H (Set.Ioo (0 : ℝ) 1) volume := hG_int.integral_prod_left
  have hlhs : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ, G p ∂(volume.prod volume) =
      ∫ t in Set.Ioo (0 : ℝ) 1, H t := by
    rw [← Measure.restrict_prod_eq_prod_univ, integral_prod _ hG_int]
  have htel : ∀ K : ℕ, ∫ t in Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1, H t =
      -∫ x : E2, stageSign K * checkerboard ((2 : ℝ) ^ K • x) *
        (φ : ℝ × E2 → ℝ) ((2 : ℝ) ^ (-(K : ℤ)), x) := fun K ↦ by
    induction K with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Set.Ioo_self, Measure.restrict_empty,
        integral_zero_measure]
      have h1 : ∀ x : E2, (φ : ℝ × E2 → ℝ) (1, x) = 0 := fun x ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          lt_irrefl (1 : ℝ) ((mem_transportTestDomain_iff 1 (1, x)).mp (φ.tsupport_subset hmem))
      simp [h1]
    | succ K ih =>
      have hle1 : (2 : ℝ) ^ (-(K + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(K : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hle2 : (2 : ℝ) ^ (-(K : ℤ)) ≤ (1 : ℝ) :=
        zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(K + 1 : ℤ)) := by positivity
      rw [show (-(↑(K + 1) : ℤ)) = -(K + 1 : ℤ) by push_cast; ring,
        ← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc hle1 hle2,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hH_int.mono_set (Set.Ioo_subset_Ioo hpos.le hle2)).congr_set_ae Ioo_ae_eq_Ioc.symm)
          ((hH_int.mono_set (Set.Ioo_subset_Ioo (hpos.le.trans hle1) le_rfl)).congr_set_ae
            Ioo_ae_eq_Ioc.symm),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ih, depauw_stage_slab_eq φ K]
      ring
  have htend_lhs : Tendsto (fun K : ℕ ↦ ∫ t in Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1, H t)
      atTop (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, H t)) := by
    have hrew : ∀ K : ℕ, ∫ t in Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1, H t =
        ∫ t in Set.Ioo (0 : ℝ) 1, (Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1).indicator H t := fun K ↦ by
      rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr
        (Set.Ioo_subset_Ioo_left (by positivity))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖H t‖)
      (fun K ↦ hH_int.aestronglyMeasurable.indicator measurableSet_Ioo) hH_int.norm
      (fun K ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun t ht ↦ ?_
    have hpow : Tendsto (fun K : ℕ ↦ (2 : ℝ) ^ (-(K : ℤ))) atTop (𝓝 0) := by
      simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpow.eventually (gt_mem_nhds ht.1)] with K hK
    exact (Set.indicator_of_mem (show t ∈ Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1 from ⟨hK, ht.2⟩) H).symm
  have htend_rhs : Tendsto (fun K : ℕ ↦ ∫ t in Set.Ioo ((2 : ℝ) ^ (-(K : ℤ))) 1, H t)
      atTop (𝓝 0) := by
    simp_rw [htel]; simpa using (tendsto_checkerboard_integral φ).neg
  rw [hlhs]
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-- Depauw's weak transport solution `depauwSolution` is not almost everywhere zero on
$(0, 1) \times \mathbb{R}^2$. -/
theorem not_ae_eq_zero_depauwSolution :
    ¬ depauwSolution =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume] 0 := by
  intro hae
  have hpos : 0 < ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume : Measure E2)) Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.mul_pos (by norm_num) (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'
  have hmem : ∀ᵐ p : ℝ × E2 ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume,
      p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Measure.restrict_prod_eq_prod_univ,
      ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
    exact ae_of_all _ fun _ hp ↦ hp.1
  have hfalse : ∀ᵐ p : ℝ × E2 ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume, False := by
    filter_upwards [hae, hmem] with p hp hpt
    have h1 := abs_depauwSolution_eq_one hpt.1 hpt.2.le p.2
    rw [hp] at h1; norm_num at h1
  exact hpos.ne' (by simpa [ae_iff] using hfalse)

/-- Depauw's weak transport solution `depauwSolution` is NOT a renormalized transport solution on
$(0, 1) \times \mathbb{R}^2$ with initial datum $0$. -/
theorem not_isRenormalizedTransportSolution_depauwSolution :
    ¬ IsRenormalizedTransportSolution volume 1 depauwField 0 0 depauwSolution := by
  intro hren
  have hsq : IsWeakTransportSolution volume 1 depauwField 0 (fun x ↦ (0 : E2 → ℝ) x ^ 2)
      (fun p ↦ depauwSolution p ^ 2) :=
    hren (fun r ↦ r ^ 2) (contDiff_id.pow 2)
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : ContDiffBump (0 : E2) := ⟨1, 2, by norm_num, by norm_num⟩
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E2 ↦ χ p.1 * η p.2) :=
    (χ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
  have hφ_supp : tsupport (fun p : ℝ × E2 ↦ χ p.1 * η p.2) ⊆
      Metric.closedBall (0 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : E2) 2 := by
    refine closure_minimal (fun p hp ↦ ?_)
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨Metric.ball_subset_closedBall (χ.support_eq ▸ hp.1),
      Metric.ball_subset_closedBall (η.support_eq ▸ hp.2)⟩
  have hφ_cs : HasCompactSupport (fun p : ℝ × E2 ↦ χ p.1 * η p.2) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℝ) (1 / 2)).prod (isCompact_closedBall (0 : E2) 2))
      (subset_tsupport _ |>.trans hφ_supp)
  have hφ_sub : tsupport (fun p : ℝ × E2 ↦ χ p.1 * η p.2) ⊆
      (transportTestDomain (E := E2) 1 : Set (ℝ × E2)) := fun p hp ↦ by
    have h1 := (hφ_supp hp).1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    exact (mem_transportTestDomain_iff 1 p).mpr (by linarith [(abs_le.mp h1).2])
  let φ : 𝓓(transportTestDomain (E := E2) 1, ℝ) :=
    ⟨fun p ↦ χ p.1 * η p.2, hφ_cd, hφ_cs, hφ_sub⟩
  have htest := (hsq.2.2 φ).2.2
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, integral_zero] at htest
  have hsq_ae : (fun p : ℝ × E2 ↦ depauwSolution p ^ 2) =ᵐ[
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume] fun _ ↦ (1 : ℝ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    refine ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp ↦ ?_
    dsimp only; rw [← sq_abs, abs_depauwSolution_eq_one hp.1.1 hp.1.2.le p.2, one_pow]
  rw [← Measure.restrict_prod_eq_prod_univ] at htest
  have htest1 : ∫ p : ℝ × E2,
      (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1 +
        ⟪depauwField p, ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2⟫_ℝ)
      ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) = 0 :=
    (integral_congr_ae (hsq_ae.symm.mono fun p hp ↦ by
      dsimp only at hp ⊢; rw [← hp, one_mul])).trans htest
  have hdt_eq : ∀ t : ℝ, ∀ x : E2,
      deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t = deriv χ t * η x := fun t x ↦ by
    change deriv (fun s ↦ χ s * η x) t = deriv χ t * η x
    exact deriv_mul_const ((χ.contDiff (n := 1)).differentiable one_ne_zero t) (η x)
  have hgrad_eq : ∀ t : ℝ, ∀ x : E2,
      ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x = χ t • ∇ (η : E2 → ℝ) x := fun t x ↦ by
    have hcomp : HasFDerivAt (fun z : E2 ↦ χ t * η z) (χ t • fderiv ℝ (η : E2 → ℝ) x) x :=
      (((η.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt).const_smul (χ t)
    change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (fun z : E2 ↦ χ t * η z) x) = _
    rw [hcomp.fderiv, map_smul]; rfl
  let ηD : 𝓓((⊤ : Opens E2), ℝ) := ⟨η, η.contDiff, η.hasCompactSupport, fun _ _ ↦ trivial⟩
  have hdiv0 : ∀ t : ℝ, ∫ x : E2, ⟪depauwField (t, x), ∇ (η : E2 → ℝ) x⟫_ℝ = 0 := fun t ↦ by
    have h := (hasWeakDivergence_depauwField t).2.2 ηD
    simp only [Pi.zero_apply, mul_zero, integral_zero, neg_zero] at h
    rw [← h]; exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have hgr_cont : Continuous (∇ (η : E2 → ℝ)) :=
    (InnerProductSpace.toDual ℝ E2).symm.continuous.comp
      ((η.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hgr_cs : HasCompactSupport (∇ (η : E2 → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun x hx ↦ by
      by_contra hnot; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot])
  have hint_prod : Integrable (fun p : ℝ × E2 ↦
      deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, p.2)) p.1 +
        ⟪depauwField p, ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (p.1, z)) p.2⟫_ℝ)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    have h1 : Integrable (fun p : ℝ × E2 ↦ deriv χ p.1 * η p.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) :=
      (((χ.contDiff (n := 1)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
        χ.hasCompactSupport.deriv).integrableOn.mul_prod
        (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport)
    have h2 : Integrable (fun p : ℝ × E2 ↦ ⟪depauwField p, χ p.1 • ∇ (η : E2 → ℝ) p.2⟫_ℝ)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
      have hdom := (((χ.continuous.integrable_of_hasCompactSupport (μ := volume)
        χ.hasCompactSupport).norm.integrableOn (s := Set.Ioo (0 : ℝ) 1)).mul_prod
        (hgr_cont.integrable_of_hasCompactSupport (μ := volume) hgr_cs).norm).const_mul 4
      refine Integrable.mono' hdom
        (continuous_inner.measurable.comp (measurable_depauwField.prodMk
          ((χ.continuous.measurable.comp measurable_fst).smul
            (hgr_cont.measurable.comp measurable_snd)))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, inner_smul_right]
      have h3 := (abs_real_inner_le_norm (depauwField p) (∇ (η : E2 → ℝ) p.2)).trans
        (mul_le_mul_of_nonneg_right (norm_depauwField_le p) (norm_nonneg _))
      calc |χ p.1 * ⟪depauwField p, ∇ (η : E2 → ℝ) p.2⟫_ℝ|
          = |χ p.1| * |⟪depauwField p, ∇ (η : E2 → ℝ) p.2⟫_ℝ| := abs_mul _ _
        _ ≤ ‖χ p.1‖ * (4 * ‖∇ (η : E2 → ℝ) p.2‖) := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = 4 * (‖χ p.1‖ * ‖∇ (η : E2 → ℝ) p.2‖) := by ring
    convert h1.add h2 using 1; ext ⟨t, x⟩; simp only [Pi.add_apply, hdt_eq, hgrad_eq]
  rw [integral_prod _ hint_prod] at htest1
  have hslice : ∀ t : ℝ, ∫ x : E2,
      (deriv (fun s ↦ (φ : ℝ × E2 → ℝ) (s, x)) t +
        ⟪depauwField (t, x), ∇ (fun z ↦ (φ : ℝ × E2 → ℝ) (t, z)) x⟫_ℝ) =
      deriv χ t * ∫ x : E2, η x := fun t ↦ by
    simp_rw [hdt_eq, hgrad_eq, inner_smul_right]
    have hi1 : Integrable (fun x : E2 ↦ deriv χ t * η x) volume :=
      (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport).const_mul _
    have hi2 : Integrable (fun x : E2 ↦ χ t * ⟪depauwField (t, x), ∇ (η : E2 → ℝ) x⟫_ℝ) volume := by
      refine Integrable.mono'
        ((hgr_cont.integrable_of_hasCompactSupport hgr_cs).norm.const_mul (4 * |χ t|))
        (measurable_const.mul (continuous_inner.measurable.comp
          ((measurable_depauwField.comp (measurable_prodMk_left (x := t))).prodMk
            hgr_cont.measurable))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |χ t| * |⟪depauwField (t, x), ∇ (η : E2 → ℝ) x⟫_ℝ|
          ≤ |χ t| * (4 * ‖∇ (η : E2 → ℝ) x‖) := mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              (norm_depauwField_le _) (norm_nonneg _))) (abs_nonneg _)
        _ = 4 * |χ t| * ‖∇ (η : E2 → ℝ) x‖ := by ring
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hdiv0 t, mul_zero, add_zero]
  simp_rw [hslice] at htest1
  rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ (χ.contDiff (n := 1)).differentiable one_ne_zero t)
      ((χ.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn.intervalIntegrable] at htest1
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hχ1 : χ 1 = 0 := χ.zero_of_le_dist (by simp [χ]; norm_num)
  have hη0 : η 0 = 1 := η.one_of_mem_closedBall (by simp [η])
  have hη_pos : 0 < ∫ x : E2, η x :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E2)) η.continuous
      (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport) (fun _ ↦ η.nonneg)
      (by rw [hη0]; norm_num)
  rw [hχ1, hχ0] at htest1; linarith

end WeakSolution

/-! ### Section 3: Failure of $L^1_t \mathrm{BV}_{\mathrm{loc}}$ and `IsDiPernaLionsField` -/

section BVFailure

private def unitUpperTri : Opens E2 :=
  ⟨{y : E2 | |y 0| < y 1 ∧ y 1 < 1 / 2},
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
      (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)⟩

private lemma totalVariationOn_unitUpperTri_pos :
    0 < TauCeti.totalVariationOn volume unitUpperTri (fun y ↦ depauwUnitVortex y 0) := by
  have heq : (fun y : E2 ↦ depauwUnitVortex y 0) =ᵐ[volume.restrict (unitUpperTri : Set E2)]
      fun y : E2 ↦ -y 1 := by
    refine ae_restrict_of_forall_mem unitUpperTri.isOpen.measurableSet fun y hy ↦ ?_
    have hy1_pos : 0 < y 1 := lt_of_le_of_lt (abs_nonneg _) hy.1
    have habs1 : |y 1| = y 1 := abs_of_pos hy1_pos
    have hnot : ¬ (|y 1| < |y 0| ∧ |y 0| ≤ 1 / 2) := fun h ↦ by linarith [hy.1, habs1]
    have hcond : |y 0| ≤ |y 1| ∧ |y 1| ≤ 1 / 2 :=
      ⟨by linarith [hy.1, habs1], by linarith [hy.2, habs1]⟩
    dsimp only; simp only [depauwUnitVortex_def, hnot, ↓reduceIte, hcond]; rfl
  rw [TauCeti.totalVariationOn_congr_ae heq]
  have hlip : LocallyLipschitzOn (unitUpperTri : Set E2) (fun y : E2 ↦ -y 1) :=
    (-(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)).lipschitzWith.locallyLipschitz
      |>.locallyLipschitzOn
  rw [hlip.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  have hfderiv : ∀ y : E2, ‖fderiv ℝ (fun y : E2 ↦ -y 1) y‖ₑ = 1 := fun y ↦ by
    have hfd : fderiv ℝ (fun y : E2 ↦ -y 1) y = -(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) :=
      (-(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)).hasFDerivAt.fderiv
    rw [hfd, eNorm_neg]
    have hle : ‖(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [one_mul] using PiLp.norm_apply_le v (1 : Fin 2)
    have hge : 1 ≤ ‖(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)‖ := by
      have h := (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).le_opNorm (e2Mk 0 1)
      have hn : ‖e2Mk 0 1‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e2Mk]
      rw [hn, mul_one] at h; simpa [e2Mk] using h
    rw [eNorm_eq_nnNorm, show ‖(EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ)‖₊ = 1 from
      NNReal.eq (le_antisymm hle hge), ENNReal.coe_one]
  simp_rw [hfderiv, setLIntegral_const, one_mul]
  refine unitUpperTri.isOpen.measure_pos volume ⟨e2Mk 0 (1 / 4), ?_⟩
  change |e2Mk 0 (1 / 4) 0| < e2Mk 0 (1 / 4) 1 ∧ e2Mk 0 (1 / 4) 1 < 1 / 2
  simp [e2Mk]; norm_num

private lemma finset_sum_totalVariationOn_le {ι : Type*} (s : Finset ι)
    {U : ι → Opens E2} {Ω : Opens E2} {u : E2 → ℝ}
    (hu : LocallyIntegrableOn u (Ω : Set E2) volume)
    (hsub : ∀ i ∈ s, U i ≤ Ω)
    (hdisj : (s : Set ι).PairwiseDisjoint U) :
    ∑ i ∈ s, TauCeti.totalVariationOn volume (U i) u ≤ TauCeti.totalVariationOn volume Ω u := by
  classical
  induction s using Finset.induction_on generalizing Ω with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hUt : (t.sup U : Opens E2) ≤ Ω :=
      Finset.sup_le fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)
    have hUa : U a ≤ Ω := hsub a (Finset.mem_insert_self a t)
    have hdisj_a : Disjoint (U a) (t.sup U) := by
      rw [← Opens.coe_disjoint, Set.disjoint_left]
      intro x hxa hxt
      rw [Finset.sup_eq_iSup] at hxt
      have hxt' : ∃ i ∈ t, x ∈ (U i : Set E2) := by simpa [Opens.mem_iSup] using hxt
      obtain ⟨i, hit, hxi⟩ := hxt'
      exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr
        (hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hit)
          (fun heq ↦ ha (heq ▸ hit)))) hxa hxi
    have hstep : ∑ i ∈ t, TauCeti.totalVariationOn volume (U i) u ≤
        TauCeti.totalVariationOn volume (t.sup U) u :=
      ih (hu.mono_set hUt) (fun i hi ↦ Finset.le_sup hi)
        (hdisj.subset (Finset.subset_insert a t))
    calc TauCeti.totalVariationOn volume (U a) u + ∑ i ∈ t, TauCeti.totalVariationOn volume (U i) u
        ≤ TauCeti.totalVariationOn volume (U a) u + TauCeti.totalVariationOn volume (t.sup U) u :=
          add_le_add_right hstep _
      _ = TauCeti.totalVariationOn volume (U a ⊔ t.sup U) u :=
          (TauCeti.totalVariationOn_sup_of_disjoint (hu.mono_set (sup_le hUa hUt)) hdisj_a).symm
      _ ≤ TauCeti.totalVariationOn volume Ω u := TauCeti.totalVariationOn_mono (sup_le hUa hUt)

/-- The spatial total variation of the first component of `depauwField` on `depauwTestBox`
$(-2, 2)^2$ fails to lie in $L^1(0, 1)$. -/
theorem lintegral_totalVariationOn_depauwField_eq_top :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) = ∞ := by
  set c0 : ℝ≥0∞ := TauCeti.totalVariationOn volume unitUpperTri (fun y ↦ depauwUnitVortex y 0)
  have hc0_pos : 0 < c0 := totalVariationOn_unitUpperTri_pos
  set I : ℕ → Set ℝ := fun k ↦ Set.Ioo (3 * (2 : ℝ) ^ (-(k + 2 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))
  have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioo
  have hI_sub : (⋃ k : ℕ, I k) ⊆ Set.Ioo (0 : ℝ) 1 := Set.iUnion_subset fun k t ht ↦
    ⟨lt_trans (by positivity) ht.1,
     lt_of_lt_of_le ht.2 (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    refine Set.disjoint_left.mpr fun t htj htk ↦ ?_
    have hle : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(j + 1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ (-(j + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(j + 2 : ℤ)) := by
      rw [show (-(j + 1 : ℤ)) = 1 + -(j + 2 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    linarith [htj.1, htk.2, zpow_pos (by norm_num : (0 : ℝ) < 2) (-(j + 2 : ℤ))]
  have hstage_lb : ∀ k : ℕ, ∀ t ∈ I k,
      ENNReal.ofReal (8 * (2 : ℝ) ^ k) * c0 ≤
        TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) :=
    fun k t ht ↦ by
    set L : ℝ := (2 : ℝ) ^ (-(k : ℤ))
    have hL : 0 < L := by positivity
    have h2L : (2 : ℝ) ^ k * L = 1 := pow_two_mul_zpow_neg k
    set G : Finset (ℕ × ℕ) := Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k)
    let U : ℕ × ℕ → Opens E2 := fun p ↦
      ⟨depauwTileOpen L (dyadicOrigin1 k) (p.1 : ℤ) (p.2 : ℤ),
        isOpen_depauwTileOpen L (dyadicOrigin1 k) (p.1 : ℤ) (p.2 : ℤ)⟩
    have hU_sub : ∀ p ∈ G, U p ≤ depauwTestBox := fun p hp x hx ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hm1 : ((p.1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp1)
      have hn1 : ((p.2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp2)
      have hx0_lo : 0 < x 0 := lt_of_le_of_lt (by
        simp only [dyadicOrigin1, e2Mk_apply_zero, zero_add]; positivity) hx.1.1
      have hx0_hi : x 0 < 1 := lt_of_lt_of_le hx.1.2 (by
        simp only [dyadicOrigin1, e2Mk_apply_zero, zero_add]
        calc (((p.1 : ℤ) : ℝ) + 1) * L ≤ (2 : ℝ) ^ k * L :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) hL.le
          _ = 1 := h2L)
      have hx1_lo : -(1 / 2 : ℝ) < x 1 := lt_of_le_of_lt (by
        simp only [dyadicOrigin1, e2Mk_apply_one]
        have h1 : (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 / 2 := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (0 : ℝ) ≤ ((p.2 : ℤ) : ℝ) * L := by positivity
        linarith) hx.2.1
      have hx1_hi : x 1 < 1 := lt_of_lt_of_le hx.2.2 (by
        simp only [dyadicOrigin1, e2Mk_apply_one]
        have h1 : (((p.2 : ℤ) : ℝ) + 1) * L ≤ 1 := by
          calc (((p.2 : ℤ) : ℝ) + 1) * L ≤ (2 : ℝ) ^ k * L :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) hL.le
            _ = 1 := h2L
        linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(k + 1 : ℤ))])
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hU_disj : (G : Set (ℕ × ℕ)).PairwiseDisjoint U := by
      intro p _ q _ hpq; change Disjoint (U p) (U q); rw [← Opens.coe_disjoint]
      refine Set.disjoint_left.mpr fun x hxp hxq ↦ hpq ?_
      have h1 : (p.1 : ℤ) < (q.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hxp.1.1, hxq.1.2] :
        ((p.1 : ℤ) : ℝ) < ((q.1 : ℤ) : ℝ) + 1)
      have h2 : (q.1 : ℤ) < (p.1 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hxq.1.1, hxp.1.2] :
        ((q.1 : ℤ) : ℝ) < ((p.1 : ℤ) : ℝ) + 1)
      have h3 : (p.2 : ℤ) < (q.2 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hxp.2.1, hxq.2.2] :
        ((p.2 : ℤ) : ℝ) < ((q.2 : ℤ) : ℝ) + 1)
      have h4 : (q.2 : ℤ) < (p.2 : ℤ) + 1 := by exact_mod_cast (by nlinarith [hxq.2.1, hxp.2.2] :
        ((q.2 : ℤ) : ℝ) < ((p.2 : ℤ) : ℝ) + 1)
      ext <;> omega
    have hcell_lb : ∀ p ∈ G, ENNReal.ofReal (8 * L) * c0 ≤
        TauCeti.totalVariationOn volume (U p) (fun x ↦ depauwField (t, x) 0) := fun p _ ↦ by
      set c : E2 := e2Mk (dyadicOrigin1 k 0 + (((p.1 : ℤ) : ℝ) + 1 / 2) * L)
                         (dyadicOrigin1 k 1 + (((p.2 : ℤ) : ℝ) + 1 / 2) * L)
      set sgn : ℝ := depauwSign1 (p.1 : ℤ) (p.2 : ℤ) * (-8)
      have hsgn_abs : |sgn| = 8 := by simp only [sgn, depauwSign1]; split_ifs <;> norm_num
      have hcongr : (fun x : E2 ↦ depauwField (t, x) 0) =ᵐ[volume.restrict (U p : Set E2)]
          fun x : E2 ↦ sgn * depauwUnitVortex ((2 : ℝ) ^ k • (x + (-c))) 0 := by
        refine ae_restrict_of_forall_mem (U p).isOpen.measurableSet fun x hx ↦ ?_
        dsimp only; rw [depauwField_eq_upper ht.1 ht.2.le x]
        set y : E2 := (2 : ℝ) ^ k • (x + (-c))
        have hy : y ∈ depauwUnitOpenSquare := by
          refine ⟨?_, ?_⟩
          · have : y 0 = (x 0 - c 0) * (2 : ℝ) ^ k := by simp [y]; ring
            rw [this, abs_lt]; dsimp only [c, e2Mk_apply_zero]
            constructor <;> nlinarith [hx.1.1, hx.1.2, h2L]
          · have : y 1 = (x 1 - c 1) * (2 : ℝ) ^ k := by simp [y]; ring
            rw [this, abs_lt]; dsimp only [c, e2Mk_apply_one]
            constructor <;> nlinarith [hx.2.1, hx.2.2, h2L]
        have hx_aff : x = depauwTileAff L (dyadicOrigin1 k) (p.1 : ℤ) (p.2 : ℤ) y := by
          rw [depauwTileAff_def]; simp only [y, smul_smul, mul_comm L, h2L, one_smul]
          change x = c + (x + -c); rw [add_comm x (-c), add_neg_cancel_left]
        rw [hx_aff]
        obtain ⟨hm, hn, hloc⟩ := depauwTileIdx_tileAff (o := dyadicOrigin1 k)
          (m := (p.1 : ℤ)) (n := (p.2 : ℤ)) hL hy
        change (depauwTiledField L (dyadicOrigin1 k) depauwSign1 (-8 * (2 : ℝ) ^ k)
          (depauwTileAff L (dyadicOrigin1 k) (p.1 : ℤ) (p.2 : ℤ) y)) 0 = _
        rw [depauwTiledField_def, hm, hn, hloc]; simp only [PiLp.smul_apply, smul_eq_mul, sgn]
        rw [show depauwSign1 (p.1 : ℤ) (p.2 : ℤ) * (-8 * (2 : ℝ) ^ k) * L =
          depauwSign1 (p.1 : ℤ) (p.2 : ℤ) * (-8) * ((2 : ℝ) ^ k * L) by ring, h2L, mul_one]
      rw [TauCeti.totalVariationOn_congr_ae hcongr,
        show (fun x : E2 ↦ sgn * depauwUnitVortex ((2 : ℝ) ^ k • (x + (-c))) 0) =
          sgn • (fun x : E2 ↦ depauwUnitVortex ((2 : ℝ) ^ k • (x + (-c))) 0) by rfl,
        TauCeti.totalVariationOn_smul, Real.eNorm_eq_ofReal_abs, hsgn_abs]
      let V : Opens E2 := ⟨{z : E2 | z + c ∈ (U p : Set E2)},
        (U p).isOpen.preimage (continuous_id.add continuous_const)⟩
      have htrans : TauCeti.totalVariationOn volume V
          (fun z : E2 ↦ depauwUnitVortex ((2 : ℝ) ^ k • z) 0) =
          TauCeti.totalVariationOn volume (U p)
            (fun x : E2 ↦ depauwUnitVortex ((2 : ℝ) ^ k • (x + (-c))) 0) := by
        simpa [add_neg_cancel_right] using
          (TauCeti.totalVariationOn_comp_add_right (μ := volume) (Ω := U p) (V := V) (h := c)
            (fun z hz ↦ hz) (fun x hx ↦ by change x - c + c ∈ (U p : Set E2); simpa using hx)
            (u := fun x : E2 ↦ depauwUnitVortex ((2 : ℝ) ^ k • (x + (-c))) 0))
      rw [← htrans]
      let W : Opens E2 := ⟨depauwUnitOpenSquare,
        (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
          continuous_const).inter
        (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
          continuous_const)⟩
      have hmaps1 : Set.MapsTo (fun z : E2 ↦ (2 : ℝ) ^ k • z) (V : Set E2) (W : Set E2) :=
        fun z hz ↦ by
          refine ⟨?_, ?_⟩
          · have : ((2 : ℝ) ^ k • z) 0 = (z 0) * (2 : ℝ) ^ k := by simp [mul_comm]
            rw [this, abs_lt]
            have h1 := hz.1.1; have h2 := hz.1.2
            simp only [PiLp.add_apply, c, e2Mk_apply_zero] at h1 h2
            constructor <;> nlinarith [h2L]
          · have : ((2 : ℝ) ^ k • z) 1 = (z 1) * (2 : ℝ) ^ k := by simp [mul_comm]
            rw [this, abs_lt]
            have h1 := hz.2.1; have h2 := hz.2.2
            simp only [PiLp.add_apply, c, e2Mk_apply_one] at h1 h2
            constructor <;> nlinarith [h2L]
      have hmaps2 : Set.MapsTo (fun y : E2 ↦ ((2 : ℝ) ^ k)⁻¹ • y) (W : Set E2) (V : Set E2) :=
        fun y hy ↦ by
          change ((2 : ℝ) ^ k)⁻¹ • y + c ∈ (U p : Set E2)
          have hinv : ((2 : ℝ) ^ k)⁻¹ = L := by simp [L, zpow_neg]
          rw [hinv]
          refine ⟨?_, ?_⟩
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, e2Mk_apply_zero]
            constructor <;> nlinarith [(abs_lt.mp hy.1).1, (abs_lt.mp hy.1).2, hL]
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, e2Mk_apply_one]
            constructor <;> nlinarith [(abs_lt.mp hy.2).1, (abs_lt.mp hy.2).2, hL]
      rw [TauCeti.totalVariationOn_comp_smul (μ := volume) (Ω := W) (V := V)
        (u := fun y : E2 ↦ depauwUnitVortex y 0) hmaps1 hmaps2]
      have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hfin, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), show (2 : ℝ) ^ k /
        ((2 : ℝ) ^ k) ^ 2 = L by
        rw [sq, div_mul_eq_div_div, div_self (by positivity), one_div, ← zpow_natCast, ← zpow_neg],
        ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      have hsub_tri : unitUpperTri ≤ W := fun y hy ↦
        ⟨lt_of_lt_of_le hy.1 hy.2.le,
         abs_lt.mpr ⟨by linarith [abs_nonneg (y 0), hy.1], hy.2⟩⟩
      exact mul_le_mul_right (TauCeti.totalVariationOn_mono hsub_tri) _
    have hloc : LocallyIntegrableOn (fun x : E2 ↦ depauwField (t, x) 0)
        (depauwTestBox : Set E2) volume :=
      (memLp_top_of_bound ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
        (measurable_depauwField.comp (measurable_prodMk_left (x := t)))).aestronglyMeasurable 4
        (ae_of_all _ fun x ↦ (PiLp.norm_apply_le _ 0).trans (norm_depauwField_le _)))
        |>.locallyIntegrable le_top |>.locallyIntegrableOn _
    have hsum := finset_sum_totalVariationOn_le G hloc hU_sub hU_disj
    have hGcard : (G.card : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      simp only [G, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    calc ENNReal.ofReal (8 * (2 : ℝ) ^ k) * c0
        = (G.card : ℝ≥0∞) * (ENNReal.ofReal (8 * L) * c0) := by
          rw [hGcard, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [show (2 : ℝ) ^ k * (2 : ℝ) ^ k * (8 * L) =
            8 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k * L) by ring, h2L, mul_one]
      _ = ∑ _p ∈ G, (ENNReal.ofReal (8 * L) * c0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ G, TauCeti.totalVariationOn volume (U p) (fun x ↦ depauwField (t, x) 0) :=
          Finset.sum_le_sum hcell_lb
      _ ≤ TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) := hsum
  have hge : ∑' k : ℕ, (2 * c0) ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) := by
    calc ∑' k : ℕ, (2 * c0)
        ≤ ∑' k : ℕ, ∫⁻ t in I k,
            TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) := by
          refine tsum_le_tsum (fun k ↦ ?_)
          calc 2 * c0 = ENNReal.ofReal (8 * (2 : ℝ) ^ k) * c0 * volume (I k) := by
                rw [Real.volume_Ioo,
                  show (2 : ℝ) ^ (-(k : ℤ)) - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) =
                    (2 : ℝ) ^ (-(k + 2 : ℤ)) by
                      rw [show (-(k : ℤ)) = 2 + -(k + 2 : ℤ) by omega, zpow_add₀ (by norm_num)]
                      norm_num; ring,
                  mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
                  show 8 * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 2 : ℤ)) =
                    8 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k + 2 : ℤ))) by ring,
                  pow_two_mul_zpow_neg_add_two]; norm_num
            _ = ∫⁻ _t in I k, ENNReal.ofReal (8 * (2 : ℝ) ^ k) * c0 := by rw [setLIntegral_const]
            _ ≤ ∫⁻ t in I k,
                TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) :=
                setLIntegral_mono' (hI_meas k) (hstage_lb k)
      _ = ∫⁻ t in ⋃ k : ℕ, I k,
            TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) :=
          (lintegral_iUnion hI_meas hI_disj _).symm
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) :=
          lintegral_mono_set hI_sub
  have htop : ∑' _k : ℕ, (2 * c0) = ∞ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (mul_ne_zero (by norm_num) hc0_pos.ne')
  exact top_unique (htop ▸ hge)

/-- Under standard Lean axioms, failure of the DiPerna–Lions $L^1_t W^{1,1}_{\mathrm{loc}}$
hypothesis for
`depauwField`: there exist no weak spatial derivative $Db$ and profiles $M, D$ making
`depauwField` a DiPerna–Lions field on $(0, 1) \times \mathbb{R}^2$. -/
theorem not_isDiPernaLionsField_depauwField
    (Db : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (M D : ℝ → ℝ) : ¬ IsDiPernaLionsField volume 1 depauwField Db M D := by
  intro hDL
  have hcomp : IsCompact (closure (depauwTestBox : Set E2)) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) 4) isClosed_closure ?_
    refine closure_minimal (fun x hx ↦ Metric.mem_closedBall.mpr ?_) Metric.isClosed_closedBall
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ 4 ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [(abs_lt.mp hx.1).1, (abs_lt.mp hx.1).2, (abs_lt.mp hx.2).1, (abs_lt.mp hx.2).2]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
  have hintDb : IntegrableOn Db (Set.Ioo (0 : ℝ) 1 ×ˢ closure (depauwTestBox : Set E2))
      (volume.prod volume) := hDL.2.2.2.1 _ hcomp
  have hfin : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in (depauwTestBox : Set E2), ‖Db (t, x)‖ₑ < ∞ := by
    have hle : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in (depauwTestBox : Set E2), ‖Db (t, x)‖ₑ ≤
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ closure (depauwTestBox : Set E2), ‖Db p‖ₑ
          ∂(volume.prod volume) := by
      have hmDb : AEMeasurable (fun p ↦ ‖Db p‖ₑ)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
            (volume.restrict (closure (depauwTestBox : Set E2)))) :=
        hDL.2.1.eNorm.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      rw [← Measure.prod_restrict, lintegral_prod _ hmDb]
      exact setLIntegral_mono' measurableSet_Ioo fun t _ ↦ lintegral_mono_set subset_closure
    exact lt_of_le_of_lt hle hintDb.2
  have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0) ≤
        ∫⁻ x in (depauwTestBox : Set E2), ‖Db (t, x)‖ₑ := by
    filter_upwards [hDL.2.2.1] with t ht
    have h0 : TauCeti.HasWeakFDerivOn volume depauwTestBox (fun x ↦ depauwField (t, x) 0)
        (fun x ↦ (EuclideanSpace.proj (0 : Fin 2)).comp (Db (t, x))) :=
      (ht.mono le_top).clm_comp (EuclideanSpace.proj (0 : Fin 2))
    refine h0.totalVariationOn_le_setLIntegral_enorm.trans (setLIntegral_mono'
      depauwTestBox.isOpen.measurableSet fun x _ ↦ ?_)
    have hproj : ‖(EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [one_mul] using PiLp.norm_apply_le v (0 : Fin 2)
    have hnorm : ‖(EuclideanSpace.proj (0 : Fin 2)).comp (Db (t, x))‖ ≤ ‖Db (t, x)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa [one_mul] using mul_le_mul_of_nonneg_right hproj (norm_nonneg (Db (t, x))))
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.mpr (show ‖_‖₊ ≤ ‖_‖₊ from hnorm)
  have hle_top := (lintegral_mono_ae hae_le).trans_lt hfin
  rw [lintegral_totalVariationOn_depauwField_eq_top] at hle_top
  exact lt_irrefl ∞ hle_top

/-- Packaged (under standard Lean axioms) Depauw sharpness theorem: there exist a uniformly bounded,
divergence-free
velocity field $b$ on $(0, 1) \times \mathbb{R}^2$ and a non-zero weak transport solution $u$ with
initial datum $0$ such that both $0$ and $u$ solve the transport equation, $u$ is not renormalized,
and $b$ fails both $L^1(0, 1; \mathrm{BV}_{\mathrm{loc}}(\mathbb{R}^2))$ and
`IsDiPernaLionsField`. -/
theorem exists_divFree_bounded_nonunique_weakTransportSolution :
    ∃ (b : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      Measurable b ∧
      (∀ p, ‖b p‖ ≤ 4) ∧
      (∀ t, HasWeakDivergence volume (fun x ↦ b (t, x)) 0) ∧
      IsWeakTransportSolution volume 1 b 0 0 0 ∧
      IsWeakTransportSolution volume 1 b 0 0 u ∧
      ¬ u =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume] 0 ∧
      ¬ IsRenormalizedTransportSolution volume 1 b 0 0 u ∧
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.totalVariationOn volume depauwTestBox (fun x ↦ b (t, x) 0) = ∞) ∧
      (∀ Db M D, ¬ IsDiPernaLionsField volume 1 b Db M D) :=
  ⟨depauwField, depauwSolution, measurable_depauwField, norm_depauwField_le,
    hasWeakDivergence_depauwField, isWeakTransportSolution_zero volume 1 depauwField 0,
    isWeakTransportSolution_depauwSolution, not_ae_eq_zero_depauwSolution,
    not_isRenormalizedTransportSolution_depauwSolution,
    lintegral_totalVariationOn_depauwField_eq_top, not_isDiPernaLionsField_depauwField⟩

end BVFailure

end MeasureTheory
