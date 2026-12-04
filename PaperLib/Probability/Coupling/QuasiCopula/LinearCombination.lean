module

public import PaperLib.Probability.Coupling.QuasiCopula.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone

/-!
# Sub-Quasi-Copulas, Quesada-Molina–Sempi Extensions, and Copula Linear Combinations

This module develops two structural results for bivariate quasi-copulas on
`unitInterval × unitInterval` (`[0, 1]²`):

1. **Sub-quasi-copulas and the Quesada-Molina–Sempi bilinear extension (`qmsExtension`)**:
   defines `IsSubQuasiCopula S₁ S₂ Q₀` on a closed subset product `S₁ × S₂ ⊆ [0, 1]²` containing
   the corners `0` and `1`, proves that `qmsExtension S₁ S₂ Q₀` extends `Q₀` to a genuine
   `QuasiCopula`, and derives explicit 1D linear and 2D bilinear formulas on complementary open
   intervals `(a, b) × (c, d)`.
2. **Dyadic positive strip mass ratio (`posMassRatio`) and Dolinar–Kuzma–Stopar characterization**:
   defines `posMassRatio Q : ℝ≥0∞` as the supremum over `n ≥ 1` of dyadic vertical and
   horizontal `2ⁿ ∑ V_Q(R_{k,l}^n)⁺` strip sums, and proves that a bivariate quasi-copula `Q`
   can be written as `α A + β B` for bivariate copulas `A, B` and real numbers `α, β` if and
   only if `posMassRatio Q < ⊤` (via `2ⁿ`-grid rank-one deficit repair + Arzelà–Ascoli).

## Main declarations

* `PaperLib.ProbabilityTheory.IsSubQuasiCopula`,
  `PaperLib.ProbabilityTheory.QuasiCopula.isSubQuasiCopula`:
  sub-quasi-copulas on `S₁ × S₂`.
* `PaperLib.ProbabilityTheory.qmsLeftEndpoint`,
  `PaperLib.ProbabilityTheory.qmsRightEndpoint`,
  `PaperLib.ProbabilityTheory.qmsRatio`, `PaperLib.ProbabilityTheory.qmsExtension`,
  `PaperLib.ProbabilityTheory.QuasiCopula.qmsExtension`: Quesada-Molina–Sempi bilinear extension
  and exact closed-set agreement and complementary-gap formulas.
* `PaperLib.ProbabilityTheory.QuasiCopula.dyadicStripPosMass`,
  `PaperLib.ProbabilityTheory.QuasiCopula.posMassRatio`,
  `PaperLib.ProbabilityTheory.QuasiCopula.exists_eq_linearCombination_copulas_iff`,
  `PaperLib.ProbabilityTheory.QuasiCopula.exists_eq_linearCombination_copulas_of_posMassRatio_le`:
  Dolinar–Kuzma–Stopar characterization of linear combinations of two bivariate copulas.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer, 1999,
  DOI `10.1007/978-1-4757-3076-0`.
* C. Genest, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, and C. Sempi,
  *A Characterization of Quasi-copulas*, J. Multivariate Anal. 69(2) (1999), 193–205,
  DOI `10.1006/jmva.1998.1809`.
* R. B. Nelsen, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, and M. Úbeda-Flores,
  *On the construction of copulas and quasi-copulas with given diagonal sections*,
  Insurance Math. Econom. 42(2) (2007), 473–483, DOI `10.1016/j.insmatheco.2006.11.011`.
* R. B. Nelsen, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, and M. Úbeda-Flores,
  *Quasi-copulas and signed measures*, Fuzzy Sets and Systems 161(17) (2010), 2328–2336,
  DOI `10.1016/j.fss.2010.03.020`.
* J. Fernández Sánchez, J. A. Rodríguez-Lallena, and M. Úbeda-Flores,
  *Bivariate quasi-copulas and doubly stochastic signed measures*,
  Fuzzy Sets and Systems 168(1) (2010), 81–88, DOI `10.1016/j.fss.2010.12.015`.
-/

public section

noncomputable section

open Filter Function Matrix ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Sub-Quasi-Copulas and 1D Piecewise Linear Interpolation -/

/-- Predicate asserting that `Q₀ : unitInterval → unitInterval → ℝ` is a sub-quasi-copula on
`S₁ × S₂`: grounded on `S₁ × {0}` and `{0} × S₂`, uniform marginals on `S₁ × {1}` and
`{1} × S₂`, coordinatewise nondecreasing on `S₁` and `S₂`, and `ℓ¹` `1`-Lipschitz on `S₁ × S₂`. -/
def IsSubQuasiCopula (S₁ S₂ : Set unitInterval)
    (Q₀ : unitInterval → unitInterval → ℝ) : Prop :=
  (∀ u ∈ S₁, Q₀ u 0 = 0) ∧
  (∀ v ∈ S₂, Q₀ 0 v = 0) ∧
  (∀ u ∈ S₁, Q₀ u 1 = u) ∧
  (∀ v ∈ S₂, Q₀ 1 v = v) ∧
  (∀ v ∈ S₂, ∀ ⦃u₁ u₂⦄, u₁ ∈ S₁ → u₂ ∈ S₁ → u₁ ≤ u₂ → Q₀ u₁ v ≤ Q₀ u₂ v) ∧
  (∀ u ∈ S₁, ∀ ⦃v₁ v₂⦄, v₁ ∈ S₂ → v₂ ∈ S₂ → v₁ ≤ v₂ → Q₀ u v₁ ≤ Q₀ u v₂) ∧
  (∀ ⦃u₁ u₂⦄, u₁ ∈ S₁ → u₂ ∈ S₁ → ∀ ⦃v₁ v₂⦄, v₁ ∈ S₂ → v₂ ∈ S₂ →
    |Q₀ u₂ v₂ - Q₀ u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|)

/-- Characterization of `PaperLib.ProbabilityTheory.IsSubQuasiCopula`. -/
@[grind =] theorem isSubQuasiCopula_iff {S₁ S₂ : Set unitInterval}
    {Q₀ : unitInterval → unitInterval → ℝ} :
    IsSubQuasiCopula S₁ S₂ Q₀ ↔
      (∀ u ∈ S₁, Q₀ u 0 = 0) ∧
      (∀ v ∈ S₂, Q₀ 0 v = 0) ∧
      (∀ u ∈ S₁, Q₀ u 1 = u) ∧
      (∀ v ∈ S₂, Q₀ 1 v = v) ∧
      (∀ v ∈ S₂, ∀ ⦃u₁ u₂⦄, u₁ ∈ S₁ → u₂ ∈ S₁ → u₁ ≤ u₂ → Q₀ u₁ v ≤ Q₀ u₂ v) ∧
      (∀ u ∈ S₁, ∀ ⦃v₁ v₂⦄, v₁ ∈ S₂ → v₂ ∈ S₂ → v₁ ≤ v₂ → Q₀ u v₁ ≤ Q₀ u v₂) ∧
      (∀ ⦃u₁ u₂⦄, u₁ ∈ S₁ → u₂ ∈ S₁ → ∀ ⦃v₁ v₂⦄, v₁ ∈ S₂ → v₂ ∈ S₂ →
        |Q₀ u₂ v₂ - Q₀ u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|) :=
  Iff.rfl

/-- Every `QuasiCopula` restricts to a sub-quasi-copula on any pair of subsets `S₁, S₂`. -/
theorem QuasiCopula.isSubQuasiCopula (Q : QuasiCopula) (S₁ S₂ : Set unitInterval) :
    IsSubQuasiCopula S₁ S₂ Q :=
  ⟨fun u _ ↦ Q.zero_right u, fun v _ ↦ Q.zero_left v, fun u _ ↦ Q.one_right u,
   fun v _ ↦ Q.one_left v, fun v _ _ _ _ _ hu ↦ Q.mono_left hu v,
   fun u _ _ _ _ _ hv ↦ Q.mono_right u hv,
   fun u₁ u₂ _ _ v₁ v₂ _ _ ↦ Q.abs_sub_le u₁ u₂ v₁ v₂⟩

/-- Left flanking endpoint `max ([0, x] ∩ S)` in a subset `S ⊆ unitInterval`. -/
def qmsLeftEndpoint (S : Set unitInterval) (x : unitInterval) : unitInterval :=
  sSup (Set.Iic x ∩ S)

/-- Definitional unfolding of `qmsLeftEndpoint`. -/
theorem qmsLeftEndpoint_def (S : Set unitInterval) (x : unitInterval) :
    qmsLeftEndpoint S x = sSup (Set.Iic x ∩ S) := (rfl)

/-- Right flanking endpoint `min ([x, 1] ∩ S)` in a subset `S ⊆ unitInterval`. -/
def qmsRightEndpoint (S : Set unitInterval) (x : unitInterval) : unitInterval :=
  sInf (Set.Ici x ∩ S)

/-- Definitional unfolding of `qmsRightEndpoint`. -/
theorem qmsRightEndpoint_def (S : Set unitInterval) (x : unitInterval) :
    qmsRightEndpoint S x = sInf (Set.Ici x ∩ S) := (rfl)

/-- Interpolation weight `(x - x₁) / (x₂ - x₁)` when `x₁ < x₂`, and `1` when `x₁ = x₂`. -/
def qmsRatio (S : Set unitInterval) (x : unitInterval) : ℝ :=
  if qmsLeftEndpoint S x < qmsRightEndpoint S x then
    ((x : ℝ) - qmsLeftEndpoint S x) /
      ((qmsRightEndpoint S x : ℝ) - qmsLeftEndpoint S x)
  else 1

/-- Definitional unfolding of `qmsRatio`. -/
theorem qmsRatio_def (S : Set unitInterval) (x : unitInterval) :
    qmsRatio S x =
      if qmsLeftEndpoint S x < qmsRightEndpoint S x then
        ((x : ℝ) - qmsLeftEndpoint S x) /
          ((qmsRightEndpoint S x : ℝ) - qmsLeftEndpoint S x)
      else 1 := (rfl)

section Qms1D

variable {S : Set unitInterval}

lemma qmsLeftEndpoint_mem (hS : IsClosed S) (h0 : (0 : unitInterval) ∈ S) (x : unitInterval) :
    qmsLeftEndpoint S x ∈ S := by
  have hcl : IsClosed (Set.Iic x ∩ S) := isClosed_Iic.inter hS
  have hne : (Set.Iic x ∩ S).Nonempty := ⟨0, unitInterval.nonneg' (t := x), h0⟩
  exact (hcl.sSup_mem hne).2

lemma qmsLeftEndpoint_le (x : unitInterval) :
    qmsLeftEndpoint S x ≤ x := by
  refine sSup_le fun y hy ↦ hy.1

lemma le_qmsLeftEndpoint_of_mem {s x : unitInterval} (hs : s ∈ S) (hsx : s ≤ x) :
    s ≤ qmsLeftEndpoint S x :=
  le_sSup ⟨hsx, hs⟩

lemma qmsRightEndpoint_mem (hS : IsClosed S) (h1 : (1 : unitInterval) ∈ S) (x : unitInterval) :
    qmsRightEndpoint S x ∈ S := by
  have hcl : IsClosed (Set.Ici x ∩ S) := isClosed_Ici.inter hS
  have hne : (Set.Ici x ∩ S).Nonempty := ⟨1, unitInterval.le_one' (t := x), h1⟩
  exact (hcl.sInf_mem hne).2

lemma le_qmsRightEndpoint (x : unitInterval) :
    x ≤ qmsRightEndpoint S x := by
  refine le_sInf fun y hy ↦ hy.1

lemma qmsRightEndpoint_le_of_mem {s x : unitInterval} (hs : s ∈ S) (hxs : x ≤ s) :
    qmsRightEndpoint S x ≤ s :=
  sInf_le ⟨hxs, hs⟩

lemma qmsLeftEndpoint_le_qmsRightEndpoint (x : unitInterval) :
    qmsLeftEndpoint S x ≤ qmsRightEndpoint S x :=
  (qmsLeftEndpoint_le x).trans (le_qmsRightEndpoint x)

@[simp] lemma qmsLeftEndpoint_of_mem {x : unitInterval}
    (hx : x ∈ S) : qmsLeftEndpoint S x = x :=
  le_antisymm (qmsLeftEndpoint_le x) (le_qmsLeftEndpoint_of_mem hx le_rfl)

@[simp] lemma qmsRightEndpoint_of_mem {x : unitInterval}
    (hx : x ∈ S) : qmsRightEndpoint S x = x :=
  le_antisymm (qmsRightEndpoint_le_of_mem hx le_rfl) (le_qmsRightEndpoint x)

lemma qmsRatio_of_mem {x : unitInterval} (hx : x ∈ S) : qmsRatio S x = 1 := by
  rw [qmsRatio_def, qmsLeftEndpoint_of_mem hx, qmsRightEndpoint_of_mem hx,
    ite_eq_right_iff]
  exact fun h ↦ absurd h (lt_irrefl x)

lemma qmsRatio_mem_Icc (x : unitInterval) : qmsRatio S x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [qmsRatio_def]
  split_ifs with hlt
  · have hden : 0 < (qmsRightEndpoint S x : ℝ) - qmsLeftEndpoint S x :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
    have hx1 : (qmsLeftEndpoint S x : ℝ) ≤ x := Subtype.coe_le_coe.mpr (qmsLeftEndpoint_le x)
    have hx2 : (x : ℝ) ≤ qmsRightEndpoint S x := Subtype.coe_le_coe.mpr (le_qmsRightEndpoint x)
    refine ⟨div_nonneg (sub_nonneg.mpr hx1) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

lemma qmsLeftEndpoint_eq_of_Ioo_subset_compl {a b x : unitInterval}
    (ha : a ∈ S) (hdisj : ∀ z ∈ Set.Ioo a b, z ∉ S) (hx : x ∈ Set.Ioo a b) :
    qmsLeftEndpoint S x = a := by
  refine le_antisymm ?_ (le_qmsLeftEndpoint_of_mem ha hx.1.le)
  refine sSup_le fun y ⟨hyx, hyS⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  exact hdisj y ⟨hlt, hyx.trans_lt hx.2⟩ hyS

lemma qmsRightEndpoint_eq_of_Ioo_subset_compl {a b x : unitInterval}
    (hb : b ∈ S) (hdisj : ∀ z ∈ Set.Ioo a b, z ∉ S) (hx : x ∈ Set.Ioo a b) :
    qmsRightEndpoint S x = b := by
  refine le_antisymm (qmsRightEndpoint_le_of_mem hb hx.2.le) ?_
  refine le_sInf fun y ⟨hxy, hyS⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  exact hdisj y ⟨hx.1.trans_le hxy, hlt⟩ hyS

lemma qmsRatio_of_Ioo_subset_compl {a b x : unitInterval}
    (ha : a ∈ S) (hb : b ∈ S) (hdisj : ∀ z ∈ Set.Ioo a b, z ∉ S) (hx : x ∈ Set.Ioo a b) :
    qmsRatio S x = ((x : ℝ) - a) / ((b : ℝ) - a) := by
  rw [qmsRatio_def, qmsLeftEndpoint_eq_of_Ioo_subset_compl ha hdisj hx,
    qmsRightEndpoint_eq_of_Ioo_subset_compl hb hdisj hx,
    ite_eq_left_iff]
  exact fun h ↦ absurd (hx.1.trans hx.2) h

lemma qmsLeftEndpoint_right_le_of_le (hS : IsClosed S) (h0 : (0 : unitInterval) ∈ S)
    (h1 : (1 : unitInterval) ∈ S) {u v : unitInterval} (huv : u ≤ v)
    (hnot : ¬ (qmsLeftEndpoint S u = qmsLeftEndpoint S v ∧
      qmsRightEndpoint S u = qmsRightEndpoint S v)) :
    qmsRightEndpoint S u ≤ qmsLeftEndpoint S v := by
  by_contra hlt; push Not at hlt
  have hlu : qmsLeftEndpoint S u ≤ qmsLeftEndpoint S v := by
    by_contra hvl; push Not at hvl
    have hu1 : qmsLeftEndpoint S u ≤ v := (qmsLeftEndpoint_le u).trans huv
    exact hvl.not_ge (le_qmsLeftEndpoint_of_mem (qmsLeftEndpoint_mem hS h0 u) hu1)
  have hru : qmsRightEndpoint S u ≤ qmsRightEndpoint S v := by
    by_contra hvr; push Not at hvr
    have hv1 : u ≤ qmsRightEndpoint S v := huv.trans (le_qmsRightEndpoint v)
    exact hvr.not_ge (qmsRightEndpoint_le_of_mem (qmsRightEndpoint_mem hS h1 v) hv1)
  rcases eq_or_lt_of_le hlu with hl_eq | hl_lt
  · have hr_lt : qmsRightEndpoint S u < qmsRightEndpoint S v :=
      lt_of_le_of_ne hru (fun hr_eq ↦ hnot ⟨hl_eq, hr_eq⟩)
    have hmem : qmsRightEndpoint S u ∈ Set.Ici v ∩ S := by
      by_contra hnot_mem
      have hlt_v : qmsRightEndpoint S u < v := by
        by_contra hv_le; push Not at hv_le
        exact hnot_mem ⟨hv_le, qmsRightEndpoint_mem hS h1 u⟩
      have hle_lv := le_qmsLeftEndpoint_of_mem (qmsRightEndpoint_mem hS h1 u) hlt_v.le
      exact hlt.not_ge hle_lv
    exact hr_lt.not_ge (sInf_le hmem)
  · have hmem : qmsLeftEndpoint S v ∈ Set.Iic u ∩ S := by
      have hle_u : qmsLeftEndpoint S v ≤ u := by
        by_contra hu_lt; push Not at hu_lt
        exact hlt.not_ge (qmsRightEndpoint_le_of_mem (qmsLeftEndpoint_mem hS h0 v) hu_lt.le)
      exact ⟨hle_u, qmsLeftEndpoint_mem hS h0 v⟩
    exact hl_lt.not_ge (le_sSup hmem)

private def interp1D (S : Set unitInterval) (f : unitInterval → ℝ) (x : unitInterval) : ℝ :=
  (1 - qmsRatio S x) * f (qmsLeftEndpoint S x) + qmsRatio S x * f (qmsRightEndpoint S x)

private lemma interp1D_of_mem (f : unitInterval → ℝ) {x : unitInterval} (hx : x ∈ S) :
    interp1D S f x = f x := by
  rw [interp1D, qmsRatio_of_mem hx, qmsRightEndpoint_of_mem hx]
  ring

private lemma interp1D_eq_linear (f : unitInterval → ℝ) (x : unitInterval) :
    interp1D S f x = f (qmsLeftEndpoint S x) +
      qmsRatio S x * (f (qmsRightEndpoint S x) - f (qmsLeftEndpoint S x)) := by
  rw [interp1D]; ring

private lemma interp1D_id (x : unitInterval) : interp1D S (fun t ↦ (t : ℝ)) x = x := by
  rw [interp1D, qmsRatio_def]
  split_ifs with hlt
  · have hne : (qmsRightEndpoint S x : ℝ) - qmsLeftEndpoint S x ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr hlt).ne'
    field_simp [hne]; ring
  · have heq : qmsLeftEndpoint S x = qmsRightEndpoint S x :=
      le_antisymm (qmsLeftEndpoint_le_qmsRightEndpoint x) (not_lt.mp hlt)
    have hle := qmsLeftEndpoint_le (S := S) x
    have hge := le_qmsRightEndpoint (S := S) x
    have hxr : qmsRightEndpoint S x = x := le_antisymm (heq ▸ hle) hge
    rw [hxr]; ring

private lemma interp1D_mono_and_lipschitz (hS : IsClosed S) (h0 : (0 : unitInterval) ∈ S)
    (h1 : (1 : unitInterval) ∈ S) {f : unitInterval → ℝ}
    (hf_mono : ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≤ b → f a ≤ f b)
    (hf_lip : ∀ ⦃a b⦄, a ∈ S → b ∈ S → |f b - f a| ≤ |(b : ℝ) - a|)
    {u v : unitInterval} (huv : u ≤ v) :
    0 ≤ interp1D S f v - interp1D S f u ∧ interp1D S f v - interp1D S f u ≤ (v : ℝ) - u := by
  have hmem_l : ∀ z, qmsLeftEndpoint S z ∈ S := qmsLeftEndpoint_mem hS h0
  have hmem_r : ∀ z, qmsRightEndpoint S z ∈ S := qmsRightEndpoint_mem hS h1
  have h01 (z : unitInterval) : 0 ≤ f (qmsRightEndpoint S z) - f (qmsLeftEndpoint S z) ∧
      f (qmsRightEndpoint S z) - f (qmsLeftEndpoint S z) ≤
        (qmsRightEndpoint S z : ℝ) - qmsLeftEndpoint S z := by
    have hle := qmsLeftEndpoint_le_qmsRightEndpoint (S := S) z
    refine ⟨sub_nonneg.mpr (hf_mono (hmem_l z) (hmem_r z) hle), ?_⟩
    have hlip := hf_lip (hmem_l z) (hmem_r z)
    rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono (hmem_l z) (hmem_r z) hle)),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))] at hlip
    exact hlip
  by_cases hsame : qmsLeftEndpoint S u = qmsLeftEndpoint S v ∧
      qmsRightEndpoint S u = qmsRightEndpoint S v
  · rw [interp1D_eq_linear f u, interp1D_eq_linear f v, hsame.1, hsame.2]
    have hdiff :
        (f (qmsLeftEndpoint S v) + qmsRatio S v *
            (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v))) -
          (f (qmsLeftEndpoint S v) + qmsRatio S u *
            (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v))) =
        (qmsRatio S v - qmsRatio S u) *
          (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v)) := by ring
    rw [hdiff]
    rcases eq_or_lt_of_le (qmsLeftEndpoint_le_qmsRightEndpoint (S := S) v) with heq | hlt
    · have hfu : f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v) = 0 := by rw [heq, sub_self]
      rw [hfu, mul_zero]
      exact ⟨le_rfl, sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv)⟩
    · have hden : 0 < (qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v :=
        sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
      have hru_eq : qmsRatio S u =
          ((u : ℝ) - qmsLeftEndpoint S v) /
            ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v) := by
        rw [qmsRatio_def, hsame.1, hsame.2, ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
      have hrv_eq : qmsRatio S v =
          ((v : ℝ) - qmsLeftEndpoint S v) /
            ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v) := by
        rw [qmsRatio_def, ite_eq_left_iff.mpr fun nh ↦ absurd hlt nh]
      have hrat : qmsRatio S v - qmsRatio S u =
          ((v : ℝ) - u) / ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v) := by
        rw [hrv_eq, hru_eq]; ring
      rw [hrat]
      have hvu_nn : (0 : ℝ) ≤ (v : ℝ) - u := sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv)
      refine ⟨mul_nonneg (div_nonneg hvu_nn hden.le) (h01 v).1, ?_⟩
      calc (((v : ℝ) - u) / ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
            (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v))
          ≤ (((v : ℝ) - u) / ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
              ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v) :=
            mul_le_mul_of_nonneg_left (h01 v).2 (div_nonneg hvu_nn hden.le)
        _ = (v : ℝ) - u := div_mul_cancel₀ _ hden.ne'
  · have hmid : qmsRightEndpoint S u ≤ qmsLeftEndpoint S v :=
      qmsLeftEndpoint_right_le_of_le hS h0 h1 huv hsame
    have hru_mem := interp1D_eq_linear (S := S) f u
    have hrv_mem := interp1D_eq_linear (S := S) f v
    have hu_le : interp1D S f u ≤ f (qmsRightEndpoint S u) := by
      have h1_nn : qmsRatio S u ≤ 1 := (qmsRatio_mem_Icc (S := S) u).2
      have := mul_le_mul_of_nonneg_right h1_nn (h01 u).1
      linarith [hru_mem]
    have hv_ge : f (qmsLeftEndpoint S v) ≤ interp1D S f v := by
      have h0_nn : 0 ≤ qmsRatio S v := (qmsRatio_mem_Icc (S := S) v).1
      have := mul_nonneg h0_nn (h01 v).1
      linarith [hrv_mem]
    have hmid_f : f (qmsRightEndpoint S u) ≤ f (qmsLeftEndpoint S v) :=
      hf_mono (hmem_r u) (hmem_l v) hmid
    have hsub_u : f (qmsRightEndpoint S u) - interp1D S f u ≤
        (qmsRightEndpoint S u : ℝ) - u := by
      rw [interp1D, qmsRatio_def]
      split_ifs with hlt
      · have hden : 0 < (qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u :=
          sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
        have hfac : f (qmsRightEndpoint S u) -
            ((1 - ((u : ℝ) - qmsLeftEndpoint S u) /
                ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u)) *
                f (qmsLeftEndpoint S u) +
              (((u : ℝ) - qmsLeftEndpoint S u) /
                ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u)) *
                f (qmsRightEndpoint S u)) =
            (((qmsRightEndpoint S u : ℝ) - u) /
              ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u)) *
              (f (qmsRightEndpoint S u) - f (qmsLeftEndpoint S u)) := by
          field_simp [hden.ne']; ring
        rw [hfac]
        have hur_nn : (0 : ℝ) ≤ (qmsRightEndpoint S u : ℝ) - u :=
          sub_nonneg.mpr (Subtype.coe_le_coe.mpr (le_qmsRightEndpoint (S := S) u))
        calc (((qmsRightEndpoint S u : ℝ) - u) /
              ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u)) *
              (f (qmsRightEndpoint S u) - f (qmsLeftEndpoint S u))
            ≤ (((qmsRightEndpoint S u : ℝ) - u) /
                ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u)) *
                ((qmsRightEndpoint S u : ℝ) - qmsLeftEndpoint S u) :=
              mul_le_mul_of_nonneg_left (h01 u).2 (div_nonneg hur_nn hden.le)
          _ = (qmsRightEndpoint S u : ℝ) - u := div_mul_cancel₀ _ hden.ne'
      · have heq : qmsLeftEndpoint S u = qmsRightEndpoint S u :=
          le_antisymm (qmsLeftEndpoint_le_qmsRightEndpoint (S := S) u) (not_lt.mp hlt)
        have hxr : qmsRightEndpoint S u = u :=
          le_antisymm (heq ▸ qmsLeftEndpoint_le (S := S) u) (le_qmsRightEndpoint (S := S) u)
        rw [hxr]; ring_nf; exact le_rfl
    have hsub_v : interp1D S f v - f (qmsLeftEndpoint S v) ≤
        (v : ℝ) - qmsLeftEndpoint S v := by
      rw [interp1D, qmsRatio_def]
      split_ifs with hlt
      · have hden : 0 < (qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v :=
          sub_pos.mpr (Subtype.coe_lt_coe.mpr hlt)
        have hfac : ((1 - ((v : ℝ) - qmsLeftEndpoint S v) /
                ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
                f (qmsLeftEndpoint S v) +
              (((v : ℝ) - qmsLeftEndpoint S v) /
                ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
                f (qmsRightEndpoint S v)) -
            f (qmsLeftEndpoint S v) =
            (((v : ℝ) - qmsLeftEndpoint S v) /
              ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
              (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v)) := by
          field_simp [hden.ne']; ring
        rw [hfac]
        have hvl_nn : (0 : ℝ) ≤ (v : ℝ) - qmsLeftEndpoint S v :=
          sub_nonneg.mpr (Subtype.coe_le_coe.mpr (qmsLeftEndpoint_le (S := S) v))
        calc (((v : ℝ) - qmsLeftEndpoint S v) /
              ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
              (f (qmsRightEndpoint S v) - f (qmsLeftEndpoint S v))
            ≤ (((v : ℝ) - qmsLeftEndpoint S v) /
                ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v)) *
                ((qmsRightEndpoint S v : ℝ) - qmsLeftEndpoint S v) :=
              mul_le_mul_of_nonneg_left (h01 v).2 (div_nonneg hvl_nn hden.le)
          _ = (v : ℝ) - qmsLeftEndpoint S v := div_mul_cancel₀ _ hden.ne'
      · have heq : qmsLeftEndpoint S v = qmsRightEndpoint S v :=
          le_antisymm (qmsLeftEndpoint_le_qmsRightEndpoint (S := S) v) (not_lt.mp hlt)
        have hxl : qmsLeftEndpoint S v = v :=
          le_antisymm (qmsLeftEndpoint_le (S := S) v) (heq ▸ le_qmsRightEndpoint (S := S) v)
        have hxr : qmsRightEndpoint S v = v := heq.symm.trans hxl
        rw [hxl, hxr]; ring_nf; exact le_rfl
    have hmid_lip : f (qmsLeftEndpoint S v) - f (qmsRightEndpoint S u) ≤
        (qmsLeftEndpoint S v : ℝ) - qmsRightEndpoint S u := by
      have hlip := hf_lip (hmem_r u) (hmem_l v)
      rw [abs_of_nonneg (sub_nonneg.mpr hmid_f),
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hmid))] at hlip
      exact hlip
    refine ⟨by linarith, by linarith⟩

private lemma interp1D_monotone_of_pointwise_le (h0 : (0 : unitInterval) ∈ S)
    (h1 : (1 : unitInterval) ∈ S) {f g : unitInterval → ℝ}
    (hfg : ∀ s ∈ S, f s ≤ g s) (hS : IsClosed S) (x : unitInterval) :
    interp1D S f x ≤ interp1D S g x := by
  have hmem_l : qmsLeftEndpoint S x ∈ S := qmsLeftEndpoint_mem hS h0 x
  have hmem_r : qmsRightEndpoint S x ∈ S := qmsRightEndpoint_mem hS h1 x
  have hmem := qmsRatio_mem_Icc (S := S) x
  have h1a : 0 ≤ 1 - qmsRatio S x := sub_nonneg.mpr hmem.2
  rw [interp1D, interp1D]
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg _ hmem_l) h1a)
    (mul_le_mul_of_nonneg_left (hfg _ hmem_r) hmem.1)

private lemma interp1D_diff_le_of_pointwise_le (h0 : (0 : unitInterval) ∈ S)
    (h1 : (1 : unitInterval) ∈ S) {f g : unitInterval → ℝ} {c : ℝ}
    (hfg : ∀ s ∈ S, |g s - f s| ≤ c) (hS : IsClosed S) (x : unitInterval) :
    |interp1D S g x - interp1D S f x| ≤ c := by
  have hmem_l : qmsLeftEndpoint S x ∈ S := qmsLeftEndpoint_mem hS h0 x
  have hmem_r : qmsRightEndpoint S x ∈ S := qmsRightEndpoint_mem hS h1 x
  have hmem := qmsRatio_mem_Icc (S := S) x
  have h1a : 0 ≤ 1 - qmsRatio S x := sub_nonneg.mpr hmem.2
  rw [interp1D, interp1D]
  have hrew :
      ((1 - qmsRatio S x) * g (qmsLeftEndpoint S x) + qmsRatio S x * g (qmsRightEndpoint S x)) -
        ((1 - qmsRatio S x) * f (qmsLeftEndpoint S x) + qmsRatio S x * f (qmsRightEndpoint S x)) =
      (1 - qmsRatio S x) * (g (qmsLeftEndpoint S x) - f (qmsLeftEndpoint S x)) +
        qmsRatio S x * (g (qmsRightEndpoint S x) - f (qmsRightEndpoint S x)) := by ring
  rw [hrew]
  calc |(1 - qmsRatio S x) * (g (qmsLeftEndpoint S x) - f (qmsLeftEndpoint S x)) +
          qmsRatio S x * (g (qmsRightEndpoint S x) - f (qmsRightEndpoint S x))|
      ≤ |(1 - qmsRatio S x) * (g (qmsLeftEndpoint S x) - f (qmsLeftEndpoint S x))| +
          |qmsRatio S x * (g (qmsRightEndpoint S x) - f (qmsRightEndpoint S x))| := abs_add_le _ _
    _ = (1 - qmsRatio S x) * |g (qmsLeftEndpoint S x) - f (qmsLeftEndpoint S x)| +
          qmsRatio S x * |g (qmsRightEndpoint S x) - f (qmsRightEndpoint S x)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg hmem.1]
    _ ≤ (1 - qmsRatio S x) * c + qmsRatio S x * c :=
        add_le_add (mul_le_mul_of_nonneg_left (hfg _ hmem_l) h1a)
          (mul_le_mul_of_nonneg_left (hfg _ hmem_r) hmem.1)
    _ = c := by ring

end Qms1D

/-! ### 2. Quesada-Molina–Sempi Extension Theorem -/

/-- The **Quesada-Molina–Sempi bilinear extension** of a sub-quasi-copula `Q₀` on `S₁ × S₂`
to the full unit square `unitInterval × unitInterval`. -/
def qmsExtension (S₁ S₂ : Set unitInterval) (Q₀ : unitInterval → unitInterval → ℝ)
    (x y : unitInterval) : ℝ :=
  let x₁ := qmsLeftEndpoint S₁ x
  let x₂ := qmsRightEndpoint S₁ x
  let y₁ := qmsLeftEndpoint S₂ y
  let y₂ := qmsRightEndpoint S₂ y
  let α := qmsRatio S₁ x
  let β := qmsRatio S₂ y
  (1 - α) * (1 - β) * Q₀ x₁ y₁ + (1 - α) * β * Q₀ x₁ y₂ +
    α * (1 - β) * Q₀ x₂ y₁ + α * β * Q₀ x₂ y₂

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.qmsExtension`. -/
theorem qmsExtension_def (S₁ S₂ : Set unitInterval) (Q₀ : unitInterval → unitInterval → ℝ)
    (x y : unitInterval) :
    qmsExtension S₁ S₂ Q₀ x y =
      (1 - qmsRatio S₁ x) * (1 - qmsRatio S₂ y) *
          Q₀ (qmsLeftEndpoint S₁ x) (qmsLeftEndpoint S₂ y) +
        (1 - qmsRatio S₁ x) * qmsRatio S₂ y *
          Q₀ (qmsLeftEndpoint S₁ x) (qmsRightEndpoint S₂ y) +
        qmsRatio S₁ x * (1 - qmsRatio S₂ y) *
          Q₀ (qmsRightEndpoint S₁ x) (qmsLeftEndpoint S₂ y) +
        qmsRatio S₁ x * qmsRatio S₂ y *
          Q₀ (qmsRightEndpoint S₁ x) (qmsRightEndpoint S₂ y) := (rfl)

private lemma qmsExtension_eq_interp1D (S₁ S₂ : Set unitInterval)
    (Q₀ : unitInterval → unitInterval → ℝ) (x y : unitInterval) :
    qmsExtension S₁ S₂ Q₀ x y = interp1D S₂ (fun v ↦ interp1D S₁ (fun u ↦ Q₀ u v) x) y := by
  simp only [qmsExtension_def, interp1D]
  ring

private lemma qmsExtension_eq_interp1D_swap (S₁ S₂ : Set unitInterval)
    (Q₀ : unitInterval → unitInterval → ℝ) (x y : unitInterval) :
    qmsExtension S₁ S₂ Q₀ x y = interp1D S₁ (fun u ↦ interp1D S₂ (fun v ↦ Q₀ u v) y) x := by
  simp only [qmsExtension_def, interp1D]
  ring

/-- **Quesada-Molina–Sempi Extension Theorem**: if `S₁, S₂` are closed subsets of `unitInterval`
containing `0` and `1` and `Q₀` is a sub-quasi-copula on `S₁ × S₂`, then `qmsExtension S₁ S₂ Q₀`
satisfies `IsQuasiCopula`. -/
theorem isQuasiCopula_qmsExtension {S₁ S₂ : Set unitInterval}
    (hS₁ : IsClosed S₁) (hS₁_0 : (0 : unitInterval) ∈ S₁) (hS₁_1 : (1 : unitInterval) ∈ S₁)
    (hS₂ : IsClosed S₂) (hS₂_0 : (0 : unitInterval) ∈ S₂) (hS₂_1 : (1 : unitInterval) ∈ S₂)
    {Q₀ : unitInterval → unitInterval → ℝ} (hQ₀ : IsSubQuasiCopula S₁ S₂ Q₀) :
    IsQuasiCopula (qmsExtension S₁ S₂ Q₀) := by
  let F : unitInterval → unitInterval → ℝ := fun u v ↦ interp1D S₁ (fun s ↦ Q₀ s v) u
  have hF_zero_r (u : unitInterval) : F u 0 = 0 := by
    simp only [F, interp1D]
    have h1 := hQ₀.1 (qmsLeftEndpoint S₁ u) (qmsLeftEndpoint_mem hS₁ hS₁_0 u)
    have h2 := hQ₀.1 (qmsRightEndpoint S₁ u) (qmsRightEndpoint_mem hS₁ hS₁_1 u)
    rw [h1, h2]; ring
  have hF_one_r (u : unitInterval) : F u 1 = u := by
    have hsum : ∀ s ∈ S₁, Q₀ s 1 = (s : ℝ) := fun s hs ↦ hQ₀.2.2.1 s hs
    simp only [F, interp1D, hsum _ (qmsLeftEndpoint_mem hS₁ hS₁_0 u),
      hsum _ (qmsRightEndpoint_mem hS₁ hS₁_1 u)]
    simpa [interp1D] using interp1D_id (S := S₁) u
  have hF_mono_v (u : unitInterval) ⦃v₁ v₂ : unitInterval⦄ (hv₁ : v₁ ∈ S₂) (hv₂ : v₂ ∈ S₂)
      (hv : v₁ ≤ v₂) : F u v₁ ≤ F u v₂ :=
    interp1D_monotone_of_pointwise_le hS₁_0 hS₁_1
      (fun s hs ↦ hQ₀.2.2.2.2.2.1 s hs hv₁ hv₂ hv) hS₁ u
  have hF_lip_v (u : unitInterval) ⦃v₁ v₂ : unitInterval⦄ (hv₁ : v₁ ∈ S₂) (hv₂ : v₂ ∈ S₂) :
      |F u v₂ - F u v₁| ≤ |(v₂ : ℝ) - v₁| :=
    interp1D_diff_le_of_pointwise_le hS₁_0 hS₁_1
      (fun s hs ↦ by simpa using hQ₀.2.2.2.2.2.2 hs hs hv₁ hv₂) hS₁ u
  have hmono_r : ∀ u, Monotone fun v ↦ qmsExtension S₁ S₂ Q₀ u v := by
    intro u v₁ v₂ hv
    have h1 := interp1D_mono_and_lipschitz hS₂ hS₂_0 hS₂_1 (hF_mono_v u) (hF_lip_v u) hv
    dsimp only
    rw [qmsExtension_eq_interp1D, qmsExtension_eq_interp1D]
    linarith [h1.1]
  have hlip_r (u v₁ v₂ : unitInterval) :
      |qmsExtension S₁ S₂ Q₀ u v₂ - qmsExtension S₁ S₂ Q₀ u v₁| ≤ |(v₂ : ℝ) - v₁| := by
    rw [qmsExtension_eq_interp1D, qmsExtension_eq_interp1D]
    rcases le_total v₁ v₂ with hv | hv
    · have h := interp1D_mono_and_lipschitz hS₂ hS₂_0 hS₂_1 (hF_mono_v u) (hF_lip_v u) hv
      rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]
      exact h.2
    · have h := interp1D_mono_and_lipschitz hS₂ hS₂_0 hS₂_1 (hF_mono_v u) (hF_lip_v u) hv
      rw [abs_sub_comm, abs_sub_comm (v₂ : ℝ) (v₁ : ℝ), abs_of_nonneg h.1,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]
      exact h.2
  let G : unitInterval → unitInterval → ℝ := fun u v ↦ interp1D S₂ (fun t ↦ Q₀ u t) v
  have hG_mono_l (v : unitInterval) ⦃u₁ u₂ : unitInterval⦄ (hu₁ : u₁ ∈ S₁) (hu₂ : u₂ ∈ S₁)
      (hu : u₁ ≤ u₂) : G u₁ v ≤ G u₂ v :=
    interp1D_monotone_of_pointwise_le hS₂_0 hS₂_1
      (fun t ht ↦ hQ₀.2.2.2.2.1 t ht hu₁ hu₂ hu) hS₂ v
  have hG_lip_l (v : unitInterval) ⦃u₁ u₂ : unitInterval⦄ (hu₁ : u₁ ∈ S₁) (hu₂ : u₂ ∈ S₁) :
      |G u₂ v - G u₁ v| ≤ |(u₂ : ℝ) - u₁| :=
    interp1D_diff_le_of_pointwise_le hS₂_0 hS₂_1
      (fun t ht ↦ by simpa using hQ₀.2.2.2.2.2.2 hu₁ hu₂ ht ht) hS₂ v
  have hmono_l : ∀ v, Monotone fun u ↦ qmsExtension S₁ S₂ Q₀ u v := by
    intro v u₁ u₂ hu
    have h1 := interp1D_mono_and_lipschitz hS₁ hS₁_0 hS₁_1 (hG_mono_l v) (hG_lip_l v) hu
    dsimp only
    rw [qmsExtension_eq_interp1D_swap, qmsExtension_eq_interp1D_swap]
    linarith [h1.1]
  have hlip_l (v u₁ u₂ : unitInterval) :
      |qmsExtension S₁ S₂ Q₀ u₂ v - qmsExtension S₁ S₂ Q₀ u₁ v| ≤ |(u₂ : ℝ) - u₁| := by
    rw [qmsExtension_eq_interp1D_swap, qmsExtension_eq_interp1D_swap]
    rcases le_total u₁ u₂ with hu | hu
    · have h := interp1D_mono_and_lipschitz hS₁ hS₁_0 hS₁_1 (hG_mono_l v) (hG_lip_l v) hu
      rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
      exact h.2
    · have h := interp1D_mono_and_lipschitz hS₁ hS₁_0 hS₁_1 (hG_mono_l v) (hG_lip_l v) hu
      rw [abs_sub_comm, abs_sub_comm (u₂ : ℝ) (u₁ : ℝ), abs_of_nonneg h.1,
        abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
      exact h.2
  rw [isQuasiCopula_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, hmono_l, hmono_r, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  · rw [qmsExtension_eq_interp1D, interp1D_of_mem _ hS₂_0]; exact hF_zero_r u
  · rw [qmsExtension_eq_interp1D_swap, interp1D_of_mem _ hS₁_0]
    simp only [interp1D]
    rw [hQ₀.2.1 (qmsLeftEndpoint S₂ v) (qmsLeftEndpoint_mem hS₂ hS₂_0 v),
      hQ₀.2.1 (qmsRightEndpoint S₂ v) (qmsRightEndpoint_mem hS₂ hS₂_1 v)]
    ring
  · rw [qmsExtension_eq_interp1D, interp1D_of_mem _ hS₂_1]; exact hF_one_r u
  · rw [qmsExtension_eq_interp1D_swap, interp1D_of_mem _ hS₁_1]
    simp only [interp1D, hQ₀.2.2.2.1 _ (qmsLeftEndpoint_mem hS₂ hS₂_0 v),
      hQ₀.2.2.2.1 _ (qmsRightEndpoint_mem hS₂ hS₂_1 v)]
    simpa [interp1D] using interp1D_id (S := S₂) v
  · calc |qmsExtension S₁ S₂ Q₀ u₂ v₂ - qmsExtension S₁ S₂ Q₀ u₁ v₁|
        = |(qmsExtension S₁ S₂ Q₀ u₂ v₂ - qmsExtension S₁ S₂ Q₀ u₁ v₂) +
            (qmsExtension S₁ S₂ Q₀ u₁ v₂ - qmsExtension S₁ S₂ Q₀ u₁ v₁)| := by ring_nf
      _ ≤ |qmsExtension S₁ S₂ Q₀ u₂ v₂ - qmsExtension S₁ S₂ Q₀ u₁ v₂| +
            |qmsExtension S₁ S₂ Q₀ u₁ v₂ - qmsExtension S₁ S₂ Q₀ u₁ v₁| := abs_add_le _ _
      _ ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| :=
          add_le_add (hlip_l v₂ u₁ u₂) (hlip_r u₁ v₁ v₂)

/-- Bundled Quesada-Molina–Sempi extension of a `QuasiCopula` from `S₁ × S₂`. -/
def QuasiCopula.qmsExtension (Q : QuasiCopula) {S₁ S₂ : Set unitInterval}
    (hS₁ : IsClosed S₁) (hS₁_0 : (0 : unitInterval) ∈ S₁) (hS₁_1 : (1 : unitInterval) ∈ S₁)
    (hS₂ : IsClosed S₂) (hS₂_0 : (0 : unitInterval) ∈ S₂) (hS₂_1 : (1 : unitInterval) ∈ S₂) :
    QuasiCopula :=
  QuasiCopula.ofIsQuasiCopula (PaperLib.ProbabilityTheory.qmsExtension S₁ S₂ Q)
    (isQuasiCopula_qmsExtension hS₁ hS₁_0 hS₁_1 hS₂ hS₂_0 hS₂_1 (Q.isSubQuasiCopula S₁ S₂))

/-- Pointwise evaluation of `QuasiCopula.qmsExtension`. -/
@[simp, grind =] theorem QuasiCopula.qmsExtension_apply (Q : QuasiCopula)
    {S₁ S₂ : Set unitInterval}
    (hS₁ : IsClosed S₁) (hS₁_0 : (0 : unitInterval) ∈ S₁) (hS₁_1 : (1 : unitInterval) ∈ S₁)
    (hS₂ : IsClosed S₂) (hS₂_0 : (0 : unitInterval) ∈ S₂) (hS₂_1 : (1 : unitInterval) ∈ S₂)
    (x y : unitInterval) :
    Q.qmsExtension hS₁ hS₁_0 hS₁_1 hS₂ hS₂_0 hS₂_1 x y =
      PaperLib.ProbabilityTheory.qmsExtension S₁ S₂ Q x y := by
  rw [QuasiCopula.qmsExtension, QuasiCopula.ofIsQuasiCopula_apply]

/-- On `S₁ × S₂`, `qmsExtension` agrees identically with `Q₀`. -/
theorem qmsExtension_eq_of_mem {S₁ S₂ : Set unitInterval} (Q₀ : unitInterval → unitInterval → ℝ)
    {x y : unitInterval} (hx : x ∈ S₁) (hy : y ∈ S₂) :
    qmsExtension S₁ S₂ Q₀ x y = Q₀ x y := by
  rw [qmsExtension_def, qmsRatio_of_mem hx, qmsRatio_of_mem hy,
    qmsRightEndpoint_of_mem hx, qmsRightEndpoint_of_mem hy]
  ring

/-- On `(a, b) × {y}` with `(a, b) ∩ S₁ = ∅` (`a, b ∈ S₁`) and `y ∈ S₂`, `qmsExtension` is
linear in `x`. -/
theorem qmsExtension_of_Ioo_left_mem_right {S₁ S₂ : Set unitInterval}
    (Q₀ : unitInterval → unitInterval → ℝ)
    {a b x y : unitInterval} (ha : a ∈ S₁) (hb : b ∈ S₁)
    (hdisj : ∀ z ∈ Set.Ioo a b, z ∉ S₁) (hx : x ∈ Set.Ioo a b) (hy : y ∈ S₂) :
    qmsExtension S₁ S₂ Q₀ x y =
      (((b : ℝ) - x) / ((b : ℝ) - a)) * Q₀ a y +
        (((x : ℝ) - a) / ((b : ℝ) - a)) * Q₀ b y := by
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (hx.1.trans hx.2)).ne'
  rw [qmsExtension_def, qmsLeftEndpoint_eq_of_Ioo_subset_compl ha hdisj hx,
    qmsRightEndpoint_eq_of_Ioo_subset_compl hb hdisj hx,
    qmsRatio_of_Ioo_subset_compl ha hb hdisj hx,
    qmsRatio_of_mem hy, qmsRightEndpoint_of_mem hy]
  field_simp [hba]; ring

/-- On `{x} × (c, d)` with `x ∈ S₁` and `(c, d) ∩ S₂ = ∅` (`c, d ∈ S₂`), `qmsExtension` is
linear in `y`. -/
theorem qmsExtension_of_mem_left_Ioo_right {S₁ S₂ : Set unitInterval}
    (Q₀ : unitInterval → unitInterval → ℝ)
    {x c d y : unitInterval} (hx : x ∈ S₁) (hc : c ∈ S₂) (hd : d ∈ S₂)
    (hdisj : ∀ z ∈ Set.Ioo c d, z ∉ S₂) (hy : y ∈ Set.Ioo c d) :
    qmsExtension S₁ S₂ Q₀ x y =
      (((d : ℝ) - y) / ((d : ℝ) - c)) * Q₀ x c +
        (((y : ℝ) - c) / ((d : ℝ) - c)) * Q₀ x d := by
  have hdc : (d : ℝ) - c ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (hy.1.trans hy.2)).ne'
  rw [qmsExtension_def, qmsRatio_of_mem hx, qmsRightEndpoint_of_mem hx,
    qmsLeftEndpoint_eq_of_Ioo_subset_compl hc hdisj hy,
    qmsRightEndpoint_eq_of_Ioo_subset_compl hd hdisj hy,
    qmsRatio_of_Ioo_subset_compl hc hd hdisj hy]
  field_simp [hdc]; ring

/-- On `(a, b) × (c, d)` with `(a, b) ∩ S₁ = ∅` and `(c, d) ∩ S₂ = ∅`, `qmsExtension` is
bilinear over the four corners `(a, c), (a, d), (b, c), (b, d)`. -/
theorem qmsExtension_of_Ioo_left_Ioo_right {S₁ S₂ : Set unitInterval}
    (Q₀ : unitInterval → unitInterval → ℝ)
    {a b c d x y : unitInterval} (ha : a ∈ S₁) (hb : b ∈ S₁) (hc : c ∈ S₂) (hd : d ∈ S₂)
    (hdisj₁ : ∀ z ∈ Set.Ioo a b, z ∉ S₁) (hdisj₂ : ∀ z ∈ Set.Ioo c d, z ∉ S₂)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo c d) :
    qmsExtension S₁ S₂ Q₀ x y =
      (((b : ℝ) - x) / ((b : ℝ) - a)) * (((d : ℝ) - y) / ((d : ℝ) - c)) * Q₀ a c +
        (((b : ℝ) - x) / ((b : ℝ) - a)) * (((y : ℝ) - c) / ((d : ℝ) - c)) * Q₀ a d +
        (((x : ℝ) - a) / ((b : ℝ) - a)) * (((d : ℝ) - y) / ((d : ℝ) - c)) * Q₀ b c +
        (((x : ℝ) - a) / ((b : ℝ) - a)) * (((y : ℝ) - c) / ((d : ℝ) - c)) * Q₀ b d := by
  have hba : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (hx.1.trans hx.2)).ne'
  have hdc : (d : ℝ) - c ≠ 0 := sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (hy.1.trans hy.2)).ne'
  rw [qmsExtension_def, qmsLeftEndpoint_eq_of_Ioo_subset_compl ha hdisj₁ hx,
    qmsRightEndpoint_eq_of_Ioo_subset_compl hb hdisj₁ hx,
    qmsRatio_of_Ioo_subset_compl ha hb hdisj₁ hx,
    qmsLeftEndpoint_eq_of_Ioo_subset_compl hc hdisj₂ hy,
    qmsRightEndpoint_eq_of_Ioo_subset_compl hd hdisj₂ hy,
    qmsRatio_of_Ioo_subset_compl hc hd hdisj₂ hy]
  field_simp [hba, hdc]; ring

/-! ### 3. Dyadic Strip Mass Ratio and Copula Linear Combination Characterization -/

namespace QuasiCopula

/-- Dyadic grid cell `Q`-volume `V_Q([k/2^n, (k+1)/2^n] × [l/2^n, (l+1)/2^n])`. -/
def dyadicCellVol (Q : QuasiCopula) (n : ℕ) (k l : Fin (2 ^ n)) : ℝ :=
  Q.rectVol (copulaGridPoint (2 ^ n) k.castSucc) (copulaGridPoint (2 ^ n) k.succ)
    (copulaGridPoint (2 ^ n) l.castSucc) (copulaGridPoint (2 ^ n) l.succ)

/-- Definitional unfolding of `QuasiCopula.dyadicCellVol`. -/
theorem dyadicCellVol_def (Q : QuasiCopula) (n : ℕ) (k l : Fin (2 ^ n)) :
    Q.dyadicCellVol n k l =
      Q.rectVol (copulaGridPoint (2 ^ n) k.castSucc) (copulaGridPoint (2 ^ n) k.succ)
        (copulaGridPoint (2 ^ n) l.castSucc) (copulaGridPoint (2 ^ n) l.succ) := (rfl)

/-- Maximum `2ⁿ`-rescaled positive dyadic vertical or horizontal strip mass of `Q` at level `n`. -/
def dyadicStripPosMass (Q : QuasiCopula) (n : ℕ) : ℝ :=
  max
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 ^ n) ↦
      (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0)
    (Finset.univ.sup' Finset.univ_nonempty fun l : Fin (2 ^ n) ↦
      (2 : ℝ) ^ n * ∑ k : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0)

/-- Definitional unfolding of `QuasiCopula.dyadicStripPosMass`. -/
theorem dyadicStripPosMass_def (Q : QuasiCopula) (n : ℕ) :
    Q.dyadicStripPosMass n =
      max
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 ^ n) ↦
          (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0)
        (Finset.univ.sup' Finset.univ_nonempty fun l : Fin (2 ^ n) ↦
          (2 : ℝ) ^ n * ∑ k : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0) := (rfl)

/-- The **positive dyadic strip mass ratio** `α_Q ∈ [0, ∞]` of `Q`, equal to
`⨆ n ≥ 1, dyadicStripPosMass Q n`. -/
def posMassRatio (Q : QuasiCopula) : ℝ≥0∞ :=
  ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (Q.dyadicStripPosMass n.1)

/-- Definitional unfolding of `QuasiCopula.posMassRatio`. -/
theorem posMassRatio_def (Q : QuasiCopula) :
    Q.posMassRatio = ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (Q.dyadicStripPosMass n.1) := (rfl)

lemma dyadicStripPosMass_nonneg (Q : QuasiCopula) (n : ℕ) : 0 ≤ Q.dyadicStripPosMass n := by
  refine le_max_of_le_left (le_trans ?_
    (Finset.le_sup' (fun k : Fin (2 ^ n) ↦
      (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0)
      (Finset.mem_univ (⟨0, Nat.pow_pos (by norm_num)⟩ : Fin (2 ^ n)))))
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

lemma posMassRatio_le_iff {Q : QuasiCopula} {c : ℝ} (hc : 0 ≤ c) :
    Q.posMassRatio ≤ ENNReal.ofReal c ↔ ∀ n ≥ 1, Q.dyadicStripPosMass n ≤ c := by
  rw [posMassRatio_def, iSup_le_iff]
  constructor
  · intro h n hn
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp (h ⟨n, hn⟩)
  · rintro h ⟨n, hn⟩
    exact ENNReal.ofReal_le_ofReal (h n hn)

lemma exists_posMassRatio_le_of_lt_top {Q : QuasiCopula} (hQ : Q.posMassRatio < ⊤) :
    ∃ c : ℝ, 0 ≤ c ∧ Q.posMassRatio ≤ ENNReal.ofReal c := by
  refine ⟨Q.posMassRatio.toReal, ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal hQ.ne]

end QuasiCopula

namespace Copula

/-- Every bivariate copula `C` has `posMassRatio (Copula.toQuasiCopula C) = 1`. -/
@[simp] theorem posMassRatio_toQuasiCopula (C : Copula) :
    (Copula.toQuasiCopula C).posMassRatio = 1 := by
  have hstrip (n : ℕ) : (Copula.toQuasiCopula C).dyadicStripPosMass n = 1 := by
    have hcell (k l : Fin (2 ^ n)) :
        0 ≤ (Copula.toQuasiCopula C).dyadicCellVol n k l := by
      simpa [QuasiCopula.dyadicCellVol, QuasiCopula.rectVol_def, Copula.rectVol_def] using
        C.rectVol_nonneg (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ k))
          (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ l))
    have hrow (k : Fin (2 ^ n)) :
        (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n),
          max ((Copula.toQuasiCopula C).dyadicCellVol n k l) 0 = 1 := by
      have hgm : ∀ l : Fin (2 ^ n), max ((Copula.toQuasiCopula C).dyadicCellVol n k l) 0 =
          C.gridWeightMatrix (2 ^ n) k l := fun l ↦ by
        rw [max_eq_left (hcell k l)]
        simp [QuasiCopula.dyadicCellVol, QuasiCopula.rectVol_def,
          Copula.gridWeightMatrix_apply, Copula.rectVol_def]
      simp_rw [hgm, (C.isCheckerboardWeightMatrix_gridWeightMatrix (2 ^ n)).sum_row k]
      push_cast; field_simp
    have hcol (l : Fin (2 ^ n)) :
        (2 : ℝ) ^ n * ∑ k : Fin (2 ^ n),
          max ((Copula.toQuasiCopula C).dyadicCellVol n k l) 0 = 1 := by
      have hgm : ∀ k : Fin (2 ^ n), max ((Copula.toQuasiCopula C).dyadicCellVol n k l) 0 =
          C.gridWeightMatrix (2 ^ n) k l := fun k ↦ by
        rw [max_eq_left (hcell k l)]
        simp [QuasiCopula.dyadicCellVol, QuasiCopula.rectVol_def,
          Copula.gridWeightMatrix_apply, Copula.rectVol_def]
      simp_rw [hgm, (C.isCheckerboardWeightMatrix_gridWeightMatrix (2 ^ n)).sum_col l]
      push_cast; field_simp
    simp only [QuasiCopula.dyadicStripPosMass, hrow, hcol, Finset.sup'_const, max_self]
  rw [QuasiCopula.posMassRatio_def]
  simp_rw [hstrip, ENNReal.ofReal_one]
  exact iSup_const

end Copula

namespace QuasiCopula

private lemma fin_sum_sub_all {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  rcases m with _ | m'
  · simp
  · have hsub : Finset.Iic (Fin.last m') = (Finset.univ : Finset (Fin (m' + 1))) := by
      ext i; simp [Fin.le_def, Fin.val_last]; omega
    have hl : (Fin.last m' : Fin (m' + 1)).succ = Fin.last (m' + 1) := rfl
    have h := Fin.sum_Iic_sub (Fin.last m') f
    simpa [hsub, hl] using h

private lemma fin_sum_lt_sub {m : ℕ} (f : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then f i.succ - f i.castSucc else 0) = f p - f 0 := by
  refine Fin.cases (by simp) (fun a ↦ ?_) p
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < (a.succ : ℕ)) = Finset.Iic a := by
    ext i; simp
  rw [← Finset.sum_filter, hfilt]
  exact Fin.sum_Iic_sub a f

private lemma sum_dyadicCellVol_row (Q : QuasiCopula) (n : ℕ) (k : Fin (2 ^ n)) :
    ∑ l : Fin (2 ^ n), Q.dyadicCellVol n k l = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  let g := copulaGridPoint (2 ^ n)
  have htel : (∑ l : Fin (2 ^ n), Q.dyadicCellVol n k l) = ∑ l : Fin (2 ^ n),
      ((Q (g k.succ) (g l.succ) - Q (g k.castSucc) (g l.succ)) -
        (Q (g k.succ) (g l.castSucc) - Q (g k.castSucc) (g l.castSucc))) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [dyadicCellVol, rectVol_def]; ring
  rw [htel, fin_sum_sub_all (fun q ↦ Q (g k.succ) (g q) - Q (g k.castSucc) (g q))]
  dsimp only [g]
  rw [copulaGridPoint_last, copulaGridPoint_zero, Q.one_right, Q.one_right, Q.zero_right,
    Q.zero_right, sub_self, sub_zero, coe_copulaGridPoint_succ_sub_castSucc]

private lemma sum_dyadicCellVol_col (Q : QuasiCopula) (n : ℕ) (l : Fin (2 ^ n)) :
    ∑ k : Fin (2 ^ n), Q.dyadicCellVol n k l = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have hswap : ∀ k : Fin (2 ^ n), Q.dyadicCellVol n k l = Q.swap.dyadicCellVol n l k := fun k ↦ by
    simp only [dyadicCellVol, rectVol_def, swap_apply]; ring
  simp_rw [hswap]
  exact sum_dyadicCellVol_row Q.swap n l

private lemma dyadic_gridWeightMatrix_pair (Q : QuasiCopula) {n : ℕ}
    {c : ℝ} (hc_pos : 1 < c) (hc : Q.dyadicStripPosMass n ≤ c) :
    ∃ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ,
      IsCheckerboardWeightMatrix A ∧ IsCheckerboardWeightMatrix B ∧
      ∀ k l : Fin (2 ^ n), c * A k l + (1 - c) * B k l = Q.dyadicCellVol n k l := by
  let m := 2 ^ n
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ max (Q.dyadicCellVol n k l) 0
  let N : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ max (-Q.dyadicCellVol n k l) 0
  have hsplit (k l : Fin m) : P k l - N k l = Q.dyadicCellVol n k l := by
    dsimp [P, N]
    rcases le_total 0 (Q.dyadicCellVol n k l) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hP_row (k : Fin m) : ∑ l : Fin m, P k l ≤ c * (m : ℝ)⁻¹ := by
    have hsup := le_trans (Finset.le_sup' (fun i : Fin m ↦
      (2 : ℝ) ^ n * ∑ l : Fin m, max (Q.dyadicCellVol n i l) 0) (Finset.mem_univ k))
      (le_trans (le_max_left _ _) hc)
    rw [show (2 : ℝ) ^ n = (m : ℝ) from by simp [m]] at hsup
    calc ∑ l : Fin m, P k l = (m : ℝ)⁻¹ * ((m : ℝ) * ∑ l : Fin m, P k l) := by
          field_simp [hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * c := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = c * (m : ℝ)⁻¹ := mul_comm _ _
  have hP_col (l : Fin m) : ∑ k : Fin m, P k l ≤ c * (m : ℝ)⁻¹ := by
    have hsup := le_trans (Finset.le_sup' (fun j : Fin m ↦
      (2 : ℝ) ^ n * ∑ k : Fin m, max (Q.dyadicCellVol n k j) 0) (Finset.mem_univ l))
      (le_trans (le_max_right _ _) hc)
    rw [show (2 : ℝ) ^ n = (m : ℝ) from by simp [m]] at hsup
    calc ∑ k : Fin m, P k l = (m : ℝ)⁻¹ * ((m : ℝ) * ∑ k : Fin m, P k l) := by
          field_simp [hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * c := mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = c * (m : ℝ)⁻¹ := mul_comm _ _
  let r : Fin m → ℝ := fun k ↦ c * (m : ℝ)⁻¹ - ∑ l : Fin m, P k l
  let s : Fin m → ℝ := fun l ↦ c * (m : ℝ)⁻¹ - ∑ k : Fin m, P k l
  have hr_nn (k : Fin m) : 0 ≤ r k := sub_nonneg.mpr (hP_row k)
  have hs_nn (l : Fin m) : 0 ≤ s l := sub_nonneg.mpr (hP_col l)
  have hsum_rs : ∑ k : Fin m, r k = ∑ l : Fin m, s l := by
    simp only [r, s, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_comm]
  have hsum_r_nn : 0 ≤ ∑ k : Fin m, r k := Finset.sum_nonneg fun k _ ↦ hr_nn k
  let D : ℝ := ∑ k : Fin m, r k
  let E : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ if D = 0 then 0 else r k * s l / D
  have hE_nn (k l : Fin m) : 0 ≤ E k l := by
    dsimp [E]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hr_nn k) (hs_nn l)) hsum_r_nn
  have hE_row (k : Fin m) : ∑ l : Fin m, E k l = r k := by
    dsimp [E]; split_ifs with hD
    · simp only [Finset.sum_const_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hr_nn i).mp hD k (Finset.mem_univ k)
      exact h0.symm
    · simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← hsum_rs]
      change r k * D / D = r k
      exact mul_div_cancel_right₀ (r k) hD
  have hE_col (l : Fin m) : ∑ k : Fin m, E k l = s l := by
    dsimp [E]; split_ifs with hD
    · simp only [Finset.sum_const_zero]
      have hD' : ∑ j : Fin m, s j = 0 := hsum_rs.symm.trans hD
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hs_nn j).mp hD' l (Finset.mem_univ l)
      exact h0.symm
    · simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      change D * s l / D = s l
      exact mul_div_cancel_left₀ (s l) hD
  have hN_row (k : Fin m) : ∑ l : Fin m, N k l = ∑ l : Fin m, P k l - (m : ℝ)⁻¹ := by
    have hsum_diff : ∑ l : Fin m, P k l - ∑ l : Fin m, N k l = (m : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      simpa [m, hsplit] using sum_dyadicCellVol_row Q n k
    linarith
  have hN_col (l : Fin m) : ∑ k : Fin m, N k l = ∑ k : Fin m, P k l - (m : ℝ)⁻¹ := by
    have hsum_diff : ∑ k : Fin m, P k l - ∑ k : Fin m, N k l = (m : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      simpa [m, hsplit] using sum_dyadicCellVol_col Q n l
    linarith
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ c⁻¹ * (P k l + E k l)
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ (c - 1)⁻¹ * (N k l + E k l)
  have hc0 : 0 < c := zero_lt_one.trans hc_pos
  have hc1 : 0 < c - 1 := sub_pos.mpr hc_pos
  have hA : IsCheckerboardWeightMatrix A := by
    rw [isCheckerboardWeightMatrix_iff]
    refine ⟨fun k l ↦ mul_nonneg (inv_nonneg.mpr hc0.le)
      (add_nonneg (le_max_right _ _) (hE_nn k l)), fun k ↦ ?_, fun l ↦ ?_⟩
    · simp only [A, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hE_row k, r]
      rw [add_sub_cancel, inv_mul_cancel_left₀ hc0.ne']
    · simp only [A, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hE_col l, s]
      rw [add_sub_cancel, inv_mul_cancel_left₀ hc0.ne']
  have hB : IsCheckerboardWeightMatrix B := by
    rw [isCheckerboardWeightMatrix_iff]
    refine ⟨fun k l ↦ mul_nonneg (inv_nonneg.mpr hc1.le)
      (add_nonneg (le_max_right _ _) (hE_nn k l)), fun k ↦ ?_, fun l ↦ ?_⟩
    · simp only [B, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hN_row k, hE_row k]
      dsimp [r]
      have hring : (∑ l : Fin m, P k l - (m : ℝ)⁻¹) +
          (c * (m : ℝ)⁻¹ - ∑ l : Fin m, P k l) = (c - 1) * (m : ℝ)⁻¹ := by ring
      rw [hring, inv_mul_cancel_left₀ hc1.ne']
    · simp only [B, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hN_col l, hE_col l]
      dsimp [s]
      have hring : (∑ k : Fin m, P k l - (m : ℝ)⁻¹) +
          (c * (m : ℝ)⁻¹ - ∑ k : Fin m, P k l) = (c - 1) * (m : ℝ)⁻¹ := by ring
      rw [hring, inv_mul_cancel_left₀ hc1.ne']
  refine ⟨A, B, hA, hB, fun k l ↦ ?_⟩
  dsimp [A, B]
  have hca : c * (c⁻¹ * (P k l + E k l)) = P k l + E k l := mul_inv_cancel_left₀ hc0.ne' _
  have hcb : (1 - c) * ((c - 1)⁻¹ * (N k l + E k l)) = -(N k l + E k l) := by
    rw [show (1 - c : ℝ) = -(c - 1) by ring, neg_mul, mul_inv_cancel_left₀ hc1.ne']
  rw [hca, hcb]
  linarith [hsplit k l]

private lemma sum_dyadicCellVol_mul_cellCoverage_mem_Icc (Q : QuasiCopula) (n : ℕ)
    (i : Fin (2 ^ n)) (y : unitInterval) :
    ∑ j : Fin (2 ^ n), Q.dyadicCellVol n i j * (cellCoverage (2 ^ n) j y : ℝ) ∈
      Set.Icc (0 : ℝ) ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  let m := 2 ^ n
  let M : Matrix (Fin m) (Fin m) ℝ := Q.dyadicCellVol n
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsum_pref (r : Fin (m + 1)) :
      ∑ j : Fin m, (if (j : ℕ) < (r : ℕ) then M i j else 0) =
        Q (copulaGridPoint m i.succ) (copulaGridPoint m r) -
          Q (copulaGridPoint m i.castSucc) (copulaGridPoint m r) := by
    have htel : ∀ j : Fin m, (if (j : ℕ) < (r : ℕ) then M i j else 0) =
        if (j : ℕ) < (r : ℕ) then
          (Q (copulaGridPoint m i.succ) (copulaGridPoint m j.succ) -
            Q (copulaGridPoint m i.castSucc) (copulaGridPoint m j.succ)) -
          (Q (copulaGridPoint m i.succ) (copulaGridPoint m j.castSucc) -
            Q (copulaGridPoint m i.castSucc) (copulaGridPoint m j.castSucc))
        else 0 := fun j ↦ by
      split_ifs
      · simp [M, dyadicCellVol, rectVol_def]; ring
      · rfl
    simp_rw [htel]
    rw [fin_sum_lt_sub (fun s ↦ Q (copulaGridPoint m i.succ) (copulaGridPoint m s) -
        Q (copulaGridPoint m i.castSucc) (copulaGridPoint m s)) r,
      copulaGridPoint_zero, Q.zero_right, Q.zero_right, sub_self, sub_zero]
  have hpref_mem (r : Fin (m + 1)) :
      Q (copulaGridPoint m i.succ) (copulaGridPoint m r) -
        Q (copulaGridPoint m i.castSucc) (copulaGridPoint m r) ∈ Set.Icc (0 : ℝ) (m : ℝ)⁻¹ := by
    have hmono := Q.mono_left (monotone_copulaGridPoint m (Fin.castSucc_le_succ i))
      (copulaGridPoint m r)
    have hlip := Q.abs_sub_left (copulaGridPoint m i.castSucc) (copulaGridPoint m i.succ)
      (copulaGridPoint m r)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr
      (monotone_copulaGridPoint m (Fin.castSucc_le_succ i)))),
      coe_copulaGridPoint_succ_sub_castSucc] at hlip
    exact ⟨sub_nonneg.mpr hmono, hlip⟩
  change ∑ j : Fin m, M i j * (cellCoverage m j y : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ)⁻¹
  rcases eq_or_lt_of_le (unitInterval.le_one y) with hy1 | hy1
  · have hy_eq : y = 1 := Subtype.ext hy1
    subst hy_eq
    have hcov1 : ∀ j : Fin m, (cellCoverage m j 1 : ℝ) = 1 := fun j ↦ by
      simp [cellCoverage_one]
    simp_rw [hcov1, mul_one]
    have h1 : (∑ j : Fin m, M i j) = ∑ j : Fin m,
        if (j : ℕ) < (Fin.last m : ℕ) then M i j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (ite_eq_left_iff.mpr fun nh ↦ absurd j.2 (by simpa only [Fin.val_last] using nh)).symm
    rw [h1, hsum_pref (Fin.last m)]
    exact hpref_mem (Fin.last m)
  · have hk_lt : Nat.floor ((m : ℝ) * y) < m := by
      rw [Nat.floor_lt (mul_nonneg hm_pos.le (unitInterval.nonneg y))]
      nlinarith [hy1]
    let k : Fin m := ⟨Nat.floor ((m : ℝ) * y), hk_lt⟩
    let t : ℝ := (m : ℝ) * y - k
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      have hfl := Nat.floor_le (mul_nonneg hm_pos.le (unitInterval.nonneg y))
      have hfl1 := Nat.lt_floor_add_one ((m : ℝ) * y)
      exact ⟨by dsimp [t, k]; linarith, by dsimp [t, k]; linarith⟩
    have hcov_y (j : Fin m) : (cellCoverage m j y : ℝ) =
        (1 - t) * (if (j : ℕ) < (k.castSucc : ℕ) then 1 else 0) +
          t * (if (j : ℕ) < (k.succ : ℕ) then 1 else 0) := by
      rw [coe_cellCoverage, Set.coe_projIcc]
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · have h1 : 1 ≤ (m : ℝ) * y - j := by
          have : ((j : ℝ) + 1) ≤ k := by exact_mod_cast Nat.succ_le_of_lt hjk
          have := Nat.floor_le (mul_nonneg hm_pos.le (unitInterval.nonneg y))
          linarith
        simp [hjk, Nat.lt_succ_of_lt hjk, min_eq_left h1]
      · have ht0 : 0 ≤ (m : ℝ) * y - k := ht_mem.1
        have ht1 : (m : ℝ) * y - k ≤ 1 := ht_mem.2
        simp [min_eq_right ht1, max_eq_right ht0, t, k]
      · have h0 : (m : ℝ) * y - j ≤ 0 := by
          have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hjk
          have := Nat.lt_floor_add_one ((m : ℝ) * y)
          linarith
        have hn1 : ¬ (j : ℕ) < (k : ℕ) := by omega
        have hn2 : ¬ (j : ℕ) < (k : ℕ) + 1 := by omega
        simp [hn1, hn2, min_eq_right (h0.trans zero_le_one), max_eq_left h0]
    have hcomb : ∑ j : Fin m, M i j * (cellCoverage m j y : ℝ) =
        (1 - t) * (∑ j : Fin m, if (j : ℕ) < (k.castSucc : ℕ) then M i j else 0) +
          t * (∑ j : Fin m, if (j : ℕ) < (k.succ : ℕ) then M i j else 0) := by
      simp_rw [hcov_y, mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hcomb, hsum_pref k.castSucc, hsum_pref k.succ]
    have ha := hpref_mem k.castSucc
    have hb := hpref_mem k.succ
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht_mem.2
    exact ⟨add_nonneg (mul_nonneg ht1 ha.1) (mul_nonneg ht_mem.1 hb.1),
      by calc (1 - t) * _ + t * _
            ≤ (1 - t) * (m : ℝ)⁻¹ + t * (m : ℝ)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_left ha.2 ht1)
                (mul_le_mul_of_nonneg_left hb.2 ht_mem.1)
        _ = (m : ℝ)⁻¹ := by ring⟩

private lemma checkerboardFun_dyadicCellVol_sub_le (Q : QuasiCopula) (n : ℕ) (u v : unitInterval) :
    |checkerboardFun (Q.dyadicCellVol n) u v - Q u v| ≤ 2 / ((2 ^ n : ℕ) : ℝ) := by
  let m := 2 ^ n
  let M : Matrix (Fin m) (Fin m) ℝ := Q.dyadicCellVol n
  have hQ_grid (p q : Fin (m + 1)) :
      checkerboardFun M (copulaGridPoint m p) (copulaGridPoint m q) =
        Q (copulaGridPoint m p) (copulaGridPoint m q) := by
    rw [checkerboardFun_def]
    have hcov (r : Fin (m + 1)) (k : Fin m) :
        (cellCoverage m k (copulaGridPoint m r) : ℝ) = if (k : ℕ) < (r : ℕ) then 1 else 0 := by
      rw [cellCoverage_copulaGridPoint]; split_ifs <;> simp
    simp_rw [hcov p, hcov q]
    let g := copulaGridPoint m
    have hinner (i : Fin m) :
        (∑ j : Fin m, M i j * (if (i : ℕ) < (p : ℕ) then (1 : ℝ) else 0) *
            (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0)) =
          if (i : ℕ) < (p : ℕ) then Q (g i.succ) (g q) - Q (g i.castSucc) (g q) else 0 := by
      split_ifs with hip
      · simp only [mul_one]
        have hterm (j : Fin m) :
            M i j * (if (j : ℕ) < (q : ℕ) then (1 : ℝ) else 0) =
              if (j : ℕ) < (q : ℕ) then
                (Q (g i.succ) (g j.succ) - Q (g i.castSucc) (g j.succ)) -
                  (Q (g i.succ) (g j.castSucc) - Q (g i.castSucc) (g j.castSucc))
              else 0 := by
          split_ifs with hjq
          · simp only [M, dyadicCellVol, rectVol_def]; ring
          · exact mul_zero _
        simp_rw [hterm]
        rw [fin_sum_lt_sub (fun r ↦ Q (g i.succ) (g r) - Q (g i.castSucc) (g r)) q,
          show g 0 = 0 from copulaGridPoint_zero m, Q.zero_right, Q.zero_right, sub_self, sub_zero]
      · exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, zero_mul]
    simp_rw [hinner]
    rw [fin_sum_lt_sub (fun r ↦ Q (g r) (g q)) p, show g 0 = 0 from copulaGridPoint_zero m,
      Q.zero_left, sub_zero]
  have hnear (z : unitInterval) :
      ∃ p : Fin (m + 1), |(z : ℝ) - copulaGridPoint m p| ≤ 1 / (2 * (m : ℝ)) := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hx_nonneg : 0 ≤ (m : ℝ) * z + 1 / 2 :=
      add_nonneg (mul_nonneg hm_pos.le (unitInterval.nonneg z)) (by norm_num)
    let p_nat : ℕ := ⌊(m : ℝ) * z + 1 / 2⌋₊
    have hp_le : (p_nat : ℝ) ≤ (m : ℝ) * z + 1 / 2 := Nat.floor_le hx_nonneg
    have hlt_p1 : (m : ℝ) * z + 1 / 2 < (p_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp_lt_succ : p_nat < m + 1 := by
      have hmz_le : (m : ℝ) * z ≤ m := by
        simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one z) hm_pos.le
      exact_mod_cast (by linarith : (p_nat : ℝ) < (m : ℝ) + 1)
    refine ⟨⟨p_nat, hp_lt_succ⟩, ?_⟩
    rw [coe_copulaGridPoint]
    have habs_mul : |(m : ℝ) * z - p_nat| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv : (z : ℝ) - (p_nat : ℝ) / m = ((m : ℝ) * z - p_nat) / m := by
      field_simp [hm_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hm_pos]
    calc |(m : ℝ) * z - p_nat| / m ≤ (1 / 2) / m := div_le_div_of_nonneg_right habs_mul hm_pos.le
      _ = 1 / (2 * (m : ℝ)) := by ring
  obtain ⟨p, hp⟩ := hnear u
  obtain ⟨q, hq⟩ := hnear v
  let u' := copulaGridPoint m p
  let v' := copulaGridPoint m q
  have hQ_cell_row (i : Fin m) (y : unitInterval) :
      ∑ j : Fin m, M i j * (cellCoverage m j y : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ)⁻¹ :=
    sum_dyadicCellVol_mul_cellCoverage_mem_Icc Q n i y
  have hQ_cell_col (j : Fin m) (x : unitInterval) :
      ∑ i : Fin m, M i j * (cellCoverage m i x : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ)⁻¹ := by
    have hswap : ∀ i : Fin m, M i j = Q.swap.dyadicCellVol n j i := fun i ↦ by
      simp only [M, dyadicCellVol, rectVol_def, swap_apply]
      ring
    simp_rw [hswap]
    exact sum_dyadicCellVol_mul_cellCoverage_mem_Icc Q.swap n j x
  have hM_lip_u (a b c : unitInterval) : |checkerboardFun M b c - checkerboardFun M a c| ≤
      |(b : ℝ) - a| := by
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (checkerboardFun M b c), abs_sub_comm (b : ℝ) (a : ℝ)]
      exact this b a (le_of_not_ge hab)
    have hdiff : checkerboardFun M b c - checkerboardFun M a c =
        ∑ i : Fin m, (∑ j : Fin m, M i j * (cellCoverage m j c : ℝ)) *
          ((cellCoverage m i b : ℝ) - cellCoverage m i a) := by
      simp only [checkerboardFun_def]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ x, M i x * (cellCoverage m i b : ℝ) * (cellCoverage m x c : ℝ)) -
          (∑ x, M i x * (cellCoverage m i a : ℝ) * (cellCoverage m x c : ℝ)) = _
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmono (i : Fin m) : 0 ≤ (cellCoverage m i b : ℝ) - cellCoverage m i a :=
      sub_nonneg.mpr (Subtype.coe_le_coe.mpr (monotone_cellCoverage m i hab))
    have hsum_nn : 0 ≤ checkerboardFun M b c - checkerboardFun M a c := by
      rw [hdiff]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQ_cell_row i c).1 (hmono i)
    have hsum_ub : checkerboardFun M b c - checkerboardFun M a c ≤ (b : ℝ) - a := by
      rw [hdiff]
      calc ∑ i : Fin m, (∑ j : Fin m, M i j * (cellCoverage m j c : ℝ)) *
              ((cellCoverage m i b : ℝ) - cellCoverage m i a)
          ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * ((cellCoverage m i b : ℝ) - cellCoverage m i a) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hQ_cell_row i c).2 (hmono i)
        _ = (m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i b : ℝ) -
              (m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i a : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
        _ = (b : ℝ) - a := by rw [inv_mul_sum_cellCoverage, inv_mul_sum_cellCoverage]
    rw [abs_of_nonneg hsum_nn, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab))]
    exact hsum_ub
  have hM_lip_v (a c d : unitInterval) : |checkerboardFun M a d - checkerboardFun M a c| ≤
      |(d : ℝ) - c| := by
    wlog hcd : c ≤ d generalizing c d
    · rw [abs_sub_comm (checkerboardFun M a d), abs_sub_comm (d : ℝ) (c : ℝ)]
      exact this d c (le_of_not_ge hcd)
    have hdiff : checkerboardFun M a d - checkerboardFun M a c =
        ∑ j : Fin m, (∑ i : Fin m, M i j * (cellCoverage m i a : ℝ)) *
          ((cellCoverage m j d : ℝ) - cellCoverage m j c) := by
      simp only [checkerboardFun_def]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ M i j * (cellCoverage m i a : ℝ) * (cellCoverage m j d : ℝ)),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ M i j * (cellCoverage m i a : ℝ) * (cellCoverage m j c : ℝ)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmono (j : Fin m) : 0 ≤ (cellCoverage m j d : ℝ) - cellCoverage m j c :=
      sub_nonneg.mpr (Subtype.coe_le_coe.mpr (monotone_cellCoverage m j hcd))
    have hsum_nn : 0 ≤ checkerboardFun M a d - checkerboardFun M a c := by
      rw [hdiff]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQ_cell_col j a).1 (hmono j)
    have hsum_ub : checkerboardFun M a d - checkerboardFun M a c ≤ (d : ℝ) - c := by
      rw [hdiff]
      calc ∑ j : Fin m, (∑ i : Fin m, M i j * (cellCoverage m i a : ℝ)) *
              ((cellCoverage m j d : ℝ) - cellCoverage m j c)
          ≤ ∑ j : Fin m, (m : ℝ)⁻¹ * ((cellCoverage m j d : ℝ) - cellCoverage m j c) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hQ_cell_col j a).2 (hmono j)
        _ = (m : ℝ)⁻¹ * ∑ j : Fin m, (cellCoverage m j d : ℝ) -
              (m : ℝ)⁻¹ * ∑ j : Fin m, (cellCoverage m j c : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
        _ = (d : ℝ) - c := by rw [inv_mul_sum_cellCoverage, inv_mul_sum_cellCoverage]
    rw [abs_of_nonneg hsum_nn, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd))]
    exact hsum_ub
  have hM_lip (a b c d : unitInterval) :
      |checkerboardFun M b d - checkerboardFun M a c| ≤ |(b : ℝ) - a| + |(d : ℝ) - c| :=
    calc |checkerboardFun M b d - checkerboardFun M a c|
        = |(checkerboardFun M b d - checkerboardFun M a d) +
            (checkerboardFun M a d - checkerboardFun M a c)| := by ring_nf
      _ ≤ |checkerboardFun M b d - checkerboardFun M a d| +
            |checkerboardFun M a d - checkerboardFun M a c| := abs_add_le _ _
      _ ≤ |(b : ℝ) - a| + |(d : ℝ) - c| := add_le_add (hM_lip_u a b d) (hM_lip_v a c d)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  calc |checkerboardFun M u v - Q u v|
      = |(checkerboardFun M u v - checkerboardFun M u' v') + (Q u' v' - Q u v)| := by
        dsimp only [u', v']; rw [hQ_grid p q]; ring_nf
    _ ≤ |checkerboardFun M u v - checkerboardFun M u' v'| + |Q u' v' - Q u v| :=
        abs_add_le _ _
    _ ≤ (|(u : ℝ) - u'| + |(v : ℝ) - v'|) + (|(u' : ℝ) - u| + |(v' : ℝ) - v|) :=
        add_le_add (hM_lip u' u v' v) (Q.abs_sub_le u u' v v')
    _ = 2 * |(u : ℝ) - u'| + 2 * |(v : ℝ) - v'| := by
        rw [abs_sub_comm (u' : ℝ), abs_sub_comm (v' : ℝ)]; ring
    _ ≤ 2 * (1 / (2 * (m : ℝ))) + 2 * (1 / (2 * (m : ℝ))) := by gcongr
    _ = 2 / (m : ℝ) := by field_simp [hm_ne]; ring

private def copulaToBCF (C : Copula) :
    BoundedContinuousFunction (unitInterval × unitInterval) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨Function.uncurry C, C.continuous_uncurry⟩

private def copulaBCFSet : Set (BoundedContinuousFunction (unitInterval × unitInterval) ℝ) :=
  {f | IsCopula (Function.curry f)}

private lemma isClosed_copulaBCFSet : IsClosed copulaBCFSet := by
  rw [← isSeqClosed_iff_isClosed]
  intro fn l hfn hl
  have hpt (u v : unitInterval) : Tendsto (fun n ↦ fn n (u, v)) atTop (𝓝 (l (u, v))) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hl).tendsto_at (u, v)
  have hcurry (n : ℕ) : IsCopula (Function.curry (fn n)) := hfn n
  change IsCopula (Function.curry l)
  rw [isCopula_iff]
  refine ⟨fun u ↦ tendsto_nhds_unique (hpt u 0) ?_,
    fun v ↦ tendsto_nhds_unique (hpt 0 v) ?_,
    fun u ↦ tendsto_nhds_unique (hpt u 1) ?_,
    fun v ↦ tendsto_nhds_unique (hpt 1 v) ?_,
    fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp [show ∀ n, fn n (u, 0) = 0 from fun n ↦ ((isCopula_iff.mp (hcurry n)).1 u)]
  · simp [show ∀ n, fn n (0, v) = 0 from fun n ↦ ((isCopula_iff.mp (hcurry n)).2.1 v)]
  · simp [show ∀ n, fn n (u, 1) = u from fun n ↦ ((isCopula_iff.mp (hcurry n)).2.2.1 u)]
  · simp [show ∀ n, fn n (1, v) = v from fun n ↦ ((isCopula_iff.mp (hcurry n)).2.2.2.1 v)]
  · have hlim : Tendsto (fun n ↦ fn n (u₂, v₂) - fn n (u₂, v₁) - fn n (u₁, v₂) + fn n (u₁, v₁))
        atTop (𝓝 (l (u₂, v₂) - l (u₂, v₁) - l (u₁, v₂) + l (u₁, v₁))) :=
      (((hpt u₂ v₂).sub (hpt u₂ v₁)).sub (hpt u₁ v₂)).add (hpt u₁ v₁)
    exact ge_of_tendsto hlim
      (Eventually.of_forall fun n ↦ (isCopula_iff.mp (hcurry n)).2.2.2.2 hu hv)

private lemma isCompact_copulaBCFSet : IsCompact copulaBCFSet := by
  refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (0 : ℝ) 1) isCompact_Icc copulaBCFSet
    isClosed_copulaBCFSet (fun f p hf ↦ ?_) ?_
  · let C := Copula.ofIsCopula (Function.curry f) (by simpa [copulaBCFSet] using hf)
    have hC_eq : C p.1 p.2 = f p := Copula.ofIsCopula_apply _ _ p.1 p.2
    rw [← hC_eq]
    exact ⟨C.nonneg p.1 p.2, C.le_one p.1 p.2⟩
  · refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ 2 * r) ?_ _ ?_
    · have hc : Continuous (fun r : ℝ ↦ 2 * r) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    · intro p q ⟨f, hf⟩
      let C := Copula.ofIsCopula (Function.curry f) (by simpa [copulaBCFSet] using hf)
      have h1 : |(p.1 : ℝ) - q.1| ≤ dist p q :=
        (le_max_left (dist p.1 q.1) (dist p.2 q.2)).trans_eq'
          (by simp [Real.dist_eq, Subtype.dist_eq])
      have h2 : |(p.2 : ℝ) - q.2| ≤ dist p q :=
        (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans_eq'
          (by simp [Real.dist_eq, Subtype.dist_eq])
      have hCp : C p.1 p.2 = f p := Copula.ofIsCopula_apply _ _ p.1 p.2
      have hCq : C q.1 q.2 = f q := Copula.ofIsCopula_apply _ _ q.1 q.2
      have hlip : |f q - f p| ≤ |(q.1 : ℝ) - p.1| + |(q.2 : ℝ) - p.2| := by
        simpa only [hCp, hCq] using C.abs_sub_le p.1 q.1 p.2 q.2
      rw [abs_sub_comm (q.1 : ℝ) p.1, abs_sub_comm (q.2 : ℝ) p.2] at hlip
      change dist (f p) (f q) ≤ 2 * dist p q
      rw [Real.dist_eq, abs_sub_comm (f p) (f q)]
      exact hlip.trans (by linarith)

/-- Quantitative Dolinar–Kuzma–Stopar theorem: if `Q.posMassRatio ≤ ENNReal.ofReal c` with
`0 ≤ c`, then `Q = α A + β B` for copulas `A, B` with `α ≥ 1`, `β ≤ 0`, `α + β = 1`
(specifically `α = max c 2`, `β = 1 - α`). -/
theorem exists_eq_linearCombination_copulas_of_posMassRatio_le (Q : QuasiCopula) {c : ℝ}
    (hc_nn : 0 ≤ c) (hc : Q.posMassRatio ≤ ENNReal.ofReal c) :
    ∃ A B : Copula, ∃ α β : ℝ, α = max c 2 ∧ 1 ≤ α ∧ β ≤ 0 ∧ α + β = 1 ∧
      ∀ u v : unitInterval, Q u v = α * A u v + β * B u v := by
  let c' : ℝ := max c 2
  have hc'_gt : 1 < c' := by dsimp [c']; linarith [le_max_right c 2]
  have hle_c' : ∀ n ≥ 1, Q.dyadicStripPosMass n ≤ c' := fun n hn ↦
    ((posMassRatio_le_iff hc_nn).mp hc n hn).trans (le_max_left c 2)
  have hpair : ∀ k : ℕ, ∃ A B : Copula, ∀ u v : unitInterval,
      c' * A u v + (1 - c') * B u v = checkerboardFun (Q.dyadicCellVol (k + 1)) u v := by
    intro k
    obtain ⟨M_A, M_B, hA, hB, hAB⟩ :=
      dyadic_gridWeightMatrix_pair Q hc'_gt (hle_c' (k + 1) (Nat.succ_pos k))
    refine ⟨Copula.checkerboardOfMatrix M_A hA, Copula.checkerboardOfMatrix M_B hB, fun u v ↦ ?_⟩
    have h1 := Copula.checkerboardOfMatrix_apply M_A hA u v
    have h2 := Copula.checkerboardOfMatrix_apply M_B hB u v
    have h1' : checkerboardFun M_A u v =
        ∑ i, ∑ j, (M_A : Fin _ → Fin _ → ℝ) i j *
          (cellCoverage (2 ^ (k + 1)) i u : ℝ) * (cellCoverage (2 ^ (k + 1)) j v : ℝ) :=
      checkerboardFun_def _ u v
    have h2' : checkerboardFun M_B u v =
        ∑ i, ∑ j, (M_B : Fin _ → Fin _ → ℝ) i j *
          (cellCoverage (2 ^ (k + 1)) i u : ℝ) * (cellCoverage (2 ^ (k + 1)) j v : ℝ) :=
      checkerboardFun_def _ u v
    have h3 : checkerboardFun (Q.dyadicCellVol (k + 1)) u v =
        ∑ i, ∑ j, Q.dyadicCellVol (k + 1) i j *
          (cellCoverage (2 ^ (k + 1)) i u : ℝ) * (cellCoverage (2 ^ (k + 1)) j v : ℝ) :=
      checkerboardFun_def _ u v
    rw [h1, h2, h1', h2', h3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc c' * (M_A i j * (cellCoverage (2 ^ (k + 1)) i u : ℝ) *
            (cellCoverage (2 ^ (k + 1)) j v : ℝ)) +
          (1 - c') * (M_B i j * (cellCoverage (2 ^ (k + 1)) i u : ℝ) *
            (cellCoverage (2 ^ (k + 1)) j v : ℝ))
        = (c' * M_A i j + (1 - c') * M_B i j) * (cellCoverage (2 ^ (k + 1)) i u : ℝ) *
            (cellCoverage (2 ^ (k + 1)) j v : ℝ) := by ring
      _ = Q.dyadicCellVol (k + 1) i j * (cellCoverage (2 ^ (k + 1)) i u : ℝ) *
            (cellCoverage (2 ^ (k + 1)) j v : ℝ) := by rw [hAB i j]
  choose A_seq B_seq hAB_seq using hpair
  have hmem_of_copula (C : Copula) : copulaToBCF C ∈ copulaBCFSet := by
    have heq : Function.curry (copulaToBCF C) = C := by
      ext u v
      simp only [copulaToBCF, Function.curry_apply, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk, Function.uncurry_apply_pair]
    change IsCopula (Function.curry (copulaToBCF C))
    rw [heq]
    exact C.isCopula
  obtain ⟨fA, hfA_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_copulaBCFSet.tendsto_subseq fun k ↦ hmem_of_copula (A_seq k)
  obtain ⟨fB, hfB_mem, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_copulaBCFSet.tendsto_subseq fun k ↦ hmem_of_copula (B_seq (φ k))
  let A : Copula := Copula.ofIsCopula (Function.curry fA) (by simpa [copulaBCFSet] using hfA_mem)
  let B : Copula := Copula.ofIsCopula (Function.curry fB) (by simpa [copulaBCFSet] using hfB_mem)
  refine ⟨A, B, c', 1 - c', rfl, hc'_gt.le, by linarith, by ring, fun u v ↦ ?_⟩
  have hlim_A : Tendsto (fun k ↦ A_seq (φ (ψ k)) u v) atTop (𝓝 (A u v)) := by
    have h1 := ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim).tendsto_at
      (u, v)).comp hψ_mono.tendsto_atTop
    have hfun : (fun k ↦ A_seq (φ (ψ k)) u v) =
        (fun k ↦ ((fun n ↦ copulaToBCF (A_seq n)) ∘ φ) k (u, v)) ∘ ψ := rfl
    have hA_eq : fA (u, v) = A u v :=
      (Copula.ofIsCopula_apply (Function.curry fA) _ u v).symm
    rw [hfun, ← hA_eq]
    exact h1
  have hlim_B : Tendsto (fun k ↦ B_seq (φ (ψ k)) u v) atTop (𝓝 (B u v)) := by
    have h1 := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hψ_lim).tendsto_at (u, v)
    have hfun : (fun k ↦ B_seq (φ (ψ k)) u v) =
        fun k ↦ ((fun n ↦ copulaToBCF (B_seq (φ n))) ∘ ψ) k (u, v) := rfl
    have hB_eq : fB (u, v) = B u v :=
      (Copula.ofIsCopula_apply (Function.curry fB) _ u v).symm
    rw [hfun, ← hB_eq]
    exact h1
  have hlim_comb : Tendsto
      (fun k ↦ c' * (A_seq (φ (ψ k))) u v + (1 - c') * (B_seq (φ (ψ k))) u v) atTop
      (𝓝 (c' * A u v + (1 - c') * B u v)) :=
    (tendsto_const_nhds.mul hlim_A).add (tendsto_const_nhds.mul hlim_B)
  have hlim_M : Tendsto
      (fun k ↦ checkerboardFun (Q.dyadicCellVol (φ (ψ k) + 1)) u v) atTop
      (𝓝 (Q u v)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hidx : N < 2 ^ (φ (ψ k) + 1) := by
      have h1 : N ≤ k := hk
      have h2 : k ≤ ψ k := hψ_mono.id_le k
      have h3 : ψ k ≤ φ (ψ k) := hφ_mono.id_le (ψ k)
      exact lt_of_le_of_lt (h1.trans (h2.trans h3)) (Nat.lt_pow_self (by norm_num) |>.trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
    have hpow : (2 : ℝ) / ((2 ^ (φ (ψ k) + 1) : ℕ) : ℝ) < ε := by
      have hpos : (0 : ℝ) < ((2 ^ (φ (ψ k) + 1) : ℕ) : ℝ) := by positivity
      have hN' : (N : ℝ) < ((2 ^ (φ (ψ k) + 1) : ℕ) : ℝ) := by exact_mod_cast hidx
      have h2 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      exact (div_lt_iff₀ hpos).mpr (by nlinarith)
    exact (checkerboardFun_dyadicCellVol_sub_le Q (φ (ψ k) + 1) u v).trans_lt hpow
  have heq_fun : (fun k ↦ c' * (A_seq (φ (ψ k))) u v + (1 - c') * (B_seq (φ (ψ k))) u v) =
      fun k ↦ checkerboardFun (Q.dyadicCellVol (φ (ψ k) + 1)) u v :=
    funext fun k ↦ hAB_seq (φ (ψ k)) u v
  rw [heq_fun] at hlim_comb
  exact (tendsto_nhds_unique hlim_comb hlim_M).symm

/-- **Dolinar–Kuzma–Stopar Theorem**: a bivariate quasi-copula `Q` is a linear combination of
two bivariate copulas if and only if its positive dyadic strip mass ratio satisfies
`Q.posMassRatio < ⊤`. -/
theorem exists_eq_linearCombination_copulas_iff (Q : QuasiCopula) :
    (∃ A B : Copula, ∃ α β : ℝ, ∀ u v : unitInterval, Q u v = α * A u v + β * B u v) ↔
      Q.posMassRatio < ⊤ := by
  constructor
  · rintro ⟨A, B, α, β, hQ⟩
    have hle : Q.posMassRatio ≤ ENNReal.ofReal (|α| + |β|) := by
      rw [posMassRatio_le_iff (by positivity)]
      intro n _hn
      have hcell (k l : Fin (2 ^ n)) : Q.dyadicCellVol n k l =
          α * A.rectVol (copulaGridPoint (2 ^ n) k.castSucc) (copulaGridPoint (2 ^ n) k.succ)
              (copulaGridPoint (2 ^ n) l.castSucc) (copulaGridPoint (2 ^ n) l.succ) +
            β * B.rectVol (copulaGridPoint (2 ^ n) k.castSucc) (copulaGridPoint (2 ^ n) k.succ)
              (copulaGridPoint (2 ^ n) l.castSucc) (copulaGridPoint (2 ^ n) l.succ) := by
        simp only [dyadicCellVol, rectVol_def, Copula.rectVol_def, hQ]
        ring
      have hcell_ub (k l : Fin (2 ^ n)) : max (Q.dyadicCellVol n k l) 0 ≤
          |α| * A.gridWeightMatrix (2 ^ n) k l + |β| * B.gridWeightMatrix (2 ^ n) k l := by
        refine max_le ?_ (add_nonneg
          (mul_nonneg (abs_nonneg α)
            ((A.isCheckerboardWeightMatrix_gridWeightMatrix _).nonneg k l))
          (mul_nonneg (abs_nonneg β)
            ((B.isCheckerboardWeightMatrix_gridWeightMatrix _).nonneg k l)))
        rw [hcell k l]
        exact add_le_add
          (le_trans (le_abs_self _) (by
            rw [abs_mul, abs_of_nonneg (A.rectVol_nonneg
              (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ k))
              (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ l))),
              ← Copula.gridWeightMatrix_apply]))
          (le_trans (le_abs_self _) (by
            rw [abs_mul, abs_of_nonneg (B.rectVol_nonneg
              (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ k))
              (monotone_copulaGridPoint (2 ^ n) (Fin.castSucc_le_succ l))),
              ← Copula.gridWeightMatrix_apply]))
      have hm_ne : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
      refine max_le (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_)
        (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_)
      · calc (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0
            ≤ (2 : ℝ) ^ n * ∑ l : Fin (2 ^ n),
                (|α| * A.gridWeightMatrix (2 ^ n) k l + |β| * B.gridWeightMatrix (2 ^ n) k l) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hcell_ub k l) (by positivity)
          _ = (2 : ℝ) ^ n * (|α| * ((2 ^ n : ℕ) : ℝ)⁻¹ + |β| * ((2 ^ n : ℕ) : ℝ)⁻¹) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                (A.isCheckerboardWeightMatrix_gridWeightMatrix _).sum_row k,
                (B.isCheckerboardWeightMatrix_gridWeightMatrix _).sum_row k]
          _ = |α| + |β| := by push_cast; field_simp [hm_ne]
      · calc (2 : ℝ) ^ n * ∑ k : Fin (2 ^ n), max (Q.dyadicCellVol n k l) 0
            ≤ (2 : ℝ) ^ n * ∑ k : Fin (2 ^ n),
                (|α| * A.gridWeightMatrix (2 ^ n) k l + |β| * B.gridWeightMatrix (2 ^ n) k l) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hcell_ub k l) (by positivity)
          _ = (2 : ℝ) ^ n * (|α| * ((2 ^ n : ℕ) : ℝ)⁻¹ + |β| * ((2 ^ n : ℕ) : ℝ)⁻¹) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                (A.isCheckerboardWeightMatrix_gridWeightMatrix _).sum_col l,
                (B.isCheckerboardWeightMatrix_gridWeightMatrix _).sum_col l]
          _ = |α| + |β| := by push_cast; field_simp [hm_ne]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · intro hfin
    obtain ⟨c, hc_nn, hc⟩ := exists_posMassRatio_le_of_lt_top hfin
    obtain ⟨A, B, α, β, _, _, _, _, hQ⟩ :=
      exists_eq_linearCombination_copulas_of_posMassRatio_le Q hc_nn hc
    exact ⟨A, B, α, β, hQ⟩

end QuasiCopula

end PaperLib.ProbabilityTheory
