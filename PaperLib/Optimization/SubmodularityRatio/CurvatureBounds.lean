module

public import PaperLib.Optimization.SubmodularityRatio.Constrained
public import PaperLib.Optimization.SubmodularityRatio.Curvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature-Based Approximation Guarantees for Greedy Submodular Maximization

Curvature-refined cardinality-constrained greedy approximation bounds for monotone submodular set
functions on finite ground sets, proved under standard Lean axioms:

1. **Subset total curvature (`Optimization.totalCurvatureOn`)**: Conforti--Cornu\'ejols total
   curvature on `U : Finset E`, agreeing with `Optimization.totalCurvature` on `Finset.univ`.
2. **Conforti--Cornu\'ejols total curvature bound (`Optimization.totalCurvatureBound`)**:
   $\frac{1}{\alpha}(1 - (1 - \alpha / N)^N)$, geometric-sum expansion, antitonicity on `[0, N]`,
   and `Optimization.IsGreedyFamilyRun.approx_of_curvature_le`, specialized to `totalCurvatureOn`,
   `totalCurvature`, and `restrictedCurvature f (2 * p)`.
3. **Greedy curvature (`Optimization.greedyCurvature`, `Optimization.greedyCurvatureBound`)**:
   trajectory-dependent greedy curvature $\alpha_G$, linear bound $1 - \alpha(1 - 1/N)$,
   hierarchy `greedyCurvature ≤ totalCurvatureOn ≤ totalCurvature`, and
   `Optimization.greedyCurvature_approx`.
4. **Elemental curvature (`Optimization.elementalCurvature`,
   `Optimization.elementalCurvatureBound`)**: Wang--Moran--Wang--Pan elemental curvature
   $\alpha_E$ and its greedy bound
   $1 - (\sum_{r=1}^{N-1} \alpha^r / \sum_{r=0}^{N-1} \alpha^r)^N$.
5. **Sharpness and sanity witnesses**:
   `Optimization.exists_polymatroid_restrictedCurvature_not_approx`, modular vanishing, and a
   `Fin 2` witness.
-/

public section

namespace Optimization

/-! ### 1. Subset total curvature -/

section SubsetTotalCurvature

variable {E : Type*} [DecidableEq E]

private noncomputable def activeCurvatureOnElems (f : Finset E → ℝ) (U : Finset E) : Finset E :=
  U.filter (fun e ↦ 0 < f {e})

omit [DecidableEq E] in
private lemma mem_activeCurvatureOnElems_iff {f : Finset E → ℝ} {U : Finset E} {e : E} :
    e ∈ activeCurvatureOnElems f U ↔ e ∈ U ∧ 0 < f {e} := by simp [activeCurvatureOnElems]

private lemma insert_sdiff_singleton_eq {U : Finset E} {e : E} (heU : e ∈ U) :
    insert e (U \ {e}) = U := by ext x; by_cases h : x = e <;> simp [h, heU]

/-- Total curvature of `f : Finset E → ℝ` restricted to `U : Finset E`. -/
@[expose] noncomputable def totalCurvatureOn (f : Finset E → ℝ) (U : Finset E) : ℝ :=
  if h : (U.filter (fun e ↦ 0 < f {e})).Nonempty then
    1 - (U.filter (fun e ↦ 0 < f {e})).inf' h (fun e ↦ marginalReturn f e (U \ {e}) / f {e})
  else 0

/-- Definitional formula for `Optimization.totalCurvatureOn`. -/
theorem totalCurvatureOn_def (f : Finset E → ℝ) (U : Finset E) :
    totalCurvatureOn f U = if h : (U.filter (fun e ↦ 0 < f {e})).Nonempty then
      1 - (U.filter (fun e ↦ 0 < f {e})).inf' h (fun e ↦ marginalReturn f e (U \ {e}) / f {e})
    else 0 := rfl

private lemma totalCurvatureOn_eq_active (f : Finset E → ℝ) (U : Finset E) :
    totalCurvatureOn f U = if h : (activeCurvatureOnElems f U).Nonempty then
      1 - (activeCurvatureOnElems f U).inf' h (fun e ↦ marginalReturn f e (U \ {e}) / f {e})
    else 0 := rfl

/-- On `Finset.univ`, `totalCurvatureOn` agrees identically with `totalCurvature`. -/
theorem totalCurvatureOn_univ [Fintype E] (f : Finset E → ℝ) :
    totalCurvatureOn f Finset.univ = totalCurvature f := rfl

/-- On `∅`, `totalCurvatureOn f ∅ = 0`. -/
@[simp, grind =]
theorem totalCurvatureOn_empty (f : Finset E → ℝ) : totalCurvatureOn f ∅ = 0 := by
  simp [totalCurvatureOn_def]

/-- Whenever `0 ≤ f ∅` and `f` is submodular on `{S | S ⊆ U}`, `0 ≤ totalCurvatureOn f U`. -/
theorem totalCurvatureOn_nonneg {f : Finset E → ℝ} {U : Finset E} (h0 : 0 ≤ f ∅)
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) : 0 ≤ totalCurvatureOn f U := by
  by_cases hne : (activeCurvatureOnElems f U).Nonempty
  · simp only [totalCurvatureOn_eq_active, hne, ↓reduceDIte, sub_nonneg, Finset.inf'_le_iff]
    obtain ⟨e, he⟩ := hne; rcases mem_activeCurvatureOnElems_iff.mp he with ⟨heU, he_pos⟩
    have hsub_e := hsub (Finset.empty_subset _)
      (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e))
      (by change insert e (U \ {e}) ⊆ U; rw [insert_sdiff_singleton_eq heU])
    exact ⟨e, he, (div_le_one he_pos).mpr (hsub_e.trans (by rw [marginalReturn_empty]; linarith))⟩
  · simp [totalCurvatureOn_eq_active, hne]

/-- Whenever `f` is monotone on `{S | S ⊆ U}`, `totalCurvatureOn f U ≤ 1`. -/
theorem totalCurvatureOn_le_one {f : Finset E → ℝ} {U : Finset E}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U}) : totalCurvatureOn f U ≤ 1 := by
  by_cases hne : (activeCurvatureOnElems f U).Nonempty
  · simp only [totalCurvatureOn_eq_active, hne, ↓reduceDIte, sub_le_self_iff, Finset.le_inf'_iff]
    intro e he; rcases mem_activeCurvatureOnElems_iff.mp he with ⟨heU, he_pos⟩
    refine div_nonneg ?_ he_pos.le
    rw [marginalReturn_def, sub_nonneg, insert_sdiff_singleton_eq heU]
    exact hmono Finset.sdiff_subset Finset.Subset.rfl Finset.sdiff_subset
  · simp [totalCurvatureOn_eq_active, hne]

/-- For a polymatroid rank function `f`, `totalCurvatureOn f U ≤ totalCurvature f`. -/
theorem totalCurvatureOn_le_totalCurvature [Fintype E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (U : Finset E) : totalCurvatureOn f U ≤ totalCurvature f := by
  by_cases hne : (activeCurvatureOnElems f U).Nonempty
  · have hle : 1 - totalCurvature f ≤ 1 - totalCurvatureOn f U := by
      simp only [totalCurvatureOn_eq_active, hne, ↓reduceDIte, sub_sub_cancel, Finset.le_inf'_iff]
      exact fun e he ↦ (le_div_iff₀ (mem_activeCurvatureOnElems_iff.mp he).2).mpr
        (one_sub_totalCurvature_mul_le_marginalReturn hf
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e)))
    linarith
  · simp [totalCurvatureOn_eq_active, hne, totalCurvature_nonneg hf]

/-- Subset curvature marginal-gain lower bound for `A ⊆ U`, `e ∈ U`, `e ∉ A`. -/
theorem one_sub_totalCurvatureOn_mul_le_marginalReturn {f : Finset E → ℝ} {U A : Finset E} {e : E}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hAU : A ⊆ U) (heU : e ∈ U) (heA : e ∉ A) :
    (1 - totalCurvatureOn f U) * f {e} ≤ marginalReturn f e A := by
  by_cases he_pos : 0 < f {e}
  · have he : e ∈ activeCurvatureOnElems f U := mem_activeCurvatureOnElems_iff.mpr ⟨heU, he_pos⟩
    have hle : 1 - totalCurvatureOn f U ≤ marginalReturn f e (U \ {e}) / f {e} := by
      simp only [totalCurvatureOn_eq_active,
        show (activeCurvatureOnElems f U).Nonempty from ⟨e, he⟩, ↓reduceDIte, sub_sub_cancel]
      exact Finset.inf'_le _ he
    exact ((le_div_iff₀ he_pos).mp hle).trans (hsub
      (Finset.subset_sdiff.mpr ⟨hAU, Finset.disjoint_singleton_right.mpr heA⟩)
      (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e))
      (by change insert e (U \ {e}) ⊆ U; rw [insert_sdiff_singleton_eq heU]))
  · refine (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (totalCurvatureOn_le_one hmono))
      (not_lt.mp he_pos)).trans ?_
    rw [marginalReturn_def, sub_nonneg]
    exact hmono hAU (Finset.insert_subset_iff.mpr ⟨heU, hAU⟩) (Finset.subset_insert e A)

/-- For a modular weight function `S ↦ ∑ e ∈ S, w e`, `totalCurvatureOn` vanishes on every `U`. -/
theorem totalCurvatureOn_finsetSum_eq_zero (w : E → ℝ) (U : Finset E) :
    totalCurvatureOn (fun S : Finset E ↦ ∑ e ∈ S, w e) U = 0 := by
  let g : Finset E → ℝ := fun S ↦ ∑ e ∈ S, w e; change totalCurvatureOn g U = 0
  by_cases hne : (activeCurvatureOnElems g U).Nonempty
  · have heq : ∀ e ∈ activeCurvatureOnElems g U, marginalReturn g e (U \ {e}) / g {e} = 1 :=
      fun e he ↦ by
        have hw_pos : 0 < w e := by simpa [g] using (mem_activeCurvatureOnElems_iff.mp he).2
        rw [marginalReturn_finsetSum_of_notMem w
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e))]
        simp [g, div_self hw_pos.ne']
    have hinf_eq := le_antisymm (let ⟨e, he⟩ := hne; (Finset.inf'_le _ he).trans_eq (heq e he))
      (Finset.le_inf' hne _ fun e he ↦ (heq e he).ge)
    simp [totalCurvatureOn_eq_active, hne, hinf_eq]
  · simp [totalCurvatureOn_eq_active, hne]

end SubsetTotalCurvature

/-! ### 2. Conforti--Cornu\'ejols total curvature approximation bound -/

section TotalCurvatureBoundProps

/-- Conforti--Cornu\'ejols curvature-based approximation factor
$\frac{1}{\alpha}(1 - (1 - \alpha / N)^N)$, taking value `1` at `α = 0`. -/
@[expose] noncomputable def totalCurvatureBound (α : ℝ) (N : ℕ) : ℝ :=
  if α = 0 then 1 else (1 - (1 - α / (N : ℝ)) ^ N) / α

/-- Definitional formula for `Optimization.totalCurvatureBound`. -/
theorem totalCurvatureBound_def (α : ℝ) (N : ℕ) :
    totalCurvatureBound α N = if α = 0 then 1 else (1 - (1 - α / (N : ℝ)) ^ N) / α := rfl

/-- At `α = 0`, `totalCurvatureBound 0 N = 1`. -/
@[simp, grind =]
theorem totalCurvatureBound_zero (N : ℕ) : totalCurvatureBound 0 N = 1 := by
  simp [totalCurvatureBound_def]

/-- At `N = 1`, `totalCurvatureBound α 1 = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem totalCurvatureBound_one_nat (α : ℝ) : totalCurvatureBound α 1 = 1 := by
  by_cases hα : α = 0 <;> simp [totalCurvatureBound_def, hα]

/-- At `α = 1`, `totalCurvatureBound 1 N = 1 - (1 - 1 / (N : ℝ)) ^ N`. -/
@[simp, grind =]
theorem totalCurvatureBound_one (N : ℕ) :
    totalCurvatureBound 1 N = 1 - (1 - 1 / (N : ℝ)) ^ N := by simp [totalCurvatureBound_def]

/-- Geometric-sum expansion of `totalCurvatureBound α N` for `1 ≤ N`. -/
theorem totalCurvatureBound_eq_sum (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    totalCurvatureBound α N = (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (1 - α / (N : ℝ)) ^ j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hα : α = 0
  · subst hα; simp [hN_pos.ne']
  · have hmul : ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (1 - α / (N : ℝ)) ^ j) * α =
        1 - (1 - α / (N : ℝ)) ^ N := by
      rw [show ((1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (1 - α / (N : ℝ)) ^ j) * α =
          -((∑ j ∈ Finset.range N, (1 - α / (N : ℝ)) ^ j) * ((1 - α / (N : ℝ)) - 1)) by
          field_simp [hN_pos.ne']; ring, geom_sum_mul]; ring
    simp only [totalCurvatureBound_def, hα, ↓reduceIte]; exact (eq_div_of_mul_eq hα hmul).symm

/-- For `1 ≤ N`, `α ↦ totalCurvatureBound α N` is antitone on `Set.Icc 0 (N : ℝ)`. -/
theorem totalCurvatureBound_antitoneOn {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn (fun α ↦ totalCurvatureBound α N) (Set.Icc 0 (N : ℝ)) := by
  intro α _ β hβ _; change totalCurvatureBound β N ≤ totalCurvatureBound α N
  rw [totalCurvatureBound_eq_sum α hN, totalCurvatureBound_eq_sum β hN]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
    (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr hβ.2)) (by gcongr) j) (by positivity)

/-- For `1 ≤ N` and `0 ≤ α ≤ N`, `0 ≤ totalCurvatureBound α N`. -/
theorem totalCurvatureBound_nonneg {α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hαN : α ≤ N) :
    0 ≤ totalCurvatureBound α N := by
  rw [totalCurvatureBound_eq_sum α hN]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr hαN)) j)

/-- For `0 ≤ α ≤ N`, `totalCurvatureBound α N ≤ 1`. -/
theorem totalCurvatureBound_le_one {α : ℝ} {N : ℕ} (hα0 : 0 ≤ α) (hαN : α ≤ N) :
    totalCurvatureBound α N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [le_antisymm (by simpa using hαN) hα0]
  · exact (totalCurvatureBound_antitoneOn hN ⟨le_rfl, Nat.cast_nonneg N⟩ ⟨hα0, hαN⟩ hα0).trans_eq
      (totalCurvatureBound_zero N)

/-- For `1 ≤ N` and `0 ≤ α ≤ 1`, `1 - (1 - 1 / N) ^ N ≤ totalCurvatureBound α N`. -/
theorem fundamentalBound_le_totalCurvatureBound {α : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : 1 - (1 - 1 / (N : ℝ)) ^ N ≤ totalCurvatureBound α N := by
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact (totalCurvatureBound_one N).symm.trans_le
    (totalCurvatureBound_antitoneOn hN ⟨hα0, hα1.trans h1N⟩ ⟨zero_le_one, h1N⟩ hα1)

/-- Antitonicity of the fundamental greedy ratio `N ↦ 1 - (1 - 1 / N) ^ N` for `1 ≤ m ≤ n`. -/
theorem fundamentalBound_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    1 - (1 - 1 / (n : ℝ)) ^ n ≤ 1 - (1 - 1 / (m : ℝ)) ^ m := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 - 1 / (k : ℝ)) ^ k ≤ (1 - 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := fun k hk ↦ by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · norm_num
    · have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hk_pos : (0 : ℝ) < k := by linarith
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
      have hbk1_pos : 0 < 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
      have hfrac_le : ((k : ℝ) + 1) / (k : ℝ) ≤ 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) := by
        linarith [div_nonneg zero_le_one (mul_nonneg hk_pos.le hk2_pos.le),
          show 1 + (k : ℝ) * (1 / ((k : ℝ) ^ 2 - 1)) - ((k : ℝ) + 1) / (k : ℝ) =
            1 / ((k : ℝ) * ((k : ℝ) ^ 2 - 1)) by field_simp [hk2_pos.ne', hk_pos.ne']; ring]
      have hpow_le : ((k : ℝ) + 1) / (k : ℝ) ≤
          ((1 - 1 / ((k + 1 : ℕ) : ℝ)) / (1 - 1 / (k : ℝ))) ^ k := by
        rw [show (1 - 1 / ((k + 1 : ℕ) : ℝ)) / (1 - 1 / (k : ℝ)) = 1 + 1 / ((k : ℝ) ^ 2 - 1) by
          push_cast; field_simp [hk_pos.ne', show (k : ℝ) - 1 ≠ 0 by linarith,
            show (k : ℝ) + 1 ≠ 0 by linarith, hk2_pos.ne']; ring]
        exact hfrac_le.trans
          (one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hk2_pos.le]) k)
      rw [div_pow,
        le_div_iff₀ (pow_pos (by rw [sub_pos, div_lt_one hk_pos]; linarith) k)] at hpow_le
      have hmul := mul_le_mul_of_nonneg_right hpow_le hbk1_pos.le
      rwa [show ((k : ℝ) + 1) / (k : ℝ) * (1 - 1 / (k : ℝ)) ^ k *
          (1 - 1 / ((k + 1 : ℕ) : ℝ)) = (1 - 1 / (k : ℝ)) ^ k by
        push_cast; field_simp [hk_pos.ne', show (k : ℝ) + 1 ≠ 0 by linarith]; ring,
        ← pow_succ] at hmul
  have hmono : ∀ d : ℕ, (1 - 1 / (m : ℝ)) ^ m ≤ (1 - 1 / ((m + d : ℕ) : ℝ)) ^ (m + d) :=
    fun d ↦ by induction d with | zero => simp | succ d ih => exact ih.trans (hstep _ (by omega))
  linarith [Nat.add_sub_of_le hmn ▸ hmono (n - m)]

end TotalCurvatureBoundProps

section SharedGreedyHelpers

private lemma sum_step_gains_seq {E : Type*} (f : Finset E → ℝ) {seq : ℕ → Finset E}
    (h0 : seq 0 = ∅) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f (seq (j + 1)) - f (seq j)) = f (seq k) - f ∅ := by
  induction k with | zero => simp [h0] | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma mem_greedyCandidates_of_sdiff {E : Type*} [DecidableEq E] {U S T : Finset E}
    {p : ℕ} (hS : S ⊆ U) (hc : S.card < p) {x : E} (hxT : x ∈ T) (hTU : T ⊆ U)
    (hxS : x ∉ S) : x ∈ greedyCandidates U {A : Finset E | A ⊆ U ∧ A.card ≤ p} S :=
  mem_greedyCandidates_iff.mpr ⟨hTU hxT, hxS,
    Finset.insert_subset_iff.mpr ⟨hTU hxT, hS⟩, by rw [Finset.card_insert_of_notMem hxS]; omega⟩

private lemma approx_of_card_lt {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {p : ℕ} {seq : ℕ → Finset E} {out T : Finset E} {c : ℝ}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ p})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) (hlt : ¬ p ≤ U.card) (hc : c ≤ 1) :
    c * (f T - f ∅) ≤ f out - f ∅ := by
  have hout : out = U := Finset.eq_of_subset_of_card_le hrun.subset
    (by rw [hrun.card_eq_min, min_eq_right (Nat.le_of_not_ge hlt)])
  have h0 : (∅ : Finset E) ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p} :=
    ⟨Finset.empty_subset U, by simp⟩
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (hmono h0 hT (Finset.empty_subset T))) hc).trans
    (sub_le_sub_right (hmono hT (hrun.mem_family h0) (hout ▸ hT.1)) (f ∅))

private lemma greedy_card_run_props {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {p : ℕ} (hp : 1 ≤ p) {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    (hpU : p ≤ U.card) :
    ∃ s : ℕ → E, (∀ i ≤ p, (seq i).card = i) ∧ out = seq p ∧
      ∀ i < p, s i ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ p} (seq i) ∧
        seq (i + 1) = insert (s i) (seq i) ∧
        ∀ y ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ p} (seq i),
          marginalReturn f y (seq i) ≤ marginalReturn f (s i) (seq i) := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  have hcand_of : ∀ i < p, (seq i).card = i → (greedyCandidates U ℱ (seq i)).Nonempty :=
    fun i hi hci ↦ by
      obtain ⟨x, hx⟩ : (U \ seq i).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      exact ⟨x, mem_greedyCandidates_of_sdiff (hrun.seq_subset i) (by rw [hci]; exact hi)
        (Finset.mem_sdiff.mp hx).1 Finset.Subset.rfl (Finset.mem_sdiff.mp hx).2⟩
  have hcard : ∀ i ≤ p, (seq i).card = i := fun i hi ↦ by
    induction i with | zero => simp [hrun.1] | succ j ih =>
      have hj := Nat.le_of_succ_le hi
      rw [(hrun.2.1 j).card_eq_succ (hcand_of j hi (ih hj)), ih hj]
  have hcand : ∀ i < p, (greedyCandidates U ℱ (seq i)).Nonempty :=
    fun i hi ↦ hcand_of i hi (hcard i hi.le)
  have hout : out = seq p := by
    obtain ⟨k, hcand_k, rfl⟩ := hrun.2.2
    have hpk : p ≤ k := Nat.le_of_not_lt fun hlt ↦ (hcand k hlt).ne_empty hcand_k
    have hstop : greedyCandidates U ℱ (seq p) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ by
        have hm := mem_greedyCandidates_iff.mp hℓ; have := hm.2.2.2
        rw [Finset.card_insert_of_notMem hm.2.1, hcard p le_rfl] at this; omega
    have hfix : ∀ d : ℕ, seq (p + d) = seq p := fun d ↦ by
      induction d with | zero => rfl | succ d ih =>
        exact (hrun.2.1 (p + d)).elim (fun h ↦ h.2.trans ih) fun ⟨m, hm, _⟩ ↦
          False.elim (Finset.notMem_empty m ((ih ▸ hstop) ▸ hm))
    rw [← Nat.add_sub_of_le hpk]; exact hfix (k - p)
  choose s hs using fun i ↦ show ∃ s : E, i < p →
      s ∈ greedyCandidates U ℱ (seq i) ∧ seq (i + 1) = insert s (seq i) ∧
        ∀ y ∈ greedyCandidates U ℱ (seq i),
          marginalReturn f y (seq i) ≤ marginalReturn f s (seq i) by
    by_cases hi : i < p
    · exact (hrun.2.1 i).elim (fun h ↦ False.elim ((hcand i hi).ne_empty h.1))
        fun ⟨m, hm, hm_eq, hm_max⟩ ↦ ⟨m, fun _ ↦ ⟨hm, hm_eq, hm_max⟩⟩
    · exact ⟨(Finset.card_pos.mp (hp.trans hpU)).choose, fun hlt ↦ False.elim (hi hlt)⟩
  exact ⟨s, hcard, hout, hs⟩

end SharedGreedyHelpers

section TotalCurvatureGreedy

private lemma hasDerivAt_one_sub_div_pow (c : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s / c) ^ m) (-((m : ℝ) / c) * (1 - t / c) ^ (m - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / c) (-(1 / c)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const c) using 1
    · ext s; simp
    · ring
  convert hlin.pow m using 1; ring

private lemma monotoneOn_Icc_of_deriv {φ φ' : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (φ' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ' t) : MonotoneOn φ (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t).deriv ▸ hnn t (interior_subset ht)

private lemma curvature_poly_step_ineq {b k : ℕ} (hk : 2 ≤ k) (hkb : k ≤ b)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) + ((b : ℝ) - 1) * (1 - x / ((b : ℝ) - 1)) ^ (k - 1) ≤
      (b : ℝ) * (1 - x / (b : ℝ)) ^ k := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hk.trans hkb
  have hb_ne : (b : ℝ) ≠ 0 := by linarith
  have hbm1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  rcases Nat.eq_or_lt_of_le hk with rfl | hk3
  · linarith [show 0 ≤ x ^ 2 / (b : ℝ) by positivity, show (b : ℝ) * (1 - x / (b : ℝ)) ^ 2 -
      ((1 - x) + ((b : ℝ) - 1) * (1 - x / ((b : ℝ) - 1)) ^ (2 - 1)) = x ^ 2 / (b : ℝ) by
        simp only [Nat.add_one_sub_one, pow_one]; field_simp [hb_ne, hbm1_pos.ne']; ring]
  · let g : ℝ → ℝ := fun t ↦ (b : ℝ) * (1 - t / (b : ℝ)) ^ k -
      ((b : ℝ) - 1) * (1 - t / ((b : ℝ) - 1)) ^ (k - 1) - (1 - t)
    let g' : ℝ → ℝ := fun t ↦ 1 - (k : ℝ) * (1 - t / (b : ℝ)) ^ (k - 1) +
      ((k : ℝ) - 1) * (1 - t / ((b : ℝ) - 1)) ^ (k - 2)
    let g'' : ℝ → ℝ := fun t ↦ ((k : ℝ) - 1) * (((k : ℝ) / (b : ℝ)) *
      (1 - t / (b : ℝ)) ^ (k - 2) - (((k : ℝ) - 2) / ((b : ℝ) - 1)) *
      (1 - t / ((b : ℝ) - 1)) ^ (k - 3))
    have hk1_c : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk2_c : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_two]
    have hderiv_g : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      convert ((hasDerivAt_one_sub_div_pow (b : ℝ) k t).const_mul (b : ℝ) |>.fun_sub
        ((hasDerivAt_one_sub_div_pow ((b : ℝ) - 1) (k - 1) t).const_mul ((b : ℝ) - 1))).fun_sub
        (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)) using 1
      rw [show k - 1 - 1 = k - 2 by omega, hk1_c]; dsimp [g']; field_simp [hb_ne, hbm1_pos.ne']
      ring
    have hderiv_g' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_one_sub_div_pow (b : ℝ) (k - 1) t).const_mul (k : ℝ))).fun_add
        ((hasDerivAt_one_sub_div_pow ((b : ℝ) - 1) (k - 2) t).const_mul ((k : ℝ) - 1)) using 1
      rw [show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega, hk1_c, hk2_c]
      dsimp [g'']; ring
    have hg''_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g'' t := fun t ⟨ht0, ht1⟩ ↦ by
      have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hkb_r : (k : ℝ) ≤ b := by exact_mod_cast hkb
      have hsub_b : ((b : ℝ) - 1) / (b : ℝ) ≤ 1 - t / (b : ℝ) := by
        rw [show ((b : ℝ) - 1) / (b : ℝ) = 1 - 1 / (b : ℝ) by field_simp [hb_ne]]; gcongr
      have hbm1_nn : 0 ≤ 1 - t / ((b : ℝ) - 1) := by
        rw [sub_nonneg, div_le_one hbm1_pos]; linarith
      have hsub_le : 1 - t / ((b : ℝ) - 1) ≤ 1 - t / (b : ℝ) := by
        linarith [div_le_div_of_nonneg_left ht0 hbm1_pos (by linarith : (b : ℝ) - 1 ≤ b)]
      have hpow_nn : 0 ≤ (1 - t / (b : ℝ)) ^ (k - 3) := pow_nonneg (hbm1_nn.trans hsub_le) _
      have hcoeff : ((k : ℝ) - 2) / ((b : ℝ) - 1) ≤
          ((k : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / (b : ℝ)) := by
        linarith [div_nonneg (by nlinarith : 0 ≤ 2 * (b : ℝ) * ((b : ℝ) - k) + k)
          (mul_nonneg (sq_nonneg (b : ℝ)) hbm1_pos.le),
          show ((k : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / (b : ℝ)) - ((k : ℝ) - 2) / ((b : ℝ) - 1) =
            (2 * (b : ℝ) * ((b : ℝ) - k) + k) / ((b : ℝ) ^ 2 * ((b : ℝ) - 1)) by
            field_simp [hb_ne, hbm1_pos.ne']; ring]
      refine mul_nonneg (by linarith) (sub_nonneg.mpr ?_)
      calc ((k : ℝ) - 2) / ((b : ℝ) - 1) * (1 - t / ((b : ℝ) - 1)) ^ (k - 3)
          ≤ ((k : ℝ) - 2) / ((b : ℝ) - 1) * (1 - t / (b : ℝ)) ^ (k - 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbm1_nn hsub_le _)
              (div_nonneg (by linarith) hbm1_pos.le)
        _ ≤ ((k : ℝ) / (b : ℝ) * (((b : ℝ) - 1) / (b : ℝ))) * (1 - t / (b : ℝ)) ^ (k - 3) :=
            mul_le_mul_of_nonneg_right hcoeff hpow_nn
        _ ≤ ((k : ℝ) / (b : ℝ) * (1 - t / (b : ℝ))) * (1 - t / (b : ℝ)) ^ (k - 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_b (by positivity)) hpow_nn
        _ = (k : ℝ) / (b : ℝ) * (1 - t / (b : ℝ)) ^ (k - 2) := by
            rw [mul_assoc, ← pow_succ', show k - 3 + 1 = k - 2 by omega]
    have hg'_mono := monotoneOn_Icc_of_deriv hderiv_g' hg''_nonneg
    have hg_mono := monotoneOn_Icc_of_deriv hderiv_g fun t ht ↦
      (show (0 : ℝ) = g' 0 by simp [g']).trans_le (hg'_mono ⟨le_rfl, zero_le_one⟩ ht ht.1)
    have hgx := (show (0 : ℝ) = g 0 by simp [g]).trans_le
      (hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0)
    change 0 ≤ g x at hgx; dsimp [g] at hgx; linarith

private noncomputable def curvRec (p : ℕ) (b : ℕ → ℕ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    (1 - ε (p - (k + 1)) * curvRec p b ε k) / (b (p - (k + 1)) : ℝ) + curvRec p b ε k

private lemma sum_range_sum_range_swap (p : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range i, F i j =
      ∑ j ∈ Finset.range p, ∑ i ∈ Finset.Ico (j + 1) p, F i j := by
  induction p with | zero => simp | succ p ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.Ico_self (p + 1),
      Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.sum_Ico_succ_top (Finset.mem_range.mp hj)]

/-- **General Curvature-Based Greedy Approximation Guarantee (Conforti--Cornu\'ejols)**:
for `1 ≤ p`, `f` monotone and submodular on `{S | S ⊆ U ∧ S.card ≤ 2 * p}`, and `0 ≤ α ≤ 1`
with `(1 - α) * marginalReturn f e ∅ ≤ marginalReturn f e A` for `A ⊆ U`, `A.card < 2 * p`,
`e ∈ U \ A`, any cardinality-`p` greedy run satisfies
`totalCurvatureBound α p * (f T - f ∅) ≤ f out - f ∅` for all `T ⊆ U`, `T.card ≤ p`. -/
theorem IsGreedyFamilyRun.approx_of_curvature_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {p : ℕ} (hp : 1 ≤ p)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p})
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hcurv : ∀ ⦃A : Finset E⦄ ⦃e : E⦄, A ⊆ U → A.card < 2 * p → e ∈ U →
      e ∉ A → (1 - α) * marginalReturn f e ∅ ≤ marginalReturn f e A) :
    totalCurvatureBound α p * (f T - f ∅) ≤ f out - f ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ p}
  let ℱ₂ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * p}
  have hℱsub : ℱ ⊆ ℱ₂ := fun _ hS ↦ ⟨hS.1, hS.2.trans (by omega)⟩
  have h0mem : ∅ ∈ ℱ := ⟨Finset.empty_subset U, by simp⟩; have hP : 0 ≤ f T - f ∅ :=
    sub_nonneg.mpr (hmono (hℱsub h0mem) (hℱsub hT) (Finset.empty_subset T))
  have hlower₂ : IsLowerSet ℱ₂ :=
    fun _ _ hAB hB ↦ ⟨hAB.trans hB.1, (Finset.card_le_card hAB).trans hB.2⟩
  by_cases hpU : p ≤ U.card
  · obtain ⟨s, hcard_seq, hout_eq, hs_spec⟩ := greedy_card_run_props hp hrun hpU
    let δ : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
    let b : ℕ → ℕ := fun i ↦ p - (T ∩ seq i).card
    let ε : ℕ → ℝ := fun i ↦ if s i ∈ T then 1 else α
    have hδ_nn : ∀ i < p, 0 ≤ δ i := fun i _ ↦ sub_nonneg.mpr (hmono
      (hℱsub (hrun.seq_mem_family h0mem i)) (hℱsub (hrun.seq_mem_family h0mem (i + 1)))
      (hrun.seq_mono (by omega)))
    have hb_ge : ∀ i < p, p - i ≤ b i := fun i hi ↦ Nat.sub_le_sub_left
      ((Finset.card_le_card Finset.inter_subset_right).trans_eq (hcard_seq i hi.le)) p
    have hb_pos : ∀ i < p, 1 ≤ b i := fun i hi ↦ by have := hb_ge i hi; omega
    have hb_step : ∀ j < p, (s j ∈ T → b (j + 1) = b j - 1) ∧ (s j ∉ T → b (j + 1) = b j) :=
      fun j hj ↦ by
        have hs_not : s j ∉ T ∩ seq j := fun h ↦
          (mem_greedyCandidates_iff.mp (hs_spec j hj).1).2.1 (Finset.mem_inter.mp h).2
        refine ⟨fun hT' ↦ ?_, fun hT' ↦ ?_⟩ <;> dsimp [b] <;> rw [(hs_spec j hj).2.1]
        · rw [Finset.inter_insert_of_mem hT', Finset.card_insert_of_notMem hs_not]; omega
        · rw [Finset.inter_insert_of_notMem hT']
    have hineq : ∀ i < p, f T - f ∅ ≤ (∑ j ∈ Finset.range i, ε j * δ j) + (b i : ℝ) * δ i := by
      intro i hi; obtain ⟨_, hseq_i, hs_max_i⟩ := hs_spec i hi; have hsub_sum :
          f (T ∪ seq i) - f (seq i) ≤ ∑ x ∈ T \ seq i, marginalReturn f x (seq i) := by
        have h := hsub.sub_le_sum_marginalReturn hlower₂ Finset.disjoint_sdiff (by
          rw [Finset.union_comm, Finset.sdiff_union_self_eq_union]
          exact ⟨Finset.union_subset hT.1 (hrun.seq_subset i),
            (Finset.card_union_le T (seq i)).trans
              (by rw [hcard_seq i hi.le]; have := hT.2; omega)⟩)
        rwa [Finset.union_comm, Finset.sdiff_union_self_eq_union] at h
      have hterm_last : f (T ∪ seq i) - f (seq i) ≤ (b i : ℝ) * δ i := by
        have hcs : (T \ seq i).card ≤ b i := by
          have := Finset.card_sdiff_add_card_inter T (seq i); have := hT.2; dsimp [b]; omega
        refine hsub_sum.trans (((Finset.sum_le_sum fun x hx ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcs) (hδ_nn i hi)))
        rw [Finset.mem_sdiff] at hx; dsimp [δ]; rw [hseq_i, marginalReturn_def]
        exact hs_max_i x (mem_greedyCandidates_of_sdiff (hrun.seq_subset i)
          (by rw [hcard_seq i hi.le]; exact hi) hx.1 hT.1 hx.2)
      have hT_lower : ∑ j ∈ Finset.range i, (1 - ε j) * δ j ≤ f (T ∪ seq i) - f T := by
        rw [show f (T ∪ seq i) - f T =
            ∑ j ∈ Finset.range i, (f (T ∪ seq (j + 1)) - f (T ∪ seq j)) by
          simpa [hrun.1] using (sum_step_gains_seq (fun A ↦ f (T ∪ A)) hrun.1 i).symm]
        refine Finset.sum_le_sum fun j hj ↦ ?_; have hj_lt := (Finset.mem_range.mp hj).trans hi
        obtain ⟨hs_cand_j, hseq_j, _⟩ := hs_spec j hj_lt
        have hm := mem_greedyCandidates_iff.mp hs_cand_j; by_cases hsT : s j ∈ T
        · simp [ε, hsT, hseq_j, Finset.union_insert,
            Finset.insert_eq_of_mem (Finset.mem_union_left _ hsT)]
        · have hA_card : (T ∪ seq j).card < 2 * p := by
            have := Finset.card_union_le T (seq j); rw [hcard_seq j hj_lt.le] at this
            have := hT.2; omega
          have hδj : δ j ≤ marginalReturn f (s j) ∅ := by
            dsimp [δ]; rw [hseq_j, marginalReturn_def]
            exact hsub (Finset.empty_subset _) hm.2.1 (hℱsub hm.2.2)
          rw [show ε j = α by simp [ε, hsT], hseq_j, Finset.union_insert, ← marginalReturn_def]
          exact (mul_le_mul_of_nonneg_left hδj (sub_nonneg.mpr hα1)).trans (hcurv
            (Finset.union_subset hT.1 (hrun.seq_subset j)) hA_card hm.1 (by simp [hsT, hm.2.1]))
      have hsum_alg : (∑ j ∈ Finset.range i, δ j) - ∑ j ∈ Finset.range i, (1 - ε j) * δ j =
          ∑ j ∈ Finset.range i, ε j * δ j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [sum_step_gains_seq f hrun.1 i]
    let S : ℕ → ℝ := fun j ↦ curvRec p b ε (p - j)
    let y : ℕ → ℝ := fun j ↦ (1 - ε j * S (j + 1)) / (b j : ℝ)
    have hS_sum : ∀ j ≤ p, S j = ∑ i ∈ Finset.Ico j p, y i := fun j hj ↦ by
      have hk_sum : ∀ k ≤ p, curvRec p b ε k = ∑ i ∈ Finset.Ico (p - k) p, y i := fun k hk ↦ by
        induction k with | zero => simp [curvRec] | succ k ih =>
          have heq : p - (k + 1) + 1 = p - k := by omega
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : p - (k + 1) < p), heq,
            ← ih (Nat.le_of_succ_le hk), curvRec]; dsimp [y, S]
          rw [heq, Nat.sub_sub_self (Nat.le_of_succ_le hk)]
      simpa [S, Nat.sub_sub_self hj] using hk_sum (p - j) (Nat.sub_le p j)
    have hk_ind : ∀ k ≤ p, 0 ≤ S (p - k) ∧ S (p - k) ≤ (k : ℝ) / (b (p - k) : ℝ) ∧
        (0 < k → 0 ≤ y (p - k)) ∧ (α = 0 → S (p - k) = (k : ℝ) / (b (p - k) : ℝ)) ∧
        (0 < α → 1 - α * S (p - k) ≤ (1 - α / (b (p - k) : ℝ)) ^ k) := fun k hk ↦ by
      induction k with | zero => simp [S, curvRec] | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with ⟨hS_nn, hS_le, _, hS_zero, hS_pos⟩
        set j' := p - (k + 1)
        have hj'_lt : j' < p := by omega
        have hj'1 : j' + 1 = p - k := by omega
        have hS_rec : S j' = y j' + S (p - k) := by
          dsimp [S, y]; rw [show p - j' = k + 1 by omega, curvRec,
            show p - (k + 1) = j' by rfl, hj'1, Nat.sub_sub_self (Nat.le_of_succ_le hk)]
        have hb_j'_pos : (0 : ℝ) < b j' := by exact_mod_cast hb_pos j' hj'_lt
        have hy_eq : y j' = (1 - ε j' * S (p - k)) / (b j' : ℝ) := by dsimp [y]; rw [hj'1]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hS0 : S (p - 0) = 0 := by simp [S, curvRec]
          have hS1 : S j' = 1 / (b j' : ℝ) := by rw [hS_rec, hy_eq, hS0]; ring
          refine ⟨by rw [hS1]; positivity, by rw [hS1, Nat.cast_one],
            fun _ ↦ by rw [hy_eq, hS0, mul_zero, sub_zero]; positivity,
            fun _ ↦ by rw [hS1, Nat.cast_one], fun _ ↦ by rw [hS1, pow_one]; ring_nf; rfl⟩
        · have hpk_lt : p - k < p := by omega
          have hS_next_le1 : S (p - k) ≤ 1 := hS_le.trans
            ((div_le_one (by exact_mod_cast hb_pos (p - k) hpk_lt)).mpr
              (by exact_mod_cast (by have := hb_ge (p - k) hpk_lt; omega : k ≤ b (p - k))))
          have hy_nn : 0 ≤ y j' := by
            rw [hy_eq]; exact div_nonneg (sub_nonneg.mpr ((mul_le_mul (by dsimp [ε]; split_ifs <;>
              linarith : ε j' ≤ 1) hS_next_le1 hS_nn zero_le_one).trans_eq (one_mul 1)))
              hb_j'_pos.le
          have hS_j'_nn : 0 ≤ S j' := hS_rec ▸ add_nonneg hy_nn hS_nn; by_cases hsj : s j' ∈ T
          · have hbn : b (p - k) = b j' - 1 := hj'1 ▸ (hb_step j' hj'_lt).1 hsj
            have hbn_pos : (0 : ℝ) < b (p - k) := by exact_mod_cast hb_pos (p - k) hpk_lt
            have hbm1 : (b (p - k) : ℝ) = (b j' : ℝ) - 1 := by
              rw [hbn, Nat.cast_sub (hb_pos j' hj'_lt), Nat.cast_one]
            have hS_id : S j' = 1 / (b j' : ℝ) + ((b j' : ℝ) - 1) / (b j' : ℝ) * S (p - k) := by
              rw [hS_rec, hy_eq, show ε j' = 1 by simp [ε, hsj], one_mul]
              field_simp [hb_j'_pos.ne']; ring
            refine ⟨hS_j'_nn, ?_, fun _ ↦ hy_nn, fun hαz ↦ ?_, fun hαp ↦ ?_⟩
            · have hmul := mul_le_mul_of_nonneg_left hS_le (div_nonneg hbn_pos.le hb_j'_pos.le)
              rw [show (b (p - k) : ℝ) / (b j' : ℝ) * ((k : ℝ) / (b (p - k) : ℝ)) =
                (k : ℝ) / (b j' : ℝ) by field_simp [hb_j'_pos.ne', hbn_pos.ne']] at hmul
              rw [hS_id, ← hbm1, Nat.cast_add, Nat.cast_one, add_div]; linarith
            · rw [hS_id, ← hbm1, hS_zero hαz, Nat.cast_add, Nat.cast_one]
              field_simp [hb_j'_pos.ne', hbn_pos.ne']; ring
            · have hpoly := curvature_poly_step_ineq (b := b j') (k := k + 1) (by omega)
                (by have := hb_ge j' hj'_lt; omega) hα0 hα1
              have h1 := (add_le_add (le_refl (1 - α)) (mul_le_mul_of_nonneg_left
                (hbm1 ▸ hS_pos hαp) (hbm1 ▸ hbn_pos.le))).trans (by simpa using hpoly)
              rw [show 1 - α * S j' =
                  ((1 - α) + ((b j' : ℝ) - 1) * (1 - α * S (p - k))) / (b j' : ℝ) by
                rw [hS_id]; field_simp [hb_j'_pos.ne']; ring]
              exact (div_le_iff₀ hb_j'_pos).mpr (by linarith)
          · have hbn : b (p - k) = b j' := hj'1 ▸ (hb_step j' hj'_lt).2 hsj
            have hεα : ε j' = α := by simp [ε, hsj]
            have hS_id : S j' = 1 / (b j' : ℝ) + (1 - α / (b j' : ℝ)) * S (p - k) := by
              rw [hS_rec, hy_eq, hεα]; field_simp [hb_j'_pos.ne']; ring
            refine ⟨hS_j'_nn, ?_, fun _ ↦ hy_nn, fun hαz ↦ ?_, fun hαp ↦ ?_⟩
            · rw [hbn] at hS_le; rw [hS_id, Nat.cast_add, Nat.cast_one]
              have := mul_le_mul_of_nonneg_right
                (by linarith [div_nonneg hα0 hb_j'_pos.le] : 1 - α / (b j' : ℝ) ≤ 1) hS_nn
              linarith [show (1 : ℝ) / (b j' : ℝ) + (k : ℝ) / (b j' : ℝ) =
                ((k : ℝ) + 1) / (b j' : ℝ) by ring]
            · rw [hS_rec, hy_eq, hεα, hαz, zero_mul, sub_zero, hS_zero hαz, hbn,
                Nat.cast_add, Nat.cast_one]; ring
            · rw [show 1 - α * S j' = (1 - α / (b j' : ℝ)) * (1 - α * S (p - k)) by
                rw [hS_id]; field_simp [hb_j'_pos.ne']; ring, pow_succ']
              exact mul_le_mul_of_nonneg_left (by rw [← hbn]; exact hS_pos hαp)
                (sub_nonneg.mpr ((div_le_one hb_j'_pos).mpr
                  (hα1.trans (by exact_mod_cast hb_pos j' hj'_lt))))
    have hsum_weighted : S 0 * (f T - f ∅) ≤ ∑ j ∈ Finset.range p, δ j := by
      have hy_nn : ∀ i ∈ Finset.range p, 0 ≤ y i := fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        simpa [Nat.sub_sub_self hi_lt.le] using (hk_ind (p - i) (Nat.sub_le p i)).2.2.1 (by omega)
      have h1 : S 0 * (f T - f ∅) ≤
          ∑ i ∈ Finset.range p, y i * ((∑ j ∈ Finset.range i, ε j * δ j) + (b i : ℝ) * δ i) := by
        rw [show S 0 = ∑ i ∈ Finset.range p, y i by
          simpa [Nat.Ico_zero_eq_range] using hS_sum 0 (Nat.zero_le p), Finset.sum_mul]
        exact Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hineq i (Finset.mem_range.mp hi)) (hy_nn i hi)
      refine h1.trans_eq ?_; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [sum_range_sum_range_swap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; have hb_j_ne : (b j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := hb_pos j (Finset.mem_range.mp hj); omega)
      rw [show ∑ i ∈ Finset.Ico (j + 1) p, y i * (ε j * δ j) = S (j + 1) * (ε j * δ j) by
        rw [← Finset.sum_mul, hS_sum (j + 1) (Finset.mem_range.mp hj)]]
      dsimp [y]; field_simp [hb_j_ne]; ring
    have hS0_lower : totalCurvatureBound α p ≤ S 0 := by
      have hb0 : b 0 = p := by dsimp [b]; simp [hrun.1]
      have hkp := hk_ind p le_rfl; rw [Nat.sub_self] at hkp
      rcases eq_or_lt_of_le hα0 with rfl | hαp
      · rw [totalCurvatureBound_zero, hkp.2.2.2.1 rfl, hb0]; simp [show (p : ℝ) ≠ 0 by positivity]
      · have hpos := hkp.2.2.2.2 hαp; rw [hb0] at hpos
        simp only [totalCurvatureBound_def, hαp.ne', ↓reduceIte, div_le_iff₀ hαp]; linarith
    exact (mul_le_mul_of_nonneg_right hS0_lower hP).trans
      (hsum_weighted.trans_eq (hout_eq ▸ sum_step_gains_seq f hrun.1 p))
  · exact approx_of_card_lt (hmono.mono fun _ h ↦ hℱsub h) hrun hT hpU
      (totalCurvatureBound_le_one hα0 (hα1.trans (by exact_mod_cast hp)))

/-- Specialization of `IsGreedyFamilyRun.approx_of_curvature_le` using `totalCurvatureOn f U`. -/
theorem totalCurvatureOn_approx {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {p : ℕ} (hp : 1 ≤ p) (h0 : 0 ≤ f ∅) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    totalCurvatureBound (totalCurvatureOn f U) p * (f T - f ∅) ≤ f out - f ∅ := by
  have hcurv1 : totalCurvatureOn f U ≤ 1 := totalCurvatureOn_le_one hmono
  refine IsGreedyFamilyRun.approx_of_curvature_le hp (hmono.mono fun _ h ↦ h.1)
    (hsub.mono fun _ h ↦ h.1) hrun hT (totalCurvatureOn_nonneg h0 hsub) hcurv1
    fun A e hAU _ heU heA ↦ ?_
  have hm_le : marginalReturn f e ∅ ≤ f {e} := by rw [marginalReturn_empty]; linarith
  exact (mul_le_mul_of_nonneg_left hm_le (sub_nonneg.mpr hcurv1)).trans
    (one_sub_totalCurvatureOn_mul_le_marginalReturn hmono hsub hAU heU heA)

/-- Specialization of `IsGreedyFamilyRun.approx_of_curvature_le` using `totalCurvature f`. -/
theorem totalCurvature_approx {E : Type*} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (U : Finset E) {p : ℕ} (hp : 1 ≤ p) {seq : ℕ → Finset E}
    {out : Finset E} (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    totalCurvatureBound (totalCurvature f) p * f T ≤ f out := by
  simpa [hf.map_empty] using IsGreedyFamilyRun.approx_of_curvature_le hp
    (hf.monotone.isMonotoneOver _) (hf.submodular.isSubmodularOver _) hrun hT
    (totalCurvature_nonneg hf) (totalCurvature_le_one hf) fun A e _ _ _ heA ↦ by
      rw [marginalReturn_empty_of_map_empty hf.map_empty]
      exact one_sub_totalCurvature_mul_le_marginalReturn hf heA

/-- Specialization of `IsGreedyFamilyRun.approx_of_curvature_le` using
`restrictedCurvature f (2 * p)`. -/
theorem restrictedCurvature_approx {E : Type*} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (U : Finset E) {p : ℕ} (hp : 1 ≤ p) {seq : ℕ → Finset E}
    {out : Finset E} (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ p} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ p}) :
    totalCurvatureBound (restrictedCurvature f (2 * p)) p * f T ≤ f out := by
  simpa [hf.map_empty] using IsGreedyFamilyRun.approx_of_curvature_le hp
    (hf.monotone.isMonotoneOver _) (hf.submodular.isSubmodularOver _) hrun hT
    (restrictedCurvature_nonneg hf (2 * p)) (restrictedCurvature_le_one hf (2 * p))
    fun A e _ hA_card _ heA ↦ by
      rw [marginalReturn_empty_of_map_empty hf.map_empty]
      exact one_sub_restrictedCurvature_mul_le_marginalReturn hf hA_card heA

end TotalCurvatureGreedy

/-! ### 3. Conforti--Cornu\'ejols greedy curvature -/

section GreedyCurvature

private noncomputable def activeGreedyCurvaturePairs {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) (seq : ℕ → Finset E) (N : ℕ) : Finset (ℕ × E) :=
  @Finset.filter (ℕ × E) (fun p ↦
    p.2 ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq p.1) ∧
    0 < marginalReturn f p.2 ∅) (Classical.decPred _) ((Finset.range N) ×ˢ U)

private lemma mem_activeGreedyCurvaturePairs_iff {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {N : ℕ} {p : ℕ × E} :
    p ∈ activeGreedyCurvaturePairs f U seq N ↔
      p.1 < N ∧ p.2 ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq p.1) ∧
      0 < marginalReturn f p.2 ∅ := by
  simp only [activeGreedyCurvaturePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨h1, _⟩, h3, h4⟩ ↦ ⟨h1, h3, h4⟩,
    fun ⟨h1, h3, h4⟩ ↦ ⟨⟨h1, (mem_greedyCandidates_iff.mp h3).1⟩, h3, h4⟩⟩

/-- Trajectory-dependent greedy curvature $\alpha_G(f, U, \mathrm{seq}, N)$. -/
@[expose] noncomputable def greedyCurvature {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (N : ℕ) : ℝ :=
  let S := @Finset.filter (ℕ × E) (fun p ↦
    p.2 ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq p.1) ∧
    0 < marginalReturn f p.2 ∅) (Classical.decPred _) ((Finset.range N) ×ˢ U)
  if h : S.Nonempty then
    S.sup' h (fun p ↦ 1 - marginalReturn f p.2 (seq p.1) / marginalReturn f p.2 ∅)
  else 0

/-- Definitional formula for `Optimization.greedyCurvature`. -/
theorem greedyCurvature_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (U : Finset E)
    (seq : ℕ → Finset E) (N : ℕ) :
    greedyCurvature f U seq N = if h : (@Finset.filter (ℕ × E) (fun p ↦
          p.2 ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq p.1) ∧
          0 < marginalReturn f p.2 ∅) (Classical.decPred _) ((Finset.range N) ×ˢ U)).Nonempty then
        (@Finset.filter (ℕ × E) (fun p ↦
          p.2 ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq p.1) ∧
          0 < marginalReturn f p.2 ∅) (Classical.decPred _) ((Finset.range N) ×ˢ U)).sup' h
          (fun p ↦ 1 - marginalReturn f p.2 (seq p.1) / marginalReturn f p.2 ∅) else 0 := rfl

private lemma greedyCurvature_eq_active {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (N : ℕ) : greedyCurvature f U seq N =
    if h : (activeGreedyCurvaturePairs f U seq N).Nonempty then
      (activeGreedyCurvaturePairs f U seq N).sup' h
        (fun p ↦ 1 - marginalReturn f p.2 (seq p.1) / marginalReturn f p.2 ∅) else 0 := rfl

/-- At `N = 0`, `greedyCurvature f U seq 0 = 0`. -/
@[simp, grind =]
theorem greedyCurvature_zero {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (U : Finset E)
    (seq : ℕ → Finset E) : greedyCurvature f U seq 0 = 0 := by
  have hemp : ¬ (activeGreedyCurvaturePairs f U seq 0).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]; ext p; simp [mem_activeGreedyCurvaturePairs_iff]
  simp [greedyCurvature_eq_active, hemp]

/-- Linear greedy-curvature approximation bound `1 - α * (1 - 1 / N)`. -/
@[expose] noncomputable def greedyCurvatureBound (α : ℝ) (N : ℕ) : ℝ := 1 - α * (1 - 1 / (N : ℝ))

/-- Definitional formula for `Optimization.greedyCurvatureBound`. -/
theorem greedyCurvatureBound_def (α : ℝ) (N : ℕ) :
    greedyCurvatureBound α N = 1 - α * (1 - 1 / (N : ℝ)) := rfl

/-- At `α = 0`, `greedyCurvatureBound 0 N = 1`. -/
@[simp, grind =]
theorem greedyCurvatureBound_zero (N : ℕ) : greedyCurvatureBound 0 N = 1 := by
  simp [greedyCurvatureBound_def]

/-- At `N = 1`, `greedyCurvatureBound α 1 = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem greedyCurvatureBound_one_nat (α : ℝ) : greedyCurvatureBound α 1 = 1 := by
  simp [greedyCurvatureBound_def]

/-- At `α = 1`, `greedyCurvatureBound 1 N = 1 / (N : ℝ)`. -/
@[simp, grind =]
theorem greedyCurvatureBound_one (N : ℕ) : greedyCurvatureBound 1 N = 1 / (N : ℝ) := by
  simp [greedyCurvatureBound_def]

/-- For `1 ≤ N`, `α ↦ greedyCurvatureBound α N` is antitone on `ℝ`. -/
theorem greedyCurvatureBound_antitone {N : ℕ} (hN : 1 ≤ N) :
    Antitone (fun α ↦ greedyCurvatureBound α N) := fun _ _ _ ↦ by
  have h1N : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hN)]; exact_mod_cast hN
  change 1 - _ * (1 - 1 / (N : ℝ)) ≤ 1 - _ * (1 - 1 / (N : ℝ)); nlinarith

/-- Whenever `f` is submodular on `{S | S ⊆ U ∧ S.card ≤ N}`, `0 ≤ greedyCurvature f U seq N`. -/
theorem greedyCurvature_nonneg {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {seq : ℕ → Finset E} {N : ℕ} (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N}) :
    0 ≤ greedyCurvature f U seq N := by
  by_cases hne : (activeGreedyCurvaturePairs f U seq N).Nonempty
  · obtain ⟨p, hp⟩ := hne; rcases mem_activeGreedyCurvaturePairs_iff.mp hp with ⟨_, hcand, hpos⟩
    have hm := mem_greedyCandidates_iff.mp hcand
    simp only [greedyCurvature_eq_active,
      show (activeGreedyCurvaturePairs f U seq N).Nonempty from ⟨p, hp⟩, ↓reduceDIte]
    exact (sub_nonneg.mpr ((div_le_one hpos).mpr
      (hsub (Finset.empty_subset _) hm.2.1 hm.2.2))).trans (Finset.le_sup'
      (fun q ↦ 1 - marginalReturn f q.2 (seq q.1) / marginalReturn f q.2 ∅) hp)
  · simp [greedyCurvature_eq_active, hne]

/-- Whenever `f` is monotone on `{S | S ⊆ U ∧ S.card ≤ N}`, `greedyCurvature f U seq N ≤ 1`. -/
theorem greedyCurvature_le_one {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {seq : ℕ → Finset E} {N : ℕ} (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N}) :
    greedyCurvature f U seq N ≤ 1 := by
  by_cases hne : (activeGreedyCurvaturePairs f U seq N).Nonempty
  · simp only [greedyCurvature_eq_active, hne, ↓reduceDIte, Finset.sup'_le_iff]; intro p hp
    rcases mem_activeGreedyCurvaturePairs_iff.mp hp with ⟨_, hcand, _⟩
    have hm := mem_greedyCandidates_iff.mp hcand
    have hmr_nn : 0 ≤ marginalReturn f p.2 (seq p.1) := by
      rw [marginalReturn_def, sub_nonneg]
      exact hmono ⟨(Finset.subset_insert _ _).trans hm.2.2.1,
        (Finset.card_le_card (Finset.subset_insert _ _)).trans hm.2.2.2⟩
        hm.2.2 (Finset.subset_insert _ _)
    linarith [div_nonneg hmr_nn (mem_activeGreedyCurvaturePairs_iff.mp hp).2.2.le]
  · simp [greedyCurvature_eq_active, hne]

/-- Greedy curvature is bounded above by `totalCurvatureOn f U` whenever `f ∅ = 0`. -/
theorem greedyCurvature_le_totalCurvatureOn {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} (h0 : f ∅ = 0) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) (seq : ℕ → Finset E) (N : ℕ) :
    greedyCurvature f U seq N ≤ totalCurvatureOn f U := by
  by_cases hne : (activeGreedyCurvaturePairs f U seq N).Nonempty
  · simp only [greedyCurvature_eq_active, hne, ↓reduceDIte, Finset.sup'_le_iff]; intro p hp
    rcases mem_activeGreedyCurvaturePairs_iff.mp hp with ⟨_, hcand, hpos⟩
    have hm := mem_greedyCandidates_iff.mp hcand
    have hlb := one_sub_totalCurvatureOn_mul_le_marginalReturn hmono hsub
      ((Finset.subset_insert p.2 (seq p.1)).trans hm.2.2.1) hm.1 hm.2.1
    rw [← marginalReturn_empty_of_map_empty h0 p.2] at hlb; linarith [(le_div_iff₀ hpos).mpr hlb]
  · simp only [greedyCurvature_eq_active, hne, ↓reduceDIte]
    exact totalCurvatureOn_nonneg h0.ge hsub

/-- For a global polymatroid rank function `f`, `greedyCurvature f U seq N ≤ totalCurvature f`. -/
theorem greedyCurvature_le_totalCurvature {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) (U : Finset E)
    (seq : ℕ → Finset E) (N : ℕ) : greedyCurvature f U seq N ≤ totalCurvature f :=
  (greedyCurvature_le_totalCurvatureOn hf.map_empty (hf.monotone.isMonotoneOver _)
    (hf.submodular.isSubmodularOver _) seq N).trans (totalCurvatureOn_le_totalCurvature hf U)

/-- Marginal-gain lower bound from greedy curvature at step `i < N`. -/
theorem one_sub_greedyCurvature_mul_le_marginalReturn {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {N : ℕ}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N}) {i : ℕ} (hi : i < N) {y : E}
    (hy : y ∈ greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq i)) :
    (1 - greedyCurvature f U seq N) * marginalReturn f y ∅ ≤ marginalReturn f y (seq i) := by
  have hm := mem_greedyCandidates_iff.mp hy
  have hmr_nn : 0 ≤ marginalReturn f y (seq i) := by
    rw [marginalReturn_def, sub_nonneg]
    exact hmono ⟨(Finset.subset_insert _ _).trans hm.2.2.1,
      (Finset.card_le_card (Finset.subset_insert _ _)).trans hm.2.2.2⟩
      hm.2.2 (Finset.subset_insert y (seq i))
  by_cases hpos : 0 < marginalReturn f y ∅
  · have hp : (i, y) ∈ activeGreedyCurvaturePairs f U seq N :=
      mem_activeGreedyCurvaturePairs_iff.mpr ⟨hi, hy, hpos⟩
    have hle : 1 - marginalReturn f y (seq i) / marginalReturn f y ∅ ≤
        greedyCurvature f U seq N := by
      simp only [greedyCurvature_eq_active,
        show (activeGreedyCurvaturePairs f U seq N).Nonempty from ⟨(i, y), hp⟩, ↓reduceDIte]
      exact Finset.le_sup'
        (fun p ↦ 1 - marginalReturn f p.2 (seq p.1) / marginalReturn f p.2 ∅) hp
    exact (le_div_iff₀ hpos).mp (by linarith)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (greedyCurvature_le_one hmono))
      (not_lt.mp hpos)).trans hmr_nn

/-- At equal curvature `α ∈ [0, N]` with `1 ≤ N`, `greedyCurvatureBound α N ≤
totalCurvatureBound α N`. -/
theorem greedyCurvatureBound_le_totalCurvatureBound {α : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα0 : 0 ≤ α) (hαN : α ≤ N) : greedyCurvatureBound α N ≤ totalCurvatureBound α N := by
  rw [greedyCurvatureBound_def, totalCurvatureBound_eq_sum α hN]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_le : ∑ j ∈ Finset.range N, (1 - (j : ℝ) * (α / (N : ℝ))) ≤
      ∑ j ∈ Finset.range N, (1 - α / (N : ℝ)) ^ j := Finset.sum_le_sum fun j _ ↦ by
    have hpow := one_add_mul_le_pow
      (by linarith [(div_le_one hN_pos).mpr hαN] : (-2 : ℝ) ≤ -(α / (N : ℝ))) j
    rwa [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]
  have hsum_id : ∀ M : ℕ, 2 * ∑ j ∈ Finset.range M, (j : ℝ) = (M : ℝ) * ((M : ℝ) - 1) :=
    fun M ↦ by induction M with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hlhs : (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, (1 - (j : ℝ) * (α / (N : ℝ))) =
      1 - α * ((N : ℝ) - 1) / (2 * (N : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, show ∑ j ∈ Finset.range N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 by
        linarith [hsum_id N]]; field_simp [hN_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  have hdiff_nn : 0 ≤ α * ((N : ℝ) - 1) / (2 * (N : ℝ)) :=
    div_nonneg (mul_nonneg hα0 (sub_nonneg.mpr (by exact_mod_cast hN))) (by positivity)
  linarith [show (1 - α * ((N : ℝ) - 1) / (2 * (N : ℝ))) - (1 - α * (1 - 1 / (N : ℝ))) =
    α * ((N : ℝ) - 1) / (2 * (N : ℝ)) by field_simp [hN_pos.ne']; ring]

/-- **Greedy-Curvature Approximation Theorem (Conforti--Cornu\'ejols)**:
for `1 ≤ N` and monotone submodular `f` on `{S | S ⊆ U ∧ S.card ≤ N}`, any greedy run
satisfies `greedyCurvatureBound (greedyCurvature f U seq N) N * (f T - f ∅) ≤ f out - f ∅`. -/
theorem greedyCurvature_approx {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {N : ℕ} (hN : 1 ≤ N) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N}) {seq : ℕ → Finset E}
    {out : Finset E} (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ N}) :
    greedyCurvatureBound (greedyCurvature f U seq N) N * (f T - f ∅) ≤ f out - f ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ N}
  have h0mem : ∅ ∈ ℱ := ⟨Finset.empty_subset U, by simp⟩; have hlower : IsLowerSet ℱ :=
    fun _ _ hAB hB ↦ ⟨hAB.trans hB.1, (Finset.card_le_card hAB).trans hB.2⟩
  let α : ℝ := greedyCurvature f U seq N; have hα0 : 0 ≤ α := greedyCurvature_nonneg hsub
  have hα1 : α ≤ 1 := greedyCurvature_le_one hmono
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N_nn : 0 ≤ 1 - 1 / (N : ℝ) := by rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hN
  have hbound_le1 : greedyCurvatureBound α N ≤ 1 := by rw [greedyCurvatureBound_def]; nlinarith
  have hbound_nn : 0 ≤ greedyCurvatureBound α N := by
    rw [greedyCurvatureBound_def]; nlinarith [div_nonneg zero_le_one hN_pos.le]
  by_cases hNU : N ≤ U.card
  · obtain ⟨s, hcard_seq, hout_eq, hs_spec⟩ := greedy_card_run_props hN hrun hNU
    let δ : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
    have hδ_nn : ∀ i < N, 0 ≤ δ i := fun i _ ↦ sub_nonneg.mpr (hmono (hrun.seq_mem_family h0mem i)
      (hrun.seq_mem_family h0mem (i + 1)) (hrun.seq_mono (by omega)))
    have hδ_mr : ∀ i < N, δ i = marginalReturn f (s i) (seq i) := fun i hi ↦ by
      dsimp [δ]; rw [(hs_spec i hi).2.1, marginalReturn_def]
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simpa using sub_nonneg.mpr (hmono h0mem (hrun.mem_family h0mem) (Finset.empty_subset out))
    · have hcand0 : ∀ y ∈ T, y ∈ greedyCandidates U ℱ (seq 0) := fun y hy ↦ hrun.1 ▸
        mem_greedyCandidates_of_sdiff (Finset.empty_subset U) (by simpa) hy hT.1
          (Finset.notMem_empty y)
      have hy_mr_nn : ∀ y ∈ T, 0 ≤ marginalReturn f y ∅ := fun y hy ↦ by
        rw [marginalReturn_empty]; exact sub_nonneg.mpr
          (hmono h0mem (hlower (Finset.singleton_subset_iff.mpr hy) hT) (Finset.empty_subset _))
      have hy₀_ex : ∃ y₀ ∈ T, (∀ y ∈ T, marginalReturn f y ∅ ≤ marginalReturn f y₀ ∅) ∧
          marginalReturn f y₀ ∅ ≤ δ 0 ∧ s 0 ∉ T \ {y₀} := by
        by_cases hs0 : s 0 ∈ T
        · exact ⟨s 0, hs0, fun y hy ↦ by simpa [hrun.1] using (hs_spec 0 hN).2.2 y (hcand0 y hy),
            by rw [hδ_mr 0 hN, hrun.1], by simp⟩
        · obtain ⟨y₀, hy₀T, hy₀_max⟩ :=
            Finset.exists_max_image T (fun y ↦ marginalReturn f y ∅) hTne
          refine ⟨y₀, hy₀T, hy₀_max, ?_, fun h ↦ hs0 (Finset.sdiff_subset h)⟩
          rw [hδ_mr 0 hN, hrun.1]; simpa [hrun.1] using (hs_spec 0 hN).2.2 y₀ (hcand0 y₀ hy₀T)
      obtain ⟨y₀, hy₀T, hy₀_max, hy₀_le_δ0, hs0_not_T'⟩ := hy₀_ex
      let T' : Finset E := T \ {y₀}; let M : ℝ := marginalReturn f y₀ ∅
      let S : ℝ := ∑ y ∈ T', marginalReturn f y ∅; have hT'card : T'.card ≤ N - 1 := by
        rw [show T' = T.erase y₀ by rw [Finset.erase_eq], Finset.card_erase_of_mem hy₀T]
        have := hT.2; omega
      have hS_le : S ≤ ((N : ℝ) - 1) * M :=
        ((Finset.sum_le_sum fun y hy ↦ hy₀_max y (Finset.sdiff_subset hy)).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
          (by rw [← Nat.cast_one, ← Nat.cast_sub hN]; exact_mod_cast hT'card) (hy_mr_nn y₀ hy₀T))
      have hfT_le : f T - f ∅ ≤ M + S := by
        have h := hsub.sub_le_sum_marginalReturn hlower (Finset.disjoint_empty_left T) (by simpa)
        rwa [Finset.empty_union, ← Finset.add_sum_erase T (fun y ↦ marginalReturn f y ∅) hy₀T,
          Finset.erase_eq] at h
      let I_hit : Finset ℕ := (Finset.Ico 1 N).filter (fun j ↦ s j ∈ T')
      let I_miss : Finset ℕ := Finset.Ico 1 N \ I_hit
      have hs_inj : Set.InjOn s (Finset.range N : Set ℕ) := by
        have hlt : ∀ {a b}, a < b → b < N → s a ≠ s b := fun {a b} hab hbN heq ↦
          (mem_greedyCandidates_iff.mp (hs_spec b hbN).1).2.1
            (heq ▸ hrun.seq_mono hab (by rw [(hs_spec a (hab.trans hbN)).2.1]; simp))
        intro i hi j hj hij; by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · exact absurd hij (hlt h (Finset.mem_range.mp hj))
        · exact absurd hij.symm (hlt h (Finset.mem_range.mp hi))
      have hmem : ∀ k ≤ N, ∀ x ∈ seq k, ∃ j < k, s j = x := fun k hk x hx ↦ by
        induction k with | zero => simp [hrun.1] at hx | succ k ihk =>
          rw [(hs_spec k hk).2.1, Finset.mem_insert] at hx; rcases hx with rfl | hxk
          · exact ⟨k, Nat.lt_succ_self k, rfl⟩
          · obtain ⟨j, hjk, rfl⟩ := ihk (Nat.le_of_succ_le hk) hxk; exact ⟨j, by omega, rfl⟩
      have himage : I_hit.image s = T' ∩ seq N := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico,
          Finset.mem_inter, I_hit]
        refine ⟨fun ⟨j, ⟨⟨_, hjN⟩, hjT'⟩, heq⟩ ↦ heq ▸
          ⟨hjT', hrun.seq_mono hjN (by rw [(hs_spec j hjN).2.1]; simp)⟩, fun ⟨hyT', hyseq⟩ ↦ ?_⟩
        obtain ⟨j, hjN, rfl⟩ := hmem N le_rfl y hyseq
        exact ⟨j, ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ hs0_not_T' (h0 ▸ hyT'), hjN⟩, hyT'⟩, rfl⟩
      have hI_hit_sub : (I_hit : Set ℕ) ⊆ (Finset.range N : Set ℕ) := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.filter_subset _ _ hj)).2
      have hmiss_card : (T' \ seq N).card ≤ I_miss.card := by
        have h1 := Finset.card_sdiff_add_card_inter T' (seq N)
        have h2 := Finset.card_sdiff_add_card_inter (Finset.Ico 1 N) I_hit
        rw [← himage, Finset.card_image_of_injOn (hs_inj.mono hI_hit_sub)] at h1
        rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Nat.card_Ico] at h2
        change I_miss.card + I_hit.card = N - 1 at h2; omega
      let m : E → ℝ := fun y ↦ (1 - α) * marginalReturn f y ∅
      have hhit : ∑ y ∈ T' ∩ seq N, m y ≤ ∑ j ∈ I_hit, δ j := by
        rw [← himage, Finset.sum_image fun a ha b hb ↦ hs_inj (hI_hit_sub ha) (hI_hit_sub hb)]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < N := (Finset.mem_Ico.mp (Finset.filter_subset _ _ hj)).2
        rw [hδ_mr j hj_lt]
        exact one_sub_greedyCurvature_mul_le_marginalReturn hmono hj_lt (hs_spec j hj_lt).1
      have hmiss : ∑ y ∈ T' \ seq N, m y ≤ ∑ j ∈ I_miss, δ j := by
        rcases (T' \ seq N).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sum_empty]
          exact Finset.sum_nonneg fun j hj ↦
            hδ_nn j (Finset.mem_Ico.mp (Finset.sdiff_subset hj)).2
        · obtain ⟨ym, hym, hym_max⟩ := Finset.exists_max_image (T' \ seq N) m hne
          have hym_nn : 0 ≤ m ym := mul_nonneg (sub_nonneg.mpr hα1)
            (hy_mr_nn ym (Finset.sdiff_subset (Finset.sdiff_subset hym)))
          have hym_le : ∀ j ∈ I_miss, m ym ≤ δ j := fun j hj ↦ by
            have hj_lt : j < N := (Finset.mem_Ico.mp (Finset.sdiff_subset hj)).2
            have hcand_ym := mem_greedyCandidates_of_sdiff (hrun.seq_subset j)
              (by rw [hcard_seq j hj_lt.le]; exact hj_lt)
              (Finset.sdiff_subset (Finset.sdiff_subset hym)) hT.1
              fun hm ↦ (Finset.mem_sdiff.mp hym).2 (hrun.seq_mono hj_lt.le hm)
            rw [hδ_mr j hj_lt]
            exact (one_sub_greedyCurvature_mul_le_marginalReturn hmono hj_lt hcand_ym).trans
              ((hs_spec j hj_lt).2.2 ym hcand_ym)
          exact ((Finset.sum_le_sum fun y hy ↦ hym_max y hy).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmiss_card) hym_nn).trans
              (by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hym_le))
      have hT'_sum : (1 - α) * S ≤ ∑ j ∈ Finset.Ico 1 N, δ j := by
        have h1 : (1 - α) * S = (∑ y ∈ T' \ seq N, m y) + ∑ y ∈ T' ∩ seq N, m y := by
          rw [← show T' \ (T' ∩ seq N) = T' \ seq N by ext x; simp,
            Finset.sum_sdiff Finset.inter_subset_left, ← Finset.mul_sum]
        have h2 : ∑ j ∈ Finset.Ico 1 N, δ j = (∑ j ∈ I_miss, δ j) + ∑ j ∈ I_hit, δ j := by
          rw [← Finset.sum_sdiff (Finset.filter_subset (fun j ↦ s j ∈ T') (Finset.Ico 1 N))]
        linarith
      have hsum_out : M + (1 - α) * S ≤ f out - f ∅ := by
        rw [show f out - f ∅ = ∑ j ∈ Finset.range N, δ j by
          rw [hout_eq, sum_step_gains_seq f hrun.1 N], ← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
      have halg : M + (1 - α) * S - greedyCurvatureBound α N * (M + S) =
          (α / (N : ℝ)) * (((N : ℝ) - 1) * M - S) := by
        rw [greedyCurvatureBound_def]; field_simp [hN_pos.ne']; ring
      have halg_nn := mul_nonneg (div_nonneg hα0 hN_pos.le) (sub_nonneg.mpr hS_le)
      exact (mul_le_mul_of_nonneg_left hfT_le hbound_nn).trans ((by linarith :
        greedyCurvatureBound α N * (M + S) ≤ M + (1 - α) * S).trans hsum_out)
  · exact approx_of_card_lt hmono hrun hT hNU hbound_le1

/-- Specialization of `greedyCurvature_approx` when `f ∅ = 0`. -/
theorem greedyCurvature_approx_of_map_empty {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {N : ℕ} (hN : 1 ≤ N) (h0 : f ∅ = 0)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U ∧ S.card ≤ N}) {seq : ℕ → Finset E}
    {out : Finset E} (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ N}) :
    greedyCurvatureBound (greedyCurvature f U seq N) N * f T ≤ f out := by
  simpa [h0] using greedyCurvature_approx hN hmono hsub hrun hT

private lemma sup'_const_eq_zero {α : Type*} (s : Finset α) (hs : s.Nonempty) (φ : α → ℝ)
    (h0 : ∀ x ∈ s, φ x = 0) : s.sup' hs φ = 0 :=
  le_antisymm (Finset.sup'_le hs φ fun x hx ↦ (h0 x hx).le)
    (let ⟨x, hx⟩ := hs; (h0 x hx).ge.trans (Finset.le_sup' φ hx))

/-- Modular sanity check: `greedyCurvature` vanishes identically for any additive weight function
`S ↦ ∑ e ∈ S, w e`. -/
theorem greedyCurvature_finsetSum_eq_zero {E : Type*} [DecidableEq E] (w : E → ℝ) (U : Finset E)
    (seq : ℕ → Finset E) (N : ℕ) :
    greedyCurvature (fun S : Finset E ↦ ∑ e ∈ S, w e) U seq N = 0 := by
  by_cases hne : (activeGreedyCurvaturePairs (fun S : Finset E ↦ ∑ e ∈ S, w e) U seq N).Nonempty
  · rw [greedyCurvature_eq_active]; simp only [hne, ↓reduceDIte]
    refine sup'_const_eq_zero _ hne _ fun p hp ↦ ?_
    rcases mem_activeGreedyCurvaturePairs_iff.mp hp with ⟨_, hcand, hpos⟩
    rw [marginalReturn_finsetSum_of_notMem w (mem_greedyCandidates_iff.mp hcand).2.1,
      marginalReturn_finsetSum_of_notMem w (Finset.notMem_empty p.2),
      div_self (by simpa [marginalReturn_finsetSum_of_notMem] using hpos.ne'), sub_self]
  · rw [greedyCurvature_eq_active]; simp [hne]

end GreedyCurvature

/-! ### 4. Wang--Moran--Wang--Pan elemental curvature -/

section ElementalCurvature

private noncomputable def activeElementalTriples {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) : Finset (Finset E × E × E) :=
  @Finset.filter (Finset E × E × E) (fun p ↦
    p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn f p.2.1 p.1)
    (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U))

private lemma mem_activeElementalTriples_iff {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {p : Finset E × E × E} :
    p ∈ activeElementalTriples f U ↔ p.1 ⊆ U ∧ p.2.1 ∈ U ∧ p.2.1 ∉ p.1 ∧
      p.2.2 ∈ U ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn f p.2.1 p.1 := by
  simp only [activeElementalTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

/-- Elemental curvature $\alpha_E(f, U)$ of Wang--Moran--Wang--Pan. -/
@[expose] noncomputable def elementalCurvature {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) : ℝ :=
  let S := @Finset.filter (Finset E × E × E) (fun p ↦
    p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn f p.2.1 p.1)
    (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U))
  if h : S.Nonempty then
    S.sup' h (fun p ↦ marginalReturn f p.2.1 (insert p.2.2 p.1) / marginalReturn f p.2.1 p.1)
  else 0

/-- Definitional formula for `Optimization.elementalCurvature`. -/
theorem elementalCurvature_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (U : Finset E) :
    elementalCurvature f U = if h : (@Finset.filter (Finset E × E × E) (fun p ↦
          p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn f p.2.1 p.1)
          (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U))).Nonempty then
        (@Finset.filter (Finset E × E × E) (fun p ↦
          p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn f p.2.1 p.1)
          (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U))).sup' h
          (fun p ↦ marginalReturn f p.2.1 (insert p.2.2 p.1) / marginalReturn f p.2.1 p.1)
      else 0 := rfl

private lemma elementalCurvature_eq_active {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) : elementalCurvature f U = if h : (activeElementalTriples f U).Nonempty then
      (activeElementalTriples f U).sup' h
        (fun p ↦ marginalReturn f p.2.1 (insert p.2.2 p.1) / marginalReturn f p.2.1 p.1)
    else 0 := rfl

/-- Whenever `f` is monotone on `{S | S ⊆ U}`, `0 ≤ elementalCurvature f U`. -/
theorem elementalCurvature_nonneg {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U}) : 0 ≤ elementalCurvature f U := by
  by_cases hne : (activeElementalTriples f U).Nonempty
  · have ⟨p, hp⟩ := hne
    rcases mem_activeElementalTriples_iff.mp hp with ⟨hpS, hp1U, _, hp2U, _, _, hpos⟩
    have hins2 : insert p.2.2 p.1 ⊆ U := Finset.insert_subset_iff.mpr ⟨hp2U, hpS⟩
    have hmr_nn : 0 ≤ marginalReturn f p.2.1 (insert p.2.2 p.1) := by
      rw [marginalReturn_def, sub_nonneg]
      exact hmono hins2 (Finset.insert_subset_iff.mpr ⟨hp1U, hins2⟩) (Finset.subset_insert _ _)
    simp only [elementalCurvature_eq_active, hne, ↓reduceDIte]
    exact (div_nonneg hmr_nn hpos.le).trans (Finset.le_sup'
      (fun q ↦ marginalReturn f q.2.1 (insert q.2.2 q.1) / marginalReturn f q.2.1 q.1) hp)
  · simp [elementalCurvature_eq_active, hne]

/-- Whenever `f` is submodular on `{S | S ⊆ U}`, `elementalCurvature f U ≤ 1`. -/
theorem elementalCurvature_le_one {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) : elementalCurvature f U ≤ 1 := by
  by_cases hne : (activeElementalTriples f U).Nonempty
  · simp only [elementalCurvature_eq_active, hne, ↓reduceDIte, Finset.sup'_le_iff]; intro p hp
    rcases mem_activeElementalTriples_iff.mp hp with ⟨hpS, hp1U, hp1S, hp2U, _, hne12, hpos⟩
    exact (div_le_one hpos).mpr (hsub (Finset.subset_insert _ _) (by simp [hp1S, hne12])
      (Finset.insert_subset_iff.mpr ⟨hp1U, Finset.insert_subset_iff.mpr ⟨hp2U, hpS⟩⟩))
  · simp [elementalCurvature_eq_active, hne]

/-- Elemental-curvature marginal inequality for `S ⊆ U` and distinct `y₁, y₂ ∈ U \ S`. -/
theorem marginalReturn_insert_le_elementalCurvature_mul {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U S : Finset E} {y₁ y₂ : E}
    (hmono : IsMonotoneOver f {A : Finset E | A ⊆ U})
    (hsub : IsSubmodularOver f {A : Finset E | A ⊆ U}) (hSU : S ⊆ U)
    (hy1U : y₁ ∈ U) (hy1S : y₁ ∉ S) (hy2U : y₂ ∈ U) (hy2S : y₂ ∉ S) (hne : y₁ ≠ y₂) :
    marginalReturn f y₁ (insert y₂ S) ≤ elementalCurvature f U * marginalReturn f y₁ S := by
  by_cases hpos : 0 < marginalReturn f y₁ S
  · have hp : (S, y₁, y₂) ∈ activeElementalTriples f U :=
      mem_activeElementalTriples_iff.mpr ⟨hSU, hy1U, hy1S, hy2U, hy2S, hne, hpos⟩
    refine (div_le_iff₀ hpos).mp ?_; simp only [elementalCurvature_eq_active,
      show (activeElementalTriples f U).Nonempty from ⟨(S, y₁, y₂), hp⟩, ↓reduceDIte]
    exact Finset.le_sup'
      (fun p ↦ marginalReturn f p.2.1 (insert p.2.2 p.1) / marginalReturn f p.2.1 p.1) hp
  · have hmr_nn : 0 ≤ marginalReturn f y₁ S := by
      rw [marginalReturn_def, sub_nonneg]
      exact hmono hSU (Finset.insert_subset_iff.mpr ⟨hy1U, hSU⟩) (Finset.subset_insert _ _)
    have hsub_le := hsub (Finset.subset_insert y₂ S) (by simp [hy1S, hne])
      (Finset.insert_subset_iff.mpr ⟨hy1U, Finset.insert_subset_iff.mpr ⟨hy2U, hSU⟩⟩)
    rw [le_antisymm (not_lt.mp hpos) hmr_nn, mul_zero]; linarith

/-- Wang--Moran--Wang--Pan elemental-curvature approximation bound. -/
@[expose] noncomputable def elementalCurvatureBound (α : ℝ) (N : ℕ) : ℝ :=
  1 - ((∑ r ∈ Finset.Ico 1 N, α ^ r) / (∑ r ∈ Finset.range N, α ^ r)) ^ N

/-- Definitional formula for `Optimization.elementalCurvatureBound`. -/
theorem elementalCurvatureBound_def (α : ℝ) (N : ℕ) : elementalCurvatureBound α N =
    1 - ((∑ r ∈ Finset.Ico 1 N, α ^ r) / (∑ r ∈ Finset.range N, α ^ r)) ^ N := rfl

private lemma one_le_sum_range_pow {α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα0 : 0 ≤ α) :
    1 ≤ ∑ r ∈ Finset.range N, α ^ r := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN, pow_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ pow_nonneg hα0 r)

/-- Equivalent form `1 - (1 - 1 / ∑ r ∈ range N, α ^ r) ^ N` for `1 ≤ N` and `0 ≤ α`. -/
theorem elementalCurvatureBound_eq {α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα0 : 0 ≤ α) :
    elementalCurvatureBound α N = 1 - (1 - 1 / ∑ r ∈ Finset.range N, α ^ r) ^ N := by
  have hsplit : ∑ r ∈ Finset.range N, α ^ r = 1 + ∑ r ∈ Finset.Ico 1 N, α ^ r := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN, pow_zero]
  have hS_ne : (∑ r ∈ Finset.range N, α ^ r) ≠ 0 := by linarith [one_le_sum_range_pow hN hα0]
  rw [elementalCurvatureBound_def, show ∑ r ∈ Finset.Ico 1 N, α ^ r =
      (∑ r ∈ Finset.range N, α ^ r) - 1 by linarith]; congr 2; field_simp [hS_ne]

/-- At `α = 0` with `1 ≤ N`, `elementalCurvatureBound 0 N = 1`. -/
@[simp, grind =]
theorem elementalCurvatureBound_zero {N : ℕ} (hN : 1 ≤ N) : elementalCurvatureBound 0 N = 1 := by
  have hnum : ∑ r ∈ Finset.Ico 1 N, (0 : ℝ) ^ r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ zero_pow (by have := (Finset.mem_Ico.mp hr).1; omega)
  simp [elementalCurvatureBound_def, hnum, show N ≠ 0 by omega]

/-- At `N = 1`, `elementalCurvatureBound α 1 = 1` for every `α : ℝ`. -/
@[simp, grind =]
theorem elementalCurvatureBound_one_nat (α : ℝ) : elementalCurvatureBound α 1 = 1 := by
  simp [elementalCurvatureBound_def]

/-- At `α = 1`, `elementalCurvatureBound 1 N = 1 - (1 - 1 / (N : ℝ)) ^ N`. -/
@[simp, grind =]
theorem elementalCurvatureBound_one (N : ℕ) :
    elementalCurvatureBound 1 N = 1 - (1 - 1 / (N : ℝ)) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [elementalCurvatureBound_def]
  · rw [elementalCurvatureBound_eq hN zero_le_one]; simp

/-- For `1 ≤ N`, `0 ≤ elementalCurvatureBound α N` whenever `0 ≤ α`. -/
theorem elementalCurvatureBound_nonneg {α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα0 : 0 ≤ α) :
    0 ≤ elementalCurvatureBound α N := by
  rw [elementalCurvatureBound_eq hN hα0, sub_nonneg]; have hS := one_le_sum_range_pow hN hα0
  exact pow_le_one₀ (sub_nonneg.mpr (div_le_one_of_le₀ hS (by linarith)))
    (sub_le_self _ (by positivity))

/-- For `1 ≤ N`, `elementalCurvatureBound α N ≤ 1` whenever `0 ≤ α`. -/
theorem elementalCurvatureBound_le_one {α : ℝ} {N : ℕ} (hN : 1 ≤ N) (hα0 : 0 ≤ α) :
    elementalCurvatureBound α N ≤ 1 := by
  rw [elementalCurvatureBound_eq hN hα0]; have hS := one_le_sum_range_pow hN hα0
  linarith [pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hS (by linarith))) N]

/-- For `1 ≤ N`, `α ↦ elementalCurvatureBound α N` is antitone on `Set.Ici 0`. -/
theorem elementalCurvatureBound_antitoneOn {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn (fun α ↦ elementalCurvatureBound α N) (Set.Ici 0) := by
  intro α hα β hβ hαβ; change elementalCurvatureBound β N ≤ elementalCurvatureBound α N
  rw [elementalCurvatureBound_eq hN hα, elementalCurvatureBound_eq hN hβ]
  have hSα := one_le_sum_range_pow hN hα
  have hinv_le := one_div_le_one_div_of_le (by linarith : 0 < ∑ r ∈ Finset.range N, α ^ r)
    (Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ hα hαβ r)
  linarith [pow_le_pow_left₀ (sub_nonneg.mpr (div_le_one_of_le₀ hSα (by linarith)))
    (by linarith : 1 - 1 / ∑ r ∈ Finset.range N, α ^ r ≤ 1 - 1 / ∑ r ∈ Finset.range N, β ^ r) N]

/-- **General Elemental-Curvature Greedy Guarantee (Wang--Moran--Wang--Pan)**. -/
theorem IsGreedyFamilyRun.approx_of_elemental_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {N : ℕ} (hN : 1 ≤ N)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * N})
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ N}) {α : ℝ} (hα0 : 0 ≤ α)
    (helem : ∀ ⦃A : Finset E⦄ ⦃y₁ y₂ : E⦄, A ⊆ U → A.card < 2 * N → y₁ ∈ U → y₁ ∉ A →
      y₂ ∈ U → y₂ ∉ A → y₁ ≠ y₂ →
      marginalReturn f y₁ (insert y₂ A) ≤ α * marginalReturn f y₁ A) :
    elementalCurvatureBound α N * (f T - f ∅) ≤ f out - f ∅ := by
  let ℱ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ N}
  let ℱ₂ : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ 2 * N}
  have hℱsub : ℱ ⊆ ℱ₂ := fun _ hS ↦ ⟨hS.1, hS.2.trans (by omega)⟩
  have h0mem : ∅ ∈ ℱ := ⟨Finset.empty_subset U, by simp⟩; have hP : 0 ≤ f T - f ∅ :=
    sub_nonneg.mpr (hmono (hℱsub h0mem) (hℱsub hT) (Finset.empty_subset T))
  by_cases hNU : N ≤ U.card
  · obtain ⟨s, hcard_seq, hout_eq, hs_spec⟩ := greedy_card_run_props hN hrun hNU
    let δ : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
    let Sα : ℝ := ∑ r ∈ Finset.range N, α ^ r
    have hSα_ge1 : 1 ≤ Sα := one_le_sum_range_pow hN hα0; have hSα_pos : 0 < Sα := by linarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmr_pow : ∀ {D : Finset E} {x : E}, D ⊆ U → x ∈ U → x ∉ D →
        ∀ B : Finset E, B ⊆ U → Disjoint D B → x ∉ B → (D ∪ B).card < 2 * N →
        marginalReturn f x (D ∪ B) ≤ α ^ B.card * marginalReturn f x D := by
      intro D x hDU hxU hxD B; induction B using Finset.induction_on with
      | empty => intro _ _ _ _; simp
      | @insert y B' hyB' ih =>
        intro hBU hdisj hxins hcard; have hsubB' := Finset.subset_insert y B'
        have hDB' : (D ∪ B').card < 2 * N := (Finset.card_le_card
          (Finset.union_subset_union Finset.Subset.rfl hsubB')).trans_lt hcard
        have h1 := helem (Finset.union_subset hDU (hsubB'.trans hBU)) hDB' hxU
          (fun h ↦ (Finset.mem_union.mp h).elim hxD fun h' ↦ hxins (Finset.mem_insert_of_mem h'))
          (hBU (Finset.mem_insert_self y B'))
          (by simp [Finset.disjoint_right.mp hdisj (Finset.mem_insert_self y B'), hyB'])
          (fun h ↦ hxins (h ▸ Finset.mem_insert_self y B'))
        rw [Finset.union_insert, Finset.card_insert_of_notMem hyB', pow_succ', mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left (ih (hsubB'.trans hBU)
          (Finset.disjoint_of_subset_right hsubB' hdisj)
          (fun h ↦ hxins (Finset.mem_insert_of_mem h)) hDB') hα0)
    have hstep : ∀ i < N, ((N : ℝ) / Sα) / (N : ℝ) *
        ((f T - f ∅) - ∑ j ∈ Finset.range i, δ j) ≤ δ i := fun i hi ↦ by
      have hδi_nn : 0 ≤ δ i := sub_nonneg.mpr (hmono (hℱsub (hrun.seq_mem_family h0mem i))
        (hℱsub (hrun.seq_mem_family h0mem (i + 1))) (hrun.seq_mono (by omega)))
      have hunion_le : ∀ R : Finset E, R ⊆ T \ seq i →
          f (seq i ∪ R) - f (seq i) ≤ (∑ r ∈ Finset.range R.card, α ^ r) * δ i := by
        intro R; induction R using Finset.induction_on with
        | empty => intro _; simp
        | @insert x R' hxR' ih =>
          intro hRsub; have hR'sub := (Finset.subset_insert x R').trans hRsub
          have hxs := Finset.mem_sdiff.mp (hRsub (Finset.mem_insert_self x R'))
          have hR'card : R'.card < N := by
            have := (Finset.card_le_card (hRsub.trans Finset.sdiff_subset)).trans hT.2
            rw [Finset.card_insert_of_notMem hxR'] at this; omega
          have hpow := hmr_pow (hrun.seq_subset i) (hT.1 hxs.1) hxs.2 R'
            (hR'sub.trans Finset.sdiff_subset |>.trans hT.1)
            (Finset.disjoint_right.mpr fun z hz ↦ (Finset.mem_sdiff.mp (hR'sub hz)).2) hxR'
            ((Finset.card_union_le (seq i) R').trans_lt (by rw [hcard_seq i hi.le]; omega))
          have hmr_le : marginalReturn f x (seq i) ≤ δ i := by
            dsimp [δ]; rw [(hs_spec i hi).2.1, ← marginalReturn_def]
            exact (hs_spec i hi).2.2 x (mem_greedyCandidates_of_sdiff (hrun.seq_subset i)
              (by rw [hcard_seq i hi.le]; exact hi) hxs.1 hT.1 hxs.2)
          have h1 : f (seq i ∪ insert x R') - f (seq i ∪ R') ≤ α ^ R'.card * δ i := by
            rw [Finset.union_insert, ← marginalReturn_def]
            exact hpow.trans (mul_le_mul_of_nonneg_left hmr_le (pow_nonneg hα0 R'.card))
          rw [Finset.card_insert_of_notMem hxR', Finset.sum_range_succ, add_mul]
          linarith [ih hR'sub]
      have hT_le_union : f T ≤ f (seq i ∪ (T \ seq i)) := hmono (hℱsub hT)
        ⟨Finset.union_subset (hrun.seq_subset i) (Finset.sdiff_subset.trans hT.1),
          (Finset.card_union_le _ _).trans (by
            have := (Finset.card_le_card (Finset.sdiff_subset : T \ seq i ⊆ T)).trans hT.2
            rw [hcard_seq i hi.le]; omega)⟩
        fun z hz ↦ by by_cases hzs : z ∈ seq i <;> simp [hz, hzs]
      have hmul : (∑ r ∈ Finset.range (T \ seq i).card, α ^ r) * δ i ≤ Sα * δ i :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
          ((Finset.card_le_card Finset.sdiff_subset).trans hT.2))
          fun r _ _ ↦ pow_nonneg hα0 r) hδi_nn
      rw [show ((N : ℝ) / Sα) / (N : ℝ) = 1 / Sα by field_simp [hN_pos.ne'], one_div,
        inv_mul_eq_div, div_le_iff₀ hSα_pos]
      linarith [hmul, hT_le_union, hunion_le (T \ seq i) Finset.Subset.rfl,
        sum_step_gains_seq f hrun.1 i]
    have hgain := (greedy_approx_of_step_gain hN hP (α := (N : ℝ) / Sα)
      (div_le_self hN_pos.le hSα_ge1) hstep).1
    rwa [show ((N : ℝ) / Sα) / (N : ℝ) = 1 / Sα by field_simp [hN_pos.ne'],
      ← elementalCurvatureBound_eq hN hα0, sum_step_gains_seq f hrun.1 N, ← hout_eq] at hgain
  · exact approx_of_card_lt (hmono.mono fun _ h ↦ hℱsub h) hrun hT hNU
      (elementalCurvatureBound_le_one hN hα0)

/-- Specialization of `IsGreedyFamilyRun.approx_of_elemental_le` via `elementalCurvature f U`. -/
theorem elementalCurvature_approx {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {N : ℕ} (hN : 1 ≤ N) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} seq out)
    {T : Finset E} (hT : T ∈ {S : Finset E | S ⊆ U ∧ S.card ≤ N}) :
    elementalCurvatureBound (elementalCurvature f U) N * (f T - f ∅) ≤ f out - f ∅ :=
  IsGreedyFamilyRun.approx_of_elemental_le hN (hmono.mono fun _ h ↦ h.1) hrun hT
    (elementalCurvature_nonneg hmono) fun _ _ _ hAU _ hy1U hy1A hy2U hy2A hne ↦
      marginalReturn_insert_le_elementalCurvature_mul hmono hsub hAU hy1U hy1A hy2U hy2A hne

end ElementalCurvature

/-! ### 5. Concrete sharpness and curvature witnesses -/

section Witnesses

/-- Concrete `Fin 4` polymatroid rank witness (`p = 2`): `restrictedCurvature f 2 = 1 / 2` does
not suffice in `totalCurvatureBound`, as greedy returns `{0, 1}` with `152 < (7/8) * 200`. -/
theorem exists_polymatroid_restrictedCurvature_not_approx :
    ∃ f : Finset (Fin 4) → ℝ, IsPolymatroidFn f ∧ restrictedCurvature f 2 = 1 / 2 ∧
      greedyFamilyOut f Finset.univ {S : Finset (Fin 4) | S ⊆ Finset.univ ∧ S.card ≤ 2} =
        ({0, 1} : Finset (Fin 4)) ∧
      f ({0, 1} : Finset (Fin 4)) <
        totalCurvatureBound (restrictedCurvature f 2) 2 * f ({2, 3} : Finset (Fin 4)) := by
  let fN : Finset (Fin 4) → ℕ := fun S ↦
    if S.card = 0 then 0 else if S.card = 1 then (if S = {0} then 101 else 100)
    else if S.card = 2 then (if S = {0, 1} then 152 else if S = {2, 3} then 200 else 151)
    else 201
  let f : Finset (Fin 4) → ℝ := fun S ↦ (fN S : ℝ); have h0N : fN ∅ = 0 := by decide
  have hins0 : ∀ a : Fin 4, insert a (∅ : Finset (Fin 4)) = {a} := fun _ ↦ by simp
  have hfN_bd : ∀ S : Finset (Fin 4), (S.card = 1 → 100 ≤ fN S ∧ fN S ≤ 101) ∧
      (S.card = 2 → 151 ≤ fN S ∧ fN S ≤ 200) ∧ (3 ≤ S.card → fN S = 201) :=
    fun _ ↦ by dsimp [fN]; split_ifs <;> omega
  have hfN_sing : ∀ e : Fin 4, fN {e} = if e = 0 then 101 else 100 := by decide
  have hcard4 : Fintype.card (Fin 4) = 4 := by decide
  have hfN_mono : Monotone fN := fun A B hAB ↦ by
    rcases eq_or_ne A B with rfl | hne; · exact le_rfl
    have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩)
    rcases Nat.eq_zero_or_pos A.card with hA0 | _
    · rw [Finset.card_eq_zero.mp hA0, h0N]; exact Nat.zero_le _
    · by_cases hB3 : 3 ≤ B.card
      · rw [(hfN_bd B).2.2 hB3]
        by_cases hA1 : A.card = 1; · have := ((hfN_bd A).1 hA1).2; omega
        by_cases hA2 : A.card = 2; · have := ((hfN_bd A).2.1 hA2).2; omega
        rw [(hfN_bd A).2.2 (by omega)]
      · have := ((hfN_bd A).1 (by omega)).2; have := ((hfN_bd B).2.1 (by omega)).1; omega
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [isSubmodular_iff_marginalReturn_antitone]; intro S T hST e heT
    have := (Finset.card_le_univ (insert e T)).trans_eq hcard4
    have hcT := Finset.card_insert_of_notMem heT
    have hleN : fN (insert e T) + fN S ≤ fN (insert e S) + fN T := by
      rcases eq_or_ne S T with rfl | hne; · exact le_rfl
      have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hST, hne⟩)
      have hcS := Finset.card_insert_of_notMem (fun h ↦ heT (hST h))
      by_cases hT3 : T.card = 3
      · have := (hfN_bd T).2.2 (by omega); have := (hfN_bd (insert e T)).2.2 (by omega)
        have := hfN_mono (Finset.subset_insert e S); omega
      · by_cases hT2 : T.card = 2
        · have := (hfN_bd (insert e T)).2.2 (by omega); have := ((hfN_bd T).2.1 hT2).1
          rcases Nat.eq_zero_or_pos S.card with hS0 | _
          · rw [Finset.card_eq_zero.mp hS0, h0N, hins0 e]
            have := ((hfN_bd {e}).1 (Finset.card_singleton e)).1; omega
          · have := ((hfN_bd S).1 (by omega)).2
            have := ((hfN_bd (insert e S)).2.1 (by omega)).1; omega
        · have := ((hfN_bd T).1 (by omega)).1
          rw [Finset.card_eq_zero.mp (by omega : S.card = 0), h0N, hins0 e, hfN_sing e]
          by_cases he0 : e = 0
          · subst he0; have hnot23 : insert (0 : Fin 4) T ≠ {2, 3} :=
              fun h ↦ absurd (h ▸ Finset.mem_insert_self 0 T) (by decide)
            have hins : fN (insert (0 : Fin 4) T) ≤ 152 := by dsimp [fN]; split_ifs <;> omega
            simp only [↓reduceIte]; omega
          · have := ((hfN_bd (insert e T)).2.1 (by omega)).2; simp only [he0, ↓reduceIte]; omega
    rw [marginalReturn_def, marginalReturn_def]; dsimp [f]
    linarith [show (fN (insert e T) : ℝ) + fN S ≤ fN (insert e S) + fN T by exact_mod_cast hleN]
  have hf : IsPolymatroidFn f := isPolymatroidFn_iff.mpr
    ⟨by simp [f, h0N], fun A B hAB ↦ Nat.cast_le.mpr (hfN_mono hAB), hf_sub⟩
  have hκ : restrictedCurvature f 2 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [restrictedCurvature_def]
      have hne : (((Finset.univ : Finset (Finset (Fin 4))) ×ˢ
          (Finset.univ : Finset (Fin 4))).filter
          (fun p ↦ p.1.card < 2 ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})).Nonempty :=
        ⟨(∅, 0), Finset.mem_filter.mpr ⟨by simp, by decide, by simp, by simp [f, fN]⟩⟩
      simp only [hne, ↓reduceDIte, sub_le_iff_le_add]
      linarith [Finset.le_inf' (a := (1 / 2 : ℝ)) hne
        (fun p ↦ marginalReturn f p.2 p.1 / f {p.2}) fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨_, hcard, hnot, hpos⟩
          have h2le : fN {p.2} + 2 * fN p.1 ≤ 2 * fN (insert p.2 p.1) := by
            rcases Nat.eq_zero_or_pos p.1.card with hp0 | _
            · rw [Finset.card_eq_zero.mp hp0, h0N, hins0 p.2]
              have := ((hfN_bd {p.2}).1 (Finset.card_singleton p.2)).1; omega
            · have hp1 : p.1.card = 1 := by omega
              have := ((hfN_bd (insert p.2 p.1)).2.1
                (by rw [Finset.card_insert_of_notMem hnot, hp1])).1
              by_cases hp2 : p.2 = 0
              · have hp1_ne : p.1 ≠ {0} := fun heq ↦ hnot (by simp [heq, hp2])
                have : fN p.1 = 100 := by dsimp [fN]; simp only [hp1, hp1_ne, ↓reduceIte]; rfl
                have := ((hfN_bd {p.2}).1 (Finset.card_singleton p.2)).2; omega
              · have hfe := hfN_sing p.2; simp only [hp2, ↓reduceIte] at hfe
                have := ((hfN_bd p.1).1 hp1).2; omega
          rw [marginalReturn_def, le_div_iff₀ hpos]; dsimp [f]
          linarith [show (fN {p.2} : ℝ) + 2 * fN p.1 ≤ 2 * fN (insert p.2 p.1) by
            exact_mod_cast h2le]]
    · have hmr := one_sub_restrictedCurvature_mul_le_marginalReturn hf (k := 2)
        (A := ({0} : Finset (Fin 4))) (by decide) (e := (2 : Fin 4)) (by decide)
      rw [marginalReturn_def] at hmr; dsimp [f] at hmr
      simp only [show fN (insert (2 : Fin 4) {0}) = 151 by decide,
        show fN ({2} : Finset (Fin 4)) = 100 by decide,
        show fN ({0} : Finset (Fin 4)) = 101 by decide] at hmr; norm_num at hmr; linarith
  let ℱ : Set (Finset (Fin 4)) := {S : Finset (Fin 4) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  have hf_sing : ∀ e : Fin 4, f {e} = if e = 0 then 101 else 100 :=
    fun e ↦ by dsimp [f]; rw [hfN_sing e]; split_ifs <;> norm_num
  have hseq1 : greedyFamilySeq f Finset.univ ℱ 1 = ({0} : Finset (Fin 4)) := by
    have hc0 : (0 : Fin 4) ∈ greedyCandidates Finset.univ ℱ ∅ :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ _, by decide, Finset.subset_univ _, by decide⟩
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ ⟨0, hc0⟩
    have hle := hm_max 0 hc0
    simp only [marginalReturn_empty_of_map_empty hf.map_empty, hf_sing] at hle
    rw [greedyFamilySeq_succ, greedyFamilySeq_zero, hm_eq,
      show m = 0 from by fin_cases m <;> first | rfl | (norm_num at hle)]; rfl
  have hseq2 : greedyFamilySeq f Finset.univ ℱ 2 = ({0, 1} : Finset (Fin 4)) := by
    have hc1 : (1 : Fin 4) ∈ greedyCandidates Finset.univ ℱ ({0} : Finset (Fin 4)) :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ _, by decide, Finset.subset_univ _, by decide⟩
    obtain ⟨m, hm, hm_eq, hm_max⟩ :=
      exists_mem_greedyFamilyStep f Finset.univ ℱ (S := ({0} : Finset (Fin 4))) ⟨1, hc1⟩
    have hm0 : m ≠ 0 := fun h ↦
      (mem_greedyCandidates_iff.mp hm).2.1 (h ▸ Finset.mem_singleton_self (0 : Fin 4))
    have hle := hm_max 1 hc1; rw [marginalReturn_def, marginalReturn_def] at hle
    have hm1 : m = 1 := by
      by_contra hm1; dsimp [f] at hle
      have h151 : fN (insert m ({0} : Finset (Fin 4))) = 151 := by
        fin_cases m <;> first | exact absurd rfl hm0 | exact absurd rfl hm1 | decide
      rw [show fN (insert (1 : Fin 4) {0}) = 152 by decide, h151] at hle; norm_num at hle
    rw [greedyFamilySeq_succ, hseq1, hm_eq, hm1]; decide
  have hout : greedyFamilyOut f Finset.univ ℱ = ({0, 1} : Finset (Fin 4)) := by
    have hemp : greedyCandidates Finset.univ ℱ ({0, 1} : Finset (Fin 4)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ℓ hℓ ↦ by
        have := (mem_greedyCandidates_iff.mp hℓ).2.2.2
        rw [Finset.card_insert_of_notMem (mem_greedyCandidates_iff.mp hℓ).2.1,
          show ({0, 1} : Finset (Fin 4)).card = 2 by decide] at this; omega
    rw [greedyFamilyOut_def, show (Finset.univ : Finset (Fin 4)).card = 4 by decide,
      greedyFamilySeq_succ, greedyFamilySeq_succ, hseq2,
      greedyFamilyStep_of_candidates_empty f Finset.univ ℱ hemp,
      greedyFamilyStep_of_candidates_empty f Finset.univ ℱ hemp]
  refine ⟨f, hf, hκ, hout, ?_⟩; dsimp [f]
  rw [show fN ({0, 1} : Finset (Fin 4)) = 152 by decide,
    show fN ({2, 3} : Finset (Fin 4)) = 200 by decide, hκ, totalCurvatureBound_def]; norm_num

/-- Concrete `Fin 2` polymatroid rank witness with `totalCurvatureOn = 1 / 2` and
`elementalCurvature = 1 / 2`. -/
theorem exists_polymatroid_elementalCurvature_eq_half :
    ∃ f : Finset (Fin 2) → ℝ, IsPolymatroidFn f ∧
      totalCurvatureOn f Finset.univ = 1 / 2 ∧ elementalCurvature f Finset.univ = 1 / 2 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S.card = 0 then 0 else if S.card = 1 then 1 else 3 / 2
  have hcard2 : Fintype.card (Fin 2) = 2 := by decide
  have hfa : ∀ S : Finset (Fin 2), S.card = 1 → f S = 1 :=
    fun S hS ↦ by dsimp [f]; rw [hS]; norm_num
  have hfb : ∀ S : Finset (Fin 2), S.card = 2 → f S = 3 / 2 :=
    fun S hS ↦ by dsimp [f]; rw [hS]; norm_num
  have hf : IsPolymatroidFn f := by
    rw [isPolymatroidFn_iff]; refine ⟨by simp [f], fun A B hAB ↦ ?_, ?_⟩
    · have := Finset.card_le_card hAB; dsimp [f]; split_ifs <;> first | linarith | omega
    · rw [isSubmodular_iff_marginalReturn_antitone]; intro S T hST e heT
      have := (Finset.card_le_univ (insert e T)).trans_eq hcard2
      have := Finset.card_le_card hST; rw [marginalReturn_def, marginalReturn_def]; dsimp [f]
      rw [Finset.card_insert_of_notMem (fun h ↦ heT (hST h)), Finset.card_insert_of_notMem heT]
      split_ifs <;> first | linarith | omega
  have htot : totalCurvatureOn f Finset.univ = 1 / 2 := by
    rw [totalCurvatureOn_univ]; refine le_antisymm ?_ ?_
    · rw [totalCurvature_def]
      have hne : (Finset.univ.filter (fun e : Fin 2 ↦ 0 < f {e})).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp [f]⟩⟩
      simp only [hne, ↓reduceDIte, sub_le_iff_le_add]
      linarith [Finset.le_inf' (a := (1 / 2 : ℝ)) hne
        (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e}) fun e _ ↦ by
          have hcomp : (Finset.univ \ {e}).card = 1 := by fin_cases e <;> decide
          rw [marginalReturn_def, insert_sdiff_singleton_eq (Finset.mem_univ e),
            hfb _ hcard2, hfa _ hcomp, hfa _ (Finset.card_singleton e)]; norm_num]
    · have hmr := one_sub_totalCurvature_mul_le_marginalReturn hf (A := ({1} : Finset (Fin 2)))
        (e := (0 : Fin 2)) (by decide)
      rw [marginalReturn_def, hfa _ (by decide), hfb _ (by decide), hfa _ (by decide)] at hmr
      linarith
  have helem : elementalCurvature f Finset.univ = 1 / 2 := by
    have hpt : ((∅ : Finset (Fin 2)), (0 : Fin 2), (1 : Fin 2)) ∈
        activeElementalTriples f Finset.univ :=
      mem_activeElementalTriples_iff.mpr ⟨Finset.empty_subset _, Finset.mem_univ _, by simp,
        Finset.mem_univ _, by simp, by decide,
        by rw [marginalReturn_empty_of_map_empty hf.map_empty, hfa _ (by decide)]; norm_num⟩
    have hne : (activeElementalTriples f Finset.univ).Nonempty := ⟨_, hpt⟩
    have hci : ∀ a : Fin 2, (insert a (∅ : Finset (Fin 2))).card = 1 := fun a ↦ by simp
    refine le_antisymm ?_ ?_
    · simp only [elementalCurvature_eq_active, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro p hp; rcases mem_activeElementalTriples_iff.mp hp with ⟨_, _, hy1S, _, hy2S, hne12, _⟩
      have hle2 := (Finset.card_le_univ (insert p.2.1 (insert p.2.2 p.1))).trans_eq hcard2
      rw [Finset.card_insert_of_notMem (by simp [hy1S, hne12]),
        Finset.card_insert_of_notMem hy2S] at hle2
      have hc2 : (insert p.2.1 (insert p.2.2 (∅ : Finset (Fin 2)))).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12]), hci]
      rw [Finset.card_eq_zero.mp (by omega : p.1.card = 0), marginalReturn_def,
        marginalReturn_def, hfb _ hc2, hfa _ (hci p.2.2), hfa _ (hci p.2.1), hf.map_empty]
      norm_num
    · have hle := Finset.le_sup' (fun p ↦
        marginalReturn f p.2.1 (insert p.2.2 p.1) / marginalReturn f p.2.1 p.1) hpt
      simp only [elementalCurvature_eq_active, hne, ↓reduceDIte]
      rw [marginalReturn_def, marginalReturn_empty_of_map_empty hf.map_empty,
        hfb _ (by decide), hfa _ (by decide), hfa _ (by decide)] at hle; linarith
  exact ⟨f, hf, htot, helem⟩

end Witnesses

end Optimization
