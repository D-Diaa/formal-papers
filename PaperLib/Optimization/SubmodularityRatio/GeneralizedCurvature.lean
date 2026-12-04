module

public import PaperLib.Optimization.SubmodularityRatio.Constrained

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-Function Curvature and Approximate-Submodularity Ratios

Total curvature and approximate-submodularity ratios of real-valued set functions
`f : Finset E → ℝ` over a finite ground domain `D : Finset E`, proved under standard Lean axioms:

1. **Submodular curvature (`Optimization.submodularCurvature`)**: total curvature
   $c_g(D) \in [0, 1]$ of a monotone submodular set function over `D`, its fundamental
   marginal-return lower bound `(1 - c_g(D)) * (g {e} - g ∅) ≤ g (insert e S) - g S`,
   subset/union curvature bounds, and finite-sum upper bound `submodularCurvature_sum_le`.
2. **Approximate-submodularity ratios and finite-sum bounds**: inverse generalized curvature
   (`Optimization.invGenCurvature`), superadditivity ratio (`Optimization.superadditivityRatio`),
   and bipartite subadditivity ratio (`Optimization.bipartiteSubadditivityRatio`), their `[0, 1]`
   range bounds, multiplicative laws, finite-sum bounds (`invGenCurvature_sum_le`,
   `le_superadditivityRatio_sum`, `le_bipartiteSubadditivityRatio_sum`,
   `le_submodularityRatio_sum`), and a fractional `Fin 2` benchmark witness.

## Main declarations

* `Optimization.activeCurvatureElems`, `Optimization.submodularCurvature`,
  `Optimization.one_sub_submodularCurvature_mul_le`, `Optimization.submodularCurvature_sum_le`.
* `Optimization.activeInvCurvatureTriples`, `Optimization.invGenCurvature`,
  `Optimization.one_sub_invGenCurvature_mul_sdiff_le`, `Optimization.invGenCurvature_sum_le`.
* `Optimization.activeSuperadditivitySets`, `Optimization.superadditivityRatio`,
  `Optimization.superadditivityRatio_mul_sum_le`, `Optimization.le_superadditivityRatio_sum`.
* `Optimization.activeBipartitePairs`, `Optimization.bipartiteSubadditivityRatio`,
  `Optimization.bipartiteSubadditivityRatio_mul_le`,
  `Optimization.le_bipartiteSubadditivityRatio_sum`, `Optimization.le_submodularityRatio_sum`,
  `Optimization.exists_fractional_curvature_and_ratios_fin_two`.
-/

public section

namespace Optimization

/-! ### Submodular curvature of monotone submodular set functions -/

section SubmodularCurvature
variable {E : Type*} [DecidableEq E]

/-- Elements `e ∈ D` with nonzero singleton marginal return `marginalReturn g e ∅ ≠ 0`. -/
noncomputable def activeCurvatureElems (g : Finset E → ℝ) (D : Finset E) : Finset E :=
  {e ∈ D | marginalReturn g e ∅ ≠ 0}

theorem activeCurvatureElems_def (g : Finset E → ℝ) (D : Finset E) :
    activeCurvatureElems g D = {e ∈ D | marginalReturn g e ∅ ≠ 0} := by rfl

@[simp, grind =]
theorem mem_activeCurvatureElems_iff {g : Finset E → ℝ} {D : Finset E} {e : E} :
    e ∈ activeCurvatureElems g D ↔ e ∈ D ∧ marginalReturn g e ∅ ≠ 0 := by
  simp [activeCurvatureElems]

/-- Total curvature $c_g(D)$ of a set function `g : Finset E → ℝ` over a finite domain `D`,
defined as `1 - min_{e ∈ D, g {e} - g ∅ ≠ 0} (g D - g (D \ {e})) / (g {e} - g ∅)`, and `0`
when no active element exists. -/
noncomputable def submodularCurvature (g : Finset E → ℝ) (D : Finset E) : ℝ :=
  if h : (activeCurvatureElems g D).Nonempty then
    1 - (activeCurvatureElems g D).inf' h (fun e ↦ (g D - g (D \ {e})) / marginalReturn g e ∅)
  else 0

theorem submodularCurvature_def (g : Finset E → ℝ) (D : Finset E) :
    submodularCurvature g D =
      if h : (activeCurvatureElems g D).Nonempty then
        1 - (activeCurvatureElems g D).inf' h (fun e ↦ (g D - g (D \ {e})) / marginalReturn g e ∅)
      else 0 := by rfl

/-- When no element of `D` has nonzero marginal return over `∅`, `submodularCurvature g D = 0`. -/
theorem submodularCurvature_of_active_empty {g : Finset E → ℝ} {D : Finset E}
    (h : activeCurvatureElems g D = ∅) : submodularCurvature g D = 0 := by
  simp [submodularCurvature, h]

/-- When `g ∅ = 0` and every `e ∈ D` satisfies `g {e} ≠ 0`, `submodularCurvature g D` matches
`1 - min_{e ∈ D} (g D - g (D \ {e})) / g {e}`. -/
theorem submodularCurvature_eq_of_map_empty {g : Finset E → ℝ} {D : Finset E} (h0 : g ∅ = 0)
    (hD : D.Nonempty) (hpos : ∀ e ∈ D, g {e} ≠ 0) :
    submodularCurvature g D = 1 - D.inf' hD (fun e ↦ (g D - g (D \ {e})) / g {e}) := by
  have hact : activeCurvatureElems g D = D := by
    ext e
    simp only [mem_activeCurvatureElems_iff, marginalReturn_empty_of_map_empty h0,
      and_iff_left_iff_imp]
    exact hpos e
  obtain ⟨e₀, he₀⟩ := hD
  have hne : (activeCurvatureElems g D).Nonempty := ⟨e₀, hact.symm ▸ he₀⟩
  rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte]
  congr 1
  exact Finset.inf'_congr hne hact fun e _ ↦ by rw [marginalReturn_empty_of_map_empty h0]

/-- If `g` is monotone and some `e ∈ activeCurvatureElems g D` satisfies `g D = g (D \ {e})`,
then `submodularCurvature g D = 1`. -/
theorem submodularCurvature_eq_one_of_mem_active {g : Finset E → ℝ} {D : Finset E} {e : E}
    (hg_mono : Monotone g) (he : e ∈ activeCurvatureElems g D) (heq : g D = g (D \ {e})) :
    submodularCurvature g D = 1 := by
  have hne : (activeCurvatureElems g D).Nonempty := ⟨e, he⟩
  rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte]
  have hinf_nonneg : 0 ≤ (activeCurvatureElems g D).inf' hne
      (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅) := by
    rw [Finset.le_inf'_iff]; intro x hx
    have hx_pos : 0 < marginalReturn g x ∅ := lt_of_le_of_ne (hg_mono.marginalReturn_nonneg x ∅)
      (Ne.symm (mem_activeCurvatureElems_iff.mp hx).2)
    exact div_nonneg (sub_nonneg.mpr (hg_mono Finset.sdiff_subset)) hx_pos.le
  have hinf_le : (activeCurvatureElems g D).inf' hne
      (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅) ≤ 0 := by
    refine (Finset.inf'_le (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅) he).trans_eq ?_
    simp [heq]
  linarith

/-- If `g` is monotone, every `x ∈ D` has `marginalReturn g x ∅ ≠ 0`, and some `e ∈ D` satisfies
`g D = g (D \ {e})`, then `submodularCurvature g D = 1`. -/
theorem submodularCurvature_eq_one_of_exists {g : Finset E → ℝ} {D : Finset E} {e : E}
    (hg_mono : Monotone g) (hpos : ∀ x ∈ D, marginalReturn g x ∅ ≠ 0) (heD : e ∈ D)
    (heq : g D = g (D \ {e})) : submodularCurvature g D = 1 :=
  submodularCurvature_eq_one_of_mem_active hg_mono
    (mem_activeCurvatureElems_iff.mpr ⟨heD, hpos e heD⟩) heq

/-- Total curvature of a monotone submodular set function is nonnegative. -/
theorem submodularCurvature_nonneg {g : Finset E → ℝ} (hg_mono : Monotone g)
    (hg_sub : TauCeti.IsSubmodular g) (D : Finset E) : 0 ≤ submodularCurvature g D := by
  by_cases hne : (activeCurvatureElems g D).Nonempty
  · rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte, sub_nonneg]
    obtain ⟨e, he⟩ := hne
    rcases mem_activeCurvatureElems_iff.mp he with ⟨heD, he0⟩
    have he_pos : 0 < marginalReturn g e ∅ :=
      lt_of_le_of_ne (hg_mono.marginalReturn_nonneg e ∅) (Ne.symm he0)
    have hsub : g D - g (D \ {e}) ≤ marginalReturn g e ∅ := by
      have hmr := hg_sub.marginalReturn_le_of_subset (Finset.empty_subset (D \ {e}))
        (by simp : e ∉ D \ {e})
      rwa [marginalReturn_def, Finset.insert_sdiff_self_of_mem heD] at hmr
    exact (Finset.inf'_le (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅) he).trans
      ((div_le_one he_pos).mpr hsub)
  · simp [submodularCurvature_def, hne]

/-- Total curvature of a monotone set function is at most `1`. -/
theorem submodularCurvature_le_one {g : Finset E → ℝ} (hg_mono : Monotone g) (D : Finset E) :
    submodularCurvature g D ≤ 1 := by
  by_cases hne : (activeCurvatureElems g D).Nonempty
  · rw [submodularCurvature_def]
    simp only [hne, ↓reduceDIte, sub_le_self_iff, Finset.le_inf'_iff]; intro e he
    have he_pos : 0 < marginalReturn g e ∅ := lt_of_le_of_ne (hg_mono.marginalReturn_nonneg e ∅)
      (Ne.symm (mem_activeCurvatureElems_iff.mp he).2)
    exact div_nonneg (sub_nonneg.mpr (hg_mono Finset.sdiff_subset)) he_pos.le
  · simp [submodularCurvature_def, hne]

/-- Fundamental marginal-return inequality at `D`: for any monotone `g` and `e ∈ D`,
`(1 - submodularCurvature g D) * marginalReturn g e ∅ ≤ g D - g (D \ {e})`. -/
theorem one_sub_submodularCurvature_mul_le {g : Finset E → ℝ} (hg_mono : Monotone g)
    {D : Finset E} {e : E} (heD : e ∈ D) :
    (1 - submodularCurvature g D) * marginalReturn g e ∅ ≤ g D - g (D \ {e}) := by
  by_cases he0 : marginalReturn g e ∅ = 0
  · rw [he0, mul_zero]; exact sub_nonneg.mpr (hg_mono Finset.sdiff_subset)
  · have he_act : e ∈ activeCurvatureElems g D := mem_activeCurvatureElems_iff.mpr ⟨heD, he0⟩
    have hne : (activeCurvatureElems g D).Nonempty := ⟨e, he_act⟩
    have he_pos : 0 < marginalReturn g e ∅ :=
      lt_of_le_of_ne (hg_mono.marginalReturn_nonneg e ∅) (Ne.symm he0)
    refine (le_div_iff₀ he_pos).mp ?_
    rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte]
    linarith [Finset.inf'_le (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅) he_act]

/-- Fundamental marginal-return lower bound over subsets `S ⊆ D`: for any monotone submodular `g`,
`S ⊆ D`, and `e ∈ D \ S`,
`(1 - submodularCurvature g D) * marginalReturn g e ∅ ≤ marginalReturn g e S`. -/
theorem one_sub_submodularCurvature_mul_le_marginalReturn {g : Finset E → ℝ}
    (hg_mono : Monotone g) (hg_sub : TauCeti.IsSubmodular g) {D S : Finset E} (hSD : S ⊆ D)
    {e : E} (he : e ∈ D \ S) :
    (1 - submodularCurvature g D) * marginalReturn g e ∅ ≤ marginalReturn g e S := by
  rw [Finset.mem_sdiff] at he
  have hS_sdiff : S ⊆ D \ {e} :=
    Finset.subset_sdiff.mpr ⟨hSD, Finset.disjoint_singleton_right.mpr he.2⟩
  have hmr : g D - g (D \ {e}) ≤ marginalReturn g e S := by
    have h1 := hg_sub.marginalReturn_le_of_subset hS_sdiff (by simp : e ∉ D \ {e})
    rwa [marginalReturn_def, Finset.insert_sdiff_self_of_mem he.1] at h1
  exact (one_sub_submodularCurvature_mul_le hg_mono he.1).trans hmr

/-- Disjoint union lower bound via `submodularCurvature`: for any monotone submodular `g` and
disjoint `S, R ⊆ D`,
`(1 - submodularCurvature g D) * ∑ e ∈ R, marginalReturn g e ∅ ≤ g (S ∪ R) - g S`. -/
theorem one_sub_submodularCurvature_mul_sum_le {g : Finset E → ℝ} (hg_mono : Monotone g)
    (hg_sub : TauCeti.IsSubmodular g) {D S R : Finset E} (hSD : S ⊆ D) (hRD : R ⊆ D)
    (hSR : Disjoint S R) :
    (1 - submodularCurvature g D) * (∑ e ∈ R, marginalReturn g e ∅) ≤ g (S ∪ R) - g S := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert e R' heR ih =>
    rw [Finset.disjoint_insert_right] at hSR
    rw [Finset.insert_subset_iff] at hRD
    have ih' := ih hRD.2 hSR.2
    have he_notMem : e ∉ S ∪ R' := by simp [hSR.1, heR]
    have hstep := one_sub_submodularCurvature_mul_le_marginalReturn hg_mono hg_sub
      (Finset.union_subset hSD hRD.2) (Finset.mem_sdiff.mpr ⟨hRD.1, he_notMem⟩)
    rw [marginalReturn_def g e (S ∪ R')] at hstep
    rw [Finset.sum_insert heR, mul_add, Finset.union_insert]
    linarith

/-- Union-intersection curvature inequality: for any monotone submodular `g` and `S, T ⊆ D`,
`(1 - submodularCurvature g D) * (g T - g (S ∩ T)) ≤ g (S ∪ T) - g S`. -/
theorem one_sub_submodularCurvature_mul_sub_le {g : Finset E → ℝ} (hg_mono : Monotone g)
    (hg_sub : TauCeti.IsSubmodular g) {D S T : Finset E} (hSD : S ⊆ D) (hTD : T ⊆ D) :
    (1 - submodularCurvature g D) * (g T - g (S ∩ T)) ≤ g (S ∪ T) - g S := by
  have hc1 : 0 ≤ 1 - submodularCurvature g D :=
    sub_nonneg.mpr (submodularCurvature_le_one hg_mono D)
  have hsub_sum : g T - g (S ∩ T) ≤ ∑ e ∈ T \ S, marginalReturn g e ∅ := by
    have hdisj : Disjoint (S ∩ T) (T \ S) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have h1 := (hg_sub.isSubmodularOver Set.univ).sub_le_sum_marginalReturn isLowerSet_univ
      hdisj (Set.mem_univ _)
    have hunionT : (S ∩ T) ∪ (T \ S) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hunionT] at h1
    refine h1.trans (Finset.sum_le_sum fun e he ↦ ?_)
    exact hg_sub.marginalReturn_le_of_subset (Finset.empty_subset (S ∩ T))
      fun hm ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hm).1
  have hcurv := one_sub_submodularCurvature_mul_sum_le hg_mono hg_sub hSD
    (Finset.sdiff_subset.trans hTD) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_self_eq_union] at hcurv
  exact (mul_le_mul_of_nonneg_left hsub_sum hc1).trans hcurv

/-- Disjoint-set curvature inequality: for any monotone submodular `g` and disjoint `S, T ⊆ D`,
`(1 - submodularCurvature g D) * (g T - g ∅) ≤ g (S ∪ T) - g S`. -/
theorem one_sub_submodularCurvature_mul_le_union {g : Finset E → ℝ} (hg_mono : Monotone g)
    (hg_sub : TauCeti.IsSubmodular g) {D S T : Finset E} (hSD : S ⊆ D) (hTD : T ⊆ D)
    (hST : Disjoint S T) :
    (1 - submodularCurvature g D) * (g T - g ∅) ≤ g (S ∪ T) - g S := by
  have h := one_sub_submodularCurvature_mul_sub_le hg_mono hg_sub hSD hTD
  rwa [Finset.disjoint_iff_inter_eq_empty.mp hST] at h

/-- Submodular curvature of a finite sum of monotone submodular functions is at most the maximum
of their individual curvatures. -/
theorem submodularCurvature_sum_le {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (g : ι → Finset E → ℝ) (hg_mono : ∀ p ∈ P, Monotone (g p))
    (hg_sub : ∀ p ∈ P, TauCeti.IsSubmodular (g p)) (D : Finset E) :
    submodularCurvature (fun S ↦ ∑ p ∈ P, g p S) D ≤
      P.sup' hP (fun p ↦ submodularCurvature (g p) D) := by
  set G : Finset E → ℝ := fun S ↦ ∑ p ∈ P, g p S
  set cMax := P.sup' hP (fun p ↦ submodularCurvature (g p) D)
  by_cases hne : (activeCurvatureElems G D).Nonempty
  · rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte]
    suffices h : 1 - cMax ≤ (activeCurvatureElems G D).inf' hne
        (fun e ↦ (G D - G (D \ {e})) / marginalReturn G e ∅) by linarith
    rw [Finset.le_inf'_iff]; intro e he
    rcases mem_activeCurvatureElems_iff.mp he with ⟨heD, he0⟩
    have hG_mono : Monotone G := fun A B hAB ↦ Finset.sum_le_sum fun p hp ↦ hg_mono p hp hAB
    have he_pos : 0 < marginalReturn G e ∅ :=
      lt_of_le_of_ne (hG_mono.marginalReturn_nonneg e ∅) (Ne.symm he0)
    rw [le_div_iff₀ he_pos]
    have hmr_sum : marginalReturn G e ∅ = ∑ p ∈ P, marginalReturn (g p) e ∅ := by
      simp [G, marginalReturn_def, Finset.sum_sub_distrib]
    have hdiff_sum : G D - G (D \ {e}) = ∑ p ∈ P, (g p D - g p (D \ {e})) := by
      simp [G, Finset.sum_sub_distrib]
    rw [hmr_sum, hdiff_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hc_le : 1 - cMax ≤ 1 - submodularCurvature (g p) D :=
      sub_le_sub_left (Finset.le_sup' (fun q ↦ submodularCurvature (g q) D) hp) 1
    exact (mul_le_mul_of_nonneg_right hc_le ((hg_mono p hp).marginalReturn_nonneg e ∅)).trans
      (one_sub_submodularCurvature_mul_le (hg_mono p hp) heD)
  · rw [submodularCurvature_def]; simp only [hne, ↓reduceDIte]
    obtain ⟨p₀, hp₀⟩ := hP
    exact (submodularCurvature_nonneg (hg_mono p₀ hp₀) (hg_sub p₀ hp₀) D).trans
      (Finset.le_sup' (fun q ↦ submodularCurvature (g q) D) hp₀)

end SubmodularCurvature

/-! ### Inverse generalized curvature -/

section InvGenCurvature
variable {E : Type*} [DecidableEq E]

/-- Active triples `(S, V, i)` for inverse generalized curvature of `f` over `D`: `S, V ⊆ D`,
`i ∈ S \ V`, and nonzero denominator `f (S ∪ V) - f ((S \ {i}) ∪ V) ≠ 0`. -/
noncomputable def activeInvCurvatureTriples (f : Finset E → ℝ) (D : Finset E) :
    Finset (Finset E × Finset E × E) :=
  (D.powerset ×ˢ D.powerset ×ˢ D).filter fun p ↦
    p.2.2 ∈ p.1 \ p.2.1 ∧ f (p.1 ∪ p.2.1) - f ((p.1 \ {p.2.2}) ∪ p.2.1) ≠ 0

theorem activeInvCurvatureTriples_def (f : Finset E → ℝ) (D : Finset E) :
    activeInvCurvatureTriples f D =
      (D.powerset ×ˢ D.powerset ×ˢ D).filter fun p ↦
        p.2.2 ∈ p.1 \ p.2.1 ∧ f (p.1 ∪ p.2.1) - f ((p.1 \ {p.2.2}) ∪ p.2.1) ≠ 0 := by rfl

@[simp, grind =]
theorem mem_activeInvCurvatureTriples_iff {f : Finset E → ℝ} {D : Finset E}
    {p : Finset E × Finset E × E} :
    p ∈ activeInvCurvatureTriples f D ↔
      p.1 ⊆ D ∧ p.2.1 ⊆ D ∧ p.2.2 ∈ p.1 \ p.2.1 ∧
        f (p.1 ∪ p.2.1) - f ((p.1 \ {p.2.2}) ∪ p.2.1) ≠ 0 := by
  simp only [activeInvCurvatureTriples, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1, h.1 (Finset.sdiff_subset h.2.2.1)⟩,
    h.2.2⟩⟩

private noncomputable def invCurvTerm (f : Finset E → ℝ) (t : Finset E × Finset E × E) : ℝ :=
  1 - (f t.1 - f (t.1 \ {t.2.2})) / (f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1))

/-- Inverse generalized curvature $\check{\alpha}(f, D)$ of a set function `f : Finset E → ℝ` over
`D`: the smallest scalar `α ∈ [0, 1]` satisfying
`(1 - α) * (f (S ∪ V) - f ((S \ {i}) ∪ V)) ≤ f S - f (S \ {i})` for `S, V ⊆ D, i ∈ S \ V`. -/
noncomputable def invGenCurvature (f : Finset E → ℝ) (D : Finset E) : ℝ :=
  if h : (activeInvCurvatureTriples f D).Nonempty then
    max 0 ((activeInvCurvatureTriples f D).sup' h (invCurvTerm f))
  else 0

theorem invGenCurvature_def (f : Finset E → ℝ) (D : Finset E) :
    invGenCurvature f D =
      if h : (activeInvCurvatureTriples f D).Nonempty then
        max 0 ((activeInvCurvatureTriples f D).sup' h fun t ↦
          1 - (f t.1 - f (t.1 \ {t.2.2})) / (f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1)))
      else 0 := by rfl

private lemma invGenCurvature_eq_invCurvTerm (f : Finset E → ℝ) (D : Finset E) :
    invGenCurvature f D =
      if h : (activeInvCurvatureTriples f D).Nonempty then
        max 0 ((activeInvCurvatureTriples f D).sup' h (invCurvTerm f))
      else 0 := rfl

/-- Inverse generalized curvature is always nonnegative. -/
theorem invGenCurvature_nonneg (f : Finset E → ℝ) (D : Finset E) :
    0 ≤ invGenCurvature f D := by
  by_cases hne : (activeInvCurvatureTriples f D).Nonempty <;>
    simp [invGenCurvature_eq_invCurvTerm, hne]

/-- Inverse generalized curvature of any monotone set function is at most `1`. -/
theorem invGenCurvature_le_one {f : Finset E → ℝ} (hf : Monotone f) (D : Finset E) :
    invGenCurvature f D ≤ 1 := by
  by_cases hne : (activeInvCurvatureTriples f D).Nonempty
  · rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte, max_le_iff]
    refine ⟨zero_le_one, Finset.sup'_le _ _ fun t ht ↦ ?_⟩
    rcases mem_activeInvCurvatureTriples_iff.mp ht with ⟨_, _, _, hden0⟩
    have hnum : 0 ≤ f t.1 - f (t.1 \ {t.2.2}) := sub_nonneg.mpr (hf Finset.sdiff_subset)
    have hden_le : (t.1 \ {t.2.2}) ∪ t.2.1 ⊆ t.1 ∪ t.2.1 :=
      Finset.union_subset_union_left Finset.sdiff_subset
    have hden : 0 < f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1) :=
      lt_of_le_of_ne (sub_nonneg.mpr (hf hden_le)) (Ne.symm hden0)
    have hdiv := div_nonneg hnum hden.le
    rw [invCurvTerm]; linarith
  · simp [invGenCurvature_eq_invCurvTerm, hne]

/-- Multiplicative law for `invGenCurvature`: for any monotone `f` and `S, V ⊆ D` with
`i ∈ S \ V`, `(1 - invGenCurvature f D) * (f (S ∪ V) - f ((S \ {i}) ∪ V)) ≤ f S - f (S \ {i})`. -/
theorem one_sub_invGenCurvature_mul_le {f : Finset E → ℝ} (hf : Monotone f) {D S V : Finset E}
    (hSD : S ⊆ D) (hVD : V ⊆ D) {i : E} (hi : i ∈ S \ V) :
    (1 - invGenCurvature f D) * (f (S ∪ V) - f ((S \ {i}) ∪ V)) ≤ f S - f (S \ {i}) := by
  have hden_nonneg : 0 ≤ f (S ∪ V) - f ((S \ {i}) ∪ V) :=
    sub_nonneg.mpr (hf (Finset.union_subset_union_left Finset.sdiff_subset))
  by_cases hden0 : f (S ∪ V) - f ((S \ {i}) ∪ V) = 0
  · rw [hden0, mul_zero]; exact sub_nonneg.mpr (hf Finset.sdiff_subset)
  · have hmem : (S, V, i) ∈ activeInvCurvatureTriples f D :=
      mem_activeInvCurvatureTriples_iff.mpr ⟨hSD, hVD, hi, hden0⟩
    have hne : (activeInvCurvatureTriples f D).Nonempty := ⟨(S, V, i), hmem⟩
    have hle_sup : invCurvTerm f (S, V, i) ≤ invGenCurvature f D := by
      rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte]
      exact (Finset.le_sup' (invCurvTerm f) hmem).trans (le_max_right _ _)
    refine (le_div_iff₀ (lt_of_le_of_ne hden_nonneg (Ne.symm hden0))).mp ?_
    rw [invCurvTerm] at hle_sup; linarith

private lemma one_sub_invGenCurvature_mul_union_le {f : Finset E → ℝ} (hf : Monotone f)
    (hf0 : 0 ≤ f ∅) {D B R : Finset E} (hBD : B ⊆ D) (hRD : R ⊆ D) (hBR : Disjoint B R) :
    (1 - invGenCurvature f D) * (f (B ∪ R) - f B) ≤ ∑ y ∈ R, f {y} := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert y R' hyR ih =>
    rw [Finset.disjoint_insert_right] at hBR
    rw [Finset.insert_subset_iff] at hRD
    have ih' := ih hRD.2 hBR.2
    have hy_not : y ∉ B ∪ R' := by simp [hBR.1, hyR]
    have hstep := one_sub_invGenCurvature_mul_le hf (Finset.singleton_subset_iff.mpr hRD.1)
      (Finset.union_subset hBD hRD.2) (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self y, hy_not⟩)
    have hunion_eq : ({y} : Finset E) ∪ (B ∪ R') = B ∪ insert y R' := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    rw [Finset.sdiff_self, Finset.empty_union, hunion_eq] at hstep
    rw [Finset.sum_insert hyR]
    have hdiff : f (B ∪ insert y R') - f B =
        (f (B ∪ insert y R') - f (B ∪ R')) + (f (B ∪ R') - f B) := by ring
    rw [hdiff, mul_add]; linarith

/-- Telescoping removal inequality for `invGenCurvature`: for any monotone `f` with `0 ≤ f ∅`
and `R ⊆ S ⊆ D`, `(1 - invGenCurvature f D) * (f S - f (S \ R)) ≤ ∑ y ∈ R, f {y}`. -/
theorem one_sub_invGenCurvature_mul_sdiff_le {f : Finset E → ℝ} (hf : Monotone f)
    (hf0 : 0 ≤ f ∅) {D S R : Finset E} (hSD : S ⊆ D) (hRS : R ⊆ S) :
    (1 - invGenCurvature f D) * (f S - f (S \ R)) ≤ ∑ y ∈ R, f {y} := by
  have hdisj : Disjoint (S \ R) R :=
    Finset.disjoint_left.mpr fun x hx hxm ↦ (Finset.mem_sdiff.mp hx).2 hxm
  have h := one_sub_invGenCurvature_mul_union_le hf hf0 (Finset.sdiff_subset.trans hSD)
    (hRS.trans hSD) hdisj
  rwa [Finset.sdiff_union_of_subset hRS] at h

/-- Inverse generalized curvature of a finite sum of monotone set functions is at most the
maximum of their individual inverse generalized curvatures. -/
theorem invGenCurvature_sum_le {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (f : ι → Finset E → ℝ) (hf : ∀ p ∈ P, Monotone (f p)) (D : Finset E) :
    invGenCurvature (fun S ↦ ∑ p ∈ P, f p S) D ≤
      P.sup' hP (fun p ↦ invGenCurvature (f p) D) := by
  set F : Finset E → ℝ := fun S ↦ ∑ p ∈ P, f p S
  set αMax := P.sup' hP (fun p ↦ invGenCurvature (f p) D)
  obtain ⟨p₀, hp₀⟩ := hP
  have hα_nonneg : 0 ≤ αMax :=
    (invGenCurvature_nonneg (f p₀) D).trans (Finset.le_sup' (fun q ↦ invGenCurvature (f q) D) hp₀)
  by_cases hne : (activeInvCurvatureTriples F D).Nonempty
  · rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte, max_le_iff]
    refine ⟨hα_nonneg, Finset.sup'_le _ _ fun t ht ↦ ?_⟩
    rcases mem_activeInvCurvatureTriples_iff.mp ht with ⟨hSD, hVD, hi, hden0⟩
    have hF_mono : Monotone F := fun A B hAB ↦ Finset.sum_le_sum fun p hp ↦ hf p hp hAB
    have hden_le : (t.1 \ {t.2.2}) ∪ t.2.1 ⊆ t.1 ∪ t.2.1 :=
      Finset.union_subset_union_left Finset.sdiff_subset
    have hden_pos : 0 < F (t.1 ∪ t.2.1) - F ((t.1 \ {t.2.2}) ∪ t.2.1) :=
      lt_of_le_of_ne (sub_nonneg.mpr (hF_mono hden_le)) (Ne.symm hden0)
    have hmul : (1 - αMax) * (F (t.1 ∪ t.2.1) - F ((t.1 \ {t.2.2}) ∪ t.2.1)) ≤
        F t.1 - F (t.1 \ {t.2.2}) := by
      simp only [F, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hden_p : 0 ≤ f p (t.1 ∪ t.2.1) - f p ((t.1 \ {t.2.2}) ∪ t.2.1) :=
        sub_nonneg.mpr (hf p hp (Finset.union_subset_union_left Finset.sdiff_subset))
      have hle_α : 1 - αMax ≤ 1 - invGenCurvature (f p) D :=
        sub_le_sub_left (Finset.le_sup' (fun q ↦ invGenCurvature (f q) D) hp) 1
      exact (mul_le_mul_of_nonneg_right hle_α hden_p).trans
        (one_sub_invGenCurvature_mul_le (hf p hp) hSD hVD hi)
    have hdiv := (le_div_iff₀ hden_pos).mpr hmul
    rw [invCurvTerm]; linarith
  · rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte]
    exact hα_nonneg

end InvGenCurvature

/-! ### Superadditivity ratio -/

section SuperadditivityRatio
variable {E : Type*}

/-- Active subsets `S ⊆ D` for the superadditivity ratio of `f` over `D`: `∑ i ∈ S, f {i} ≠ 0`. -/
noncomputable def activeSuperadditivitySets (f : Finset E → ℝ) (D : Finset E) :
    Finset (Finset E) :=
  D.powerset.filter fun S ↦ ∑ i ∈ S, f {i} ≠ 0

theorem activeSuperadditivitySets_def (f : Finset E → ℝ) (D : Finset E) :
    activeSuperadditivitySets f D = D.powerset.filter fun S ↦ ∑ i ∈ S, f {i} ≠ 0 := by rfl

@[simp, grind =]
theorem mem_activeSuperadditivitySets_iff {f : Finset E → ℝ} {D S : Finset E} :
    S ∈ activeSuperadditivitySets f D ↔ S ⊆ D ∧ ∑ i ∈ S, f {i} ≠ 0 := by
  simp [activeSuperadditivitySets]

/-- Superadditivity ratio $\check{\nu}(f, D)$ of `f : Finset E → ℝ` over `D`: the largest scalar
`ν ∈ [0, 1]` satisfying `ν * ∑ i ∈ S, f {i} ≤ f S` for all `S ⊆ D`. -/
noncomputable def superadditivityRatio (f : Finset E → ℝ) (D : Finset E) : ℝ :=
  if h : (activeSuperadditivitySets f D).Nonempty then
    min 1 ((activeSuperadditivitySets f D).inf' h fun S ↦ f S / ∑ i ∈ S, f {i})
  else 1

theorem superadditivityRatio_def (f : Finset E → ℝ) (D : Finset E) :
    superadditivityRatio f D =
      if h : (activeSuperadditivitySets f D).Nonempty then
        min 1 ((activeSuperadditivitySets f D).inf' h fun S ↦ f S / ∑ i ∈ S, f {i})
      else 1 := by rfl

/-- Superadditivity ratio of a nonnegative set function on `D` is nonnegative. -/
theorem superadditivityRatio_nonneg {f : Finset E → ℝ} {D : Finset E}
    (hf : ∀ S ⊆ D, 0 ≤ f S) : 0 ≤ superadditivityRatio f D := by
  by_cases hne : (activeSuperadditivitySets f D).Nonempty
  · rw [superadditivityRatio_def]; simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨zero_le_one, fun S hS ↦ ?_⟩
    rcases mem_activeSuperadditivitySets_iff.mp hS with ⟨hSD, hsum0⟩
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, f {i} :=
      Finset.sum_nonneg fun i hi ↦ hf {i} (Finset.singleton_subset_iff.mpr (hSD hi))
    exact div_nonneg (hf S hSD) (lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0)).le
  · simp [superadditivityRatio_def, hne]

/-- Superadditivity ratio is always at most `1`. -/
theorem superadditivityRatio_le_one (f : Finset E → ℝ) (D : Finset E) :
    superadditivityRatio f D ≤ 1 := by
  by_cases hne : (activeSuperadditivitySets f D).Nonempty <;> simp [superadditivityRatio_def, hne]

/-- Multiplicative law for `superadditivityRatio`: if `∀ T ⊆ D, 0 ≤ f T` and `S ⊆ D`, then
`superadditivityRatio f D * ∑ i ∈ S, f {i} ≤ f S`. -/
theorem superadditivityRatio_mul_sum_le {f : Finset E → ℝ} {D S : Finset E}
    (hf : ∀ T ⊆ D, 0 ≤ f T) (hSD : S ⊆ D) :
    superadditivityRatio f D * (∑ i ∈ S, f {i}) ≤ f S := by
  by_cases hsum0 : ∑ i ∈ S, f {i} = 0
  · rw [hsum0, mul_zero]; exact hf S hSD
  · have hmem : S ∈ activeSuperadditivitySets f D :=
      mem_activeSuperadditivitySets_iff.mpr ⟨hSD, hsum0⟩
    have hne : (activeSuperadditivitySets f D).Nonempty := ⟨S, hmem⟩
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, f {i} :=
      Finset.sum_nonneg fun i hi ↦ hf {i} (Finset.singleton_subset_iff.mpr (hSD hi))
    refine (le_div_iff₀ (lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0))).mp ?_
    rw [superadditivityRatio_def]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le (fun T ↦ f T / ∑ i ∈ T, f {i}) hmem)

/-- Superadditivity ratio of a finite sum of nonnegative set functions is at least the minimum
of their individual superadditivity ratios. -/
theorem le_superadditivityRatio_sum {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (f : ι → Finset E → ℝ) {D : Finset E} (hf : ∀ p ∈ P, ∀ S ⊆ D, 0 ≤ f p S) :
    P.inf' hP (fun p ↦ superadditivityRatio (f p) D) ≤
      superadditivityRatio (fun S ↦ ∑ p ∈ P, f p S) D := by
  set F : Finset E → ℝ := fun S ↦ ∑ p ∈ P, f p S
  set νMin := P.inf' hP (fun p ↦ superadditivityRatio (f p) D)
  obtain ⟨p₀, hp₀⟩ := hP
  have hν_le_one : νMin ≤ 1 :=
    (Finset.inf'_le (fun q ↦ superadditivityRatio (f q) D) hp₀).trans
      (superadditivityRatio_le_one (f p₀) D)
  by_cases hne : (activeSuperadditivitySets F D).Nonempty
  · rw [superadditivityRatio_def]; simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨hν_le_one, fun S hS ↦ ?_⟩
    rcases mem_activeSuperadditivitySets_iff.mp hS with ⟨hSD, hsum0⟩
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, F {i} := Finset.sum_nonneg fun i hi ↦
      Finset.sum_nonneg fun p hp ↦ hf p hp {i} (Finset.singleton_subset_iff.mpr (hSD hi))
    rw [le_div_iff₀ (lt_of_le_of_ne hsum_nonneg (Ne.symm hsum0))]
    calc
      νMin * ∑ i ∈ S, F {i} = ∑ p ∈ P, νMin * ∑ i ∈ S, f p {i} := by
        simp only [F, Finset.sum_comm (s := S) (t := P), Finset.mul_sum]
      _ ≤ ∑ p ∈ P, superadditivityRatio (f p) D * ∑ i ∈ S, f p {i} :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
          (Finset.inf'_le (fun q ↦ superadditivityRatio (f q) D) hp)
          (Finset.sum_nonneg fun i hi ↦ hf p hp {i} (Finset.singleton_subset_iff.mpr (hSD hi)))
      _ ≤ ∑ p ∈ P, f p S :=
        Finset.sum_le_sum fun p hp ↦ superadditivityRatio_mul_sum_le (hf p hp) hSD
  · rw [superadditivityRatio_def]; simp only [hne, ↓reduceDIte]; exact hν_le_one

end SuperadditivityRatio

/-! ### Bipartite subadditivity ratio, submodularity-ratio sum bound, and `Fin 2` benchmark -/

section BipartiteAndSumBounds
variable {E : Type*} [DecidableEq E]

/-- Active disjoint pairs `(A, B)` with `A ⊆ D`, `B ⊆ D`, and `f (A ∪ B) ≠ 0` for the
bipartite subadditivity ratio of `f` over `D`. -/
noncomputable def activeBipartitePairs (f : Finset E → ℝ) (D : Finset E) :
    Finset (Finset E × Finset E) :=
  (D.powerset ×ˢ D.powerset).filter fun p ↦ Disjoint p.1 p.2 ∧ f (p.1 ∪ p.2) ≠ 0

theorem activeBipartitePairs_def (f : Finset E → ℝ) (D : Finset E) :
    activeBipartitePairs f D =
      (D.powerset ×ˢ D.powerset).filter fun p ↦ Disjoint p.1 p.2 ∧ f (p.1 ∪ p.2) ≠ 0 := by rfl

@[simp, grind =]
theorem mem_activeBipartitePairs_iff {f : Finset E → ℝ} {D : Finset E}
    {p : Finset E × Finset E} :
    p ∈ activeBipartitePairs f D ↔
      p.1 ⊆ D ∧ p.2 ⊆ D ∧ Disjoint p.1 p.2 ∧ f (p.1 ∪ p.2) ≠ 0 := by
  simp only [activeBipartitePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  tauto

/-- Bipartite subadditivity ratio $\kappa(f, D)$ of `f : Finset E → ℝ` over `D`: the largest
scalar `κ ∈ [0, 1]` satisfying `κ * f (A ∪ B) ≤ f A + f B` for disjoint `A, B ⊆ D`. -/
noncomputable def bipartiteSubadditivityRatio (f : Finset E → ℝ) (D : Finset E) : ℝ :=
  if h : (activeBipartitePairs f D).Nonempty then
    min 1 ((activeBipartitePairs f D).inf' h fun p ↦ (f p.1 + f p.2) / f (p.1 ∪ p.2))
  else 1

theorem bipartiteSubadditivityRatio_def (f : Finset E → ℝ) (D : Finset E) :
    bipartiteSubadditivityRatio f D =
      if h : (activeBipartitePairs f D).Nonempty then
        min 1 ((activeBipartitePairs f D).inf' h fun p ↦ (f p.1 + f p.2) / f (p.1 ∪ p.2))
      else 1 := by rfl

/-- Bipartite subadditivity ratio of a nonnegative set function on `D` is nonnegative. -/
theorem bipartiteSubadditivityRatio_nonneg {f : Finset E → ℝ} {D : Finset E}
    (hf : ∀ S ⊆ D, 0 ≤ f S) : 0 ≤ bipartiteSubadditivityRatio f D := by
  by_cases hne : (activeBipartitePairs f D).Nonempty
  · rw [bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨zero_le_one, fun p hp ↦ ?_⟩
    rcases mem_activeBipartitePairs_iff.mp hp with ⟨hAD, hBD, _, hAB0⟩
    have hAB_pos : 0 < f (p.1 ∪ p.2) :=
      lt_of_le_of_ne (hf _ (Finset.union_subset hAD hBD)) (Ne.symm hAB0)
    exact div_nonneg (add_nonneg (hf p.1 hAD) (hf p.2 hBD)) hAB_pos.le
  · simp [bipartiteSubadditivityRatio_def, hne]

/-- Bipartite subadditivity ratio is always at most `1`. -/
theorem bipartiteSubadditivityRatio_le_one (f : Finset E → ℝ) (D : Finset E) :
    bipartiteSubadditivityRatio f D ≤ 1 := by
  by_cases hne : (activeBipartitePairs f D).Nonempty <;>
    simp [bipartiteSubadditivityRatio_def, hne]

/-- Multiplicative law for `bipartiteSubadditivityRatio`: if `∀ S ⊆ D, 0 ≤ f S` and
`A, B ⊆ D` are disjoint, then `bipartiteSubadditivityRatio f D * f (A ∪ B) ≤ f A + f B`. -/
theorem bipartiteSubadditivityRatio_mul_le {f : Finset E → ℝ} {D A B : Finset E}
    (hf : ∀ S ⊆ D, 0 ≤ f S) (hAD : A ⊆ D) (hBD : B ⊆ D) (hAB : Disjoint A B) :
    bipartiteSubadditivityRatio f D * f (A ∪ B) ≤ f A + f B := by
  by_cases hAB0 : f (A ∪ B) = 0
  · rw [hAB0, mul_zero]; exact add_nonneg (hf A hAD) (hf B hBD)
  · have hmem : (A, B) ∈ activeBipartitePairs f D :=
      mem_activeBipartitePairs_iff.mpr ⟨hAD, hBD, hAB, hAB0⟩
    have hne : (activeBipartitePairs f D).Nonempty := ⟨(A, B), hmem⟩
    have hAB_pos : 0 < f (A ∪ B) :=
      lt_of_le_of_ne (hf _ (Finset.union_subset hAD hBD)) (Ne.symm hAB0)
    refine (le_div_iff₀ hAB_pos).mp ?_
    rw [bipartiteSubadditivityRatio_def]; simp only [hne, ↓reduceDIte]
    exact (min_le_right _ _).trans
      (Finset.inf'_le (fun p : Finset E × Finset E ↦ (f p.1 + f p.2) / f (p.1 ∪ p.2)) hmem)

/-- Bipartite subadditivity ratio of a finite sum of nonnegative set functions is at least the
minimum of their individual bipartite subadditivity ratios. -/
theorem le_bipartiteSubadditivityRatio_sum {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (f : ι → Finset E → ℝ) {D : Finset E} (hf : ∀ p ∈ P, ∀ S ⊆ D, 0 ≤ f p S) :
    P.inf' hP (fun p ↦ bipartiteSubadditivityRatio (f p) D) ≤
      bipartiteSubadditivityRatio (fun S ↦ ∑ p ∈ P, f p S) D := by
  set F : Finset E → ℝ := fun S ↦ ∑ p ∈ P, f p S
  set κMin := P.inf' hP (fun p ↦ bipartiteSubadditivityRatio (f p) D)
  obtain ⟨p₀, hp₀⟩ := hP
  have hκ_le_one : κMin ≤ 1 :=
    (Finset.inf'_le (fun q ↦ bipartiteSubadditivityRatio (f q) D) hp₀).trans
      (bipartiteSubadditivityRatio_le_one (f p₀) D)
  by_cases hne : (activeBipartitePairs F D).Nonempty
  · rw [bipartiteSubadditivityRatio_def]
    simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
    refine ⟨hκ_le_one, fun p hp ↦ ?_⟩
    rcases mem_activeBipartitePairs_iff.mp hp with ⟨hAD, hBD, hAB, hAB0⟩
    have hAB_pos : 0 < F (p.1 ∪ p.2) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun q hq ↦ hf q hq _ (Finset.union_subset hAD hBD))
        (Ne.symm hAB0)
    rw [le_div_iff₀ hAB_pos]
    calc
      κMin * F (p.1 ∪ p.2) = ∑ q ∈ P, κMin * f q (p.1 ∪ p.2) := by simp only [F, Finset.mul_sum]
      _ ≤ ∑ q ∈ P, bipartiteSubadditivityRatio (f q) D * f q (p.1 ∪ p.2) :=
        Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right
          (Finset.inf'_le (fun r ↦ bipartiteSubadditivityRatio (f r) D) hq)
          (hf q hq _ (Finset.union_subset hAD hBD))
      _ ≤ ∑ q ∈ P, (f q p.1 + f q p.2) :=
        Finset.sum_le_sum fun q hq ↦ bipartiteSubadditivityRatio_mul_le (hf q hq) hAD hBD hAB
      _ = F p.1 + F p.2 := by simp [F, Finset.sum_add_distrib]
  · rw [bipartiteSubadditivityRatio_def]; simp only [hne, ↓reduceDIte]; exact hκ_le_one

/-- Submodularity ratio of a finite sum of monotone set functions is at least the minimum of
their individual submodularity ratios whenever `1 ≤ k`. -/
theorem le_submodularityRatio_sum [Fintype E] {ι : Type*}
    (P : Finset ι) (hP : P.Nonempty) (f : ι → Finset E → ℝ)
    (hf : ∀ p ∈ P, Monotone (f p)) (U : Finset E) {k : ℕ} (hk : 1 ≤ k) :
    P.inf' hP (fun p ↦ submodularityRatio (f p) U k) ≤
      submodularityRatio (fun S ↦ ∑ p ∈ P, f p S) U k := by
  set F : Finset E → ℝ := fun S ↦ ∑ p ∈ P, f p S
  set γMin := P.inf' hP (fun p ↦ submodularityRatio (f p) U k)
  obtain ⟨p₀, hp₀⟩ := hP
  have hγ_le_one : γMin ≤ 1 :=
    (Finset.inf'_le (fun q ↦ submodularityRatio (f q) U k) hp₀).trans
      (submodularityRatio_le_one (f p₀) U hk)
  refine le_submodularityRatio_of_le_one hγ_le_one fun L S hLU hSk hLS hcon0 ↦ ?_
  have hF_mono : Monotone F := fun A B hAB ↦ Finset.sum_le_sum fun p hp ↦ hf p hp hAB
  have hcon_nonneg : 0 ≤ _root_.contractSetFn F L S := by
    rw [contractSetFn_def]; exact sub_nonneg.mpr (hF_mono Finset.subset_union_right)
  rw [le_div_iff₀ (lt_of_le_of_ne hcon_nonneg (Ne.symm hcon0))]
  have hcon_sum : _root_.contractSetFn F L S = ∑ p ∈ P, _root_.contractSetFn (f p) L S := by
    simp [F, contractSetFn_def, Finset.sum_sub_distrib]
  have hmr_sum : ∑ x ∈ S, marginalReturn F x L =
      ∑ p ∈ P, ∑ x ∈ S, marginalReturn (f p) x L := by
    simp only [F, marginalReturn_def, ← Finset.sum_sub_distrib]; exact Finset.sum_comm
  rw [hcon_sum, hmr_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hcon_p : 0 ≤ _root_.contractSetFn (f p) L S := by
    rw [contractSetFn_def]; exact sub_nonneg.mpr (hf p hp Finset.subset_union_right)
  exact (mul_le_mul_of_nonneg_right
    (Finset.inf'_le (fun q ↦ submodularityRatio (f q) U k) hp) hcon_p).trans
    ((hf p hp).submodularityRatio_mul_contractSetFn_le hLU hSk hLS)

end BipartiteAndSumBounds

/-! ### Non-degenerate `Fin 2` fractional curvature and ratio benchmark -/

/-- Concrete `Fin 2` benchmark witnessing non-degenerate fractional values in `(0, 1)` for both
`invGenCurvature` (`2 / 3`) and `bipartiteSubadditivityRatio` (`1 / 2`) on `f S = |S| ^ 2`. -/
theorem exists_fractional_curvature_and_ratios_fin_two :
    ∃ f : Finset (Fin 2) → ℝ,
      f ∅ = 0 ∧ Monotone f ∧
        invGenCurvature f Finset.univ = 2 / 3 ∧
        bipartiteSubadditivityRatio f Finset.univ = 1 / 2 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ) ^ 2
  have hf_mono : Monotone f := fun A B hAB ↦ by
    have hle : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hAB)
    dsimp [f]; nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hu : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
  have hs : ((({0} : Finset (Fin 2)) \ {0}) ∪ {1}).card = 1 := by decide
  have h00 : (({0} : Finset (Fin 2)) \ {0}).card = 0 := by decide
  refine ⟨f, by simp [f], hf_mono, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · by_cases hne : (activeInvCurvatureTriples f Finset.univ).Nonempty
    · rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte, max_le_iff]
      refine ⟨by norm_num, Finset.sup'_le _ _ fun t ht ↦ ?_⟩
      rcases Finset.mem_sdiff.mp (mem_activeInvCurvatureTriples_iff.mp ht).2.2.1 with ⟨hiS, hiV⟩
      have hcU2 : ((t.1 ∪ t.2.1).card : ℝ) ≤ 2 :=
        by exact_mod_cast (Finset.card_le_univ _).trans (by decide)
      have hsdiff_eq : (t.1 \ {t.2.2}) ∪ t.2.1 = (t.1 ∪ t.2.1) \ {t.2.2} := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx.1, hx.2⟩)
          (fun hx ↦ ⟨Or.inr hx, fun hxi ↦ hiV (hxi ▸ hx)⟩),
          fun h ↦ h.1.elim (fun hx ↦ Or.inl ⟨hx, h.2⟩) Or.inr⟩
      have hcS_sub : (t.1.card : ℝ) = ((t.1 \ {t.2.2}).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card
          (Finset.singleton_subset_iff.mpr hiS)).symm
      have hcU_sub : ((t.1 ∪ t.2.1).card : ℝ) = (((t.1 ∪ t.2.1) \ {t.2.2}).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card
          (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hiS))).symm
      have hnum : (1 : ℝ) ≤ f t.1 - f (t.1 \ {t.2.2}) := by
        dsimp [f]; nlinarith [Nat.cast_nonneg (α := ℝ) (t.1 \ {t.2.2}).card]
      have hden : (0 : ℝ) < f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1) ∧
          f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1) ≤ 3 := by
        rw [hsdiff_eq]; dsimp [f]
        exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) ((t.1 ∪ t.2.1) \ {t.2.2}).card],
          by nlinarith⟩
      have hdiv := (le_div_iff₀ hden.1).mpr (by linarith : (1 / 3 : ℝ) *
        (f (t.1 ∪ t.2.1) - f ((t.1 \ {t.2.2}) ∪ t.2.1)) ≤ f t.1 - f (t.1 \ {t.2.2}))
      rw [invCurvTerm]; linarith
    · rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte]; norm_num
  · have hmem : (({0} : Finset (Fin 2)), ({1} : Finset (Fin 2)), (0 : Fin 2)) ∈
        activeInvCurvatureTriples f Finset.univ := by
      refine mem_activeInvCurvatureTriples_iff.mpr ⟨Finset.subset_univ _, Finset.subset_univ _,
        by decide, ?_⟩
      simp only [f, hu, hs, Nat.cast_ofNat, Nat.cast_one]; norm_num
    have hne : (activeInvCurvatureTriples f Finset.univ).Nonempty := ⟨_, hmem⟩
    rw [invGenCurvature_eq_invCurvTerm]; simp only [hne, ↓reduceDIte]
    refine le_trans ?_ ((Finset.le_sup' (invCurvTerm f) hmem).trans (le_max_right _ _))
    simp only [invCurvTerm, f, hu, hs, h00, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero]; norm_num
  · have hmem : (({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))) ∈
        activeBipartitePairs f Finset.univ := by
      refine mem_activeBipartitePairs_iff.mpr ⟨Finset.subset_univ _, Finset.subset_univ _,
        by decide, ?_⟩
      simp only [f, hu, Nat.cast_ofNat]; norm_num
    have hne : (activeBipartitePairs f Finset.univ).Nonempty := ⟨_, hmem⟩
    rw [bipartiteSubadditivityRatio_def]; simp only [hne, ↓reduceDIte]
    refine (min_le_right _ _).trans ((Finset.inf'_le
      (fun p : Finset (Fin 2) × Finset (Fin 2) ↦ (f p.1 + f p.2) / f (p.1 ∪ p.2)) hmem).trans ?_)
    simp only [f, hu, Finset.card_singleton, Nat.cast_ofNat, Nat.cast_one]; norm_num
  · by_cases hne : (activeBipartitePairs f Finset.univ).Nonempty
    · rw [bipartiteSubadditivityRatio_def]
      simp only [hne, ↓reduceDIte, le_min_iff, Finset.le_inf'_iff]
      refine ⟨by norm_num, fun p hp ↦ ?_⟩
      rcases mem_activeBipartitePairs_iff.mp hp with ⟨_, _, hAB, hAB0⟩
      rw [le_div_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hAB0))]
      dsimp [f]
      have hcard : ((p.1 ∪ p.2).card : ℝ) = (p.1.card : ℝ) + (p.2.card : ℝ) := by
        exact_mod_cast Finset.card_union_of_disjoint hAB
      rw [hcard]; nlinarith [sq_nonneg ((p.1.card : ℝ) - (p.2.card : ℝ))]
    · rw [bipartiteSubadditivityRatio_def]; simp only [hne, ↓reduceDIte]; norm_num

end Optimization
