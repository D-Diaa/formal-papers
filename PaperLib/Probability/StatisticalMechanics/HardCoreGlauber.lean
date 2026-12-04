module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.StatisticalMechanics.MultivariateHardCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multivariate Hard-Core Glauber Mixing and Self-Reducibility

This module develops mixing and self-reducibility results for single-site heat-bath Glauber
dynamics of the multivariate hard-core model on finite simple graphs:

1. **Weighted Dobrushin path-coupling mixing & Doeblin convergence**: Under the strict weighted
   Dobrushin condition $\sum_{u \in N_G(v)} f(u)\,\frac{w(u)}{1 + w(u)} \le (1 - \eta)\,f(v)$, we
   prove $1$-Lipschitz contraction for `SimpleGraph.mvGlauberMatrix`, total-variation decay, and a
   logarithmic `Matrix.mixingTime` bound, plus unconditional finite-time Doeblin convergence.
2. **Self-reducibility telescoping**: Using `SimpleGraph.prefixSubgraph`,
   `SimpleGraph.prefixWeight`, and `SimpleGraph.marginalEmptyProb`, we prove
   $(1 + w(v))^{-1} \le \mu_{G, w}(v \notin I)$ and
   $Z_G(w) = \prod_{k=0}^{n-1} \mu_{G_{k+1}, w_{k+1}}(k \notin I)^{-1}$.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators NNReal Matrix
open Finset ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Weighted Hamming Distance and Strict Weighted Dobrushin Mixing -/

section WeightedDist

variable {V : Type*}

/-- Weighted Hamming distance between two independent sets `I` and `J` under vertex weights `f`. -/
def weightedIndepDist [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ) (I J : G.IndepSet) : ℝ :=
  ∑ v ∈ symmDiff I.val J.val, f v

/-- Unfolding identity for `weightedIndepDist`. -/
theorem weightedIndepDist_def [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ)
    (I J : G.IndepSet) : weightedIndepDist f I J = ∑ v ∈ symmDiff I.val J.val, f v := by rfl

/-- The weighted distance from an independent set to itself is `0`. -/
@[simp, grind =]
theorem weightedIndepDist_self [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ)
    (I : G.IndepSet) : weightedIndepDist f I I = 0 := by simp [weightedIndepDist_def]

/-- Weighted Hamming distance is symmetric. -/
theorem weightedIndepDist_comm [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ)
    (I J : G.IndepSet) : weightedIndepDist f I J = weightedIndepDist f J I := by
  simp only [weightedIndepDist_def, symmDiff_comm]

/-- Weighted Hamming distance is nonnegative whenever vertex weights are nonnegative. -/
theorem weightedIndepDist_nonneg [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (I J : G.IndepSet) : 0 ≤ weightedIndepDist f I J :=
  Finset.sum_nonneg fun v _ ↦ hf v

/-- Triangle inequality for `weightedIndepDist` under nonnegative vertex weights. -/
theorem weightedIndepDist_triangle [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (I J K : G.IndepSet) :
    weightedIndepDist f I K ≤ weightedIndepDist f I J + weightedIndepDist f J K := by
  rw [weightedIndepDist_def, weightedIndepDist_def, weightedIndepDist_def]
  have hsub : symmDiff I.val K.val ⊆ symmDiff I.val J.val ∪ symmDiff J.val K.val :=
    fun v hv ↦ by
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hv ⊢
      by_cases hvJ : v ∈ J.val <;> tauto
  have h := Finset.sum_union_inter
    (s₁ := symmDiff I.val J.val) (s₂ := symmDiff J.val K.val) (f := f)
  have hinter : 0 ≤ ∑ v ∈ symmDiff I.val J.val ∩ symmDiff J.val K.val, f v :=
    Finset.sum_nonneg fun v _ ↦ hf v
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hf v).trans (by linarith)

/-- Upper bound on `weightedIndepDist` by the total vertex weight. -/
theorem weightedIndepDist_le_sum [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ v, 0 ≤ f v) (I J : G.IndepSet) : weightedIndepDist f I J ≤ ∑ v : V, f v := by
  rw [weightedIndepDist_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hf v

/-- Distinct independent sets are separated by at least the minimum vertex weight. -/
theorem min_le_weightedIndepDist_of_ne [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ}
    {f_min : ℝ} (hf : ∀ v, 0 ≤ f v) (hmin : ∀ v, f_min ≤ f v) {I J : G.IndepSet}
    (hIJ : I ≠ J) : f_min ≤ weightedIndepDist f I J := by
  obtain ⟨v, hv⟩ : (symmDiff I.val J.val).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h ↦ hIJ (Subtype.ext (symmDiff_eq_bot.mp h))
  rw [weightedIndepDist_def]
  exact (hmin v).trans (Finset.single_le_sum (fun u _ ↦ hf u) hv)

private lemma weightedIndepDist_of_insert [DecidableEq V] {G : SimpleGraph V} (f : V → ℝ)
    {I J : G.IndepSet} {v₀ : V} (hv₀ : v₀ ∉ I.val) (hJ : J.val = insert v₀ I.val) :
    weightedIndepDist f I J = f v₀ := by
  have hsd : symmDiff I.val J.val = {v₀} := by
    ext v; simp only [Finset.mem_symmDiff, hJ, Finset.mem_insert, Finset.mem_singleton]
    by_cases hv : v = v₀ <;> simp [hv, hv₀]
  rw [weightedIndepDist_def, hsd, Finset.sum_singleton]

private lemma mvGlauberMatrix_mulVec [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ≥0) (h : G.IndepSet → ℝ)
    (I : G.IndepSet) :
    (G.mvGlauberMatrix w *ᵥ h) I =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        ((w v : ℝ) / (1 + (w v : ℝ)) * h (I.occupy v) +
          1 / (1 + (w v : ℝ)) * h (I.erase v)) := by
  simp only [Matrix.mulVec, dotProduct, mvGlauberMatrix_apply, mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ by
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]

private lemma abs_mvGlauberMatrix_mulVec_sub_le_of_insert [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η : ℝ} (hf : ∀ v, 0 < f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    {h : G.IndepSet → ℝ} (hLip : ∀ A B, |h A - h B| ≤ weightedIndepDist f A B)
    {I J : G.IndepSet} {v₀ : V} (hv₀ : v₀ ∉ I.val) (hJ : J.val = insert v₀ I.val) :
    |(G.mvGlauberMatrix w *ᵥ h) I - (G.mvGlauberMatrix w *ᵥ h) J| ≤
      (1 - η / (Fintype.card V : ℝ)) * f v₀ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mvGlauberMatrix_mulVec, mvGlauberMatrix_mulVec, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
  have hterm : ∀ v : V,
      |((w v : ℝ) / (1 + (w v : ℝ)) * h (I.occupy v) +
          1 / (1 + (w v : ℝ)) * h (I.erase v)) -
       ((w v : ℝ) / (1 + (w v : ℝ)) * h (J.occupy v) +
          1 / (1 + (w v : ℝ)) * h (J.erase v))| ≤
      (if v = v₀ then 0 else f v₀) +
        if v ∈ G.neighborFinset v₀ then f v * ((w v : ℝ) / (1 + (w v : ℝ))) else 0 := by
    intro v
    set p : ℝ := (w v : ℝ) / (1 + (w v : ℝ))
    set q : ℝ := 1 / (1 + (w v : ℝ))
    have hp : 0 ≤ p := by positivity
    have hq : 0 ≤ q := by positivity
    have hpq : p + q = 1 := by
      have hden : (1 + (w v : ℝ)) ≠ 0 := by positivity
      dsimp only [p, q]; field_simp [hden]; ring
    have hsplit : |(p * h (I.occupy v) + q * h (I.erase v)) -
        (p * h (J.occupy v) + q * h (J.erase v))| ≤
        p * weightedIndepDist f (I.occupy v) (J.occupy v) +
          q * weightedIndepDist f (I.erase v) (J.erase v) := by
      rw [show (p * h (I.occupy v) + q * h (I.erase v)) -
            (p * h (J.occupy v) + q * h (J.erase v)) =
          p * (h (I.occupy v) - h (J.occupy v)) + q * (h (I.erase v) - h (J.erase v)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
      exact add_le_add (mul_le_mul_of_nonneg_left (hLip _ _) hp)
        (mul_le_mul_of_nonneg_left (hLip _ _) hq)
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      have herI : I.erase v = I := IndepSet.erase_of_notMem I hv₀
      have herJ : J.erase v = I := Subtype.ext (by simp [hJ, Finset.erase_insert hv₀])
      have hoccI : I.occupy v = J := Subtype.ext
        ((IndepSet.occupy_val_of_indep I v (by rw [← hJ]; exact J.property)).trans hJ.symm)
      have hoccJ : J.occupy v = J := IndepSet.occupy_of_mem J (by simp [hJ])
      simp only [show v ∉ G.neighborFinset v by simp [mem_neighborFinset], ↓reduceIte, add_zero]
      exact hsplit.trans (by simp [herI, herJ, hoccI, hoccJ])
    · have hder : weightedIndepDist f (I.erase v) (J.erase v) = f v₀ :=
        weightedIndepDist_of_insert f (by simp [hv₀])
          (by simp [hJ, Finset.erase_insert_of_ne (Ne.symm hvv₀)])
      by_cases hadj : v ∈ G.neighborFinset v₀
      · have hadj' : G.Adj v₀ v := (mem_neighborFinset G v₀ v).mp hadj
        have hvJ : v ∉ J.val := fun h ↦ J.property (by simp [hJ]) h (Ne.symm hvv₀) hadj'
        have hvI : v ∉ I.val := fun h ↦ hvJ (by simp [hJ, h])
        have hoccJ : J.occupy v = J := by
          rw [IndepSet.occupy_of_not_indep J v fun h ↦
            h (by simp [hJ]) (by simp) (Ne.symm hvv₀) hadj', IndepSet.erase_of_notMem J hvJ]
        have hdocc : weightedIndepDist f (I.occupy v) (J.occupy v) ≤ f v₀ + f v := by
          rw [hoccJ]; by_cases hindI : G.IsIndepSet (↑(insert v I.val) : Set V)
          · have hsd : symmDiff (I.occupy v).val J.val = {v, v₀} := by
              ext x; simp only [Finset.mem_symmDiff, IndepSet.occupy_val_of_indep I v hindI, hJ,
                Finset.mem_insert, Finset.mem_singleton]
              by_cases hx1 : x = v
              · subst hx1; simp [hvv₀, hvI]
              · by_cases hx2 : x = v₀ <;> simp [hx1, hx2, Ne.symm hvv₀, hv₀]
            rw [weightedIndepDist_def, hsd, Finset.sum_pair hvv₀, add_comm]
          · rw [IndepSet.occupy_of_not_indep I v hindI, IndepSet.erase_of_notMem I hvI,
              weightedIndepDist_of_insert f hv₀ hJ]; linarith [hf v]
        simp only [hvv₀, hadj, ↓reduceIte]
        have hle := hsplit.trans
          (add_le_add (mul_le_mul_of_nonneg_left hdocc hp) (by rw [hder]))
        calc
          |(p * h (I.occupy v) + q * h (I.erase v)) -
              (p * h (J.occupy v) + q * h (J.erase v))|
            ≤ p * (f v₀ + f v) + q * f v₀ := hle
          _ = (p + q) * f v₀ + f v * p := by ring
          _ = f v₀ + f v * p := by rw [hpq, one_mul]
      · have hna : ¬ G.Adj v₀ v := by simpa [mem_neighborFinset] using hadj
        have hiff : G.IsIndepSet (↑(insert v I.val) : Set V) ↔
            G.IsIndepSet (↑(insert v J.val) : Set V) := by
          refine ⟨fun hind x hx y hy hxy ha ↦ ?_, fun hind ↦ hind.mono (by
            simp only [Finset.coe_subset, hJ]
            exact Finset.insert_subset_insert v (Finset.subset_insert _ _))⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hJ] at hx hy
          rcases hx with rfl | rfl | hxI <;> rcases hy with rfl | rfl | hyI
          · exact hxy rfl
          · exact hna ha.symm
          · exact hind (by simp) (by simp [hyI]) hxy ha
          · exact hna ha
          · exact hxy rfl
          · exact J.property (by simp [hJ]) (by simp [hJ, hyI]) hxy ha
          · exact hind (by simp [hxI]) (by simp) hxy ha
          · exact J.property (by simp [hJ, hxI]) (by simp [hJ]) hxy ha
          · exact I.property hxI hyI hxy ha
        have hdocc : weightedIndepDist f (I.occupy v) (J.occupy v) = f v₀ := by
          by_cases hindI : G.IsIndepSet (↑(insert v I.val) : Set V)
          · have hoccI := IndepSet.occupy_val_of_indep I v hindI
            have hoccJ := IndepSet.occupy_val_of_indep J v (hiff.mp hindI)
            exact weightedIndepDist_of_insert f (by rw [hoccI]; simp [Ne.symm hvv₀, hv₀])
              (by rw [hoccJ, hoccI, hJ, Finset.insert_comm])
          · rw [IndepSet.occupy_of_not_indep I v hindI,
              IndepSet.occupy_of_not_indep J v (fun h ↦ hindI (hiff.mpr h)), hder]
        rw [hdocc, hder] at hsplit
        simp only [hvv₀, hadj, ↓reduceIte, add_zero]
        calc
          |(p * h (I.occupy v) + q * h (I.erase v)) -
              (p * h (J.occupy v) + q * h (J.erase v))|
            ≤ p * f v₀ + q * f v₀ := hsplit
          _ = (p + q) * f v₀ := by ring
          _ = f v₀ := by rw [hpq, one_mul]
  have hsum_le : |∑ v : V, (((w v : ℝ) / (1 + (w v : ℝ)) * h (I.occupy v) +
        1 / (1 + (w v : ℝ)) * h (I.erase v)) -
      ((w v : ℝ) / (1 + (w v : ℝ)) * h (J.occupy v) +
        1 / (1 + (w v : ℝ)) * h (J.erase v)))| ≤ ((Fintype.card V : ℝ) - η) * f v₀ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    linarith [hDob v₀]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)).trans_eq
    (by field_simp [hcard_pos.ne'])

private lemma abs_mvGlauberMatrix_mulVec_sub_le_of_subset [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η : ℝ} (hf : ∀ v, 0 < f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    {h : G.IndepSet → ℝ} (hLip : ∀ A B, |h A - h B| ≤ weightedIndepDist f A B)
    {A B : G.IndepSet} (hAB : A.val ⊆ B.val) :
    |(G.mvGlauberMatrix w *ᵥ h) A - (G.mvGlauberMatrix w *ᵥ h) B| ≤
      (1 - η / (Fintype.card V : ℝ)) * ∑ v ∈ B.val \ A.val, f v := by
  generalize hk : (B.val \ A.val).card = k; induction k generalizing A with
  | zero =>
    obtain rfl : A = B := Subtype.ext (Finset.Subset.antisymm hAB
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)))
    simp
  | succ k ih =>
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (B.val \ A.val).card)
    rw [Finset.mem_sdiff] at hv₀
    have hsub' : insert v₀ A.val ⊆ B.val := Finset.insert_subset hv₀.1 hAB
    let A' : G.IndepSet := ⟨insert v₀ A.val, B.property.mono (by exact_mod_cast hsub')⟩
    have hdiff : B.val \ A'.val = (B.val \ A.val).erase v₀ := by
      ext v; simp only [Finset.mem_sdiff, A', Finset.mem_insert, Finset.mem_erase]; tauto
    have hcard' : (B.val \ A'.val).card = k := by
      rw [hdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hv₀), hk]; omega
    exact (abs_sub_le _ ((G.mvGlauberMatrix w *ᵥ h) A') _).trans
      ((add_le_add (abs_mvGlauberMatrix_mulVec_sub_le_of_insert hf hDob hLip hv₀.2 (J := A') rfl)
        (ih hsub' hcard')).trans_eq (by
          rw [← mul_add, hdiff, Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr hv₀)]))

/-- Path-coupling contraction for `1`-Lipschitz functions under the strict weighted Dobrushin
condition: one step of `G.mvGlauberMatrix w` contracts Lipschitz seminorms by `1 - η / |V|`. -/
theorem abs_mvGlauberMatrix_mulVec_sub_le_of_strictDobrushin [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η : ℝ}
    (hf : ∀ v, 0 < f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    {h : G.IndepSet → ℝ} (hLip : ∀ A B, |h A - h B| ≤ weightedIndepDist f A B) (I J : G.IndepSet) :
    |(G.mvGlauberMatrix w *ᵥ h) I - (G.mvGlauberMatrix w *ᵥ h) J| ≤
      (1 - η / (Fintype.card V : ℝ)) * weightedIndepDist f I J := by
  let M : G.IndepSet := I.inter J
  have h1 := abs_mvGlauberMatrix_mulVec_sub_le_of_subset hf hDob hLip (A := M) (B := I)
    (by simp only [M, IndepSet.inter_val]; exact Finset.inter_subset_left)
  have h2 := abs_mvGlauberMatrix_mulVec_sub_le_of_subset hf hDob hLip (A := M) (B := J)
    (by simp only [M, IndepSet.inter_val]; exact Finset.inter_subset_right)
  have hdisj : Disjoint (I.val \ M.val) (J.val \ M.val) :=
    Finset.disjoint_left.mpr fun v hvI hvJ ↦ by
      simp only [Finset.mem_sdiff, M, IndepSet.inter_val, Finset.mem_inter] at hvI hvJ
      exact hvI.2 ⟨hvI.1, hvJ.1⟩
  have hun : (I.val \ M.val) ∪ (J.val \ M.val) = symmDiff I.val J.val := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff, M, IndepSet.inter_val, Finset.mem_inter,
      Finset.mem_symmDiff]; tauto
  calc
    |(G.mvGlauberMatrix w *ᵥ h) I - (G.mvGlauberMatrix w *ᵥ h) J|
      ≤ |(G.mvGlauberMatrix w *ᵥ h) I - (G.mvGlauberMatrix w *ᵥ h) M| +
          |(G.mvGlauberMatrix w *ᵥ h) M - (G.mvGlauberMatrix w *ᵥ h) J| :=
      abs_sub_le _ _ _
    _ = |(G.mvGlauberMatrix w *ᵥ h) M - (G.mvGlauberMatrix w *ᵥ h) I| +
          |(G.mvGlauberMatrix w *ᵥ h) M - (G.mvGlauberMatrix w *ᵥ h) J| := by
      rw [abs_sub_comm ((G.mvGlauberMatrix w *ᵥ h) I)]
    _ ≤ (1 - η / (Fintype.card V : ℝ)) * ∑ v ∈ I.val \ M.val, f v +
          (1 - η / (Fintype.card V : ℝ)) * ∑ v ∈ J.val \ M.val, f v :=
      add_le_add h1 h2
    _ = (1 - η / (Fintype.card V : ℝ)) * weightedIndepDist f I J := by
      rw [← mul_add, ← Finset.sum_union hdisj, hun, weightedIndepDist_def]

/-- Iterated `t`-step Lipschitz contraction for `G.mvGlauberMatrix w` under the strict weighted
Dobrushin condition. -/
theorem abs_mvGlauberMatrix_pow_mulVec_sub_le_of_strictDobrushin [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η : ℝ}
    (hη1 : η ≤ 1) (hf : ∀ v, 0 < f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    {h : G.IndepSet → ℝ} (hLip : ∀ A B, |h A - h B| ≤ weightedIndepDist f A B)
    (t : ℕ) (I J : G.IndepSet) :
    |((G.mvGlauberMatrix w) ^ t *ᵥ h) I - ((G.mvGlauberMatrix w) ^ t *ᵥ h) J| ≤
      (1 - η / (Fintype.card V : ℝ)) ^ t * weightedIndepDist f I J := by
  set c : ℝ := 1 - η / (Fintype.card V : ℝ)
  have hc_nn : 0 ≤ c := by
    have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have : η / (Fintype.card V : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (hη1.trans hcard1)
    dsimp only [c]; linarith
  induction t generalizing I J with
  | zero => simp [hLip I J]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set g : G.IndepSet → ℝ := (G.mvGlauberMatrix w) ^ t *ᵥ h
    by_cases hct : c ^ t = 0
    · have hconst : ∀ A B, g A = g B := fun A B ↦ by
        have h0 := ih A B; rw [hct, zero_mul] at h0; exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      have hrow : ∀ X, (G.mvGlauberMatrix w *ᵥ g) X = g (IndepSet.empty G) := fun X ↦ by
        simp only [Matrix.mulVec, dotProduct]
        simp_rw [hconst _ (IndepSet.empty G), ← Finset.sum_mul,
          (G.isStochasticMatrix_mvGlauberMatrix w).row_sum X, one_mul]
      rw [hrow I, hrow J, sub_self, abs_zero]
      exact mul_nonneg (pow_nonneg hc_nn _) (weightedIndepDist_nonneg (fun v ↦ (hf v).le) I J)
    · have hct_pos : 0 < c ^ t := lt_of_le_of_ne (pow_nonneg hc_nn t) (Ne.symm hct)
      have hscaled : ∀ A B, |(c ^ t)⁻¹ * g A - (c ^ t)⁻¹ * g B| ≤ weightedIndepDist f A B :=
        fun A B ↦ by
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hct_pos)]
          exact (mul_le_mul_of_nonneg_left (ih A B) (inv_nonneg.mpr hct_pos.le)).trans_eq
            (inv_mul_cancel_left₀ hct_pos.ne' _)
      have hstep := abs_mvGlauberMatrix_mulVec_sub_le_of_strictDobrushin hf hDob hscaled I J
      have hlin : ∀ X, (G.mvGlauberMatrix w *ᵥ (fun A ↦ (c ^ t)⁻¹ * g A)) X =
          (c ^ t)⁻¹ * (G.mvGlauberMatrix w *ᵥ g) X := fun X ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ ↦ by ring
      rw [hlin I, hlin J, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hct_pos)] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep hct_pos.le
      rw [mul_inv_cancel_left₀ hct_pos.ne'] at hmul; simpa [pow_succ, mul_assoc] using hmul

/-- Total-variation contraction of `G.mvGlauberMatrix w` under the strict weighted Dobrushin
condition. -/
theorem tvDistVec_mvGlauberMatrix_pow_le_of_strictDobrushin [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η f_min : ℝ}
    (hη1 : η ≤ 1) (hf : ∀ v, 0 < f v) (hfmin_pos : 0 < f_min) (hfmin : ∀ v, f_min ≤ f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    (I : G.IndepSet) (t : ℕ) :
    ProbabilityTheory.tvDistVec ((Pi.single I (1 : ℝ)) ᵥ* (G.mvGlauberMatrix w) ^ t)
        (G.mvHardCoreGibbs w) ≤
      (1 - η / (Fintype.card V : ℝ)) ^ t * ((∑ v : V, f v) / f_min) := by
  set P := G.mvGlauberMatrix w; set π := G.mvHardCoreGibbs w
  set μ := Pi.single I (1 : ℝ) ᵥ* P ^ t
  have hπ_prob : ProbabilityTheory.IsProbDist π := G.isProbDist_mvHardCoreGibbs w
  have hπ_stat : ProbabilityTheory.IsStationaryMeasure (P ^ t) π :=
    (G.isStationaryMeasure_mvGlauberMatrix w).pow t
  have hμ_prob : ProbabilityTheory.IsProbDist μ :=
    ((G.isStochasticMatrix_mvGlauberMatrix w).pow t).vecMul_isProbDist
      (ProbabilityTheory.isProbDist_pi_single I)
  rw [ProbabilityTheory.tvDistVec_eq_sup' (hμ_prob.sum_eq_one.trans hπ_prob.sum_eq_one.symm)]
  refine Finset.sup'_le _ _ fun A _ ↦ ?_
  let hA : G.IndepSet → ℝ := fun X ↦ if X ∈ A then f_min else 0
  have hLip : ∀ X Y, |hA X - hA Y| ≤ weightedIndepDist f X Y := fun X Y ↦ by
    by_cases hXY : X = Y
    · subst hXY; simp [weightedIndepDist_self]
    · exact (show |hA X - hA Y| ≤ f_min by
        dsimp only [hA]; split_ifs <;> simp [abs_of_pos hfmin_pos, hfmin_pos.le]).trans
        (min_le_weightedIndepDist_of_ne (fun v ↦ (hf v).le) hfmin hXY)
  have hdiff : ∑ X ∈ A, (μ X - π X) =
      f_min⁻¹ * ∑ J : G.IndepSet, π J * (((P ^ t) *ᵥ hA) I - ((P ^ t) *ᵥ hA) J) := by
    have h1 : f_min * ∑ X ∈ A, (μ X - π X) =
        ∑ X : G.IndepSet, μ X * hA X - ∑ X : G.IndepSet, π X * hA X := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.univ_inter A,
        ← Finset.sum_ite_mem Finset.univ A]
      exact Finset.sum_congr rfl fun X _ ↦ by dsimp only [hA]; split_ifs <;> ring
    have h2 : ∑ X : G.IndepSet, μ X * hA X = ((P ^ t) *ᵥ hA) I := by
      simp [μ, Matrix.mulVec, dotProduct]
    have h3 : ∑ X : G.IndepSet, π X * hA X = ∑ J : G.IndepSet, π J * ((P ^ t) *ᵥ hA) J := by
      have hst : ∀ X, π X = ∑ J : G.IndepSet, π J * (P ^ t) J X :=
        fun X ↦ (congrFun hπ_stat X).symm
      calc ∑ X : G.IndepSet, π X * hA X
          = ∑ X : G.IndepSet, (∑ J : G.IndepSet, π J * (P ^ t) J X) * hA X :=
            Finset.sum_congr rfl fun X _ ↦ by rw [hst X]
        _ = ∑ J : G.IndepSet, ∑ X : G.IndepSet, π J * ((P ^ t) J X * hA X) := by
            simp_rw [Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
        _ = ∑ J : G.IndepSet, π J * ((P ^ t) *ᵥ hA) J := Finset.sum_congr rfl fun J _ ↦ by
            simp only [← Finset.mul_sum, Matrix.mulVec, dotProduct]
    have h4 : ((P ^ t) *ᵥ hA) I - ∑ J : G.IndepSet, π J * ((P ^ t) *ᵥ hA) J =
        ∑ J : G.IndepSet, π J * (((P ^ t) *ᵥ hA) I - ((P ^ t) *ᵥ hA) J) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_prob.sum_eq_one, one_mul]
    exact (eq_inv_mul_iff_mul_eq₀ hfmin_pos.ne').mpr (by rw [h1, h2, h3, h4])
  have hc_nn : 0 ≤ 1 - η / (Fintype.card V : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have : η / (Fintype.card V : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (hη1.trans h1); linarith
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hfmin_pos)]
  have hsum_le :
      |∑ J : G.IndepSet, π J * (((P ^ t) *ᵥ hA) I - ((P ^ t) *ᵥ hA) J)| ≤
        ∑ J : G.IndepSet, π J * ((1 - η / (Fintype.card V : ℝ)) ^ t * ∑ v : V, f v) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hπ_prob.nonneg J)]
    exact mul_le_mul_of_nonneg_left
      ((abs_mvGlauberMatrix_pow_mulVec_sub_le_of_strictDobrushin hη1 hf hDob hLip t I J).trans
        (mul_le_mul_of_nonneg_left (weightedIndepDist_le_sum (fun v ↦ (hf v).le) I J)
          (pow_nonneg hc_nn t))) (hπ_prob.nonneg J)
  calc
    f_min⁻¹ * |∑ J : G.IndepSet, π J * (((P ^ t) *ᵥ hA) I - ((P ^ t) *ᵥ hA) J)|
      ≤ f_min⁻¹ *
          ∑ J : G.IndepSet, π J * ((1 - η / (Fintype.card V : ℝ)) ^ t * ∑ v : V, f v) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hfmin_pos.le)
    _ = f_min⁻¹ *
          ((∑ J : G.IndepSet, π J) * ((1 - η / (Fintype.card V : ℝ)) ^ t * ∑ v : V, f v)) := by
      rw [← Finset.sum_mul]
    _ = (1 - η / (Fintype.card V : ℝ)) ^ t * ((∑ v : V, f v) / f_min) := by
      rw [hπ_prob.sum_eq_one, one_mul]; ring

/-- Logarithmic mixing-time upper bound for `G.mvGlauberMatrix w` under the strict weighted
Dobrushin condition. -/
theorem mixingTime_mvGlauberMatrix_le_of_strictDobrushin [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → ℝ≥0} {f : V → ℝ} {η f_min ε : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hf : ∀ v, 0 < f v) (hfmin_pos : 0 < f_min)
    (hfmin : ∀ v, f_min ≤ f v)
    (hDob : ∀ v : V,
      ∑ u ∈ G.neighborFinset v, f u * ((w u : ℝ) / (1 + (w u : ℝ))) ≤ (1 - η) * f v)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Matrix.mixingTime (G.mvGlauberMatrix w) (G.mvHardCoreGibbs w) ε : ℝ) ≤
      ((Fintype.card V : ℝ) / η) * Real.log ((∑ v : V, f v) / (f_min * ε)) + 1 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsum_ge : f_min ≤ ∑ v : V, f v :=
    (hfmin v₀).trans (Finset.single_le_sum (fun v _ ↦ (hf v).le) (Finset.mem_univ v₀))
  have hsum_pos : 0 < ∑ v : V, f v := lt_of_lt_of_le hfmin_pos hsum_ge
  set R : ℝ := ((Fintype.card V : ℝ) / η) * Real.log ((∑ v : V, f v) / (f_min * ε))
  have hR_nn : 0 ≤ R := mul_nonneg (div_nonneg hcard_pos.le hη0.le)
    (Real.log_nonneg ((one_le_div (mul_pos hfmin_pos hε0)).mpr (by nlinarith)))
  set t : ℕ := Nat.ceil R
  have hc_nn : 0 ≤ 1 - η / (Fintype.card V : ℝ) := by
    have : η / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hcard_pos).mpr (hη1.trans hcard1); linarith
  have hpow_le : (1 - η / (Fintype.card V : ℝ)) ^ t ≤ (f_min * ε) / (∑ v : V, f v) := by
    have h1 : (1 - η / (Fintype.card V : ℝ)) ^ t ≤
        Real.exp ((t : ℝ) * -(η / (Fintype.card V : ℝ))) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hc_nn
        (by linarith [Real.add_one_le_exp (-(η / (Fintype.card V : ℝ)))]) t
    have hmul : (η / (Fintype.card V : ℝ)) * R = Real.log ((∑ v : V, f v) / (f_min * ε)) := by
      dsimp only [R]; field_simp [hη0.ne', hcard_pos.ne']
    have hexp := Real.exp_le_exp.mpr (show (t : ℝ) * -(η / (Fintype.card V : ℝ)) ≤
        -Real.log ((∑ v : V, f v) / (f_min * ε)) by
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil R) (div_nonneg hη0.le hcard_pos.le); linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos hsum_pos (mul_pos hfmin_pos hε0)), inv_div] at hexp
    exact h1.trans hexp
  have hmax : (G.mvGlauberMatrix w).maxTvDist (G.mvHardCoreGibbs w) t ≤ ε := by
    have : Nonempty G.IndepSet := ⟨IndepSet.empty G⟩
    rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le _ _ fun I _ ↦ ?_
    rw [← show Pi.single I (1 : ℝ) ᵥ* (G.mvGlauberMatrix w) ^ t =
        ((G.mvGlauberMatrix w) ^ t) I by ext J; simp]
    exact (tvDistVec_mvGlauberMatrix_pow_le_of_strictDobrushin
        hη1 hf hfmin_pos hfmin hDob I t).trans
      ((mul_le_mul_of_nonneg_right hpow_le (div_nonneg hsum_pos.le hfmin_pos.le)).trans_eq
        (by field_simp [hfmin_pos.ne', hsum_pos.ne']))
  exact (Nat.cast_le.mpr (Matrix.mixingTime_le_of_le hmax)).trans (Nat.ceil_lt_add_one hR_nn).le

/-! #### Unconditional Doeblin convergence for `mvGlauberMatrix` -/

private def indepSdiff [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) (s : Finset V) :
    G.IndepSet :=
  ⟨I.val \ s, I.property.mono (by simp only [Finset.coe_subset]; exact Finset.sdiff_subset)⟩

private lemma mvGlauberMatrix_pow_empty_ge [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ I : G.IndepSet,
      δ ≤ ((G.mvGlauberMatrix w) ^ Fintype.card V) I (IndepSet.empty G) := by
  have herase : ∀ (I : G.IndepSet) (v : V),
      (Fintype.card V : ℝ)⁻¹ * (1 / (1 + (w v : ℝ))) ≤ G.mvGlauberMatrix w I (I.erase v) := by
    intro I v; rw [mvGlauberMatrix_apply]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let g : V → ℝ := fun u ↦
      (if I.occupy u = I.erase v then (w u : ℝ) / (1 + (w u : ℝ)) else 0) +
      (if I.erase u = I.erase v then 1 / (1 + (w u : ℝ)) else 0)
    exact (show 1 / (1 + (w v : ℝ)) ≤ g v by
        dsimp only [g]
        simp only [↓reduceIte, le_add_iff_nonneg_left]
        split_ifs <;> positivity).trans
      (Finset.single_le_sum (f := g)
        (fun u _ ↦ add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
        (Finset.mem_univ v))
  have hstep : ∀ s : Finset V, ∀ I : G.IndepSet,
      (∏ v ∈ s, ((Fintype.card V : ℝ)⁻¹ * (1 / (1 + (w v : ℝ))))) ≤
        ((G.mvGlauberMatrix w) ^ s.card) I (indepSdiff I s) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro I; simp [show indepSdiff I ∅ = I from Subtype.ext (by simp [indepSdiff])]
    | @insert a s ha ih =>
      intro I
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', Matrix.mul_apply]
      have hsdiff : indepSdiff (I.erase a) s = indepSdiff I (insert a s) := Subtype.ext (by
        ext x; simp [indepSdiff, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto)
      have hP := G.isStochasticMatrix_mvGlauberMatrix w
      exact (mul_le_mul (herase I a) (hsdiff ▸ ih (I.erase a))
        (Finset.prod_nonneg fun v _ ↦ by positivity) (hP.nonneg I _)).trans
        (Finset.single_le_sum (fun K _ ↦ mul_nonneg (hP.nonneg I K) ((hP.pow s.card).nonneg K _))
          (Finset.mem_univ (I.erase a)))
  set δ₀ := ∏ v : V, ((Fintype.card V : ℝ)⁻¹ * (1 / (1 + (w v : ℝ))))
  have hδ₀ : 0 < δ₀ := Finset.prod_pos fun v _ ↦ by positivity
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun I ↦ (min_le_left _ _).trans ?_⟩
  simpa [δ₀, Finset.card_univ, show indepSdiff I Finset.univ = IndepSet.empty G from
    Subtype.ext (by simp [indepSdiff])] using hstep Finset.univ I

private lemma tvDistVec_vecMul_le_of_doeblin {S : Type*} [Fintype S]
    {Q : Matrix S S ℝ} (hQ : ProbabilityTheory.IsStochasticMatrix Q)
    {s₀ : S} {δ : ℝ} (hδ1 : δ < 1) (hminor : ∀ x : S, δ ≤ Q x s₀)
    {μ ν : S → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) (hν : ProbabilityTheory.IsProbDist ν) :
    ProbabilityTheory.tvDistVec (μ ᵥ* Q) (ν ᵥ* Q) ≤
      (1 - δ) * ProbabilityTheory.tvDistVec μ ν := by
  classical
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let R : Matrix S S ℝ := Matrix.of fun x y ↦ (Q x y - if y = s₀ then δ else 0) / (1 - δ)
  have hR : ProbabilityTheory.IsStochasticMatrix R := by
    refine ⟨fun x y ↦ div_nonneg ?_ h1δ.le, fun x ↦ ?_⟩
    · split_ifs with hy
      · subst hy; linarith [hminor x]
      · linarith [hQ.nonneg x y]
    · simp only [R, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib, hQ.row_sum x,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact div_self h1δ.ne'
  have hsub : ∀ ρ : S → ℝ, ProbabilityTheory.IsProbDist ρ → ∀ y : S,
      (ρ ᵥ* R) y = ((ρ ᵥ* Q) y - if y = s₀ then δ else 0) / (1 - δ) := fun ρ hρ y ↦ by
    simp only [Matrix.vecMul, dotProduct, R, Matrix.of_apply]
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hρ.sum_eq_one, one_mul]
  have hdiff : ∀ y : S, (μ ᵥ* Q) y - (ν ᵥ* Q) y = (1 - δ) * ((μ ᵥ* R) y - (ν ᵥ* R) y) :=
    fun y ↦ by rw [hsub μ hμ y, hsub ν hν y]; field_simp [h1δ.ne']; ring
  have htv : ProbabilityTheory.tvDistVec (μ ᵥ* Q) (ν ᵥ* Q) =
      (1 - δ) * ProbabilityTheory.tvDistVec (μ ᵥ* R) (ν ᵥ* R) := by
    simp only [ProbabilityTheory.tvDistVec_apply, hdiff, abs_mul, abs_of_pos h1δ,
      ← Finset.mul_sum]
    ring
  rw [htv]; exact mul_le_mul_of_nonneg_left (hR.tvDistVec_vecMul_le μ ν) h1δ.le

/-- For every finite simple graph `G`, every activity profile `w`, and every `ε > 0`, the
multivariate hard-core Glauber chain converges to `G.mvHardCoreGibbs w` in finite time. -/
theorem exists_maxTvDist_mvGlauberMatrix_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, (G.mvGlauberMatrix w).maxTvDist (G.mvHardCoreGibbs w) t ≤ ε := by
  by_cases hE : IsEmpty V
  · refine ⟨0, Matrix.maxTvDist_le_of_forall hε.le fun ν hν ↦ ?_⟩
    have : Subsingleton G.IndepSet := ⟨fun I J ↦ Subtype.ext (by ext v; exact hE.elim v)⟩
    have heq : ν ᵥ* (G.mvGlauberMatrix w) ^ 0 = G.mvHardCoreGibbs w := by
      ext I
      have h1 : ν I = 1 := by simpa [Fintype.sum_subsingleton _ I] using hν.sum_eq_one
      have h2 : G.mvHardCoreGibbs w I = 1 := by
        simpa [Fintype.sum_subsingleton _ I] using (G.isProbDist_mvHardCoreGibbs w).sum_eq_one
      rw [pow_zero, Matrix.vecMul_one, h1, h2]
    rw [heq, ProbabilityTheory.tvDistVec_self]; exact hε.le
  · have : Nonempty V := not_isEmpty_iff.mp hE
    obtain ⟨δ, hδ0, hδ1, hminor⟩ := mvGlauberMatrix_pow_empty_ge G w
    set n := Fintype.card V; set P := G.mvGlauberMatrix w; set π := G.mvHardCoreGibbs w
    have hP_st : ProbabilityTheory.IsStochasticMatrix P := G.isStochasticMatrix_mvGlauberMatrix w
    have hπ_stat : ProbabilityTheory.IsStationaryMeasure P π :=
      G.isStationaryMeasure_mvGlauberMatrix w
    have hπ_prob : ProbabilityTheory.IsProbDist π := G.isProbDist_mvHardCoreGibbs w
    have hdecay : ∀ k : ℕ, ∀ ν : G.IndepSet → ℝ, ProbabilityTheory.IsProbDist ν →
        ProbabilityTheory.tvDistVec (ν ᵥ* P ^ (k * n)) π ≤ (1 - δ) ^ k := by
      intro k; induction k with
      | zero => intro ν hν; simpa using ProbabilityTheory.tvDistVec_le_one hν hπ_prob
      | succ k ih =>
        intro ν hν; rw [Nat.succ_mul, pow_add, ← Matrix.vecMul_vecMul]
        conv_lhs => rw [← (hπ_stat.pow n)]
        exact (tvDistVec_vecMul_le_of_doeblin (hP_st.pow n) hδ1 hminor
          ((hP_st.pow (k * n)).vecMul_isProbDist hν) hπ_prob).trans
          ((mul_le_mul_of_nonneg_left (ih ν hν) (by linarith)).trans_eq (pow_succ' _ _).symm)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - δ) (by linarith))) ε hε
    have hk_le : (1 - δ) ^ k ≤ ε := by
      have h := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) k)] at h; exact h.le
    exact ⟨k * n, Matrix.maxTvDist_le_of_forall hε.le fun ν hν ↦ (hdecay k ν hν).trans hk_le⟩

end WeightedDist

/-! ### 2. Prefix Subgraphs and Self-Reducibility Telescoping Identity -/

section SelfReducibility

/-- Induced subgraph of `G : SimpleGraph (Fin n)` on the first `k` vertices (`k ≤ n`). -/
def prefixSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n) :
    SimpleGraph (Fin k) where
  Adj i j := G.Adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Adjacency characterization of `prefixSubgraph`. -/
@[simp, grind =]
theorem prefixSubgraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k ≤ n) (i j : Fin k) :
    (G.prefixSubgraph k hk).Adj i j ↔
      G.Adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by rfl

/-- Decidability of adjacency on `G.prefixSubgraph k hk` inherited from `G`. -/
instance instDecidableRelPrefixSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (hk : k ≤ n) : DecidableRel (G.prefixSubgraph k hk).Adj := fun i j ↦
  decidable_of_iff (G.Adj ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
    (prefixSubgraph_adj G k hk i j).symm

/-- Taking the full prefix `k = n` recovers `G`. -/
@[simp]
theorem prefixSubgraph_self {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.prefixSubgraph n le_rfl = G := by ext i j; simp [prefixSubgraph_adj]

/-- Restriction of a vertex weight function `w : Fin n → ℝ≥0` to the first `k` vertices. -/
def prefixWeight {n : ℕ} (w : Fin n → ℝ≥0) (k : ℕ) (hk : k ≤ n) : Fin k → ℝ≥0 :=
  fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Unapplied unfolding identity for `prefixWeight`. -/
theorem prefixWeight_def {n : ℕ} (w : Fin n → ℝ≥0) (k : ℕ) (hk : k ≤ n) :
    prefixWeight w k hk = fun i ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by rfl

/-- Applied unfolding identity for `prefixWeight`. -/
@[simp, grind =]
theorem prefixWeight_apply {n : ℕ} (w : Fin n → ℝ≥0) (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    prefixWeight w k hk i = w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by rfl

/-- Restricting `w` to the full prefix `k = n` recovers `w`. -/
@[simp]
theorem prefixWeight_self {n : ℕ} (w : Fin n → ℝ≥0) : prefixWeight w n le_rfl = w := by
  ext i; simp

/-- Marginal probability under the multivariate hard-core Gibbs distribution that vertex `v` is
unoccupied (`v ∉ I`). -/
noncomputable def marginalEmptyProb {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) : ℝ :=
  ∑ I : G.IndepSet with v ∉ I.val, G.mvHardCoreGibbs w I

/-- Unfolding identity for `marginalEmptyProb`. -/
theorem marginalEmptyProb_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) :
    G.marginalEmptyProb w v = ∑ I : G.IndepSet with v ∉ I.val, G.mvHardCoreGibbs w I := by rfl

/-- Marginal emptiness probability is nonnegative. -/
theorem marginalEmptyProb_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) : 0 ≤ G.marginalEmptyProb w v := by
  rw [marginalEmptyProb_def]; exact Finset.sum_nonneg fun I _ ↦ G.mvHardCoreGibbs_nonneg w I

/-- Marginal emptiness probability is at most `1`. -/
theorem marginalEmptyProb_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) : G.marginalEmptyProb w v ≤ 1 := by
  rw [marginalEmptyProb_def, ← (G.isProbDist_mvHardCoreGibbs w).sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun I _ _ ↦
    G.mvHardCoreGibbs_nonneg w I

/-- Every vertex is unoccupied with marginal probability at least `1 / (1 + w v)`. -/
theorem one_div_one_add_le_marginalEmptyProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) :
    1 / (1 + (w v : ℝ)) ≤ G.marginalEmptyProb w v := by
  set S₀ : Finset G.IndepSet := Finset.univ.filter fun I : G.IndepSet ↦ v ∉ I.val
  set S₁ : Finset G.IndepSet := Finset.univ.filter fun I : G.IndepSet ↦ v ∈ I.val
  have hpart : ∑ I ∈ S₀, G.mvHardCoreGibbs w I + ∑ I ∈ S₁, G.mvHardCoreGibbs w I = 1 := by
    rw [← (G.isProbDist_mvHardCoreGibbs w).sum_eq_one, add_comm]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : G.IndepSet ↦ v ∈ I.val) _
  have hS1_le : ∑ I ∈ S₁, G.mvHardCoreGibbs w I ≤ (w v : ℝ) * ∑ I ∈ S₀, G.mvHardCoreGibbs w I := by
    have hmap : ∑ I ∈ S₁, G.mvHardCoreGibbs w I =
        (w v : ℝ) * ∑ I ∈ S₁, G.mvHardCoreGibbs w (I.erase v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [mvHardCoreGibbs_apply, mvHardCoreGibbs_apply]
      have hw := congrArg ((↑) : ℝ≥0 → ℝ) (mvHardCoreWeight_eq_erase_mul w I v)
      simp only [(Finset.mem_filter.mp hI).2, ↓reduceIte, NNReal.coe_mul] at hw; rw [hw]; ring
    have hinj : Set.InjOn (fun I : G.IndepSet ↦ I.erase v) (S₁ : Set G.IndepSet) :=
      fun I hI J hJ hIJ ↦ Subtype.ext (by
        have hv : I.val.erase v = J.val.erase v := by
          simpa [IndepSet.erase_val] using congrArg Subtype.val hIJ
        rw [← Finset.insert_erase (Finset.mem_filter.mp hI).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hJ).2, hv])
    rw [hmap, ← Finset.sum_image hinj]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun J hJ ↦ by obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hJ; simp [S₀])
      fun I _ _ ↦ G.mvHardCoreGibbs_nonneg w I) (NNReal.coe_nonneg _)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + (w v : ℝ)), marginalEmptyProb_def]
  change 1 ≤ (∑ I ∈ S₀, G.mvHardCoreGibbs w I) * (1 + (w v : ℝ)); nlinarith

/-- Every vertex has strictly positive marginal emptiness probability. -/
theorem marginalEmptyProb_pos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) : 0 < G.marginalEmptyProb w v :=
  lt_of_lt_of_le (by positivity) (G.one_div_one_add_le_marginalEmptyProb w v)

/-- The marginal probability that the last vertex `k` of the `(k + 1)`-vertex prefix is unoccupied
equals the ratio `Z_{G_k}(w_k) / Z_{G_{k+1}}(w_{k+1})`. -/
theorem marginalEmptyProb_prefix_eq_div {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → ℝ≥0) {k : ℕ} (hk : k < n) :
    (G.prefixSubgraph (k + 1) (Nat.succ_le_of_lt hk)).marginalEmptyProb
        (prefixWeight w (k + 1) (Nat.succ_le_of_lt hk)) ⟨k, Nat.lt_succ_self k⟩ =
      ((G.prefixSubgraph k hk.le).mvHardCorePartition (prefixWeight w k hk.le) : ℝ) /
        ((G.prefixSubgraph (k + 1) (Nat.succ_le_of_lt hk)).mvHardCorePartition
          (prefixWeight w (k + 1) (Nat.succ_le_of_lt hk)) : ℝ) := by
  set Gk := G.prefixSubgraph k hk.le
  set Gk1 := G.prefixSubgraph (k + 1) (Nat.succ_le_of_lt hk)
  set wk := prefixWeight w k hk.le
  set wk1 := prefixWeight w (k + 1) (Nat.succ_le_of_lt hk)
  set last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  rw [marginalEmptyProb_def]; simp_rw [mvHardCoreGibbs_apply, ← Finset.sum_div]; congr 1
  rw [mvHardCorePartition_def, NNReal.coe_sum]
  let emb : Gk.IndepSet ↪ Gk1.IndepSet :=
    ⟨fun I ↦ ⟨I.val.map Fin.castSuccEmb, fun x hx y hy hxy ha ↦ by
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
      exact I.property hi hj (fun h ↦ hxy (congrArg Fin.castSuccEmb h)) ha⟩,
     fun I J hIJ ↦ Subtype.ext (Finset.map_injective Fin.castSuccEmb (Subtype.mk.inj hIJ))⟩
  have hrange : (Finset.univ : Finset Gk.IndepSet).map emb =
      Finset.univ.filter fun J : Gk1.IndepSet ↦ last ∉ J.val := by
    ext J; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨I, hI⟩ hmem ↦ ?_, fun hnot ↦ ?_⟩
    · subst hI; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      have := congrArg Fin.val hi; dsimp [last] at this; omega
    · let s : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.castSucc ∈ J.val
      refine ⟨⟨s, fun i hi j hj hij ha ↦ by
        simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact J.property hi hj (fun h ↦ hij (Fin.castSucc_injective k h)) ha⟩, Subtype.ext ?_⟩
      change s.map Fin.castSuccEmb = J.val; ext x; rw [Finset.mem_map]
      refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (Finset.mem_filter.mp hi).2, fun hx ↦ ?_⟩
      have hne : x ≠ last := fun h ↦ hnot (h ▸ hx)
      exact ⟨⟨x.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun h ↦ hne (Fin.ext h))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.castSucc] using hx⟩, Fin.ext rfl⟩
  rw [← hrange, Finset.sum_map]
  refine Finset.sum_congr rfl fun I _ ↦ by
    rw [mvHardCoreWeight_def, mvHardCoreWeight_def, NNReal.coe_prod, NNReal.coe_prod]
    exact Finset.prod_map I.val Fin.castSuccEmb (fun x ↦ (wk1 x : ℝ))

/-- Self-reducibility telescoping product identity: the multivariate hard-core partition function
equals the product of inverse prefix marginal emptiness probabilities. -/
theorem mvHardCorePartition_eq_prod_inv_marginalEmpty {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → ℝ≥0) :
    (G.mvHardCorePartition w : ℝ) =
      ∏ k : Fin n,
        ((G.prefixSubgraph (k.val + 1) k.isLt).marginalEmptyProb
          (prefixWeight w (k.val + 1) k.isLt) ⟨k.val, Nat.lt_succ_self _⟩)⁻¹ := by
  have hrec : ∀ (m : ℕ) (hm : m ≤ n),
      ((G.prefixSubgraph m hm).mvHardCorePartition (prefixWeight w m hm) : ℝ) =
        ∏ k : Fin m,
          ((G.prefixSubgraph (k.val + 1) (lt_of_lt_of_le k.isLt hm)).marginalEmptyProb
            (prefixWeight w (k.val + 1) (lt_of_lt_of_le k.isLt hm))
            ⟨k.val, Nat.lt_succ_self _⟩)⁻¹ := by
    intro m; induction m with
    | zero =>
      intro hm; rw [Finset.prod_eq_one (fun k _ ↦ Fin.elim0 k), mvHardCorePartition_def]
      have huniv : (Finset.univ : Finset (G.prefixSubgraph 0 hm).IndepSet) =
          {IndepSet.empty (G.prefixSubgraph 0 hm)} := by
        ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (by ext x; exact Fin.elim0 x)
      rw [huniv, Finset.sum_singleton, mvHardCoreWeight_empty]; norm_num
    | succ m ih =>
      intro hm; rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hm),
        marginalEmptyProb_prefix_eq_div G w (lt_of_lt_of_le (Nat.lt_succ_self m) hm), inv_div]
      exact (mul_div_cancel₀ _ (NNReal.coe_pos.mpr (mvHardCorePartition_pos _ _)).ne').symm
  simpa [prefixSubgraph_self, prefixWeight_self] using hrec n le_rfl

end SelfReducibility

end SimpleGraph
