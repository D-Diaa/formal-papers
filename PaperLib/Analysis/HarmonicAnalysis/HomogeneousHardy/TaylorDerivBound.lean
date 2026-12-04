module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.WhitneyPartition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PaperLib.Analysis.MetricMeasure.MaximalFunction

/-!
# Homogeneous Taylor Derivative Bounds and Whitney Marcinkiewicz Integrals

This module provides three analytical tools for the Folland–Stein Calderón–Zygmund decomposition on
the CR Heisenberg group $\mathbb{H}^n$:

1. Iterated Euclidean derivative estimates for dilated homogeneous Taylor remainders
   (`PaperLib.CRHeisenberg.exists_iteratedFDeriv_taylorRem_dilation_bound`),
2. Re-centered Schwartz pairing bounds controlled by the grand maximal function
   (`PaperLib.CRHeisenberg.recenterSchwartz`,
   `PaperLib.CRHeisenberg.enorm_apply_le_grandMaximalFn`), and
3. $L^1$ and $L^2$ bounds for Whitney Marcinkiewicz tail sums
   (`PaperLib.CRHeisenberg.whitneyTailSum`,
   `PaperLib.CRHeisenberg.lintegral_whitneyTailSum_le`,
   `PaperLib.CRHeisenberg.lintegral_whitneyTailSum_sq_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes **28**,
  Princeton University Press, Princeton, NJ, 1982, Chapters 1 & 3,
  `doi:10.1515/9780691222455`.
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series **43**, Princeton University Press, Princeton, NJ,
  1993, Chapter III §2, `doi:10.1515/9781400883929`.

## Tags

Heisenberg group, homogeneous Taylor remainder, grand maximal function, Marcinkiewicz integral
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

/-! ### 1. Iterated Derivative Bounds for Dilated Homogeneous Taylor Remainders -/

section TaylorDeriv

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

private def eBasis (n : ℕ) (j : Fin (2 * n + 1)) : Euc n :=
  EuclideanSpace.single j (1 : ℝ)

private lemma norm_eBasis (n : ℕ) (j : Fin (2 * n + 1)) : ‖eBasis n j‖ = 1 := by
  simp [eBasis, EuclideanSpace.single, PiLp.norm_single]

private lemma coordHomogWeight_pos' (n : ℕ) (i : Fin (2 * n + 1)) :
    1 ≤ coordHomogWeight n i := by
  rw [show coordHomogWeight n i = if i = Fin.last (2 * n) then 2 else 1 from rfl]
  split_ifs <;> norm_num

private lemma dilationCLM_eBasis (n : ℕ) (ε : ℝ) (j : Fin (2 * n + 1)) :
    dilationCLM n ε (eBasis n j) = (ε ^ coordHomogWeight n j) • eBasis n j := by
  ext i
  rw [dilationCLM_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp [eBasis, EuclideanSpace.single]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma opNorm_multilinear_le_sum_basis {n k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Euc n) ℂ) :
    ‖M‖ ≤ ∑ r : Fin k → Fin (2 * n + 1), ‖M (fun m ↦ eBasis n (r m))‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hdec : ∀ m : Fin k, v m = ∑ j : Fin (2 * n + 1), v m j • eBasis n j := fun m ↦ by
    ext i
    change (v m).ofLp i = (∑ j : Fin (2 * n + 1), v m j • eBasis n j).ofLp i
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [eBasis, EuclideanSpace.single]
    · intro j _ hji; simp [eBasis, EuclideanSpace.single, hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hsum : M v = ∑ r : Fin k → Fin (2 * n + 1),
      (∏ m : Fin k, v m (r m)) • M (fun m ↦ eBasis n (r m)) := by
    conv_lhs => rw [show v = fun m ↦ ∑ j : Fin (2 * n + 1), v m j • eBasis n j from funext hdec]
    rw [ContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact M.map_smul_univ (fun m ↦ v m (r m)) (fun m ↦ eBasis n (r m))
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  gcongr with m _
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v m) (r m)

private lemma iteratedFDeriv_append {n : ℕ} {g : Euc n → ℂ} {x : Euc n} :
    ∀ (m k : ℕ), ContDiff ℝ ((m + k : ℕ) : ℕ∞) g →
      ∀ (w : Fin m → Euc n) (v : Fin k → Euc n),
        iteratedFDeriv ℝ m (fun y ↦ iteratedFDeriv ℝ k g y v) x w =
          iteratedFDeriv ℝ (m + k) g x (Fin.append w v)
  | 0, k, _, w, v => by
      rw [iteratedFDeriv_zero_apply]
      have hcast : ∀ (k' : ℕ) (h : k = k') (u : Fin k' → Euc n),
          u = v ∘ Fin.cast h.symm → iteratedFDeriv ℝ k g x v = iteratedFDeriv ℝ k' g x u := by
        rintro _ rfl u rfl; rfl
      exact hcast (0 + k) (Nat.zero_add k).symm (Fin.append w v)
        (by funext i; simp [Fin.append, Fin.addCases])
  | m + 1, k, hg, w, v => by
      have hcd_k : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun y ↦ iteratedFDeriv ℝ k g y v) := by
        have h1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ k g) :=
          hg.iteratedFDeriv_right (by norm_cast)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Euc n) ℂ v).contDiff.comp h1
      have hdiff_m : DifferentiableAt ℝ
          (iteratedFDeriv ℝ m (fun y ↦ iteratedFDeriv ℝ k g y v)) x :=
        (hcd_k.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable
          one_ne_zero x
      rw [hdiff_m.iteratedFDeriv_succ_apply_left']
      have hcongr : (fun y ↦ iteratedFDeriv ℝ m (fun z ↦ iteratedFDeriv ℝ k g z v) y
          (Fin.tail w)) = fun y ↦ iteratedFDeriv ℝ (m + k) g y (Fin.append (Fin.tail w) v) :=
        funext fun y ↦ iteratedFDeriv_append m k (hg.of_le (by norm_cast; omega)) (Fin.tail w) v
      rw [hcongr]
      have hdiff_mk : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + k) g) x :=
        (hg.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable
          one_ne_zero x
      have hsucc := hdiff_mk.iteratedFDeriv_succ_apply_left'
        (m := Fin.cons (w 0) (Fin.append (Fin.tail w) v))
      rw [Fin.cons_zero, Fin.tail_cons] at hsucc
      rw [← hsucc]
      have hcast : m + 1 + k = m + k + 1 := by omega
      have harg : Fin.cons (w 0) (Fin.append (Fin.tail w) v) =
          Fin.append w v ∘ Fin.cast hcast.symm := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero, Function.comp_apply, Fin.append, Fin.addCases]
          simp only [Fin.val_cast, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
          congr 1
        · by_cases hj : j.val < m
          · simp only [Fin.cons_succ, Function.comp_apply, Fin.append, Fin.addCases, hj,
              ↓reduceDIte, Fin.tail, Fin.val_cast, Fin.val_succ, Nat.succ_lt_succ_iff]
            congr 1
          · let r : Fin k := ⟨j.val - m, by omega⟩
            have hj1 : j = Fin.natAdd m r := Fin.ext (by dsimp [r]; omega)
            have hj2 : Fin.cast hcast.symm j.succ = Fin.natAdd (m + 1) r :=
              Fin.ext (by dsimp [r]; omega)
            rw [Fin.cons_succ, Function.comp_apply, hj2, hj1,
              Fin.append_right, Fin.append_right]
      have hcast_eq : ∀ (N' : ℕ) (h : m + k + 1 = N') (u : Fin N' → Euc n),
          Fin.cons (w 0) (Fin.append (Fin.tail w) v) = u ∘ Fin.cast h →
            iteratedFDeriv ℝ (m + k + 1) g x (Fin.cons (w 0) (Fin.append (Fin.tail w) v)) =
              iteratedFDeriv ℝ N' g x u := by
        rintro _ rfl u hu; rw [hu]; rfl
      exact hcast_eq (m + 1 + k) hcast.symm (Fin.append w v) harg

private lemma norm_iteratedFDeriv_eval_basis_le {n m k : ℕ} {g : Euc n → ℂ}
    (hg : ContDiff ℝ ((m + k : ℕ) : ℕ∞) g) (r : Fin k → Fin (2 * n + 1)) (x : Euc n) :
    ‖iteratedFDeriv ℝ m (fun y ↦ iteratedFDeriv ℝ k g y (fun i ↦ eBasis n (r i))) x‖ ≤
      ‖iteratedFDeriv ℝ (m + k) g x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w ↦ ?_
  rw [iteratedFDeriv_append m k hg w (fun i ↦ eBasis n (r i))]
  refine (iteratedFDeriv ℝ (m + k) g x).le_opNorm _ |>.trans_eq ?_
  congr 1
  rw [Fin.prod_univ_add]
  have h1 : ∏ i : Fin k, ‖Fin.append w (fun j ↦ eBasis n (r j)) (Fin.natAdd m i)‖ = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [Fin.append_right, norm_eBasis]
  have h2 : ∏ i : Fin m, ‖Fin.append w (fun j ↦ eBasis n (r j)) (Fin.castAdd k i)‖ =
      ∏ i : Fin m, ‖w i‖ :=
    Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
  rw [h2, h1, mul_one]

private lemma iteratedFDeriv_swap_adj {n : ℕ} {g : Euc n → ℂ} :
    ∀ {k : ℕ}, ContDiff ℝ ((k : ℕ) : ℕ∞) g →
      ∀ (a : Fin k) (ha : a.val + 1 < k) (v : Fin k → Euc n) (x : Euc n),
        iteratedFDeriv ℝ k g x v =
          iteratedFDeriv ℝ k g x (v ∘ Equiv.swap a ⟨a.val + 1, ha⟩)
  | 0, _, a, _, _, _ => a.elim0
  | 1, _, a, ha, _, _ => by omega
  | m + 2, hg, a, ha, v, x => by
      by_cases ha0 : a.val = 0
      · have hstep : ∀ (u : Fin (m + 2) → Euc n),
            iteratedFDeriv ℝ (m + 2) g x u =
              iteratedFDeriv ℝ 2 (fun y ↦ iteratedFDeriv ℝ m g y
                (fun i : Fin m ↦ u ⟨i.val + 2, by omega⟩)) x ![u 0, u 1] := fun u ↦ by
          have h2m : 2 + m = m + 2 := by omega
          have h1 := iteratedFDeriv_append (g := g) (x := x) 2 m
            (by simpa [h2m] using hg) ![u 0, u 1] (fun i : Fin m ↦ u ⟨i.val + 2, by omega⟩)
          rw [h1]
          have hcast_eq : ∀ (N' : ℕ) (h : N' = 2 + m) (u' : Fin N' → Euc n),
              u' = Fin.append ![u 0, u 1] (fun i : Fin m ↦ u ⟨i.val + 2, by omega⟩) ∘
                Fin.cast h →
                iteratedFDeriv ℝ N' g x u' =
                  iteratedFDeriv ℝ (2 + m) g x
                    (Fin.append ![u 0, u 1] (fun i : Fin m ↦ u ⟨i.val + 2, by omega⟩)) := by
            rintro _ rfl u' hu'; rw [hu']; rfl
          refine hcast_eq (m + 2) h2m.symm u (funext fun i ↦ ?_)
          by_cases hi : i.val < 2
          · simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, hi, ↓reduceDIte]
            have h01 : i.val = 0 ∨ i.val = 1 := by omega
            rcases h01 with h0 | h1'
            · have hi0 : i = 0 := Fin.ext h0; subst hi0; rfl
            · have hi1 : i = 1 := Fin.ext h1'; subst hi1; rfl
          · let r : Fin m := ⟨i.val - 2, by omega⟩
            have hi_eq : Fin.cast h2m.symm i = Fin.natAdd 2 r := Fin.ext (by dsimp [r]; omega)
            rw [Function.comp_apply, hi_eq, Fin.append_right]
            exact congrArg u (Fin.ext (by dsimp [r]; omega))
        have ha_eq : a = 0 := Fin.ext ha0
        have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp [ha0])
        have hsw : Equiv.swap a ⟨a.val + 1, ha⟩ = Equiv.swap (0 : Fin (m + 2)) 1 := by
          rw [ha1_eq, ha_eq]
        rw [hsw, hstep v, hstep (v ∘ Equiv.swap 0 1)]
        have htail : (fun i : Fin m ↦ (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) ⟨i.val + 2, by omega⟩) =
            fun i : Fin m ↦ v ⟨i.val + 2, by omega⟩ := by
          ext i
          have hne0 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne1 : (⟨i.val + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [htail]
        have h0 : (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) 0 = v 1 := by simp [Function.comp_apply]
        have h1 : (v ∘ Equiv.swap (0 : Fin (m + 2)) 1) 1 = v 0 := by simp [Function.comp_apply]
        rw [h0, h1]
        have hcd_tail : ContDiff ℝ (2 : ℕ∞)
            (fun y ↦ iteratedFDeriv ℝ m g y (fun i : Fin m ↦ v ⟨i.val + 2, by omega⟩)) := by
          have h1' : ContDiff ℝ (2 : ℕ∞) (iteratedFDeriv ℝ m g) :=
            hg.iteratedFDeriv_right (by norm_cast; omega)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Euc n) ℂ _).contDiff.comp h1'
        have hmin2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞) := by
          simp only [minSmoothness_of_isRCLikeNormedField]; exact le_rfl
        exact ((hcd_tail.contDiffAt (x := x)).isSymmSndFDerivAt hmin2).iteratedFDeriv_cons
      · have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) g) x :=
          (hg.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable one_ne_zero x
        have hg1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g := hg.of_le (by norm_cast; omega)
        let b : Fin (m + 1) := ⟨a.val - 1, by omega⟩
        have hb : b.val + 1 < m + 1 := by dsimp [b]; omega
        have hsucc_b : b.succ = a := Fin.ext (by dsimp [b]; omega)
        have hsucc_b1 : (⟨b.val + 1, hb⟩ : Fin (m + 1)).succ = ⟨a.val + 1, ha⟩ :=
          Fin.ext (by dsimp [b]; omega)
        have hsw : Equiv.swap a ⟨a.val + 1, ha⟩ =
            Equiv.swap b.succ (⟨b.val + 1, hb⟩ : Fin (m + 1)).succ := by
          rw [← hsucc_b1, ← hsucc_b]
        rw [hsw, hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
        have h0eq : (v ∘ Equiv.swap b.succ (⟨b.val + 1, hb⟩ : Fin (m + 1)).succ) 0 = v 0 := by
          rw [Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b).symm (Fin.succ_ne_zero _).symm]
        rw [h0eq]
        have htail_eq : Fin.tail (v ∘ Equiv.swap b.succ (⟨b.val + 1, hb⟩ : Fin (m + 1)).succ) =
            Fin.tail v ∘ Equiv.swap b ⟨b.val + 1, hb⟩ := by
          funext i
          dsimp only [Fin.tail, Function.comp_apply]
          by_cases hi1 : i = b
          · subst hi1; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hi2 : i = ⟨b.val + 1, hb⟩
            · subst hi2; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hs1 : i.succ ≠ b.succ := fun h ↦ hi1 (Fin.succ_injective _ h)
              have hs2 : i.succ ≠ (⟨b.val + 1, hb⟩ : Fin (m + 1)).succ := fun h ↦
                hi2 (Fin.succ_injective _ h)
              rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, Equiv.swap_apply_of_ne_of_ne hs1 hs2]
        rw [htail_eq]
        have hcongr : (fun y ↦ iteratedFDeriv ℝ (m + 1) g y (Fin.tail v)) =
            fun y ↦ iteratedFDeriv ℝ (m + 1) g y (Fin.tail v ∘ Equiv.swap b ⟨b.val + 1, hb⟩) :=
          funext fun y ↦ iteratedFDeriv_swap_adj hg1 b hb (Fin.tail v) y
        rw [hcongr]

private lemma iteratedFDeriv_cons_succAbove {n : ℕ} {g : Euc n → ℂ} {k : ℕ}
    (hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g) (v : Fin (k + 1) → Euc n) (x : Euc n) :
    ∀ a : Fin (k + 1),
      iteratedFDeriv ℝ (k + 1) g x v =
        iteratedFDeriv ℝ (k + 1) g x (Fin.cons (v a) (v ∘ a.succAbove)) := by
  intro a
  induction ha : a.val generalizing a v with
  | zero =>
      have ha0 : a = 0 := Fin.ext ha
      subst ha0
      congr 1; ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  | succ m ih =>
      let a' : Fin (k + 1) := ⟨m, by omega⟩
      have ha' : a'.val + 1 < k + 1 := by dsimp [a']; omega
      have ha_eq : (⟨a'.val + 1, ha'⟩ : Fin (k + 1)) = a := Fin.ext (by dsimp [a']; omega)
      have hswap := iteratedFDeriv_swap_adj hg a' ha' v x
      rw [ha_eq] at hswap
      rw [hswap, ih (v ∘ Equiv.swap a' a) a' rfl]
      congr 1
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [Function.comp_apply, Equiv.swap_apply_left]
      · simp only [Fin.cons_succ, Function.comp_apply]
        by_cases hj : j.val < m
        · have hs1 : a'.succAbove j = ⟨j.val, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < m; exact hj)]; rfl
          have hs2 : a.succAbove j = ⟨j.val, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < a.val; omega)]; rfl
          rw [hs1, hs2]
          have hne1 : (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ a' := fun h ↦ by
            have := congrArg Fin.val h; dsimp [a'] at this; omega
          have hne2 : (⟨j.val, by omega⟩ : Fin (k + 1)) ≠ a := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hjm : j.val = m
          · have hs1 : a'.succAbove j = a := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by change m ≤ j.val; omega)]
              exact Fin.ext (by dsimp; omega)
            have hs2 : a.succAbove j = a' := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < a.val; omega)]
              exact Fin.ext (by dsimp [a']; omega)
            rw [hs1, hs2, Equiv.swap_apply_right]
          · have hs1 : a'.succAbove j = ⟨j.val + 1, by omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by change m ≤ j.val; omega)]; rfl
            have hs2 : a.succAbove j = ⟨j.val + 1, by omega⟩ := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by change a.val ≤ j.val; omega)]; rfl
            rw [hs1, hs2]
            have hne1 : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) ≠ a' := fun h ↦ by
              have := congrArg Fin.val h; dsimp [a'] at this; omega
            have hne2 : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) ≠ a := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private def eucTaylor (n s : ℕ) (g : Euc n → ℂ) (v : Euc n) : ℂ :=
  ∑ k ∈ Finset.range (s + 1),
    ((k.factorial : ℝ)⁻¹ : ℂ) *
      ∑ r : Fin k → Fin (2 * n + 1),
        if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
          (∏ m : Fin k, (v (r m) : ℂ)) *
            iteratedFDeriv ℝ k g 0 (fun m ↦ eBasis n (r m))
        else 0

private lemma eucTaylor_eq_homogTaylorPolyAtOne (n s : ℕ) (F : CRHeisenberg n → ℂ) (v : Euc n) :
    eucTaylor n s (F ∘ (euclidCoords n).symm) v =
      homogTaylorPolyAtOne s F ((euclidCoords n).symm v) := by
  unfold eucTaylor
  rw [homogTaylorPolyAtOne_def]
  simp only [(euclidCoords n).apply_symm_apply]
  rfl

private lemma contDiff_finset_prod_coord (n k : ℕ) (r : Fin k → Fin (2 * n + 1))
    (S : Finset (Fin k)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : Euc n ↦ ∏ m ∈ S, (w (r m) : ℂ)) := by
  induction S using Finset.cons_induction with
  | empty => simpa using (contDiff_const (c := (1 : ℂ)))
  | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (r a)).contDiff).mul ih

private lemma contDiff_eucTaylor (n s : ℕ) (g : Euc n → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (eucTaylor n s g) := by
  unfold eucTaylor
  refine ContDiff.sum fun k _ ↦ contDiff_const.mul (ContDiff.sum fun r _ ↦ ?_)
  split_ifs
  · exact (contDiff_finset_prod_coord n k r Finset.univ).mul contDiff_const
  · exact contDiff_const

private lemma hasFDerivAt_finset_prod_coord (n k : ℕ) (r : Fin k → Fin (2 * n + 1)) (v : Euc n)
    (S : Finset (Fin k)) :
    HasFDerivAt (fun w : Euc n ↦ ∏ m ∈ S, (w (r m) : ℂ))
      (∑ a ∈ S, (∏ m ∈ S.erase a, (v (r m) : ℂ)) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r a)))) v := by
  induction S using Finset.cons_induction with
  | empty => simpa using hasFDerivAt_const (1 : ℂ) v
  | cons b s hb ih =>
      have h1 : HasFDerivAt (fun w : Euc n ↦ (w (r b) : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r b))) v :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r b))).hasFDerivAt
      have hmul := h1.mul ih
      have hfun : (fun w : Euc n ↦ ∏ m ∈ s.cons b hb, (w (r m) : ℂ)) =
          fun w ↦ (w (r b) : ℂ) * ∏ m ∈ s, (w (r m) : ℂ) := funext fun w ↦ Finset.prod_cons hb
      rw [hfun]
      have hL : (∑ a ∈ s.cons b hb, (∏ m ∈ (s.cons b hb).erase a, (v (r m) : ℂ)) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r a)))) =
          (v (r b) : ℂ) • (∑ a ∈ s, (∏ m ∈ s.erase a, (v (r m) : ℂ)) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r a)))) +
          (∏ m ∈ s, (v (r m) : ℂ)) •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r b))) := by
        ext w
        simp only [add_apply, smul_apply, sum_apply,
          Finset.sum_cons, Finset.erase_cons, Finset.mul_sum, smul_eq_mul, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
        rw [Finset.erase_cons_of_ne hb hne.symm, Finset.prod_cons, mul_assoc]
      rw [hL]
      exact hmul

private lemma hasFDerivAt_prod_coord (n k : ℕ) (r : Fin k → Fin (2 * n + 1)) (v : Euc n) :
    HasFDerivAt (fun w : Euc n ↦ ∏ m : Fin k, (w (r m) : ℂ))
      (∑ a : Fin k, (∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ)) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (r a)))) v :=
  hasFDerivAt_finset_prod_coord n k r v Finset.univ

private lemma fderiv_eucTaylor_eBasis (n s : ℕ) {g : Euc n → ℂ}
    (hg : ContDiff ℝ ((s + 1 : ℕ) : ℕ∞) g) (j : Fin (2 * n + 1)) (v : Euc n) :
    fderiv ℝ (eucTaylor n s g) v (eBasis n j) =
      if coordHomogWeight n j ≤ s then
        eucTaylor n (s - coordHomogWeight n j) (fun y ↦ fderiv ℝ g y (eBasis n j)) v
      else 0 := by
  have hfderiv_prod : ∀ (k : ℕ) (r : Fin k → Fin (2 * n + 1)),
      fderiv ℝ (fun w : Euc n ↦ ∏ m : Fin k, (w (r m) : ℂ)) v (eBasis n j) =
        ∑ a : Fin k, if r a = j then ∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ) else 0 := by
    intro k r
    rw [(hasFDerivAt_prod_coord n k r v).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) (r a) (eBasis n j) = (eBasis n j) (r a) := rfl
    rw [hproj]
    dsimp [eBasis, EuclideanSpace.single]
    by_cases h : r a = j
    · simp [h]
    · simp [h]
  have hderiv : fderiv ℝ (eucTaylor n s g) v (eBasis n j) =
      ∑ k ∈ Finset.range (s + 1), ((k.factorial : ℝ)⁻¹ : ℂ) *
        ∑ r : Fin k → Fin (2 * n + 1),
          if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
            (∑ a : Fin k, if r a = j then ∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ) else 0) *
              iteratedFDeriv ℝ k g 0 (fun m ↦ eBasis n (r m))
          else 0 := by
    unfold eucTaylor
    rw [fderiv_fun_sum fun k _ ↦ by
      refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun r _ ↦ ?_) _
      split_ifs
      · exact ((hasFDerivAt_prod_coord n k r v).differentiableAt).mul_const _
      · exact differentiableAt_const _]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_const_mul (DifferentiableAt.fun_sum fun r _ ↦ by
      split_ifs
      · exact ((hasFDerivAt_prod_coord n k r v).differentiableAt).mul_const _
      · exact differentiableAt_const _)]
    simp only [smul_apply, smul_eq_mul]
    congr 1
    rw [fderiv_fun_sum fun r _ ↦ by
      split_ifs
      · exact ((hasFDerivAt_prod_coord n k r v).differentiableAt).mul_const _
      · exact differentiableAt_const _]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs
    · rw [fderiv_mul_const (hasFDerivAt_prod_coord n k r v).differentiableAt]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm, hfderiv_prod]
    · simp
  rw [hderiv, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, Finset.univ_eq_empty,
    Finset.sum_empty, zero_mul, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
  have hterm : ∀ k ∈ Finset.range s,
      (((k + 1).factorial : ℝ)⁻¹ : ℂ) *
        ∑ r : Fin (k + 1) → Fin (2 * n + 1),
          (if (∑ m : Fin (k + 1), coordHomogWeight n (r m)) ≤ s then
            (∑ a : Fin (k + 1), if r a = j then
              ∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ) else 0) *
              iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (r m))
          else 0) =
      if coordHomogWeight n j ≤ s then
        ((k.factorial : ℝ)⁻¹ : ℂ) *
          ∑ r' : Fin k → Fin (2 * n + 1),
            if (∑ m : Fin k, coordHomogWeight n (r' m)) ≤ s - coordHomogWeight n j then
              (∏ m : Fin k, (v (r' m) : ℂ)) *
                iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (eBasis n j)) 0
                  (fun m ↦ eBasis n (r' m))
            else 0
      else 0 := by
    intro k hk
    have hk_lt : k < s := Finset.mem_range.mp hk
    have hstep1 :
        ∑ r : Fin (k + 1) → Fin (2 * n + 1),
          (if (∑ m : Fin (k + 1), coordHomogWeight n (r m)) ≤ s then
            (∑ a : Fin (k + 1), if r a = j then
              ∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ) else 0) *
              iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (r m))
          else 0) =
        ∑ a : Fin (k + 1), ∑ r : Fin (k + 1) → Fin (2 * n + 1),
          if r a = j ∧ (∑ m : Fin (k + 1), coordHomogWeight n (r m)) ≤ s then
            (∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ)) *
              iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (r m))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hwt
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases hra : r a = j <;> simp [hra, hwt]
      · refine (Finset.sum_eq_zero fun a _ ↦ by simp [hwt]).symm
    rw [hstep1]
    have hinner : ∀ a : Fin (k + 1),
        ∑ r : Fin (k + 1) → Fin (2 * n + 1),
          (if r a = j ∧ (∑ m : Fin (k + 1), coordHomogWeight n (r m)) ≤ s then
            (∏ m ∈ Finset.univ.erase a, (v (r m) : ℂ)) *
              iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (r m))
          else 0) =
        if coordHomogWeight n j ≤ s then
          ∑ r' : Fin k → Fin (2 * n + 1),
            if (∑ m : Fin k, coordHomogWeight n (r' m)) ≤ s - coordHomogWeight n j then
              (∏ m : Fin k, (v (r' m) : ℂ)) *
                iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (eBasis n j)) 0
                  (fun m ↦ eBasis n (r' m))
            else 0
        else 0 := by
      intro a
      let ins : Fin (2 * n + 1) → (Fin k → Fin (2 * n + 1)) → (Fin (k + 1) → Fin (2 * n + 1)) :=
        fun c r' ↦ a.insertNth (α := fun _ ↦ Fin (2 * n + 1)) c r'
      have hins_same : ∀ c r', ins c r' a = c := fun c r' ↦ by
        dsimp only [ins]
        exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (2 * n + 1)) a c r'
      have hins_succ : ∀ c r' m, ins c r' (a.succAbove m) = r' m := fun c r' m ↦ by
        dsimp only [ins]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (2 * n + 1)) a c r' m
      let e : (Fin (k + 1) → Fin (2 * n + 1)) ≃
          (Fin (2 * n + 1) × (Fin k → Fin (2 * n + 1))) :=
        { toFun := fun r ↦ (r a, r ∘ a.succAbove)
          invFun := fun p ↦ ins p.1 p.2
          left_inv := fun r ↦ by
            funext i
            refine a.succAboveCases ?_ (fun m ↦ ?_) i
            · exact hins_same _ _
            · exact hins_succ _ _ m
          right_inv := fun ⟨c, r'⟩ ↦ by
            ext
            · exact congrArg Fin.val (hins_same c r')
            · simp [hins_succ] }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · have hwt_eq : ∀ r' : Fin k → Fin (2 * n + 1),
            (∑ m : Fin (k + 1), coordHomogWeight n (ins j r' m)) =
              coordHomogWeight n j + ∑ m : Fin k, coordHomogWeight n (r' m) := fun r' ↦ by
          rw [Fin.sum_univ_succAbove _ a, hins_same]
          simp [hins_succ]
        have hprod_eq : ∀ r' : Fin k → Fin (2 * n + 1),
            (∏ m ∈ Finset.univ.erase a, (v (ins j r' m) : ℂ)) =
              ∏ m : Fin k, (v (r' m) : ℂ) := fun r' ↦ by
          refine (Finset.prod_nbij (fun m ↦ a.succAbove m)
            (fun m _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne a m, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
            (fun b hb ↦ by
              rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1 with ⟨m, rfl⟩
              exact ⟨m, Finset.mem_univ m, rfl⟩)
            (fun m _ ↦ by rw [hins_succ])).symm
        have hderiv_eq : ∀ r' : Fin k → Fin (2 * n + 1),
            iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (ins j r' m)) =
              iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (eBasis n j)) 0
                (fun m ↦ eBasis n (r' m)) := fun r' ↦ by
          have hg_k1 : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) g := hg.of_le (by norm_cast; omega)
          rw [iteratedFDeriv_cons_succAbove hg_k1 _ 0 a]
          simp only [hins_same, Function.comp_def, hins_succ]
          have h1 := iteratedFDeriv_append (g := g) (x := 0) k 1
            (by simpa [Nat.add_comm] using hg_k1) (fun m ↦ eBasis n (r' m)) (fun _ ↦ eBasis n j)
          have hf1 : (fun y ↦ iteratedFDeriv ℝ 1 g y (fun _ ↦ eBasis n j)) =
              fun y ↦ fderiv ℝ g y (eBasis n j) := funext fun y ↦ by
            rw [iteratedFDeriv_one_apply]
          rw [hf1] at h1
          rw [h1]
          have hlast := iteratedFDeriv_cons_succAbove hg_k1
            (Fin.append (fun m ↦ eBasis n (r' m)) (fun _ ↦ eBasis n j)) 0 (Fin.last k)
          rw [hlast]
          congr 1
          funext i
          refine Fin.cases ?_ (fun m ↦ ?_) i
          · simp [Fin.append, Fin.addCases]
          · simp [Fin.succAbove_last, Fin.append, Fin.addCases]
        by_cases hjs : coordHomogWeight n j ≤ s
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hjs).elim]
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          change (if ins j r' a = j ∧ (∑ m : Fin (k + 1), coordHomogWeight n (ins j r' m)) ≤ s then
              (∏ m ∈ Finset.univ.erase a, (v (ins j r' m) : ℂ)) *
                iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (ins j r' m))
            else 0) = _
          simp only [hins_same, true_and, hwt_eq, hprod_eq, hderiv_eq]
          have hiff : coordHomogWeight n j + ∑ m : Fin k, coordHomogWeight n (r' m) ≤ s ↔
              ∑ m : Fin k, coordHomogWeight n (r' m) ≤ s - coordHomogWeight n j := by omega
          simp only [hiff]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hjs h).elim]
          refine Finset.sum_eq_zero fun r' _ ↦ ?_
          change (if ins j r' a = j ∧ (∑ m : Fin (k + 1), coordHomogWeight n (ins j r' m)) ≤ s then
              (∏ m ∈ Finset.univ.erase a, (v (ins j r' m) : ℂ)) *
                iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (ins j r' m))
            else 0) = 0
          simp only [hins_same, true_and, hwt_eq]
          have hnot : ¬ (coordHomogWeight n j + ∑ m : Fin k, coordHomogWeight n (r' m) ≤ s) := by
            omega
          simp [hnot]
      · intro c _ hcj
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        change (if ins c r' a = j ∧ (∑ m : Fin (k + 1), coordHomogWeight n (ins c r' m)) ≤ s then
            (∏ m ∈ Finset.univ.erase a, (v (ins c r' m) : ℂ)) *
              iteratedFDeriv ℝ (k + 1) g 0 (fun m ↦ eBasis n (ins c r' m))
          else 0) = 0
        simp [hins_same, hcj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    simp_rw [hinner]
    by_cases hjs : coordHomogWeight n j ≤ s
    · simp only [hjs, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Nat.factorial_succ, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_inv]
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf : ((k.factorial : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp [hk1, hkf]
    · simp [hjs]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjs : coordHomogWeight n j ≤ s
  · simp only [hjs, ↓reduceIte]
    unfold eucTaylor
    have hsub : s - coordHomogWeight n j + 1 ≤ s := by
      have := coordHomogWeight_pos' n j; omega
    refine (Finset.sum_subset (Finset.range_mono hsub) fun k hk hknot ↦ ?_).symm
    have hge : s - coordHomogWeight n j < k := by
      rw [Finset.mem_range] at hknot; omega
    have h0 : ∑ r' : Fin k → Fin (2 * n + 1),
        (if (∑ m : Fin k, coordHomogWeight n (r' m)) ≤ s - coordHomogWeight n j then
          (∏ m : Fin k, (v (r' m) : ℂ)) *
            iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (eBasis n j)) 0 (fun m ↦ eBasis n (r' m))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      have hge_wt : k ≤ ∑ m : Fin k, coordHomogWeight n (r' m) := by
        calc k = ∑ _m : Fin k, 1 := by simp
          _ ≤ ∑ m : Fin k, coordHomogWeight n (r' m) :=
              Finset.sum_le_sum fun m _ ↦ coordHomogWeight_pos' n (r' m)
      have hnot : ¬ (∑ m : Fin k, coordHomogWeight n (r' m) ≤ s - coordHomogWeight n j) := by omega
      simp [hnot]
    rw [h0, mul_zero]
  · simp [hjs]

private lemma iteratedFDeriv_eucTaylor_basis (n : ℕ) :
    ∀ (k s : ℕ) (g : Euc n → ℂ), ContDiff ℝ ((k + s + 1 : ℕ) : ℕ∞) g →
      ∀ (r : Fin k → Fin (2 * n + 1)) (v : Euc n),
        iteratedFDeriv ℝ k (eucTaylor n s g) v (fun m ↦ eBasis n (r m)) =
          if (∑ m : Fin k, coordHomogWeight n (r m)) ≤ s then
            eucTaylor n (s - ∑ m : Fin k, coordHomogWeight n (r m))
              (fun y ↦ iteratedFDeriv ℝ k g y (fun m ↦ eBasis n (r m))) v
          else 0
  | 0, s, g, _, r, v => by
      simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  | k + 1, s, g, hg, r, v => by
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k (eucTaylor n s g)) v :=
        ((contDiff_eucTaylor n s g).iteratedFDeriv_right (m := 1) (by simp)).differentiable
          one_ne_zero v
      rw [hdiff_k.iteratedFDeriv_succ_apply_left']
      have htail_fn : (fun y ↦ iteratedFDeriv ℝ k (eucTaylor n s g) y
          (Fin.tail (fun m ↦ eBasis n (r m)))) =
          if (∑ m : Fin k, coordHomogWeight n (r m.succ)) ≤ s then
            eucTaylor n (s - ∑ m : Fin k, coordHomogWeight n (r m.succ))
              (fun y ↦ iteratedFDeriv ℝ k g y (fun m ↦ eBasis n (r m.succ)))
          else fun _ ↦ 0 := funext fun y ↦ by
        have h := iteratedFDeriv_eucTaylor_basis n k s g (hg.of_le (by norm_cast; omega))
          (fun m ↦ r m.succ) y
        change iteratedFDeriv ℝ k (eucTaylor n s g) y (fun m ↦ eBasis n (r m.succ)) = _
        rw [h]
        split_ifs <;> rfl
      rw [htail_fn]
      have hsum_split : ∑ m : Fin (k + 1), coordHomogWeight n (r m) =
          coordHomogWeight n (r 0) + ∑ m : Fin k, coordHomogWeight n (r m.succ) :=
        Fin.sum_univ_succ _
      by_cases htail_le : (∑ m : Fin k, coordHomogWeight n (r m.succ)) ≤ s
      · rw [ite_eq_left_iff.mpr fun h ↦ (h htail_le).elim]
        have hcd_tail : ContDiff ℝ ((s - ∑ m : Fin k, coordHomogWeight n (r m.succ) + 1 : ℕ) : ℕ∞)
            (fun y ↦ iteratedFDeriv ℝ k g y (fun m ↦ eBasis n (r m.succ))) := by
          have h1 : ContDiff ℝ ((s - ∑ m : Fin k, coordHomogWeight n (r m.succ) + 1 : ℕ) : ℕ∞)
              (iteratedFDeriv ℝ k g) :=
            hg.iteratedFDeriv_right (by norm_cast; omega)
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Euc n) ℂ _).contDiff.comp h1
        rw [fderiv_eucTaylor_eBasis n _ hcd_tail (r 0) v]
        have hiff : coordHomogWeight n (r 0) ≤ s - ∑ m : Fin k, coordHomogWeight n (r m.succ) ↔
            ∑ m : Fin (k + 1), coordHomogWeight n (r m) ≤ s := by omega
        by_cases hle : ∑ m : Fin (k + 1), coordHomogWeight n (r m) ≤ s
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hle)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
          have hsub_eq : s - ∑ m : Fin k, coordHomogWeight n (r m.succ) -
              coordHomogWeight n (r 0) = s - ∑ m : Fin (k + 1), coordHomogWeight n (r m) := by omega
          rw [hsub_eq]
          congr 1
          funext y
          have hdg : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) y :=
            (hg.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiable
              one_ne_zero y
          exact (hdg.iteratedFDeriv_succ_apply_left' (m := fun m ↦ eBasis n (r m))).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ (hle (hiff.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hle h).elim]
      · have hnot : ¬ (∑ m : Fin (k + 1), coordHomogWeight n (r m) ≤ s) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (htail_le h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
        simp [fderiv_const_apply]

/-- **Iterated derivative bounds for dilated homogeneous Taylor remainders**:
for all `n, s, N : ℕ`, there exists `C = C(n, s, N) > 0` such that if `F ∘ (euclidCoords n).symm`
is `C^{N + s + 1}` with derivatives up to order `N + s + 1` bounded by `M` on `koranyiNorm w ≤ 2`,
then for every `0 < ε ≤ 1 / 2`, every `koranyiNorm v ≤ 2`, and every `k ≤ N`,
`‖D^k_v(((F - T_s F) ∘ δ_ε) ∘ Φ⁻¹)(Φ v)‖ ≤ C * M * ε ^ (s + 1)`. -/
theorem exists_iteratedFDeriv_taylorRem_dilation_bound (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : CRHeisenberg n → ℂ) (M : ℝ), 0 ≤ M →
        ContDiff ℝ ((N + s + 1 : ℕ) : ℕ∞) (F ∘ (euclidCoords n).symm) →
        (∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 → ∀ m ≤ N + s + 1,
          ‖iteratedFDeriv ℝ m (F ∘ (euclidCoords n).symm) (euclidCoords n w)‖ ≤ M) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          ∀ v : CRHeisenberg n, koranyiNorm v ≤ 2 → ∀ k ≤ N,
            ‖iteratedFDeriv ℝ k
              (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘
                (euclidCoords n).symm) (euclidCoords n v)‖ ≤ C * M * ε ^ (s + 1) := by
  let C_t : ℝ := ∑ j ∈ Finset.range (s + 1), homogTaylorAtOneConst n j + 1
  let C : ℝ := ((2 * n + 1 : ℝ) ^ N) * C_t * (2 : ℝ) ^ (s + 1)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (s + 1), homogTaylorAtOneConst n j :=
    Finset.sum_nonneg fun j _ ↦ (homogTaylorAtOneConst_pos n j).le
  have hCt_pos : 0 < C_t := by dsimp [C_t]; linarith
  refine ⟨C, by dsimp [C]; positivity, fun F M hM hcd hbd ε hε0 hεhalf v hv k hk ↦ ?_⟩
  let g : Euc n → ℂ := F ∘ (euclidCoords n).symm
  let r_fn : Euc n → ℂ := fun u ↦ g u - eucTaylor n s g u
  have hr_eq : ((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘ (euclidCoords n).symm =
      r_fn ∘ dilationCLM n ε := by
    funext u
    simp only [Function.comp_apply, r_fn, g]
    have hdil : dilation ε ((euclidCoords n).symm u) =
        (euclidCoords n).symm (dilationCLM n ε u) := by
      apply (euclidCoords n).injective
      rw [euclidCoords_dilation, (euclidCoords n).apply_symm_apply,
        (euclidCoords n).apply_symm_apply]
    rw [hdil, ← eucTaylor_eq_homogTaylorPolyAtOne]
  rw [hr_eq]
  have hr_cd : ContDiff ℝ ((k : ℕ) : ℕ∞) r_fn :=
    (hcd.of_le (by norm_cast; omega)).sub ((contDiff_eucTaylor n s g).of_le (by simp))
  rw [(dilationCLM n ε).iteratedFDeriv_comp_right hr_cd (euclidCoords n v) le_rfl]
  refine (opNorm_multilinear_le_sum_basis _).trans ?_
  have hterm : ∀ r : Fin k → Fin (2 * n + 1),
      ‖((iteratedFDeriv ℝ k r_fn (dilationCLM n ε (euclidCoords n v))).compContinuousLinearMap
        (fun _ ↦ dilationCLM n ε)) (fun m ↦ eBasis n (r m))‖ ≤
        C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1) := by
    intro r
    let w₀ : ℕ := ∑ m : Fin k, coordHomogWeight n (r m)
    have hcomp_eval :
        ((iteratedFDeriv ℝ k r_fn (dilationCLM n ε (euclidCoords n v))).compContinuousLinearMap
          (fun _ ↦ dilationCLM n ε)) (fun m ↦ eBasis n (r m)) =
        (ε ^ w₀) • iteratedFDeriv ℝ k r_fn (dilationCLM n ε (euclidCoords n v))
          (fun m ↦ eBasis n (r m)) := by
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have harg : (fun m : Fin k ↦ dilationCLM n ε (eBasis n (r m))) =
          fun m : Fin k ↦ (ε ^ coordHomogWeight n (r m)) • eBasis n (r m) :=
        funext fun m ↦ dilationCLM_eBasis n ε (r m)
      rw [harg, ContinuousMultilinearMap.map_smul_univ, Finset.prod_pow_eq_pow_sum]
    rw [hcomp_eval, norm_smul, Real.norm_of_nonneg (pow_nonneg hε0.le _)]
    have hsub_deriv : iteratedFDeriv ℝ k r_fn (dilationCLM n ε (euclidCoords n v)) =
        iteratedFDeriv ℝ k g (dilationCLM n ε (euclidCoords n v)) -
          iteratedFDeriv ℝ k (eucTaylor n s g) (dilationCLM n ε (euclidCoords n v)) :=
      iteratedFDeriv_sub_apply ((hcd.of_le (by norm_cast; omega)).contDiffAt)
        (((contDiff_eucTaylor n s g).of_le (by simp)).contDiffAt)
    rw [hsub_deriv, sub_apply]
    have hdv_eq : dilationCLM n ε (euclidCoords n v) = euclidCoords n (dilation ε v) :=
      (euclidCoords_dilation ε v).symm
    have hdv_norm : koranyiNorm (dilation ε v) ≤ 1 := by
      rw [koranyiNorm_dilation, abs_of_pos hε0]; nlinarith [koranyiNorm_nonneg v]
    rw [iteratedFDeriv_eucTaylor_basis n k s g (hcd.of_le (by norm_cast; omega)) r]
    by_cases hw₀ : w₀ ≤ s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hw₀).elim]
      let h_fn : CRHeisenberg n → ℂ := fun u ↦
        iteratedFDeriv ℝ k g (euclidCoords n u) (fun m ↦ eBasis n (r m))
      have hh_comp : h_fn ∘ (euclidCoords n).symm =
          fun y ↦ iteratedFDeriv ℝ k g y (fun m ↦ eBasis n (r m)) := by
        funext y
        simp only [Function.comp_apply, h_fn, (euclidCoords n).apply_symm_apply]
      have hh_cd : ContDiff ℝ ((s - w₀ + 1 : ℕ) : ℕ∞) (h_fn ∘ (euclidCoords n).symm) := by
        rw [hh_comp]
        have h1 : ContDiff ℝ ((s - w₀ + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ k g) :=
          hcd.iteratedFDeriv_right (by norm_cast; omega)
        exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Euc n) ℂ _).contDiff.comp h1
      have hh_bd : ∀ z : CRHeisenberg n, koranyiNorm z ≤ min 1 1 → ∀ m ≤ s - w₀ + 1,
          ‖iteratedFDeriv ℝ m (h_fn ∘ (euclidCoords n).symm) (euclidCoords n z)‖ ≤ M := by
        intro z hz m hm
        rw [hh_comp]
        have hz2 : koranyiNorm z ≤ 2 := by
          have : koranyiNorm z ≤ 1 := by simpa using hz
          linarith
        exact (norm_iteratedFDeriv_eval_basis_le (hcd.of_le (by norm_cast; omega)) r
          (euclidCoords n z)).trans (hbd z hz2 (m + k) (by omega))
      have htay := norm_sub_homogTaylorPolyAtOne_le (s := s - w₀) (ψ := h_fn)
        (R := 1) (M := M) zero_lt_one hM hh_cd.contDiffOn hh_bd (by simpa using hdv_norm)
      have heq_sub : iteratedFDeriv ℝ k g (dilationCLM n ε (euclidCoords n v))
            (fun m ↦ eBasis n (r m)) -
          eucTaylor n (s - w₀) (fun y ↦ iteratedFDeriv ℝ k g y (fun m ↦ eBasis n (r m)))
            (dilationCLM n ε (euclidCoords n v)) =
          h_fn (dilation ε v) - homogTaylorPolyAtOne (s - w₀) h_fn (dilation ε v) := by
        rw [hdv_eq, ← hh_comp, eucTaylor_eq_homogTaylorPolyAtOne, (euclidCoords n).symm_apply_apply]
      rw [heq_sub]
      have hpow_dv : koranyiNorm (dilation ε v) ^ (s - w₀ + 1) ≤
          (2 : ℝ) ^ (s + 1) * ε ^ (s - w₀ + 1) := by
        rw [koranyiNorm_dilation, abs_of_pos hε0, mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε0.le _)
        exact (pow_le_pow_left₀ (koranyiNorm_nonneg v) hv _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hct_ge : homogTaylorAtOneConst n (s - w₀) ≤ C_t := by
        have hmem : s - w₀ ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (fun j _ ↦ (homogTaylorAtOneConst_pos n j).le) hmem
        dsimp [C_t]; linarith
      have hexp : ε ^ w₀ * ε ^ (s - w₀ + 1) = ε ^ (s + 1) := by
        rw [← pow_add]; congr 1; omega
      have hdv_pow_nn : 0 ≤ koranyiNorm (dilation ε v) ^ (s - w₀ + 1) :=
        pow_nonneg (koranyiNorm_nonneg _) _
      calc ε ^ w₀ * ‖h_fn (dilation ε v) - homogTaylorPolyAtOne (s - w₀) h_fn (dilation ε v)‖
          ≤ ε ^ w₀ * (homogTaylorAtOneConst n (s - w₀) * M *
              koranyiNorm (dilation ε v) ^ (s - w₀ + 1)) :=
            mul_le_mul_of_nonneg_left htay (pow_nonneg hε0.le _)
        _ ≤ ε ^ w₀ * (C_t * M * ((2 : ℝ) ^ (s + 1) * ε ^ (s - w₀ + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε0.le _)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hct_ge hM) hpow_dv hdv_pow_nn
              (mul_nonneg hCt_pos.le hM)
        _ = C_t * (2 : ℝ) ^ (s + 1) * M * (ε ^ w₀ * ε ^ (s - w₀ + 1)) := by ring
        _ = C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1) := by rw [hexp]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hw₀ h).elim, sub_zero, hdv_eq]
      have hnorm_le : ‖iteratedFDeriv ℝ k g (euclidCoords n (dilation ε v))
          (fun m ↦ eBasis n (r m))‖ ≤ M := by
        have h1 := (iteratedFDeriv ℝ k g (euclidCoords n (dilation ε v))).le_opNorm
          (fun m ↦ eBasis n (r m))
        simp only [norm_eBasis, Finset.prod_const_one, mul_one] at h1
        exact h1.trans (hbd (dilation ε v) (by linarith) k (by omega))
      have hε_pow : ε ^ w₀ ≤ ε ^ (s + 1) :=
        pow_le_pow_of_le_one hε0.le (by linarith) (by omega)
      have hCt1 : (1 : ℝ) ≤ C_t := by dsimp [C_t]; linarith
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := one_le_pow₀ (by norm_num)
      calc ε ^ w₀ * ‖iteratedFDeriv ℝ k g (euclidCoords n (dilation ε v))
            (fun m ↦ eBasis n (r m))‖
          ≤ ε ^ (s + 1) * M := mul_le_mul hε_pow hnorm_le (norm_nonneg _) (pow_nonneg hε0.le _)
        _ = 1 * 1 * M * ε ^ (s + 1) := by ring
        _ ≤ C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1) := by gcongr
  calc ∑ r : Fin k → Fin (2 * n + 1), _
      ≤ ∑ _r : Fin k → Fin (2 * n + 1), (C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1)) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = ((2 * n + 1 : ℝ) ^ k) * (C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1)) := by
        simp [Fintype.card_fin]
    _ ≤ ((2 * n + 1 : ℝ) ^ N) * (C_t * (2 : ℝ) ^ (s + 1) * M * ε ^ (s + 1)) := by
        have hbase : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hk) (by positivity)
    _ = C * M * ε ^ (s + 1) := by dsimp [C]; ring

end TaylorDeriv

/-! ### 2. Re-Centered Schwartz Pairing Bound via the Grand Maximal Function -/

section RecenterPairing

private lemma heisenbergSchwartzNorm_smul_real_le (n N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n N ((c : ℂ) • φ) ≤ c * heisenbergSchwartzNorm n N φ := by
  rw [heisenbergSchwartzNorm_def]
  refine ciSup_le fun k ↦ ciSup_le fun y ↦ ?_
  have hcomp : schwartzEval ((c : ℂ) • φ) ∘ (euclidCoords n).symm =
      c • (schwartzEval φ ∘ (euclidCoords n).symm) := by
    ext v
    simp [Complex.real_smul]
  have hsmooth : ContDiff ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) := by
    have hfun : schwartzEval φ ∘ (euclidCoords n).symm = ⇑φ :=
      funext (schwartzEval_comp_euclidCoords_symm φ)
    rw [hfun]
    exact φ.smooth (k : ℕ)
  rw [hcomp, iteratedFDeriv_const_smul_apply hsmooth.contDiffAt, norm_smul,
    Real.norm_of_nonneg hc]
  have hle := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (Nat.le_of_lt_succ k.isLt) φ y
  calc (1 + koranyiNorm y) ^ N * (c * ‖iteratedFDeriv ℝ (k : ℕ)
          (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖)
      = c * ((1 + koranyiNorm y) ^ N * ‖iteratedFDeriv ℝ (k : ℕ)
          (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n y)‖) := by ring
    _ ≤ c * heisenbergSchwartzNorm n N φ := mul_le_mul_of_nonneg_left hle hc

/-- Re-centered test function $\varphi(u) = \psi(x^* \cdot (\delta_r u)^{-1})$ in
`SchwartzSpace n`. -/
def recenterSchwartz {n : ℕ} (x_star : CRHeisenberg n) {r : ℝ} (hr : 0 < r)
    (ψ : SchwartzSpace n) : SchwartzSpace n :=
  schwartzDilation r hr (schwartzInv (schwartzLeftTranslate x_star ψ))

@[simp]
theorem schwartzEval_recenterSchwartz {n : ℕ} (x_star : CRHeisenberg n) {r : ℝ} (hr : 0 < r)
    (ψ : SchwartzSpace n) (u : CRHeisenberg n) :
    schwartzEval (recenterSchwartz x_star hr ψ) u =
      ψ.toFun (euclidCoords n (x_star * (dilation r u)⁻¹)) := by
  unfold recenterSchwartz
  rw [schwartzEval_schwartzDilation, schwartzEval_schwartzInv, schwartzEval_schwartzLeftTranslate,
    schwartzEval_def]
  rfl

theorem schwartzConvKernel_recenterSchwartz {n : ℕ} (x_star : CRHeisenberg n) {r : ℝ} (hr : 0 < r)
    (ψ : SchwartzSpace n) :
    ((r ^ homogDim n : ℝ) : ℂ) • schwartzConvKernel (recenterSchwartz x_star hr ψ) hr x_star =
      ψ := by
  apply schwartzEval_injective
  funext y
  rw [schwartzEval_smul, schwartzEval_schwartzConvKernel, schwartzEval_recenterSchwartz,
    ← mul_assoc, ← Complex.ofReal_mul, Real.rpow_neg hr.le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_pos hr _).ne', Complex.ofReal_one, one_mul, dilation_dilation,
    mul_inv_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply, mul_inv_rev, inv_inv,
    mul_inv_cancel_left, schwartzEval_def]
  rfl

/-- **Re-centered pairing bound**: for every `f : TemperedDist n`, `x_star`, `r > 0`, and
`ψ : SchwartzSpace n`, `‖f ψ‖ₑ ≤ ENNReal.ofReal (r ^ Q * ‖recenterSchwartz x_star hr ψ‖_{S, N}) *
grandMaximalFn n N f x_star`. -/
theorem enorm_apply_le_grandMaximalFn {n : ℕ} (N : ℕ) (f : TemperedDist n)
    (x_star : CRHeisenberg n) {r : ℝ} (hr : 0 < r) (ψ : SchwartzSpace n) :
    ‖f ψ‖ₑ ≤
      ENNReal.ofReal (r ^ homogDim n * heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ)) *
        grandMaximalFn n N f x_star := by
  let φ := recenterSchwartz x_star hr ψ
  let A := heisenbergSchwartzNorm n N φ
  have hA_nn : 0 ≤ A := heisenbergSchwartzNorm_nonneg n N φ
  have hψ_eq : ψ = ((r ^ homogDim n : ℝ) : ℂ) • schwartzConvKernel φ hr x_star :=
    (schwartzConvKernel_recenterSchwartz x_star hr ψ).symm
  by_cases hA0 : A = 0
  · have hφ0 : φ = 0 := by
      apply schwartzEval_injective
      funext u
      have hnorm : ‖schwartzEval φ u‖ ≤ 0 := by
        simpa [A, hA0] using norm_schwartzEval_le_heisenbergSchwartzNorm n N φ u
      simp [norm_le_zero_iff.mp hnorm]
    rw [hψ_eq, hφ0, schwartzConvKernel_zero, smul_zero, map_zero, eNorm_zero]
    exact zero_le
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    let φ₁ : SchwartzSpace n := ((A⁻¹ : ℝ) : ℂ) • φ
    have hφ₁_norm : heisenbergSchwartzNorm n N φ₁ ≤ 1 := by
      calc heisenbergSchwartzNorm n N φ₁
          ≤ A⁻¹ * A := heisenbergSchwartzNorm_smul_real_le n N (inv_nonneg.mpr hA_pos.le) φ
        _ = 1 := inv_mul_cancel₀ hA_pos.ne'
    have hf_eq : f ψ = ((r ^ homogDim n * A : ℝ) : ℂ) * distConv f φ₁ hr x_star := by
      rw [hψ_eq, map_smul, distConv_def, schwartzConvKernel_smul, map_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ hA_pos.ne', mul_one]
    have hcoef_enorm : ‖((r ^ homogDim n * A : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (r ^ homogDim n * A) := by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg (by positivity),
        ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rw [hf_eq, eNorm_mul, hcoef_enorm]
    gcongr
    exact enorm_distConv_le_grandMaximalFn f hφ₁_norm hr x_star

end RecenterPairing

/-! ### 3. $L^1$ and $L^2$ Bounds for Whitney Marcinkiewicz Tail Sums -/

section MarcinkiewiczTail

/-- The Marcinkiewicz tail sum associated with a Whitney covering `W` and moment order `s`:
$$H(x) = \sum_{i \in I} \left(\frac{r_i}{r_i + d(x, x_i)}\right)^{Q + s + 1}.$$ -/
def whitneyTailSum (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (x : CRHeisenberg n) : ℝ≥0∞ :=
  ∑' i : W.idx,
    ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1))

theorem whitneyTailSum_def (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (x : CRHeisenberg n) :
    whitneyTailSum n s W x =
      ∑' i : W.idx,
        ENNReal.ofReal
          ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) := by rfl

private lemma measurable_tailTerm (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (i : W.idx) :
    Measurable fun x : CRHeisenberg n ↦
      ENNReal.ofReal
        ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) := by
  have hcont : Continuous fun x : CRHeisenberg n ↦
      (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1) := by
    refine Continuous.pow ?_ _
    refine continuous_const.div (continuous_const.add (continuous_id.dist continuous_const)) ?_
    intro x
    linarith [W.radius_pos i, dist_nonneg (x := x) (y := W.center i)]
  exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable

private lemma haarMeasure_ball_pos_and_ne_top (n : ℕ) (x : CRHeisenberg n) {r : ℝ} (hr : 0 < r) :
    0 < HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball x r) ∧
      HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.ball x r) ≠ ⊤ := by
  have h1pos : 0 < HomogeneousGroup.haarMeasure (CRHeisenberg n)
      (Metric.ball (1 : CRHeisenberg n) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  rw [haarMeasure_ball x hr]
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' h1pos.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
  exact ((measure_mono Metric.ball_subset_closedBall).trans_lt
    (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne

theorem measurable_whitneyTailSum (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) :
    Measurable (whitneyTailSum n s W) := by
  have heq : whitneyTailSum n s W = fun x ↦ ⨆ F : Finset W.idx, ∑ i ∈ F,
      ENNReal.ofReal
        ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) :=
    funext fun _ ↦ tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun F ↦ Finset.measurable_sum F fun i _ ↦ measurable_tailTerm n s W i

private lemma isDoublingMeasureWith_haarMeasure (n : ℕ) :
    MeasureTheory.IsDoublingMeasureWith ((3 : ℝ≥0) ^ homogDim n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  intro x r hr
  calc μ (Metric.closedBall x (2 * r))
      ≤ μ (Metric.ball x (3 * r)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
    _ = ENNReal.ofReal ((3 * r) ^ homogDim n) * μ (Metric.ball 1 1) :=
        haarMeasure_ball x (by linarith)
    _ = ENNReal.ofReal ((3 : ℝ) ^ homogDim n) *
          (ENNReal.ofReal (r ^ homogDim n) * μ (Metric.ball 1 1)) := by
        rw [mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ = (((3 : ℝ≥0) ^ homogDim n : ℝ≥0) : ℝ≥0∞) * μ (Metric.ball x r) := by
        rw [← haarMeasure_ball x hr]
        congr 1
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        norm_cast
    _ ≤ (((3 : ℝ≥0) ^ homogDim n : ℝ≥0) : ℝ≥0∞) * μ (Metric.closedBall x r) := by
        gcongr; exact Metric.ball_subset_closedBall

private lemma lintegral_tailTerm_mul_le (n s : ℕ) (x₀ : CRHeisenberg n) {r : ℝ} (hr : 0 < r)
    (ψ : CRHeisenberg n → ℝ≥0∞) :
    ∫⁻ x : CRHeisenberg n,
      ENNReal.ofReal ((r / (r + dist x x₀)) ^ (homogDim n + s + 1)) * ψ x
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
      (∫⁻ x in Metric.ball x₀ r, ψ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) +
      ∑' k : ℕ,
        ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (homogDim n + s + 1)) *
          ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r), ψ x
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let L : ℕ := homogDim n + s + 1
  let f : CRHeisenberg n → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((r / (r + dist x x₀)) ^ L) * ψ x
  let A : ℕ → Set (CRHeisenberg n) := fun k ↦
    Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r) \ Metric.ball x₀ ((2 : ℝ) ^ k * r)
  have hcover : (Set.univ : Set (CRHeisenberg n)) ⊆
      Metric.ball x₀ r ∪ ⋃ k : ℕ, A k := by
    intro x _
    by_cases hx : dist x x₀ < r
    · exact Or.inl hx
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      have hge1 : 1 ≤ dist x x₀ / r := (one_le_div hr).mpr (not_lt.mp hx)
      let k : ℕ := Nat.log 2 (Nat.floor (dist x x₀ / r))
      have hfl_pos : 0 < Nat.floor (dist x x₀ / r) := Nat.floor_pos.mpr hge1
      have hlo : (2 : ℝ) ^ k * r ≤ dist x x₀ := by
        have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.floor (dist x x₀ / r) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hfl_pos.ne'
        rw [Nat.cast_pow, Nat.cast_ofNat] at h1
        exact (le_div_iff₀ hr).mp (h1.trans (Nat.floor_le (div_nonneg dist_nonneg hr.le)))
      have hhi : dist x x₀ < (2 : ℝ) ^ (k + 1) * r := by
        have h2 : (Nat.floor (dist x x₀ / r) : ℝ) + 1 ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (Nat.floor (dist x x₀ / r))
        rw [Nat.cast_pow, Nat.cast_ofNat] at h2
        exact (div_lt_iff₀ hr).mp ((Nat.lt_floor_add_one _).trans_le h2)
      exact ⟨k, hhi, not_lt.mpr hlo⟩
  have h1 : ∫⁻ x, f x ∂μ ≤
      (∫⁻ x in Metric.ball x₀ r, f x ∂μ) + ∑' k : ℕ, ∫⁻ x in A k, f x ∂μ := by
    calc ∫⁻ x, f x ∂μ
        = ∫⁻ x in Set.univ, f x ∂μ := (setLIntegral_univ f).symm
      _ ≤ ∫⁻ x in Metric.ball x₀ r ∪ ⋃ k : ℕ, A k, f x ∂μ := lintegral_mono_set hcover
      _ ≤ (∫⁻ x in Metric.ball x₀ r, f x ∂μ) + ∫⁻ x in ⋃ k : ℕ, A k, f x ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in Metric.ball x₀ r, f x ∂μ) + ∑' k : ℕ, ∫⁻ x in A k, f x ∂μ := by
          gcongr; exact lintegral_iUnion_le _ _
  refine h1.trans (add_le_add ?_ (tsum_le_tsum fun k ↦ ?_))
  · refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
    have hle1 : (r / (r + dist x x₀)) ^ L ≤ 1 := by
      refine pow_le_one₀ (div_nonneg hr.le (by linarith [dist_nonneg (x := x) (y := x₀)])) ?_
      exact (div_le_one (by linarith [dist_nonneg (x := x) (y := x₀)])).mpr
        (by linarith [dist_nonneg (x := x) (y := x₀)])
    calc ENNReal.ofReal ((r / (r + dist x x₀)) ^ L) * ψ x
        ≤ ENNReal.ofReal 1 * ψ x := by gcongr
      _ = ψ x := by simp
  · have hA_meas : MeasurableSet (A k) :=
      Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    calc ∫⁻ x in A k, f x ∂μ
        ≤ ∫⁻ x in A k, ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ L) * ψ x ∂μ := by
          refine setLIntegral_mono' hA_meas fun x hx ↦ ?_
          have hge : (2 : ℝ) ^ k * r ≤ dist x x₀ := not_lt.mp hx.2
          have hle : r / (r + dist x x₀) ≤ ((2 : ℝ) ^ k)⁻¹ := by
            rw [div_le_iff₀ (by linarith [dist_nonneg (x := x) (y := x₀)])]
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            calc r = ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * r) := by
                  rw [← mul_assoc, inv_mul_cancel₀ h2k.ne', one_mul]
              _ ≤ ((2 : ℝ) ^ k)⁻¹ * (r + dist x x₀) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hpow : (r / (r + dist x x₀)) ^ L ≤ ((2 : ℝ) ^ k)⁻¹ ^ L :=
            pow_le_pow_left₀ (div_nonneg hr.le (by linarith [dist_nonneg (x := x) (y := x₀)])) hle L
          dsimp only [f]
          gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ L) * ∫⁻ x in A k, ψ x ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ L) *
            ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r), ψ x ∂μ := by
          gcongr; exact Set.sdiff_subset

private lemma tsum_dyadic_decay_le (n s : ℕ) :
    ∑' k : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (homogDim n + s + 1)) *
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ homogDim n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (homogDim n + 1)) := by
  let Q := homogDim n
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Q) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k := fun k ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1) = ((2 : ℝ) ^ k)⁻¹ ^ Q * ((2 : ℝ) ^ k)⁻¹ ^ (s + 1) := by
      rw [← pow_add]; congr 1
    have h2 : ((2 : ℝ) ^ (k + 1)) ^ Q = (2 : ℝ) ^ Q * ((2 : ℝ) ^ k) ^ Q := by
      rw [pow_succ, mul_pow, mul_comm]
    have h3 : ((2 : ℝ) ^ k)⁻¹ ^ Q * ((2 : ℝ) ^ k) ^ Q = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
    have h4 : ((2 : ℝ) ^ k)⁻¹ ^ (s + 1) ≤ (1 / 2 : ℝ) ^ k := by
      have hinv : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]
      rw [hinv, ← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.le_mul_of_pos_right k (by omega))
    calc ((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1) * ((2 : ℝ) ^ (k + 1)) ^ Q
        = (2 : ℝ) ^ Q * (((2 : ℝ) ^ k)⁻¹ ^ Q * ((2 : ℝ) ^ k) ^ Q) *
            ((2 : ℝ) ^ k)⁻¹ ^ (s + 1) := by rw [h1, h2]; ring
      _ = (2 : ℝ) ^ Q * ((2 : ℝ) ^ k)⁻¹ ^ (s + 1) := by rw [h3, mul_one]
      _ ≤ (2 : ℝ) ^ Q * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left h4 (by positivity)
  calc ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q)
      ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ Q) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ k :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal ((2 : ℝ) ^ Q) * ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ Q) * (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (Q + 1)) := by
        have hhalf : (1 - ENNReal.ofReal (1 / 2 : ℝ))⁻¹ = ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
            show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
            ENNReal.ofReal_inv_of_pos (by norm_num), inv_inv]
        rw [hhalf, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **$L^1$ bound for the Whitney Marcinkiewicz tail sum**:
$\int_{\mathbb{H}^n} H(x)\,dV(x) \le C(n, s)\,V(\Omega)$. -/
theorem lintegral_whitneyTailSum_le (n s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω),
        ∫⁻ x : CRHeisenberg n, whitneyTailSum n s W x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
          ENNReal.ofReal C * HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q := homogDim n
  let C : ℝ := (1 + (2 : ℝ) ^ (Q + 1)) * (4 : ℝ) ^ Q
  refine ⟨C, by dsimp [C]; positivity, fun {Ω} W ↦ ?_⟩
  unfold whitneyTailSum
  rw [lintegral_tsum fun i ↦ (measurable_tailTerm n s W i).aemeasurable]
  have hi_bd : ∀ i : W.idx,
      ∫⁻ x, ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^ (Q + s + 1)) ∂μ ≤
        ENNReal.ofReal (1 + (2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (W.center i) (W.radius i)) := by
    intro i
    have hr : 0 < W.radius i := W.radius_pos i
    have h1 := lintegral_tailTerm_mul_le n s (W.center i) hr (fun _ ↦ 1)
    simp only [mul_one, setLIntegral_one] at h1
    have hvol : ∀ k : ℕ,
        HomogeneousGroup.haarMeasure (CRHeisenberg n)
            (Metric.ball (W.center i) ((2 : ℝ) ^ (k + 1) * W.radius i)) =
          ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q) * μ (Metric.ball (W.center i) (W.radius i)) := by
      intro k
      rw [haarMeasure_ball (W.center i) (by positivity), haarMeasure_ball (W.center i) hr,
        mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp_rw [hvol, ← mul_assoc] at h1
    rw [ENNReal.tsum_mul_right] at h1
    calc ∫⁻ x, ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^ (Q + s + 1)) ∂μ
        ≤ μ (Metric.ball (W.center i) (W.radius i)) +
            ENNReal.ofReal ((2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (W.center i) (W.radius i)) := by
          refine h1.trans ?_; gcongr; exact tsum_dyadic_decay_le n s
      _ = ENNReal.ofReal (1 + (2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (W.center i) (W.radius i)) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
  calc ∑' i : W.idx, _
      ≤ ∑' i : W.idx,
          ENNReal.ofReal (1 + (2 : ℝ) ^ (Q + 1)) * μ (Metric.ball (W.center i) (W.radius i)) :=
        tsum_le_tsum hi_bd
    _ = ENNReal.ofReal (1 + (2 : ℝ) ^ (Q + 1)) *
          ∑' i : W.idx, μ (Metric.ball (W.center i) (W.radius i)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1 + (2 : ℝ) ^ (Q + 1)) * (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ Ω) := by
        gcongr; exact W.tsum_measure_ball_le
    _ = ENNReal.ofReal C * μ Ω := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **$L^2$ bound for the Whitney Marcinkiewicz tail sum**:
$\int_{\mathbb{H}^n} H(x)^2\,dV(x) \le C(n, s)\,V(\Omega)$, proved by duality against the
uncentered Hardy–Littlewood maximal operator on the doubling metric measure space
$(\mathbb{H}^n, d, V)$. -/
theorem lintegral_whitneyTailSum_sq_le (n s : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω),
        ∫⁻ x : CRHeisenberg n, (whitneyTailSum n s W x) ^ 2
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) ≤
          ENNReal.ofReal C * HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q := homogDim n
  let C₃ : ℝ := (4 : ℝ) ^ Q * (1 + (2 : ℝ) ^ (Q + 1))
  let C_doub : ℝ≥0 := (3 : ℝ≥0) ^ Q
  let C_hl : ℝ := (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * ((C_doub : ℝ) ^ 6)
  let C : ℝ := C₃ ^ 2 * C_hl
  have hC3_pos : 0 < C₃ := by dsimp [C₃]; positivity
  refine ⟨C, by dsimp [C, C_hl, C_doub]; positivity, fun {Ω} W ↦ ?_⟩
  have hsep : TopologicalSpace.SeparableSpace (CRHeisenberg n) :=
    (euclidCoords n).symm.surjective.denseRange.separableSpace (euclidCoords n).symm.continuous
  have hdoub : MeasureTheory.IsDoublingMeasureWith C_doub μ :=
    isDoublingMeasureWith_haarMeasure n
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = ⋃ i : W.idx, Metric.ball (W.center i) (W.radius i) :=
      Set.Subset.antisymm W.cover (Set.iUnion_subset fun i ↦
        (Metric.ball_subset_ball (by linarith [W.radius_pos i])).trans (W.ball_two_subset i))
    rw [hΩ_eq]
    exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  -- Step 1: Duality bound `∫⁻ H * ψ ≤ C₃ * (μ Ω)^(1/2) * (C_hl * ∫⁻ ψ^2)^(1/2)`.
  have hdual : ∀ (ψ : CRHeisenberg n → ℝ≥0∞), Measurable ψ →
      ∫⁻ x, whitneyTailSum n s W x * ψ x ∂μ ≤
        ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C_hl * ∫⁻ x, ψ x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro ψ hψ
    have hsplit : (fun x ↦ whitneyTailSum n s W x * ψ x) =
        fun x ↦ ∑' i : W.idx,
          ENNReal.ofReal
            ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) * ψ x :=
      funext fun _ ↦ ENNReal.tsum_mul_right.symm
    have hmeas_mul : ∀ i : W.idx, AEMeasurable (fun x : CRHeisenberg n ↦
        ENNReal.ofReal
          ((W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) * ψ x) μ :=
      fun i ↦ ((measurable_tailTerm n s W i).mul hψ).aemeasurable
    rw [hsplit, lintegral_tsum hmeas_mul]
    have hi_bound : ∀ i : W.idx,
        ∫⁻ x, ENNReal.ofReal ((W.radius i / (W.radius i + dist x (W.center i))) ^ (Q + s + 1)) *
            ψ x ∂μ ≤
          ENNReal.ofReal C₃ *
            ∫⁻ y in Metric.ball (W.center i) (W.radius i / 4),
              TauCeti.uncenteredMaximalFunction μ ψ y ∂μ := by
      intro i
      let x₀ := W.center i
      let r := W.radius i
      have hr : 0 < r := W.radius_pos i
      let B₄ := Metric.ball x₀ (r / 4)
      have ⟨hB₄_pos, hB₄_ne_top⟩ := haarMeasure_ball_pos_and_ne_top n x₀ (by linarith : 0 < r / 4)
      have hpt : ∀ y ∈ B₄,
          ∫⁻ x, ENNReal.ofReal ((r / (r + dist x x₀)) ^ (Q + s + 1)) * ψ x ∂μ ≤
            ENNReal.ofReal C₃ * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y := by
        intro y hy
        have hball_le : ∀ {R : ℝ}, r ≤ R →
            ∫⁻ x in Metric.ball x₀ R, ψ x ∂μ ≤
              μ (Metric.ball x₀ R) * TauCeti.uncenteredMaximalFunction μ ψ y := by
          intro R hR
          have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
          have havg := TauCeti.setLAverage_le_uncenteredMaximalFunction μ ψ hyR
          rw [setLAverage_eq] at havg
          have ⟨hR_pos, hR_top⟩ := haarMeasure_ball_pos_and_ne_top n x₀ (by linarith : 0 < R)
          have h1 := (ENNReal.div_le_iff hR_pos.ne' hR_top).mp havg
          simpa [eNorm_eq_self, mul_comm] using h1
        have hvol_ratio : ∀ {c : ℝ}, 0 < c →
            μ (Metric.ball x₀ (c * r)) = ENNReal.ofReal ((4 * c) ^ Q) * μ B₄ := by
          intro c hc
          rw [haarMeasure_ball x₀ (by positivity), haarMeasure_ball x₀ (by linarith),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
          congr 2; ring
        have h0 := lintegral_tailTerm_mul_le n s x₀ hr ψ
        have hfirst : ∫⁻ x in Metric.ball x₀ r, ψ x ∂μ ≤
            ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y := by
          refine (hball_le le_rfl).trans_eq ?_
          have h := hvol_ratio zero_lt_one; simp only [one_mul, mul_one] at h; rw [h]
        have htail : ∀ k : ℕ,
            ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
              ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r), ψ x ∂μ ≤
            (ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
              ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q)) *
              (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y) := by
          intro k
          have hR : r ≤ (2 : ℝ) ^ (k + 1) * r := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
            nlinarith
          calc ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
                ∫⁻ x in Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r), ψ x ∂μ
              ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
                  (μ (Metric.ball x₀ ((2 : ℝ) ^ (k + 1) * r)) *
                    TauCeti.uncenteredMaximalFunction μ ψ y) := by gcongr; exact hball_le hR
            _ = (ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
                  ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q)) *
                  (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ *
                    TauCeti.uncenteredMaximalFunction μ ψ y) := by
                rw [hvol_ratio (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity)]
                ring
        calc ∫⁻ x, ENNReal.ofReal ((r / (r + dist x x₀)) ^ (Q + s + 1)) * ψ x ∂μ
            ≤ ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y +
                ∑' k : ℕ, (ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
                  ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q)) *
                  (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ *
                    TauCeti.uncenteredMaximalFunction μ ψ y) :=
              h0.trans (add_le_add hfirst (tsum_le_tsum htail))
          _ = (1 + ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ (Q + s + 1)) *
                ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ Q)) *
                (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ *
                  TauCeti.uncenteredMaximalFunction μ ψ y) := by
              rw [ENNReal.tsum_mul_right, add_mul, one_mul]
          _ ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (Q + 1))) *
                (ENNReal.ofReal ((4 : ℝ) ^ Q) * μ B₄ *
                  TauCeti.uncenteredMaximalFunction μ ψ y) := by
              gcongr; exact tsum_dyadic_decay_le n s
          _ = ENNReal.ofReal C₃ * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y := by
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
              dsimp [C₃]; rw [ENNReal.ofReal_mul (by positivity)]; ring
      have hint_B₄ : μ B₄ *
          ∫⁻ x, ENNReal.ofReal ((r / (r + dist x x₀)) ^ (Q + s + 1)) * ψ x ∂μ ≤
          μ B₄ * (ENNReal.ofReal C₃ *
            ∫⁻ y in B₄, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ) := by
        calc μ B₄ * ∫⁻ x, ENNReal.ofReal ((r / (r + dist x x₀)) ^ (Q + s + 1)) * ψ x ∂μ
            = ∫⁻ _y in B₄,
                ∫⁻ x, ENNReal.ofReal ((r / (r + dist x x₀)) ^ (Q + s + 1)) * ψ x ∂μ ∂μ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ y in B₄, ENNReal.ofReal C₃ * μ B₄ * TauCeti.uncenteredMaximalFunction μ ψ y ∂μ :=
              setLIntegral_mono' Metric.isOpen_ball.measurableSet hpt
          _ = ENNReal.ofReal C₃ * μ B₄ *
                ∫⁻ y in B₄, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ :=
              lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₄_ne_top)
          _ = μ B₄ * (ENNReal.ofReal C₃ *
                ∫⁻ y in B₄, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ) := by ring
      exact (ENNReal.mul_le_mul_iff_right hB₄_pos.ne' hB₄_ne_top).1 hint_B₄
    have hdisj_union : ∑' i : W.idx,
        ∫⁻ y in Metric.ball (W.center i) (W.radius i / 4),
          TauCeti.uncenteredMaximalFunction μ ψ y ∂μ ≤
        ∫⁻ y in Ω, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ := by
      rw [← lintegral_iUnion (fun _ ↦ Metric.isOpen_ball.measurableSet) W.disjoint_cores]
      refine lintegral_mono_set (Set.iUnion_subset fun i ↦ ?_)
      exact (Metric.ball_subset_ball (by linarith [W.radius_pos i])).trans (W.ball_two_subset i)
    have hM_meas : Measurable (TauCeti.uncenteredMaximalFunction μ ψ) :=
      TauCeti.measurable_uncenteredMaximalFunction μ ψ
    have hholder : ∫⁻ y in Ω, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ ≤
        (μ Ω) ^ (1 / 2 : ℝ) *
          (∫⁻ y, TauCeti.uncenteredMaximalFunction μ ψ y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      have h1 : ∫⁻ y in Ω, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ =
          ∫⁻ y, (Ω.indicator (1 : CRHeisenberg n → ℝ≥0∞) *
            TauCeti.uncenteredMaximalFunction μ ψ) y ∂μ := by
        rw [← lintegral_indicator hΩ_open.measurableSet]
        congr 1; funext y; by_cases hy : y ∈ Ω <;> simp [hy]
      rw [h1]
      have hhp : Real.HolderConjugate 2 2 := by constructor <;> norm_num
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hhp
        (Measurable.indicator (f := (1 : CRHeisenberg n → ℝ≥0∞)) measurable_const
          hΩ_open.measurableSet).aemeasurable hM_meas.aemeasurable
      have hind_eq : ∫⁻ y, Ω.indicator (1 : CRHeisenberg n → ℝ≥0∞) y ^ (2 : ℝ) ∂μ = μ Ω := by
        have hfn : (fun y ↦ Ω.indicator (1 : CRHeisenberg n → ℝ≥0∞) y ^ (2 : ℝ)) =
            Ω.indicator 1 := by
          funext y; by_cases hy : y ∈ Ω <;> simp [hy]
        rw [hfn, lintegral_indicator_one hΩ_open.measurableSet]
      simpa only [hind_eq, one_div] using hcs
    have hstrong :=
      @MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
        (CRHeisenberg n) _ hsep _ _ C_doub μ hdoub ψ hψ.aemeasurable 2 one_lt_two
    have hChl_eq : ENNReal.ofReal (2 * (2 : ℝ) ^ (2 : ℝ) / (2 - 1)) * (C_doub : ℝ≥0∞) ^ 6 =
        ENNReal.ofReal C_hl := by
      dsimp [C_hl]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    have hpow2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ ENNReal.rpow_two a
    simp_rw [hpow2] at hstrong
    rw [hChl_eq] at hstrong
    calc ∑' i : W.idx, _
        ≤ ∑' i : W.idx, ENNReal.ofReal C₃ *
            ∫⁻ y in Metric.ball (W.center i) (W.radius i / 4),
              TauCeti.uncenteredMaximalFunction μ ψ y ∂μ := tsum_le_tsum hi_bound
      _ = ENNReal.ofReal C₃ * ∑' i : W.idx,
            ∫⁻ y in Metric.ball (W.center i) (W.radius i / 4),
              TauCeti.uncenteredMaximalFunction μ ψ y ∂μ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₃ * ∫⁻ y in Ω, TauCeti.uncenteredMaximalFunction μ ψ y ∂μ := by
          gcongr
      _ ≤ ENNReal.ofReal C₃ * ((μ Ω) ^ (1 / 2 : ℝ) *
            (∫⁻ y, TauCeti.uncenteredMaximalFunction μ ψ y ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ ≤ ENNReal.ofReal C₃ * ((μ Ω) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C_hl * ∫⁻ x, ψ x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) := by
          gcongr
          simpa only [hpow2] using hstrong
      _ = ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C_hl * ∫⁻ x, ψ x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by ring
  -- Step 2: Truncate `H` by `ψ_m(x) = min(H(x), m) * 1_{B(1, m)}(x)` and apply MCT.
  let ψ_seq : ℕ → CRHeisenberg n → ℝ≥0∞ := fun m x ↦
    (Metric.ball (1 : CRHeisenberg n) (m : ℝ)).indicator
      (fun y ↦ min (whitneyTailSum n s W y) (m : ℝ≥0∞)) x
  have hψ_meas : ∀ m, Measurable (ψ_seq m) := fun m ↦
    ((measurable_whitneyTailSum n s W).min measurable_const).indicator
      Metric.isOpen_ball.measurableSet
  have hψ_mono1 : ∀ x, Monotone fun m ↦ ψ_seq m x := fun x m₁ m₂ hle ↦ by
    dsimp [ψ_seq]
    by_cases hx1 : x ∈ Metric.ball (1 : CRHeisenberg n) (m₁ : ℝ)
    · have hx2 : x ∈ Metric.ball (1 : CRHeisenberg n) (m₂ : ℝ) :=
        Metric.ball_subset_ball (by exact_mod_cast hle) hx1
      simp only [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
      exact min_le_min le_rfl (by exact_mod_cast hle)
    · simp only [Set.indicator_of_notMem hx1, zero_le]
  have hψ_mono : Monotone fun m x ↦ (ψ_seq m x) ^ 2 := fun m₁ m₂ hle x ↦ by
    dsimp only; exact pow_le_pow_left' (hψ_mono1 x hle) 2
  have hψ_sup : ∀ x, (whitneyTailSum n s W x) ^ 2 = ⨆ m : ℕ, (ψ_seq m x) ^ 2 := by
    intro x
    refine le_antisymm ?_ (iSup_le fun m ↦ by
      gcongr; dsimp [ψ_seq]
      by_cases hx : x ∈ Metric.ball (1 : CRHeisenberg n) (m : ℝ) <;> simp [hx])
    have hsup1 : whitneyTailSum n s W x ≤ ⨆ m : ℕ, ψ_seq m x := by
      refine le_of_forall_lt fun c hc ↦ ?_
      rcases exists_nat_gt (max (dist x 1) c.toReal) with ⟨m, hm⟩
      have hx : x ∈ Metric.ball (1 : CRHeisenberg n) (m : ℝ) := by
        rw [Metric.mem_ball]; exact (le_max_left _ _).trans_lt hm
      have hm_pos : (0 : ℝ) < m := (dist_nonneg.trans (le_max_left _ _)).trans_lt hm
      have hcm : c < (m : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal (lt_of_lt_of_le hc le_top).ne, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr ((le_max_right _ _).trans_lt hm)
      exact (lt_min hc hcm).trans_le (by
        refine le_trans ?_ (le_iSup (fun k ↦ ψ_seq k x) m)
        simp [ψ_seq, hx])
    calc (whitneyTailSum n s W x) ^ 2
        ≤ (⨆ m : ℕ, ψ_seq m x) ^ 2 := by gcongr
      _ = ⨆ m : ℕ, (ψ_seq m x) ^ 2 := by
          rw [sq, ENNReal.iSup_mul]
          refine le_antisymm (iSup_le fun m₁ ↦ ?_) (iSup_le fun m ↦ by
            rw [sq]
            exact le_trans (by gcongr; exact le_iSup (fun k ↦ ψ_seq k x) m)
              (le_iSup (fun k ↦ ψ_seq k x * ⨆ j, ψ_seq j x) m))
          rw [ENNReal.mul_iSup]
          refine iSup_le fun m₂ ↦ ?_
          refine le_trans ?_ (le_iSup (fun k ↦ (ψ_seq k x) ^ 2) (max m₁ m₂))
          rw [sq]
          exact mul_le_mul' (hψ_mono1 x (le_max_left _ _)) (hψ_mono1 x (le_max_right _ _))
  have hstep_m : ∀ m : ℕ, ∫⁻ x, (ψ_seq m x) ^ 2 ∂μ ≤ ENNReal.ofReal C * μ Ω := by
    intro m
    set I_m := ∫⁻ x, (ψ_seq m x) ^ 2 ∂μ
    have hI_fin : I_m ≠ ⊤ := by
      have hle : I_m ≤ ((m : ℝ≥0∞) ^ 2) * μ (Metric.ball (1 : CRHeisenberg n) (m : ℝ)) := by
        calc I_m ≤ ∫⁻ x in Metric.ball (1 : CRHeisenberg n) (m : ℝ), (m : ℝ≥0∞) ^ 2 ∂μ := by
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
              refine lintegral_mono fun x ↦ ?_
              dsimp [ψ_seq]
              by_cases hx : x ∈ Metric.ball (1 : CRHeisenberg n) (m : ℝ)
              · simp only [Set.indicator_of_mem hx]
                exact pow_le_pow_left' (min_le_right _ _) 2
              · simp [hx]
          _ = ((m : ℝ≥0∞) ^ 2) * μ (Metric.ball (1 : CRHeisenberg n) (m : ℝ)) :=
              setLIntegral_const _ _
      refine ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)) ?_) hle
      by_cases hm : m = 0
      · simp [hm]
      · exact (haarMeasure_ball_pos_and_ne_top n 1 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).2
    have hI_le : I_m ≤ ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal C_hl * I_m) ^ (1 / 2 : ℝ) := by
      have h1 : I_m ≤ ∫⁻ x, whitneyTailSum n s W x * ψ_seq m x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [sq]
        gcongr
        dsimp [ψ_seq]
        by_cases hx : x ∈ Metric.ball (1 : CRHeisenberg n) (m : ℝ) <;> simp [hx]
      exact h1.trans (hdual (ψ_seq m) (hψ_meas m))
    by_cases hI0 : I_m = 0
    · simp [hI0]
    · have hhalf_pos : I_m ^ (1 / 2 : ℝ) ≠ 0 := fun h0 ↦
        hI0 ((ENNReal.rpow_eq_zero_iff.mp h0).resolve_right (by norm_num)).1
      have hhalf_top : I_m ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) hI_fin
      have hsplit_I : I_m = I_m ^ (1 / 2 : ℝ) * I_m ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add _ _ hI0 hI_fin]; norm_num
      have hsplit_rhs : (ENNReal.ofReal C_hl * I_m) ^ (1 / 2 : ℝ) =
          (ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ) * I_m ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      have hI_le' : I_m ^ (1 / 2 : ℝ) * I_m ^ (1 / 2 : ℝ) ≤
          I_m ^ (1 / 2 : ℝ) * (ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ)) := by
        calc I_m ^ (1 / 2 : ℝ) * I_m ^ (1 / 2 : ℝ) = I_m := hsplit_I.symm
          _ ≤ ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
                (ENNReal.ofReal C_hl * I_m) ^ (1 / 2 : ℝ) := hI_le
          _ = I_m ^ (1 / 2 : ℝ) * (ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
                (ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ)) := by rw [hsplit_rhs]; ring
      have hsqrt_le : I_m ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) * (ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ) :=
        (ENNReal.mul_le_mul_iff_right hhalf_pos hhalf_top).1 hI_le'
      calc I_m = (I_m ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
        _ ≤ (ENNReal.ofReal C₃ * (μ Ω) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hsqrt_le (by norm_num)
        _ = (ENNReal.ofReal C₃) ^ (2 : ℝ) * ((μ Ω) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
              ((ENNReal.ofReal C_hl) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        _ = ENNReal.ofReal C * μ Ω := by
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
            rw [← ENNReal.ofReal_pow hC3_pos.le,
              mul_comm (ENNReal.ofReal (C₃ ^ 2)) (μ Ω), mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hfun_eq : (fun x ↦ (whitneyTailSum n s W x) ^ 2) = fun x ↦ ⨆ m : ℕ, (ψ_seq m x) ^ 2 :=
    funext hψ_sup
  rw [hfun_eq, lintegral_iSup (fun m ↦ (hψ_meas m).pow_const 2) hψ_mono]
  exact iSup_le hstep_m

end MarcinkiewiczTail

end PaperLib.CRHeisenberg
