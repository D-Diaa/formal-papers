module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.ClassicalHeat
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Global Picard Iteration and Classical Existence for Periodic 1D Linear Heat and KPZ Equations

This module constructs global classical $C^\infty$ solutions to the periodic 1D linear
multiplicative heat equation
$$\partial_t w = \partial_{xx} w + (\xi - c)\,w, \qquad w(0, \cdot) = w_0$$
on $[0, \infty) \times \mathbb{T}^1$ via Picard iteration (`classicalHeatPicard`,
`classicalHeatSol`), proves joint $C^\infty$ regularity on $(0, \infty) \times \mathbb{T}^1$,
and derives existence of classical 1D KPZ solutions via the Cole–Hopf transform
(`exists_isClassicalKpzSolution_of_contDiff`).
-/

open MeasureTheory Filter Set Topology Metric ProbabilityTheory
open scoped ENNReal NNReal ContDiff

public section

namespace ProbabilityTheory

/-! ### Section 1: Global Picard Iteration and Classical $C^\infty$ Existence -/

section ClassicalExistence

/-- Picard iterates for $\partial_t w = \partial_{xx} w + (\xi - c)\,w$ with initial datum $w_0$,
defined globally on $\mathbb{R} \times \mathbb{T}^1$. -/
noncomputable def classicalHeatPicard (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) : ℕ → ℝ × UnitAddTorus (Fin 1) → ℝ
  | 0 => fun z ↦ torusHeatFlow1D w₀ z.1 z.2
  | n + 1 => duhamelStep fun z ↦ (ξ z - c) * classicalHeatPicard ξ c w₀ n z

/-- Global classical solution constructed by summing the Picard series `classicalHeatPicard`. -/
noncomputable def classicalHeatSol (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (z : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∑' n : ℕ, classicalHeatPicard ξ c w₀ n z

/-- Base case of `classicalHeatPicard`. -/
theorem classicalHeatPicard_zero (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (z : ℝ × UnitAddTorus (Fin 1)) :
    classicalHeatPicard ξ c w₀ 0 z = torusHeatFlow1D w₀ z.1 z.2 := by rfl

/-- Inductive step of `classicalHeatPicard`. -/
theorem classicalHeatPicard_succ (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (n : ℕ) (z : ℝ × UnitAddTorus (Fin 1)) :
    classicalHeatPicard ξ c w₀ (n + 1) z =
      duhamelStep (fun w ↦ (ξ w - c) * classicalHeatPicard ξ c w₀ n w) z := by rfl

/-- Series expansion of `classicalHeatSol`. -/
theorem classicalHeatSol_eq_tsum (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (z : ℝ × UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c w₀ z = ∑' n : ℕ, classicalHeatPicard ξ c w₀ n z := by rfl

private lemma contDiff_iteratedDeriv_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ iteratedDeriv m (fun r : ℝ ↦ f (p.1, r)) p.2 := by
  induction m with
  | zero =>
    simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    let g : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv m (fun r : ℝ ↦ f (p.1, r)) p.2
    have hrew : (fun p : ℝ × ℝ ↦ iteratedDeriv (m + 1) (fun r : ℝ ↦ f (p.1, r)) p.2) =
        fun p ↦ fderiv ℝ g p (0, 1) := by
      ext p
      rw [iteratedDeriv_succ]
      have hlin : HasDerivAt (fun r : ℝ ↦ (p.1, r)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hfg : HasFDerivAt g (fderiv ℝ g p) (p.1, p.2) :=
        (ih.differentiable (by simp) p).hasFDerivAt
      exact (hfg.comp_hasDerivAt p.2 hlin).deriv
    rw [hrew]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma potential_torusIterDeriv_contDiff {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦
      torusIterDeriv m (fun y ↦ ξ (z.1, y) - c) (torusQuotient 1 z.2) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ ξ (p.1, torusQuotient 1 fun _ ↦ p.2) - c
  have hf : ContDiff ℝ ∞ f :=
    (hξ.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd))).sub contDiff_const
  have hcd := contDiff_iteratedDeriv_snd hf m
  have hrew : (fun z : ℝ × (Fin 1 → ℝ) ↦
      torusIterDeriv m (fun y ↦ ξ (z.1, y) - c) (torusQuotient 1 z.2)) =
      fun z ↦ iteratedDeriv m (fun r : ℝ ↦ f (z.1, r)) (z.2 0) := by
    ext z
    have hz : torusQuotient 1 z.2 = torusQuotient 1 fun _ ↦ z.2 0 :=
      congrArg (torusQuotient 1)
        (funext fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)
    rw [hz, torusIterDeriv_torusQuotient]
  rw [hrew]
  exact hcd.comp (contDiff_fst.prodMk
    ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp contDiff_snd))

private lemma potential_torusIterDeriv_continuous {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) (m : ℕ) :
    Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦
      torusIterDeriv m (fun y ↦ ξ (z.1, y) - c) z.2 := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
  exact hq.isQuotientMap.continuous_iff.mpr (potential_torusIterDeriv_contDiff hξ c m).continuous

private lemma potential_contDiff_space {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) (s : ℝ) :
    ContDiff ℝ ∞ fun r : ℝ ↦ ξ (s, torusQuotient 1 fun _ ↦ r) - c :=
  (hξ.comp (contDiff_const.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_id))).sub contDiff_const

private lemma contDiff_torus1D_continuous {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) : Continuous f := by
  have hq := (isOpenQuotientMap_torusQuotient 1).isQuotientMap
  exact hq.continuous_iff.mpr (contDiff_torus1D_iff.mpr hf).continuous

private lemma torusIterDeriv_contDiff_infty {f : UnitAddTorus (Fin 1) → ℝ}
    (hf : ContDiff ℝ ∞ fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) (m : ℕ) :
    ContDiff ℝ ∞ fun r : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ r) := by
  have hrew : (fun r : ℝ ↦ torusIterDeriv m f (torusQuotient 1 fun _ ↦ r)) =
      iteratedDeriv m (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) :=
    funext fun r ↦ torusIterDeriv_torusQuotient m f r
  rw [hrew]
  refine contDiff_of_differentiable_iteratedDeriv fun k _ ↦ ?_
  have hcomp : ∀ j : ℕ,
      iteratedDeriv j (iteratedDeriv m (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r))) =
        iteratedDeriv (j + m) (fun r : ℝ ↦ f (torusQuotient 1 fun _ ↦ r)) := fun j ↦ by
    induction j with
    | zero => simp only [iteratedDeriv_zero, zero_add]
    | succ j ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]
  rw [hcomp k]
  exact hf.differentiable_iteratedDeriv (k + m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

/-- Every Picard iterate `classicalHeatPicard ξ c w₀ n` is spatially $C^\infty$ for all times
and all its spatial derivatives are jointly continuous on $[0, \infty) \times \mathbb{T}^1$. -/
theorem classicalHeatPicard_regularity {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) (n : ℕ) :
    (∀ s : ℝ, ContDiff ℝ ∞ fun r : ℝ ↦
        classicalHeatPicard ξ c w₀ n (s, torusQuotient 1 fun _ ↦ r)) ∧
      (∀ m : ℕ, ContinuousOn
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2)
        (Ici (0 : ℝ) ×ˢ univ)) := by
  have hw₀' : ContDiff ℝ ∞ fun r : ℝ ↦ w₀ (torusQuotient 1 fun _ ↦ r) :=
    contDiff_torus1D_iff.mp hw₀
  induction n with
  | zero =>
    refine ⟨fun s ↦ ?_, fun m ↦ ?_⟩
    · by_cases hs : s ≤ 0
      · have hrew : (fun r : ℝ ↦
            classicalHeatPicard ξ c w₀ 0 (s, torusQuotient 1 fun _ ↦ r)) =
            fun r ↦ w₀ (torusQuotient 1 fun _ ↦ r) :=
          funext fun r ↦ torusHeatFlow1D_of_nonpos w₀ hs _
        rw [hrew]; exact hw₀'
      · have hsp : 0 < s := not_le.mp hs
        have hint : Integrable w₀ volume :=
          (contDiff_torus1D_continuous hw₀').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        exact contDiff_torus1D_iff.mp (torusHeatFlow1D_contDiff_space hint hsp)
    · have hrew : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ 0 (z.1, y)) z.2) =
          fun z ↦ torusHeatFlow1D (torusIterDeriv m w₀) z.1 z.2 :=
        funext fun z ↦ torusIterDeriv_torusHeatFlow1D hw₀' m z.1 z.2
      rw [hrew]
      exact continuousOn_torusHeatFlow1D
        (contDiff_torus1D_continuous (torusIterDeriv_contDiff_infty hw₀' m))
  | succ n ih =>
    let g : ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun z ↦ (ξ z - c) * classicalHeatPicard ξ c w₀ n z
    have hg_smooth : ∀ s : ℝ, 0 ≤ s →
        ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r) := fun s _ ↦
      (potential_contDiff_space hξ c s).mul (ih.1 s)
    have hg_cont : ∀ m : ℕ, ContinuousOn
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2)
        (Ici (0 : ℝ) ×ˢ univ) := fun m ↦ by
      have hrew : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv m (fun y ↦ g (z.1, y)) z.2) =
          fun z ↦ ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * torusIterDeriv i (fun y ↦ ξ (z.1, y) - c) z.2 *
              torusIterDeriv (m - i) (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2 :=
        funext fun z ↦
          torusIterDeriv_mul (potential_contDiff_space hξ c z.1) (ih.1 z.1) m z.2
      rw [hrew]
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      exact (continuousOn_const.mul
        (potential_torusIterDeriv_continuous hξ c i).continuousOn).mul (ih.2 (m - i))
    refine ⟨fun s ↦ contDiff_duhamelStep_space hg_smooth hg_cont s, fun m ↦ ?_⟩
    have hrew : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
        torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ (n + 1) (z.1, y)) z.2) =
        duhamelStep (fun z ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2) :=
      funext fun z ↦ torusIterDeriv_duhamelStep hg_smooth hg_cont m z.1 z.2
    rw [hrew]
    exact continuousOn_duhamelStep (hg_cont m)

private lemma classicalHeatPicard_deriv_bound {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (m : ℕ) (R : ℝ) :
    ∃ (A M : ℝ), 0 ≤ A ∧ 0 ≤ M ∧
      ∀ (n i : ℕ), i ≤ m → ∀ t ∈ Icc (0 : ℝ) R, ∀ x : UnitAddTorus (Fin 1),
        |torusIterDeriv i (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y)) x| ≤
          A * ((2 : ℝ) ^ m * M * t) ^ n / (n.factorial : ℝ) := by
  have hw₀' : ContDiff ℝ ∞ fun r : ℝ ↦ w₀ (torusQuotient 1 fun _ ↦ r) :=
    contDiff_torus1D_iff.mp hw₀
  have hexA : ∀ i : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ∀ y : UnitAddTorus (Fin 1), |torusIterDeriv i w₀ y| ≤ a :=
    fun i ↦ by
      have hc := contDiff_torus1D_continuous (torusIterDeriv_contDiff_infty hw₀' i)
      obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨max 0 a, le_max_left 0 a, fun y ↦
        (Real.norm_eq_abs _ ▸ ha y (mem_univ y)).trans (le_max_right 0 a)⟩
  let A : ℝ := ∑ i ∈ Finset.range (m + 1), (hexA i).choose
  have hAnn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ (hexA i).choose_spec.1
  have hA_le : ∀ i ≤ m, ∀ y : UnitAddTorus (Fin 1), |torusIterDeriv i w₀ y| ≤ A := fun i hi y ↦
    ((hexA i).choose_spec.2 y).trans
      (Finset.single_le_sum (fun j _ ↦ (hexA j).choose_spec.1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hcomp : IsCompact (Icc (0 : ℝ) R ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  have hexM : ∀ i : ℕ, ∃ b : ℝ, 0 ≤ b ∧
      ∀ s ∈ Icc (0 : ℝ) R, ∀ y : UnitAddTorus (Fin 1),
        |torusIterDeriv i (fun z ↦ ξ (s, z) - c) y| ≤ b := fun i ↦ by
    obtain ⟨b, hb⟩ := hcomp.exists_bound_of_continuousOn
      (potential_torusIterDeriv_continuous hξ c i).continuousOn
    exact ⟨max 0 b, le_max_left 0 b, fun s hs y ↦
      (Real.norm_eq_abs _ ▸ hb (s, y) ⟨hs, mem_univ y⟩).trans (le_max_right 0 b)⟩
  let M : ℝ := ∑ i ∈ Finset.range (m + 1), (hexM i).choose
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ (hexM i).choose_spec.1
  have hM_le : ∀ i ≤ m, ∀ s ∈ Icc (0 : ℝ) R, ∀ y : UnitAddTorus (Fin 1),
      |torusIterDeriv i (fun z ↦ ξ (s, z) - c) y| ≤ M := fun i hi s hs y ↦
    ((hexM i).choose_spec.2 s hs y).trans
      (Finset.single_le_sum (fun j _ ↦ (hexM j).choose_spec.1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  refine ⟨A, M, hAnn, hMnn, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro i hi t _ x
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    change |torusIterDeriv i (torusHeatFlow1D w₀ t) x| ≤ A
    rw [torusIterDeriv_torusHeatFlow1D hw₀' i t x]
    have hc := contDiff_torus1D_continuous (torusIterDeriv_contDiff_infty hw₀' i)
    exact abs_torusHeatFlow1D_le
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hA_le i hi) t x
  | succ n ih =>
    intro i hi t ht x
    have hreg := classicalHeatPicard_regularity hξ c hw₀ n
    let g : ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun z ↦ (ξ z - c) * classicalHeatPicard ξ c w₀ n z
    have hg_smooth : ∀ s : ℝ, 0 ≤ s →
        ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r) := fun s _ ↦
      (potential_contDiff_space hξ c s).mul (hreg.1 s)
    have hg_cont : ∀ k : ℕ, ContinuousOn
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv k (fun y ↦ g (z.1, y)) z.2)
        (Ici (0 : ℝ) ×ˢ univ) := fun k ↦ by
      have hrew : (fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv k (fun y ↦ g (z.1, y)) z.2) =
          fun z ↦ ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * torusIterDeriv j (fun y ↦ ξ (z.1, y) - c) z.2 *
              torusIterDeriv (k - j) (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2 :=
        funext fun z ↦
          torusIterDeriv_mul (potential_contDiff_space hξ c z.1) (hreg.1 z.1) k z.2
      rw [hrew]
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      exact (continuousOn_const.mul
        (potential_torusIterDeriv_continuous hξ c j).continuousOn).mul (hreg.2 (k - j))
    change |torusIterDeriv i (fun y ↦ duhamelStep g (t, y)) x| ≤ _
    rw [torusIterDeriv_duhamelStep hg_smooth hg_cont i t x]
    let K : ℝ := (2 : ℝ) ^ m * M
    have hKnn : 0 ≤ K := by positivity
    let B : ℝ → ℝ := fun s ↦ A * K ^ (n + 1) / (n.factorial : ℝ) * s ^ n
    have hB_int : IntervalIntegrable B volume 0 t :=
      ((continuous_pow n).const_mul _).intervalIntegrable 0 t
    have hbound : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1),
        |torusIterDeriv i (fun z ↦ g (s, z)) y| ≤ B s := fun s hs y ↦ by
      rw [torusIterDeriv_mul (potential_contDiff_space hξ c s) (hreg.1 s) i y]
      have hsR : s ∈ Icc (0 : ℝ) R := ⟨hs.1, hs.2.trans ht.2⟩
      have h1 : |∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * torusIterDeriv j (fun z ↦ ξ (s, z) - c) y *
            torusIterDeriv (i - j) (fun z ↦ classicalHeatPicard ξ c w₀ n (s, z)) y| ≤
          ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * M * (A * (K * s) ^ n / (n.factorial : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hV : |torusIterDeriv j (fun z ↦ ξ (s, z) - c) y| ≤ M :=
          hM_le j (hji.trans hi) s hsR y
        have hu : |torusIterDeriv (i - j)
            (fun z ↦ classicalHeatPicard ξ c w₀ n (s, z)) y| ≤
            A * (K * s) ^ n / (n.factorial : ℝ) :=
          ih (i - j) ((Nat.sub_le i j).trans hi) s hsR y
        exact mul_le_mul (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)) hu
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMnn)
      have hsum_choose : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = (2 : ℝ) ^ i := by
        exact_mod_cast Nat.sum_range_choose i
      have h2le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := by
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
      calc |∑ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * torusIterDeriv j (fun z ↦ ξ (s, z) - c) y *
                torusIterDeriv (i - j) (fun z ↦ classicalHeatPicard ξ c w₀ n (s, z)) y|
          ≤ ∑ j ∈ Finset.range (i + 1),
              (i.choose j : ℝ) * (M * (A * (K * s) ^ n / (n.factorial : ℝ))) := by
            simpa only [mul_assoc] using h1
        _ = (2 : ℝ) ^ i * (M * (A * (K * s) ^ n / (n.factorial : ℝ))) := by
            rw [← Finset.sum_mul, hsum_choose]
        _ ≤ (2 : ℝ) ^ m * (M * (A * (K * s) ^ n / (n.factorial : ℝ))) := by
            refine mul_le_mul_of_nonneg_right h2le ?_
            have hs_nn : 0 ≤ s := hs.1
            positivity
        _ = B s := by
            dsimp only [B, K]
            rw [mul_pow, pow_succ]
            ring
    refine (abs_duhamelStep_le_integral (hg_cont i) ht.1 hB_int hbound x).trans_eq ?_
    dsimp only [B]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, mul_pow]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn1, hnf]
    push_cast
    ring

private lemma classicalHeatPicard_deriv_tendstoUniformlyOn {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (m : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun N (z : ℝ × UnitAddTorus (Fin 1)) ↦
        ∑ n ∈ Finset.range N,
          torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2)
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦
        ∑' n : ℕ, torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2)
      atTop (Icc (0 : ℝ) R ×ˢ univ) := by
  obtain ⟨A, M, hAnn, hMnn, hbound⟩ := classicalHeatPicard_deriv_bound hξ c hw₀ m R
  let u : ℕ → ℝ := fun n ↦ A * ((2 : ℝ) ^ m * M * R) ^ n / (n.factorial : ℝ)
  have hu : Summable u := by
    simpa only [u, mul_div_assoc] using
      (Real.summable_pow_div_factorial ((2 : ℝ) ^ m * M * R)).mul_left A
  refine tendstoUniformlyOn_tsum_nat hu fun n z hz ↦ ?_
  rw [Real.norm_eq_abs]
  refine (hbound n m le_rfl z.1 hz.1 z.2).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hAnn
  refine pow_le_pow_left₀ (by have h0 : 0 ≤ z.1 := hz.1.1; positivity) ?_ n
  exact mul_le_mul_of_nonneg_left hz.1.2 (by positivity)

private lemma classicalHeatSol_deriv_eq_tsum_and_contDiff {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    (∀ (m : ℕ) {t : ℝ}, 0 ≤ t → ∀ x : UnitAddTorus (Fin 1),
        torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) x =
          ∑' n : ℕ, torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y)) x) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        ContDiff ℝ ∞ fun r : ℝ ↦ classicalHeatSol ξ c w₀ (t, torusQuotient 1 fun _ ↦ r)) ∧
      (∀ m : ℕ, ContinuousOn
        (fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (z.1, y)) z.2)
        (Ici (0 : ℝ) ×ˢ univ)) := by
  let W : ℕ → ℝ × UnitAddTorus (Fin 1) → ℝ := fun m z ↦
    ∑' n : ℕ, torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2
  have hW_deriv : ∀ (m : ℕ) {t : ℝ}, 0 ≤ t → ∀ r : ℝ,
      HasDerivAt (fun u : ℝ ↦ W m (t, torusQuotient 1 fun _ ↦ u))
        (W (m + 1) (t, torusQuotient 1 fun _ ↦ r)) r := fun m {t} ht r ↦ by
    have hunif1 := classicalHeatPicard_deriv_tendstoUniformlyOn hξ c hw₀ (m + 1) t
    have hcomp1 : TendstoUniformly
        (fun N (u : ℝ) ↦ ∑ n ∈ Finset.range N,
          torusIterDeriv (m + 1) (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y))
            (torusQuotient 1 fun _ ↦ u))
        (fun u : ℝ ↦ W (m + 1) (t, torusQuotient 1 fun _ ↦ u)) atTop := by
      intro U hU
      filter_upwards [hunif1 U hU] with N hN u
      exact hN (t, torusQuotient 1 fun _ ↦ u) ⟨⟨ht, le_rfl⟩, mem_univ _⟩
    have hpt : ∀ u : ℝ, Tendsto
        (fun N ↦ ∑ n ∈ Finset.range N,
          torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y))
            (torusQuotient 1 fun _ ↦ u))
        atTop (𝓝 (W m (t, torusQuotient 1 fun _ ↦ u))) := fun u ↦ by
      have hunif0 := classicalHeatPicard_deriv_tendstoUniformlyOn hξ c hw₀ m t
      exact hunif0.tendsto_at ⟨⟨ht, le_rfl⟩, mem_univ _⟩
    have hfd : ∀ᶠ N in atTop, ∀ u : ℝ,
        HasDerivAt
          (fun v : ℝ ↦ ∑ n ∈ Finset.range N,
            torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y))
              (torusQuotient 1 fun _ ↦ v))
          (∑ n ∈ Finset.range N,
            torusIterDeriv (m + 1) (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y))
              (torusQuotient 1 fun _ ↦ u)) u := .of_forall fun N u ↦ by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have hcd := (classicalHeatPicard_regularity hξ c hw₀ n).1 t
      have hrew : (fun v : ℝ ↦ torusIterDeriv m (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y))
          (torusQuotient 1 fun _ ↦ v)) =
          iteratedDeriv m (fun v : ℝ ↦ classicalHeatPicard ξ c w₀ n
            (t, torusQuotient 1 fun _ ↦ v)) :=
        funext fun v ↦ torusIterDeriv_torusQuotient m _ v
      rw [hrew, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
      exact (hcd.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) u).hasDerivAt
    exact hasDerivAt_of_tendstoUniformly hcomp1 hfd hpt r
  have hW_eq : ∀ (m : ℕ) {t : ℝ}, 0 ≤ t → ∀ x : UnitAddTorus (Fin 1),
      torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) x = W m (t, x) := by
    intro m
    induction m with
    | zero =>
      intro t _ x
      rw [torusIterDeriv_zero]
      dsimp only [W, classicalHeatSol]
      congr 1
      exact funext fun n ↦
        (torusIterDeriv_zero (fun y ↦ classicalHeatPicard ξ c w₀ n (t, y)) x).symm
    | succ m ih =>
      intro t ht x
      have hx : x = torusQuotient 1 fun _ ↦ torusLift x 0 := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift x).symm (0 : Fin 1)
      rw [hx, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
      have hrew : iteratedDeriv m
          (fun u : ℝ ↦ classicalHeatSol ξ c w₀ (t, torusQuotient 1 fun _ ↦ u)) =
          fun u ↦ W m (t, torusQuotient 1 fun _ ↦ u) :=
        funext fun u ↦ by
          rw [← torusIterDeriv_torusQuotient m (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) u,
            ih ht]
      rw [hrew]
      exact (hW_deriv m ht (torusLift x 0)).deriv
  refine ⟨hW_eq, fun {t} ht ↦ ?_, fun m ↦ ?_⟩
  · refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
    have hrew : iteratedDeriv m
        (fun r : ℝ ↦ classicalHeatSol ξ c w₀ (t, torusQuotient 1 fun _ ↦ r)) =
        fun r ↦ W m (t, torusQuotient 1 fun _ ↦ r) :=
      funext fun r ↦ by
        rw [← torusIterDeriv_torusQuotient m (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) r,
          hW_eq m ht]
    rw [hrew]
    intro r
    exact (hW_deriv m ht r).differentiableAt
  · intro z₀ hz₀
    have hunif := classicalHeatPicard_deriv_tendstoUniformlyOn hξ c hw₀ m (z₀.1 + 1)
    have hcont_W : ContinuousOn (W m) (Icc (0 : ℝ) (z₀.1 + 1) ×ˢ univ) := by
      refine hunif.continuousOn (.of_forall fun N ↦ ?_)
      refine continuousOn_finsetSum _ fun n _ ↦ ?_
      exact ((classicalHeatPicard_regularity hξ c hw₀ n).2 m).mono
        (prod_mono Icc_subset_Ici_self Subset.rfl)
    have hmem_Icc : z₀ ∈ Icc (0 : ℝ) (z₀.1 + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1))) :=
      ⟨⟨hz₀.1, by linarith⟩, mem_univ _⟩
    have hW_at : ContinuousWithinAt (W m) (Ici (0 : ℝ) ×ˢ univ) z₀ := by
      have hsub : (Icc (0 : ℝ) (z₀.1 + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) ∈
          𝓝[Ici (0 : ℝ) ×ˢ univ] z₀ := by
        have hopen : IsOpen (Iio (z₀.1 + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
          isOpen_Iio.prod isOpen_univ
        refine Filter.mem_of_superset
          (inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds ⟨mem_Iio.mpr (by linarith), mem_univ _⟩))
            self_mem_nhdsWithin) ?_
        rintro ⟨t, x⟩ ⟨⟨hlt, _⟩, ⟨hge, _⟩⟩
        exact ⟨⟨hge, hlt.le⟩, mem_univ x⟩
      exact (hcont_W z₀ hmem_Icc).mono_of_mem_nhdsWithin hsub
    exact hW_at.congr (fun z hz ↦ hW_eq m hz.1 z.2) (hW_eq m hz₀.1 z₀.2)

/-- At $t = 0$, the Picard series solution agrees with the initial datum $w_0$. -/
theorem classicalHeatSol_zero (ξ : ℝ × UnitAddTorus (Fin 1) → ℝ) (c : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c w₀ (0, x) = w₀ x := by
  dsimp only [classicalHeatSol]
  rw [tsum_eq_single 0]
  · exact torusHeatFlow1D_of_nonpos w₀ le_rfl x
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n => exact duhamelStep_of_nonpos _ le_rfl x

/-- Mild (Duhamel) integral equation satisfied by `classicalHeatSol` for all $t \ge 0$. -/
theorem classicalHeatSol_duhamel {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    classicalHeatSol ξ c w₀ (t, x) =
      torusHeatFlow1D w₀ t x +
        duhamelStep (fun z ↦ (ξ z - c) * classicalHeatSol ξ c w₀ z) (t, x) := by
  obtain ⟨A, M, hAnn, hMnn, hbound⟩ := classicalHeatPicard_deriv_bound hξ c hw₀ 0 t
  have hbound0 : ∀ n s, s ∈ Icc (0 : ℝ) t → ∀ y : UnitAddTorus (Fin 1),
      |classicalHeatPicard ξ c w₀ n (s, y)| ≤ A * (M * s) ^ n / (n.factorial : ℝ) :=
    fun n s hs y ↦ by
      have h := hbound n 0 le_rfl s hs y
      simpa only [torusIterDeriv_zero, pow_zero, one_mul] using h
  have hsum_w : Summable fun n : ℕ ↦ classicalHeatPicard ξ c w₀ n (t, x) := by
    refine Summable.of_norm_bounded (g := fun n ↦ A * (M * t) ^ n / (n.factorial : ℝ)) ?_ fun n ↦ ?_
    · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (M * t)).mul_left A
    · exact Real.norm_eq_abs _ ▸ hbound0 n t ⟨ht, le_rfl⟩ x
  have hsplit : classicalHeatSol ξ c w₀ (t, x) =
      torusHeatFlow1D w₀ t x + ∑' n : ℕ, classicalHeatPicard ξ c w₀ (n + 1) (t, x) :=
    hsum_w.tsum_eq_zero_add
  rw [hsplit]
  congr 1
  have hcomp : IsCompact (Icc (0 : ℝ) t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    (potential_torusIterDeriv_continuous hξ c 0).continuousOn
  have hV_le : ∀ s ∈ Icc (0 : ℝ) t, ∀ y : UnitAddTorus (Fin 1), |ξ (s, y) - c| ≤ max 0 M₀ :=
    fun s hs y ↦ by
      have h0 := hM₀ (s, y) ⟨hs, mem_univ y⟩
      rw [torusIterDeriv_zero, Real.norm_eq_abs] at h0
      exact h0.trans (le_max_right 0 M₀)
  let Mv : ℝ := max 0 M₀
  have hMv_nn : 0 ≤ Mv := le_max_left 0 M₀
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ (n + 1) (t, x) =
        duhamelStep (fun z ↦ (ξ z - c) *
          ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z) (t, x) := fun N ↦ by
    rw [duhamelStep_of_nonneg _ ht x]
    have hterm : ∀ n : ℕ, classicalHeatPicard ξ c w₀ (n + 1) (t, x) =
        ∫ s in (0 : ℝ)..t,
          torusHeatFlow1D (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y))
            (t - s) x := fun n ↦ duhamelStep_of_nonneg _ ht x
    simp_rw [hterm]
    have hint : ∀ n : ℕ, IntervalIntegrable
        (fun s ↦ torusHeatFlow1D (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y))
          (t - s) x) volume 0 t := fun n ↦ by
      have hreg := classicalHeatPicard_regularity hξ c hw₀ n
      have hgn : ContinuousOn (fun z ↦ (ξ z - c) * classicalHeatPicard ξ c w₀ n z)
          (Ici (0 : ℝ) ×ˢ univ) := by
        have hV := potential_torusIterDeriv_continuous hξ c 0
        have hV' : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
          simpa only [torusIterDeriv_zero] using hV
        have hu : ContinuousOn (classicalHeatPicard ξ c w₀ n) (Ici (0 : ℝ) ×ˢ univ) := by
          simpa only [torusIterDeriv_zero] using hreg.2 0
        exact hV'.continuousOn.mul hu
      have hcont : ContinuousOn (fun s ↦ torusHeatFlow1D
          (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y)) (t - s) x) (Icc 0 t) :=
        (continuousOn_torusHeatFlow1D_param hgn).comp
          ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
            continuous_const).continuousOn
          fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩,
            mem_univ x⟩
      exact hcont.intervalIntegrable_of_Icc ht
    rw [← intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hint_y : ∀ n : ℕ,
        Integrable (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y)) volume :=
      fun n ↦ by
        have hcV : Continuous fun y ↦ ξ (s, y) - c :=
          contDiff_torus1D_continuous (potential_contDiff_space hξ c s)
        have hcu : Continuous fun y ↦ classicalHeatPicard ξ c w₀ n (s, y) :=
          contDiff_torus1D_continuous ((classicalHeatPicard_regularity hξ c hw₀ n).1 s)
        exact (hcV.mul hcu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_flow : ∀ S : Finset ℕ,
        ∑ n ∈ S, torusHeatFlow1D (fun y ↦ (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y))
            (t - s) x =
          torusHeatFlow1D (fun y ↦ ∑ n ∈ S,
            (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y)) (t - s) x := fun S ↦ by
      classical
      induction S using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (torusHeatFlow1D_const 0 (t - s) x).symm
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hsum_int : Integrable (fun y ↦ ∑ n ∈ S,
            (ξ (s, y) - c) * classicalHeatPicard ξ c w₀ n (s, y)) volume :=
          integrable_finsetSum S fun n _ ↦ hint_y n
        rw [← torusHeatFlow1D_add (hint_y a) hsum_int (t - s) x]
        congr 1; ext y; dsimp only [Pi.add_apply]; rw [Finset.sum_insert ha]
    rw [hsum_flow]
    congr 1; ext y; rw [Finset.mul_sum]
  have htend_lhs : Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ (n + 1) (t, x))
      atTop (𝓝 (∑' n : ℕ, classicalHeatPicard ξ c w₀ (n + 1) (t, x))) := by
    have hsum_succ : Summable fun n : ℕ ↦ classicalHeatPicard ξ c w₀ (n + 1) (t, x) :=
      (summable_nat_add_iff 1).mpr hsum_w
    exact hsum_succ.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto
      (fun N ↦ duhamelStep (fun z ↦ (ξ z - c) *
        ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z) (t, x))
      atTop (𝓝 (duhamelStep (fun z ↦ (ξ z - c) * classicalHeatSol ξ c w₀ z) (t, x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif := classicalHeatPicard_deriv_tendstoUniformlyOn hξ c hw₀ 0 t
    have hunif' : TendstoUniformlyOn
        (fun N z ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z)
        (classicalHeatSol ξ c w₀) atTop (Icc (0 : ℝ) t ×ˢ univ) := by
      have h1 : (fun N (z : ℝ × UnitAddTorus (Fin 1)) ↦ ∑ n ∈ Finset.range N,
          torusIterDeriv 0 (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2) =
          fun N z ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z :=
        funext fun N ↦ funext fun z ↦
          Finset.sum_congr rfl fun n _ ↦ torusIterDeriv_zero _ z.2
      have h2 : (fun z : ℝ × UnitAddTorus (Fin 1) ↦ ∑' n : ℕ,
          torusIterDeriv 0 (fun y ↦ classicalHeatPicard ξ c w₀ n (z.1, y)) z.2) =
          classicalHeatSol ξ c w₀ :=
        funext fun z ↦ by
          dsimp only [classicalHeatSol]
          congr 1; exact funext fun n ↦ torusIterDeriv_zero _ z.2
      rwa [h1, h2] at hunif
    rw [Metric.tendstoUniformlyOn_iff] at hunif'
    let η : ℝ := ε / (Mv * t + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [hunif' η hη] with N hN
    have hdiff_eq : duhamelStep (fun z ↦ (ξ z - c) *
        ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z) (t, x) -
        duhamelStep (fun z ↦ (ξ z - c) * classicalHeatSol ξ c w₀ z) (t, x) =
        duhamelStep (fun z ↦ (ξ z - c) *
          ((∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z) -
            classicalHeatSol ξ c w₀ z)) (t, x) := by
      rw [duhamelStep_of_nonneg _ ht x, duhamelStep_of_nonneg _ ht x, duhamelStep_of_nonneg _ ht x]
      have hV' : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
        simpa only [torusIterDeriv_zero] using potential_torusIterDeriv_continuous hξ c 0
      have hreg_sol := classicalHeatSol_deriv_eq_tsum_and_contDiff hξ c hw₀
      have hcont_sol : ContinuousOn (classicalHeatSol ξ c w₀) (Ici (0 : ℝ) ×ˢ univ) := by
        simpa only [torusIterDeriv_zero] using hreg_sol.2.2 0
      have hcont_sum : ContinuousOn
          (fun z ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z)
          (Ici (0 : ℝ) ×ˢ univ) :=
        continuousOn_finsetSum _ fun n _ ↦ by
          simpa only [torusIterDeriv_zero] using (classicalHeatPicard_regularity hξ c hw₀ n).2 0
      have hcont1 : ContinuousOn (fun s ↦ torusHeatFlow1D
          (fun y ↦ (ξ (s, y) - c) * ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (s, y))
          (t - s) x) (Icc 0 t) :=
        (continuousOn_torusHeatFlow1D_param (hV'.continuousOn.mul hcont_sum)).comp
          ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
            continuous_const).continuousOn
          fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩,
            mem_univ x⟩
      have hcont2 : ContinuousOn (fun s ↦ torusHeatFlow1D
          (fun y ↦ (ξ (s, y) - c) * classicalHeatSol ξ c w₀ (s, y)) (t - s) x) (Icc 0 t) :=
        (continuousOn_torusHeatFlow1D_param (hV'.continuousOn.mul hcont_sol)).comp
          ((continuous_id.prodMk (continuous_const.sub continuous_id)).prodMk
            continuous_const).continuousOn
          fun s hs ↦ ⟨⟨mem_Ici.mpr hs.1, mem_Ici.mpr (show 0 ≤ t - s by linarith [hs.2])⟩,
            mem_univ x⟩
      rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc ht)
        (hcont2.intervalIntegrable_of_Icc ht)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hcV : Continuous fun y ↦ ξ (s, y) - c :=
        contDiff_torus1D_continuous (potential_contDiff_space hξ c s)
      have hc1 : Continuous fun y ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (s, y) :=
        continuous_finsetSum _ fun n _ ↦
          contDiff_torus1D_continuous ((classicalHeatPicard_regularity hξ c hw₀ n).1 s)
      have hc2 : Continuous fun y ↦ classicalHeatSol ξ c w₀ (s, y) :=
        contDiff_torus1D_continuous (hreg_sol.2.1 hs.1)
      have hi1 : Integrable (fun y ↦ (ξ (s, y) - c) *
          (∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (s, y) -
            classicalHeatSol ξ c w₀ (s, y))) volume :=
        (hcV.mul (hc1.sub hc2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun y ↦ (ξ (s, y) - c) * classicalHeatSol ξ c w₀ (s, y)) volume :=
        (hcV.mul hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hadd := torusHeatFlow1D_add hi1 hi2 (t - s) x
      have hfun_eq : ((fun y ↦ (ξ (s, y) - c) *
          (∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (s, y) -
            classicalHeatSol ξ c w₀ (s, y))) +
          fun y ↦ (ξ (s, y) - c) * classicalHeatSol ξ c w₀ (s, y)) =
          fun y ↦ (ξ (s, y) - c) *
            ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n (s, y) :=
        funext fun y ↦ by dsimp only [Pi.add_apply]; ring
      rw [hfun_eq] at hadd
      linarith
    rw [Real.dist_eq, hdiff_eq]
    have hV' : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
      simpa only [torusIterDeriv_zero] using potential_torusIterDeriv_continuous hξ c 0
    have hreg_sol := classicalHeatSol_deriv_eq_tsum_and_contDiff hξ c hw₀
    have hcont_diff : ContinuousOn (fun z ↦ (ξ z - c) *
        ((∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z) -
          classicalHeatSol ξ c w₀ z)) (Ici (0 : ℝ) ×ˢ univ) := by
      have hcont_sol : ContinuousOn (classicalHeatSol ξ c w₀) (Ici (0 : ℝ) ×ˢ univ) := by
        simpa only [torusIterDeriv_zero] using hreg_sol.2.2 0
      have hcont_sum : ContinuousOn
          (fun z ↦ ∑ n ∈ Finset.range N, classicalHeatPicard ξ c w₀ n z)
          (Ici (0 : ℝ) ×ˢ univ) :=
        continuousOn_finsetSum _ fun n _ ↦ by
          simpa only [torusIterDeriv_zero] using (classicalHeatPicard_regularity hξ c hw₀ n).2 0
      exact hV'.continuousOn.mul (hcont_sum.sub hcont_sol)
    have hle := abs_duhamelStep_le hcont_diff ht (M := Mv * η) (fun s hs y ↦ by
      rw [abs_mul]
      have hdist := hN (s, y) ⟨hs, mem_univ y⟩
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact mul_le_mul (hV_le s hs y) hdist.le (abs_nonneg _) hMv_nn) x
    have hlt : Mv * η * t < ε := by
      have hden : 0 < Mv * t + 1 := by positivity
      calc Mv * η * t = (Mv * t) * (ε / (Mv * t + 1)) := by dsimp only [η]; ring
        _ < (Mv * t + 1) * (ε / (Mv * t + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)
        _ = ε := by field_simp [hden.ne']
    exact hle.trans_lt hlt
  simp_rw [hpartial] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma classicalHeatSol_integral_pde {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) x - torusIterDeriv m w₀ x =
      ∫ s in (0 : ℝ)..t,
        (torusIterDeriv (m + 2) (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x +
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * torusIterDeriv i (fun y ↦ ξ (s, y) - c) x *
              torusIterDeriv (m - i) (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x) := by
  have hw₀' : ContDiff ℝ ∞ fun r : ℝ ↦ w₀ (torusQuotient 1 fun _ ↦ r) :=
    contDiff_torus1D_iff.mp hw₀
  have hreg := classicalHeatSol_deriv_eq_tsum_and_contDiff hξ c hw₀
  let g : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ (ξ z - c) * classicalHeatSol ξ c w₀ z
  have hg_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ g (s, torusQuotient 1 fun _ ↦ r) := fun s hs ↦
    (potential_contDiff_space hξ c s).mul (hreg.2.1 hs)
  have hg_cont : ∀ k : ℕ, ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv k (fun y ↦ g (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ) := fun k ↦ by
    have hfun : ∀ z ∈ Ici (0 : ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
        torusIterDeriv k (fun y ↦ g (z.1, y)) z.2 =
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * torusIterDeriv i (fun y ↦ ξ (z.1, y) - c) z.2 *
              torusIterDeriv (k - i) (fun y ↦ classicalHeatSol ξ c w₀ (z.1, y)) z.2 :=
      fun z hz ↦ torusIterDeriv_mul (potential_contDiff_space hξ c z.1) (hreg.2.1 hz.1) k z.2
    refine (continuousOn_finsetSum _ fun i _ ↦ ?_).congr hfun
    exact (continuousOn_const.mul
      (potential_torusIterDeriv_continuous hξ c i).continuousOn).mul (hreg.2.2 (k - i))
  have hderiv_decomp : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → ∀ y : UnitAddTorus (Fin 1),
      torusIterDeriv k (fun z ↦ classicalHeatSol ξ c w₀ (s, z)) y =
        torusHeatFlow1D (torusIterDeriv k w₀) s y +
          duhamelStep (fun z ↦ torusIterDeriv k (fun u ↦ g (z.1, u)) z.2) (s, y) := by
    intro k s hs y
    have hfun : (fun z : UnitAddTorus (Fin 1) ↦ classicalHeatSol ξ c w₀ (s, z)) =
        fun z ↦ torusHeatFlow1D w₀ s z + duhamelStep g (s, z) :=
      funext fun z ↦ classicalHeatSol_duhamel hξ c hw₀ hs z
    have hcd1 : ContDiff ℝ ∞ fun r : ℝ ↦ torusHeatFlow1D w₀ s (torusQuotient 1 fun _ ↦ r) :=
      (classicalHeatPicard_regularity hξ c hw₀ 0).1 s
    have hcd2 : ContDiff ℝ ∞ fun r : ℝ ↦ duhamelStep g (s, torusQuotient 1 fun _ ↦ r) :=
      contDiff_duhamelStep_space hg_smooth hg_cont s
    have hadd : torusIterDeriv k (fun z ↦ torusHeatFlow1D w₀ s z + duhamelStep g (s, z)) y =
        torusIterDeriv k (torusHeatFlow1D w₀ s) y +
          torusIterDeriv k (fun z ↦ duhamelStep g (s, z)) y := by
      have hy : y = torusQuotient 1 fun _ ↦ torusLift y 0 := by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift y).symm (0 : Fin 1)
      rw [hy, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient,
        torusIterDeriv_torusQuotient]
      exact iteratedDeriv_add (hcd1.contDiffAt.of_le (by simp))
        (hcd2.contDiffAt.of_le (by simp))
    rw [hfun, hadd, torusIterDeriv_torusHeatFlow1D hw₀' k s y,
      torusIterDeriv_duhamelStep hg_smooth hg_cont k s y]
  let gm : ℝ × UnitAddTorus (Fin 1) → ℝ := fun z ↦ torusIterDeriv m (fun y ↦ g (z.1, y)) z.2
  have hgm_smooth : ∀ s : ℝ, 0 ≤ s →
      ContDiff ℝ ∞ fun r : ℝ ↦ gm (s, torusQuotient 1 fun _ ↦ r) := fun s hs ↦ by
    dsimp only [gm]
    exact torusIterDeriv_contDiff_infty (hg_smooth s hs) m
  have hgm_k_eq : ∀ (k : ℕ) (z : ℝ × UnitAddTorus (Fin 1)),
      torusIterDeriv k (fun y ↦ gm (z.1, y)) z.2 =
        torusIterDeriv (k + m) (fun y ↦ g (z.1, y)) z.2 := fun k z ↦ by
    have hz : z.2 = torusQuotient 1 fun _ ↦ torusLift z.2 0 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift z.2).symm (0 : Fin 1)
    rw [hz, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient]
    have hinner : (fun u : ℝ ↦ gm (z.1, torusQuotient 1 fun _ ↦ u)) =
        iteratedDeriv m (fun u : ℝ ↦ g (z.1, torusQuotient 1 fun _ ↦ u)) :=
      funext fun u ↦ torusIterDeriv_torusQuotient m (fun y ↦ g (z.1, y)) u
    rw [hinner]
    have hcomp_deriv : ∀ j : ℕ,
        iteratedDeriv j (iteratedDeriv m fun u : ℝ ↦ g (z.1, torusQuotient 1 fun _ ↦ u)) =
          iteratedDeriv (j + m) fun u : ℝ ↦ g (z.1, torusQuotient 1 fun _ ↦ u) := by
      intro j
      induction j with
      | zero => simp only [iteratedDeriv_zero, zero_add]
      | succ j ih => rw [iteratedDeriv_succ, Nat.succ_add, iteratedDeriv_succ, ih]
    exact congrFun (hcomp_deriv k) (torusLift z.2 0)
  have hgm_cont : ∀ k : ℕ, ContinuousOn
      (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv k (fun y ↦ gm (z.1, y)) z.2)
      (Ici (0 : ℝ) ×ˢ univ) := fun k ↦ by
    have hfun : (fun z : ℝ × UnitAddTorus (Fin 1) ↦ torusIterDeriv k (fun y ↦ gm (z.1, y)) z.2) =
        fun z ↦ torusIterDeriv (k + m) (fun y ↦ g (z.1, y)) z.2 := funext (hgm_k_eq k)
    rw [hfun]; exact hg_cont (k + m)
  have h1 := integral_torusHeatFlow1D_laplacian (torusIterDeriv_contDiff_infty hw₀' m) ht x
  have h2 := duhamelStep_integral_pde hgm_smooth hgm_cont ht x
  have h1_cont : ContinuousOn
      (fun s : ℝ ↦ torusHeatFlow1D (torusIterDeriv 2 (torusIterDeriv m w₀)) s x) (Icc 0 t) :=
    (continuousOn_torusHeatFlow1D
      (contDiff_torus1D_continuous
        (torusIterDeriv_contDiff_infty (torusIterDeriv_contDiff_infty hw₀' m) 2))).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨mem_Ici.mpr hs.1, mem_univ x⟩
  have h2_cont : ContinuousOn
      (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ duhamelStep gm (s, y)) x + gm (s, x)) (Icc 0 t) := by
    have hrew : (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ duhamelStep gm (s, y)) x) =
        fun s ↦ duhamelStep (fun z ↦ torusIterDeriv 2 (fun y ↦ gm (z.1, y)) z.2) (s, x) :=
      funext fun s ↦ torusIterDeriv_duhamelStep hgm_smooth hgm_cont 2 s x
    have hc1 : ContinuousOn (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ duhamelStep gm (s, y)) x)
        (Icc 0 t) := by
      rw [hrew]
      exact (continuousOn_duhamelStep (hgm_cont 2)).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨mem_Ici.mpr hs.1, mem_univ x⟩
    have hc2 : ContinuousOn (fun s : ℝ ↦ gm (s, x)) (Icc 0 t) :=
      (hg_cont m).comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨mem_Ici.mpr hs.1, mem_univ x⟩
    exact hc1.add hc2
  rw [hderiv_decomp m ht x]
  have hsub_eq : torusHeatFlow1D (torusIterDeriv m w₀) t x + duhamelStep gm (t, x) -
      torusIterDeriv m w₀ x =
      (torusHeatFlow1D (torusIterDeriv m w₀) t x - torusIterDeriv m w₀ x) +
        duhamelStep gm (t, x) := by ring
  rw [hsub_eq, ← h1, h2, ← intervalIntegral.integral_add (h1_cont.intervalIntegrable_of_Icc ht)
    (h2_cont.intervalIntegrable_of_Icc ht)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hw₀_2m : torusIterDeriv 2 (torusIterDeriv m w₀) = torusIterDeriv (m + 2) w₀ := by
    ext y
    have hy : y = torusQuotient 1 fun _ ↦ torusLift y 0 := by
      ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simpa only [torusQuotient_apply] using congrFun (torusQuotient_torusLift y).symm (0 : Fin 1)
    rw [hy, torusIterDeriv_torusQuotient, torusIterDeriv_torusQuotient]
    have hinner : (fun u : ℝ ↦ torusIterDeriv m w₀ (torusQuotient 1 fun _ ↦ u)) =
        iteratedDeriv m (fun u : ℝ ↦ w₀ (torusQuotient 1 fun _ ↦ u)) :=
      funext fun u ↦ torusIterDeriv_torusQuotient m w₀ u
    rw [hinner, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      iteratedDeriv_succ, iteratedDeriv_succ]
  have hd_2m : torusIterDeriv 2 (fun y ↦ duhamelStep gm (s, y)) x =
      duhamelStep (fun z ↦ torusIterDeriv (m + 2) (fun u ↦ g (z.1, u)) z.2) (s, x) := by
    rw [torusIterDeriv_duhamelStep hgm_smooth hgm_cont 2 s x]
    congr 1; ext z; rw [hgm_k_eq 2 z, add_comm]
  have hgm_mul : gm (s, x) = ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * torusIterDeriv i (fun y ↦ ξ (s, y) - c) x *
        torusIterDeriv (m - i) (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x :=
    torusIterDeriv_mul (potential_contDiff_space hξ c s) (hreg.2.1 hs.1) m x
  rw [hw₀_2m, hd_2m, hgm_mul, hderiv_decomp (m + 2) hs.1 x]
  ring

private lemma classicalHeatSol_contDiffOn_Ioi {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y)) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × (Fin 1 → ℝ) ↦ classicalHeatSol ξ c w₀ (z.1, torusQuotient 1 z.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  have hreg := classicalHeatSol_deriv_eq_tsum_and_contDiff hξ c hw₀
  let F : ℕ → ℝ × (Fin 1 → ℝ) → ℝ := fun m z ↦
    torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (z.1, y)) (torusQuotient 1 z.2)
  let V : ℕ → ℝ × (Fin 1 → ℝ) → ℝ := fun i z ↦
    torusIterDeriv i (fun y ↦ ξ (z.1, y) - c) (torusQuotient 1 z.2)
  let G : ℕ → ℝ × (Fin 1 → ℝ) → ℝ := fun m z ↦
    F (m + 2) z + ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * V i z * F (m - i) z
  let eT : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)
  let eX : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ))
  let L : ℕ → ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ) := fun m z ↦
    (G m z) • eT + (F (m + 1) z) • eX
  have hF_cont : ∀ m : ℕ, ContinuousOn (F m) (Ici (0 : ℝ) ×ˢ univ) := fun m ↦
    (hreg.2.2 m).comp
      (continuous_fst.prodMk ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        continuous_snd)).continuousOn
      fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hG_cont : ∀ m : ℕ, ContinuousOn (G m) (Ici (0 : ℝ) ×ˢ univ) := fun m ↦
    (hF_cont (m + 2)).add (continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_const.mul
        (potential_torusIterDeriv_contDiff hξ c i).continuous.continuousOn).mul
        (hF_cont (m - i)))
  have hF_fderiv : ∀ (m : ℕ) (z₀ : ℝ × (Fin 1 → ℝ)), z₀ ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Fin 1 → ℝ)) →
      HasFDerivAt (F m) (L m z₀) z₀ := fun m z₀ hz₀ ↦ by
    have ht₀ : 0 < z₀.1 := hz₀.1
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hG_at : ContinuousAt (G m) z₀ :=
      (hG_cont m).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hz₀ |>
        Filter.mem_of_superset <| prod_mono Ioi_subset_Ici_self Subset.rfl)
    obtain ⟨δ₁, hδ₁, hG_ball⟩ :=
      Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hG_at.tendsto) (ε / 2) (half_pos hε))
    have hslice_deriv : HasFDerivAt (fun y : Fin 1 → ℝ ↦ F m (z₀.1, y))
        ((F (m + 1) z₀) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))
        z₀.2 := by
      have hcd := hreg.2.1 ht₀.le
      have hd1 : HasDerivAt
          (fun r : ℝ ↦ torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (z₀.1, y))
            (torusQuotient 1 fun _ ↦ r))
          (torusIterDeriv (m + 1) (fun y ↦ classicalHeatSol ξ c w₀ (z₀.1, y))
            (torusQuotient 1 fun _ ↦ z₀.2 0)) (z₀.2 0) := by
        have hrew : (fun r : ℝ ↦ torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (z₀.1, y))
            (torusQuotient 1 fun _ ↦ r)) =
            iteratedDeriv m (fun r : ℝ ↦
              classicalHeatSol ξ c w₀ (z₀.1, torusQuotient 1 fun _ ↦ r)) :=
          funext fun r ↦ torusIterDeriv_torusQuotient m _ r
        rw [hrew, torusIterDeriv_torusQuotient, iteratedDeriv_succ]
        exact (hcd.differentiable_iteratedDeriv m
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) (z₀.2 0)).hasDerivAt
      have hproj :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
          (x := z₀.2)
      have hcomp := hd1.comp_hasFDerivAt z₀.2 hproj
      have hfun_eq : (fun y : Fin 1 → ℝ ↦ F m (z₀.1, y)) =
          (fun r : ℝ ↦ torusIterDeriv m (fun y ↦ classicalHeatSol ξ c w₀ (z₀.1, y))
            (torusQuotient 1 fun _ ↦ r)) ∘
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) := by
        ext y
        dsimp only [F, Function.comp_def, ContinuousLinearMap.proj_apply]
        congr 1
        exact congrArg (torusQuotient 1)
          (funext fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)
      have hval_eq : torusIterDeriv (m + 1) (fun y ↦ classicalHeatSol ξ c w₀ (z₀.1, y))
          (torusQuotient 1 fun _ ↦ z₀.2 0) = F (m + 1) z₀ := by
        dsimp only [F]; congr 1
        exact congrArg (torusQuotient 1)
          (funext fun i ↦ by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)
      rw [hfun_eq, ← hval_eq]
      exact hcomp
    have hslice_o := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hslice_deriv))
      (half_pos hε)
    obtain ⟨δ₂, hδ₂, hy_ball⟩ := Metric.eventually_nhds_iff.mp hslice_o
    let δ : ℝ := min (min δ₁ δ₂) (z₀.1 / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos ht₀)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hdt : dist z.1 z₀.1 < δ := (le_max_left _ _).trans_lt (by rwa [← Prod.dist_eq])
    have hdy : dist z.2 z₀.2 < δ := (le_max_right _ _).trans_lt (by rwa [← Prod.dist_eq])
    have htz_pos : 0 < z.1 := by
      have : |z.1 - z₀.1| < z₀.1 / 2 := (Real.dist_eq _ _ ▸ hdt).trans_le (min_le_right _ _)
      linarith [(abs_lt.mp this).1]
    have hcG_seg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        IntervalIntegrable (fun s ↦ G m (s, z.2)) volume a b := fun a b ha hb ↦
      ((hG_cont m).comp (continuous_id.prodMk continuous_const).continuousOn
        (s := uIcc a b) fun s hs ↦
          ⟨mem_Ici.mpr ((le_min ha hb).trans hs.1), mem_univ _⟩).intervalIntegrable
    have hdiff_t : F m z - F m (z₀.1, z.2) = ∫ s in z₀.1..z.1, G m (s, z.2) := by
      have hp1 := classicalHeatSol_integral_pde hξ c hw₀ m htz_pos.le (torusQuotient 1 z.2)
      have hp0 := classicalHeatSol_integral_pde hξ c hw₀ m ht₀.le (torusQuotient 1 z.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcG_seg 0 z₀.1 le_rfl ht₀.le) (hcG_seg z₀.1 z.1 ht₀.le htz_pos.le)
      change F m z - torusIterDeriv m w₀ (torusQuotient 1 z.2) =
        ∫ s in (0 : ℝ)..z.1, G m (s, z.2) at hp1
      change F m (z₀.1, z.2) - torusIterDeriv m w₀ (torusQuotient 1 z.2) =
        ∫ s in (0 : ℝ)..z₀.1, G m (s, z.2) at hp0
      linarith
    have hpart1 : |F m z - F m (z₀.1, z.2) - G m z₀ * (z.1 - z₀.1)| ≤
        (ε / 2) * |z.1 - z₀.1| := by
      have hconst : G m z₀ * (z.1 - z₀.1) = ∫ _ in z₀.1..z.1, G m z₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hdiff_t, hconst, ← intervalIntegral.integral_sub (hcG_seg z₀.1 z.1 ht₀.le htz_pos.le)
        intervalIntegrable_const]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := z₀.1) (b := z.1)
        (C := ε / 2) fun s hs ↦ by
          have hs_le : dist s z₀.1 ≤ dist z.1 z₀.1 := by
            rw [Real.dist_eq, Real.dist_eq]
            rcases le_total z₀.1 z.1 with hle | hle
            · rw [uIoc_of_le hle] at hs
              rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hle)]
              linarith [hs.2]
            · rw [uIoc_of_ge hle] at hs
              rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hle)]
              linarith [hs.1]
          have hdist_sz : dist (s, z.2) z₀ < δ₁ := by
            rw [Prod.dist_eq]
            exact max_lt (hs_le.trans_lt (hdt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
              (hdy.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          have hGb := hG_ball hdist_sz
          rw [Real.dist_eq] at hGb
          exact (Real.norm_eq_abs _ ▸ hGb.le)
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm
    have hpart2 : |F m (z₀.1, z.2) - F m z₀ - F (m + 1) z₀ * (z.2 0 - z₀.2 0)| ≤
        (ε / 2) * ‖z.2 - z₀.2‖ := by
      have h2 := hy_ball (hdy.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      simpa only [Real.norm_eq_abs, smul_apply, ContinuousLinearMap.proj_apply,
        Pi.sub_apply, smul_eq_mul] using h2
    have hL_eval : L m z₀ (z - z₀) = G m z₀ * (z.1 - z₀.1) + F (m + 1) z₀ * (z.2 0 - z₀.2 0) := by
      rfl
    rw [Real.norm_eq_abs, hL_eval]
    have hsplit : F m z - F m z₀ - (G m z₀ * (z.1 - z₀.1) + F (m + 1) z₀ * (z.2 0 - z₀.2 0)) =
        (F m z - F m (z₀.1, z.2) - G m z₀ * (z.1 - z₀.1)) +
          (F m (z₀.1, z.2) - F m z₀ - F (m + 1) z₀ * (z.2 0 - z₀.2 0)) := by ring
    rw [hsplit]
    have hnt : |z.1 - z₀.1| ≤ ‖z - z₀‖ := by
      simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (z - z₀)
    have hny : ‖z.2 - z₀.2‖ ≤ ‖z - z₀‖ := norm_snd_le (z - z₀)
    calc |(F m z - F m (z₀.1, z.2) - G m z₀ * (z.1 - z₀.1)) +
            (F m (z₀.1, z.2) - F m z₀ - F (m + 1) z₀ * (z.2 0 - z₀.2 0))|
        ≤ |F m z - F m (z₀.1, z.2) - G m z₀ * (z.1 - z₀.1)| +
            |F m (z₀.1, z.2) - F m z₀ - F (m + 1) z₀ * (z.2 0 - z₀.2 0)| := abs_add_le _ _
      _ ≤ (ε / 2) * |z.1 - z₀.1| + (ε / 2) * ‖z.2 - z₀.2‖ := add_le_add hpart1 hpart2
      _ ≤ (ε / 2) * ‖z - z₀‖ + (ε / 2) * ‖z - z₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hnt (half_pos hε).le)
            (mul_le_mul_of_nonneg_left hny (half_pos hε).le)
      _ = ε * ‖z - z₀‖ := by ring
  have hall_k : ∀ (k m : ℕ), ContDiffOn ℝ k (F m) (Ioi (0 : ℝ) ×ˢ univ) := by
    intro k
    induction k with
    | zero =>
      intro m
      exact contDiffOn_zero.mpr ((hF_cont m).mono (prod_mono Ioi_subset_Ici_self Subset.rfl))
    | succ k ih =>
      intro m
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ)]
      refine ⟨fun z hz ↦ (hF_fderiv m z hz).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by simp), ?_⟩
      have hfderiv_congr : EqOn (fderiv ℝ (F m)) (L m) (Ioi (0 : ℝ) ×ˢ univ) :=
        fun z hz ↦ (hF_fderiv m z hz).fderiv
      refine ContDiffOn.congr ?_ hfderiv_congr
      have hG_cd : ContDiffOn ℝ k (G m) (Ioi (0 : ℝ) ×ˢ univ) :=
        (ih (m + 2)).add (ContDiffOn.sum fun i _ ↦
          (contDiffOn_const.mul ((potential_torusIterDeriv_contDiff hξ c i).contDiffOn.of_le
            (by simp))).mul (ih (m - i)))
      exact (hG_cd.smul contDiffOn_const).add ((ih (m + 1)).smul contDiffOn_const)
  have hF0_infty : ContDiffOn ℝ ∞ (F 0) (Ioi (0 : ℝ) ×ˢ univ) :=
    contDiffOn_infty.mpr fun k ↦ hall_k k 0
  have hF0_eq : F 0 =
      fun z : ℝ × (Fin 1 → ℝ) ↦ classicalHeatSol ξ c w₀ (z.1, torusQuotient 1 z.2) :=
    funext fun z ↦ torusIterDeriv_zero _ _
  rwa [← hF0_eq]

/-- **Global classical existence for the periodic 1D linear multiplicative heat equation**: for
smooth $\xi$, $c \in \mathbb{R}$, smooth $w_0$, and any horizon $T > 0$, `classicalHeatSol ξ c w₀`
satisfies `IsClassicalLinearHeatSolution T c ξ w₀`. -/
theorem isClassicalLinearHeatSolution_classicalHeatSol {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    (T : ℝ) :
    IsClassicalLinearHeatSolution T c ξ w₀ (classicalHeatSol ξ c w₀) := by
  have hreg := classicalHeatSol_deriv_eq_tsum_and_contDiff hξ c hw₀
  have hcont_w : ContinuousOn (classicalHeatSol ξ c w₀) (Ici (0 : ℝ) ×ˢ univ) := by
    simpa only [torusIterDeriv_zero] using hreg.2.2 0
  have hV_cont : Continuous fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c := by
    simpa only [torusIterDeriv_zero] using potential_torusIterDeriv_continuous hξ c 0
  refine ⟨hcont_w.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
    (classicalHeatSol_contDiffOn_Ioi hξ c hw₀).mono (prod_mono Ioc_subset_Ioi_self Subset.rfl),
    fun x ↦ classicalHeatSol_zero ξ c w₀ x, fun t ht x ↦ ?_⟩
  have hslice_cont : Continuous (fun s : ℝ ↦ (s, x)) := continuous_id.prodMk continuous_const
  have hrhs_cont : ContinuousOn
      (fun s : ℝ ↦ torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x +
        (ξ (s, x) - c) * classicalHeatSol ξ c w₀ (s, x)) (Ici 0) := by
    have hc1 : ContinuousOn (fun s ↦ torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x)
        (Ici 0) :=
      ContinuousOn.comp
        (g := fun z : ℝ × UnitAddTorus (Fin 1) ↦
          torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (z.1, y)) z.2)
        (f := fun s : ℝ ↦ (s, x)) (hreg.2.2 2) hslice_cont.continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩
    have hcV : Continuous fun s : ℝ ↦ ξ (s, x) - c := hV_cont.comp hslice_cont
    have hcw : ContinuousOn (fun s : ℝ ↦ classicalHeatSol ξ c w₀ (s, x)) (Ici 0) :=
      ContinuousOn.comp (g := classicalHeatSol ξ c w₀) (f := fun s : ℝ ↦ (s, x))
        hcont_w hslice_cont.continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
    exact hc1.add (hcV.continuousOn.mul hcw)
  have hmem_Ici : Ici (0 : ℝ) ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht.1) Ioi_subset_Ici_self
  have hd_int : HasDerivAt
      (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r,
        (torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x +
          (ξ (s, x) - c) * classicalHeatSol ξ c w₀ (s, x)))
      (torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) x +
        (ξ (t, x) - c) * classicalHeatSol ξ c w₀ (t, x)) t := by
    exact intervalIntegral.integral_hasDerivAt_right
      ((hrhs_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1.le)
      ((hrhs_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
      (hrhs_cont.continuousAt hmem_Ici)
  have hhd : HasDerivAt (fun s : ℝ ↦ classicalHeatSol ξ c w₀ (s, x))
      (torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (t, y)) x +
        (ξ (t, x) - c) * classicalHeatSol ξ c w₀ (t, x)) t := by
    have hev : (fun s : ℝ ↦ classicalHeatSol ξ c w₀ (s, x)) =ᶠ[𝓝 t]
        fun r : ℝ ↦ w₀ x + ∫ s in (0 : ℝ)..r,
          (torusIterDeriv 2 (fun y ↦ classicalHeatSol ξ c w₀ (s, y)) x +
            (ξ (s, x) - c) * classicalHeatSol ξ c w₀ (s, x)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht.1] with r hr
      have hp := classicalHeatSol_integral_pde hξ c hw₀ 0 hr.le x
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        one_mul, Nat.sub_zero, torusIterDeriv_zero] at hp
      linarith
    exact (hd_int.const_add (w₀ x)).congr_of_eventuallyEq hev
  rw [torusFunLaplacian_eq_torusIterDeriv_two (hreg.2.1 ht.1.le) x]
  exact hhd.hasDerivWithinAt

/-- **Global classical existence for the periodic 1D renormalized KPZ equation**: for smooth $\xi$,
$c \in \mathbb{R}$, smooth $h_0$, and $T > 0$, $h = \log(\text{classicalHeatSol } \xi\,c\,
(\exp \circ h_0))$ satisfies `IsClassicalKpzSolution T c ξ h₀ h`. -/
theorem exists_isClassicalKpzSolution_of_contDiff {ξ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : ContDiff ℝ ∞ fun z : ℝ × (Fin 1 → ℝ) ↦ ξ (z.1, torusQuotient 1 z.2))
    (c : ℝ) {h₀ : UnitAddTorus (Fin 1) → ℝ}
    (hh₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ h₀ (torusQuotient 1 y))
    {T : ℝ} (hT : 0 < T) :
    IsClassicalKpzSolution T c ξ h₀
      (fun z ↦ Real.log (classicalHeatSol ξ c (fun y ↦ Real.exp (h₀ y)) z)) := by
  let w₀ : UnitAddTorus (Fin 1) → ℝ := fun y ↦ Real.exp (h₀ y)
  have hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y) :=
    Real.contDiff_exp.comp hh₀
  have hw_sol := isClassicalLinearHeatSolution_classicalHeatSol hξ c hw₀ T
  have hh₀_cont : Continuous h₀ :=
    contDiff_torus1D_continuous (contDiff_torus1D_iff.mp hh₀)
  obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn ⟨0, mem_univ 0⟩ hh₀_cont.continuousOn
  have hw₀_lb : ∀ y : UnitAddTorus (Fin 1), Real.exp (h₀ x_min) ≤ w₀ y :=
    fun y ↦ Real.exp_le_exp.mpr (hx_min (mem_univ y))
  have hξ_cont : Continuous ξ := by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    exact hq.isQuotientMap.continuous_iff.mpr hξ.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    ((hξ_cont.sub continuous_const).continuousOn :
      ContinuousOn (fun z : ℝ × UnitAddTorus (Fin 1) ↦ ξ z - c) (Icc (0 : ℝ) T ×ˢ univ))
  have hV_abs : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
      |ξ z - c| ≤ max 0 M := fun z hz ↦
    (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_right 0 M)
  have hw_pos : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
      0 < classicalHeatSol ξ c w₀ z := fun z hz ↦ by
    have hlb := isClassicalLinearHeatSolution_lower_bound hT.le (Real.exp_pos (h₀ x_min)).le
      hV_abs hw_sol hw₀_lb z.1 hz.1 z.2
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hlb
  refine (isClassicalKpzSolution_iff_exp_heat (T := T) (c := c) (ξ := ξ) (h₀ := h₀)
    (h := fun z ↦ Real.log (classicalHeatSol ξ c w₀ z))).mpr ?_
  have hexp_eq : ∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
      Real.exp (Real.log (classicalHeatSol ξ c w₀ z)) = classicalHeatSol ξ c w₀ z :=
    fun z hz ↦ Real.exp_log (hw_pos z hz)
  refine ⟨hw_sol.1.congr fun z hz ↦ hexp_eq z hz,
    hw_sol.2.1.congr fun z hz ↦ hexp_eq _ ⟨Ioc_subset_Icc_self hz.1, mem_univ _⟩,
    fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · dsimp only
    rw [hexp_eq (0, x) ⟨⟨le_rfl, hT.le⟩, mem_univ x⟩]
    exact hw_sol.2.2.1 x
  · dsimp only
    have hmem_t : (t, x) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (UnitAddTorus (Fin 1))) :=
      ⟨Ioc_subset_Icc_self ht, mem_univ x⟩
    have hfun_t : (fun y ↦ Real.exp (Real.log (classicalHeatSol ξ c w₀ (t, y)))) =
        fun y ↦ classicalHeatSol ξ c w₀ (t, y) :=
      funext fun y ↦ hexp_eq (t, y) ⟨Ioc_subset_Icc_self ht, mem_univ y⟩
    rw [hfun_t, hexp_eq (t, x) hmem_t]
    exact (hw_sol.2.2.2 t ht x).congr
      (fun s hs ↦ hexp_eq (s, x) ⟨Ioc_subset_Icc_self hs, mem_univ x⟩)
      (hexp_eq (t, x) hmem_t)

end ClassicalExistence

end ProbabilityTheory
