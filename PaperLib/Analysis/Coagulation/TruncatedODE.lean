module

public import PaperLib.Analysis.Coagulation.AbelCayley
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.ODE.ExistUnique
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Banach-Space ODE for the Finite-Mass-Cutoff Truncated Smoluchowski System

This module constructs the finite-mass-cutoff truncated Smoluchowski ODE system on the Banach space
$X_N = \ell^1(\{1, \dots, N\} \times S)$, proves global existence via a globally Lipschitz clamped
modification, and establishes nonnegativity, sitewise and global first-moment monotonicity,
coordinatewise differentiability, and uniqueness among nonnegative $C^1$ solutions on $[0, \infty)$.

## Main declarations

* `Coagulation.TruncSpace`: the $\ell^1(\mathrm{Fin}\, N \times S)$ Banach state space.
* `Coagulation.truncSol`: unique global nonnegative $C^1$ solution on $[0, \infty)$ to the truncated
  spatial Smoluchowski ODE.
* `Coagulation.truncSolSeq`: extension of `Coagulation.truncSol` to `ℝ → ℕ+ → S → ℝ` vanishing for
  $k > N$.
* `Coagulation.truncSol_nonneg`, `Coagulation.truncSol_m1_and_clamp`,
  `Coagulation.truncSol_ode_coord`, `Coagulation.truncSol_unique`: core ODE, positivity,
  monotonicity, and uniqueness properties.
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Coagulation

section TruncatedODE

private local instance instFactOneLeOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-- The Banach space $X_N = \ell^1(\mathrm{Fin}\, N \times S)$ representing cluster densities of
sizes $1, \dots, N$ over sites $S$. -/
abbrev TruncSpace (S : Type*) (N : ℕ+) := lp (fun _ : Fin N × S ↦ ℝ) 1

/-- Convert a `Fin N` cluster index $j$ into the positive cluster mass $j + 1 \in \mathbb{N}_+$. -/
def truncSize {N : ℕ+} (j : Fin N) : ℕ+ := ⟨j.1 + 1, Nat.succ_pos _⟩

@[simp]
theorem truncSize_coe {N : ℕ+} (j : Fin N) : ((truncSize j : ℕ+) : ℕ) = j.1 + 1 := rfl

lemma truncSize_le {N : ℕ+} (j : Fin N) : (truncSize j : ℕ) ≤ N := j.isLt

variable {S : Type*} {N : ℕ+}

lemma truncSpace_summable_norm (u : TruncSpace S N) :
    Summable fun p : Fin N × S ↦ |u p| := by
  simpa using (lp.memℓp u).summable one_pos

lemma truncSpace_summable (u : TruncSpace S N) : Summable fun p : Fin N × S ↦ u p :=
  (truncSpace_summable_norm u).of_abs

lemma truncSpace_summable_site_abs (u : TruncSpace S N) (j : Fin N) :
    Summable fun x : S ↦ |u (j, x)| :=
  (truncSpace_summable_norm u).comp_injective fun _ _ h ↦ (Prod.ext_iff.1 h).2

lemma truncSpace_summable_site (u : TruncSpace S N) (j : Fin N) :
    Summable fun x : S ↦ u (j, x) :=
  (truncSpace_summable_site_abs u j).of_abs

lemma truncSpace_norm_eq (u : TruncSpace S N) :
    ‖u‖ = ∑ j : Fin N, ∑' x : S, |u (j, x)| := by
  have h1 := lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) one_pos u
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one] at h1
  rw [h1, (truncSpace_summable_norm u).tsum_prod' (truncSpace_summable_site_abs u),
    tsum_fintype]

lemma truncSpace_site_abs_le_norm (u : TruncSpace S N) (j : Fin N) :
    (∑' x : S, |u (j, x)|) ≤ ‖u‖ := by
  rw [truncSpace_norm_eq]
  exact Finset.single_le_sum (f := fun i : Fin N ↦ ∑' x : S, |u (i, x)|)
    (fun i _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ j)

lemma truncSpace_memℓp_of_fin {f : Fin N × S → ℝ}
    (hf : ∀ j : Fin N, Summable fun x : S ↦ |f (j, x)|) :
    Memℓp f 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).2
    ⟨hf, Summable.of_finite⟩

/-- Construct an element of `TruncSpace S N` (`\ell^1(\mathrm{Fin}\, N \times S)`) from a
sitewise absolutely summable function. -/
noncomputable def truncSpaceOfFin (f : Fin N × S → ℝ)
    (hf : ∀ j : Fin N, Summable fun x : S ↦ |f (j, x)|) : TruncSpace S N :=
  ⟨f, truncSpace_memℓp_of_fin hf⟩

@[simp]
theorem truncSpaceOfFin_apply (f : Fin N × S → ℝ)
    (hf : ∀ j : Fin N, Summable fun x : S ↦ |f (j, x)|) (p : Fin N × S) :
    truncSpaceOfFin f hf p = f p := rfl

lemma truncSpace_apply_abs_le_norm (u : TruncSpace S N) (p : Fin N × S) :
    |u p| ≤ ‖u‖ := by
  have h1 : |u (p.1, p.2)| ≤ ∑' x : S, |u (p.1, x)| :=
    (truncSpace_summable_site_abs u p.1).le_tsum p.2 fun _ _ ↦ abs_nonneg _
  exact h1.trans (truncSpace_site_abs_le_norm u p.1)

/-- Coordinate evaluation on `TruncSpace S N` as a continuous linear functional. -/
noncomputable def truncEvalCLM (S : Type*) (N : ℕ+) (p : Fin N × S) :
    TruncSpace S N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u p
      map_add' := fun u v ↦ by simp only [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
    1
    (fun u ↦ by rw [one_mul, Real.norm_eq_abs]; exact truncSpace_apply_abs_le_norm u p)

@[simp]
theorem truncEvalCLM_apply (N : ℕ+) (p : Fin N × S) (u : TruncSpace S N) :
    truncEvalCLM S N p u = u p := rfl

/-- Summation over all sites $x \in S$ at fixed cluster size $j \in \mathrm{Fin}\, N$ as a
continuous linear functional on `TruncSpace S N`. -/
noncomputable def truncSiteSumCLM (S : Type*) (N : ℕ+) (j : Fin N) :
    TruncSpace S N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' x : S, u (j, x)
      map_add' := fun u v ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]
        exact (truncSpace_summable_site u j).tsum_add (truncSpace_summable_site v j)
      map_smul' := fun c u ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact (truncSpace_summable_site u j).tsum_mul_left c }
    1
    (fun u ↦ by
      rw [one_mul]
      calc ‖∑' x : S, u (j, x)‖
          ≤ ∑' x : S, ‖u (j, x)‖ := norm_tsum_le_tsum_norm (truncSpace_summable_site_abs u j)
        _ ≤ ‖u‖ := truncSpace_site_abs_le_norm u j)

@[simp]
theorem truncSiteSumCLM_apply (N : ℕ+) (j : Fin N) (u : TruncSpace S N) :
    truncSiteSumCLM S N j u = ∑' x : S, u (j, x) := rfl

/-- The truncated $m$-th global moment $\sum_{j=0}^{N-1} (j + 1)^m \sum_{x \in S} u(j, x)$ as a
continuous linear functional on `TruncSpace S N`. -/
noncomputable def truncGlobalMomentCLM (S : Type*) (N : ℕ+) (m : ℕ) :
    TruncSpace S N →L[ℝ] ℝ :=
  ∑ j : Fin N, (((j.1 + 1 : ℕ) : ℝ) ^ m) • truncSiteSumCLM S N j

@[simp]
theorem truncGlobalMomentCLM_apply (N : ℕ+) (m : ℕ) (u : TruncSpace S N) :
    truncGlobalMomentCLM S N m u =
      ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ m * ∑' x : S, u (j, x) := by
  simp [truncGlobalMomentCLM]

/-- The truncated local $m$-th moment $\sum_{j=0}^{N-1} (j + 1)^m u(j, x)$ at site $x \in S$ as
a continuous linear functional on `TruncSpace S N`. -/
noncomputable def truncLocalMomentCLM (S : Type*) (N : ℕ+) (m : ℕ) (x : S) :
    TruncSpace S N →L[ℝ] ℝ :=
  ∑ j : Fin N, (((j.1 + 1 : ℕ) : ℝ) ^ m) • truncEvalCLM S N (j, x)

@[simp]
theorem truncLocalMomentCLM_apply (N : ℕ+) (m : ℕ) (x : S) (u : TruncSpace S N) :
    truncLocalMomentCLM S N m x u = ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ m * u (j, x) := by
  simp [truncLocalMomentCLM]

/-- Radial norm retraction onto the closed ball of radius $R$ in `TruncSpace S N`. -/
noncomputable def truncRetract (R : ℝ) (u : TruncSpace S N) : TruncSpace S N :=
  if ‖u‖ ≤ R then u else (R / ‖u‖) • u

lemma truncRetract_apply (R : ℝ) (u : TruncSpace S N) (p : Fin N × S) :
    truncRetract R u p = if ‖u‖ ≤ R then u p else (R / ‖u‖) * u p := by
  dsimp [truncRetract]; split_ifs <;> simp

private lemma truncRetract_norm_le {R : ℝ} (hR : 0 ≤ R) (u : TruncSpace S N) :
    ‖truncRetract R u‖ ≤ R := by
  dsimp [truncRetract]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖u‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ R hpos.ne']

private lemma lipschitzWith_truncRetract {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (truncRetract (S := S) (N := N) R) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  by_cases hu : ‖u‖ ≤ R <;> by_cases hv : ‖v‖ ≤ R
  · simp only [truncRetract, hu, hv, ↓reduceIte]
    nlinarith [norm_nonneg (u - v)]
  · have hv_pos : 0 < ‖v‖ := hR.trans (lt_of_not_ge hv)
    simp only [truncRetract, hu, hv, ↓reduceIte]
    have hid : u - (R / ‖v‖) • v = (u - v) + (1 - R / ‖v‖) • v := by
      rw [sub_smul, one_smul]; abel
    have hsc : 0 ≤ 1 - R / ‖v‖ := sub_nonneg.2 ((div_le_one hv_pos).2 (lt_of_not_ge hv).le)
    have h2 : ‖(1 - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsc, sub_mul, one_mul, div_mul_cancel₀ R hv_pos.ne']
      calc ‖v‖ - R ≤ ‖v‖ - ‖u‖ := sub_le_sub_left hu _
        _ ≤ ‖u - v‖ := by
          have := norm_sub_norm_le v u
          rwa [norm_sub_rev] at this
    calc ‖u - (R / ‖v‖) • v‖
        ≤ ‖u - v‖ + ‖(1 - R / ‖v‖) • v‖ := by rw [hid]; exact norm_add_le _ _
      _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add le_rfl h2
      _ = 2 * ‖u - v‖ := by ring
  · have hu_pos : 0 < ‖u‖ := hR.trans (lt_of_not_ge hu)
    simp only [truncRetract, hu, hv, ↓reduceIte]
    have hid : (R / ‖u‖) • u - v = (u - v) - (1 - R / ‖u‖) • u := by
      rw [sub_smul, one_smul]; abel
    have hsc : 0 ≤ 1 - R / ‖u‖ := sub_nonneg.2 ((div_le_one hu_pos).2 (lt_of_not_ge hu).le)
    have h2 : ‖(1 - R / ‖u‖) • u‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hsc, sub_mul, one_mul, div_mul_cancel₀ R hu_pos.ne']
      calc ‖u‖ - R ≤ ‖u‖ - ‖v‖ := sub_le_sub_left hv _
        _ ≤ ‖u - v‖ := norm_sub_norm_le u v
    calc ‖(R / ‖u‖) • u - v‖
        ≤ ‖u - v‖ + ‖(1 - R / ‖u‖) • u‖ := by rw [hid]; exact norm_sub_le _ _
      _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add le_rfl h2
      _ = 2 * ‖u - v‖ := by ring
  · have hu_pos : 0 < ‖u‖ := hR.trans (lt_of_not_ge hu)
    have hv_pos : 0 < ‖v‖ := hR.trans (lt_of_not_ge hv)
    simp only [truncRetract, hu, hv, ↓reduceIte]
    have hid : (R / ‖u‖) • u - (R / ‖v‖) • v =
        (R / ‖u‖) • (u - v) + (R / ‖u‖ - R / ‖v‖) • v := by
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖(R / ‖u‖) • (u - v)‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hu_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu_pos).2 (lt_of_not_ge hu).le)
    have h2 : ‖(R / ‖u‖ - R / ‖v‖) • v‖ ≤ ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have heq : |R / ‖u‖ - R / ‖v‖| * ‖v‖ = (R / ‖u‖) * |‖v‖ - ‖u‖| := by
        have hdiff : R / ‖u‖ - R / ‖v‖ = (R / ‖u‖) * (‖v‖ - ‖u‖) / ‖v‖ := by field_simp
        rw [hdiff, abs_div, abs_mul, abs_of_nonneg (div_nonneg hR.le hu_pos.le),
          abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']
      rw [heq]
      calc (R / ‖u‖) * |‖v‖ - ‖u‖|
          ≤ 1 * |‖v‖ - ‖u‖| :=
            mul_le_mul_of_nonneg_right ((div_le_one hu_pos).2 (lt_of_not_ge hu).le) (abs_nonneg _)
        _ = |‖u‖ - ‖v‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    calc ‖(R / ‖u‖) • u - (R / ‖v‖) • v‖
        ≤ ‖(R / ‖u‖) • (u - v)‖ + ‖(R / ‖u‖ - R / ‖v‖) • v‖ := by
          rw [hid]; exact norm_add_le _ _
      _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add h1 h2
      _ = 2 * ‖u - v‖ := by ring

/-- Pointwise nonnegative-part projection $u \mapsto \max(u, 0)$ on `TruncSpace S N`. -/
noncomputable def truncPosPart (u : TruncSpace S N) : TruncSpace S N :=
  truncSpaceOfFin (fun p ↦ max (u p) 0)
    (fun j ↦ (truncSpace_summable_site_abs u j).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) fun x ↦ by
        rw [abs_of_nonneg (le_max_right (u (j, x)) 0)]
        exact max_le (le_abs_self _) (abs_nonneg _))

@[simp]
lemma truncPosPart_apply (u : TruncSpace S N) (p : Fin N × S) :
    truncPosPart u p = max (u p) 0 :=
  truncSpaceOfFin_apply _ _ p

private lemma truncPosPart_nonneg (u : TruncSpace S N) (p : Fin N × S) :
    0 ≤ truncPosPart u p := by
  rw [truncPosPart_apply]; exact le_max_right _ _

private lemma truncPosPart_norm_le (u : TruncSpace S N) : ‖truncPosPart u‖ ≤ ‖u‖ := by
  rw [truncSpace_norm_eq, truncSpace_norm_eq]
  refine Finset.sum_le_sum fun j _ ↦
    (truncSpace_summable_site_abs (truncPosPart u) j).tsum_le_tsum (fun x ↦ ?_)
      (truncSpace_summable_site_abs u j)
  rw [truncPosPart_apply, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma lipschitzWith_truncPosPart :
    LipschitzWith 1 (truncPosPart (S := S) (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, truncSpace_norm_eq, truncSpace_norm_eq]
  refine Finset.sum_le_sum fun j _ ↦
    (truncSpace_summable_site_abs (truncPosPart u - truncPosPart v) j).tsum_le_tsum
      (fun x ↦ ?_) (truncSpace_summable_site_abs (u - v) j)
  simp only [lp.coeFn_sub, Pi.sub_apply, truncPosPart_apply]
  exact abs_max_sub_max_le_abs (u (j, x)) (v (j, x)) 0

/-- Combined positive-part and norm-ball clamping map on `TruncSpace S N`. -/
noncomputable def truncClamp (R : ℝ) (u : TruncSpace S N) : TruncSpace S N :=
  truncPosPart (truncRetract R u)

private lemma truncClamp_nonneg (R : ℝ) (u : TruncSpace S N) (p : Fin N × S) :
    0 ≤ truncClamp R u p :=
  truncPosPart_nonneg _ p

private lemma truncClamp_norm_le {R : ℝ} (hR : 0 ≤ R) (u : TruncSpace S N) :
    ‖truncClamp R u‖ ≤ R :=
  (truncPosPart_norm_le _).trans (truncRetract_norm_le hR u)

private lemma lipschitzWith_truncClamp {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (truncClamp (S := S) (N := N) R) :=
  ((lipschitzWith_truncPosPart (S := S) (N := N)).comp
    (lipschitzWith_truncRetract hR)).weaken (by norm_num)

private lemma truncClamp_eq_self {R : ℝ} {u : TruncSpace S N}
    (hu0 : ∀ p, 0 ≤ u p) (huR : ‖u‖ ≤ R) : truncClamp R u = u := by
  ext p
  simp [truncClamp, truncRetract, huR, hu0 p]

/-- Bilinear spatial coagulation pairing at site $x$ between cluster indices $j_1, j_2 \in
\mathrm{Fin}\, N$. -/
noncomputable def truncGainTerm (G : S → S → ℝ) (j₁ j₂ : Fin N)
    (u v : TruncSpace S N) (x : S) : ℝ :=
  u (j₁, x) * ∑' y : S, G x y * v (j₂, y)

lemma summable_truncKernel_mul {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (v : TruncSpace S N) (j : Fin N) (x : S) :
    Summable fun y : S ↦ G x y * v (j, y) :=
  ((truncSpace_summable_site_abs v j).mul_left B).of_norm_bounded fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hG.nonneg x y)]
    exact mul_le_mul_of_nonneg_right (hG.le x y) (abs_nonneg _)

lemma abs_tsum_truncKernel_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (v : TruncSpace S N) (j : Fin N) (x : S) :
    |∑' y : S, G x y * v (j, y)| ≤ B * ‖v‖ := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hs := summable_truncKernel_mul hG v j x
  calc |∑' y : S, G x y * v (j, y)|
      ≤ ∑' y : S, |G x y * v (j, y)| := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' y : S, B * |v (j, y)| :=
        hs.norm.tsum_le_tsum (fun y ↦ by
          rw [abs_mul, abs_of_nonneg (hG.nonneg x y)]
          exact mul_le_mul_of_nonneg_right (hG.le x y) (abs_nonneg _))
          ((truncSpace_summable_site_abs v j).mul_left B)
    _ = B * ∑' y : S, |v (j, y)| := (truncSpace_summable_site_abs v j).tsum_mul_left B
    _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_left (truncSpace_site_abs_le_norm v j) hB0

lemma summable_truncGainTerm [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N) (u v : TruncSpace S N) :
    Summable fun x : S ↦ |truncGainTerm G j₁ j₂ u v x| := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  refine ((truncSpace_summable_site_abs u j₁).mul_left (B * ‖v‖)).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun x ↦ ?_
  rw [truncGainTerm, abs_mul, mul_comm (B * ‖v‖)]
  exact mul_le_mul_of_nonneg_left (abs_tsum_truncKernel_le hG v j₂ x) (abs_nonneg _)

lemma truncGainTerm_nonneg {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) (x : S) : 0 ≤ truncGainTerm G j₁ j₂ w w x :=
  mul_nonneg (hw (j₁, x)) (tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y) (hw (j₂, y)))

lemma tsum_truncGainTerm_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) :
    ∑' x : S, truncGainTerm G j₁ j₂ w w x ≤
      B * (∑' x : S, w (j₁, x)) * (∑' y : S, w (j₂, y)) := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hs1 := (summable_truncGainTerm hG j₁ j₂ w w).of_abs
  have hw2 := truncSpace_summable_site w j₂
  have hw1 := truncSpace_summable_site w j₁
  have hpt (x : S) : truncGainTerm G j₁ j₂ w w x ≤
      (B * ∑' y : S, w (j₂, y)) * w (j₁, x) := by
    rw [truncGainTerm, mul_comm (B * _)]
    refine mul_le_mul_of_nonneg_left ?_ (hw (j₁, x))
    calc ∑' y : S, G x y * w (j₂, y)
        ≤ ∑' y : S, B * w (j₂, y) :=
          (summable_truncKernel_mul hG w j₂ x).tsum_le_tsum
            (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y) (hw (j₂, y))) (hw2.mul_left B)
      _ = B * ∑' y : S, w (j₂, y) := hw2.tsum_mul_left B
  calc ∑' x : S, truncGainTerm G j₁ j₂ w w x
      ≤ ∑' x : S, (B * ∑' y : S, w (j₂, y)) * w (j₁, x) :=
        hs1.tsum_le_tsum hpt (hw1.mul_left _)
    _ = (B * ∑' y : S, w (j₂, y)) * ∑' x : S, w (j₁, x) := hw1.tsum_mul_left _
    _ = B * (∑' x : S, w (j₁, x)) * (∑' y : S, w (j₂, y)) := by ring

private lemma tsum_abs_truncGainTerm_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N) (u v : TruncSpace S N) :
    ∑' x : S, |truncGainTerm G j₁ j₂ u v x| ≤ B * ‖u‖ * ‖v‖ := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  calc ∑' x : S, |truncGainTerm G j₁ j₂ u v x|
      ≤ ∑' x : S, (B * ‖v‖) * |u (j₁, x)| :=
        (summable_truncGainTerm hG j₁ j₂ u v).tsum_le_tsum (fun x ↦ by
          rw [truncGainTerm, abs_mul, mul_comm (B * ‖v‖)]
          exact mul_le_mul_of_nonneg_left (abs_tsum_truncKernel_le hG v j₂ x) (abs_nonneg _))
          ((truncSpace_summable_site_abs u j₁).mul_left (B * ‖v‖))
    _ = B * ‖v‖ * ∑' x : S, |u (j₁, x)| :=
        (truncSpace_summable_site_abs u j₁).tsum_mul_left (B * ‖v‖)
    _ ≤ B * ‖v‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_left (truncSpace_site_abs_le_norm u j₁) (by positivity)
    _ = B * ‖u‖ * ‖v‖ := by ring

private lemma tsum_abs_truncGainTerm_sub_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N)
    (u₁ u₂ v₁ v₂ : TruncSpace S N) :
    ∑' x : S, |truncGainTerm G j₁ j₂ u₁ v₁ x - truncGainTerm G j₁ j₂ u₂ v₂ x| ≤
      B * ‖v₁‖ * ‖u₁ - u₂‖ + B * ‖u₂‖ * ‖v₁ - v₂‖ := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hsub (x : S) :
      truncGainTerm G j₁ j₂ u₁ v₁ x - truncGainTerm G j₁ j₂ u₂ v₂ x =
        truncGainTerm G j₁ j₂ (u₁ - u₂) v₁ x + truncGainTerm G j₁ j₂ u₂ (v₁ - v₂) x := by
    have hs1 := summable_truncKernel_mul hG v₁ j₂ x
    have hs2 := summable_truncKernel_mul hG v₂ j₂ x
    have hts : (∑' y : S, G x y * (v₁ (j₂, y) - v₂ (j₂, y))) =
        (∑' y : S, G x y * v₁ (j₂, y)) - ∑' y : S, G x y * v₂ (j₂, y) := by
      rw [← hs1.tsum_sub hs2]; exact tsum_congr fun y ↦ by ring
    simp only [truncGainTerm, lp.coeFn_sub, Pi.sub_apply, hts]; ring
  have hs1 := summable_truncGainTerm hG j₁ j₂ (u₁ - u₂) v₁
  have hs2 := summable_truncGainTerm hG j₁ j₂ u₂ (v₁ - v₂)
  have hsum_sub : Summable fun x : S ↦
      |truncGainTerm G j₁ j₂ u₁ v₁ x - truncGainTerm G j₁ j₂ u₂ v₂ x| :=
    (hs1.add hs2).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ by
      rw [hsub x]; exact abs_add_le _ _
  calc ∑' x : S, |truncGainTerm G j₁ j₂ u₁ v₁ x - truncGainTerm G j₁ j₂ u₂ v₂ x|
      ≤ ∑' x : S, (|truncGainTerm G j₁ j₂ (u₁ - u₂) v₁ x| +
          |truncGainTerm G j₁ j₂ u₂ (v₁ - v₂) x|) :=
        hsum_sub.tsum_le_tsum (fun x ↦ by rw [hsub x]; exact abs_add_le _ _) (hs1.add hs2)
    _ = (∑' x : S, |truncGainTerm G j₁ j₂ (u₁ - u₂) v₁ x|) +
          ∑' x : S, |truncGainTerm G j₁ j₂ u₂ (v₁ - v₂) x| := hs1.tsum_add hs2
    _ ≤ B * ‖u₁ - u₂‖ * ‖v₁‖ + B * ‖u₂‖ * ‖v₁ - v₂‖ :=
        add_le_add (tsum_abs_truncGainTerm_le hG j₁ j₂ (u₁ - u₂) v₁)
          (tsum_abs_truncGainTerm_le hG j₁ j₂ u₂ (v₁ - v₂))
    _ = B * ‖v₁‖ * ‖u₁ - u₂‖ + B * ‖u₂‖ * ‖v₁ - v₂‖ := by ring

/-- Coordinate expression of the truncated Smoluchowski vector field on `TruncSpace S N`. -/
noncomputable def truncFieldRaw (N : ℕ+) (G : S → S → ℝ)
    (u : TruncSpace S N) (p : Fin N × S) : ℝ :=
  (∑ j : Fin N, if j.1 < p.1.1 then
    (((j.1 + 1 : ℕ) : ℝ) / ((p.1.1 + 1 : ℕ) : ℝ)) *
      (((j.1 + 1 : ℕ) : ℝ) * (((p.1.1 - j.1 : ℕ) : ℝ))) *
      truncGainTerm G j ⟨p.1.1 - j.1 - 1, by have := p.1.isLt; omega⟩ u u p.2
  else 0) -
  ((p.1.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N,
    ((j.1 + 1 : ℕ) : ℝ) * truncGainTerm G p.1 j u u p.2

lemma summable_truncFieldRaw [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (u : TruncSpace S N) (a : Fin N) :
    Summable fun x : S ↦ |truncFieldRaw N G u (a, x)| := by
  have hg : Summable fun x : S ↦ ∑ j : Fin N,
      if j.1 < a.1 then
        |(((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
          (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ)))| *
          |truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x|
      else 0 := by
    refine summable_sum fun j _ ↦ ?_
    split_ifs
    · exact (summable_truncGainTerm hG j _ u u).mul_left _
    · exact summable_zero
  have hl : Summable fun x : S ↦ ((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N,
      ((j.1 + 1 : ℕ) : ℝ) * |truncGainTerm G a j u u x| :=
    (summable_sum fun j _ ↦ (summable_truncGainTerm hG a j u u).mul_left _).mul_left _
  refine (hg.add hl).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · rw [abs_mul]
    · simp
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity)]

/-- The truncated Smoluchowski vector field as a map `TruncSpace S N → TruncSpace S N`. -/
noncomputable def truncField [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (u : TruncSpace S N) : TruncSpace S N :=
  truncSpaceOfFin (truncFieldRaw N G u) (summable_truncFieldRaw hG N u)

@[simp]
theorem truncField_apply [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (u : TruncSpace S N) (p : Fin N × S) :
    truncField hG N u p = truncFieldRaw N G u p :=
  truncSpaceOfFin_apply _ _ p

private lemma summable_abs_truncGainTerm_sub [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (j₁ j₂ : Fin N) (u v : TruncSpace S N) :
    Summable fun x : S ↦ |truncGainTerm G j₁ j₂ u u x - truncGainTerm G j₁ j₂ v v x| :=
  ((summable_truncGainTerm hG j₁ j₂ u u).add (summable_truncGainTerm hG j₁ j₂ v v)).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun _ ↦ abs_sub _ _

lemma truncField_norm_sub_le [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {R : ℝ} (hR : 0 ≤ R)
    {u v : TruncSpace S N} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖truncField hG N u - truncField hG N v‖ ≤
      (4 * (N : ℝ) ^ 4 * B * R) * ‖u - v‖ := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  have hpair (j₁ j₂ : Fin N) :
      ∑' x : S, |truncGainTerm G j₁ j₂ u u x - truncGainTerm G j₁ j₂ v v x| ≤
        2 * B * R * ‖u - v‖ := by
    calc ∑' x : S, |truncGainTerm G j₁ j₂ u u x - truncGainTerm G j₁ j₂ v v x|
        ≤ B * ‖u‖ * ‖u - v‖ + B * ‖v‖ * ‖u - v‖ := tsum_abs_truncGainTerm_sub_le hG j₁ j₂ u v u v
      _ ≤ B * R * ‖u - v‖ + B * R * ‖u - v‖ := by gcongr
      _ = 2 * B * R * ‖u - v‖ := by ring
  have ha_le (a : Fin N) :
      ∑' x : S, |truncField hG N u (a, x) - truncField hG N v (a, x)| ≤
        (4 * (N : ℝ) ^ 3 * B * R) * ‖u - v‖ := by
    have hcoeff_gain (j : Fin N) (hj : j.1 < a.1) :
        (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
          (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) ≤ (N : ℝ) ^ 2 := by
      have h1 : (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ hj.le)
      have hjN : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
      have hsubN : (((a.1 - j.1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.sub_le a.1 j.1).trans a.isLt.le
      calc (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
            (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ)))
          ≤ 1 * ((N : ℝ) * (N : ℝ)) := by gcongr
        _ = (N : ℝ) ^ 2 := by ring
    have haN : ((a.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast a.isLt
    let T1 (j : Fin N) (x : S) : ℝ :=
      if j.1 < a.1 then (N : ℝ) ^ 2 *
        |truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x -
          truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ v v x|
      else 0
    let T2 (j : Fin N) (x : S) : ℝ :=
      (N : ℝ) ^ 2 * |truncGainTerm G a j u u x - truncGainTerm G a j v v x|
    have hsT1 (j : Fin N) : Summable (T1 j) := by
      by_cases hj : j.1 < a.1
      · simp only [T1, hj, ↓reduceIte]
        exact (summable_abs_truncGainTerm_sub hG j _ u v).mul_left _
      · simp only [T1, hj, ↓reduceIte]
        exact summable_zero
    have hsT2 (j : Fin N) : Summable (T2 j) :=
      (summable_abs_truncGainTerm_sub hG a j u v).mul_left _
    have hs_rhs : Summable fun x : S ↦ (∑ j : Fin N, T1 j x) + ∑ j : Fin N, T2 j x :=
      (summable_sum fun j _ ↦ hsT1 j).add (summable_sum fun j _ ↦ hsT2 j)
    have hpt (x : S) : |truncField hG N u (a, x) - truncField hG N v (a, x)| ≤
        (∑ j : Fin N, T1 j x) + ∑ j : Fin N, T2 j x := by
      simp only [truncField_apply, truncFieldRaw]
      have hsub1 : (∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x else 0) -
          (∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ v v x else 0) =
          ∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              (truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x -
                truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ v v x) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 < a.1
        · simp [hj, mul_sub]
        · simp [hj]
      have hsub2 : ((a.1 + 1 : ℕ) : ℝ) * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
            truncGainTerm G a j u u x) -
          ((a.1 + 1 : ℕ) : ℝ) * (∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
            truncGainTerm G a j v v x) =
          ((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
            (truncGainTerm G a j u u x - truncGainTerm G a j v v x) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsplit : ((∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x else 0) -
            ((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
              truncGainTerm G a j u u x) -
          ((∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ v v x else 0) -
            ((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
              truncGainTerm G a j v v x) =
          (∑ j : Fin N, if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              (truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ u u x -
                truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ v v x) else 0) -
            ((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
              (truncGainTerm G a j u u x - truncGainTerm G a j v v x) := by
        linarith [hsub1, hsub2]
      rw [hsplit]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        dsimp [T1]; split_ifs with hj
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (hcoeff_gain j hj) (abs_nonneg _)
        · simp
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        calc ((a.1 + 1 : ℕ) : ℝ) *
              |∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
                (truncGainTerm G a j u u x - truncGainTerm G a j v v x)|
            ≤ ((a.1 + 1 : ℕ) : ℝ) *
                ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) *
                  |truncGainTerm G a j u u x - truncGainTerm G a j v v x| := by
              refine mul_le_mul_of_nonneg_left
                ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
                (by positivity)
              rw [abs_mul, abs_of_nonneg (by positivity)]
          _ = ∑ j : Fin N, ((a.1 + 1 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) *
                |truncGainTerm G a j u u x - truncGainTerm G a j v v x| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ j : Fin N, T2 j x := Finset.sum_le_sum fun j _ ↦ by
              have hjN : ((j.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
              dsimp [T2]; exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    calc ∑' x : S, |truncField hG N u (a, x) - truncField hG N v (a, x)|
        ≤ ∑' x : S, ((∑ j : Fin N, T1 j x) + ∑ j : Fin N, T2 j x) :=
          (truncSpace_summable_site_abs (truncField hG N u - truncField hG N v) a).tsum_le_tsum
            hpt hs_rhs
      _ = (∑ j : Fin N, ∑' x : S, T1 j x) + ∑ j : Fin N, ∑' x : S, T2 j x := by
          rw [(summable_sum fun j _ ↦ hsT1 j).tsum_add (summable_sum fun j _ ↦ hsT2 j),
            Summable.tsum_finsetSum (fun j _ ↦ hsT1 j),
            Summable.tsum_finsetSum (fun j _ ↦ hsT2 j)]
      _ ≤ (∑ _j : Fin N, (N : ℝ) ^ 2 * (2 * B * R * ‖u - v‖)) +
            ∑ _j : Fin N, (N : ℝ) ^ 2 * (2 * B * R * ‖u - v‖) := by
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
          · by_cases hj : j.1 < a.1
            · simp only [T1, hj, ↓reduceIte]
              rw [(summable_abs_truncGainTerm_sub hG j _ u v).tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (hpair j _) (by positivity)
            · simp only [T1, hj, ↓reduceIte, tsum_zero]; positivity
          · dsimp [T2]; rw [(summable_abs_truncGainTerm_sub hG a j u v).tsum_mul_left]
            exact mul_le_mul_of_nonneg_left (hpair a j) (by positivity)
      _ = (4 * (N : ℝ) ^ 3 * B * R) * ‖u - v‖ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [truncSpace_norm_eq]
  calc ∑ a : Fin N, ∑' x : S, |(truncField hG N u - truncField hG N v) (a, x)|
      ≤ ∑ _a : Fin N, (4 * (N : ℝ) ^ 3 * B * R) * ‖u - v‖ :=
        Finset.sum_le_sum fun a _ ↦ ha_le a
    _ = (4 * (N : ℝ) ^ 4 * B * R) * ‖u - v‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Globally Lipschitz modified truncated coagulation vector field obtained by precomposing
`truncField` with `truncClamp`. -/
noncomputable def truncFieldMod [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (R : ℝ) (u : TruncSpace S N) : TruncSpace S N :=
  truncField hG N (truncClamp R u)

lemma lipschitzWith_truncFieldMod [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {R : ℝ} (hR : 0 ≤ R) (hRpos : 0 < R) :
    LipschitzWith ⟨8 * (N : ℝ) ^ 4 * B * R, by have := hG.nonneg_bound; positivity⟩
      (truncFieldMod (S := S) hG N R) := by
  have hB0 : 0 ≤ B := hG.nonneg_bound
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖truncField hG N (truncClamp R u) - truncField hG N (truncClamp R v)‖
      ≤ (4 * (N : ℝ) ^ 4 * B * R) * ‖truncClamp R u - truncClamp R v‖ :=
        truncField_norm_sub_le hG N hR (truncClamp_norm_le hR u) (truncClamp_norm_le hR v)
    _ ≤ (4 * (N : ℝ) ^ 4 * B * R) * (2 * ‖u - v‖) := by
        gcongr
        have hd := (lipschitzWith_truncClamp (S := S) (N := N) hRpos).dist_le_mul u v
        simp only [dist_eq_norm, NNReal.coe_ofNat] at hd
        exact hd
    _ = (⟨8 * (N : ℝ) ^ 4 * B * R, by positivity⟩ : ℝ≥0) * ‖u - v‖ := by
        dsimp; ring

lemma truncInit_summable {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (N : ℕ+) (j : Fin N) :
    Summable fun x : S ↦ |lam0 (truncSize j) x| := by
  have hsum2 : Summable fun x : S ↦ localMoment (fun _ ↦ lam0) 2 x 0 :=
    ((globalMomentENN_lt_top_iff h0).1 hM2_glob).2
  refine hsum2.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_
  rw [abs_of_nonneg (h0 (truncSize j) x)]
  have hj_le : lam0 (truncSize j) x ≤ ((truncSize j : ℕ) : ℝ) ^ 2 * lam0 (truncSize j) x := by
    have h1 : (1 : ℝ) ≤ ((truncSize j : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((truncSize j : ℕ) : ℝ) := by exact_mod_cast (truncSize j).pos
      nlinarith
    exact le_mul_of_one_le_left (h0 _ x) h1
  have hloc_sum : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ 2 * lam0 i x :=
    (localMomentENN_lt_top_iff (fun i ↦ h0 i x)).1 (hM2_loc x)
  exact hj_le.trans (hloc_sum.le_tsum (truncSize j) fun i _ ↦
    mul_nonneg (by positivity) (h0 i x))

/-- Initial datum $\lambda_0$ restricted to cluster sizes $1, \dots, N$ in `TruncSpace S N`. -/
noncomputable def truncInit (N : ℕ+) {lam0 : ℕ+ → S → ℝ}
    (h0 : ∀ i x, 0 ≤ lam0 i x) (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) : TruncSpace S N :=
  truncSpaceOfFin (fun p ↦ lam0 (truncSize p.1) p.2)
    (truncInit_summable h0 hM2_loc hM2_glob N)

@[simp]
theorem truncInit_apply (N : ℕ+) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (p : Fin N × S) :
    truncInit N h0 hM2_loc hM2_glob p = lam0 (truncSize p.1) p.2 :=
  truncSpaceOfFin_apply _ _ p

lemma truncSol_clamp_radius {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    globalMomentENN (fun _ ↦ lam0) 1 0 < ⊤ :=
  (globalMomentENN_mono_degree (by norm_num : 1 ≤ 2) h0).trans_lt hM2_glob

lemma truncSol_radius_pos {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x) :
    0 < globalMoment (fun _ ↦ lam0) 1 0 + 1 := by
  have hm1_nn : 0 ≤ globalMoment (fun _ ↦ lam0) 1 0 :=
    tsum_nonneg fun x ↦ localMoment_nonneg fun k ↦ h0 k x
  linarith

/-- The global solution $t \mapsto \lambda^{(N)}_t \in X_N$ of the finite-mass-cutoff truncated
Smoluchowski system (`prop:coag-truncated-ode-wp`), obtained via the globally Lipschitz modified
autonomous ODE on `TruncSpace S N`. -/
noncomputable def truncSol [Nonempty S] (N : ℕ+) {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) : ℝ → TruncSpace S N :=
  ODE.globalSolution (truncFieldMod hG N (globalMoment (fun _ ↦ lam0) 1 0 + 1))
    (lipschitzWith_truncFieldMod hG N (truncSol_radius_pos h0).le (truncSol_radius_pos h0))
    (truncInit N h0 hM2_loc hM2_glob)

private lemma truncSol_zero [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    truncSol N hG h0 hM2_loc hM2_glob 0 = truncInit N h0 hM2_loc hM2_glob :=
  ODE.globalSolution_zero _ _ _

private lemma continuous_truncSol [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    Continuous (truncSol N hG h0 hM2_loc hM2_glob) :=
  ODE.continuous_globalSolution_apply _ _ _

private lemma hasDerivAt_truncSol [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (s : ℝ) :
    HasDerivAt (truncSol N hG h0 hM2_loc hM2_glob)
      (truncFieldMod hG N (globalMoment (fun _ ↦ lam0) 1 0 + 1)
        (truncSol N hG h0 hM2_loc hM2_glob s)) s :=
  ODE.hasDerivAt_globalSolution _ _ _ s

/-- Extension of `truncSol` to `ℝ → ℕ+ → S → ℝ` setting cluster densities of size $k > N$ to $0$. -/
noncomputable def truncSolSeq [Nonempty S] (N : ℕ+) {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (t : ℝ) (k : ℕ+) (x : S) : ℝ :=
  if h : (k : ℕ) ≤ N then
    truncSol N hG h0 hM2_loc hM2_glob t (⟨(k : ℕ) - 1, by have := k.pos; omega⟩, x)
  else 0

theorem truncSolSeq_def [Nonempty S] (N : ℕ+) {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (t : ℝ) (k : ℕ+) (x : S) :
    truncSolSeq N hG h0 hM2_loc hM2_glob t k x =
      if h : (k : ℕ) ≤ N then
        truncSol N hG h0 hM2_loc hM2_glob t (⟨(k : ℕ) - 1, by have := k.pos; omega⟩, x)
      else 0 := rfl

lemma truncSolSeq_eq_truncSol [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (t : ℝ) (j : Fin N) (x : S) :
    truncSolSeq N hG h0 hM2_loc hM2_glob t (truncSize j) x =
      truncSol N hG h0 hM2_loc hM2_glob t (j, x) := by
  have hle : j.1 + 1 ≤ (N : ℕ) := j.isLt
  simp only [truncSolSeq, truncSize_coe, hle, ↓reduceDIte]
  congr 2

lemma localMoment_truncSolSeq [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (m : ℕ) (x : S) (t : ℝ) :
    localMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) m x t =
      truncLocalMomentCLM S N m x (truncSol N hG h0 hM2_loc hM2_glob t) := by
  rw [localMoment_def, truncLocalMomentCLM_apply]
  have hfin : (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ m * truncSolSeq N hG h0 hM2_loc hM2_glob t k x) =
      ∑ k ∈ Finset.Icc (1 : ℕ+) N,
        ((k : ℕ) : ℝ) ^ m * truncSolSeq N hG h0 hM2_loc hM2_glob t k x := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or] at hk
    have hgt : ¬ (k : ℕ) ≤ N := by
      rcases hk with h1 | h2
      · exfalso; exact h1 k.pos
      · exact h2
    simp [truncSolSeq, hgt]
  rw [hfin]
  refine Finset.sum_nbij'
    (fun k ↦ if h : (k : ℕ) ≤ N then ⟨(k : ℕ) - 1, by have := k.pos; omega⟩ else ⟨0, N.pos⟩)
    truncSize
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_Icc.2 ⟨(truncSize j).pos, truncSize_le j⟩)
    (fun k hk ↦ by
      have hle : (k : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hk).2
      simp only [hle, ↓reduceDIte]
      exact PNat.coe_inj.1 (by have := k.pos; simp [truncSize]; omega))
    (fun j _ ↦ by
      have hle : ((truncSize j : ℕ+) : ℕ) ≤ N := truncSize_le j
      simp only [hle, ↓reduceDIte]
      exact Fin.ext (by simp [truncSize]))
    fun k hk ↦ ?_
  have hle : (k : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hk).2
  simp only [hle, ↓reduceDIte]
  have heq : truncSolSeq N hG h0 hM2_loc hM2_glob t k x =
      truncSol N hG h0 hM2_loc hM2_glob t (⟨(k : ℕ) - 1, by have := k.pos; omega⟩, x) := by
    dsimp [truncSolSeq]; simp only [hle, ↓reduceDIte]
  rw [heq]
  have hcast : (((⟨(k : ℕ) - 1, by have := k.pos; omega⟩ : Fin N).1 + 1 : ℕ) : ℝ) =
      ((k : ℕ) : ℝ) := by
    have := k.pos; dsimp only; norm_cast; omega
  rw [hcast]

lemma globalMoment_truncSolSeq [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) (m : ℕ) (t : ℝ) :
    globalMoment (truncSolSeq N hG h0 hM2_loc hM2_glob) m t =
      truncGlobalMomentCLM S N m (truncSol N hG h0 hM2_loc hM2_glob t) := by
  rw [globalMoment_def]
  simp_rw [localMoment_truncSolSeq, truncLocalMomentCLM_apply, truncGlobalMomentCLM_apply]
  rw [Summable.tsum_finsetSum fun j _ ↦
    (truncSpace_summable_site (truncSol N hG h0 hM2_loc hM2_glob t) j).mul_left _]
  exact Finset.sum_congr rfl fun j _ ↦
    (truncSpace_summable_site (truncSol N hG h0 hM2_loc hM2_glob t) j).tsum_mul_left _

lemma truncLocalMomentCLM_pow_truncField [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (m : ℕ) (hm : 1 ≤ m)
    (w : TruncSpace S N) (x : S) :
    truncLocalMomentCLM S N m x (truncField hG N w) =
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (m - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x) -
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x := by
  simp only [truncLocalMomentCLM_apply, truncField_apply, truncFieldRaw]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · have hstep1 (a : Fin N) :
        ((a.1 + 1 : ℕ) : ℝ) ^ m * ∑ j : Fin N, (if j.1 < a.1 then
            (((j.1 + 1 : ℕ) : ℝ) / ((a.1 + 1 : ℕ) : ℝ)) *
              (((j.1 + 1 : ℕ) : ℝ) * (((a.1 - j.1 : ℕ) : ℝ))) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ w w x else 0) =
          ∑ j : Fin N, if j.1 < a.1 then
            ((a.1 + 1 : ℕ) : ℝ) ^ (m - 1) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 *
              (((a.1 - j.1 : ℕ) : ℝ)) *
              truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ w w x else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · have hpow : ((a.1 + 1 : ℕ) : ℝ) ^ m =
            ((a.1 + 1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ) ^ (m - 1) := by
          calc ((a.1 + 1 : ℕ) : ℝ) ^ m = ((a.1 + 1 : ℕ) : ℝ) ^ (1 + (m - 1)) := by
                congr 1; omega
            _ = ((a.1 + 1 : ℕ) : ℝ) * ((a.1 + 1 : ℕ) : ℝ) ^ (m - 1) := by rw [pow_add, pow_one]
        have ha0 : ((a.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hpow]; field_simp
      · simp
    simp_rw [hstep1]
    rw [← Fintype.sum_prod_type' (fun (a j : Fin N) ↦ if j.1 < a.1 then
      ((a.1 + 1 : ℕ) : ℝ) ^ (m - 1) * ((j.1 + 1 : ℕ) : ℝ) ^ 2 *
        (((a.1 - j.1 : ℕ) : ℝ)) *
        truncGainTerm G j ⟨a.1 - j.1 - 1, by have := a.isLt; omega⟩ w w x else 0)]
    rw [← Finset.sum_filter (p := fun p : Fin N × Fin N ↦ p.2.1 < p.1.1)]
    refine Finset.sum_nbij'
      (fun p ↦ (p.2, ⟨p.1.1 - p.2.1 - 1, by have := p.1.isLt; omega⟩))
      (fun q ↦ (if h : q.1.1 + q.2.1 + 1 < (N : ℕ) then
        ⟨q.1.1 + q.2.1 + 1, h⟩ else ⟨0, N.pos⟩, q.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; have := p.1.isLt; omega⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp only [hq.2, ↓reduceDIte]; omega⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hp' : p.2.1 < p.1.1 := hp.2
      have hlt : p.2.1 + (p.1.1 - p.2.1 - 1) + 1 < (N : ℕ) := by have := p.1.isLt; omega
      refine Prod.ext ?_ rfl
      simp only [hlt, ↓reduceDIte]
      exact Fin.ext (by simp only; omega)
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hq' : q.1.1 + q.2.1 + 1 < (N : ℕ) := hq.2
      exact Prod.ext rfl (Fin.ext (by simp only [hq', ↓reduceDIte]; omega))
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hp' : p.2.1 < p.1.1 := hp.2
      have hsum_eq : p.2.1 + (p.1.1 - p.2.1 - 1) + 2 = p.1.1 + 1 := by omega
      have hsub_eq : p.1.1 - p.2.1 = (p.1.1 - p.2.1 - 1) + 1 := by omega
      simp only [hsum_eq, ← hsub_eq]
  · have hloss (a : Fin N) :
        ((a.1 + 1 : ℕ) : ℝ) ^ m *
          (((a.1 + 1 : ℕ) : ℝ) * ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) * truncGainTerm G a j w w x) =
        ∑ j : Fin N, ((a.1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((j.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G a j w w x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; ring
    simp_rw [hloss]
    rw [← Fintype.sum_prod_type' (fun (a j : Fin N) ↦
      ((a.1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((j.1 + 1 : ℕ) : ℝ) * truncGainTerm G a j w w x)]

lemma truncGlobalMomentCLM_pow_truncField [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) (m : ℕ) (hm : 1 ≤ m)
    (w : TruncSpace S N) :
    truncGlobalMomentCLM S N m (truncField hG N w) =
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (m - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x) -
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          ∑' x : S, truncGainTerm G p.1 p.2 w w x := by
  have hswap : truncGlobalMomentCLM S N m (truncField hG N w) =
      ∑' x : S, truncLocalMomentCLM S N m x (truncField hG N w) := by
    simp_rw [truncGlobalMomentCLM_apply, truncLocalMomentCLM_apply]
    rw [Summable.tsum_finsetSum fun j _ ↦
      (truncSpace_summable_site (truncField hG N w) j).mul_left _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ((truncSpace_summable_site (truncField hG N w) j).tsum_mul_left _).symm
  rw [hswap]
  simp_rw [truncLocalMomentCLM_pow_truncField hG N m hm w]
  have hs_g : Summable fun x : S ↦
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (m - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x :=
    summable_sum fun p _ ↦ ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).mul_left _
  have hs_l : Summable fun x : S ↦
      ∑ p : Fin N × Fin N,
        ((p.1.1 + 1 : ℕ) : ℝ) ^ (m + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x :=
    summable_sum fun p _ ↦ ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).mul_left _
  rw [hs_g.tsum_sub hs_l,
    Summable.tsum_finsetSum fun p _ ↦ ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).mul_left _,
    Summable.tsum_finsetSum fun p _ ↦ ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).mul_left _]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).tsum_mul_left _
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact ((summable_truncGainTerm hG p.1 p.2 w w).of_abs).tsum_mul_left _

lemma truncLocalMomentCLM_one_truncField_nonpos [Nonempty S] {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) (N : ℕ+) {w : TruncSpace S N}
    (hw : ∀ p, 0 ≤ w p) (x : S) :
    truncLocalMomentCLM S N 1 x (truncField hG N w) ≤ 0 := by
  rw [truncLocalMomentCLM_pow_truncField hG N 1 le_rfl w x]
  refine sub_nonpos.2 ?_
  calc ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
        ((p.1.1 + p.2.1 + 2 : ℕ) : ℝ) ^ (1 - 1) *
          ((p.1.1 + 1 : ℕ) : ℝ) ^ 2 * ((p.2.1 + 1 : ℕ) : ℝ) *
          truncGainTerm G p.1 p.2 w w x
      = ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1.1 + p.2.1 + 1 < (N : ℕ)),
          ((p.1.1 + 1 : ℕ) : ℝ) ^ (1 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
            truncGainTerm G p.1 p.2 w w x :=
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [Nat.sub_self, pow_zero, one_mul, show (1 + 1 : ℕ) = 2 by rfl]
    _ ≤ ∑ p : Fin N × Fin N,
          ((p.1.1 + 1 : ℕ) : ℝ) ^ (1 + 1) * ((p.2.1 + 1 : ℕ) : ℝ) *
            truncGainTerm G p.1 p.2 w w x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
          mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (truncGainTerm_nonneg hG p.1 p.2 hw x)

/-- Nonnegativity of `truncSol` for all $t \ge 0$ (`prop:coag-truncated-ode-wp` (i)). -/
theorem truncSol_nonneg [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) {t : ℝ} (ht : 0 ≤ t) (p : Fin N × S) :
    0 ≤ truncSol N hG h0 hM2_loc hM2_glob t p := by
  let R : ℝ := globalMoment (fun _ ↦ lam0) 1 0 + 1
  have hR : 0 < R := truncSol_radius_pos h0
  let u := truncSol N hG h0 hM2_loc hM2_glob
  have hu_der : ∀ s, HasDerivAt u (truncFieldMod hG N R (u s)) s :=
    hasDerivAt_truncSol hG h0 hM2_loc hM2_glob
  have hu0 : u 0 = truncInit N h0 hM2_loc hM2_glob :=
    truncSol_zero hG h0 hM2_loc hM2_glob
  by_contra hneg
  push Not at hneg
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by
    change u t p < 0 at hneg
    rw [← h, hu0, truncInit_apply] at hneg
    exact hneg.not_ge (h0 _ _)
  let φ : ℝ → ℝ := fun s ↦ truncEvalCLM S N p (u s)
  have hφ_cont : Continuous φ :=
    (truncEvalCLM S N p).continuous.comp (continuous_truncSol hG h0 hM2_loc hM2_glob)
  have hφ_der (s : ℝ) : HasDerivAt φ (truncFieldMod hG N R (u s) p) s := by
    have h1 := (truncEvalCLM S N p).hasFDerivAt.comp_hasDerivAt s (hu_der s)
    change HasDerivAt (fun s ↦ (truncEvalCLM S N p) (u s))
      ((truncEvalCLM S N p) (truncFieldMod hG N R (u s))) s at h1
    dsimp only [φ]
    simpa only [truncEvalCLM_apply] using h1
  let S₀ : Set ℝ := {s ∈ Icc 0 t | 0 ≤ u s p}
  have hS₀_ne : S₀.Nonempty := ⟨0, ⟨le_rfl, ht⟩, by
    rw [hu0, truncInit_apply]; exact h0 _ _⟩
  have hS₀_bdd : BddAbove S₀ := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS₀_closed : IsClosed S₀ :=
    isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
  set t₀ : ℝ := sSup S₀
  have ht₀_mem : t₀ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦
    hneg.not_ge (h ▸ ht₀_mem.2)
  have hφ_neg : ∀ s ∈ Ioo t₀ t, u s p < 0 := by
    intro s hs
    by_contra hs_nn
    push Not at hs_nn
    have hs_mem : s ∈ S₀ := ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hs_nn⟩
    exact hs.1.not_ge (le_csSup hS₀_bdd hs_mem)
  have hφ_nonneg_deriv : ∀ s ∈ interior (Icc t₀ t), 0 ≤ deriv φ s := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hφ_der s).deriv]
    have hclamp0 : truncClamp R (u s) p = 0 := by
      have hret : truncRetract R (u s) p ≤ 0 := by
        rw [truncRetract_apply]
        split_ifs
        · exact (hφ_neg s hs).le
        · exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg hR.le (norm_nonneg _)) (hφ_neg s hs).le
      simp [truncClamp, truncPosPart_apply, hret]
    simp only [truncFieldMod, truncField_apply, truncFieldRaw, truncGainTerm, hclamp0, zero_mul,
      mul_zero, Finset.sum_const_zero, sub_zero]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (truncGainTerm_nonneg hG j _ (truncClamp_nonneg R (u s)) p.2)
    · exact le_rfl
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) hφ_cont.continuousOn
    (fun s _ ↦ (hφ_der s).differentiableAt.differentiableWithinAt) hφ_nonneg_deriv
  have hle := hmono ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  change u t₀ p ≤ u t p at hle
  linarith [ht₀_mem.2, hneg]

/-- Sitewise first-moment monotonicity, uniform $\ell^1$ norm bound, clamping identity, and
unmodified Banach ODE satisfaction on $[0, \infty)$ (`prop:coag-truncated-ode-wp` (i)--(ii)). -/
theorem truncSol_m1_and_clamp [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) :
    let u := truncSol N hG h0 hM2_loc hM2_glob
    let R := globalMoment (fun _ ↦ lam0) 1 0 + 1
    (∀ x : S, AntitoneOn (fun t ↦ truncLocalMomentCLM S N 1 x (u t)) (Ici 0)) ∧
    (∀ t ≥ 0, ‖u t‖ ≤ globalMoment (fun _ ↦ lam0) 1 0) ∧
    (∀ t ≥ 0, truncClamp R (u t) = u t) ∧
    (∀ t ≥ 0, HasDerivAt u (truncField hG N (u t)) t) := by
  intro u R
  have hR : 0 < R := truncSol_radius_pos h0
  have hu_der (s : ℝ) : HasDerivAt u (truncFieldMod hG N R (u s)) s :=
    hasDerivAt_truncSol hG h0 hM2_loc hM2_glob s
  have hu0 : u 0 = truncInit N h0 hM2_loc hM2_glob :=
    truncSol_zero hG h0 hM2_loc hM2_glob
  have hm1_anti (x : S) : AntitoneOn (fun t ↦ truncLocalMomentCLM S N 1 x (u t)) (Ici 0) := by
    have hu_cont : Continuous u := continuous_truncSol hG h0 hM2_loc hM2_glob
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((truncLocalMomentCLM S N 1 x).continuous.comp hu_cont).continuousOn
      (fun s _ ↦ ((truncLocalMomentCLM S N 1 x).hasFDerivAt.comp_hasDerivAt s
        (hu_der s)).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    have hda := (truncLocalMomentCLM S N 1 x).hasFDerivAt.comp_hasDerivAt s (hu_der s)
    change HasDerivAt (fun t ↦ (truncLocalMomentCLM S N 1 x) (u t))
      ((truncLocalMomentCLM S N 1 x) (truncFieldMod hG N R (u s))) s at hda
    rw [hda.deriv]
    exact truncLocalMomentCLM_one_truncField_nonpos hG N (truncClamp_nonneg R (u s)) x
  have hm1_0_le (x : S) :
      truncLocalMomentCLM S N 1 x (u 0) ≤ localMoment (fun _ ↦ lam0) 1 x 0 := by
    rw [truncLocalMomentCLM_apply, hu0]
    have hloc1 : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ 1 * lam0 i x :=
      (localMomentENN_lt_top_iff (fun i ↦ h0 i x)).1
        ((localMomentENN_mono_degree (by norm_num : 1 ≤ 2) (fun i ↦ h0 i x)).trans_lt
          (hM2_loc x))
    rw [localMoment_def]
    have hfin_sum : (∑ j : Fin N,
          ((j.1 + 1 : ℕ) : ℝ) ^ 1 * truncInit N h0 hM2_loc hM2_glob (j, x)) =
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ 1 * lam0 i x :=
      Finset.sum_nbij' truncSize
        (fun i ↦ if h : (i : ℕ) ≤ N then ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ else ⟨0, N.pos⟩)
        (fun j _ ↦ Finset.mem_Icc.2 ⟨(truncSize j).pos, truncSize_le j⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by
          have hle : ((truncSize j : ℕ+) : ℕ) ≤ N := truncSize_le j
          split_ifs
          exact Fin.ext (by simp [truncSize]))
        (fun i hi ↦ by
          have hle : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
          split_ifs
          exact PNat.coe_inj.1 (by have := i.pos; simp [truncSize]; omega))
        fun j _ ↦ by simp [truncInit_apply, truncSize]
    rw [hfin_sum]
    exact hloc1.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
      mul_nonneg (by positivity) (h0 i x)
  have hglob1_sum : Summable fun x : S ↦ localMoment (fun _ ↦ lam0) 1 x 0 :=
    ((globalMomentENN_lt_top_iff h0).1 (truncSol_clamp_radius h0 hM2_glob)).2
  have hnorm_le (t : ℝ) (ht : 0 ≤ t) : ‖u t‖ ≤ globalMoment (fun _ ↦ lam0) 1 0 := by
    have hnn := truncSol_nonneg (N := N) hG h0 hM2_loc hM2_glob ht
    have hm1_sum_t : Summable fun x : S ↦ truncLocalMomentCLM S N 1 x (u t) := by
      simp_rw [truncLocalMomentCLM_apply]
      exact summable_sum fun j _ ↦ (truncSpace_summable_site (u t) j).mul_left _
    have hu_sum_eq : ‖u t‖ = ∑ j : Fin N, ∑' x : S, u t (j, x) := by
      rw [truncSpace_norm_eq]
      exact Finset.sum_congr rfl fun j _ ↦ tsum_congr fun x ↦ abs_of_nonneg (hnn (j, x))
    have hu_le_m1 : (∑ j : Fin N, ∑' x : S, u t (j, x)) ≤
        ∑' x : S, truncLocalMomentCLM S N 1 x (u t) := by
      have hm1_eq : (∑' x : S, truncLocalMomentCLM S N 1 x (u t)) =
          ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 1 * ∑' x : S, u t (j, x) := by
        simp_rw [truncLocalMomentCLM_apply]
        rw [Summable.tsum_finsetSum fun j _ ↦ (truncSpace_summable_site (u t) j).mul_left _]
        exact Finset.sum_congr rfl fun j _ ↦ (truncSpace_summable_site (u t) j).tsum_mul_left _
      rw [hm1_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) ^ 1 := by simp
      exact le_mul_of_one_le_left (tsum_nonneg fun x ↦ hnn (j, x)) hj1
    calc ‖u t‖ = ∑ j : Fin N, ∑' x : S, u t (j, x) := hu_sum_eq
      _ ≤ ∑' x : S, truncLocalMomentCLM S N 1 x (u t) := hu_le_m1
      _ ≤ ∑' x : S, localMoment (fun _ ↦ lam0) 1 x 0 :=
          hm1_sum_t.tsum_le_tsum (fun x ↦ (hm1_anti x le_rfl ht ht).trans (hm1_0_le x)) hglob1_sum
      _ = globalMoment (fun _ ↦ lam0) 1 0 := rfl
  have hclamp (t : ℝ) (ht : 0 ≤ t) : truncClamp R (u t) = u t :=
    truncClamp_eq_self (truncSol_nonneg hG h0 hM2_loc hM2_glob ht)
      ((hnorm_le t ht).trans (by dsimp [R]; linarith))
  refine ⟨hm1_anti, hnorm_le, hclamp, fun t ht ↦ ?_⟩
  simpa only [truncFieldMod, hclamp t ht] using hu_der t

/-- Coordinatewise ODE satisfaction for `truncSolSeq` on $[0, \infty)$
(`prop:coag-truncated-ode-wp` (i)). -/
theorem truncSol_ode_coord [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) (x : S) :
    let lamN := truncSolSeq N hG h0 hM2_loc hM2_glob
    HasDerivAt (fun s ↦ lamN s (truncSize j) x)
      ((∑' y : S, ∑ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
        (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
          G x y * lamN t i x * lamN t (truncSize j - i) y) -
        ((truncSize j : ℕ) : ℝ) * lamN t (truncSize j) x *
          ∑' y : S, ∑ i ∈ Finset.Icc (1 : ℕ+) N,
            ((i : ℕ) : ℝ) * G x y * lamN t i y) t := by
  intro lamN
  let u := truncSol N hG h0 hM2_loc hM2_glob
  have hu_der := (truncSol_m1_and_clamp (N := N) hG h0 hM2_loc hM2_glob).2.2.2 t ht
  have h1 := (truncEvalCLM S N (j, x)).hasFDerivAt.comp_hasDerivAt t hu_der
  have hfun : (fun s ↦ lamN s (truncSize j) x) = fun s ↦ truncEvalCLM S N (j, x) (u s) :=
    funext fun s ↦ by
      rw [truncEvalCLM_apply]; exact truncSolSeq_eq_truncSol hG h0 hM2_loc hM2_glob s j x
  rw [hfun]
  refine h1.congr_deriv ?_
  rw [truncEvalCLM_apply, truncField_apply, truncFieldRaw]
  congr 1
  · have hsum_j : ∀ i ∈ Finset.Ico (1 : ℕ+) (truncSize j),
        Summable fun y : S ↦
          (((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
            (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) *
            G x y * lamN t i x * lamN t (truncSize j - i) y := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hkj_le : ((truncSize j - i : ℕ+) : ℕ) ≤ N :=
        (pnat_sub_lt hi.2).le.trans (truncSize_le j)
      set k' : Fin N := ⟨((truncSize j - i : ℕ+) : ℕ) - 1, by
        have := (truncSize j - i).pos; omega⟩
      have heq_y (y : S) : lamN t (truncSize j - i) y = u t (k', y) := by
        simp [lamN, truncSolSeq, hkj_le, k', u]
      simp_rw [heq_y]
      exact ((summable_truncKernel_mul hG (u t) k' x).mul_left
        ((((i : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
          (((i : ℕ) : ℝ) * (((truncSize j - i : ℕ+) : ℕ) : ℝ)) * lamN t i x)).congr
        fun y ↦ by ring
    rw [Summable.tsum_finsetSum hsum_j, ← Finset.sum_filter (p := fun a : Fin N ↦ a.1 < j.1)]
    refine Finset.sum_nbij' (fun a ↦ truncSize a)
      (fun i ↦ if h : (i : ℕ) ≤ N then ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ else ⟨0, N.pos⟩)
      (fun a ha ↦ ?_) (fun i hi ↦ ?_) (fun a _ ↦ ?_) (fun i hi ↦ ?_) (fun a ha ↦ ?_)
    · rw [Finset.mem_filter] at ha
      rw [Finset.mem_Ico]
      exact ⟨(truncSize a).pos, by change a.1 + 1 < j.1 + 1; omega⟩
    · rw [Finset.mem_Ico] at hi
      have hiN : (i : ℕ) ≤ N := by exact_mod_cast (hi.2.le.trans (truncSize_le j))
      have hlt : (i : ℕ) < j.1 + 1 := by exact_mod_cast hi.2
      rw [Finset.mem_filter]; split_ifs
      exact ⟨Finset.mem_univ _, by change (i : ℕ) - 1 < j.1; have := i.pos; omega⟩
    · have haN : ((truncSize a : ℕ+) : ℕ) ≤ N := truncSize_le a
      split_ifs
      exact Fin.ext (by simp [truncSize])
    · rw [Finset.mem_Ico] at hi
      have hiN : (i : ℕ) ≤ N := by exact_mod_cast (hi.2.le.trans (truncSize_le j))
      split_ifs
      exact PNat.coe_inj.1 (by have := i.pos; simp [truncSize]; omega)
    · rw [Finset.mem_filter] at ha
      have ha_lt : a.1 < j.1 := ha.2
      have hsub_lt : truncSize a < truncSize j := by change a.1 + 1 < j.1 + 1; omega
      have hsub_le : ((truncSize j - truncSize a : ℕ+) : ℕ) ≤ N :=
        (pnat_sub_lt hsub_lt).le.trans (truncSize_le j)
      have hsub_val : ((truncSize j - truncSize a : ℕ+) : ℕ) = j.1 - a.1 := by
        simp only [PNat.sub_coe, hsub_lt, ↓reduceIte, truncSize_coe]
        omega
      have heq_a : lamN t (truncSize a) x = u t (a, x) :=
        truncSolSeq_eq_truncSol hG h0 hM2_loc hM2_glob t a x
      have heq_sub (y : S) : lamN t (truncSize j - truncSize a) y =
          u t (⟨j.1 - a.1 - 1, by have := j.isLt; omega⟩, y) := by
        dsimp only [lamN, truncSolSeq]
        split_ifs
        simp_rw [hsub_val]; rfl
      simp_rw [heq_a, heq_sub]
      have hsub_eq : (∑' y : S, (((truncSize a : ℕ) : ℝ) / ((truncSize j : ℕ) : ℝ)) *
            (((truncSize a : ℕ) : ℝ) * (((truncSize j - truncSize a : ℕ+) : ℕ) : ℝ)) *
            G x y * u t (a, x) * u t (⟨j.1 - a.1 - 1, by have := j.isLt; omega⟩, y)) =
          ∑' y : S, ((((a.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ)) *
            (((a.1 + 1 : ℕ) : ℝ) * (((j.1 - a.1 : ℕ) : ℝ))) * u t (a, x)) *
            (G x y * u t (⟨j.1 - a.1 - 1, by have := j.isLt; omega⟩, y)) := by
        refine tsum_congr fun y ↦ ?_
        rw [hsub_val]; simp [truncSize_coe]; ring
      have hmul_sub := (summable_truncKernel_mul hG (u t)
        ⟨j.1 - a.1 - 1, by have := j.isLt; omega⟩ x).tsum_mul_left
      rw [hsub_eq, hmul_sub, truncGainTerm]
      dsimp only; ring
  · have heq_j : lamN t (truncSize j) x = u t (j, x) :=
      truncSolSeq_eq_truncSol hG h0 hM2_loc hM2_glob t j x
    rw [heq_j]
    have hsum_loss : ∀ i ∈ Finset.Icc (1 : ℕ+) N,
        Summable fun y : S ↦ ((i : ℕ) : ℝ) * G x y * lamN t i y := by
      intro i hi
      have hiN : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
      set i' : Fin N := ⟨(i : ℕ) - 1, by have := i.pos; omega⟩
      have heq_y (y : S) : lamN t i y = u t (i', y) := by
        simp [lamN, truncSolSeq, hiN, i', u]
      simp_rw [heq_y]
      exact ((summable_truncKernel_mul hG (u t) i' x).mul_left ((i : ℕ) : ℝ)).congr
        fun y ↦ by ring
    rw [Summable.tsum_finsetSum hsum_loss]
    have hsum_fin : (∑ i ∈ Finset.Icc (1 : ℕ+) N, ∑' y : S, ((i : ℕ) : ℝ) * G x y * lamN t i y) =
        ∑ a : Fin N, ((a.1 + 1 : ℕ) : ℝ) * ∑' y : S, G x y * u t (a, y) := by
      refine Finset.sum_nbij'
        (fun i ↦ if h : (i : ℕ) ≤ N then ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ else ⟨0, N.pos⟩)
        truncSize
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ ↦ Finset.mem_Icc.2 ⟨(truncSize a).pos, truncSize_le a⟩)
        (fun i hi ↦ by
          have hiN : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
          simp only [hiN, ↓reduceDIte]
          exact PNat.coe_inj.1 (by have := i.pos; simp [truncSize]; omega))
        (fun a _ ↦ by
          have haN : ((truncSize a : ℕ+) : ℕ) ≤ N := truncSize_le a
          simp only [haN, ↓reduceDIte]
          exact Fin.ext (by simp [truncSize]))
        fun i hi ↦ ?_
      have hiN : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
      simp only [hiN, ↓reduceDIte]
      have heq_y (y : S) : lamN t i y = u t (⟨(i : ℕ) - 1, by have := i.pos; omega⟩, y) := by
        simp [lamN, truncSolSeq, hiN, u]
      simp_rw [heq_y]
      have hcast : (((⟨(i : ℕ) - 1, by have := i.pos; omega⟩ : Fin N).1 + 1 : ℕ) : ℝ) =
          ((i : ℕ) : ℝ) := by
        have := i.pos; dsimp only; norm_cast; omega
      rw [hcast, ← (summable_truncKernel_mul hG (u t)
        ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ x).tsum_mul_left]
      exact tsum_congr fun y ↦ by ring
    rw [hsum_fin, truncSize_coe]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [truncGainTerm]; ring

/-- Uniqueness of `truncSol` among nonnegative $C^1$ solutions on $[0, \infty)$
(`prop:coag-truncated-ode-wp` (i)). -/
theorem truncSol_unique [Nonempty S] {N : ℕ+} {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {lam0 : ℕ+ → S → ℝ} (h0 : ∀ i x, 0 ≤ lam0 i x)
    (hM2_loc : ∀ x, localMomentENN (fun _ ↦ lam0) 2 x 0 < ⊤)
    (hM2_glob : globalMomentENN (fun _ ↦ lam0) 2 0 < ⊤)
    {v : ℝ → TruncSpace S N} (hv_cont : ContinuousOn v (Ici 0))
    (hv0 : v 0 = truncInit N h0 hM2_loc hM2_glob)
    (hv_nn : ∀ t ≥ 0, ∀ p, 0 ≤ v t p)
    (hv_der : ∀ t ≥ 0, HasDerivWithinAt v (truncField hG N (v t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    v t = truncSol N hG h0 hM2_loc hM2_glob t := by
  let R : ℝ := globalMoment (fun _ ↦ lam0) 1 0 + 1
  have hR : 0 < R := truncSol_radius_pos h0
  let K : ℝ≥0 := ⟨8 * (N : ℝ) ^ 4 * B * R, by have := hG.nonneg_bound; positivity⟩
  have hLip : LipschitzWith K (truncFieldMod (S := S) hG N R) :=
    lipschitzWith_truncFieldMod hG N hR.le hR
  let u := truncSol N hG h0 hM2_loc hM2_glob
  have hu_cont : Continuous u := continuous_truncSol hG h0 hM2_loc hM2_glob
  have hu0 : u 0 = truncInit N h0 hM2_loc hM2_glob :=
    truncSol_zero hG h0 hM2_loc hM2_glob
  have hu_der (s : ℝ) : HasDerivAt u (truncFieldMod hG N R (u s)) s :=
    hasDerivAt_truncSol hG h0 hM2_loc hM2_glob s
  have hv_m1_anti (x : S) : AntitoneOn (fun s ↦ truncLocalMomentCLM S N 1 x (v s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((truncLocalMomentCLM S N 1 x).continuous.comp_continuousOn hv_cont) ?_ fun s hs ↦ ?_
    · intro s hs
      rw [interior_Ici] at hs
      have hda := ((truncLocalMomentCLM S N 1 x).hasFDerivAt.comp_hasDerivWithinAt s
        (hv_der s hs.le)).hasDerivAt (Ici_mem_nhds hs)
      exact hda.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      have hda := ((truncLocalMomentCLM S N 1 x).hasFDerivAt.comp_hasDerivWithinAt s
        (hv_der s hs.le)).hasDerivAt (Ici_mem_nhds hs)
      change HasDerivAt (fun s ↦ (truncLocalMomentCLM S N 1 x) (v s))
        ((truncLocalMomentCLM S N 1 x) (truncField hG N (v s))) s at hda
      rw [hda.deriv]
      exact truncLocalMomentCLM_one_truncField_nonpos hG N (hv_nn s hs.le) x
  have hm1_0_le (x : S) :
      truncLocalMomentCLM S N 1 x (v 0) ≤ localMoment (fun _ ↦ lam0) 1 x 0 := by
    rw [hv0, truncLocalMomentCLM_apply]
    have hloc1 : Summable fun i : ℕ+ ↦ ((i : ℕ) : ℝ) ^ 1 * lam0 i x :=
      (localMomentENN_lt_top_iff (fun i ↦ h0 i x)).1
        ((localMomentENN_mono_degree (by norm_num : 1 ≤ 2) (fun i ↦ h0 i x)).trans_lt
          (hM2_loc x))
    rw [localMoment_def]
    have hfin_sum : (∑ j : Fin N,
          ((j.1 + 1 : ℕ) : ℝ) ^ 1 * truncInit N h0 hM2_loc hM2_glob (j, x)) =
        ∑ i ∈ Finset.Icc (1 : ℕ+) N, ((i : ℕ) : ℝ) ^ 1 * lam0 i x :=
      Finset.sum_nbij' truncSize
        (fun i ↦ if h : (i : ℕ) ≤ N then ⟨(i : ℕ) - 1, by have := i.pos; omega⟩ else ⟨0, N.pos⟩)
        (fun j _ ↦ Finset.mem_Icc.2 ⟨(truncSize j).pos, truncSize_le j⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by
          have hle : ((truncSize j : ℕ+) : ℕ) ≤ N := truncSize_le j
          simp only [hle, ↓reduceDIte]
          exact Fin.ext (by simp [truncSize]))
        (fun i hi ↦ by
          have hle : (i : ℕ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hi).2
          simp only [hle, ↓reduceDIte]
          exact PNat.coe_inj.1 (by have := i.pos; simp [truncSize]; omega))
        fun j _ ↦ by simp [truncInit_apply, truncSize]
    rw [hfin_sum]
    exact hloc1.sum_le_tsum (Finset.Icc (1 : ℕ+) N) fun i _ ↦
      mul_nonneg (by positivity) (h0 i x)
  have hglob1_sum : Summable fun x : S ↦ localMoment (fun _ ↦ lam0) 1 x 0 :=
    ((globalMomentENN_lt_top_iff h0).1 (truncSol_clamp_radius h0 hM2_glob)).2
  have hv_norm_le (s : ℝ) (hs : 0 ≤ s) : ‖v s‖ ≤ globalMoment (fun _ ↦ lam0) 1 0 := by
    have hm1_sum_s : Summable fun x : S ↦ truncLocalMomentCLM S N 1 x (v s) := by
      simp_rw [truncLocalMomentCLM_apply]
      exact summable_sum fun j _ ↦ (truncSpace_summable_site (v s) j).mul_left _
    have hv_sum_eq : ‖v s‖ = ∑ j : Fin N, ∑' x : S, v s (j, x) := by
      rw [truncSpace_norm_eq]
      exact Finset.sum_congr rfl fun j _ ↦ tsum_congr fun x ↦ abs_of_nonneg (hv_nn s hs (j, x))
    have hv_le_m1 : (∑ j : Fin N, ∑' x : S, v s (j, x)) ≤
        ∑' x : S, truncLocalMomentCLM S N 1 x (v s) := by
      have hm1_eq : (∑' x : S, truncLocalMomentCLM S N 1 x (v s)) =
          ∑ j : Fin N, ((j.1 + 1 : ℕ) : ℝ) ^ 1 * ∑' x : S, v s (j, x) := by
        simp_rw [truncLocalMomentCLM_apply]
        rw [Summable.tsum_finsetSum fun j _ ↦ (truncSpace_summable_site (v s) j).mul_left _]
        exact Finset.sum_congr rfl fun j _ ↦ (truncSpace_summable_site (v s) j).tsum_mul_left _
      rw [hm1_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) ^ 1 := by simp
      exact le_mul_of_one_le_left (tsum_nonneg fun x ↦ hv_nn s hs (j, x)) hj1
    calc ‖v s‖ = ∑ j : Fin N, ∑' x : S, v s (j, x) := hv_sum_eq
      _ ≤ ∑' x : S, truncLocalMomentCLM S N 1 x (v s) := hv_le_m1
      _ ≤ ∑' x : S, localMoment (fun _ ↦ lam0) 1 x 0 :=
          hm1_sum_s.tsum_le_tsum (fun x ↦ (hv_m1_anti x le_rfl hs hs).trans (hm1_0_le x))
            hglob1_sum
      _ = globalMoment (fun _ ↦ lam0) 1 0 := rfl
  have hv_clamp (s : ℝ) (hs : 0 ≤ s) : truncClamp R (v s) = v s :=
    truncClamp_eq_self (hv_nn s hs) ((hv_norm_le s hs).trans (by dsimp [R]; linarith))
  have heq_on := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := t)
    (v := fun _ ↦ truncFieldMod hG N R) (s := fun _ ↦ Set.univ) (K := K)
    (fun _ _ ↦ hLip.lipschitzOnWith) (hv_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ by
      have hds := (hv_der s hs.1).mono (Ici_subset_Ici.2 hs.1)
      simpa only [truncFieldMod, hv_clamp s hs.1] using hds)
    (fun _ _ ↦ Set.mem_univ _) hu_cont.continuousOn
    (fun s _ ↦ (hu_der s).hasDerivWithinAt)
    (fun _ _ ↦ Set.mem_univ _) (hv0.trans hu0.symm)
  exact heq_on ⟨ht, le_rfl⟩

end TruncatedODE

end Coagulation
