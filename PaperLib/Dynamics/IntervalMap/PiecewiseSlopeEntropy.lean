/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.TentLogistic

import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Dynamics.Interval.UnimodalMap
import PaperLib.Dynamics.TopologicalEntropy.IterateProduct

/-!
# Topological Entropy of Piecewise Constant-Slope Maps and the Tent Family

This module develops Bowen--Dinaburg topological entropy for continuous piecewise affine interval
maps of constant slope magnitude $\lambda \ge 1$ on a compact interval $[a, b]$, proving closure
under composition and positive iteration, the global $\lambda$-Lipschitz bound on $[a, b]$, and the
exact entropy formula $h_{\mathrm{top}}(f; [a, b]) = \log \lambda$. Applying the general theorem to
the tent family $T_s(x) = s \min(x, 1 - x)$ on its invariant core interval
$[s(1 - s/2), s/2] = [T_s^2(1/2), T_s(1/2)]$ for $1 < s \le 2$ establishes
$h_{\mathrm{top}}(T_s; I_{\mathrm{core}}(s)) = h_{\mathrm{top}}(T_s; [0, 1]) = \log s$, together
with topological exactness and mixing on the core for $\sqrt{2} < s \le 2$. All results are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.IsPiecewiseConstSlope`: continuous forward-invariant piecewise affine map on
  $[a, b]$ ($a < b$) with constant slope magnitude $\lambda \ge 1$ along strictly increasing
  breakpoints.
* `PaperLib.Dynamics.coreIntervalLeft`, `PaperLib.Dynamics.coreIntervalRight`,
  `PaperLib.Dynamics.coreIntervalTent`: endpoints $s(1 - s/2)$, $s/2$ and invariant core interval
  $I_{\mathrm{core}}(s) = [s(1 - s/2), s/2]$ of the tent family `Dynamics.tentMapFamily s`.

## Main results

* `PaperLib.Dynamics.IsPiecewiseConstSlope.comp`,
  `PaperLib.Dynamics.IsPiecewiseConstSlope.iterate`,
  `PaperLib.Dynamics.IsPiecewiseConstSlope.lipschitz_Icc`: closure under composition and positive
  iteration, and global $\lambda$-Lipschitz bound on $[a, b]$.
* `PaperLib.Dynamics.coverEntropy_eq_log_of_isPiecewiseConstSlope`: exact topological entropy
  $h_{\mathrm{top}}(f; [a, b]) = \log \lambda$.
* `PaperLib.Dynamics.coreIntervalTent_eq_Icc_iterate`,
  `PaperLib.Dynamics.mapsTo_tentMapFamily_coreIntervalTent`,
  `PaperLib.Dynamics.isPiecewiseConstSlope_tentMapFamily_coreIntervalTent`: core interval
  characterization, forward invariance, and piecewise constant-slope structure of $T_s$.
* `PaperLib.Dynamics.coverEntropy_tentMapFamily_coreIntervalTent`,
  `PaperLib.Dynamics.coverEntropy_tentMapFamily_unitInterval`: exact topological entropy $\log s$
  of $T_s$ on both $I_{\mathrm{core}}(s)$ and $[0, 1]$ for $1 < s \le 2$.
* `PaperLib.Dynamics.isTopologicallyExact_tentMapFamily_core`,
  `PaperLib.Dynamics.isTopologicallyMixing_tentMapFamily_core`: topological exactness and mixing
  of $T_s|_{I_{\mathrm{core}}(s)}$ for $\sqrt{2} < s \le 2$.

## References

* R. Bowen, *Entropy for Group Endomorphisms and Homogeneous Spaces*, Trans. Amer. Math. Soc.
  **153** (1971), 401--414, doi:10.1090/s0002-9947-1971-0274707-x.
* M. Misiurewicz and W. Szlenk, *Entropy of piecewise monotone mappings*, Studia Math. **67**
  (1980), 45--63, doi:10.4064/sm-67-1-45-63.
* J. Milnor and W. P. Thurston, *On iterated maps of the interval*, in *Dynamical Systems*,
  Lecture Notes in Math. **1342**, Springer (1988), 465--563, doi:10.1007/bfb0082847.
* L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  World Scientific (2000), doi:10.1142/4205.
* M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press (2002),
  doi:10.1017/cbo9780511755316.

## Tags

topological entropy, piecewise constant slope, interval map, tent map, topological exactness,
topological mixing
-/

public section

open Dynamics

namespace PaperLib.Dynamics

section PiecewiseConstantSlope

open ExpGrowth Filter Function MeasureTheory Set
open scoped ENNReal SetRel Topology Uniformity

/-- Predicate asserting that $f : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ ($a < b$),
maps $[a, b]$ into $[a, b]$, and is piecewise affine with constant slope magnitude $\lambda \ge 1$
along strictly increasing breakpoints $a = t_0 < t_1 < \dots < t_N = b$ ($N \ge 1$). -/
@[expose] def IsPiecewiseConstSlope (f : ℝ → ℝ) (a b lam : ℝ) : Prop :=
  a < b ∧ 1 ≤ lam ∧ ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc a b) ∧
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
      ∀ i : Fin N, ∃ σ c : ℝ, |σ| = lam ∧ ∀ x ∈ Icc (t i.castSucc) (t i.succ), f x = σ * x + c

/-- Definitional equation for `PaperLib.Dynamics.IsPiecewiseConstSlope`. -/
theorem isPiecewiseConstSlope_def (f : ℝ → ℝ) (a b lam : ℝ) :
    IsPiecewiseConstSlope f a b lam =
      (a < b ∧ 1 ≤ lam ∧ ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc a b) ∧
        ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
          ∀ i : Fin N, ∃ σ c : ℝ, |σ| = lam ∧
            ∀ x ∈ Icc (t i.castSucc) (t i.succ), f x = σ * x + c) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPiecewiseConstSlope`. -/
@[grind =]
theorem isPiecewiseConstSlope_iff {f : ℝ → ℝ} {a b lam : ℝ} :
    IsPiecewiseConstSlope f a b lam ↔
      a < b ∧ 1 ≤ lam ∧ ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc a b) ∧
        ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
          ∀ i : Fin N, ∃ σ c : ℝ, |σ| = lam ∧
            ∀ x ∈ Icc (t i.castSucc) (t i.succ), f x = σ * x + c := Iff.rfl

namespace IsPiecewiseConstSlope

variable {f : ℝ → ℝ} {a b lam : ℝ}

/-- Left endpoint is strictly less than right endpoint. -/
theorem lt (hf : IsPiecewiseConstSlope f a b lam) : a < b := hf.1

/-- The constant slope magnitude satisfies $1 \le \lambda$. -/
theorem one_le (hf : IsPiecewiseConstSlope f a b lam) : 1 ≤ lam := hf.2.1

/-- The constant slope magnitude is strictly positive. -/
theorem pos (hf : IsPiecewiseConstSlope f a b lam) : 0 < lam := zero_lt_one.trans_le hf.one_le

/-- Continuity of $f$ on $[a, b]$. -/
theorem continuousOn (hf : IsPiecewiseConstSlope f a b lam) : ContinuousOn f (Icc a b) := hf.2.2.1

/-- Uniform continuity of $f$ on the compact interval $[a, b]$. -/
theorem uniformContinuousOn (hf : IsPiecewiseConstSlope f a b lam) :
    UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn

/-- Forward invariance of $[a, b]$ under $f$. -/
theorem mapsTo (hf : IsPiecewiseConstSlope f a b lam) : MapsTo f (Icc a b) (Icc a b) := hf.2.2.2.1

/-- The domain interval $[a, b]$ is nonempty. -/
theorem nonempty_Icc (hf : IsPiecewiseConstSlope f a b lam) : (Icc a b).Nonempty :=
  ⟨a, left_mem_Icc.mpr hf.lt.le⟩

/-- Existence of a strictly increasing breakpoint partition with constant slope magnitude $\lambda$
on each subinterval. -/
theorem exists_partition (hf : IsPiecewiseConstSlope f a b lam) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ), 0 < N ∧ t 0 = a ∧ t (Fin.last N) = b ∧ StrictMono t ∧
      ∀ i : Fin N, ∃ σ c : ℝ, |σ| = lam ∧
        ∀ x ∈ Icc (t i.castSucc) (t i.succ), f x = σ * x + c := hf.2.2.2.2

end IsPiecewiseConstSlope

private lemma mem_iUnion_Icc_of_strictMono {N : ℕ} {t : Fin (N + 1) → ℝ} (hN : 0 < N)
    (ht : StrictMono t) {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last N))) :
    ∃ i : Fin N, x ∈ Icc (t i.castSucc) (t i.succ) := by
  classical
  let T : Finset (Fin (N + 1)) := Finset.univ.filter fun j : Fin (N + 1) ↦ t j ≤ x
  have hS : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let j := T.max' hS
  have hj_le : t j ≤ x := (Finset.mem_filter.mp (Finset.max'_mem T hS)).2
  rcases eq_or_lt_of_le (Fin.le_last j) with hj_eq | hj_lt
  · have hx_eq : x = t (Fin.last N) := le_antisymm hx.2 (hj_eq ▸ hj_le)
    let i : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hi_succ : i.succ = Fin.last N := Fin.ext (by simp [i]; omega)
    exact ⟨i, (ht.monotone (by change i.1 ≤ N; omega)).trans_eq hx_eq.symm,
      by rw [hx_eq, hi_succ]⟩
  · let i : Fin N := ⟨j.1, Fin.lt_def.mp hj_lt⟩
    refine ⟨i, hj_le, ?_⟩
    by_contra hlt; push Not at hlt
    have hle := Finset.le_max' T i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩)
    have : i.succ.1 ≤ j.1 := hle
    simp only [Fin.val_succ, i] at this; omega

/-- Composition of two piecewise constant-slope maps on $[a, b]$ is again piecewise
constant-slope on $[a, b]$ with the product slope magnitude $\lambda_1 \lambda_2$. -/
theorem IsPiecewiseConstSlope.comp {f₁ f₂ : ℝ → ℝ} {a b lam₁ lam₂ : ℝ}
    (hf₁ : IsPiecewiseConstSlope f₁ a b lam₁) (hf₂ : IsPiecewiseConstSlope f₂ a b lam₂) :
    IsPiecewiseConstSlope (f₁ ∘ f₂) a b (lam₁ * lam₂) := by
  classical
  -- Step 1: Collect breakpoints of f₂ together with preimages of breakpoints of f₁ inside [a, b].
  obtain ⟨N₁, t₁, hN₁, ht₁0, ht₁N, ht₁_mono, hp₁⟩ := hf₁.exists_partition
  obtain ⟨N₂, t₂, hN₂, ht₂0, ht₂N, ht₂_mono, hp₂⟩ := hf₂.exists_partition
  choose σ₁ c₁ h₁ using hp₁; choose σ₂ c₂ h₂ using hp₂
  let F : Finset ℝ := (Finset.univ.image t₂) ∪
    ((Finset.univ : Finset (Fin N₂ × Fin (N₁ + 1))).image
      fun p ↦ (t₁ p.2 - c₂ p.1) / σ₂ p.1).filter (· ∈ Icc a b)
  have haF : a ∈ F := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₂0⟩)
  have hbF : b ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last N₂, Finset.mem_univ _, ht₂N⟩)
  have hF_Icc : ∀ x ∈ F, x ∈ Icc a b := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hL | hR
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨ht₂0 ▸ ht₂_mono.monotone (Fin.zero_le j),
        ht₂N ▸ ht₂_mono.monotone (Fin.le_last j)⟩
    · exact (Finset.mem_filter.mp hR).2
  -- Step 2: Sort F into a strictly increasing breakpoint partition t of [a, b].
  have hcard : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨a, haF, b, hbF, hf₁.lt.ne⟩
  let M : ℕ := F.card - 1
  let e : Fin (M + 1) ≃o F := F.orderIsoOfFin (by omega)
  let t : Fin (M + 1) → ℝ := fun k ↦ (e k : ℝ)
  have ht0 : t 0 = a := le_antisymm
    ((Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le (e.symm ⟨a, haF⟩)))).trans_eq (by simp))
    (hF_Icc _ (e 0).2).1
  have htM : t (Fin.last M) = b := le_antisymm (hF_Icc _ (e (Fin.last M)).2).2
    ((by simp : b = (e (e.symm ⟨b, hbF⟩) : ℝ)).trans_le
      (Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))))
  have ht_mono : StrictMono t := fun _ _ h ↦ Subtype.coe_lt_coe.mpr (e.strictMono h)
  have hno_F : ∀ (k : Fin M) {y : ℝ}, y ∈ F → ¬ (t k.castSucc < y ∧ y < t k.succ) :=
    fun k y hy ⟨hlo, hhi⟩ ↦ by
      let r : Fin (M + 1) := e.symm ⟨y, hy⟩
      have hbr : t r = y := by simp [t, r]
      have hk1 : k.1 < r.1 := ht_mono.lt_iff_lt.mp (hbr ▸ hlo)
      have hk2 : r.1 < k.1 + 1 := ht_mono.lt_iff_lt.mp (hbr ▸ hhi)
      omega
  refine isPiecewiseConstSlope_iff.mpr
    ⟨hf₁.lt, by nlinarith [hf₁.one_le, hf₂.one_le],
      hf₁.continuousOn.comp hf₂.continuousOn hf₂.mapsTo,
      hf₁.mapsTo.comp hf₂.mapsTo, M, t, by omega, ht0, htM, ht_mono, fun k ↦ ?_⟩
  -- Step 3: On each atom [t_k, t_{k+1}], locate the unique pieces of f₂ and f₁ via the midpoint.
  have htk_lt : t k.castSucc < t k.succ := ht_mono k.castSucc_lt_succ
  let m : ℝ := (t k.castSucc + t k.succ) / 2
  have hm1 : t k.castSucc < m := by dsimp [m]; linarith
  have hm2 : m < t k.succ := by dsimp [m]; linarith
  have htk_Icc : Icc (t k.castSucc) (t k.succ) ⊆ Icc a b := Icc_subset_Icc
    (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (htM ▸ ht_mono.monotone (Fin.le_last _))
  have hm_Icc : m ∈ Icc a b := htk_Icc ⟨hm1.le, hm2.le⟩
  obtain ⟨i, hi_mem⟩ :=
    mem_iUnion_Icc_of_strictMono hN₂ ht₂_mono ⟨ht₂0.symm ▸ hm_Icc.1, ht₂N.symm ▸ hm_Icc.2⟩
  have hsub₂ : Icc (t k.castSucc) (t k.succ) ⊆ Icc (t₂ i.castSucc) (t₂ i.succ) :=
    Icc_subset_Icc
      (by by_contra hgt; push Not at hgt
          exact hno_F k (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩))
            ⟨hgt, hi_mem.1.trans_lt hm2⟩)
      (by by_contra hlt; push Not at hlt
          exact hno_F k (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩))
            ⟨hm1.trans_le hi_mem.2, hlt⟩)
  have hfm_Icc : f₂ m ∈ Icc a b := hf₂.mapsTo hm_Icc
  obtain ⟨j, hj_mem⟩ :=
    mem_iUnion_Icc_of_strictMono hN₁ ht₁_mono ⟨ht₁0.symm ▸ hfm_Icc.1, ht₁N.symm ▸ hfm_Icc.2⟩
  have hσ₂_ne : σ₂ i ≠ 0 :=
    abs_pos.mp ((h₂ i).1.symm ▸ hf₂.pos : (0 : ℝ) < |σ₂ i|)
  let g : ℝ → ℝ := fun x ↦ σ₂ i * x + c₂ i
  have hgm : g m ∈ Icc (t₁ j.castSucc) (t₁ j.succ) := by
    have := (h₂ i).2 m (hsub₂ ⟨hm1.le, hm2.le⟩); simpa [g, ← this] using hj_mem
  have hno_pre : ∀ q : Fin (N₁ + 1),
      ¬ (t k.castSucc < (t₁ q - c₂ i) / σ₂ i ∧ (t₁ q - c₂ i) / σ₂ i < t k.succ) :=
    fun q ⟨h1, h2⟩ ↦ hno_F k (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i, q), Finset.mem_univ _, rfl⟩, htk_Icc ⟨h1.le, h2.le⟩⟩)) ⟨h1, h2⟩
  have hsep : ∀ q : Fin (N₁ + 1), ∀ x ∈ Icc (t k.castSucc) (t k.succ),
      ¬ ((g x < t₁ q ∧ t₁ q ≤ g m) ∨ (g m ≤ t₁ q ∧ t₁ q < g x)) := fun q x hx h ↦ by
    rcases lt_or_gt_of_ne hσ₂_ne with hneg | hpos
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno_pre q
          ⟨hm1.trans_le ((le_div_iff_of_neg hneg).mpr (by dsimp [g] at h2; linarith)),
           ((div_lt_iff_of_neg hneg).mpr (by dsimp [g] at h1; linarith)).trans_le hx.2⟩
      · exact hno_pre q
          ⟨hx.1.trans_lt ((lt_div_iff_of_neg hneg).mpr (by dsimp [g] at h2; linarith)),
           ((div_le_iff_of_neg hneg).mpr (by dsimp [g] at h1; linarith)).trans_lt hm2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hno_pre q
          ⟨hx.1.trans_lt ((lt_div_iff₀ hpos).mpr (by dsimp [g] at h1; linarith)),
           ((div_le_iff₀ hpos).mpr (by dsimp [g] at h2; linarith)).trans_lt hm2⟩
      · exact hno_pre q
          ⟨hm1.trans_le ((le_div_iff₀ hpos).mpr (by dsimp [g] at h1; linarith)),
           ((div_lt_iff₀ hpos).mpr (by dsimp [g] at h2; linarith)).trans_le hx.2⟩
  have hg_sub : ∀ x ∈ Icc (t k.castSucc) (t k.succ),
      g x ∈ Icc (t₁ j.castSucc) (t₁ j.succ) := fun x hx ↦
    ⟨le_of_not_gt fun hlt ↦ hsep j.castSucc x hx (Or.inl ⟨hlt, hgm.1⟩),
     le_of_not_gt fun hlt ↦ hsep j.succ x hx (Or.inr ⟨hgm.2, hlt⟩)⟩
  refine ⟨σ₁ j * σ₂ i, σ₁ j * c₂ i + c₁ j,
    by rw [abs_mul, (h₁ j).1, (h₂ i).1], fun x hx ↦ ?_⟩
  rw [comp_apply, (h₂ i).2 x (hsub₂ hx), (h₁ j).2 (g x) (hg_sub x hx)]; dsimp [g]; ring

/-- Every positive iterate $f^{[m]}$ ($m \ge 1$) of a piecewise constant-slope map of slope
magnitude $\lambda$ is piecewise constant-slope on $[a, b]$ with slope magnitude $\lambda^m$. -/
theorem IsPiecewiseConstSlope.iterate {f : ℝ → ℝ} {a b lam : ℝ}
    (hf : IsPiecewiseConstSlope f a b lam) {m : ℕ} (hm : 1 ≤ m) :
    IsPiecewiseConstSlope (f^[m]) a b (lam ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hf
  | succ m _ ih => rw [Function.iterate_succ', pow_succ']; exact hf.comp ih

private lemma abs_sub_le_of_piecewise {f : ℝ → ℝ} {lam : ℝ} {N : ℕ} {t : Fin (N + 1) → ℝ}
    (hp : ∀ i : Fin N, ∃ σ c : ℝ, |σ| = lam ∧
      ∀ x ∈ Icc (t i.castSucc) (t i.succ), f x = σ * x + c) :
    ∀ (d : ℕ) (i j : Fin (N + 1)), i.1 + d = j.1 →
      ∀ x y : ℝ, t i ≤ x → x ≤ y → y ≤ t j → |f x - f y| ≤ lam * (y - x) := fun d ↦ by
  induction d with
  | zero =>
    intro i j hij x y hix hxy hyj; obtain rfl : i = j := Fin.ext (by omega)
    obtain rfl : x = y := le_antisymm hxy (hyj.trans hix); simp
  | succ d ih =>
    intro i j hij x y hix hxy hyj
    let p : Fin N := ⟨i.1, by omega⟩; let i' : Fin (N + 1) := p.succ
    have hpiece : ∀ u ∈ Icc (t i) (t i'), ∀ v ∈ Icc (t i) (t i'),
        |f u - f v| ≤ lam * |u - v| := fun u hu v hv ↦ by
      obtain ⟨σ, c, hσ, hfc⟩ := hp p
      have hp_cast : p.castSucc = i := Fin.ext rfl
      rw [hp_cast] at hfc
      rw [hfc u hu, hfc v hv, show σ * u + c - (σ * v + c) = σ * (u - v) by ring, abs_mul, hσ]
    rcases le_or_gt y (t i') with hy_le | hy_gt
    · simpa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using
        hpiece x ⟨hix, hxy.trans hy_le⟩ y ⟨hix.trans hxy, hy_le⟩
    · rcases le_or_gt (t i') x with hx_ge | hx_lt
      · exact ih i' j (by simp [i', p]; omega) x y hx_ge hxy hyj
      · have h1 := hpiece x ⟨hix, hx_lt.le⟩ (t i') ⟨hix.trans hx_lt.le, le_rfl⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hx_lt.le), neg_sub] at h1
        have h2 := ih i' j (by simp [i', p]; omega) (t i') y le_rfl hy_gt.le hyj
        exact (abs_sub_le (f x) (f (t i')) (f y)).trans (by linarith)

/-- Every piecewise constant-slope map of slope magnitude $\lambda$ on $[a, b]$ is
$\lambda$-Lipschitz on $[a, b]$. -/
theorem IsPiecewiseConstSlope.lipschitz_Icc {f : ℝ → ℝ} {a b lam : ℝ}
    (hf : IsPiecewiseConstSlope f a b lam) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ lam * |x - y| := by
  obtain ⟨N, t, _, ht0, htN, _, hp⟩ := hf.exists_partition
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa [abs_sub_comm] using this y hy x hx (le_of_not_ge hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  exact abs_sub_le_of_piecewise hp N 0 (Fin.last N) (by simp) x y (ht0 ▸ hx.1) hxy (htN ▸ hy.2)

private lemma two_pieces_cover_small_ball {N : ℕ} {t : Fin (N + 1) → ℝ} {a b : ℝ}
    (hN : 0 < N) (ht0 : t 0 = a) (htN : t (Fin.last N) = b) (ht : StrictMono t) :
    ∃ ε > 0, ∀ u : ℝ, ∃ j₀ j₁ : Fin N,
      Icc a b ∩ Ioo (u - 2 * ε) (u + 2 * ε) ⊆
        Icc (t j₀.castSucc) (t j₀.succ) ∪ Icc (t j₁.castSucc) (t j₁.succ) := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let Δ : ℝ := Finset.univ.inf' hne fun i : Fin N ↦ t i.succ - t i.castSucc
  have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ sub_pos.mpr (ht i.castSucc_lt_succ)
  let ε : ℝ := Δ / 5
  refine ⟨ε, by positivity, fun u ↦ ?_⟩
  let W : Set ℝ := Icc a b ∩ Ioo (u - 2 * ε) (u + 2 * ε)
  let S : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ (W ∩ Icc (t i.castSucc) (t i.succ)).Nonempty
  have hclose : ∀ i ∈ S, ∀ j ∈ S, ¬ (i.1 + 2 ≤ j.1) := fun i hi j hj hgap ↦ by
    obtain ⟨x, hxW, hxi⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨y, hyW, hyj⟩ := (Finset.mem_filter.mp hj).2
    let mid : Fin N := ⟨i.1 + 1, by omega⟩
    have h1 : Δ ≤ y - x := (Finset.inf'_le _ (Finset.mem_univ mid)).trans (by
      linarith [hxi.2.trans_eq (congrArg t (Fin.ext rfl : i.succ = mid.castSucc)),
        (ht.monotone (Fin.le_def.mpr (by simp [mid]; omega) :
          mid.succ ≤ j.castSucc)).trans hyj.1])
    linarith [hxW.2.1, hyW.2.2, show (5 : ℝ) * ε = Δ by dsimp [ε]; ring]
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, S.max' hS, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion_Icc_of_strictMono hN ht ⟨ht0.symm ▸ hx.1.1, htN.symm ▸ hx.1.2⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hi⟩⟩
    have h0i : S.min' hS ≤ i := Finset.min'_le _ _ hiS
    have hi1 : i ≤ S.max' hS := Finset.le_max' _ _ hiS
    have h01 := hclose _ (Finset.min'_mem _ hS) _ (Finset.max'_mem _ hS)
    rcases (by omega : i.1 = (S.min' hS).1 ∨ i.1 = (S.max' hS).1) with h | h <;>
      [exact Or.inl (Fin.ext h ▸ hi); exact Or.inr (Fin.ext h ▸ hi)]
  · refine ⟨⟨0, hN⟩, ⟨0, hN⟩, fun x hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion_Icc_of_strictMono hN ht ⟨ht0.symm ▸ hx.1.1, htN.symm ▸ hx.1.2⟩
    exact False.elim (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hi⟩⟩⟩)

private lemma volume_dynBall_inter_Icc_le {F : ℝ → ℝ} {a b Λ : ℝ}
    (hF : IsPiecewiseConstSlope F a b Λ) :
    ∃ ε > 0, ∀ (n : ℕ), 1 ≤ n → ∀ z : ℝ,
      volume ((dynEntourage F {p : ℝ × ℝ | dist p.1 p.2 < ε} n).ball z ∩ Icc a b) ≤
        (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * ε / Λ ^ (n - 1)) := by
  classical
  -- Step 1: Choose ε so every 2ε-window in [a, b] intersects at most two affine pieces.
  obtain ⟨N, t, hN, ht0, htN, ht_mono, hp⟩ := hF.exists_partition
  choose σ c hσc using hp
  obtain ⟨ε, hε, hcov₂⟩ := two_pieces_cover_small_ball hN ht0 htN ht_mono
  let U : SetRel ℝ ℝ := {p : ℝ × ℝ | dist p.1 p.2 < ε}
  refine ⟨ε, hε, fun n hn z ↦ ?_⟩
  let B : Set ℝ := (dynEntourage F U n).ball z ∩ Icc a b
  change volume B ≤ _
  rcases eq_empty_or_nonempty B with hB | ⟨xz, hxz_ball, hxz_Icc⟩
  · simp [hB]
  -- Step 2: Partition B into 2^n itinerary cylinders P w on which F^[n-1] expands by Λ^(n-1).
  · have hdist2 : ∀ x ∈ B, ∀ y ∈ B, ∀ k < n, |F^[k] x - F^[k] y| < 2 * ε :=
        fun x hx y hy k hk ↦ by
      have d1 : dist (F^[k] x) (F^[k] z) < ε := by
        simpa [U, SetRel.mem_ball, dist_comm] using mem_ball_dynEntourage.mp hx.1 k hk
      have d2 : dist (F^[k] z) (F^[k] y) < ε := by
        simpa [U, SetRel.mem_ball, dist_comm] using mem_ball_dynEntourage.mp hy.1 k hk
      rw [← Real.dist_eq]
      exact (dist_triangle (F^[k] x) (F^[k] z) (F^[k] y)).trans_lt (by linarith)
    choose j₀ j₁ hj using fun k : Fin n ↦ hcov₂ (F^[k.1] xz)
    let idx (k : Fin n) (w : Fin n → Bool) : Fin N := cond (w k) (j₀ k) (j₁ k)
    let P (w : Fin n → Bool) : Set ℝ :=
      {x ∈ B | ∀ k : Fin n, F^[k.1] x ∈ Icc (t (idx k w).castSucc) (t (idx k w).succ)}
    have hB_sub : B ⊆ ⋃ w : Fin n → Bool, P w := fun x hx ↦ by
      let w : Fin n → Bool := fun k ↦ decide (F^[k.1] x ∈ Icc (t (j₀ k).castSucc) (t (j₀ k).succ))
      refine mem_iUnion.mpr ⟨w, hx, fun k ↦ ?_⟩
      have hdist := hdist2 x hx xz ⟨hxz_ball, hxz_Icc⟩ k.1 k.2
      have hFk_mem := hj k ⟨hF.mapsTo.iterate k.1 hx.2,
        ⟨by linarith [(abs_sub_lt_iff.mp hdist).2], by linarith [(abs_sub_lt_iff.mp hdist).1]⟩⟩
      by_cases hw : F^[k.1] x ∈ Icc (t (j₀ k).castSucc) (t (j₀ k).succ)
      · dsimp only [idx, w]; rw [decide_eq_true hw]; exact hw
      · dsimp only [idx, w]; rw [decide_eq_false hw]; exact hFk_mem.resolve_left hw
    have hP_vol : ∀ w : Fin n → Bool, volume (P w) ≤ ENNReal.ofReal (4 * ε / Λ ^ (n - 1)) := by
      intro w
      rcases eq_empty_or_nonempty (P w) with hPw | ⟨x₀, hx₀P⟩
      · simp [hPw]
      · have hexp : ∀ x ∈ P w, ∀ m ≤ n - 1, |F^[m] x - F^[m] x₀| = Λ ^ m * |x - x₀| := by
          intro x hx m hm; induction m with
          | zero => simp
          | succ m ih =>
            let km : Fin n := ⟨m, by omega⟩; let q : Fin N := idx km w
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              (hσc q).2 _ (hx.2 km), (hσc q).2 _ (hx₀P.2 km),
              show σ q * F^[m] x + c q - (σ q * F^[m] x₀ + c q) =
                σ q * (F^[m] x - F^[m] x₀) by ring,
              abs_mul, (hσc q).1, ih (by omega), pow_succ', mul_assoc]
        have hP_sub : ∀ x ∈ P w, x ∈ Icc (x₀ - 2 * ε / Λ ^ (n - 1))
            (x₀ + 2 * ε / Λ ^ (n - 1)) := fun x hx ↦ by
          have hdist_iter := hdist2 x hx.1 x₀ hx₀P.1 (n - 1) (by omega)
          rw [hexp x hx (n - 1) le_rfl] at hdist_iter
          have hle := (le_div_iff₀' (pow_pos hF.pos _)).mpr hdist_iter.le
          exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
        calc volume (P w)
            ≤ volume (Icc (x₀ - 2 * ε / Λ ^ (n - 1)) (x₀ + 2 * ε / Λ ^ (n - 1))) :=
              measure_mono hP_sub
          _ = ENNReal.ofReal (4 * ε / Λ ^ (n - 1)) := by rw [Real.volume_Icc]; ring_nf
    -- Step 3: Sum the cylinder volume bounds over all 2^n boolean words.
    calc volume B
        ≤ volume (⋃ w : Fin n → Bool, P w) := measure_mono hB_sub
      _ ≤ ∑ w : Fin n → Bool, volume (P w) := (measure_iUnion_le _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _ : Fin n → Bool, ENNReal.ofReal (4 * ε / Λ ^ (n - 1)) :=
          Finset.sum_le_sum fun w _ ↦ hP_vol w
      _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * ε / Λ ^ (n - 1)) := by
          simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

private lemma mul_log_sub_log_two_le_coverEntropy_iterate {f : ℝ → ℝ} {a b lam : ℝ}
    (hf : IsPiecewiseConstSlope f a b lam) {m : ℕ} (hm : 1 ≤ m) :
    ((m * Real.log lam - Real.log 2 : ℝ) : EReal) ≤ coverEntropy (f^[m]) (Icc a b) := by
  let F := f^[m]; let Λ := lam ^ m
  have hF : IsPiecewiseConstSlope F a b Λ := hf.iterate hm
  have hΛ_pos : 0 < Λ := hF.pos
  have hba_pos : 0 < b - a := sub_pos.mpr hF.lt
  obtain ⟨ε, hε, hball_vol⟩ := volume_dynBall_inter_Icc_le hF
  let U : SetRel ℝ ℝ := {p : ℝ × ℝ | dist p.1 p.2 < ε}
  have hU_uni : U ∈ 𝓤 ℝ := Metric.dist_mem_uniformity hε
  let C : ℝ := (b - a) / (4 * ε * Λ)
  have hC_pos : 0 < C := by positivity
  have hmincard : ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal C * (ENNReal.ofReal (Λ / 2)) ^ n ≤
        (coverMincard F (Icc a b) U n).toENNReal := fun n hn ↦ by
    by_cases htop : coverMincard F (Icc a b) U n = ⊤
    · simp [htop]
    · obtain ⟨S, hcov, hScard⟩ :=
        (coverMincard_finite_iff F (Icc a b) U n).mp (lt_top_iff_ne_top.mpr htop)
      have hIcc_sub : Icc a b ⊆ ⋃ z ∈ S, ((dynEntourage F U n).ball z ∩ Icc a b) := fun x hx ↦ by
        obtain ⟨z, hz, hxz⟩ := by simpa only [mem_iUnion, Finset.mem_coe] using
          SetRel.isCover_iff_subset_iUnion_ball.mp hcov hx
        exact mem_biUnion hz ⟨hxz, hx⟩
      have hvol_le : volume (Icc a b) ≤
          (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * ε / Λ ^ (n - 1))) :=
        calc volume (Icc a b)
            ≤ volume (⋃ z ∈ S, ((dynEntourage F U n).ball z ∩ Icc a b)) := measure_mono hIcc_sub
          _ ≤ ∑ z ∈ S, volume ((dynEntourage F U n).ball z ∩ Icc a b) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ S, ((2 : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * ε / Λ ^ (n - 1))) :=
              Finset.sum_le_sum fun z _ ↦ hball_vol n hn z
          _ = (S.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * ε / Λ ^ (n - 1))) := by
              simp [nsmul_eq_mul]
      rw [Real.volume_Icc, ← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)]
        at hvol_le
      have hpow_eq : Λ ^ n = Λ * Λ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      have hreal : C * (Λ / 2) ^ n ≤ (S.card : ℝ) := by
        refine ((div_le_iff₀ (by positivity)).mpr hvol_le).trans_eq' ?_
        dsimp [C]; rw [div_pow, hpow_eq]; field_simp [hε.ne', hΛ_pos.ne']
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hC_pos.le,
        ← hScard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hreal
  have hgrowth : ((Real.log (Λ / 2) : ℝ) : EReal) ≤ coverEntropyEntourage F (Icc a b) U := by
    rw [← ENNReal.log_ofReal_of_pos (by positivity), ← @expGrowthSup_pow (ENNReal.ofReal (Λ / 2))]
    exact expGrowthSup_of_eventually_ge (ENNReal.ofReal_pos.mpr hC_pos).ne'
      (eventually_atTop.mpr ⟨1, hmincard⟩)
  have hlog_eq : Real.log (Λ / 2) = m * Real.log lam - Real.log 2 := by
    dsimp [Λ]
    rw [Real.log_div (pow_pos hf.pos m).ne' two_ne_zero, Real.log_pow]
  rw [← hlog_eq]
  exact hgrowth.trans (coverEntropyEntourage_le_coverEntropy F (Icc a b) hU_uni)

/-- **Exact topological entropy of a piecewise constant-slope map**: for every piecewise
constant-slope map $f$ of slope magnitude $\lambda \ge 1$ on $[a, b]$,
$h_{\mathrm{top}}(f; [a, b]) = \log \lambda$. -/
theorem coverEntropy_eq_log_of_isPiecewiseConstSlope {f : ℝ → ℝ} {a b lam : ℝ}
    (hf : IsPiecewiseConstSlope f a b lam) :
    coverEntropy f (Icc a b) = ((Real.log lam : ℝ) : EReal) := by
  -- Step 1: Upper bound from the global λ-Lipschitz estimate and finiteness of entropy.
  have h_upper : coverEntropy f (Icc a b) ≤ ((Real.log lam : ℝ) : EReal) :=
    coverEntropy_le_log_of_lipschitz_Icc hf.lt.le hf.one_le hf.mapsTo hf.lipschitz_Icc
  have h_nonneg : 0 ≤ coverEntropy f (Icc a b) :=
    coverEntropy_nonneg f hf.nonempty_Icc
  set h : ℝ := (coverEntropy f (Icc a b)).toReal
  have h_eq : coverEntropy f (Icc a b) = (h : EReal) := (EReal.coe_toReal
    (h_upper.trans_lt (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le EReal.bot_lt_zero h_nonneg).ne').symm
  -- Step 2: Lower bound via the power rule h_top(f^[m]) = m * h_top(f) as m → ∞.
  have hbound : ∀ m : ℕ, 1 ≤ m → Real.log lam - Real.log 2 / (m : ℝ) ≤ h := fun m hm ↦ by
    have h1 := mul_log_sub_log_two_le_coverEntropy_iterate hf hm
    rw [coverEntropy_iterate_of_uniformContinuousOn hf.uniformContinuousOn Subset.rfl hf.mapsTo hm,
      h_eq, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine le_of_mul_le_mul_left ?_ hm_pos
    rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne']
    exact h1
  have htend : Tendsto (fun m : ℕ ↦ Real.log lam - Real.log 2 / (m : ℝ)) atTop
      (𝓝 (Real.log lam)) := by
    have hdiv : Tendsto (fun m : ℕ ↦ Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hdiv
  exact le_antisymm h_upper (h_eq ▸ EReal.coe_le_coe_iff.mpr
    (le_of_tendsto_of_tendsto htend tendsto_const_nhds (eventually_atTop.mpr ⟨1, hbound⟩)))

end PiecewiseConstantSlope

section TentCore

open Filter Set

/-- Left endpoint $s(1 - s/2) = T_s^2(1/2)$ of the invariant core interval of
`Dynamics.tentMapFamily s`. -/
@[expose] noncomputable def coreIntervalLeft (s : ℝ) : ℝ := s * (1 - s / 2)

/-- Definitional equation for `PaperLib.Dynamics.coreIntervalLeft`. -/
theorem coreIntervalLeft_def : coreIntervalLeft = fun s ↦ s * (1 - s / 2) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.coreIntervalLeft`. -/
@[grind =]
theorem coreIntervalLeft_apply (s : ℝ) : coreIntervalLeft s = s * (1 - s / 2) := rfl

/-- Left endpoint of the tent core at slope $s = 1$. -/
@[simp] theorem coreIntervalLeft_one : coreIntervalLeft 1 = 1 / 2 := by
  rw [coreIntervalLeft_apply]; norm_num

/-- Left endpoint of the tent core at slope $s = 2$. -/
@[simp] theorem coreIntervalLeft_two : coreIntervalLeft 2 = 0 := by
  rw [coreIntervalLeft_apply]; norm_num

/-- Right endpoint $s / 2 = T_s(1/2)$ of the invariant core interval of
`Dynamics.tentMapFamily s`. -/
@[expose] noncomputable def coreIntervalRight (s : ℝ) : ℝ := s / 2

/-- Definitional equation for `PaperLib.Dynamics.coreIntervalRight`. -/
theorem coreIntervalRight_def : coreIntervalRight = fun s ↦ s / 2 := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.coreIntervalRight`. -/
@[grind =]
theorem coreIntervalRight_apply (s : ℝ) : coreIntervalRight s = s / 2 := rfl

/-- Right endpoint of the tent core at slope $s = 1$. -/
@[simp] theorem coreIntervalRight_one : coreIntervalRight 1 = 1 / 2 := by
  rw [coreIntervalRight_apply]

/-- Right endpoint of the tent core at slope $s = 2$. -/
@[simp] theorem coreIntervalRight_two : coreIntervalRight 2 = 1 := by
  rw [coreIntervalRight_apply]; norm_num

/-- The invariant core interval $I_{\mathrm{core}}(s) = [s(1 - s/2), s/2]$ of the tent family
`Dynamics.tentMapFamily s`. -/
@[expose] noncomputable def coreIntervalTent (s : ℝ) : Set ℝ :=
  Icc (coreIntervalLeft s) (coreIntervalRight s)

/-- Definitional equation for `PaperLib.Dynamics.coreIntervalTent`. -/
theorem coreIntervalTent_def :
    coreIntervalTent = fun s ↦ Icc (coreIntervalLeft s) (coreIntervalRight s) := rfl

/-- Membership characterization for `PaperLib.Dynamics.coreIntervalTent`. -/
theorem mem_coreIntervalTent_iff {s x : ℝ} :
    x ∈ coreIntervalTent s ↔ coreIntervalLeft s ≤ x ∧ x ≤ coreIntervalRight s := Iff.rfl

/-- At slope $s = 2$, the core interval coincides with the full unit interval $[0, 1]$. -/
@[simp] theorem coreIntervalTent_two : coreIntervalTent 2 = Icc 0 1 := by
  rw [coreIntervalTent_def]; simp

/-- For $1 < s$, the left endpoint of the tent core is strictly less than the right endpoint. -/
theorem coreIntervalLeft_lt_coreIntervalRight {s : ℝ} (hs1 : 1 < s) :
    coreIntervalLeft s < coreIntervalRight s := by
  rw [coreIntervalLeft_apply, coreIntervalRight_apply]; nlinarith

/-- For $0 \le s \le 2$, the tent core interval is contained in $[0, 1]$. -/
theorem coreIntervalTent_subset_unitInterval {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    coreIntervalTent s ⊆ Icc 0 1 := fun x hx ↦ by
  rw [mem_coreIntervalTent_iff, coreIntervalLeft_apply, coreIntervalRight_apply] at hx
  exact ⟨(mul_nonneg hs0 (by linarith)).trans hx.1, hx.2.trans (by linarith)⟩

/-- For $1 \le s \le 2$, the core interval equals $[T_s^2(1/2), T_s(1/2)]$. -/
theorem coreIntervalTent_eq_Icc_iterate {s : ℝ} (hs1 : 1 ≤ s) (_hs2 : s ≤ 2) :
    coreIntervalTent s = Icc ((tentMapFamily s)^[2] (1 / 2)) (tentMapFamily s (1 / 2)) := by
  have h1 : tentMapFamily s (1 / 2) = s / 2 := tentMapFamily_half s
  have h2 : (tentMapFamily s)^[2] (1 / 2) = s * (1 - s / 2) := by
    change tentMapFamily s (tentMapFamily s (1 / 2)) = _
    rw [h1, tentMapFamily_of_half_le (by linarith)]
  rw [coreIntervalTent_def, h1, h2]; rfl

/-- For $1 \le s \le 2$, `Dynamics.tentMapFamily s` maps `PaperLib.Dynamics.coreIntervalTent s`
into itself. -/
theorem mapsTo_tentMapFamily_coreIntervalTent {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    MapsTo (tentMapFamily s) (coreIntervalTent s) (coreIntervalTent s) := by
  intro x hx
  rw [mem_coreIntervalTent_iff, coreIntervalLeft_apply, coreIntervalRight_apply] at hx ⊢
  rw [tentMapFamily_apply]
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hmin_le : min x (1 - x) ≤ 1 / 2 := by
    rcases le_total x (1 / 2) with h | h
    · exact (min_le_left x (1 - x)).trans h
    · exact (min_le_right x (1 - x)).trans (by linarith)
  have hmin_ge : 1 - s / 2 ≤ min x (1 - x) := le_min (by nlinarith [hx.1]) (by linarith [hx.2])
  exact ⟨mul_le_mul_of_nonneg_left hmin_ge hs0,
    (mul_le_mul_of_nonneg_left hmin_le hs0).trans_eq (by ring)⟩

/-- For $1 < s \le 2$, `Dynamics.tentMapFamily s` is piecewise constant-slope of slope magnitude
$s$ on its core interval $[s(1 - s/2), s/2]$. -/
theorem isPiecewiseConstSlope_tentMapFamily_coreIntervalTent {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    IsPiecewiseConstSlope (tentMapFamily s) (coreIntervalLeft s) (coreIntervalRight s) s := by
  have ha_lt_half : coreIntervalLeft s < 1 / 2 := by rw [coreIntervalLeft_apply]; nlinarith
  have hhalf_lt_b : 1 / 2 < coreIntervalRight s := by rw [coreIntervalRight_apply]; linarith
  let t : Fin 3 → ℝ := ![coreIntervalLeft s, 1 / 2, coreIntervalRight s]
  have ht_mono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (dsimp [t, coreIntervalLeft, coreIntervalRight]; nlinarith)
  refine isPiecewiseConstSlope_iff.mpr
    ⟨ha_lt_half.trans hhalf_lt_b, hs1.le, (continuous_tentMapFamily s).continuousOn,
      mapsTo_tentMapFamily_coreIntervalTent hs1.le hs2, 2, t, by decide, rfl, rfl, ht_mono,
      fun i ↦ ?_⟩
  fin_cases i
  · refine ⟨s, 0, abs_of_pos (zero_lt_one.trans hs1), fun x hx ↦ ?_⟩
    rw [tentMapFamily_of_le_half (by simpa [t] using hx.2), add_zero]
  · refine ⟨-s, s, by rw [abs_neg, abs_of_pos (zero_lt_one.trans hs1)], fun x hx ↦ ?_⟩
    rw [tentMapFamily_of_half_le (by simpa [t] using hx.1)]; ring

/-- **Exact topological entropy on the tent core**: for $1 < s \le 2$,
$h_{\mathrm{top}}(T_s; I_{\mathrm{core}}(s)) = \log s$. -/
theorem coverEntropy_tentMapFamily_coreIntervalTent {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    coverEntropy (tentMapFamily s) (coreIntervalTent s) = ((Real.log s : ℝ) : EReal) :=
  coverEntropy_eq_log_of_isPiecewiseConstSlope
    (isPiecewiseConstSlope_tentMapFamily_coreIntervalTent hs1 hs2)

/-- **Exact topological entropy of the tent family on $[0, 1]$**: for $1 < s \le 2$,
$h_{\mathrm{top}}(T_s; [0, 1]) = \log s$. -/
theorem coverEntropy_tentMapFamily_unitInterval {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    coverEntropy (tentMapFamily s) (Icc 0 1) = ((Real.log s : ℝ) : EReal) := by
  have hs0 : 0 ≤ s := (zero_lt_one.trans hs1).le
  have hmin : ∀ a b : ℝ, min a (1 - a) - min b (1 - b) ≤ |a - b| := fun a b ↦ by
    rcases le_total b (1 - b) with hb | hb
    · rw [min_eq_left hb]; exact (sub_le_sub_right (min_le_left _ _) b).trans (le_abs_self _)
    · rw [min_eq_right hb]
      exact (sub_le_sub_right (min_le_right a (1 - a)) (1 - b)).trans
        (by rw [show 1 - a - (1 - b) = -(a - b) by ring]; exact neg_le_abs _)
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |tentMapFamily s x - tentMapFamily s y| ≤ s * |x - y| := fun x _ y _ ↦ by
    rw [tentMapFamily_apply, tentMapFamily_apply, ← mul_sub, abs_mul, abs_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, hmin x y⟩) hs0
    linarith [hmin y x, abs_sub_comm x y]
  exact le_antisymm
    (coverEntropy_le_log_of_lipschitz_Icc zero_le_one hs1.le
      (mapsTo_tentMapFamily_unitInterval hs0 hs2) hlip)
    ((coverEntropy_tentMapFamily_coreIntervalTent hs1 hs2).symm.trans_le
      (coverEntropy_monotone (tentMapFamily s) (coreIntervalTent_subset_unitInterval hs0 hs2)))

private lemma image_tentMapFamily_Icc_of_le_half {s u v : ℝ} (hs0 : 0 < s) (hv : v ≤ 1 / 2) :
    tentMapFamily s '' Icc u v = Icc (s * u) (s * v) := by
  refine Subset.antisymm ?_ fun y ⟨hy1, hy2⟩ ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [tentMapFamily_of_le_half (hx.2.trans hv)]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hs0.le, mul_le_mul_of_nonneg_left hx.2 hs0.le⟩
  · refine ⟨y / s, ⟨(le_div_iff₀ hs0).mpr (by linarith), (div_le_iff₀ hs0).mpr (by linarith)⟩, ?_⟩
    rw [tentMapFamily_of_le_half ((div_le_iff₀ hs0).mpr (hy2.trans (by nlinarith))),
      mul_div_cancel₀ _ hs0.ne']

private lemma image_tentMapFamily_Icc_of_half_le {s u v : ℝ} (hs0 : 0 < s) (hu : 1 / 2 ≤ u) :
    tentMapFamily s '' Icc u v = Icc (s * (1 - v)) (s * (1 - u)) := by
  refine Subset.antisymm ?_ fun y ⟨hy1, hy2⟩ ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [tentMapFamily_of_half_le (hu.trans hx.1)]
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left hx.2 1) hs0.le,
      mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 1) hs0.le⟩
  · have hdiv1 : 1 - v ≤ y / s := (le_div_iff₀ hs0).mpr (by linarith)
    have hdiv2 : y / s ≤ 1 - u := (div_le_iff₀ hs0).mpr (by linarith)
    refine ⟨1 - y / s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [tentMapFamily_of_half_le (by linarith)]; field_simp [hs0.ne']; ring

private lemma image_tentMapFamily_core_right {s : ℝ} (hs1 : 1 ≤ s) :
    tentMapFamily s '' Icc (1 / 2) (coreIntervalRight s) = coreIntervalTent s := by
  rw [image_tentMapFamily_Icc_of_half_le (zero_lt_one.trans_le hs1) le_rfl,
    coreIntervalTent_def]; dsimp only
  rw [coreIntervalLeft_apply, coreIntervalRight_apply]; congr 1; ring

private lemma exists_iterate_image_Icc_eq_core {s : ℝ} (hs1 : Real.sqrt 2 < s) (hs2 : s ≤ 2) :
    ∀ (K : ℕ) (u v : ℝ), Icc u v ⊆ coreIntervalTent s → u < v →
      coreIntervalRight s - coreIntervalLeft s < (s ^ 2 / 2) ^ K * (v - u) →
      ∃ n : ℕ, (tentMapFamily s)^[n] '' Icc u v = coreIntervalTent s := by
  have hs_gt1 : 1 < s :=
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)).trans hs1
  have hs0 : 0 < s := zero_lt_one.trans hs_gt1
  have hrho_le : s ^ 2 / 2 ≤ s := by nlinarith
  have hmaps := mapsTo_tentMapFamily_coreIntervalTent hs_gt1.le hs2
  intro K; induction K with
  | zero =>
    intro u v huv huv_lt hlen
    have := (huv (left_mem_Icc.mpr huv_lt.le)).1; have := (huv (right_mem_Icc.mpr huv_lt.le)).2
    simp only [pow_zero, one_mul] at hlen; linarith
  | succ K ih =>
    intro u v huv huv_lt hlen
    have hu_core := (huv (left_mem_Icc.mpr huv_lt.le)).1
    have hv_core := (huv (right_mem_Icc.mpr huv_lt.le)).2
    have hrho_pow_pos : 0 < (s ^ 2 / 2) ^ K := by positivity
    -- Case 1: [u, v] lies on the left affine branch [0, 1/2]; length expands by s ≥ s^2 / 2.
    rcases le_or_gt v (1 / 2) with hv_half | hv_half
    · have himg := image_tentMapFamily_Icc_of_le_half (u := u) hs0 hv_half
      have hlen' : coreIntervalRight s - coreIntervalLeft s <
          (s ^ 2 / 2) ^ K * (s * v - s * u) := by
        rw [pow_succ'] at hlen
        nlinarith [mul_le_mul_of_nonneg_right hrho_le (sub_pos.mpr huv_lt).le]
      obtain ⟨n, hn⟩ := ih (s * u) (s * v) (himg ▸ hmaps.image_subset.trans' (image_mono huv))
        (mul_lt_mul_of_pos_left huv_lt hs0) hlen'
      exact ⟨n + 1, by rw [Function.iterate_add, image_comp, Function.iterate_one, himg, hn]⟩
    -- Case 2: [u, v] lies on the right affine branch [1/2, 1]; length expands by s ≥ s^2 / 2.
    · rcases le_or_gt (1 / 2) u with hu_half | hu_half
      · have himg := image_tentMapFamily_Icc_of_half_le (v := v) hs0 hu_half
        have hlen' : coreIntervalRight s - coreIntervalLeft s <
            (s ^ 2 / 2) ^ K * (s * (1 - u) - s * (1 - v)) := by
          rw [pow_succ'] at hlen
          nlinarith [mul_le_mul_of_nonneg_right hrho_le (sub_pos.mpr huv_lt).le]
        obtain ⟨n, hn⟩ := ih (s * (1 - v)) (s * (1 - u))
          (himg ▸ hmaps.image_subset.trans' (image_mono huv)) (by nlinarith) hlen'
        exact ⟨n + 1, by rw [Function.iterate_add, image_comp, Function.iterate_one, himg, hn]⟩
      -- Case 3: [u, v] straddles 1/2; two iterates either cover the core or expand by s^2 / 2.
      · let w : ℝ := min (s * u) (s * (1 - v))
        have hw_lt : w < coreIntervalRight s := by
          rw [coreIntervalRight_apply]; exact min_lt_iff.mpr (Or.inl (by nlinarith))
        have himg1 : tentMapFamily s '' Icc u v = Icc w (coreIntervalRight s) := by
          rw [← Icc_union_Icc_eq_Icc hu_half.le hv_half.le, image_union,
            image_tentMapFamily_Icc_of_le_half (u := u) hs0 le_rfl,
            image_tentMapFamily_Icc_of_half_le (v := v) hs0 le_rfl,
            show s * (1 / 2 : ℝ) = coreIntervalRight s by rw [coreIntervalRight_apply]; ring,
            show s * (1 - 1 / 2 : ℝ) = coreIntervalRight s by rw [coreIntervalRight_apply]; ring]
          refine Subset.antisymm (union_subset (Icc_subset_Icc (min_le_left _ _) le_rfl)
              (Icc_subset_Icc (min_le_right _ _) le_rfl)) fun y ⟨hy1, hy2⟩ ↦ ?_
          rcases min_cases (s * u) (s * (1 - v)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
            [exact Or.inl ⟨hmin ▸ hy1, hy2⟩; exact Or.inr ⟨hmin ▸ hy1, hy2⟩]
        have hw_core : Icc w (coreIntervalRight s) ⊆ coreIntervalTent s :=
          himg1 ▸ (image_mono huv).trans hmaps.image_subset
        rcases le_or_gt w (1 / 2) with hw_half | hw_half
        · refine ⟨2, ?_⟩
          rw [Function.iterate_succ', image_comp, Function.iterate_one, himg1]
          refine Subset.antisymm (hmaps.image_subset.trans' (image_mono hw_core)) ?_
          rw [← image_tentMapFamily_core_right hs_gt1.le]
          exact image_mono (Icc_subset_Icc hw_half le_rfl)
        · have himg2 : tentMapFamily s '' Icc w (coreIntervalRight s) =
              Icc (coreIntervalLeft s) (s * (1 - w)) := by
            rw [image_tentMapFamily_Icc_of_half_le hs0 hw_half.le, coreIntervalRight_apply,
              coreIntervalLeft_apply]
          have hw_gap : (s / 2) * (v - u) ≤ coreIntervalRight s - w := by
            rw [coreIntervalRight_apply]
            rcases min_cases (s * u) (s * (1 - v)) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
              [dsimp [w]; dsimp [w]] <;> rw [hmin] <;> nlinarith
          have hlen' : coreIntervalRight s - coreIntervalLeft s <
              (s ^ 2 / 2) ^ K * (s * (1 - w) - coreIntervalLeft s) := by
            have h1 : s ^ 2 / 2 * (v - u) ≤ s * (1 - w) - coreIntervalLeft s := by
              have hsc := mul_le_mul_of_nonneg_left hw_gap hs0.le
              rw [coreIntervalRight_apply] at hsc; rw [coreIntervalLeft_apply]; linarith
            rw [pow_succ'] at hlen; nlinarith
          have himg12 : (tentMapFamily s)^[2] '' Icc u v =
              Icc (coreIntervalLeft s) (s * (1 - w)) := by
            rw [Function.iterate_succ', image_comp, Function.iterate_one, himg1, himg2]
          have hsub2 : Icc (coreIntervalLeft s) (s * (1 - w)) ⊆ coreIntervalTent s :=
            himg12 ▸ (image_mono huv).trans (hmaps.iterate 2).image_subset
          rw [coreIntervalRight_apply] at hw_lt
          obtain ⟨n, hn⟩ := ih (coreIntervalLeft s) (s * (1 - w)) hsub2
            (by rw [coreIntervalLeft_apply]; nlinarith) hlen'
          exact ⟨n + 2, by rw [Function.iterate_add, image_comp, himg12, hn]⟩

/-- **Topological exactness of the tent map on its core**: for $\sqrt{2} < s \le 2$, the
restriction of `Dynamics.tentMapFamily s` to the invariant core subtype
`PaperLib.Dynamics.coreIntervalTent s` is topologically exact. -/
theorem isTopologicallyExact_tentMapFamily_core {s : ℝ} (hs1 : Real.sqrt 2 < s) (hs2 : s ≤ 2) :
    IsTopologicallyExact
      ((mapsTo_tentMapFamily_coreIntervalTent
        (((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)).trans hs1).le
        hs2).restrict (tentMapFamily s) (coreIntervalTent s) (coreIntervalTent s)) := by
  intro U hU_open ⟨x₀, hx₀U⟩
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU_open
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp hV_open (x₀ : ℝ) (by rw [← hV_eq] at hx₀U; exact hx₀U)
  have hs_gt1 : 1 < s :=
    ((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)).trans hs1
  have hab : coreIntervalLeft s < coreIntervalRight s :=
    coreIntervalLeft_lt_coreIntervalRight hs_gt1
  let u : ℝ := max (coreIntervalLeft s) ((x₀ : ℝ) - δ / 2)
  let v : ℝ := min (coreIntervalRight s) ((x₀ : ℝ) + δ / 2)
  have huv_lt : u < v := lt_min
    (max_lt hab (by linarith [x₀.2.2])) (max_lt (by linarith [x₀.2.1]) (by linarith))
  have huv_core : Icc u v ⊆ coreIntervalTent s :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have huv_V : Icc u v ⊆ V := fun y hy ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right (coreIntervalLeft s) ((x₀ : ℝ) - δ / 2)],
      by linarith [hy.2, min_le_right (coreIntervalRight s) ((x₀ : ℝ) + δ / 2)]⟩
  have hsq2 : 2 < s ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
    ((coreIntervalRight s - coreIntervalLeft s) / (v - u)) (by linarith : 1 < s ^ 2 / 2)
  obtain ⟨n, hn⟩ := exists_iterate_image_Icc_eq_core hs1 hs2 K u v huv_core huv_lt
    ((div_lt_iff₀ (sub_pos.mpr huv_lt)).mp hK)
  refine ⟨n, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, hx_Icc, hxy⟩ : (y : ℝ) ∈ (tentMapFamily s)^[n] '' Icc u v := hn.symm ▸ y.2
  refine ⟨⟨x, huv_core hx_Icc⟩, (by rw [← hV_eq]; exact huv_V hx_Icc), Subtype.ext ?_⟩
  have hres : ∀ k (z : coreIntervalTent s),
      (((mapsTo_tentMapFamily_coreIntervalTent hs_gt1.le hs2).restrict
        (tentMapFamily s) (coreIntervalTent s) (coreIntervalTent s))^[k] z : ℝ) =
        (tentMapFamily s)^[k] (z : ℝ) := fun k z ↦ by
    induction k generalizing z <;> simp_all [Function.iterate_succ_apply']
  rw [hres, hxy]

/-- **Topological mixing of the tent map on its core**: for $\sqrt{2} < s \le 2$, the
restriction of `Dynamics.tentMapFamily s` to the invariant core subtype
`PaperLib.Dynamics.coreIntervalTent s` is topologically mixing. -/
theorem isTopologicallyMixing_tentMapFamily_core {s : ℝ} (hs1 : Real.sqrt 2 < s) (hs2 : s ≤ 2) :
    IsTopologicallyMixing
      ((mapsTo_tentMapFamily_coreIntervalTent
        (((Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)).trans hs1).le
        hs2).restrict (tentMapFamily s) (coreIntervalTent s) (coreIntervalTent s)) :=
  (isTopologicallyExact_tentMapFamily_core hs1 hs2).isTopologicallyMixing

end TentCore

end PaperLib.Dynamics
