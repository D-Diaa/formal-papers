/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BlockCoordinate.Basic
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Separable Extended-Real Proximal Operators and Blockwise Smoothness on `PiLp 2`

Coordinatewise factorization of extended-real regularizers, subdifferentials, Moreau–Yosida
resolvents, proximal operators, proximal-gradient steps, and gradient mappings on finite
Hilbert direct sums `PiLp 2 E`, together with global-from-block Lipschitz gradient bounds and
directional blockwise smoothness estimates.

## Main declarations

- **Separable sum functional**: `Optimization.separableSum`, `Optimization.separableSum_def`,
  `Optimization.separableSum_apply`, `Optimization.separableSum_ne_bot`,
  `Optimization.separableSum_ne_top_iff`, `Optimization.toReal_separableSum`,
  `Optimization.isProper_separableSum`, `Optimization.lowerSemicontinuous_separableSum`,
  `Optimization.convex_epigraph_separableSum`, `Optimization.separableSum_blockInsert_sub`.
- **Coordinatewise proximal factorization**:
  `Optimization.mem_subdifferential_separableSum_iff`,
  `Optimization.mem_moreauYosidaResolvent_separableSum_iff`,
  `Optimization.proximalMap_separableSum`, `Optimization.proximalMap_separableSum_apply`,
  `Optimization.proxGradStep_separableSum_apply`,
  `Optimization.proxGradStep_separableSum_zero_apply`,
  `Optimization.proxGradStep_separableSum_apply_of_ne_top`,
  `Optimization.gradMapping_separableSum_apply`,
  `Optimization.gradMapping_separableSum_apply_of_pos`,
  `Optimization.norm_sq_gradMapping_separableSum`,
  `Optimization.norm_sq_gradMapping_separableSum_of_pos`,
  `Optimization.blockInsert_proxGradStep_eq_add_blockEmbedCLM`.
- **Blockwise and global smoothness**:
  `Optimization.lipschitzWith_grad_of_blockSmooth`, `Optimization.lipschitzWith_of_blockSmooth`,
  `Optimization.hasFDerivAt_blockInsert_comp`, `Optimization.hasDerivAt_add_smul_blockEmbedCLM`,
  `Optimization.blockInsert_apply_le_add_inner_add_div_norm_sq`.
-/

public section

open PaperLib.Optimization TauCeti WithLp Set
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Separable Sum Functional on `PiLp 2 E` -/

section FinsetEReal

private lemma finset_sum_ne_bot {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf i (Finset.mem_insert_self i s), ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)⟩

private lemma finset_sum_ne_top_iff {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊤ ↔ ∀ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hbot_s : ∑ j ∈ s, f j ≠ ⊥ :=
      finset_sum_ne_bot fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hbot_i : f i ≠ ⊥ := hf i (Finset.mem_insert_self i s)
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    constructor
    · intro hsum j hj
      rcases Finset.mem_insert.mp hj with rfl | hj_s
      · intro htop
        rw [htop, EReal.top_add_of_ne_bot hbot_s] at hsum
        exact hsum rfl
      · refine ih'.mp (fun htop ↦ ?_) j hj_s
        rw [htop, EReal.add_top_of_ne_bot hbot_i] at hsum
        exact hsum rfl
    · intro htop
      exact EReal.add_ne_top (htop i (Finset.mem_insert_self i s))
        (ih'.mpr fun j hj ↦ htop j (Finset.mem_insert_of_mem hj))

private lemma toReal_finset_sum {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∀ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  rw [← EReal.coe_eq_coe_iff,
    EReal.coe_toReal ((finset_sum_ne_top_iff hbot).mpr htop) (finset_sum_ne_bot hbot),
    EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (EReal.coe_toReal (htop i hi) (hbot i hi)).symm

end FinsetEReal

section SeparableSum

variable {ι : Type*} [Fintype ι] {E : ι → Type*}

/-- Separable extended-real sum functional `x ↦ ∑ i : ι, R i (x i)` on `PiLp 2 E`. -/
noncomputable def separableSum (R : ∀ i, E i → EReal) (x : PiLp 2 E) : EReal :=
  ∑ i : ι, R i (x i)

/-- Unapplied definitional unfolding of `Optimization.separableSum`. -/
theorem separableSum_def (R : ∀ i, E i → EReal) :
    separableSum R = fun x : PiLp 2 E ↦ ∑ i : ι, R i (x i) := (rfl)

/-- Coordinate-sum evaluation formula for `Optimization.separableSum`. -/
@[simp, grind =]
theorem separableSum_apply (R : ∀ i, E i → EReal) (x : PiLp 2 E) :
    separableSum R x = ∑ i : ι, R i (x i) := (rfl)

/-- If every summand `R i` avoids `⊥`, then `separableSum R` never takes the value `⊥`. -/
theorem separableSum_ne_bot {R : ∀ i, E i → EReal} (hbot : ∀ i u, R i u ≠ ⊥) (x : PiLp 2 E) :
    separableSum R x ≠ ⊥ := by
  rw [separableSum_apply]; exact finset_sum_ne_bot fun i _ ↦ hbot i (x i)

/-- When every summand avoids `⊥`, `separableSum R x ≠ ⊤` iff every coordinate value avoids `⊤`.
-/
theorem separableSum_ne_top_iff {R : ∀ i, E i → EReal} (hbot : ∀ i u, R i u ≠ ⊥) (x : PiLp 2 E) :
    separableSum R x ≠ ⊤ ↔ ∀ i, R i (x i) ≠ ⊤ := by
  rw [separableSum_apply, finset_sum_ne_top_iff fun i _ ↦ hbot i (x i)]; simp

/-- Real-value decomposition of `separableSum R x` when every coordinate value is finite. -/
theorem toReal_separableSum {R : ∀ i, E i → EReal} {x : PiLp 2 E}
    (hbot : ∀ i, R i (x i) ≠ ⊥) (htop : ∀ i, R i (x i) ≠ ⊤) :
    (separableSum R x).toReal = ∑ i : ι, (R i (x i)).toReal := by
  rw [separableSum_apply]; exact toReal_finset_sum (fun i _ ↦ hbot i) (fun i _ ↦ htop i)

/-- Properness passes from each coordinate regularizer `R i` to `separableSum R`. -/
theorem isProper_separableSum {R : ∀ i, E i → EReal} (hR : ∀ i, IsProper (R i)) :
    IsProper (separableSum R) := by
  have hbot : ∀ i u, R i u ≠ ⊥ := fun i u ↦ (hR i).ne_bot u
  rw [isProper_iff]; refine ⟨separableSum_ne_bot hbot, ?_⟩
  choose u hu using fun i ↦ (hR i).exists_ne_top
  exact ⟨WithLp.toLp 2 u, (separableSum_ne_top_iff hbot (WithLp.toLp 2 u)).mpr fun i ↦ hu i⟩

/-- Difference of real values of `separableSum R` under a single-block update `blockInsert x j u`
cancels all complementary coordinates `i ≠ j`. -/
theorem separableSum_blockInsert_sub {R : ∀ i, E i → EReal} {x : PiLp 2 E} {j : ι} {u : E j}
    (hbot : ∀ i, R i (x i) ≠ ⊥) (htop : ∀ i, R i (x i) ≠ ⊤)
    (hubot : R j u ≠ ⊥) (hutop : R j u ≠ ⊤) :
    (separableSum R (blockInsert x j u)).toReal - (separableSum R x).toReal =
      (R j u).toReal - (R j (x j)).toReal := by
  classical
  have hins_bot : ∀ i, R i (blockInsert x j u i) ≠ ⊥ := fun i ↦ by
    by_cases h : i = j
    · subst h; simpa using hubot
    · simpa [blockInsert_ne h] using hbot i
  have hins_top : ∀ i, R i (blockInsert x j u i) ≠ ⊤ := fun i ↦ by
    by_cases h : i = j
    · subst h; simpa using hutop
    · simpa [blockInsert_ne h] using htop i
  rw [toReal_separableSum hins_bot hins_top, toReal_separableSum hbot htop,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (R i (blockInsert x j u i)).toReal)
      (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (R i (x i)).toReal) (Finset.mem_univ j),
    blockInsert_same]
  have hrest : ∑ i ∈ Finset.univ.erase j, (R i (blockInsert x j u i)).toReal =
      ∑ i ∈ Finset.univ.erase j, (R i (x i)).toReal := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [blockInsert_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  ring

/-- Lower semicontinuity passes from `⊥`-free coordinate functionals `R i` to `separableSum R`. -/
theorem lowerSemicontinuous_separableSum [∀ i, TopologicalSpace (E i)]
    {R : ∀ i, E i → EReal} (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hbot : ∀ i u, R i u ≠ ⊥) :
    LowerSemicontinuous (separableSum R) := by
  classical
  have hcoord : ∀ i : ι, LowerSemicontinuous (fun x : PiLp 2 E ↦ R i (x i)) :=
    fun i x y hy ↦ (PiLp.continuous_apply 2 E i).continuousAt (hlsc i (x i) y hy)
  suffices hs : ∀ s : Finset ι, LowerSemicontinuous (fun x : PiLp 2 E ↦ ∑ i ∈ s, R i (x i)) by
    simpa [separableSum_def] using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hcoord i).add' ih fun x ↦ EReal.continuousAt_add
      (.inr (finset_sum_ne_bot fun j _ ↦ hbot j (x j)))
      (.inl (hbot i (x i)))

/-- Epigraph convexity passes from `⊥`-free coordinate functionals `R i` to `separableSum R`. -/
theorem convex_epigraph_separableSum [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {R : ∀ i, E i → EReal} (hbot : ∀ i u, R i u ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2}) :
    Convex ℝ {p : PiLp 2 E × ℝ | separableSum R p.1 ≤ p.2} := by
  rintro ⟨x₁, t₁⟩ hp₁ ⟨x₂, t₂⟩ hp₂ a b ha hb hab
  change separableSum R x₁ ≤ (t₁ : EReal) at hp₁
  change separableSum R x₂ ≤ (t₂ : EReal) at hp₂
  change separableSum R (a • x₁ + b • x₂) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
  have h1_top : separableSum R x₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁
  have h2_top : separableSum R x₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂
  have h1_coord_top : ∀ i, R i (x₁ i) ≠ ⊤ :=
    (separableSum_ne_top_iff hbot x₁).mp h1_top
  have h2_coord_top : ∀ i, R i (x₂ i) ≠ ⊤ :=
    (separableSum_ne_top_iff hbot x₂).mp h2_top
  have hcoord : ∀ i : ι,
      R i ((a • x₁ + b • x₂) i) ≤
        ((a * (R i (x₁ i)).toReal + b * (R i (x₂ i)).toReal : ℝ) : EReal) := fun i ↦ by
    have hpt : (a • x₁ + b • x₂) i = a • x₁ i + b • x₂ i := rfl
    rw [hpt]
    exact le_coe_of_convex_epigraph (hconv i) (h1_coord_top i) (h2_coord_top i) ha hb hab
  have hsum : separableSum R (a • x₁ + b • x₂) ≤
      ∑ i : ι, ((a * (R i (x₁ i)).toReal + b * (R i (x₂ i)).toReal : ℝ) : EReal) := by
    rw [separableSum_apply]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hrhs :
      (∑ i : ι, ((a * (R i (x₁ i)).toReal + b * (R i (x₂ i)).toReal : ℝ) : EReal)) =
        ((a * (separableSum R x₁).toReal + b * (separableSum R x₂).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, toReal_separableSum (fun i ↦ hbot i _) h1_coord_top,
      toReal_separableSum (fun i ↦ hbot i _) h2_coord_top]
  have h1_real : (separableSum R x₁).toReal ≤ t₁ := by
    have h := EReal.toReal_le_toReal hp₁ (separableSum_ne_bot hbot x₁) (EReal.coe_ne_top _)
    simpa using h
  have h2_real : (separableSum R x₂).toReal ≤ t₂ := by
    have h := EReal.toReal_le_toReal hp₂ (separableSum_ne_bot hbot x₂) (EReal.coe_ne_top _)
    simpa using h
  refine hsum.trans (hrhs.le.trans (EReal.coe_le_coe_iff.mpr ?_))
  nlinarith

end SeparableSum

/-! ### 2. Coordinatewise Factorization of Proximal Operators and Subdifferentials -/

section SeparableProximal

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Coordinatewise factorization of the Moreau–Yosida resolvent of a proper separable sum
functional `separableSum R` for `0 < γ`. -/
theorem mem_moreauYosidaResolvent_separableSum_iff {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) {γ : ℝ≥0} (hγ : 0 < γ) {x p : PiLp 2 E} :
    p ∈ moreauYosidaResolvent (separableSum R) γ x ↔
      ∀ i, p i ∈ moreauYosidaResolvent (R i) γ (x i) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hbot : ∀ i u, R i u ≠ ⊥ := fun i u ↦ (hR i).ne_bot u
  have hdist_sq : ∀ a b : PiLp 2 E,
      ((dist a b ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) =
        ∑ i : ι, ((dist (a i) (b i) ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) := fun a b ↦ by
    rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff, dist_eq_norm, PiLp.norm_sq_eq_of_L2,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, dist_eq_norm]
  constructor
  · intro hp j
    have hp_top : separableSum R p ≠ ⊤ :=
      apply_ne_top_of_mem_moreauYosidaResolvent hp
        (moreauYosida_ne_top_of_isProper (isProper_separableSum hR) hγ x)
    have hp_coord_top : ∀ i, R i (p i) ≠ ⊤ :=
      (separableSum_ne_top_iff hbot p).mp hp_top
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro u
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hγ, coe_edist_sq_div_eq_coe_dist_sq_div hγ]
    rcases eq_or_ne (R j u) ⊤ with hu_top | hu_top
    · rw [hu_top, EReal.top_add_coe]
      exact le_top
    · have hle := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ hp (blockInsert p j u)
      have hins_top : separableSum R (blockInsert p j u) ≠ ⊤ :=
        (separableSum_ne_top_iff hbot (blockInsert p j u)).mpr fun i ↦ by
          classical
          by_cases hij : i = j
          · subst hij; simpa using hu_top
          · simpa [blockInsert_ne hij] using hp_coord_top i
      rw [← EReal.coe_toReal hp_top (separableSum_ne_bot hbot p),
        ← EReal.coe_toReal hins_top (separableSum_ne_bot hbot (blockInsert p j u)),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      have hsub := separableSum_blockInsert_sub (R := R) (x := p) (j := j) (u := u)
        (fun i ↦ hbot i _) hp_coord_top (hbot j u) hu_top
      have hdist_diff : dist x (blockInsert p j u) ^ 2 - dist x p ^ 2 =
          dist (x j) u ^ 2 - dist (x j) (p j) ^ 2 := by
        classical
        rw [dist_eq_norm, dist_eq_norm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
          ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖(x - blockInsert p j u) i‖ ^ 2)
            (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖(x - p) i‖ ^ 2) (Finset.mem_univ j)]
        have hrest :
            ∑ i ∈ Finset.univ.erase j, ‖(x - blockInsert p j u) i‖ ^ 2 =
              ∑ i ∈ Finset.univ.erase j, ‖(x - p) i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [blockInsert_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest]
        simp only [PiLp.sub_apply, blockInsert_same, dist_eq_norm]
        ring
      have hreal : (R j (p j)).toReal + dist (x j) (p j) ^ 2 / (2 * (γ : ℝ)) ≤
          (R j u).toReal + dist (x j) u ^ 2 / (2 * (γ : ℝ)) := by
        have hdiv : dist x (blockInsert p j u) ^ 2 / (2 * (γ : ℝ)) -
            dist x p ^ 2 / (2 * (γ : ℝ)) =
            dist (x j) u ^ 2 / (2 * (γ : ℝ)) - dist (x j) (p j) ^ 2 / (2 * (γ : ℝ)) := by
          rw [← sub_div, hdist_diff, sub_div]
        linarith
      rw [← EReal.coe_toReal (hp_coord_top j) (hbot j (p j)),
        ← EReal.coe_toReal hu_top (hbot j u), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hreal
  · intro hp
    rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    rw [coe_edist_sq_div_eq_coe_dist_sq_div hγ, coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      separableSum_apply, separableSum_apply, hdist_sq x p, hdist_sq x z,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [coe_edist_sq_div_eq_coe_dist_sq_div hγ] using
      apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ (hp i) (z i)

section NormedProxGrad

variable [∀ i, NormedSpace ℝ (E i)]

/-- At zero step size `γ = 0` and on the effective domain `∀ j, R j (x j) ≠ ⊤`,
`proxGradStep g (separableSum R) 0 x` factorizes coordinatewise (reducing to `x i`). -/
theorem proxGradStep_separableSum_zero_apply (g : PiLp 2 E → PiLp 2 E) {R : ∀ i, E i → EReal}
    (hbot : ∀ i u, R i u ≠ ⊥) {x : PiLp 2 E} (hx : ∀ j, R j (x j) ≠ ⊤) (i : ι) :
    proxGradStep g (separableSum R) 0 x i =
      proximalMap (R i) 0 (x i - ((0 : ℝ≥0) : ℝ) • g x i) := by
  have hsum_top : separableSum R x ≠ ⊤ :=
    (separableSum_ne_top_iff hbot x).mpr hx
  have hlhs : proxGradStep g (separableSum R) 0 x = x :=
    proxGradStep_zero_step g (separableSum_ne_bot hbot) hsum_top
  have hrhs : proxGradStep (fun _ ↦ g x i) (R i) 0 (x i) = x i :=
    proxGradStep_zero_step (fun _ ↦ g x i) (hbot i) (hx i)
  rw [hlhs]
  rw [proxGradStep_def] at hrhs
  exact hrhs.symm

/-- Single-block proximal update identity expressing `blockInsert` of a single-coordinate proximal
step as an additive displacement along `blockEmbedCLM E j`. -/
theorem blockInsert_proxGradStep_eq_add_blockEmbedCLM (R : ∀ i, E i → EReal) (γ : ℝ≥0)
    (x : PiLp 2 E) (j : ι) (v : E j) :
    blockInsert x j (proximalMap (R j) γ (x j - (γ : ℝ) • v)) =
      x + blockEmbedCLM E j (proximalMap (R j) γ (x j - (γ : ℝ) • v) - x j) :=
  blockInsert_eq_add_blockEmbedCLM x j (proximalMap (R j) γ (x j - (γ : ℝ) • v))

end NormedProxGrad

section InnerProximal

variable [∀ i, InnerProductSpace ℝ (E i)]

private lemma inner_piLp_blockEmbedCLM (y : PiLp 2 E) (j : ι) (h : E j) :
    ⟪y, blockEmbedCLM E j h⟫ = ⟪y j, h⟫ := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [blockEmbedCLM_same]
  · intro i _ hij
    rw [blockEmbedCLM_ne hij, inner_zero_right]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Coordinatewise factorization of the Hilbert subdifferential of a proper separable sum
functional `separableSum R`. -/
theorem mem_subdifferential_separableSum_iff {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) {x ξ : PiLp 2 E} :
    ξ ∈ subdifferential (innerₗ (PiLp 2 E)) (separableSum R) x ↔
      ∀ i, ξ i ∈ subdifferential (innerₗ (E i)) (R i) (x i) := by
  have hbot : ∀ i u, R i u ≠ ⊥ := fun i u ↦ (hR i).ne_bot u
  constructor
  · intro hξ j
    have hx_top : separableSum R x ≠ ⊤ :=
      ne_top_of_mem_subdifferential (innerₗ (PiLp 2 E)) hξ
    have hxj_top : ∀ i, R i (x i) ≠ ⊤ :=
      (separableSum_ne_top_iff hbot x).mp hx_top
    refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ (E j))
      (hR j).ne_bot (hxj_top j)).mpr fun u hu ↦ ?_
    have hins_top : separableSum R (blockInsert x j u) ≠ ⊤ :=
      (separableSum_ne_top_iff hbot (blockInsert x j u)).mpr fun i ↦ by
        classical
        by_cases hij : i = j
        · subst hij; simpa using hu
        · simpa [blockInsert_ne hij] using hxj_top i
    have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ (PiLp 2 E)) hξ hins_top
    have hdisp : blockInsert x j u - x = blockEmbedCLM E j (u - x j) := by
      rw [blockInsert_eq_add_blockEmbedCLM, add_sub_cancel_left]
    rw [innerₗ_apply_apply, hdisp, real_inner_comm, inner_piLp_blockEmbedCLM, real_inner_comm]
      at hsub
    have hdiff := separableSum_blockInsert_sub (R := R) (x := x) (j := j) (u := u)
      (fun i ↦ hbot i _) hxj_top (hbot j u) hu
    rw [innerₗ_apply_apply]
    linarith
  · intro hξ
    have hx_top : separableSum R x ≠ ⊤ :=
      (separableSum_ne_top_iff hbot x).mpr fun i ↦
        ne_top_of_mem_subdifferential (innerₗ (E i)) (hξ i)
    refine (mem_subdifferential_iff_forall_toReal_add_le (innerₗ (PiLp 2 E))
      (separableSum_ne_bot hbot) hx_top).mpr fun z hz_top ↦ ?_
    have hz_coord_top : ∀ i, R i (z i) ≠ ⊤ :=
      (separableSum_ne_top_iff hbot z).mp hz_top
    have hx_coord_top : ∀ i, R i (x i) ≠ ⊤ :=
      (separableSum_ne_top_iff hbot x).mp hx_top
    have hcoord : ∀ i : ι, (R i (x i)).toReal + ⟪z i - x i, ξ i⟫ ≤ (R i (z i)).toReal :=
      fun i ↦ by
        have h := toReal_add_le_toReal_of_mem_subdifferential (innerₗ (E i))
          (hξ i) (hz_coord_top i)
        rwa [innerₗ_apply_apply] at h
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    rw [Finset.sum_add_distrib, ← toReal_separableSum (fun i ↦ hbot i _) hx_coord_top,
      ← toReal_separableSum (fun i ↦ hbot i _) hz_coord_top] at hsum
    have hinner : innerₗ (PiLp 2 E) (z - x) ξ = ∑ i : ι, ⟪z i - x i, ξ i⟫ := by
      rw [innerₗ_apply_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, real_inner_comm]
    rwa [hinner]

section CompleteProximal

variable [∀ i, CompleteSpace (E i)]

/-- On a finite product of complete Hilbert spaces `E i`, `proximalMap (separableSum R)`
factorizes coordinatewise. -/
theorem proximalMap_separableSum {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) :
    proximalMap (separableSum R) γ x = WithLp.toLp 2 (fun i ↦ proximalMap (R i) γ (x i)) := by
  have hbot : ∀ i u, R i u ≠ ⊥ := fun i u ↦ (hR i).ne_bot u
  symm
  rw [eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_separableSum hR)
    (convex_epigraph_separableSum hbot hconv) (lowerSemicontinuous_separableSum hlsc hbot) hγ,
    mem_moreauYosidaResolvent_separableSum_iff hR hγ]
  intro i
  exact proximalMap_mem_moreauYosidaResolvent (hR i) (hconv i) (hlsc i) hγ (x i)

/-- Coordinatewise evaluation of `proximalMap (separableSum R) γ x` for `0 < γ`. -/
theorem proximalMap_separableSum_apply {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) (i : ι) :
    proximalMap (separableSum R) γ x i = proximalMap (R i) γ (x i) := by
  rw [proximalMap_separableSum hR hlsc hconv hγ x]

/-- Coordinatewise factorization of `proxGradStep g (separableSum R) γ x` for positive step size
`0 < γ`. -/
theorem proxGradStep_separableSum_apply (g : PiLp 2 E → PiLp 2 E) {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) (i : ι) :
    proxGradStep g (separableSum R) γ x i =
      proximalMap (R i) γ (x i - (γ : ℝ) • g x i) := by
  rw [proxGradStep_def, proximalMap_separableSum_apply hR hlsc hconv hγ,
    PiLp.sub_apply, PiLp.smul_apply]

/-- Unified coordinatewise factorization of `proxGradStep g (separableSum R) γ x` covering both
`0 < γ` and `γ = 0` on the effective domain `∀ j, R j (x j) ≠ ⊤`. -/
theorem proxGradStep_separableSum_apply_of_ne_top (g : PiLp 2 E → PiLp 2 E)
    {R : ∀ i, E i → EReal} (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    (γ : ℝ≥0) {x : PiLp 2 E} (hdom : γ = 0 → ∀ j, R j (x j) ≠ ⊤) (i : ι) :
    proxGradStep g (separableSum R) γ x i =
      proximalMap (R i) γ (x i - (γ : ℝ) • g x i) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact proxGradStep_separableSum_zero_apply g (fun j u ↦ (hR j).ne_bot u) (hdom rfl) i
  · exact proxGradStep_separableSum_apply g hR hlsc hconv (pos_iff_ne_zero.mpr hγ) x i

/-- Coordinatewise factorization of the proximal-gradient mapping `gradMapping g (separableSum R)`
for every step size `γ : ℝ≥0`. -/
theorem gradMapping_separableSum_apply (g : PiLp 2 E → PiLp 2 E) {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    (γ : ℝ≥0) (x : PiLp 2 E) (i : ι) :
    gradMapping g (separableSum R) γ x i =
      gradMapping (fun y ↦ g (blockInsert x i y) i) (R i) γ (x i) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [gradMapping_zero]
  · have hpos : 0 < γ := pos_iff_ne_zero.mpr hγ
    rw [gradMapping_of_pos g (separableSum R) hpos x,
      gradMapping_of_pos (fun y ↦ g (blockInsert x i y) i) (R i) hpos (x i),
      PiLp.smul_apply, PiLp.sub_apply,
      proxGradStep_separableSum_apply g hR hlsc hconv hpos x i,
      proxGradStep_def, blockInsert_self]

/-- Coordinate formula for `gradMapping g (separableSum R) γ x` when `0 < γ`. -/
theorem gradMapping_separableSum_apply_of_pos (g : PiLp 2 E → PiLp 2 E) {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) (i : ι) :
    gradMapping g (separableSum R) γ x i =
      (γ : ℝ)⁻¹ • (x i - proximalMap (R i) γ (x i - (γ : ℝ) • g x i)) := by
  rw [gradMapping_separableSum_apply g hR hlsc hconv γ x i,
    gradMapping_of_pos _ (R i) hγ (x i), proxGradStep_def, blockInsert_self]

/-- Squared-norm decomposition of `gradMapping g (separableSum R) γ x` as the finite sum of the
squared blockwise gradient mapping norms. -/
theorem norm_sq_gradMapping_separableSum (g : PiLp 2 E → PiLp 2 E) {R : ∀ i, E i → EReal}
    (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    (γ : ℝ≥0) (x : PiLp 2 E) :
    ‖gradMapping g (separableSum R) γ x‖ ^ 2 =
      ∑ i : ι, ‖gradMapping (fun y ↦ g (blockInsert x i y) i) (R i) γ (x i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradMapping_separableSum_apply g hR hlsc hconv γ x i]

/-- Explicit coordinatewise squared-norm decomposition of `gradMapping g (separableSum R) γ x`
when `0 < γ`. -/
theorem norm_sq_gradMapping_separableSum_of_pos (g : PiLp 2 E → PiLp 2 E)
    {R : ∀ i, E i → EReal} (hR : ∀ i, IsProper (R i)) (hlsc : ∀ i, LowerSemicontinuous (R i))
    (hconv : ∀ i, Convex ℝ {p : E i × ℝ | R i p.1 ≤ p.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : PiLp 2 E) :
    ‖gradMapping g (separableSum R) γ x‖ ^ 2 =
      ∑ i : ι, ‖(γ : ℝ)⁻¹ • (x i - proximalMap (R i) γ (x i - (γ : ℝ) • g x i))‖ ^ 2 := by
  rw [norm_sq_gradMapping_separableSum g hR hlsc hconv γ x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradMapping_of_pos _ (R i) hγ (x i), proxGradStep_def, blockInsert_self]

end CompleteProximal

end InnerProximal

end SeparableProximal

/-! ### 3. Blockwise Smoothness Implies Global Smoothness and Blockwise Descent -/

section BlockSmoothness

variable {ι : Type*} [Fintype ι] {E : ι → Type*}

/-- Blockwise coordinate-Lipschitz bounds `‖g (blockInsert x j (x j + h)) i - g x i‖ ≤ Lhat * ‖h‖`
(`0 ≤ Lhat`) imply global `(Fintype.card ι * Lhat)`-Lipschitz continuity of `g` on `PiLp 2 E`. -/
theorem lipschitzWith_grad_of_blockSmooth [∀ i, NormedAddCommGroup (E i)]
    {g : PiLp 2 E → PiLp 2 E} {Lhat : ℝ} (hLhat : 0 ≤ Lhat)
    (hg : ∀ (i j : ι) (x : PiLp 2 E) (h : E j),
      ‖g (blockInsert x j (x j + h)) i - g x i‖ ≤ Lhat * ‖h‖)
    (x y : PiLp 2 E) :
    ‖g y - g x‖ ≤ ((Fintype.card ι : ℝ) * Lhat) * ‖y - x‖ := by
  classical
  set m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let z : ℕ → PiLp 2 E := fun n ↦
    WithLp.toLp 2 (fun i ↦ if (e.symm i).val < n then y i else x i)
  have hz0 : z 0 = x := by ext i; simp [z]
  have hzm : z m = y := by ext i; simp [z]
  have hz_step : ∀ k : ℕ, (hk : k < m) →
      z (k + 1) =
        blockInsert (z k) (e ⟨k, hk⟩) (z k (e ⟨k, hk⟩) + (y (e ⟨k, hk⟩) - x (e ⟨k, hk⟩))) := by
    intro k hk; ext i
    by_cases hik : i = e ⟨k, hk⟩
    · subst hik; simp [z, blockInsert_same]
    · have hne : (e.symm i).val ≠ k :=
        fun heq ↦ hik ((Equiv.symm_apply_eq e).mp (Fin.ext heq))
      have hiff : (e.symm i).val < k + 1 ↔ (e.symm i).val < k := by omega
      simp [z, blockInsert_ne hik, hiff]
  let δ : ℕ → ℝ := fun k ↦ if hk : k < m then ‖y (e ⟨k, hk⟩) - x (e ⟨k, hk⟩)‖ else 0
  have hcoord : ∀ i : ι, ‖g y i - g x i‖ ≤ Lhat * ∑ j : ι, ‖y j - x j‖ := fun i ↦ by
    have htel : ∑ k ∈ Finset.range m, (g (z (k + 1)) i - g (z k) i) = g y i - g x i := by
      rw [Finset.sum_range_sub (fun k ↦ g (z k) i), hzm, hz0]
    have hstep_le : ∀ k ∈ Finset.range m, ‖g (z (k + 1)) i - g (z k) i‖ ≤ Lhat * δ k := by
      intro k hk
      have hk' : k < m := Finset.mem_range.mp hk
      have hδ : δ k = ‖y (e ⟨k, hk'⟩) - x (e ⟨k, hk'⟩)‖ := by simp [δ, hk']
      rw [hδ, hz_step k hk']
      exact hg i (e ⟨k, hk'⟩) (z k) (y (e ⟨k, hk'⟩) - x (e ⟨k, hk'⟩))
    calc
      ‖g y i - g x i‖
          = ‖∑ k ∈ Finset.range m, (g (z (k + 1)) i - g (z k) i)‖ := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range m, ‖g (z (k + 1)) i - g (z k) i‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m, Lhat * δ k := Finset.sum_le_sum hstep_le
      _ = Lhat * ∑ k ∈ Finset.range m, δ k := (Finset.mul_sum _ _ _).symm
      _ = Lhat * ∑ k : Fin m, δ k := by rw [← Fin.sum_univ_eq_sum_range δ m]
      _ = Lhat * ∑ k : Fin m, ‖y (e k) - x (e k)‖ := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [δ, k.isLt]
      _ = Lhat * ∑ j : ι, ‖y j - x j‖ := by
          congr 1; exact Equiv.sum_comp e (fun j ↦ ‖y j - x j‖)
  have hcs : (∑ j : ι, ‖y j - x j‖) ^ 2 ≤ (m : ℝ) * ‖y - x‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖y j - x j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have hnorm : ∑ j : ι, ‖y j - x j‖ ^ 2 = ‖y - x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply]
    rwa [hnorm] at h
  have hcoord_sq : ∀ i : ι, ‖g y i - g x i‖ ^ 2 ≤ Lhat ^ 2 * ((m : ℝ) * ‖y - x‖ ^ 2) := fun i ↦ by
    have h1 : ‖g y i - g x i‖ ^ 2 ≤ (Lhat * ∑ j : ι, ‖y j - x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg Lhat))
  have htotal_sq : ‖g y - g x‖ ^ 2 ≤ (((m : ℝ) * Lhat) * ‖y - x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : ι, ‖(g y - g x) i‖ ^ 2
          = ∑ i : ι, ‖g y i - g x i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply]
      _ ≤ ∑ _i : ι, Lhat ^ 2 * ((m : ℝ) * ‖y - x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = (m : ℝ) * (Lhat ^ 2 * ((m : ℝ) * ‖y - x‖ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((m : ℝ) * Lhat) * ‖y - x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htotal_sq

/-- `LipschitzWith` formulation of `Optimization.lipschitzWith_grad_of_blockSmooth` for a
nonnegative block Lipschitz constant `Lhat : ℝ≥0`. -/
theorem lipschitzWith_of_blockSmooth [∀ i, NormedAddCommGroup (E i)]
    {g : PiLp 2 E → PiLp 2 E} {Lhat : ℝ≥0}
    (hg : ∀ (i j : ι) (x : PiLp 2 E) (h : E j),
      ‖g (blockInsert x j (x j + h)) i - g x i‖ ≤ (Lhat : ℝ) * ‖h‖) :
    LipschitzWith (Fintype.card ι * Lhat) g := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_natCast, norm_sub_rev] using
    lipschitzWith_grad_of_blockSmooth Lhat.coe_nonneg hg y x

section BlockDeriv

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Fréchet derivative of the coordinate-slice composition `v ↦ f (blockInsert x j v)` at `u`,
represented by the `j`-th block of the gradient `g (blockInsert x j u) j`. -/
theorem hasFDerivAt_blockInsert_comp {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {x : PiLp 2 E} {j : ι} {u : E j}
    (hf : HasFDerivAt f (innerSL ℝ (g (blockInsert x j u))) (blockInsert x j u)) :
    HasFDerivAt (fun v : E j ↦ f (blockInsert x j v))
      (innerSL ℝ (g (blockInsert x j u) j)) u := by
  have hcomp : HasFDerivAt (fun v : E j ↦ f (blockInsert x j v))
      ((innerSL ℝ (g (blockInsert x j u))).comp (blockEmbedCLM E j)) u :=
    hf.comp u (hasFDerivAt_blockInsert x j u)
  have heq : (innerSL ℝ (g (blockInsert x j u))).comp (blockEmbedCLM E j) =
      innerSL ℝ (g (blockInsert x j u) j) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact inner_piLp_blockEmbedCLM (g (blockInsert x j u)) j h
  rwa [heq] at hcomp

/-- Directional derivative along the `j`-th coordinate ray `s ↦ f (x + s • blockEmbedCLM E j h)`
at `t` equals `⟪g (x + t • blockEmbedCLM E j h) j, h⟫`. -/
theorem hasDerivAt_add_smul_blockEmbedCLM {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {x : PiLp 2 E} {j : ι} {h : E j} {t : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ (g (x + t • blockEmbedCLM E j h)))
      (x + t • blockEmbedCLM E j h)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • blockEmbedCLM E j h))
      ⟪g (x + t • blockEmbedCLM E j h) j, h⟫ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • blockEmbedCLM E j h) (blockEmbedCLM E j h) t := by
    simpa using ((hasDerivAt_id' t).smul_const (blockEmbedCLM E j h)).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • blockEmbedCLM E j h))
      (innerSL ℝ (g (x + t • blockEmbedCLM E j h)) (blockEmbedCLM E j h)) t :=
    hf.comp_hasDerivAt t hline
  rwa [innerSL_apply_apply, inner_piLp_blockEmbedCLM] at hcomp

/-- **Blockwise quadratic descent lemma.** Under `HasFDerivAt f (innerSL ℝ (g y)) y` and
`Lhat`-Lipschitz continuity of the `j`-th gradient block along coordinate `j`,
`f (blockInsert x j u) ≤ f x + ⟪g x j, u - x j⟫ + Lhat / 2 * ‖u - x j‖ ^ 2`. -/
theorem blockInsert_apply_le_add_inner_add_div_norm_sq {f : PiLp 2 E → ℝ}
    {g : PiLp 2 E → PiLp 2 E} {j : ι} {Lhat : ℝ}
    (hf : ∀ y : PiLp 2 E, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ (y : PiLp 2 E) (h : E j),
      ‖g (blockInsert y j (y j + h)) j - g y j‖ ≤ Lhat * ‖h‖)
    (x : PiLp 2 E) (u : E j) :
    f (blockInsert x j u) ≤ f x + ⟪g x j, u - x j⟫ + Lhat / 2 * ‖u - x j‖ ^ 2 := by
  have hslice := apply_le_add_inner_add_div_norm_sq
    (f := fun v : E j ↦ f (blockInsert x j v))
    (g := fun v : E j ↦ g (blockInsert x j v) j)
    (L := Lhat)
    (fun v ↦ hasFDerivAt_blockInsert_comp (hf (blockInsert x j v)))
    (fun v w ↦ by
      have h1 : blockInsert (blockInsert x j w) j (blockInsert x j w j + (v - w)) =
          blockInsert x j v := by
        simp [blockInsert_same, blockInsert_blockInsert_same]
      simpa only [h1] using hg (blockInsert x j w) (v - w))
    (x j) u
  simpa only [blockInsert_self] using hslice

end BlockDeriv

end BlockSmoothness

end Optimization
