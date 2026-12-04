/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.InterferenceFunction.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating Max-Min Power and Parameter Convergence for Interference Functions

This module establishes parametric maximizer continuity on compact spaces and global convergence of
alternating max-min SINR power and parameter updates for families of strict standard interference
functions.

## Main definitions

- `PaperLib.Optimization.InterferenceFunction.effInterference`: effective interference function
  `q ↦ (k ↦ J (θStar q) q k)` induced by a parameter selector `θStar`.
- `PaperLib.Optimization.InterferenceFunction.altPowerStep`: one alternating max-min SINR power
  update returning the unique maximizer of `minSinr (J (θStar q))` on `powerBox pMax`.
- `PaperLib.Optimization.InterferenceFunction.altPowerSeq`: the alternating max-min SINR power
  iteration sequence initialized at `q₀`.

## Main results

- `PaperLib.Optimization.InterferenceFunction.continuousOn_unique_isMaxOn`: continuity of a
  unique-maximizer selector for a jointly continuous objective on `s ×ˢ K` with `K` compact.
- `PaperLib.Optimization.InterferenceFunction.effInterference_def`,
  `PaperLib.Optimization.InterferenceFunction.effInterference_apply`,
  `PaperLib.Optimization.InterferenceFunction.isStrictStandardInterference_effInterference`,
  `PaperLib.Optimization.InterferenceFunction.continuousOn_effInterference`: strict standardness
  and continuity of the effective interference function.
- `PaperLib.Optimization.InterferenceFunction.altPowerStep_mem_powerBox`,
  `PaperLib.Optimization.InterferenceFunction.altPowerStep_isMaxOn`,
  `PaperLib.Optimization.InterferenceFunction.continuousOn_altPowerStep`: feasibility, slice
  optimality, and continuity of the alternating power update map.
- `PaperLib.Optimization.InterferenceFunction.minSinr_le_minSinr_altPowerStep`,
  `PaperLib.Optimization.InterferenceFunction.minSinr_altPowerStep_eq_iff`,
  `PaperLib.Optimization.InterferenceFunction.fixedPoint_altPowerStep_iff_isMaxOn`,
  `PaperLib.Optimization.InterferenceFunction.exists_unique_fixedPoint_altPowerStep`,
  `PaperLib.Optimization.InterferenceFunction.fixedPoint_isMaxOn_joint`: monotonic SINR
  improvement, fixed-point characterization, existence and uniqueness of the fixed point, and
  joint max-min SINR optimality across all `(θ, q)`.
- `PaperLib.Optimization.InterferenceFunction.altPowerSeq_zero`,
  `PaperLib.Optimization.InterferenceFunction.altPowerSeq_succ`,
  `PaperLib.Optimization.InterferenceFunction.altPowerSeq_mem_powerBox`,
  `PaperLib.Optimization.InterferenceFunction.tendsto_altPowerSeq`: global convergence of the
  alternating power iterates, selected parameters, and worst-case SINR values.
- `PaperLib.Optimization.InterferenceFunction.exists_fin2_altPowerSeq_converges`: concrete coupled
  two-user witness exhibiting nontrivial parameter variation and global convergence.

## References

- R. D. Yates, *A framework for uplink power control in cellular radio systems*, IEEE Journal on
  Selected Areas in Communications 13(7), 1341–1347, 1995. `doi:10.1109/49.414651`
- H.-S. Jo, C. Mun, J. Moon, and J.-G. Yook, *Interference mitigation using uplink power control
  for two-tier femtocell networks*, IEEE Transactions on Wireless Communications 8(10), 4906–4910,
  2009. `doi:10.1109/twc.2009.080457`
- J. Zhang, Y. Jiang, P. Li, F. Zheng, and X. You, *Energy efficient power allocation in massive
  MIMO systems based on standard interference function*, 2016 IEEE 83rd Vehicular Technology
  Conference (VTC Spring), 1–6, 2016. `doi:10.1109/vtcspring.2016.7504223`
- U. Krause, *Positive Dynamical Systems in Discrete Time: Theory, Models, and Applications*,
  De Gruyter Studies in Mathematics 62, De Gruyter, 2015. `doi:10.1515/9783110365696`

## Tags

interference function, standard interference function, alternating optimization, power control,
max-min SINR, monotone operator
-/

public section

open Filter Set Topology

namespace PaperLib.Optimization.InterferenceFunction

/-! ### Continuity of unique maximizers over compact sets -/

section ParametricMaximizer

/-- If `X` and `Y` are topological spaces, `K ⊆ Y` is compact, `F : X → Y → ℝ` is jointly
continuous on `s ×ˢ K`, and `T : X → Y` selects the unique maximizer of `F x` on `K` for each
`x ∈ s`, then `T` is continuous on `s`. -/
theorem continuousOn_unique_isMaxOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {K : Set Y} (hK : IsCompact K)
    (F : X → Y → ℝ) (hF : ContinuousOn (Function.uncurry F) (s ×ˢ K))
    (T : X → Y)
    (hT : ∀ x ∈ s, T x ∈ K ∧ IsMaxOn (F x) K (T x) ∧ ∀ y ∈ K, IsMaxOn (F x) K y → y = T x) :
    ContinuousOn T s := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
  intro u hu
  have hus : s ∈ u := hu self_mem_nhdsWithin
  have hux₀ : Tendsto (fun x ↦ x) u (𝓝 x₀) := le_trans hu nhdsWithin_le_nhds
  have huK : ↑(u.map T) ≤ 𝓟 K := by
    rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.mem_of_superset hus (fun x hx ↦ (hT x hx).1)
  obtain ⟨y, hyK, huy⟩ := hK.ultrafilter_le_nhds (u.map T) huK
  have huy' : Tendsto T u (𝓝 y) := huy
  suffices hy_eq : y = T x₀ by rwa [hy_eq] at huy
  refine (hT x₀ hx₀).2.2 y hyK (fun z hzK ↦ ?_)
  have hg_tend : Tendsto (fun x ↦ (x, T x)) u (𝓝[s ×ˢ K] (x₀, y)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    exact ⟨hux₀.prodMk huy', Filter.mem_of_superset hus (fun x hx ↦ ⟨hx, (hT x hx).1⟩)⟩
  have hh_tend : Tendsto (fun x ↦ (x, z)) u (𝓝[s ×ˢ K] (x₀, z)) := by
    rw [tendsto_nhdsWithin_iff, nhds_prod_eq]
    exact ⟨hux₀.prodMk tendsto_const_nhds,
      Filter.mem_of_superset hus (fun x hx ↦ ⟨hx, hzK⟩)⟩
  have hFT : Tendsto (fun x ↦ F x (T x)) u (𝓝 (F x₀ y)) :=
    (hF (x₀, y) ⟨hx₀, hyK⟩).tendsto.comp hg_tend
  have hFz : Tendsto (fun x ↦ F x z) u (𝓝 (F x₀ z)) :=
    (hF (x₀, z) ⟨hx₀, hzK⟩).tendsto.comp hh_tend
  have hle : ∀ᶠ x in u, F x z ≤ F x (T x) :=
    Filter.mem_of_superset hus (fun x hx ↦ (hT x hx).2.1 hzK)
  exact le_of_tendsto_of_tendsto hFz hFT hle

end ParametricMaximizer

/-! ### Effective interference and alternating power-parameter updates -/

section AlternatingIteration

/-- Effective interference function `q ↦ (k ↦ J (θStar q) q k)` induced by a parameter
selection map `θStar : (ι → ℝ) → Θ`. -/
def effInterference {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ))
    (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) (k : ι) : ℝ :=
  J (θStar q) q k

/-- Definitional equality for `PaperLib.Optimization.InterferenceFunction.effInterference`. -/
theorem effInterference_def {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ))
    (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) (k : ι) :
    effInterference J θStar q k = J (θStar q) q k := by rfl

@[grind =]
theorem effInterference_apply {ι Θ : Type*} (J : Θ → (ι → ℝ) → (ι → ℝ))
    (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) (k : ι) :
    effInterference J θStar q k = J (θStar q) q k := by rfl

/-- When each `J θ` is a strict standard interference function and `θStar q` minimizes `J θ q k`
over all `θ` for every nonnegative `q`, `effInterference J θStar` is a strict standard
interference function. -/
theorem isStrictStandardInterference_effInterference {ι Θ : Type*}
    (J : Θ → (ι → ℝ) → (ι → ℝ)) [hJ : ∀ θ, IsStrictStandardInterference (J θ)]
    (θStar : (ι → ℝ) → Θ)
    (hmin : ∀ q : ι → ℝ, (∀ j, 0 ≤ q j) → ∀ k θ, J (θStar q) q k ≤ J θ q k) :
    IsStrictStandardInterference (effInterference J θStar) := by
  refine IsStrictStandardInterference.of_attained_iInf J (effInterference J θStar)
    (fun q hq k ↦ ?_) (fun q _ k ↦ ⟨θStar q, rfl⟩)
  have : Nonempty Θ := ⟨θStar q⟩
  have hbdd : BddBelow (Set.range (fun θ ↦ J θ q k)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact le_of_lt ((hJ θ).pos q hq k)⟩
  exact le_antisymm (le_ciInf (hmin q hq k)) (ciInf_le hbdd (θStar q))

/-- When `(θ, q) ↦ J θ q k` is jointly continuous on `Set.univ ×ˢ powerBox pMax` and `θStar` is
continuous on `powerBox pMax`, `effInterference J θStar` is continuous on `powerBox pMax`. -/
theorem continuousOn_effInterference {ι Θ : Type*} [TopologicalSpace Θ]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) {pMax : ι → ℝ}
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (hθ : ContinuousOn θStar (powerBox pMax)) :
    ContinuousOn (effInterference J θStar) (powerBox pMax) := by
  refine continuousOn_pi.mpr (fun k ↦ ?_)
  have hcomp : ContinuousOn (fun q : ι → ℝ ↦ (θStar q, q)) (powerBox pMax) :=
    hθ.prodMk continuousOn_id
  exact (hJcont k).comp hcomp (fun q hq ↦ ⟨Set.mem_univ (θStar q), hq⟩)

private theorem continuousOn_slice {ι Θ : Type*} [TopologicalSpace Θ]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) {pMax : ι → ℝ}
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θ : Θ) : ContinuousOn (J θ) (powerBox pMax) := by
  refine continuousOn_pi.mpr (fun k ↦ ?_)
  have hcomp : ContinuousOn (fun q : ι → ℝ ↦ (θ, q)) (powerBox pMax) :=
    continuousOn_const.prodMk continuousOn_id
  exact (hJcont k).comp hcomp (fun q hq ↦ ⟨Set.mem_univ θ, hq⟩)

private theorem minSinr_effInterference_eq {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) :
    minSinr (effInterference J θStar) q = minSinr (J (θStar q)) q := by
  simp only [minSinr_def, sinr_apply, effInterference_apply]

private theorem continuousOn_minSinr_effInterference {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (hθ : ContinuousOn θStar (powerBox pMax)) :
    ContinuousOn (minSinr (effInterference J θStar)) (powerBox pMax) := by
  have heq : minSinr (effInterference J θStar) =
      fun q : ι → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ q k / effInterference J θStar q k) := by
    ext q
    simp only [minSinr_def, sinr_apply]
  rw [heq]
  refine ContinuousOn.finset_inf'_apply Finset.univ_nonempty (fun k _ ↦ ?_)
  have hnum : ContinuousOn (fun q : ι → ℝ ↦ q k) (powerBox pMax) :=
    (continuous_apply k).continuousOn
  have hden : ContinuousOn (fun q : ι → ℝ ↦ effInterference J θStar q k) (powerBox pMax) :=
    (continuous_apply k).comp_continuousOn (continuousOn_effInterference J hJcont θStar hθ)
  refine hnum.div hden (fun q hq ↦ ?_)
  rw [effInterference_apply]
  exact ((hJ (θStar q)).pos q (nonneg_of_mem_powerBox hq) k).ne'

/-- One alternating max-min power update: given `q`, select `θStar q` and return the unique
maximizer of `minSinr (J (θStar q))` on `powerBox pMax`. -/
noncomputable def altPowerStep {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) (θStar : (ι → ℝ) → Θ) (pMax : ι → ℝ)
    (q : ι → ℝ) : ι → ℝ := by
  classical
  exact if h : ∃ qStar ∈ powerBox pMax, IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) qStar
    then Classical.choose h
    else pMax

private theorem exists_isMaxOn_slice {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θ : Θ) :
    ∃ qStar ∈ powerBox pMax, IsMaxOn (minSinr (J θ)) (powerBox pMax) qStar :=
  exists_isMaxOn_minSinr (J θ) (fun k ↦ le_of_lt (hpMax k)) (continuousOn_slice J hJcont θ)

/-- The alternating power update `altPowerStep J θStar pMax q` lies in `powerBox pMax`. -/
theorem altPowerStep_mem_powerBox {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) :
    altPowerStep J θStar pMax q ∈ powerBox pMax := by
  have hex := exists_isMaxOn_slice J hpMax hJcont (θStar q)
  rw [altPowerStep, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- The alternating power update `altPowerStep J θStar pMax q` maximizes `minSinr (J (θStar q))`
over `powerBox pMax`. -/
theorem altPowerStep_isMaxOn {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (q : ι → ℝ) :
    IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) (altPowerStep J θStar pMax q) := by
  have hex := exists_isMaxOn_slice J hpMax hJcont (θStar q)
  rw [altPowerStep, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

private theorem eq_altPowerStep_of_isMaxOn {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) {q qStar : ι → ℝ}
    (hqStar : qStar ∈ powerBox pMax)
    (hmax : IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) qStar) :
    qStar = altPowerStep J θStar pMax q :=
  unique_isMaxOn_minSinr hpMax hqStar (altPowerStep_mem_powerBox J hpMax hJcont θStar q)
    hmax (altPowerStep_isMaxOn J hpMax hJcont θStar q)

/-- The alternating power update map `q ↦ altPowerStep J θStar pMax q` is continuous on
`powerBox pMax`. -/
theorem continuousOn_altPowerStep {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (hθ : ContinuousOn θStar (powerBox pMax)) :
    ContinuousOn (altPowerStep J θStar pMax) (powerBox pMax) := by
  let F : (ι → ℝ) → (ι → ℝ) → ℝ := fun q q' ↦ minSinr (J (θStar q)) q'
  have hF : ContinuousOn (Function.uncurry F) (powerBox pMax ×ˢ powerBox pMax) := by
    have hFunEq : Function.uncurry F =
        fun p : (ι → ℝ) × (ι → ℝ) ↦
          Finset.univ.inf' Finset.univ_nonempty (fun k ↦ p.2 k / J (θStar p.1) p.2 k) := by
      ext p
      simp only [Function.uncurry, F, minSinr_def, sinr_apply]
    rw [hFunEq]
    refine ContinuousOn.finset_inf'_apply Finset.univ_nonempty (fun k _ ↦ ?_)
    have hnum : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 k)
        (powerBox pMax ×ˢ powerBox pMax) :=
      ((continuous_apply k).comp continuous_snd).continuousOn
    have hfst : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ θStar p.1)
        (powerBox pMax ×ˢ powerBox pMax) :=
      hθ.comp continuousOn_fst (fun p hp ↦ hp.1)
    have hmap : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ (θStar p.1, p.2))
        (powerBox pMax ×ˢ powerBox pMax) :=
      hfst.prodMk continuousOn_snd
    have hden : ContinuousOn (fun p : (ι → ℝ) × (ι → ℝ) ↦ J (θStar p.1) p.2 k)
        (powerBox pMax ×ˢ powerBox pMax) :=
      (hJcont k).comp hmap (fun p hp ↦ ⟨Set.mem_univ _, hp.2⟩)
    refine hnum.div hden (fun p hp ↦ ?_)
    exact ((hJ (θStar p.1)).pos p.2 (nonneg_of_mem_powerBox hp.2) k).ne'
  refine continuousOn_unique_isMaxOn (isCompact_powerBox pMax)
    F hF (altPowerStep J θStar pMax)
    (fun q _ ↦ ⟨altPowerStep_mem_powerBox J hpMax hJcont θStar q,
      altPowerStep_isMaxOn J hpMax hJcont θStar q,
      fun y hy hmax ↦ eq_altPowerStep_of_isMaxOn J hpMax hJcont θStar hy hmax⟩)

private theorem minSinr_le_of_interf_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {I₁ I₂ : (ι → ℝ) → (ι → ℝ)} {q : ι → ℝ}
    (hq : ∀ k, 0 ≤ q k) (hI₁ : ∀ k, 0 < I₁ q k) (_hI₂ : ∀ k, 0 < I₂ q k)
    (hle : ∀ k, I₁ q k ≤ I₂ q k) :
    minSinr I₂ q ≤ minSinr I₁ q := by
  rw [le_minSinr_iff]
  intro k
  calc
    minSinr I₂ q ≤ sinr I₂ q k := minSinr_le I₂ q k
    _ = q k / I₂ q k := sinr_apply I₂ q k
    _ ≤ q k / I₁ q k := div_le_div_of_nonneg_left (hq k) (hI₁ k) (hle k)
    _ = sinr I₁ q k := (sinr_apply I₁ q k).symm

/-- Each alternating step weakly increases the effective worst-case SINR on `powerBox pMax`. -/
theorem minSinr_le_minSinr_altPowerStep {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ)
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k)
    {q : ι → ℝ} (hq : q ∈ powerBox pMax) :
    minSinr (effInterference J θStar) q ≤
      minSinr (effInterference J θStar) (altPowerStep J θStar pMax q) := by
  set q' := altPowerStep J θStar pMax q
  have hq' : q' ∈ powerBox pMax := altPowerStep_mem_powerBox J hpMax hJcont θStar q
  have hstep1 : minSinr (J (θStar q)) q ≤ minSinr (J (θStar q)) q' :=
    altPowerStep_isMaxOn J hpMax hJcont θStar q hq
  have hstep2 : minSinr (J (θStar q)) q' ≤ minSinr (J (θStar q')) q' :=
    minSinr_le_of_interf_le (nonneg_of_mem_powerBox hq')
      (fun k ↦ (hJ (θStar q')).pos q' (nonneg_of_mem_powerBox hq') k)
      (fun k ↦ (hJ (θStar q)).pos q' (nonneg_of_mem_powerBox hq') k)
      (fun k ↦ hmin q' hq' k (θStar q))
  rw [minSinr_effInterference_eq, minSinr_effInterference_eq]
  exact le_trans hstep1 hstep2

/-- For `q ∈ powerBox pMax`, the effective worst-case SINR remains unchanged after an alternating
step if and only if `q` is a fixed point of `altPowerStep J θStar pMax`. -/
theorem minSinr_altPowerStep_eq_iff {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ)
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k)
    {q : ι → ℝ} (hq : q ∈ powerBox pMax) :
    minSinr (effInterference J θStar) (altPowerStep J θStar pMax q) =
      minSinr (effInterference J θStar) q ↔ altPowerStep J θStar pMax q = q := by
  refine ⟨fun heq ↦ ?_, fun hfix ↦ by rw [hfix]⟩
  set q' := altPowerStep J θStar pMax q
  have hq' : q' ∈ powerBox pMax := altPowerStep_mem_powerBox J hpMax hJcont θStar q
  have hstep1 : minSinr (J (θStar q)) q ≤ minSinr (J (θStar q)) q' :=
    altPowerStep_isMaxOn J hpMax hJcont θStar q hq
  have hstep2 : minSinr (J (θStar q)) q' ≤ minSinr (J (θStar q')) q' :=
    minSinr_le_of_interf_le (nonneg_of_mem_powerBox hq')
      (fun k ↦ (hJ (θStar q')).pos q' (nonneg_of_mem_powerBox hq') k)
      (fun k ↦ (hJ (θStar q)).pos q' (nonneg_of_mem_powerBox hq') k)
      (fun k ↦ hmin q' hq' k (θStar q))
  rw [minSinr_effInterference_eq, minSinr_effInterference_eq] at heq
  have hq_val : minSinr (J (θStar q)) q = minSinr (J (θStar q)) q' :=
    le_antisymm hstep1 (le_trans hstep2 heq.le)
  have hq_max : IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) q := by
    intro p hp
    rw [hq_val]
    exact altPowerStep_isMaxOn J hpMax hJcont θStar q hp
  exact (eq_altPowerStep_of_isMaxOn J hpMax hJcont θStar hq hq_max).symm

/-- A vector `q ∈ powerBox pMax` is a fixed point of `altPowerStep J θStar pMax` if and only if it
maximizes `minSinr (effInterference J θStar)` on `powerBox pMax`. -/
theorem fixedPoint_altPowerStep_iff_isMaxOn {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ)
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k)
    {q : ι → ℝ} (hq : q ∈ powerBox pMax) :
    altPowerStep J θStar pMax q = q ↔
      IsMaxOn (minSinr (effInterference J θStar)) (powerBox pMax) q := by
  refine ⟨fun hfix ↦ ?_, fun hmax ↦ ?_⟩
  · have hq_max_slice : IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) q := by
      have h := altPowerStep_isMaxOn J hpMax hJcont θStar q
      rwa [hfix] at h
    set tStar : ℝ := minSinr (J (θStar q)) q
    obtain ⟨ht_pos, hbal, ⟨k₀, hk₀⟩⟩ :=
      (isMaxOn_minSinr_iff_balanced hpMax hq).mp ⟨hq_max_slice, rfl⟩
    have hq_pos : ∀ k, 0 < q k := (pos_of_isMaxOn_minSinr hpMax hq hq_max_slice).2
    intro p hp
    change minSinr (effInterference J θStar) p ≤ minSinr (effInterference J θStar) q
    rw [minSinr_effInterference_eq, minSinr_effInterference_eq]
    by_contra hle
    have hlt : tStar < minSinr (J (θStar p)) p := lt_of_not_ge hle
    rw [lt_minSinr_iff] at hlt
    have hlt' : ∀ k, tStar < p k / J (θStar p) p k := by
      intro k
      simpa only [sinr_apply] using hlt k
    have hp_pos : ∀ k, 0 < p k := by
      intro k
      have hIp : 0 < J (θStar p) p k := (hJ (θStar p)).pos p (nonneg_of_mem_powerBox hp) k
      have hmul : tStar * J (θStar p) p k < p k := (lt_div_iff₀ hIp).mp (hlt' k)
      exact lt_trans (mul_pos ht_pos hIp) hmul
    obtain ⟨k₁, _, hk₁_min⟩ :=
      Finset.exists_min_image Finset.univ (fun k ↦ p k / q k) Finset.univ_nonempty
    set β : ℝ := p k₁ / q k₁
    have hβ_pos : 0 < β := div_pos (hp_pos k₁) (hq_pos k₁)
    have hβ_le_mul : ∀ k, β * q k ≤ p k :=
      fun k ↦ (le_div_iff₀ (hq_pos k)).mp (hk₁_min k (Finset.mem_univ k))
    have hβ_eq : β * q k₁ = p k₁ := div_mul_cancel₀ (p k₁) (hq_pos k₁).ne'
    have hβ_le_one : β ≤ 1 := by
      have hk₀_le : β ≤ p k₀ / q k₀ := hk₁_min k₀ (Finset.mem_univ k₀)
      rw [hk₀] at hk₀_le
      exact le_trans hk₀_le ((div_le_one (hpMax k₀)).mpr (mem_powerBox_iff.mp hp k₀).2)
    have hmin_k₁ : J (θStar q) q k₁ ≤ J (θStar p) q k₁ := hmin q hq k₁ (θStar p)
    have hsc : β * J (θStar p) q k₁ ≤ J (θStar p) (β • q) k₁ :=
      IsStandardInterference.le_smul_of_pos_of_le_one
        (nonneg_of_mem_powerBox hq) hβ_pos hβ_le_one k₁
    have hmono : J (θStar p) (β • q) k₁ ≤ J (θStar p) p k₁ :=
      IsStandardInterference.mono (β • q) p
        (fun j ↦ mul_nonneg (le_of_lt hβ_pos) (nonneg_of_mem_powerBox hq j)) hβ_le_mul k₁
    have hIp₁ : 0 < J (θStar p) p k₁ := (hJ (θStar p)).pos p (nonneg_of_mem_powerBox hp) k₁
    have hlt_k₁ : tStar * J (θStar p) p k₁ < p k₁ := (lt_div_iff₀ hIp₁).mp (hlt' k₁)
    have hchain : p k₁ ≤ tStar * J (θStar p) p k₁ := by
      calc
        p k₁ = β * q k₁ := hβ_eq.symm
        _ = β * (tStar * J (θStar q) q k₁) := by rw [hbal k₁]
        _ = tStar * (β * J (θStar q) q k₁) := by ring
        _ ≤ tStar * (β * J (θStar p) q k₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_k₁ (le_of_lt hβ_pos))
            (le_of_lt ht_pos)
        _ ≤ tStar * J (θStar p) (β • q) k₁ := mul_le_mul_of_nonneg_left hsc (le_of_lt ht_pos)
        _ ≤ tStar * J (θStar p) p k₁ := mul_le_mul_of_nonneg_left hmono (le_of_lt ht_pos)
    exact lt_irrefl (p k₁) (lt_of_le_of_lt hchain hlt_k₁)
  · rw [← minSinr_altPowerStep_eq_iff J hpMax hJcont θStar hmin hq]
    exact le_antisymm (hmax (altPowerStep_mem_powerBox J hpMax hJcont θStar q))
      (minSinr_le_minSinr_altPowerStep J hpMax hJcont θStar hmin hq)

/-- There exists a unique fixed point `qStar ∈ powerBox pMax` of `altPowerStep J θStar pMax`. -/
theorem exists_unique_fixedPoint_altPowerStep {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (hθ : ContinuousOn θStar (powerBox pMax))
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k) :
    ∃! qStar, qStar ∈ powerBox pMax ∧ altPowerStep J θStar pMax qStar = qStar := by
  obtain ⟨qStar, hqStar, hmaxStar⟩ := (isCompact_powerBox pMax).exists_isMaxOn
    (nonempty_powerBox (fun k ↦ le_of_lt (hpMax k)))
    (continuousOn_minSinr_effInterference J hJcont θStar hθ)
  have hfixStar : altPowerStep J θStar pMax qStar = qStar :=
    (fixedPoint_altPowerStep_iff_isMaxOn J hpMax hJcont θStar hmin hqStar).mpr hmaxStar
  refine ⟨qStar, ⟨hqStar, hfixStar⟩, fun q ⟨hq, hfix⟩ ↦ ?_⟩
  have hmax : IsMaxOn (minSinr (effInterference J θStar)) (powerBox pMax) q :=
    (fixedPoint_altPowerStep_iff_isMaxOn J hpMax hJcont θStar hmin hq).mp hfix
  set tStar : ℝ := minSinr (effInterference J θStar) q
  have htStar_eq : minSinr (J (θStar qStar)) qStar = tStar := by
    rw [← minSinr_effInterference_eq]
    exact le_antisymm (hmax hqStar) (hmaxStar hq)
  have ht_eq : minSinr (J (θStar q)) q = tStar := (minSinr_effInterference_eq J θStar q).symm
  have hq_max_slice : IsMaxOn (minSinr (J (θStar q))) (powerBox pMax) q := by
    have h := altPowerStep_isMaxOn J hpMax hJcont θStar q
    rwa [hfix] at h
  have hqStar_max_slice : IsMaxOn (minSinr (J (θStar qStar))) (powerBox pMax) qStar := by
    have h := altPowerStep_isMaxOn J hpMax hJcont θStar qStar
    rwa [hfixStar] at h
  obtain ⟨ht_pos, hbal, ⟨k₁, hk₁⟩⟩ :=
    (isMaxOn_minSinr_iff_balanced hpMax hq).mp ⟨hq_max_slice, ht_eq⟩
  obtain ⟨_, hbalStar, _⟩ :=
    (isMaxOn_minSinr_iff_balanced hpMax hqStar).mp ⟨hqStar_max_slice, htStar_eq⟩
  have hq_pos : ∀ k, 0 < q k := (pos_of_isMaxOn_minSinr hpMax hq hq_max_slice).2
  have hqStar_pos : ∀ k, 0 < qStar k := (pos_of_isMaxOn_minSinr hpMax hqStar hqStar_max_slice).2
  by_contra hne
  obtain ⟨kStar, _, hkStar_min⟩ :=
    Finset.exists_min_image Finset.univ (fun k ↦ qStar k / q k) Finset.univ_nonempty
  set β : ℝ := qStar kStar / q kStar
  have hβ_pos : 0 < β := div_pos (hqStar_pos kStar) (hq_pos kStar)
  have hβ_le_mul : ∀ k, β * q k ≤ qStar k :=
    fun k ↦ (le_div_iff₀ (hq_pos k)).mp (hkStar_min k (Finset.mem_univ k))
  have hβ_eq : β * q kStar = qStar kStar := div_mul_cancel₀ (qStar kStar) (hq_pos kStar).ne'
  have hβ_le_one : β ≤ 1 := by
    have hk₁_le : β ≤ qStar k₁ / q k₁ := hkStar_min k₁ (Finset.mem_univ k₁)
    rw [hk₁] at hk₁_le
    exact le_trans hk₁_le ((div_le_one (hpMax k₁)).mpr (mem_powerBox_iff.mp hqStar k₁).2)
  rcases eq_or_lt_of_le hβ_le_one with hβ_one | hβ_lt_one
  · have hle_all : ∀ k, q k ≤ qStar k := by
      intro k
      have h := hβ_le_mul k
      rwa [hβ_one, one_mul] at h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hj_lt : q j < qStar j := lt_of_le_of_ne (hle_all j) hj
    have hmin_k₁ : J (θStar q) q k₁ ≤ J (θStar qStar) q k₁ := hmin q hq k₁ (θStar qStar)
    have hsmono : J (θStar qStar) q k₁ < J (θStar qStar) qStar k₁ :=
      (hJ (θStar qStar)).strictMono q qStar (nonneg_of_mem_powerBox hq) hle_all j hj_lt k₁
    have hlt_k₁ : q k₁ < qStar k₁ := by
      rw [hbal k₁, hbalStar k₁]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hmin_k₁ hsmono) ht_pos
    have hle_k₁ : qStar k₁ ≤ q k₁ := hk₁ ▸ (mem_powerBox_iff.mp hqStar k₁).2
    exact lt_irrefl (q k₁) (lt_of_lt_of_le hlt_k₁ hle_k₁)
  · have hmin_kStar : J (θStar q) q kStar ≤ J (θStar qStar) q kStar :=
      hmin q hq kStar (θStar qStar)
    have hsc : β * J (θStar qStar) q kStar < J (θStar qStar) (β • q) kStar :=
      IsStandardInterference.lt_smul_of_pos_of_lt_one
        (nonneg_of_mem_powerBox hq) hβ_pos hβ_lt_one kStar
    have hmono : J (θStar qStar) (β • q) kStar ≤ J (θStar qStar) qStar kStar :=
      IsStandardInterference.mono (β • q) qStar
        (fun j ↦ mul_nonneg (le_of_lt hβ_pos) (nonneg_of_mem_powerBox hq j)) hβ_le_mul kStar
    have hlt_kStar : qStar kStar < qStar kStar := by
      calc
        qStar kStar = β * q kStar := hβ_eq.symm
        _ = β * (tStar * J (θStar q) q kStar) := by rw [hbal kStar]
        _ = tStar * (β * J (θStar q) q kStar) := by ring
        _ ≤ tStar * (β * J (θStar qStar) q kStar) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_kStar (le_of_lt hβ_pos))
            (le_of_lt ht_pos)
        _ < tStar * J (θStar qStar) (β • q) kStar := mul_lt_mul_of_pos_left hsc ht_pos
        _ ≤ tStar * J (θStar qStar) qStar kStar := mul_le_mul_of_nonneg_left hmono (le_of_lt ht_pos)
        _ = qStar kStar := (hbalStar kStar).symm
    exact lt_irrefl (qStar kStar) hlt_kStar

/-- Any fixed point `qStar ∈ powerBox pMax` of `altPowerStep J θStar pMax` achieves the joint
max-min SINR optimum across all parameters `θ : Θ` and all feasible powers `q ∈ powerBox pMax`. -/
theorem fixedPoint_isMaxOn_joint {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [hJ : ∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ)
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k)
    {qStar : ι → ℝ} (hqStar : qStar ∈ powerBox pMax)
    (hfix : altPowerStep J θStar pMax qStar = qStar)
    (θ : Θ) {q : ι → ℝ} (hq : q ∈ powerBox pMax) :
    minSinr (J θ) q ≤ minSinr (J (θStar qStar)) qStar := by
  have hstep1 : minSinr (J θ) q ≤ minSinr (effInterference J θStar) q :=
    minSinr_le_of_interf_le (nonneg_of_mem_powerBox hq)
      (fun k ↦ (hJ (θStar q)).pos q (nonneg_of_mem_powerBox hq) k)
      (fun k ↦ (hJ θ).pos q (nonneg_of_mem_powerBox hq) k)
      (fun k ↦ hmin q hq k θ)
  have hmax : IsMaxOn (minSinr (effInterference J θStar)) (powerBox pMax) qStar :=
    (fixedPoint_altPowerStep_iff_isMaxOn J hpMax hJcont θStar hmin hqStar).mp hfix
  rw [← minSinr_effInterference_eq]
  exact le_trans hstep1 (hmax hq)

end AlternatingIteration

/-! ### Global convergence of the alternating power-parameter sequence -/

section GlobalConvergence

/-- Alternating max-min SINR power iteration sequence initialized at `q₀`. -/
noncomputable def altPowerSeq {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) (θStar : (ι → ℝ) → Θ) (pMax : ι → ℝ)
    (q₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => q₀
  | n + 1 => altPowerStep J θStar pMax (altPowerSeq J θStar pMax q₀ n)

@[simp]
theorem altPowerSeq_zero {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) (θStar : (ι → ℝ) → Θ) (pMax : ι → ℝ)
    (q₀ : ι → ℝ) :
    altPowerSeq J θStar pMax q₀ 0 = q₀ := by rfl

@[simp]
theorem altPowerSeq_succ {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    (J : Θ → (ι → ℝ) → (ι → ℝ)) (θStar : (ι → ℝ) → Θ) (pMax : ι → ℝ)
    (q₀ : ι → ℝ) (n : ℕ) :
    altPowerSeq J θStar pMax q₀ (n + 1) =
      altPowerStep J θStar pMax (altPowerSeq J θStar pMax q₀ n) := by rfl

/-- Every iterate `altPowerSeq J θStar pMax q₀ n` remains inside `powerBox pMax` when
`q₀ ∈ powerBox pMax`. -/
theorem altPowerSeq_mem_powerBox {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) {q₀ : ι → ℝ} (hq₀ : q₀ ∈ powerBox pMax) (n : ℕ) :
    altPowerSeq J θStar pMax q₀ n ∈ powerBox pMax := by
  induction n with
  | zero => exact hq₀
  | succ n _ => exact altPowerStep_mem_powerBox J hpMax hJcont θStar _

/-- Global convergence of the alternating max-min SINR power-parameter iteration: for any
initial vector `q₀ ∈ powerBox pMax`, `altPowerSeq J θStar pMax q₀ n` converges to the unique
fixed point `qStar`, `θStar (altPowerSeq J θStar pMax q₀ n)` converges to `θStar qStar`, and the
worst-case SINR converges to `minSinr (effInterference J θStar) qStar`. -/
theorem tendsto_altPowerSeq {ι Θ : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Θ] (J : Θ → (ι → ℝ) → (ι → ℝ))
    [∀ θ, IsStrictStandardInterference (J θ)] {pMax : ι → ℝ}
    (hpMax : ∀ k, 0 < pMax k)
    (hJcont : ∀ k, ContinuousOn (fun p : Θ × (ι → ℝ) ↦ J p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax))
    (θStar : (ι → ℝ) → Θ) (hθ : ContinuousOn θStar (powerBox pMax))
    (hmin : ∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k)
    {qStar : ι → ℝ} (hqStar : qStar ∈ powerBox pMax)
    (hfix : altPowerStep J θStar pMax qStar = qStar)
    {q₀ : ι → ℝ} (hq₀ : q₀ ∈ powerBox pMax) :
    Filter.Tendsto (altPowerSeq J θStar pMax q₀) Filter.atTop (nhds qStar) ∧
      Filter.Tendsto (fun n ↦ θStar (altPowerSeq J θStar pMax q₀ n))
        Filter.atTop (nhds (θStar qStar)) ∧
      Filter.Tendsto (fun n ↦ minSinr (effInterference J θStar) (altPowerSeq J θStar pMax q₀ n))
        Filter.atTop (nhds (minSinr (effInterference J θStar) qStar)) := by
  set qSeq : ℕ → ι → ℝ := altPowerSeq J θStar pMax q₀
  have hqSeq_mem : ∀ n, qSeq n ∈ powerBox pMax :=
    altPowerSeq_mem_powerBox J hpMax hJcont θStar hq₀
  set s : ℕ → ℝ := fun n ↦ minSinr (effInterference J θStar) (qSeq n)
  have hs_mono : Monotone s := by
    refine monotone_nat_of_le_succ (fun n ↦ ?_)
    exact minSinr_le_minSinr_altPowerStep J hpMax hJcont θStar hmin (hqSeq_mem n)
  have hmaxStar : IsMaxOn (minSinr (effInterference J θStar)) (powerBox pMax) qStar :=
    (fixedPoint_altPowerStep_iff_isMaxOn J hpMax hJcont θStar hmin hqStar).mp hfix
  have hs_bdd : BddAbove (Set.range s) :=
    ⟨minSinr (effInterference J θStar) qStar, by
      rintro _ ⟨n, rfl⟩
      exact hmaxStar (hqSeq_mem n)⟩
  set L : ℝ := ⨆ n, s n
  have hs_tend : Tendsto s atTop (𝓝 L) := tendsto_atTop_ciSup hs_mono hs_bdd
  have hcont_sinr : ContinuousOn (minSinr (effInterference J θStar)) (powerBox pMax) :=
    continuousOn_minSinr_effInterference J hJcont θStar hθ
  have hcont_step : ContinuousOn (altPowerStep J θStar pMax) (powerBox pMax) :=
    continuousOn_altPowerStep J hpMax hJcont θStar hθ
  have hq_tend : Tendsto qSeq atTop (𝓝 qStar) := by
    rw [tendsto_iff_ultrafilter]
    intro u hu
    have huK : ↑(u.map qSeq) ≤ 𝓟 (powerBox pMax) := by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      exact Filter.univ_mem' hqSeq_mem
    obtain ⟨qLim, hqLim_mem, hqu⟩ :=
      (isCompact_powerBox pMax).ultrafilter_le_nhds (u.map qSeq) huK
    suffices hlim_eq : qLim = qStar by rwa [hlim_eq] at hqu
    have hqu_within : Tendsto qSeq u (𝓝[powerBox pMax] qLim) :=
      tendsto_nhdsWithin_iff.mpr ⟨hqu, Filter.univ_mem' hqSeq_mem⟩
    have hs_u : Tendsto s u (𝓝 (minSinr (effInterference J θStar) qLim)) :=
      (hcont_sinr qLim hqLim_mem).tendsto.comp hqu_within
    have hs_uL : Tendsto s u (𝓝 L) := hs_tend.mono_left hu
    have hL₁ : minSinr (effInterference J θStar) qLim = L := tendsto_nhds_unique hs_u hs_uL
    have hq_succ_u : Tendsto (fun n ↦ qSeq (n + 1)) u (𝓝 (altPowerStep J θStar pMax qLim)) :=
      (hcont_step qLim hqLim_mem).tendsto.comp hqu_within
    have hstep_mem : altPowerStep J θStar pMax qLim ∈ powerBox pMax :=
      altPowerStep_mem_powerBox J hpMax hJcont θStar qLim
    have hq_succ_within :
        Tendsto (fun n ↦ qSeq (n + 1)) u (𝓝[powerBox pMax] (altPowerStep J θStar pMax qLim)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq_succ_u, Filter.univ_mem' (fun n ↦ hqSeq_mem (n + 1))⟩
    have hs_succ_u :
        Tendsto (fun n ↦ s (n + 1)) u
          (𝓝 (minSinr (effInterference J θStar) (altPowerStep J θStar pMax qLim))) :=
      (hcont_sinr _ hstep_mem).tendsto.comp hq_succ_within
    have hs_succ_atTop : Tendsto (fun n ↦ s (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hs_tend
    have hs_succ_uL : Tendsto (fun n ↦ s (n + 1)) u (𝓝 L) := hs_succ_atTop.mono_left hu
    have hL₂ : minSinr (effInterference J θStar) (altPowerStep J θStar pMax qLim) = L :=
      tendsto_nhds_unique hs_succ_u hs_succ_uL
    have hfixLim : altPowerStep J θStar pMax qLim = qLim :=
      (minSinr_altPowerStep_eq_iff J hpMax hJcont θStar hmin hqLim_mem).mp (hL₂.trans hL₁.symm)
    obtain ⟨_, _, huniq⟩ := exists_unique_fixedPoint_altPowerStep J hpMax hJcont θStar hθ hmin
    have h1 := huniq qLim ⟨hqLim_mem, hfixLim⟩
    have h2 := huniq qStar ⟨hqStar, hfix⟩
    exact h1.trans h2.symm
  have hq_within : Tendsto qSeq atTop (𝓝[powerBox pMax] qStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_tend, Filter.univ_mem' hqSeq_mem⟩
  refine ⟨hq_tend, (hθ qStar hqStar).tendsto.comp hq_within,
    (hcont_sinr qStar hqStar).tendsto.comp hq_within⟩

end GlobalConvergence

/-! ### Concrete `Fin 2` alternating convergence witness -/

section Witnesses

private noncomputable def fin2Ratio (q : Fin 2 → ℝ) : ℝ :=
  max 0 (q 0) / (1 + max 0 (q 0))

private theorem fin2Ratio_nonneg (q : Fin 2 → ℝ) : 0 ≤ fin2Ratio q := by
  have h0 : 0 ≤ max 0 (q 0) := le_max_left 0 (q 0)
  exact div_nonneg h0 (by linarith)

private theorem fin2Ratio_le_one (q : Fin 2 → ℝ) : fin2Ratio q ≤ 1 :=
  (div_le_one (by linarith [le_max_left (0 : ℝ) (q 0)])).mpr (by linarith)

private theorem continuous_fin2Ratio : Continuous fin2Ratio :=
  (continuous_const.max (continuous_apply 0)).div
    (continuous_const.add (continuous_const.max (continuous_apply 0)))
    (fun q ↦ by linarith [le_max_left (0 : ℝ) (q 0)])

private theorem fin2Ratio_sub_nonneg_of_le {q q' : Fin 2 → ℝ}
    (hq0 : 0 ≤ q 0) (hqq0 : q 0 ≤ q' 0) :
    0 ≤ fin2Ratio q' - fin2Ratio q ∧ fin2Ratio q' - fin2Ratio q ≤ q' 0 - q 0 := by
  have hq'0 : 0 ≤ q' 0 := le_trans hq0 hqq0
  have heq : fin2Ratio q' - fin2Ratio q = (q' 0 - q 0) / ((1 + q' 0) * (1 + q 0)) := by
    simp only [fin2Ratio, max_eq_right hq0, max_eq_right hq'0]
    field_simp
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  exact div_le_self (by linarith) (by nlinarith)

private theorem fin2Ratio_smul_sub_of_gt_one {q : Fin 2 → ℝ}
    (hq0 : 0 ≤ q 0) {α : ℝ} (hα : 1 < α) :
    0 ≤ fin2Ratio (α • q) - fin2Ratio q ∧ fin2Ratio (α • q) - fin2Ratio q ≤ α - 1 := by
  have hαq0 : 0 ≤ α * q 0 := mul_nonneg (by linarith) hq0
  have heq :
      fin2Ratio (α • q) - fin2Ratio q = ((α - 1) * q 0) / ((1 + α * q 0) * (1 + q 0)) := by
    simp only [fin2Ratio, Pi.smul_apply, smul_eq_mul, max_eq_right hq0, max_eq_right hαq0]
    field_simp
    ring
  rw [heq]
  refine ⟨by positivity, ?_⟩
  have hquot : q 0 / ((1 + α * q 0) * (1 + q 0)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (q 0)]
  calc
    ((α - 1) * q 0) / ((1 + α * q 0) * (1 + q 0))
      = (α - 1) * (q 0 / ((1 + α * q 0) * (1 + q 0))) := by ring
    _ ≤ (α - 1) * 1 := mul_le_mul_of_nonneg_left hquot (by linarith)
    _ = α - 1 := mul_one (α - 1)

private noncomputable def fin2ParamInterf (θ : Set.Icc (0 : ℝ) 1) (q : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => 4 + (θ.1 - fin2Ratio q) ^ 2 + 4 * q 0 + 3 * q 1
  | 1 => 4 + (θ.1 - fin2Ratio q) ^ 2 + 3 * q 0 + 4 * q 1

private theorem isStrictStandardInterference_fin2ParamInterf (θ : Set.Icc (0 : ℝ) 1) :
    IsStrictStandardInterference (fin2ParamInterf θ) where
  pos q hq k := by
    fin_cases k <;> simp only [fin2ParamInterf] <;>
      linarith [hq 0, hq 1, sq_nonneg (θ.1 - fin2Ratio q)]
  strictMono q q' hq hqq' j hj k := by
    obtain ⟨hd0, hd1⟩ := fin2Ratio_sub_nonneg_of_le (hq 0) (hqq' 0)
    have hsq_ge : -2 * (q' 0 - q 0) ≤ (θ.1 - fin2Ratio q') ^ 2 - (θ.1 - fin2Ratio q) ^ 2 := by
      have hid : (θ.1 - fin2Ratio q') ^ 2 - (θ.1 - fin2Ratio q) ^ 2 =
          -(fin2Ratio q' - fin2Ratio q) * (2 * θ.1 - fin2Ratio q - fin2Ratio q') := by ring
      have hbd : (fin2Ratio q' - fin2Ratio q) * (2 * θ.1 - fin2Ratio q - fin2Ratio q') ≤
          2 * (q' 0 - q 0) := by
        calc
          (fin2Ratio q' - fin2Ratio q) * (2 * θ.1 - fin2Ratio q - fin2Ratio q')
            ≤ (fin2Ratio q' - fin2Ratio q) * 2 :=
              mul_le_mul_of_nonneg_left
                (by linarith [θ.2.2, fin2Ratio_nonneg q, fin2Ratio_nonneg q']) hd0
          _ = 2 * (fin2Ratio q' - fin2Ratio q) := by ring
          _ ≤ 2 * (q' 0 - q 0) := by linarith [hd1]
      linarith [hid, hbd]
    have hlt : q 0 < q' 0 ∨ q 1 < q' 1 := by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    fin_cases k <;> simp only [fin2ParamInterf]
    · rcases hlt with h0lt | h1lt
      · linarith [hsq_ge, hqq' 1, h0lt]
      · linarith [hsq_ge, hqq' 0, h1lt]
    · rcases hlt with h0lt | h1lt
      · linarith [hsq_ge, hqq' 1, h0lt]
      · linarith [hsq_ge, hqq' 0, h1lt]
  strictScalable q hq α hα k := by
    obtain ⟨hd0, hd1⟩ := fin2Ratio_smul_sub_of_gt_one (hq 0) hα
    have hsq_le :
        (θ.1 - fin2Ratio (α • q)) ^ 2 - (θ.1 - fin2Ratio q) ^ 2 ≤ 2 * (α - 1) := by
      have hid : (θ.1 - fin2Ratio (α • q)) ^ 2 - (θ.1 - fin2Ratio q) ^ 2 =
          (fin2Ratio (α • q) - fin2Ratio q) *
            (fin2Ratio q + fin2Ratio (α • q) - 2 * θ.1) := by ring
      calc
        (θ.1 - fin2Ratio (α • q)) ^ 2 - (θ.1 - fin2Ratio q) ^ 2
          = (fin2Ratio (α • q) - fin2Ratio q) *
              (fin2Ratio q + fin2Ratio (α • q) - 2 * θ.1) := hid
        _ ≤ (fin2Ratio (α • q) - fin2Ratio q) * 2 :=
            mul_le_mul_of_nonneg_left
              (by linarith [θ.2.1, fin2Ratio_le_one q, fin2Ratio_le_one (α • q)]) hd0
        _ ≤ (α - 1) * 2 := by linarith [hd1]
        _ = 2 * (α - 1) := by ring
    have hquad_lt :
        4 + (θ.1 - fin2Ratio (α • q)) ^ 2 < α * (4 + (θ.1 - fin2Ratio q) ^ 2) := by
      nlinarith [hsq_le, hα, sq_nonneg (θ.1 - fin2Ratio q)]
    fin_cases k <;> simp only [fin2ParamInterf, Pi.smul_apply, smul_eq_mul] <;>
      linarith [hquad_lt]

private noncomputable def fin2ThetaStar (q : Fin 2 → ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨fin2Ratio q, fin2Ratio_nonneg q, fin2Ratio_le_one q⟩

/-- Concrete `Fin 2` coupled alternating power-parameter witness over `Θ = Set.Icc (0 : ℝ) 1`
where `θStar q = q 0 / (1 + q 0)` varies nontrivially along `powerBox ![1, 1]`, and for any
feasible initial vector `q₀ ∈ powerBox ![1, 1]` the alternating sequence converges to the unique
joint max-min optimum `qStar = ![1, 1]`, parameter `1 / 2`, and optimal SINR `1 / 11`. -/
theorem exists_fin2_altPowerSeq_converges :
    ∃ (Θ : Type) (_ : TopologicalSpace Θ) (J : Θ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (θStar : (Fin 2 → ℝ) → Θ) (pMax qStar : Fin 2 → ℝ),
      (∀ θ, IsStrictStandardInterference (J θ)) ∧
      (∀ k, 0 < pMax k) ∧
      (∀ k, ContinuousOn (fun p : Θ × (Fin 2 → ℝ) ↦ J p.1 p.2 k)
        (Set.univ ×ˢ powerBox pMax)) ∧
      ContinuousOn θStar (powerBox pMax) ∧
      (∀ q ∈ powerBox pMax, ∀ k θ, J (θStar q) q k ≤ J θ q k) ∧
      qStar ∈ powerBox pMax ∧
      altPowerStep J θStar pMax qStar = qStar ∧
      θStar 0 ≠ θStar qStar ∧
      (∀ θ : Θ, ∀ q ∈ powerBox pMax, minSinr (J θ) q ≤ minSinr (J (θStar qStar)) qStar) ∧
      (∀ q₀ ∈ powerBox pMax,
        Filter.Tendsto (altPowerSeq J θStar pMax q₀) Filter.atTop (nhds qStar) ∧
        Filter.Tendsto (fun n ↦ θStar (altPowerSeq J θStar pMax q₀ n))
          Filter.atTop (nhds (θStar qStar)) ∧
        Filter.Tendsto (fun n ↦ minSinr (effInterference J θStar) (altPowerSeq J θStar pMax q₀ n))
          Filter.atTop (nhds (minSinr (effInterference J θStar) qStar))) := by
  let pMax : Fin 2 → ℝ := fun _ ↦ 1
  let qStar : Fin 2 → ℝ := fun _ ↦ 1
  have hpMax : ∀ k, 0 < pMax k := fun _ ↦ zero_lt_one
  have hqStar : qStar ∈ powerBox pMax := mem_powerBox_iff.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hJcont : ∀ k, ContinuousOn
      (fun p : Set.Icc (0 : ℝ) 1 × (Fin 2 → ℝ) ↦ fin2ParamInterf p.1 p.2 k)
      (Set.univ ×ˢ powerBox pMax) := by
    intro k
    have hdiff : Continuous (fun p : Set.Icc (0 : ℝ) 1 × (Fin 2 → ℝ) ↦
        (p.1.1 - fin2Ratio p.2) ^ 2) :=
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_fin2Ratio.comp continuous_snd)).pow 2
    fin_cases k
    · change ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × (Fin 2 → ℝ) ↦
        4 + (p.1.1 - fin2Ratio p.2) ^ 2 + 4 * p.2 0 + 3 * p.2 1) (Set.univ ×ˢ powerBox pMax)
      exact (((continuous_const.add hdiff).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_snd))).add
        (continuous_const.mul ((continuous_apply 1).comp continuous_snd))).continuousOn
    · change ContinuousOn (fun p : Set.Icc (0 : ℝ) 1 × (Fin 2 → ℝ) ↦
        4 + (p.1.1 - fin2Ratio p.2) ^ 2 + 3 * p.2 0 + 4 * p.2 1) (Set.univ ×ˢ powerBox pMax)
      exact (((continuous_const.add hdiff).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_snd))).add
        (continuous_const.mul ((continuous_apply 1).comp continuous_snd))).continuousOn
  have hθ : ContinuousOn fin2ThetaStar (powerBox pMax) :=
    (continuous_fin2Ratio.subtype_mk
      (fun q ↦ ⟨fin2Ratio_nonneg q, fin2Ratio_le_one q⟩)).continuousOn
  have hmin : ∀ q ∈ powerBox pMax, ∀ k θ,
      fin2ParamInterf (fin2ThetaStar q) q k ≤ fin2ParamInterf θ q k := by
    intro q _ k θ
    fin_cases k <;> simp only [fin2ParamInterf, fin2ThetaStar, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] <;>
      linarith [sq_nonneg (θ.1 - fin2Ratio q)]
  have hfix : altPowerStep fin2ParamInterf fin2ThetaStar pMax qStar = qStar := by
    have hbal : ∀ k, qStar k = (1 / 11) * fin2ParamInterf (fin2ThetaStar qStar) qStar k := by
      intro k
      fin_cases k <;> simp [fin2ParamInterf, fin2ThetaStar, qStar] <;> norm_num
    have hmaxStar :
        IsMaxOn (minSinr (fin2ParamInterf (fin2ThetaStar qStar))) (powerBox pMax) qStar :=
      (@isMaxOn_minSinr_of_balanced _ _ _ _
        (isStrictStandardInterference_fin2ParamInterf
          (fin2ThetaStar qStar)).toIsStandardInterference
        pMax qStar hqStar (1 / 11) (by norm_num) hbal ⟨0, rfl⟩).1
    exact (@eq_altPowerStep_of_isMaxOn _ _ _ _ _ fin2ParamInterf
      isStrictStandardInterference_fin2ParamInterf pMax hpMax hJcont fin2ThetaStar
      qStar qStar hqStar hmaxStar).symm
  refine ⟨Set.Icc (0 : ℝ) 1, inferInstance, fin2ParamInterf, fin2ThetaStar, pMax, qStar,
    isStrictStandardInterference_fin2ParamInterf, hpMax, hJcont, hθ, hmin, hqStar, hfix,
    ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg Subtype.val h
    simp [fin2ThetaStar, fin2Ratio, qStar] at hval
    norm_num at hval
  · intro θ q hq
    exact @fixedPoint_isMaxOn_joint _ _ _ _ _ fin2ParamInterf
      isStrictStandardInterference_fin2ParamInterf pMax hpMax hJcont fin2ThetaStar hmin
      qStar hqStar hfix θ q hq
  · intro q₀ hq₀
    exact @tendsto_altPowerSeq _ _ _ _ _ fin2ParamInterf
      isStrictStandardInterference_fin2ParamInterf pMax hpMax hJcont fin2ThetaStar hθ hmin
      qStar hqStar hfix q₀ hq₀

end Witnesses

end PaperLib.Optimization.InterferenceFunction
