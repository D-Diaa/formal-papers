/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Comparison
public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.LocalExistence

/-!
# Maximal Classical Continuation and the `L^∞` Blow-Up Alternative

Standard Lean axioms gluing and supremum continuation combined with the local classical existence
pillars to
construct the canonical maximal classical lifespan `T_max ∈ (0, ∞]` and maximal classical solution
`u_max` for `m`-component Dirichlet and Neumann reaction–diffusion systems on bounded `C²` domains,
proving the genuine left-limit `L^∞(Ω)` blow-up alternative as `t → T_max⁻`:

1. **Overlap gluing (`glueClassicalDirichletSystemSolution`,
   `glueClassicalNeumannSystemSolution`)**: standard Lean axioms stitching of a classical solution
   `u` on
   `[0, T₁)` (`0 < T₀ < T₁`) with a classical continuation `w` on `[0, δ)` from `u T₀` across the
   overlap interval `[T₀, min T₁ (T₀ + δ))`.
2. **Canonical maximal lifespan and maximal trajectory (`maximalDirichletLifespan`,
   `maximalDirichletSolution`, `maximalNeumannLifespan`, `maximalNeumannSolution`)**: standard Lean
   axioms
   definitions via `sSup` and `Classical.choose`, together with standard Lean axioms maximality,
   agreement with
   every classical solution on `[0, T) × closure Ω`, and solution validity on `[0, T)` whenever
   `0 < T` and `ENNReal.ofReal T ≤ T_max`.
3. **Positivity of `T_max` and the genuine left-limit `L^∞(Ω)` blow-up alternative
   (`maximalDirichletLifespan_pos`, `maximalDirichletSolution_tendsto_lpNorm_top_atTop`,
   `maximalNeumannLifespan_pos`, `maximalNeumannSolution_tendsto_lpNorm_top_atTop`)**:
   `@[megatheorem_corollary]` theorems establishing `0 < T_max` and
   `Tendsto (fun t ↦ ∑ i, lpNorm (u_max t · i) ⊤ (volume.restrict Ω)) (𝓝[<] T_max.toReal) atTop`
   whenever `T_max < ⊤`.
4. **Two-component (`m = 2`) specialization and horizon dichotomy
   (`maximalDirichletSolution_two_tendsto_atTop`, `maximalNeumannSolution_two_tendsto_atTop`,
   `exists_classical_dirichlet_two_or_blowUp_lt`, `exists_classical_neumann_two_or_blowUp_lt`,
   `exists_classical_dirichlet_two_blowUp_of_lifespan_lt`,
   `exists_classical_neumann_two_blowUp_of_lifespan_lt`)**.

## Main declarations

* `PaperLib.PDE.glueClassicalDirichletSystemSolution`,
  `PaperLib.PDE.glueClassicalNeumannSystemSolution`.
* `PaperLib.PDE.maximalDirichletLifespan`, `PaperLib.PDE.maximalDirichletSolution`,
  `PaperLib.PDE.maximalNeumannLifespan`, `PaperLib.PDE.maximalNeumannSolution`.
* `PaperLib.PDE.le_maximalDirichletLifespan`,
  `PaperLib.PDE.maximalDirichletSolution_eq_of_solution`,
  `PaperLib.PDE.isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_le`,
  `PaperLib.PDE.le_maximalNeumannLifespan`, `PaperLib.PDE.maximalNeumannSolution_eq_of_solution`,
  `PaperLib.PDE.isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_le`.
* `PaperLib.PDE.maximalDirichletLifespan_pos`,
  `PaperLib.PDE.isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_lt_top`,
  `PaperLib.PDE.maximalDirichletSolution_tendsto_lpNorm_top_atTop`,
  `PaperLib.PDE.maximalNeumannLifespan_pos`,
  `PaperLib.PDE.isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_lt_top`,
  `PaperLib.PDE.maximalNeumannSolution_tendsto_lpNorm_top_atTop`.
* `PaperLib.PDE.maximalDirichletSolution_two_tendsto_atTop`,
  `PaperLib.PDE.maximalNeumannSolution_two_tendsto_atTop`,
  `PaperLib.PDE.exists_classical_dirichlet_two_or_blowUp_lt`,
  `PaperLib.PDE.exists_classical_neumann_two_or_blowUp_lt`,
  `PaperLib.PDE.exists_classical_dirichlet_two_blowUp_of_lifespan_lt`,
  `PaperLib.PDE.exists_classical_neumann_two_blowUp_of_lifespan_lt`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Overlap gluing of classical solutions (standard Lean axioms only) -/

section Gluing

variable {n m : ℕ}

/-- **Overlap gluing for classical Dirichlet system solutions**: given a classical Dirichlet
solution `u` on `[0, T₁)` (`0 < T₀ < T₁`) and a classical Dirichlet solution `w` on `[0, δ)`
starting from `u T₀`, the piecewise trajectory `if t < T₀ then u t x else w (t - T₀) x` is a
classical Dirichlet system solution on `[0, T₀ + δ)` starting from `u₀`. -/
theorem glueClassicalDirichletSystemSolution {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T₀ T₁ δ : ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T₁ u)
    (hT₀ : T₀ ∈ Ioo 0 T₁)
    (hw : IsClassicalDirichletSystemSolutionOn Ω d F (u T₀) δ w) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ (T₀ + δ)
      (fun t x ↦ if t < T₀ then u t x else w (t - T₀) x) := by
  have hδ_pos : 0 < δ := ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hw).1
  let τ : ℝ := min T₁ (T₀ + δ)
  have hT₀_lt_τ : T₀ < τ := lt_min hT₀.2 (by linarith)
  have hτ_pos : 0 < τ := hT₀.1.trans hT₀_lt_τ
  have hov_pos : 0 < τ - T₀ := sub_pos.mpr hT₀_lt_τ
  have hw_ov : IsClassicalDirichletSystemSolutionOn Ω d F (u T₀) (τ - T₀) w :=
    hw.mono hov_pos (by dsimp only [τ]; linarith [min_le_right T₁ (T₀ + δ)])
  have hu_ov : IsClassicalDirichletSystemSolutionOn Ω d F (u T₀) (τ - T₀)
      (fun s x ↦ u (T₀ + s) x) :=
    (hu.shift hT₀).mono hov_pos (by dsimp only [τ]; linarith [min_le_left T₁ (T₀ + δ)])
  have hov_eq : ∀ s ∈ Ico 0 (τ - T₀), ∀ x ∈ closure Ω, w s x = u (T₀ + s) x :=
    classical_dirichlet_system_solution_unique hΩ hd hF hw_ov hu_ov
  let u_gl : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) :=
    fun t x ↦ if t < T₀ then u t x else w (t - T₀) x
  have hgl_eq_u : ∀ t ∈ Ico 0 τ, ∀ x ∈ closure Ω, u_gl t x = u t x := fun t ht x hx ↦ by
    dsimp only [u_gl]
    split_ifs with hlt
    · rfl
    · have hs : t - T₀ ∈ Ico 0 (τ - T₀) := ⟨by linarith, by linarith [ht.2]⟩
      rw [hov_eq (t - T₀) hs x hx, add_sub_cancel]
  have hsol_τ : IsClassicalDirichletSystemSolutionOn Ω d F u₀ τ u_gl :=
    (hu.mono hτ_pos (min_le_left _ _)).congr_on_closure hΩ.isOpen hgl_eq_u
  obtain ⟨_, hgl_c_τ, hgl_0, _, hgl_grad_τ, hgl_cd_τ, hgl_pde_τ, hgl_loc_τ⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_τ
  obtain ⟨_, hw_c, _, hw_bc, hw_grad, hw_cd, hw_pde, hw_loc⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hw
  have hu_bc := ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hu).2.2.2.1
  have hgl_eq_w : ∀ t ∈ Ioo T₀ (T₀ + δ), ∀ x, u_gl t x = w (t - T₀) x := fun t ht x ↦ by
    simp [u_gl, not_lt.mpr ht.1.le]
  rw [isClassicalDirichletSystemSolutionOn_iff]
  refine ⟨by linarith [hT₀.1, hδ_pos], fun i ↦ ?_, hgl_0,
    fun t ht y hy i ↦ ?_, fun t ht i ↦ ?_, fun t ht i ↦ ?_, fun t ht x hx i ↦ ?_, fun t ht ↦ ?_⟩
  · intro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases ht_τ : t < τ
    · have hcw := hgl_c_τ i (t, x) ⟨⟨ht.1, ht_τ⟩, hx⟩
      refine hcw.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Iio τ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        isOpen_Iio.prod isOpen_univ
      refine mem_nhdsWithin.mpr ⟨Iio τ ×ˢ univ, hopen, ⟨ht_τ, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
      exact ⟨⟨hsy.2.1.1, hsy.1.1⟩, hsy.2.2⟩
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hsub_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w (p.1 - T₀) p.2 i)
          (Ioo T₀ (T₀ + δ) ×ˢ closure Ω) :=
        (hw_c i).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
          (fun p hp ↦ ⟨⟨by dsimp only [Pi.sub_apply]; linarith [hp.1.1],
            by dsimp only [Pi.sub_apply]; linarith [hp.1.2]⟩, hp.2⟩)
      have hcw : ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u_gl p.1 p.2 i)
          (Ioo T₀ (T₀ + δ) ×ˢ closure Ω) (t, x) :=
        (hsub_c (t, x) ⟨⟨ht_gt, ht.2⟩, hx⟩).congr
          (fun p hp ↦ congrFun (hgl_eq_w p.1 hp.1 p.2) i)
          (congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ x) i)
      refine hcw.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Ioi T₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        isOpen_Ioi.prod isOpen_univ
      refine mem_nhdsWithin.mpr ⟨Ioi T₀ ×ˢ univ, hopen, ⟨ht_gt, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
      exact ⟨⟨hsy.1.1, hsy.2.1.2⟩, hsy.2.2⟩
  · split_ifs with hlt
    · exact hu_bc t ⟨ht.1, hlt.trans hT₀.2⟩ y hy i
    · exact hw_bc (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ y hy i
  · by_cases ht_τ : t < τ
    · exact hgl_grad_τ t ⟨ht.1, ht_τ⟩ i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hfn : (fun y ↦ u_gl t y i) = fun y ↦ w (t - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ y) i
      rw [hfn]
      exact hw_grad (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ i
  · by_cases ht_τ : t < τ
    · exact hgl_cd_τ t ⟨ht.1, ht_τ⟩ i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hfn : (fun x ↦ u_gl t x i) = fun x ↦ w (t - T₀) x i :=
        funext fun x ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ x) i
      rw [hfn]
      exact hw_cd (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ i
  · by_cases ht_τ : t < τ
    · exact hgl_pde_τ t ⟨ht.1, ht_τ⟩ x hx i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hs_Ioo : t - T₀ ∈ Ioo 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      have hfn_y : (fun y ↦ u_gl t y i) = fun y ↦ w (t - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ y) i
      rw [hfn_y]
      simp only [not_lt.mpr ht_gt.le, ↓reduceIte]
      have h1 := ((hw_pde (t - T₀) hs_Ioo x hx i).comp t
        ((hasDerivAt_id t).sub_const T₀)).congr_deriv (mul_one _)
      have hev : (fun s ↦ u_gl s x i) =ᶠ[𝓝 t] fun s ↦ w (s - T₀) x i :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_gt, ht.2⟩) fun s hs ↦
          congrFun (hgl_eq_w s hs x) i
      exact h1.congr_of_eventuallyEq hev
  · by_cases ht_τ : t < τ
    · obtain ⟨ε, hε, hsub, B, hB⟩ := hgl_loc_τ t ⟨ht.1, ht_τ⟩
      exact ⟨ε, hε, hsub.trans (Ioo_subset_Ioo_right (min_le_right _ _)), B, hB⟩
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hs_Ioo : t - T₀ ∈ Ioo 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨ε₀, hε₀, _, B, hB⟩ := hw_loc (t - T₀) hs_Ioo
      let ε : ℝ := min ε₀ (min (t - T₀) (T₀ + δ - t) / 2)
      have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min hs_Ioo.1 (by linarith [ht.2])))
      have hsub_hi : Icc (t - ε) (t + ε) ⊆ Ioo T₀ (T₀ + δ) := fun s hs ↦
        ⟨by linarith [hs.1, min_le_right ε₀ (min (t - T₀) (T₀ + δ - t) / 2),
            min_le_left (t - T₀) (T₀ + δ - t), hs_Ioo.1],
         by linarith [hs.2, min_le_right ε₀ (min (t - T₀) (T₀ + δ - t) / 2),
            min_le_right (t - T₀) (T₀ + δ - t), ht.2]⟩
      refine ⟨ε, hε, hsub_hi.trans (Ioo_subset_Ioo_left hT₀.1.le), B, fun s hs x hx i ↦ ?_⟩
      have hs_hi : s ∈ Ioo T₀ (T₀ + δ) := hsub_hi hs
      have hs_sub : s - T₀ ∈ Ioo 0 δ := ⟨by linarith [hs_hi.1], by linarith [hs_hi.2]⟩
      have hs_mem : s - T₀ ∈ Icc (t - T₀ - ε₀) (t - T₀ + ε₀) :=
        ⟨by linarith [hs.1, min_le_left ε₀ (min (t - T₀) (T₀ + δ - t) / 2)],
         by linarith [hs.2, min_le_left ε₀ (min (t - T₀) (T₀ + δ - t) / 2)]⟩
      have hev_s : (fun r ↦ u_gl r x i) =ᶠ[𝓝 s] fun r ↦ w (r - T₀) x i :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_hi) fun r hr ↦
          congrFun (hgl_eq_w r hr x) i
      have h1 := hw_pde (s - T₀) hs_sub x hx i
      have hc_raw := (h1.comp s ((hasDerivAt_id s).sub_const T₀)).congr_deriv (mul_one _)
      have hc_eq : deriv (fun r ↦ w (r - T₀) x i) s = _ := hc_raw.deriv
      have hder : deriv (fun r ↦ u_gl r x i) s = deriv (fun r ↦ w r x i) (s - T₀) :=
        hev_s.deriv_eq.trans (hc_eq.trans h1.deriv.symm)
      have hfn_y : (fun y ↦ u_gl s y i) = fun y ↦ w (s - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w s hs_hi y) i
      rw [hder, hfn_y]
      exact hB (s - T₀) hs_mem x hx i

/-- **Overlap gluing for classical Neumann system solutions**: given a classical Neumann solution
`u` on `[0, T₁)` (`0 < T₀ < T₁`) and a classical Neumann solution `w` on `[0, δ)` starting from
`u T₀`, the piecewise trajectory `if t < T₀ then u t x else w (t - T₀) x` is a classical Neumann
system solution on `[0, T₀ + δ)` starting from `u₀`. -/
theorem glueClassicalNeumannSystemSolution {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T₀ T₁ δ : ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T₁ u)
    (hT₀ : T₀ ∈ Ioo 0 T₁)
    (hw : IsClassicalNeumannSystemSolutionOn Ω d F (u T₀) δ w) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ (T₀ + δ)
      (fun t x ↦ if t < T₀ then u t x else w (t - T₀) x) := by
  have hδ_pos : 0 < δ := ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hw).1
  let τ : ℝ := min T₁ (T₀ + δ)
  have hT₀_lt_τ : T₀ < τ := lt_min hT₀.2 (by linarith)
  have hτ_pos : 0 < τ := hT₀.1.trans hT₀_lt_τ
  have hov_pos : 0 < τ - T₀ := sub_pos.mpr hT₀_lt_τ
  have hw_ov : IsClassicalNeumannSystemSolutionOn Ω d F (u T₀) (τ - T₀) w :=
    hw.mono hov_pos (by dsimp only [τ]; linarith [min_le_right T₁ (T₀ + δ)])
  have hu_ov : IsClassicalNeumannSystemSolutionOn Ω d F (u T₀) (τ - T₀)
      (fun s x ↦ u (T₀ + s) x) :=
    (hu.shift hT₀).mono hov_pos (by dsimp only [τ]; linarith [min_le_left T₁ (T₀ + δ)])
  have hov_eq : ∀ s ∈ Ico 0 (τ - T₀), ∀ x ∈ closure Ω, w s x = u (T₀ + s) x :=
    classical_neumann_system_solution_unique hΩ hd hF hw_ov hu_ov
  let u_gl : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) :=
    fun t x ↦ if t < T₀ then u t x else w (t - T₀) x
  have hgl_eq_u : ∀ t ∈ Ico 0 τ, ∀ x ∈ closure Ω, u_gl t x = u t x := fun t ht x hx ↦ by
    dsimp only [u_gl]
    split_ifs with hlt
    · rfl
    · have hs : t - T₀ ∈ Ico 0 (τ - T₀) := ⟨by linarith, by linarith [ht.2]⟩
      rw [hov_eq (t - T₀) hs x hx, add_sub_cancel]
  have hsol_τ : IsClassicalNeumannSystemSolutionOn Ω d F u₀ τ u_gl :=
    (hu.mono hτ_pos (min_le_left _ _)).congr_on_closure hΩ.isOpen hgl_eq_u
  obtain ⟨_, hgl_c_τ, hgl_0, hgl_neu_τ, hgl_cd_τ, hgl_pde_τ, hgl_loc_τ⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_τ
  obtain ⟨_, hw_c, _, hw_neu, hw_cd, hw_pde, hw_loc⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hw
  have hgl_eq_w : ∀ t ∈ Ioo T₀ (T₀ + δ), ∀ x, u_gl t x = w (t - T₀) x := fun t ht x ↦ by
    simp [u_gl, not_lt.mpr ht.1.le]
  rw [isClassicalNeumannSystemSolutionOn_iff]
  refine ⟨by linarith [hT₀.1, hδ_pos], fun i ↦ ?_, hgl_0,
    fun t ht i ↦ ?_, fun t ht i ↦ ?_, fun t ht x hx i ↦ ?_, fun t ht ↦ ?_⟩
  · intro ⟨t, x⟩ ⟨ht, hx⟩
    by_cases ht_τ : t < τ
    · have hcw := hgl_c_τ i (t, x) ⟨⟨ht.1, ht_τ⟩, hx⟩
      refine hcw.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Iio τ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        isOpen_Iio.prod isOpen_univ
      refine mem_nhdsWithin.mpr ⟨Iio τ ×ˢ univ, hopen, ⟨ht_τ, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
      exact ⟨⟨hsy.2.1.1, hsy.1.1⟩, hsy.2.2⟩
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hsub_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ w (p.1 - T₀) p.2 i)
          (Ioo T₀ (T₀ + δ) ×ˢ closure Ω) :=
        (hw_c i).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
          (fun p hp ↦ ⟨⟨by dsimp only [Pi.sub_apply]; linarith [hp.1.1],
            by dsimp only [Pi.sub_apply]; linarith [hp.1.2]⟩, hp.2⟩)
      have hcw : ContinuousWithinAt (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u_gl p.1 p.2 i)
          (Ioo T₀ (T₀ + δ) ×ˢ closure Ω) (t, x) :=
        (hsub_c (t, x) ⟨⟨ht_gt, ht.2⟩, hx⟩).congr
          (fun p hp ↦ congrFun (hgl_eq_w p.1 hp.1 p.2) i)
          (congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ x) i)
      refine hcw.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Ioi T₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
        isOpen_Ioi.prod isOpen_univ
      refine mem_nhdsWithin.mpr ⟨Ioi T₀ ×ˢ univ, hopen, ⟨ht_gt, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
      exact ⟨⟨hsy.1.1, hsy.2.1.2⟩, hsy.2.2⟩
  · by_cases ht_τ : t < τ
    · exact hgl_neu_τ t ⟨ht.1, ht_τ⟩ i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hfn : (fun y ↦ u_gl t y i) = fun y ↦ w (t - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ y) i
      rw [hfn]
      exact hw_neu (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ i
  · by_cases ht_τ : t < τ
    · exact hgl_cd_τ t ⟨ht.1, ht_τ⟩ i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hfn : (fun x ↦ u_gl t x i) = fun x ↦ w (t - T₀) x i :=
        funext fun x ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ x) i
      rw [hfn]
      exact hw_cd (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ i
  · by_cases ht_τ : t < τ
    · exact hgl_pde_τ t ⟨ht.1, ht_τ⟩ x hx i
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hs_Ioo : t - T₀ ∈ Ioo 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      have hfn_y : (fun y ↦ u_gl t y i) = fun y ↦ w (t - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w t ⟨ht_gt, ht.2⟩ y) i
      rw [hfn_y]
      simp only [not_lt.mpr ht_gt.le, ↓reduceIte]
      have h1 := ((hw_pde (t - T₀) hs_Ioo x hx i).comp t
        ((hasDerivAt_id t).sub_const T₀)).congr_deriv (mul_one _)
      have hev : (fun s ↦ u_gl s x i) =ᶠ[𝓝 t] fun s ↦ w (s - T₀) x i :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht_gt, ht.2⟩) fun s hs ↦
          congrFun (hgl_eq_w s hs x) i
      exact h1.congr_of_eventuallyEq hev
  · by_cases ht_τ : t < τ
    · obtain ⟨ε, hε, hsub, B, hB⟩ := hgl_loc_τ t ⟨ht.1, ht_τ⟩
      exact ⟨ε, hε, hsub.trans (Ioo_subset_Ioo_right (min_le_right _ _)), B, hB⟩
    · have ht_gt : T₀ < t := hT₀_lt_τ.trans_le (not_lt.mp ht_τ)
      have hs_Ioo : t - T₀ ∈ Ioo 0 δ := ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨ε₀, hε₀, _, B, hB⟩ := hw_loc (t - T₀) hs_Ioo
      let ε : ℝ := min ε₀ (min (t - T₀) (T₀ + δ - t) / 2)
      have hε : 0 < ε := lt_min hε₀ (half_pos (lt_min hs_Ioo.1 (by linarith [ht.2])))
      have hsub_hi : Icc (t - ε) (t + ε) ⊆ Ioo T₀ (T₀ + δ) := fun s hs ↦
        ⟨by linarith [hs.1, min_le_right ε₀ (min (t - T₀) (T₀ + δ - t) / 2),
            min_le_left (t - T₀) (T₀ + δ - t), hs_Ioo.1],
         by linarith [hs.2, min_le_right ε₀ (min (t - T₀) (T₀ + δ - t) / 2),
            min_le_right (t - T₀) (T₀ + δ - t), ht.2]⟩
      refine ⟨ε, hε, hsub_hi.trans (Ioo_subset_Ioo_left hT₀.1.le), B, fun s hs x hx i ↦ ?_⟩
      have hs_hi : s ∈ Ioo T₀ (T₀ + δ) := hsub_hi hs
      have hs_sub : s - T₀ ∈ Ioo 0 δ := ⟨by linarith [hs_hi.1], by linarith [hs_hi.2]⟩
      have hs_mem : s - T₀ ∈ Icc (t - T₀ - ε₀) (t - T₀ + ε₀) :=
        ⟨by linarith [hs.1, min_le_left ε₀ (min (t - T₀) (T₀ + δ - t) / 2)],
         by linarith [hs.2, min_le_left ε₀ (min (t - T₀) (T₀ + δ - t) / 2)]⟩
      have hev_s : (fun r ↦ u_gl r x i) =ᶠ[𝓝 s] fun r ↦ w (r - T₀) x i :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_hi) fun r hr ↦
          congrFun (hgl_eq_w r hr x) i
      have h1 := hw_pde (s - T₀) hs_sub x hx i
      have hc_raw := (h1.comp s ((hasDerivAt_id s).sub_const T₀)).congr_deriv (mul_one _)
      have hc_eq : deriv (fun r ↦ w (r - T₀) x i) s = _ := hc_raw.deriv
      have hder : deriv (fun r ↦ u_gl r x i) s = deriv (fun r ↦ w r x i) (s - T₀) :=
        hev_s.deriv_eq.trans (hc_eq.trans h1.deriv.symm)
      have hfn_y : (fun y ↦ u_gl s y i) = fun y ↦ w (s - T₀) y i :=
        funext fun y ↦ congrFun (hgl_eq_w s hs_hi y) i
      rw [hder, hfn_y]
      exact hB (s - T₀) hs_mem x hx i

end Gluing

/-! ### 2. Maximal classical lifespan and maximal classical trajectory (standard Lean axioms only)
-/

section MaximalDefinitionsAndStandardLeanAxioms

variable {n m : ℕ}

/-- Maximal classical lifespan `T_max ∈ [0, ∞]` (`ℝ≥0∞`) of the `m`-component Dirichlet
reaction–diffusion system starting from `u₀`. -/
def maximalDirichletLifespan (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ T_real : ℝ, 0 < T_real ∧ T = ENNReal.ofReal T_real ∧
    ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u}

/-- Definitional unfolding of `PaperLib.PDE.maximalDirichletLifespan`. -/
theorem maximalDirichletLifespan_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    maximalDirichletLifespan Ω d F u₀ =
      sSup {T : ℝ≥0∞ | ∃ T_real : ℝ, 0 < T_real ∧ T = ENNReal.ofReal T_real ∧
        ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u} := by
  rw [maximalDirichletLifespan]

/-- Canonical maximal classical Dirichlet trajectory `u_max : ℝ → ℝⁿ → (Fin m → ℝ)` glued from
classical Dirichlet solutions on `[0, T_real)` via uniqueness (falling back to `u₀ x` when no
classical Dirichlet solution reaches time `t ≥ 0`). -/
def maximalDirichletSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  Classical.epsilon fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x)

/-- Definitional unfolding of `PaperLib.PDE.maximalDirichletSolution`. -/
theorem maximalDirichletSolution_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalDirichletSolution Ω d F u₀ t x =
      Classical.epsilon fun val : Fin m → ℝ ↦
        (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
          ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
        (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
          ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x) := by
  rw [maximalDirichletSolution]

/-- For negative times `t < 0`, `maximalDirichletSolution` evaluates to the initial datum `u₀ x`. -/
@[simp, grind =]
theorem maximalDirichletSolution_of_lt_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) {t : ℝ} (ht : t < 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalDirichletSolution Ω d F u₀ t x = u₀ x := by
  have hnot : ¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u) :=
    fun h ↦ not_le_of_gt ht h.1
  rw [maximalDirichletSolution_def]
  have hspec := Classical.epsilon_spec (p := fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x))
    ⟨u₀ x, Or.inr ⟨hnot, rfl⟩⟩
  rcases hspec with ⟨h0, _⟩ | ⟨_, hval⟩
  · exact absurd h0 ht.not_ge
  · exact hval

/-- Maximal classical lifespan `T_max ∈ [0, ∞]` (`ℝ≥0∞`) of the `m`-component Neumann
reaction–diffusion system starting from `u₀`. -/
def maximalNeumannLifespan (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ T_real : ℝ, 0 < T_real ∧ T = ENNReal.ofReal T_real ∧
    ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u}

/-- Definitional unfolding of `PaperLib.PDE.maximalNeumannLifespan`. -/
theorem maximalNeumannLifespan_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    maximalNeumannLifespan Ω d F u₀ =
      sSup {T : ℝ≥0∞ | ∃ T_real : ℝ, 0 < T_real ∧ T = ENNReal.ofReal T_real ∧
        ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u} := by
  rw [maximalNeumannLifespan]

/-- Canonical maximal classical Neumann trajectory `u_max : ℝ → ℝⁿ → (Fin m → ℝ)` glued from
classical Neumann solutions on `[0, T_real)` via uniqueness (falling back to `u₀ x` when no
classical Neumann solution reaches time `t ≥ 0`). -/
def maximalNeumannSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  Classical.epsilon fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x)

/-- Definitional unfolding of `PaperLib.PDE.maximalNeumannSolution`. -/
theorem maximalNeumannSolution_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalNeumannSolution Ω d F u₀ t x =
      Classical.epsilon fun val : Fin m → ℝ ↦
        (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
          ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
        (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
          ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x) := by
  rw [maximalNeumannSolution]

/-- For negative times `t < 0`, `maximalNeumannSolution` evaluates to the initial datum `u₀ x`. -/
@[simp, grind =]
theorem maximalNeumannSolution_of_lt_zero (Ω : Set (EuclideanSpace ℝ (Fin n))) (d : Fin m → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) {t : ℝ} (ht : t < 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    maximalNeumannSolution Ω d F u₀ t x = u₀ x := by
  have hnot : ¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u) :=
    fun h ↦ not_le_of_gt ht h.1
  rw [maximalNeumannSolution_def]
  have hspec := Classical.epsilon_spec (p := fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u ∧ val = u t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real u) ∧ val = u₀ x))
    ⟨u₀ x, Or.inr ⟨hnot, rfl⟩⟩
  rcases hspec with ⟨h0, _⟩ | ⟨_, hval⟩
  · exact absurd h0 ht.not_ge
  · exact hval

/-- Every classical Dirichlet system solution on `[0, T)` has `ENNReal.ofReal T ≤ T_max`. -/
theorem le_maximalDirichletLifespan {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u) :
    ENNReal.ofReal T ≤ maximalDirichletLifespan Ω d F u₀ := by
  rw [maximalDirichletLifespan_def]
  exact le_sSup ⟨T, ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hu).1, rfl, u, hu⟩

/-- Every classical Neumann system solution on `[0, T)` has `ENNReal.ofReal T ≤ T_max`. -/
theorem le_maximalNeumannLifespan {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u) :
    ENNReal.ofReal T ≤ maximalNeumannLifespan Ω d F u₀ := by
  rw [maximalNeumannLifespan_def]
  exact le_sSup ⟨T, ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hu).1, rfl, u, hu⟩

/-- Every classical Dirichlet system solution `u` on `[0, T)` agrees with `maximalDirichletSolution`
throughout `[0, T) × closure Ω`. -/
theorem maximalDirichletSolution_eq_of_solution {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, maximalDirichletSolution Ω d F u₀ t x = u t x := by
  intro t ht x hx
  rw [maximalDirichletSolution_def]
  have hspec := Classical.epsilon_spec (p := fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ w, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real w ∧ val = w t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ w, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_real w) ∧ val = u₀ x))
    ⟨u t x, Or.inl ⟨ht.1, T, ht.2, u, hu, rfl⟩⟩
  rcases hspec with ⟨_, T_c, hT_c, u_c, hu_c, hval⟩ | ⟨hnot, _⟩
  · rw [hval]
    have hmin_pos : 0 < min T T_c := lt_of_le_of_lt ht.1 (lt_min ht.2 hT_c)
    exact classical_dirichlet_system_solution_unique hΩ hd hF
      (hu_c.mono hmin_pos (min_le_right _ _))
      (hu.mono hmin_pos (min_le_left _ _))
      t ⟨ht.1, lt_min ht.2 hT_c⟩ x hx
  · exact absurd ⟨ht.1, T, ht.2, u, hu⟩ hnot

/-- Every classical Neumann system solution `u` on `[0, T)` agrees with `maximalNeumannSolution`
throughout `[0, T) × closure Ω`. -/
theorem maximalNeumannSolution_eq_of_solution {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, maximalNeumannSolution Ω d F u₀ t x = u t x := by
  intro t ht x hx
  rw [maximalNeumannSolution_def]
  have hspec := Classical.epsilon_spec (p := fun val : Fin m → ℝ ↦
    (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ w, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real w ∧ val = w t x) ∨
    (¬ (0 ≤ t ∧ ∃ T_real : ℝ, t < T_real ∧
      ∃ w, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_real w) ∧ val = u₀ x))
    ⟨u t x, Or.inl ⟨ht.1, T, ht.2, u, hu, rfl⟩⟩
  rcases hspec with ⟨_, T_c, hT_c, u_c, hu_c, hval⟩ | ⟨hnot, _⟩
  · rw [hval]
    have hmin_pos : 0 < min T T_c := lt_of_le_of_lt ht.1 (lt_min ht.2 hT_c)
    exact classical_neumann_system_solution_unique hΩ hd hF
      (hu_c.mono hmin_pos (min_le_right _ _))
      (hu.mono hmin_pos (min_le_left _ _))
      t ⟨ht.1, lt_min ht.2 hT_c⟩ x hx
  · exact absurd ⟨ht.1, T, ht.2, u, hu⟩ hnot

/-- For every `T > 0` with `ENNReal.ofReal T ≤ maximalDirichletLifespan Ω d F u₀`,
`maximalDirichletSolution Ω d F u₀` is a classical Dirichlet system solution on `[0, T)`
(standard Lean axioms only). -/
theorem isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_le {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    (hT_pos : 0 < T) (hle : ENNReal.ofReal T ≤ maximalDirichletLifespan Ω d F u₀) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T (maximalDirichletSolution Ω d F u₀) := by
  let u_max := maximalDirichletSolution Ω d F u₀
  have hloc_sol : ∀ t₁ ∈ Ico 0 T, ∃ T₁ > t₁,
      IsClassicalDirichletSystemSolutionOn Ω d F u₀ T₁ u_max := by
    intro t₁ ht₁
    have hlt_sup : ENNReal.ofReal t₁ < maximalDirichletLifespan Ω d F u₀ :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr ht₁.2).trans_le hle
    rw [maximalDirichletLifespan_def, lt_sSup_iff] at hlt_sup
    obtain ⟨_, ⟨T₁, hT₁_pos, rfl, w, hw⟩, hlt_T₁⟩ := hlt_sup
    have ht₁_lt_T₁ : t₁ < T₁ := (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mp hlt_T₁
    exact ⟨T₁, ht₁_lt_T₁,
      hw.congr_on_closure hΩ.isOpen (maximalDirichletSolution_eq_of_solution hΩ hd hF hw)⟩
  obtain ⟨T_zero, _, hsol_zero⟩ := hloc_sol 0 ⟨le_rfl, hT_pos⟩
  have hu0 := ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_zero).2.2.1
  rw [isClassicalDirichletSystemSolutionOn_iff]
  refine ⟨hT_pos, fun i ↦ ?_, hu0, fun t ht y hy i ↦ ?_, fun t ht i ↦ ?_,
    fun t ht i ↦ ?_, fun t ht x hx i ↦ ?_, fun t ht ↦ ?_⟩
  · intro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ht
    have hc₁ := ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.1 i
      (t, x) ⟨⟨ht.1, ht_T₁⟩, hx⟩
    refine hc₁.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio (min T T₁) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨lt_min ht.2 ht_T₁, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
    exact ⟨⟨hsy.2.1.1, hsy.1.1.trans_le (min_le_right _ _)⟩, hsy.2.2⟩
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ht
    exact ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.1
      t ⟨ht.1, ht_T₁⟩ y hy i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.2.1
      t ⟨ht.1, ht_T₁⟩ i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.2.2.1
      t ⟨ht.1, ht_T₁⟩ i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.2.2.2.1
      t ⟨ht.1, ht_T₁⟩ x hx i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    have hsol_min := hsol₁.mono (ht.1.trans (lt_min ht.2 ht_T₁)) (min_le_right T T₁)
    obtain ⟨ε, hε, hsub, B, hB⟩ :=
      ((isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_min).2.2.2.2.2.2.2
        t ⟨ht.1, lt_min ht.2 ht_T₁⟩
    exact ⟨ε, hε, hsub.trans (Ioo_subset_Ioo_right (min_le_left T T₁)), B, hB⟩

/-- For every `T > 0` with `ENNReal.ofReal T ≤ maximalNeumannLifespan Ω d F u₀`,
`maximalNeumannSolution Ω d F u₀` is a classical Neumann system solution on `[0, T)` (standard Lean
axioms only). -/
theorem isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_le {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    (hT_pos : 0 < T) (hle : ENNReal.ofReal T ≤ maximalNeumannLifespan Ω d F u₀) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T (maximalNeumannSolution Ω d F u₀) := by
  let u_max := maximalNeumannSolution Ω d F u₀
  have hloc_sol : ∀ t₁ ∈ Ico 0 T, ∃ T₁ > t₁,
      IsClassicalNeumannSystemSolutionOn Ω d F u₀ T₁ u_max := by
    intro t₁ ht₁
    have hlt_sup : ENNReal.ofReal t₁ < maximalNeumannLifespan Ω d F u₀ :=
      ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr ht₁.2).trans_le hle
    rw [maximalNeumannLifespan_def, lt_sSup_iff] at hlt_sup
    obtain ⟨_, ⟨T₁, hT₁_pos, rfl, w, hw⟩, hlt_T₁⟩ := hlt_sup
    have ht₁_lt_T₁ : t₁ < T₁ := (ENNReal.ofReal_lt_ofReal_iff hT₁_pos).mp hlt_T₁
    exact ⟨T₁, ht₁_lt_T₁,
      hw.congr_on_closure hΩ.isOpen (maximalNeumannSolution_eq_of_solution hΩ hd hF hw)⟩
  obtain ⟨T_zero, _, hsol_zero⟩ := hloc_sol 0 ⟨le_rfl, hT_pos⟩
  have hu0 := ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_zero).2.2.1
  rw [isClassicalNeumannSystemSolutionOn_iff]
  refine ⟨hT_pos, fun i ↦ ?_, hu0, fun t ht i ↦ ?_,
    fun t ht i ↦ ?_, fun t ht x hx i ↦ ?_, fun t ht ↦ ?_⟩
  · intro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ht
    have hc₁ := ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.1 i
      (t, x) ⟨⟨ht.1, ht_T₁⟩, hx⟩
    refine hc₁.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.mpr ⟨Iio (min T T₁) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨lt_min ht.2 ht_T₁, mem_univ x⟩, fun ⟨s, y⟩ hsy ↦ ?_⟩
    exact ⟨⟨hsy.2.1.1, hsy.1.1.trans_le (min_le_right _ _)⟩, hsy.2.2⟩
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.1
      t ⟨ht.1, ht_T₁⟩ i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.2.1
      t ⟨ht.1, ht_T₁⟩ i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    exact ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol₁).2.2.2.2.2.1
      t ⟨ht.1, ht_T₁⟩ x hx i
  · obtain ⟨T₁, ht_T₁, hsol₁⟩ := hloc_sol t ⟨ht.1.le, ht.2⟩
    have hsol_min := hsol₁.mono (ht.1.trans (lt_min ht.2 ht_T₁)) (min_le_right T T₁)
    obtain ⟨ε, hε, hsub, B, hB⟩ :=
      ((isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_min).2.2.2.2.2.2
        t ⟨ht.1, lt_min ht.2 ht_T₁⟩
    exact ⟨ε, hε, hsub.trans (Ioo_subset_Ioo_right (min_le_left T T₁)), B, hB⟩

end MaximalDefinitionsAndStandardLeanAxioms

/-! ### 3. Positivity of `T_max` and the genuine left-limit `L^∞(Ω)` blow-up alternative -/

section BlowUpAlternative

variable {n m : ℕ}

/-- **Positivity of the maximal Dirichlet lifespan**: for compatible continuous initial data
`u₀ ∈ C(closure Ω; ℝ^m)` vanishing on `frontier Ω`, `0 < maximalDirichletLifespan Ω d F u₀`. -/
@[megatheorem_corollary]
theorem maximalDirichletLifespan_pos
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0) :
    0 < maximalDirichletLifespan Ω d F u₀ := by
  obtain ⟨δ, hδ, u, hu⟩ :=
    exists_local_classical_dirichlet_system_solution_of_continuousOn hn hΩ hd hF hu₀_cont hu₀_bc
  exact (ENNReal.ofReal_pos.mpr hδ).trans_le (le_maximalDirichletLifespan hu)

/-- When `maximalDirichletLifespan Ω d F u₀ < ⊤`, `maximalDirichletSolution` is a classical
Dirichlet system solution on `[0, (maximalDirichletLifespan Ω d F u₀).toReal)`. -/
@[megatheorem_corollary]
theorem isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0)
    (hfin : maximalDirichletLifespan Ω d F u₀ < ⊤) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀
      (maximalDirichletLifespan Ω d F u₀).toReal
      (maximalDirichletSolution Ω d F u₀) := by
  have hpos := maximalDirichletLifespan_pos hn hΩ hd hF hu₀_cont hu₀_bc
  have htoReal_pos : 0 < (maximalDirichletLifespan Ω d F u₀).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  exact isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_le hΩ hd hF htoReal_pos
    (ENNReal.ofReal_toReal_le)

/-- **Genuine left-limit `L^∞(Ω)` blow-up alternative (Dirichlet)**: if
`maximalDirichletLifespan Ω d F u₀ < ⊤`, then as `t → T_max⁻`,
`∑ i, lpNorm (fun x ↦ maximalDirichletSolution Ω d F u₀ t x i) ⊤ (volume.restrict Ω) → +∞`. -/
@[megatheorem_corollary]
theorem maximalDirichletSolution_tendsto_lpNorm_top_atTop
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0)
    (hfin : maximalDirichletLifespan Ω d F u₀ < ⊤) :
    Tendsto
      (fun t ↦ ∑ i : Fin m,
        lpNorm (fun x ↦ maximalDirichletSolution Ω d F u₀ t x i) ⊤ (volume.restrict Ω))
      (𝓝[<] (maximalDirichletLifespan Ω d F u₀).toReal) atTop := by
  let T_max := maximalDirichletLifespan Ω d F u₀
  let T_star := T_max.toReal
  let u_max := maximalDirichletSolution Ω d F u₀
  have hpos : 0 < T_max := maximalDirichletLifespan_pos hn hΩ hd hF hu₀_cont hu₀_bc
  have hT_star_pos : 0 < T_star := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hofReal_T_star : ENNReal.ofReal T_star = T_max := ENNReal.ofReal_toReal hfin.ne
  have hsol_max : IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_star u_max :=
    isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_lt_top
      hn hΩ hd hF hu₀_cont hu₀_bc hfin
  obtain ⟨_, hcont_max, _, hbc_max, _, _, _, _⟩ :=
    (isClassicalDirichletSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_max
  rw [Filter.tendsto_atTop]
  intro b
  let M : ℝ := max b 0
  have hM_nn : 0 ≤ M := le_max_right b 0
  obtain ⟨δ, hδ_pos, hex_loc⟩ :=
    exists_local_classical_dirichlet_system_solution hn hΩ hd hF hM_nn
  let t_low : ℝ := max (T_star / 2) (T_star - δ / 2)
  have ht_low_lt : t_low < T_star := max_lt (half_lt_self hT_star_pos) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT ht_low_lt] with t₀ ht₀
  have ht₀_Ioo : t₀ ∈ Ioo 0 T_star :=
    ⟨(half_pos hT_star_pos).trans_le ((le_max_left _ _).trans ht₀.1.le), ht₀.2⟩
  by_contra hnot_ge
  push Not at hnot_ge
  have hsum_le_M : (∑ i : Fin m,
      lpNorm (fun x ↦ u_max t₀ x i) ⊤ (volume.restrict Ω)) ≤ M :=
    hnot_ge.le.trans (le_max_left b 0)
  have hslice_cont : ∀ i, ContinuousOn (fun x ↦ u_max t₀ x i) (closure Ω) := fun i ↦
    (hcont_max i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨⟨ht₀_Ioo.1.le, ht₀_Ioo.2⟩, hx⟩)
  have hslice_bc : ∀ y ∈ frontier Ω, ∀ i, u_max t₀ y i = 0 := fun y hy i ↦
    hbc_max t₀ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2⟩ y hy i
  have hslice_bd : ∀ x ∈ closure Ω, ∀ i, |u_max t₀ x i| ≤ M := fun x hx i ↦ by
    have h1 := abs_le_lpNorm_top_of_continuousOn_closure hΩ (hslice_cont i) hx
    have h2 : lpNorm (fun x ↦ u_max t₀ x i) ⊤ (volume.restrict Ω) ≤
        ∑ j : Fin m, lpNorm (fun x ↦ u_max t₀ x j) ⊤ (volume.restrict Ω) :=
      Finset.single_le_sum
        (f := fun j ↦ lpNorm (fun x ↦ u_max t₀ x j) ⊤ (volume.restrict Ω))
        (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ i)
    exact h1.trans (h2.trans hsum_le_M)
  obtain ⟨w, hw⟩ := hex_loc (u_max t₀) hslice_cont hslice_bc hslice_bd
  have hglued := glueClassicalDirichletSystemSolution hΩ hd hF hsol_max ht₀_Ioo hw
  have hle_max : ENNReal.ofReal (t₀ + δ) ≤ ENNReal.ofReal T_star := by
    rw [hofReal_T_star]
    exact le_maximalDirichletLifespan hglued
  have ht_add_le : t₀ + δ ≤ T_star :=
    (ENNReal.ofReal_le_ofReal_iff hT_star_pos.le).mp hle_max
  have ht₀_gt : T_star - δ / 2 < t₀ := (le_max_right _ _).trans_lt ht₀.1
  linarith

/-- **Positivity of the maximal Neumann lifespan**: for continuous initial data
`u₀ ∈ C(closure Ω; ℝ^m)`, `0 < maximalNeumannLifespan Ω d F u₀`. -/
@[megatheorem_corollary]
theorem maximalNeumannLifespan_pos
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) :
    0 < maximalNeumannLifespan Ω d F u₀ := by
  obtain ⟨δ, hδ, u, hu⟩ :=
    exists_local_classical_neumann_system_solution_of_continuousOn hn hΩ hd hF hu₀_cont
  exact (ENNReal.ofReal_pos.mpr hδ).trans_le (le_maximalNeumannLifespan hu)

/-- When `maximalNeumannLifespan Ω d F u₀ < ⊤`, `maximalNeumannSolution` is a classical Neumann
system solution on `[0, (maximalNeumannLifespan Ω d F u₀).toReal)`. -/
@[megatheorem_corollary]
theorem isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hfin : maximalNeumannLifespan Ω d F u₀ < ⊤) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀
      (maximalNeumannLifespan Ω d F u₀).toReal
      (maximalNeumannSolution Ω d F u₀) := by
  have hpos := maximalNeumannLifespan_pos hn hΩ hd hF hu₀_cont
  have htoReal_pos : 0 < (maximalNeumannLifespan Ω d F u₀).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  exact isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_le hΩ hd hF htoReal_pos
    ENNReal.ofReal_toReal_le

/-- **Genuine left-limit `L^∞(Ω)` blow-up alternative (Neumann)**: if
`maximalNeumannLifespan Ω d F u₀ < ⊤`, then as `t → T_max⁻`,
`∑ i, lpNorm (fun x ↦ maximalNeumannSolution Ω d F u₀ t x i) ⊤ (volume.restrict Ω) → +∞`. -/
@[megatheorem_corollary]
theorem maximalNeumannSolution_tendsto_lpNorm_top_atTop
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hfin : maximalNeumannLifespan Ω d F u₀ < ⊤) :
    Tendsto
      (fun t ↦ ∑ i : Fin m,
        lpNorm (fun x ↦ maximalNeumannSolution Ω d F u₀ t x i) ⊤ (volume.restrict Ω))
      (𝓝[<] (maximalNeumannLifespan Ω d F u₀).toReal) atTop := by
  let T_max := maximalNeumannLifespan Ω d F u₀
  let T_star := T_max.toReal
  let u_max := maximalNeumannSolution Ω d F u₀
  have hpos : 0 < T_max := maximalNeumannLifespan_pos hn hΩ hd hF hu₀_cont
  have hT_star_pos : 0 < T_star := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hofReal_T_star : ENNReal.ofReal T_star = T_max := ENNReal.ofReal_toReal hfin.ne
  have hsol_max : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_star u_max :=
    isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_lt_top
      hn hΩ hd hF hu₀_cont hfin
  obtain ⟨_, hcont_max, _, _, _, _, _⟩ :=
    (isClassicalNeumannSystemSolutionOn_iff _ _ _ _ _ _).mp hsol_max
  rw [Filter.tendsto_atTop]
  intro b
  let M : ℝ := max b 0
  have hM_nn : 0 ≤ M := le_max_right b 0
  obtain ⟨δ, hδ_pos, hex_loc⟩ :=
    exists_local_classical_neumann_system_solution hn hΩ hd hF hM_nn
  let t_low : ℝ := max (T_star / 2) (T_star - δ / 2)
  have ht_low_lt : t_low < T_star := max_lt (half_lt_self hT_star_pos) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT ht_low_lt] with t₀ ht₀
  have ht₀_Ioo : t₀ ∈ Ioo 0 T_star :=
    ⟨(half_pos hT_star_pos).trans_le ((le_max_left _ _).trans ht₀.1.le), ht₀.2⟩
  by_contra hnot_ge
  push Not at hnot_ge
  have hsum_le_M : (∑ i : Fin m,
      lpNorm (fun x ↦ u_max t₀ x i) ⊤ (volume.restrict Ω)) ≤ M :=
    hnot_ge.le.trans (le_max_left b 0)
  have hslice_cont : ∀ i, ContinuousOn (fun x ↦ u_max t₀ x i) (closure Ω) := fun i ↦
    (hcont_max i).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨⟨ht₀_Ioo.1.le, ht₀_Ioo.2⟩, hx⟩)
  have hslice_bd : ∀ x ∈ closure Ω, ∀ i, |u_max t₀ x i| ≤ M := fun x hx i ↦ by
    have h1 := abs_le_lpNorm_top_of_continuousOn_closure hΩ (hslice_cont i) hx
    have h2 : lpNorm (fun x ↦ u_max t₀ x i) ⊤ (volume.restrict Ω) ≤
        ∑ j : Fin m, lpNorm (fun x ↦ u_max t₀ x j) ⊤ (volume.restrict Ω) :=
      Finset.single_le_sum
        (f := fun j ↦ lpNorm (fun x ↦ u_max t₀ x j) ⊤ (volume.restrict Ω))
        (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ i)
    exact h1.trans (h2.trans hsum_le_M)
  obtain ⟨w, hw⟩ := hex_loc (u_max t₀) hslice_cont hslice_bd
  have hglued := glueClassicalNeumannSystemSolution hΩ hd hF hsol_max ht₀_Ioo hw
  have hle_max : ENNReal.ofReal (t₀ + δ) ≤ ENNReal.ofReal T_star := by
    rw [hofReal_T_star]
    exact le_maximalNeumannLifespan hglued
  have ht_add_le : t₀ + δ ≤ T_star :=
    (ENNReal.ofReal_le_ofReal_iff hT_star_pos.le).mp hle_max
  have ht₀_gt : T_star - δ / 2 < t₀ := (le_max_right _ _).trans_lt ht₀.1
  linarith

end BlowUpAlternative

/-! ### 4. Two-component (`m = 2`) specialization and horizon dichotomy -/

section TwoComponentSpecialization

variable {n : ℕ}

/-- Two-component specialization of the Dirichlet `L^∞(Ω)` blow-up alternative (`m = 2`). -/
@[megatheorem_corollary]
theorem maximalDirichletSolution_two_tendsto_atTop
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0)
    (hfin : maximalDirichletLifespan Ω d F u₀ < ⊤) :
    Tendsto
      (fun t ↦
        lpNorm (fun x ↦ maximalDirichletSolution Ω d F u₀ t x 0) ⊤ (volume.restrict Ω) +
        lpNorm (fun x ↦ maximalDirichletSolution Ω d F u₀ t x 1) ⊤ (volume.restrict Ω))
      (𝓝[<] (maximalDirichletLifespan Ω d F u₀).toReal) atTop := by
  simpa [Fin.sum_univ_two] using
    maximalDirichletSolution_tendsto_lpNorm_top_atTop hn hΩ hd hF hu₀_cont hu₀_bc hfin

/-- Two-component specialization of the Neumann `L^∞(Ω)` blow-up alternative (`m = 2`). -/
@[megatheorem_corollary]
theorem maximalNeumannSolution_two_tendsto_atTop
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hfin : maximalNeumannLifespan Ω d F u₀ < ⊤) :
    Tendsto
      (fun t ↦
        lpNorm (fun x ↦ maximalNeumannSolution Ω d F u₀ t x 0) ⊤ (volume.restrict Ω) +
        lpNorm (fun x ↦ maximalNeumannSolution Ω d F u₀ t x 1) ⊤ (volume.restrict Ω))
      (𝓝[<] (maximalNeumannLifespan Ω d F u₀).toReal) atTop := by
  simpa [Fin.sum_univ_two] using
    maximalNeumannSolution_tendsto_lpNorm_top_atTop hn hΩ hd hF hu₀_cont hfin

/-- **Two-component Dirichlet horizon dichotomy**: for any target horizon `T_star > 0` (e.g.
`T_star = 1`), either there exists a classical 2-component Dirichlet solution on `[0, T_star)`, or
there exist `T ∈ Ioo 0 T_star` and a classical 2-component Dirichlet solution `u` on `[0, T)` such
that `lpNorm (u t · 0) ⊤ (volume.restrict Ω) + lpNorm (u t · 1) ⊤ (volume.restrict Ω) → +∞` as
`t → T⁻`. -/
@[megatheorem_corollary]
theorem exists_classical_dirichlet_two_or_blowUp_lt
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)} {T_star : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0)
    (hT_star : 0 < T_star) :
    (∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T_star u) ∨
    (∃ T ∈ Ioo 0 T_star, ∃ u,
      IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u ∧
      Tendsto
        (fun t ↦ lpNorm (fun x ↦ u t x 0) ⊤ (volume.restrict Ω) +
          lpNorm (fun x ↦ u t x 1) ⊤ (volume.restrict Ω))
        (𝓝[<] T) atTop) := by
  by_cases hge : ENNReal.ofReal T_star ≤ maximalDirichletLifespan Ω d F u₀
  · exact Or.inl ⟨maximalDirichletSolution Ω d F u₀,
      isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_le hΩ hd hF hT_star hge⟩
  · push Not at hge
    have hfin : maximalDirichletLifespan Ω d F u₀ < ⊤ := hge.trans ENNReal.ofReal_lt_top
    have hpos := maximalDirichletLifespan_pos hn hΩ hd hF hu₀_cont hu₀_bc
    let T := (maximalDirichletLifespan Ω d F u₀).toReal
    have hT_pos : 0 < T := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hT_lt : T < T_star := by
      have h1 : ENNReal.ofReal T < ENNReal.ofReal T_star := by
        rwa [ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hT_star).mp h1
    exact Or.inr ⟨T, ⟨hT_pos, hT_lt⟩, maximalDirichletSolution Ω d F u₀,
      isClassicalDirichletSystemSolutionOn_maximalDirichletSolution_of_lt_top
        hn hΩ hd hF hu₀_cont hu₀_bc hfin,
      maximalDirichletSolution_two_tendsto_atTop hn hΩ hd hF hu₀_cont hu₀_bc hfin⟩

/-- **Two-component Neumann horizon dichotomy**: for any target horizon `T_star > 0` (e.g.
`T_star = 1`), either there exists a classical 2-component Neumann solution on `[0, T_star)`, or
there exist `T ∈ Ioo 0 T_star` and a classical 2-component Neumann solution `u` on `[0, T)` such
that `lpNorm (u t · 0) ⊤ (volume.restrict Ω) + lpNorm (u t · 1) ⊤ (volume.restrict Ω) → +∞` as
`t → T⁻`. -/
@[megatheorem_corollary]
theorem exists_classical_neumann_two_or_blowUp_lt
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)} {T_star : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hT_star : 0 < T_star) :
    (∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T_star u) ∨
    (∃ T ∈ Ioo 0 T_star, ∃ u,
      IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u ∧
      Tendsto
        (fun t ↦ lpNorm (fun x ↦ u t x 0) ⊤ (volume.restrict Ω) +
          lpNorm (fun x ↦ u t x 1) ⊤ (volume.restrict Ω))
        (𝓝[<] T) atTop) := by
  by_cases hge : ENNReal.ofReal T_star ≤ maximalNeumannLifespan Ω d F u₀
  · exact Or.inl ⟨maximalNeumannSolution Ω d F u₀,
      isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_le hΩ hd hF hT_star hge⟩
  · push Not at hge
    have hfin : maximalNeumannLifespan Ω d F u₀ < ⊤ := hge.trans ENNReal.ofReal_lt_top
    have hpos := maximalNeumannLifespan_pos hn hΩ hd hF hu₀_cont
    let T := (maximalNeumannLifespan Ω d F u₀).toReal
    have hT_pos : 0 < T := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hT_lt : T < T_star := by
      have h1 : ENNReal.ofReal T < ENNReal.ofReal T_star := by
        rwa [ENNReal.ofReal_toReal hfin.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hT_star).mp h1
    exact Or.inr ⟨T, ⟨hT_pos, hT_lt⟩, maximalNeumannSolution Ω d F u₀,
      isClassicalNeumannSystemSolutionOn_maximalNeumannSolution_of_lt_top
        hn hΩ hd hF hu₀_cont hfin,
      maximalNeumannSolution_two_tendsto_atTop hn hΩ hd hF hu₀_cont hfin⟩

/-- **Direct two-component Dirichlet blow-up from an a priori lifespan bound**: if every classical
Dirichlet solution from `u₀` has lifespan `T < T_star` (`T_star > 0`), there exist
`T ∈ Ioo 0 T_star` and a classical Dirichlet solution `u` on `[0, T)` whose `L^∞(Ω)` norm sum
blows up as `t → T⁻`. -/
@[megatheorem_corollary]
theorem exists_classical_dirichlet_two_blowUp_of_lifespan_lt
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)} {T_star : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0)
    (hT_star : 0 < T_star)
    (hlifespan_lt : ∀ T u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u → T < T_star) :
    ∃ T ∈ Ioo 0 T_star, ∃ u,
      IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u ∧
      Tendsto
        (fun t ↦ lpNorm (fun x ↦ u t x 0) ⊤ (volume.restrict Ω) +
          lpNorm (fun x ↦ u t x 1) ⊤ (volume.restrict Ω))
        (𝓝[<] T) atTop := by
  rcases exists_classical_dirichlet_two_or_blowUp_lt hn hΩ hd hF hu₀_cont hu₀_bc hT_star with
    ⟨u, hu⟩ | hblow
  · exact absurd (hlifespan_lt T_star u hu) (lt_irrefl T_star)
  · exact hblow

/-- **Direct two-component Neumann blow-up from an a priori lifespan bound**: if every classical
Neumann solution from `u₀` has lifespan `T < T_star` (`T_star > 0`), there exist `T ∈ Ioo 0 T_star`
and a classical Neumann solution `u` on `[0, T)` whose `L^∞(Ω)` norm sum blows up as `t → T⁻`. -/
@[megatheorem_corollary]
theorem exists_classical_neumann_two_blowUp_of_lifespan_lt
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin 2 → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin 2 → ℝ)} {T_star : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hT_star : 0 < T_star)
    (hlifespan_lt : ∀ T u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u → T < T_star) :
    ∃ T ∈ Ioo 0 T_star, ∃ u,
      IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u ∧
      Tendsto
        (fun t ↦ lpNorm (fun x ↦ u t x 0) ⊤ (volume.restrict Ω) +
          lpNorm (fun x ↦ u t x 1) ⊤ (volume.restrict Ω))
        (𝓝[<] T) atTop := by
  rcases exists_classical_neumann_two_or_blowUp_lt hn hΩ hd hF hu₀_cont hT_star with
    ⟨u, hu⟩ | hblow
  · exact absurd (hlifespan_lt T_star u hu) (lt_irrefl T_star)
  · exact hblow

end TwoComponentSpecialization

end PaperLib.PDE

end
