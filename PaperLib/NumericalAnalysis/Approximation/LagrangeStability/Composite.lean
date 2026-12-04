/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.LagrangeStability.Uniform

/-!
# Local Piecewise Lagrange Interpolation on Composite Grids

Contiguous `(m + 1)`-node local stencils `Lagrange.stencilNodes` extracted from a composite grid
`grid : Fin (N + 1) → ℝ`, unconditional stencil covering of any grid point `t ∈ [grid 0, grid N]`
when `1 ≤ m ≤ N`, `N`-independent local `2 ^ m` Lebesgue and reconstruction stability, local
`O(h^{m+1})` and $L^2$-derivative error estimates, and panel-summed composite $L^2$ error bounds
(`O(h^{2m+2})`) with constants independent of the panel count `N`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Lagrange.stencilNodes`: contiguous `(m + 1)`-node local stencil extracted from `grid` starting
  at index `l` (clamped at `N`).

## Main results

* `Lagrange.stencilNodes_def`, `Lagrange.stencilNodes_apply`, `Lagrange.stencilNodes_apply_of_le`,
  `Lagrange.strictMono_stencilNodes`, `Lagrange.injective_stencilNodes`,
  `Lagrange.stencilNodes_mem_Icc`: basic evaluation, monotonicity, injectivity, and interval
  containment of local stencils.
* `Lagrange.exists_panel_mem_Icc`, `Lagrange.exists_stencil_mem_Icc`: unconditional panel and
  `(m + 1)`-node stencil covering of `[grid 0, grid N]` when `1 ≤ m ≤ N`.
* `Lagrange.lebesgueSum_stencilNodes_uniform_le`,
  `Lagrange.norm_nodalReconstruct_stencilNodes_uniform_le`: `N`-independent `2 ^ m` local Lebesgue
  and nodal reconstruction stability on uniform grids.
* `Lagrange.norm_sub_nodalReconstruct_stencilNodes_uniform_le`,
  `Lagrange.norm_sub_nodalReconstruct_stencilNodes_uniform_sq_le_integral_sq`,
  `Lagrange.sum_panel_integral_norm_sub_nodalReconstruct_uniform_sq_le`,
  `Lagrange.sum_panel_integral_norm_sub_nodalReconstruct_uniform_sq_le_integral_deriv_sq`: local
  pointwise, local $L^2$-derivative, and panel-summed composite $L^2$ error bounds.

## References

* A. Quarteroni, R. Sacco, and F. Saleri, *Numerical Mathematics*, 2nd ed., Springer, 2007, Ch. 8.
* E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, Ch. 6.
-/

public section

open MeasureTheory

namespace Lagrange

/-! ### Local piecewise Lagrange interpolation on composite grids -/

section LocalCompositeGrid

/-- Contiguous `(m + 1)`-node local stencil extracted from a grid `grid : Fin (N + 1) → ℝ`
starting at index `l` (clamped at `N`). -/
@[expose] def stencilNodes {N : ℕ} (grid : Fin (N + 1) → ℝ) (l m : ℕ) : Fin (m + 1) → ℝ :=
  fun j ↦ grid ⟨min (l + j.val) N, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Definitional characterization of `Lagrange.stencilNodes`. -/
theorem stencilNodes_def {N : ℕ} (grid : Fin (N + 1) → ℝ) (l m : ℕ) :
    stencilNodes grid l m =
      fun j ↦ grid ⟨min (l + j.val) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

/-- Evaluation of `Lagrange.stencilNodes` at stencil index `j : Fin (m + 1)`. -/
@[simp, grind =]
theorem stencilNodes_apply {N : ℕ} (grid : Fin (N + 1) → ℝ) (l m : ℕ) (j : Fin (m + 1)) :
    stencilNodes grid l m j =
      grid ⟨min (l + j.val) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

/-- When `l + m ≤ N`, `Lagrange.stencilNodes grid l m j` simplifies to `grid ⟨l + j.val, ...⟩`. -/
@[grind =]
theorem stencilNodes_apply_of_le {N l m : ℕ} (grid : Fin (N + 1) → ℝ) (hl : l + m ≤ N)
    (j : Fin (m + 1)) :
    stencilNodes grid l m j =
      grid ⟨l + j.val, Nat.lt_succ_of_le (le_trans (Nat.add_le_add_left
        (Nat.le_of_lt_succ j.isLt) l) hl)⟩ := by
  rw [stencilNodes_apply]
  congr 1
  ext
  exact min_eq_left (le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) l) hl)

/-- For a strictly increasing grid and `l + m ≤ N`, `Lagrange.stencilNodes` is strictly
increasing. -/
theorem strictMono_stencilNodes {N l m : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) (hl : l + m ≤ N) :
    StrictMono (stencilNodes grid l m) := fun i j hij ↦ by
  rw [stencilNodes_apply_of_le grid hl i, stencilNodes_apply_of_le grid hl j]
  exact hgrid (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hij l))

/-- For a strictly increasing grid and `l + m ≤ N`, `Lagrange.stencilNodes` is injective. -/
theorem injective_stencilNodes {N l m : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) (hl : l + m ≤ N) :
    Function.Injective (stencilNodes grid l m) :=
  (strictMono_stencilNodes hgrid hl).injective

/-- Every local stencil node lies in `[grid l, grid (l + m)]` when `grid` is strictly increasing
and `l + m ≤ N`. -/
theorem stencilNodes_mem_Icc {N l m : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) (hl : l + m ≤ N) (j : Fin (m + 1)) :
    stencilNodes grid l m j ∈
      Set.Icc (grid ⟨l, Nat.lt_succ_of_le (le_trans (Nat.le_add_right l m) hl)⟩)
        (grid ⟨l + m, Nat.lt_succ_of_le hl⟩) := by
  rw [stencilNodes_apply_of_le grid hl j]
  exact ⟨hgrid.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right l j.val)),
    hgrid.monotone (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) l))⟩

/-- Every point `t ∈ [grid 0, grid N]` on a strictly increasing grid with `1 ≤ N` lies in some
grid panel `[grid k, grid (k + 1)]`. -/
theorem exists_panel_mem_Icc {N : ℕ} (hN : 1 ≤ N) {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) {t : ℝ} (ht : t ∈ Set.Icc (grid 0) (grid (Fin.last N))) :
    ∃ k : ℕ, ∃ hk : k + 1 ≤ N,
      t ∈ Set.Icc (grid ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
        (grid ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
  induction N with
  | zero => exact absurd hN (by omega)
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, le_rfl, ht⟩
    · have ht_mid : t ≤ grid ⟨n, Nat.lt_succ_of_le (Nat.le_succ n)⟩ ∨
          grid ⟨n, Nat.lt_succ_of_le (Nat.le_succ n)⟩ ≤ t := le_total _ _
      rcases ht_mid with hle | hge
      · let grid' : Fin (n + 1) → ℝ := fun j ↦ grid (Fin.castSucc j)
        have hgrid' : StrictMono grid' := fun i j hij ↦ hgrid (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have ht' : t ∈ Set.Icc (grid' 0) (grid' (Fin.last n)) := ⟨ht.1, hle⟩
        obtain ⟨k, hk, hmem⟩ := ih (Nat.pos_of_ne_zero hn0) hgrid' ht'
        exact ⟨k, hk.trans (Nat.le_succ n), hmem⟩
      · exact ⟨n, le_rfl, hge, ht.2⟩

/-- Every point `t ∈ [grid 0, grid N]` on a strictly increasing grid with `1 ≤ m ≤ N` is covered
by a contiguous `(m + 1)`-node local stencil `[grid l, grid (l + m)]`. -/
theorem exists_stencil_mem_Icc {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) {t : ℝ} (ht : t ∈ Set.Icc (grid 0) (grid (Fin.last N))) :
    ∃ l : ℕ, ∃ hl : l + m ≤ N,
      t ∈ Set.Icc (grid ⟨l, Nat.lt_succ_of_le (le_trans (Nat.le_add_right l m) hl)⟩)
        (grid ⟨l + m, Nat.lt_succ_of_le hl⟩) := by
  obtain ⟨k, hk, ht_panel⟩ := exists_panel_mem_Icc (hm.trans hmN) hgrid ht
  refine ⟨min k (N - m), by omega, ?_, ?_⟩
  · exact (hgrid.monotone (Fin.mk_le_mk.mpr (min_le_left k (N - m)))).trans ht_panel.1
  · exact ht_panel.2.trans (hgrid.monotone (Fin.mk_le_mk.mpr (by omega)))

private lemma uniformGrid_stencil_eq {N l m : ℕ} {a b : ℝ} (hl : l + m ≤ N) (j : Fin (m + 1)) :
    stencilNodes (fun k : Fin (N + 1) ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))) l m j =
      (a + (l : ℝ) * ((b - a) / (N : ℝ))) + (j : ℝ) * ((b - a) / (N : ℝ)) := by
  rw [stencilNodes_apply_of_le _ hl j]
  simp only [Nat.cast_add]
  ring

private lemma uniformGrid_strictMono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) :
    StrictMono (fun k : Fin (N + 1) ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))) := fun i j hij ↦ by
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  dsimp only
  gcongr
  exact_mod_cast hij

private lemma uniformGrid_point_mem_Icc {N r : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) {a b : ℝ}
    (hab : a < b) :
    a + (r : ℝ) * ((b - a) / (N : ℝ)) ∈ Set.Icc a b := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN_pos
  refine ⟨by nlinarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r], ?_⟩
  have hr' : (r : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr
  calc a + (r : ℝ) * ((b - a) / (N : ℝ))
      ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
    _ = b := by field_simp [hN_pos.ne']; ring

private lemma uniformGrid_stencil_Icc_subset {N l m : ℕ} (hN : 1 ≤ N) (hl : l + m ≤ N) {a b : ℝ}
    (hab : a < b) :
    Set.Icc (a + (l : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ))) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc
    (uniformGrid_point_mem_Icc hN (le_trans (Nat.le_add_right l m) hl) hab).1
    (uniformGrid_point_mem_Icc hN hl hab).2

private lemma iteratedDerivWithin_Icc_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {a b xₗ xᵣ : ℝ} (hab : a < b) (hx : xₗ < xᵣ) (hsub : Set.Icc xₗ xᵣ ⊆ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc xₗ xᵣ) :
    iteratedDerivWithin (m + 1) f (Set.Icc xₗ xᵣ) s =
      iteratedDerivWithin (m + 1) f (Set.Icc a b) s :=
  congrArg (fun φ ↦ φ (fun _ ↦ 1))
    (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hx) (uniqueDiffOn_Icc hab) hf hs)

private lemma uniformGrid_panel_width {N : ℕ} (a b : ℝ) (k : Fin N) :
    (a + (k.succ : ℝ) * ((b - a) / (N : ℝ))) -
      (a + (k.castSucc : ℝ) * ((b - a) / (N : ℝ))) = (b - a) / (N : ℝ) := by
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma uniformGrid_panel_subset_stencil {N m : ℕ} {a b : ℝ} (hh_nn : 0 ≤ (b - a) / (N : ℝ))
    (hm : 1 ≤ m) (k : Fin N) :
    let grid : Fin (N + 1) → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (N : ℝ))
    Set.Icc (grid k.castSucc) (grid k.succ) ⊆
      Set.Icc (a + ((min k.val (N - m) : ℕ) : ℝ) * ((b - a) / (N : ℝ)))
        (a + (((min k.val (N - m) + m : ℕ) : ℝ)) * ((b - a) / (N : ℝ))) := by
  intro grid
  have hkN : k.val < N := k.isLt
  refine Set.Icc_subset_Icc ?_ ?_
  · dsimp [grid]
    gcongr
    exact_mod_cast min_le_left k.val (N - m)
  · dsimp [grid]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hh_nn)
    exact_mod_cast (by simp only [Fin.val_succ]; omega :
      (k.succ : ℕ) ≤ min k.val (N - m) + m)

private lemma intervalIntegrable_sub_nodalReconstruct_sq {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hN : 1 ≤ N) {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b)) (k : Fin N) :
    let grid : Fin (N + 1) → ℝ := fun j ↦ a + (j : ℝ) * ((b - a) / (N : ℝ))
    IntervalIntegrable
      (fun t ↦ ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
        (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2)
      volume (grid k.castSucc) (grid k.succ) := by
  intro grid
  have hkN : k.val < N := k.isLt
  have hx_le : grid k.castSucc ≤ grid k.succ :=
    (uniformGrid_strictMono hN hab).monotone (Fin.castSucc_le_succ k)
  have hsub_ab : Set.Icc (grid k.castSucc) (grid k.succ) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc
      (uniformGrid_point_mem_Icc hN hkN.le hab).1
      (by simpa [grid, Fin.val_succ] using (uniformGrid_point_mem_Icc hN hkN hab).2)
  exact (((hf.continuousOn.mono hsub_ab).sub
    (continuous_nodalReconstruct _ _).continuousOn).norm.pow 2).intervalIntegrable_of_Icc hx_le

/-- **Local Lebesgue stability on a composite uniform grid**: on any `(m + 1)`-node stencil of a
uniform grid on `[a, b]`, `Lagrange.lebesgueSum` is at most `2 ^ m`, independent of `N`. -/
theorem lebesgueSum_stencilNodes_uniform_le {N l m : ℕ} (hm : 1 ≤ m) (hl : l + m ≤ N)
    {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc (a + (l : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) :
    lebesgueSum (stencilNodes (fun k : Fin (N + 1) ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))) l m) t ≤
      (2 : ℝ) ^ m := by
  have hN : 1 ≤ N := hm.trans ((Nat.le_add_left m l).trans hl)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set xₗ : ℝ := a + (l : ℝ) * ((b - a) / (N : ℝ))
  set xᵣ : ℝ := a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ))
  have hx_lt : xₗ < xᵣ := by
    have hdiff : xᵣ - xₗ = (m : ℝ) * ((b - a) / (N : ℝ)) := by
      simp only [xₗ, xᵣ, Nat.cast_add]; ring
    linarith [mul_pos hm_pos hh_pos]
  have hst_eq : stencilNodes (fun k : Fin (N + 1) ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))) l m =
      fun j : Fin (m + 1) ↦ xₗ + (j : ℝ) * ((xᵣ - xₗ) / (m : ℝ)) := by
    ext j
    rw [uniformGrid_stencil_eq hl j]
    have hstep : (xᵣ - xₗ) / (m : ℝ) = (b - a) / (N : ℝ) := by
      simp only [xₗ, xᵣ, Nat.cast_add]
      field_simp [hm_pos.ne']
      ring
    rw [hstep]
  rw [hst_eq]
  exact lebesgueSum_uniformGrid_le hm hx_lt ht

/-- **Local `2 ^ m` reconstruction stability on a composite uniform grid**, independent of `N`. -/
theorem norm_nodalReconstruct_stencilNodes_uniform_le {N l m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : 1 ≤ m) (hl : l + m ≤ N)
    {a b t : ℝ} (hab : a < b) (v : Fin (m + 1) → E)
    (ht : t ∈ Set.Icc (a + (l : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) :
    ‖nodalReconstruct
        (stencilNodes (fun k : Fin (N + 1) ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))) l m) v t‖ ≤
      (2 : ℝ) ^ m * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) :=
  (norm_nodalReconstruct_le_lebesgueSum_mul_sup' _ v t).trans
    (mul_le_mul_of_nonneg_right (lebesgueSum_stencilNodes_uniform_le hm hl hab ht)
      (le_trans (norm_nonneg (v 0)) (Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ 0))))

/-- **Local `O(h^{m+1})` Lagrange error bound on a composite uniform grid**, with constant
independent of `N`. -/
theorem norm_sub_nodalReconstruct_stencilNodes_uniform_le {N l m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : 1 ≤ m) (hl : l + m ≤ N)
    {a b B t : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) s‖ ≤ B)
    (ht : t ∈ Set.Icc (a + (l : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) :
    let grid : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    ‖f t - nodalReconstruct (stencilNodes grid l m)
        (fun j ↦ f (stencilNodes grid l m j)) t‖ ≤
      B / ((m + 1).factorial : ℝ) * ((m : ℝ) * ((b - a) / (N : ℝ))) ^ (m + 1) := by
  intro grid
  have hN : 1 ≤ N := hm.trans ((Nat.le_add_left m l).trans hl)
  have hgrid_mono : StrictMono grid := uniformGrid_strictMono hN hab
  set xₗ : ℝ := grid ⟨l, Nat.lt_succ_of_le (le_trans (Nat.le_add_right l m) hl)⟩
  set xᵣ : ℝ := grid ⟨l + m, Nat.lt_succ_of_le hl⟩
  have hx_lt : xₗ < xᵣ := hgrid_mono (Fin.mk_lt_mk.mpr (by omega))
  have hsub_Icc : Set.Icc xₗ xᵣ ⊆ Set.Icc a b := uniformGrid_stencil_Icc_subset hN hl hab
  have hB_loc : ∀ s ∈ Set.Icc xₗ xᵣ,
      ‖iteratedDerivWithin (m + 1) f (Set.Icc xₗ xᵣ) s‖ ≤ B := fun s hs ↦ by
    rw [iteratedDerivWithin_Icc_congr hab hx_lt hsub_Icc hf hs]
    exact hB s (hsub_Icc hs)
  have hpow := norm_sub_nodalReconstruct_le_pow hx_lt (injective_stencilNodes hgrid_mono hl)
    (stencilNodes_mem_Icc hgrid_mono hl) (hf.mono hsub_Icc) hB_loc ht
  refine hpow.trans_eq ?_
  have hdiff : xᵣ - xₗ = (m : ℝ) * ((b - a) / (N : ℝ)) := by
    simp only [xₗ, xᵣ, grid, Nat.cast_add]; ring
  rw [hdiff]

/-- **Local $L^2$-derivative error bound on a composite uniform-grid stencil**: for `f` of class
`C^{m+1}` on `[a, b]` with values in a Banach space `E`, the squared pointwise error on the stencil
interval `[x_l, x_{l+m}]` is bounded by `((1 + 2^m)^2 (m h)^{2m+1} / ((2m+1) (m!)^2))` times
`∫_{x_l}^{x_{l+m}} ‖f^{(m+1)}‖^2`, independently of `N`. -/
theorem norm_sub_nodalReconstruct_stencilNodes_uniform_sq_le_integral_sq {N l m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hm : 1 ≤ m) (hl : l + m ≤ N)
    {a b t : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b))
    (ht : t ∈ Set.Icc (a + (l : ℝ) * ((b - a) / (N : ℝ)))
      (a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ)))) :
    let grid : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    let xₗ : ℝ := a + (l : ℝ) * ((b - a) / (N : ℝ))
    let xᵣ : ℝ := a + ((l + m : ℕ) : ℝ) * ((b - a) / (N : ℝ))
    ‖f t - nodalReconstruct (stencilNodes grid l m)
        (fun j ↦ f (stencilNodes grid l m j)) t‖ ^ 2 ≤
      (1 + (2 : ℝ) ^ m) ^ 2 *
        (((m : ℝ) * ((b - a) / (N : ℝ))) ^ (2 * m + 1) /
          ((2 * m + 1 : ℝ) * (m.factorial : ℝ) ^ 2)) *
        ∫ u in xₗ..xᵣ, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2 := by
  intro grid xₗ xᵣ
  have hN : 1 ≤ N := hm.trans ((Nat.le_add_left m l).trans hl)
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hgrid_mono : StrictMono grid := uniformGrid_strictMono hN hab
  have hx_lt : xₗ < xᵣ := by
    have hdiff : xᵣ - xₗ = (m : ℝ) * ((b - a) / (N : ℝ)) := by
      simp only [xₗ, xᵣ, Nat.cast_add]; ring
    linarith [mul_pos hm_pos hh_pos]
  have hsub_Icc : Set.Icc xₗ xᵣ ⊆ Set.Icc a b := uniformGrid_stencil_Icc_subset hN hl hab
  have hst_mem : ∀ j : Fin (m + 1), stencilNodes grid l m j ∈ Set.Icc xₗ xᵣ := fun j ↦ by
    simpa [xₗ, xᵣ, grid] using stencilNodes_mem_Icc hgrid_mono hl j
  have hbase := norm_sub_nodalReconstruct_sq_le_integral_deriv_sq hx_lt
    (injective_stencilNodes hgrid_mono hl) hst_mem (hf.mono hsub_Icc) ht
  have hleb := lebesgueSum_stencilNodes_uniform_le hm hl hab ht
  have hint_eq : ∫ u in xₗ..xᵣ, ‖iteratedDerivWithin (m + 1) f (Set.Icc xₗ xᵣ) u‖ ^ 2 =
      ∫ u in xₗ..xᵣ, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hx_lt.le] at hu
    rw [iteratedDerivWithin_Icc_congr hab hx_lt hsub_Icc hf hu]
  have hdiff : xᵣ - xₗ = (m : ℝ) * ((b - a) / (N : ℝ)) := by
    simp only [xₗ, xᵣ, Nat.cast_add]; ring
  have hint_nn : 0 ≤ ∫ u in xₗ..xᵣ, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hx_lt.le fun _ _ ↦ sq_nonneg _
  rw [hint_eq, hdiff] at hbase
  refine hbase.trans ?_
  gcongr
  linarith [lebesgueSum_nonneg (stencilNodes grid l m) t]

/-- **Composite-grid panel-summed $L^2$ error bound ($L^\infty$-derivative version)**:
summing local `(m + 1)`-node piecewise Lagrange errors over all `N` uniform panels of `[a, b]`
yields `O(h^{2m+2})` with constant independent of `N`. -/
theorem sum_panel_integral_norm_sub_nodalReconstruct_uniform_sq_le {N m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : 1 ≤ m) (hmN : m ≤ N)
    {a b B : ℝ} (hab : a < b) {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) s‖ ≤ B) :
    let grid : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    ∑ k : Fin N,
        ∫ t in (grid k.castSucc)..(grid k.succ),
          ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
            (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2 ≤
      (b - a) * ((m : ℝ) ^ (2 * m + 2) / ((m + 1).factorial : ℝ) ^ 2) *
        B ^ 2 * ((b - a) / (N : ℝ)) ^ (2 * m + 2) := by
  intro grid
  have hN : 1 ≤ N := hm.trans hmN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN_pos
  have hgrid_mono : StrictMono grid := uniformGrid_strictMono hN hab
  set C_pt : ℝ := B / ((m + 1).factorial : ℝ) * ((m : ℝ) * ((b - a) / (N : ℝ))) ^ (m + 1)
  -- Step 1: Bound the squared interpolation error integral on each panel `[x_k, x_{k+1}]`.
  have hpanel : ∀ k : Fin N,
      ∫ t in (grid k.castSucc)..(grid k.succ),
        ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
          (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2 ≤
        ((b - a) / (N : ℝ)) * C_pt ^ 2 := fun k ↦ by
    have hkN : k.val < N := k.isLt
    have hl : min k.val (N - m) + m ≤ N := by omega
    have hx_le : grid k.castSucc ≤ grid k.succ :=
      hgrid_mono.monotone (Fin.castSucc_le_succ k)
    have hsub_st := uniformGrid_panel_subset_stencil hh_pos.le hm k
    have hint_f := intervalIntegrable_sub_nodalReconstruct_sq hN hab hf k
    have hmono := intervalIntegral.integral_mono_on hx_le hint_f intervalIntegrable_const
      fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_nodalReconstruct_stencilNodes_uniform_le hm hl hab hf hB (hsub_st ht)) 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rwa [uniformGrid_panel_width a b k] at hmono
  -- Step 2: Sum the per-panel bounds across all `N` panels.
  calc ∑ k : Fin N,
        ∫ t in (grid k.castSucc)..(grid k.succ),
          ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
            (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2
      ≤ ∑ _k : Fin N, ((b - a) / (N : ℝ)) * C_pt ^ 2 := Finset.sum_le_sum fun k _ ↦ hpanel k
    _ = (N : ℝ) * (((b - a) / (N : ℝ)) * C_pt ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (b - a) * ((m : ℝ) ^ (2 * m + 2) / ((m + 1).factorial : ℝ) ^ 2) *
          B ^ 2 * ((b - a) / (N : ℝ)) ^ (2 * m + 2) := by
        simp only [C_pt, div_pow, mul_pow, ← pow_mul]
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        rw [show (m + 1) * 2 = 2 * m + 2 by ring]
        field_simp [hN_ne]

private lemma filter_stencil_card_le {N m r : ℕ} (hmN : m ≤ N) :
    (Finset.univ.filter (fun k : Fin N ↦ min k.val (N - m) ≤ r ∧ r < min k.val (N - m) + m)).card
      ≤ 2 * m := by
  let F := Finset.univ.filter
    (fun k : Fin N ↦ min k.val (N - m) ≤ r ∧ r < min k.val (N - m) + m)
  let G := (Finset.range N).filter (fun k ↦ min k (N - m) ≤ r ∧ r < min k (N - m) + m)
  have hcard_eq : F.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
    obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk1, hk2⟩
  have hsub : G ⊆ Finset.Ico (r + 1 - m) (r + 1) ∪ Finset.Ico (N - m + 1) N := fun k hk ↦ by
    obtain ⟨hkN, hk1, hk2⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_range] at hkN
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    by_cases hkn : k ≤ N - m
    · left
      rw [min_eq_left hkn] at hk1 hk2
      omega
    · right
      omega
  calc F.card ≤ G.card := hcard_eq
    _ ≤ (Finset.Ico (r + 1 - m) (r + 1) ∪ Finset.Ico (N - m + 1) N).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Ico (r + 1 - m) (r + 1)).card + (Finset.Ico (N - m + 1) N).card :=
        Finset.card_union_le _ _
    _ = (r + 1 - (r + 1 - m)) + (N - (N - m + 1)) := by simp [Nat.card_Ico]
    _ ≤ m + m := by omega
    _ = 2 * m := by ring

/-- **Composite-grid panel-summed $L^2$ error bound ($L^2$-derivative version)**:
summing local `(m + 1)`-node piecewise Lagrange errors over all `N` uniform panels of `[a, b]`
yields `O(h^{2m+2}) * ∫_a^b ‖f^{(m+1)}‖^2` with constant depending only on `m`, independent of `N`.
-/
theorem sum_panel_integral_norm_sub_nodalReconstruct_uniform_sq_le_integral_deriv_sq
    {N m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : 1 ≤ m) (hmN : m ≤ N) {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (m + 1) f (Set.Icc a b)) :
    let grid : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    ∑ k : Fin N,
        ∫ t in (grid k.castSucc)..(grid k.succ),
          ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
            (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2 ≤
      (2 * (m : ℝ) * (1 + (2 : ℝ) ^ m) ^ 2 * (m : ℝ) ^ (2 * m + 1) /
          ((2 * m + 1 : ℝ) * (m.factorial : ℝ) ^ 2)) *
        ((b - a) / (N : ℝ)) ^ (2 * m + 2) *
        ∫ u in a..b, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2 := by
  intro grid
  have hN : 1 ≤ N := hm.trans hmN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : (0 : ℝ) < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN_pos
  have hgrid_mono : StrictMono grid := uniformGrid_strictMono hN hab
  let g : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
  let D : ℝ → ℝ := fun u ↦ ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2
  have hD_cont : ContinuousOn D (Set.Icc a b) :=
    ((hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).norm.pow 2)
  have hD_int_panel : ∀ r < N, IntervalIntegrable D volume (g r) (g (r + 1)) := fun r hr ↦
    (hD_cont.mono (Set.Icc_subset_Icc
      (uniformGrid_point_mem_Icc hN hr.le hab).1
      (uniformGrid_point_mem_Icc hN hr hab).2)
    ).intervalIntegrable_of_Icc (by dsimp [g]; gcongr; exact_mod_cast Nat.le_succ r)
  have hD_nn_panel : ∀ r, 0 ≤ ∫ u in g r..g (r + 1), D u := fun r ↦
    intervalIntegral.integral_nonneg (by dsimp [g]; gcongr; exact_mod_cast Nat.le_succ r)
      fun _ _ ↦ sq_nonneg _
  set K₀ : ℝ := (1 + (2 : ℝ) ^ m) ^ 2 *
    (((m : ℝ) * ((b - a) / (N : ℝ))) ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (m.factorial : ℝ) ^ 2))
  -- Step 1: Bound each panel integral by `h * K₀` times the stencil's derivative-energy sum.
  have hpanel : ∀ k : Fin N,
      ∫ t in (grid k.castSucc)..(grid k.succ),
        ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
          (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2 ≤
        ((b - a) / (N : ℝ)) * K₀ *
          ∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
            ∫ u in g r..g (r + 1), D u := by
    intro k
    have hkN : k.val < N := k.isLt
    have hl : min k.val (N - m) + m ≤ N := by omega
    have hx_le : grid k.castSucc ≤ grid k.succ :=
      hgrid_mono.monotone (Fin.castSucc_le_succ k)
    have hsub_st := uniformGrid_panel_subset_stencil hh_pos.le hm k
    have hsplit_int : ∫ u in g (min k.val (N - m))..g (min k.val (N - m) + m), D u =
        ∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
          ∫ u in g r..g (r + 1), D u :=
      (intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_right _ m)
        fun r hr ↦ hD_int_panel r (lt_of_lt_of_le (Set.mem_Ico.mp hr).2 hl)).symm
    have hint_f := intervalIntegrable_sub_nodalReconstruct_sq hN hab hf k
    have hmono := intervalIntegral.integral_mono_on
      (g := fun _ ↦ K₀ * ∫ u in g (min k.val (N - m))..g (min k.val (N - m) + m), D u)
      hx_le hint_f intervalIntegrable_const fun t ht ↦
        (norm_sub_nodalReconstruct_stencilNodes_uniform_sq_le_integral_sq hm hl hab hf
          (hsub_st ht)).trans_eq (by simp only [g, K₀, D, Nat.cast_add])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rw [uniformGrid_panel_width a b k, hsplit_int] at hmono
    exact hmono.trans_eq (by ring)
  -- Step 2: Swap sums and count that each elementary panel belongs to at most `2 * m` stencils.
  have hsum_swap : ∑ k : Fin N,
      ∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
        ∫ u in g r..g (r + 1), D u ≤
      (2 * (m : ℝ)) * ∑ r ∈ Finset.range N, ∫ u in g r..g (r + 1), D u := by
    have hrewrite : ∀ k : Fin N,
        (∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
          ∫ u in g r..g (r + 1), D u) =
          ∑ r ∈ Finset.range N,
            if min k.val (N - m) ≤ r ∧ r < min k.val (N - m) + m then
              ∫ u in g r..g (r + 1), D u else 0 := fun k ↦ by
      have hkN : k.val < N := k.isLt
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext r; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h2 (by omega), h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl (fun k _ ↦ hrewrite k), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hD_nn_panel r)
    exact_mod_cast filter_stencil_card_le (N := N) (m := m) (r := r) hmN
  -- Step 3: Reassemble the elementary panel integrals into `∫_a^b D` and collect constants.
  have htotal : ∑ r ∈ Finset.range N, ∫ u in g r..g (r + 1), D u = ∫ u in a..b, D u := by
    have hg0 : g 0 = a := by simp [g]
    have hgN : g N = b := by dsimp [g]; field_simp [hN_pos.ne']; ring
    rw [← hg0, ← hgN]
    exact intervalIntegral.sum_integral_adjacent_intervals hD_int_panel
  have hK₀_nn : 0 ≤ K₀ := by simp only [K₀]; positivity
  calc ∑ k : Fin N,
        ∫ t in (grid k.castSucc)..(grid k.succ),
          ‖f t - nodalReconstruct (stencilNodes grid (min k.val (N - m)) m)
            (fun j ↦ f (stencilNodes grid (min k.val (N - m)) m j)) t‖ ^ 2
      ≤ ∑ k : Fin N, ((b - a) / (N : ℝ)) * K₀ *
          ∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
            ∫ u in g r..g (r + 1), D u :=
        Finset.sum_le_sum fun k _ ↦ hpanel k
    _ = ((b - a) / (N : ℝ)) * K₀ * ∑ k : Fin N,
          ∑ r ∈ Finset.Ico (min k.val (N - m)) (min k.val (N - m) + m),
            ∫ u in g r..g (r + 1), D u :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((b - a) / (N : ℝ)) * K₀ * ((2 * (m : ℝ)) * ∑ r ∈ Finset.range N,
          ∫ u in g r..g (r + 1), D u) :=
        mul_le_mul_of_nonneg_left hsum_swap (mul_nonneg hh_pos.le hK₀_nn)
    _ = (2 * (m : ℝ) * (1 + (2 : ℝ) ^ m) ^ 2 * (m : ℝ) ^ (2 * m + 1) /
          ((2 * m + 1 : ℝ) * (m.factorial : ℝ) ^ 2)) *
        ((b - a) / (N : ℝ)) ^ (2 * m + 2) *
        ∫ u in a..b, ‖iteratedDerivWithin (m + 1) f (Set.Icc a b) u‖ ^ 2 := by
        rw [htotal]
        simp only [K₀, D, mul_pow, pow_succ]
        ring

end LocalCompositeGrid

end Lagrange
