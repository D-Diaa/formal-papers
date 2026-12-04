/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.NagumoViability
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection

/-!
# Directional Vector-Field Projection onto Tangent Cones of Convex Sets

This module develops the directional vector-field projection
$\Pi_P(x, v) = \mathrm{proj}_{T_P(x)}(v)$ onto the Bouligand tangent cone
`tangentConeAt ℝ≥0 P x` of a closed convex subset `P` of a real Hilbert space `E`, built directly
on `GameTheory.hilbertProjection` and `ODE.convex_tangentConeAt_of_convex`:

1. **Directional vector-field projection (`PaperLib.Optimization.vectorFieldProj`)**:
   projection of a direction `v : E` onto the Bouligand tangent cone `tangentConeAt ℝ≥0 P x` via
   `GameTheory.hilbertProjection` (returning `0` when the cone is not nonempty complete convex),
   with `vectorFieldProj_eq_hilbertProjection`, tangent-cone membership, Moreau cone-projection
   variational characterization, orthogonality
   `⟪v - vectorFieldProj P x v, vectorFieldProj P x v⟫_ℝ = 0`,
   contractivity `‖vectorFieldProj P x v‖ ≤ ‖v‖`, full-space reduction `vectorFieldProj_univ`,
   stationary-point equivalence `vectorFieldProj_eq_zero_iff_inner_le_zero`, and the tangent +
   normal cone uniqueness characterization `vectorFieldProj_eq_of_mem_tangentConeAt_of_normal`.
2. **Zarantonello directional limit theorem and variational inequality**:
   proof that the right-sided difference quotient
   `δ ↦ δ⁻¹ • (GameTheory.hilbertProjection P _ _ _ (x + δ • v) - x)` converges along `𝓝[>] 0` to
   `vectorFieldProj P x v` (`tendsto_vectorFieldProj_nhdsGT_zero`), together with the fundamental
   projected-flow variational inequality
   `⟪v - vectorFieldProj P x v, y - x⟫_ℝ ≤ 0` and `⟪x - y, vectorFieldProj P x v - v⟫_ℝ ≤ 0` for
   all `y ∈ P`.
3. **Product-space splitting on `WithLp 2 (E₁ × E₂)`**:
   identification of `tangentConeAt ℝ≥0` for product convex sets in `WithLp 2 (E₁ × E₂)` and
   coordinatewise splitting of `vectorFieldProj` across Hilbert product factors.
4. **Nonnegative and positive Euclidean orthants and coordinatewise projection**:
   `PaperLib.Optimization.euclidNonnegOrthant`, `PaperLib.Optimization.euclidPosOrthant`,
   `PaperLib.Optimization.scalarPosProj`, `PaperLib.Optimization.posOrthantProj`, exact
   coordinatewise formula for `GameTheory.hilbertProjection` onto `euclidNonnegOrthant n`,
   identification `vectorFieldProj (euclidNonnegOrthant n) x v = posOrthantProj x v` for
   `x ∈ euclidNonnegOrthant n`, equilibrium complementarity characterization, and concrete boundary
   and interior witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Optimization.vectorFieldProj`, `PaperLib.Optimization.vectorFieldProj_def`,
  `PaperLib.Optimization.vectorFieldProj_eq_hilbertProjection`,
  `PaperLib.Optimization.vectorFieldProj_mem_tangentConeAt`,
  `PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero_of_mem_tangentConeAt`,
  `PaperLib.Optimization.inner_vectorFieldProj_sub_eq_zero`,
  `PaperLib.Optimization.norm_vectorFieldProj_le`,
  `PaperLib.Optimization.vectorFieldProj_zero`,
  `PaperLib.Optimization.vectorFieldProj_univ`,
  `PaperLib.Optimization.vectorFieldProj_eq_of_mem_tangentConeAt_of_normal`.
- `PaperLib.Optimization.tendsto_vectorFieldProj_nhdsGT_zero`,
  `PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero`,
  `PaperLib.Optimization.inner_sub_vectorFieldProj_le_zero'`,
  `PaperLib.Optimization.vectorFieldProj_eq_zero_iff_inner_le_zero`.
- `PaperLib.Optimization.tangentConeAt_prod_withLp_eq`,
  `PaperLib.Optimization.vectorFieldProj_prod_withLp_eq`,
  `PaperLib.Optimization.vectorFieldProj_prod_withLp_fst`,
  `PaperLib.Optimization.vectorFieldProj_prod_withLp_snd`.
- `PaperLib.Optimization.euclidNonnegOrthant`,
  `PaperLib.Optimization.euclidNonnegOrthant_def`,
  `PaperLib.Optimization.mem_euclidNonnegOrthant_iff`,
  `PaperLib.Optimization.zero_mem_euclidNonnegOrthant`,
  `PaperLib.Optimization.nonempty_euclidNonnegOrthant`,
  `PaperLib.Optimization.isClosed_euclidNonnegOrthant`,
  `PaperLib.Optimization.convex_euclidNonnegOrthant`,
  `PaperLib.Optimization.euclidPosOrthant`, `PaperLib.Optimization.euclidPosOrthant_def`,
  `PaperLib.Optimization.mem_euclidPosOrthant_iff`,
  `PaperLib.Optimization.isOpen_euclidPosOrthant`,
  `PaperLib.Optimization.convex_euclidPosOrthant`,
  `PaperLib.Optimization.euclidPosOrthant_subset_euclidNonnegOrthant`,
  `PaperLib.Optimization.scalarPosProj`, `PaperLib.Optimization.scalarPosProj_def`,
  `PaperLib.Optimization.scalarPosProj_of_pos`, `PaperLib.Optimization.scalarPosProj_of_nonpos`,
  `PaperLib.Optimization.scalarPosProj_of_nonneg`,
  `PaperLib.Optimization.scalarPosProj_of_nonpos_of_neg`,
  `PaperLib.Optimization.posOrthantProj`, `PaperLib.Optimization.posOrthantProj_def`,
  `PaperLib.Optimization.posOrthantProj_apply`,
  `PaperLib.Optimization.hilbertProjection_euclidNonnegOrthant_apply`,
  `PaperLib.Optimization.vectorFieldProj_euclidNonnegOrthant_eq`,
  `PaperLib.Optimization.posOrthantProj_eq_zero_iff`.

## References

* Paul Dupuis and Anna Nagurney, *Dynamical systems and variational inequalities*,
  Annals of Operations Research (1993), https://doi.org/10.1007/bf02073589.
* Anna Nagurney and Ding Zhang, *Projected Dynamical Systems and Variational Inequalities with
  Applications*, Springer, 1996, https://doi.org/10.1007/978-1-4615-2301-7.
* R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Springer, 1998,
  https://doi.org/10.1007/978-3-642-02431-3.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Springer, 2017, https://doi.org/10.1007/978-3-319-48311-5.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace PaperLib.Optimization

/-! ### Directional Vector-Field Projection on Hilbert Spaces -/

section VectorFieldProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional vector-field projection $\Pi_P(x, v)$ of a vector `v : E` onto the Bouligand
tangent cone `tangentConeAt ℝ≥0 P x`, defined via `GameTheory.hilbertProjection` whenever
`tangentConeAt ℝ≥0 P x` is nonempty, complete, and convex (and defaulting to `0` otherwise). -/
@[expose] noncomputable def vectorFieldProj (P : Set E) (x v : E) : E := by
  classical
  exact
    if h :
        (tangentConeAt ℝ≥0 P x).Nonempty ∧
          IsComplete (tangentConeAt ℝ≥0 P x) ∧
          Convex ℝ (tangentConeAt ℝ≥0 P x) then
      GameTheory.hilbertProjection (tangentConeAt ℝ≥0 P x) h.1 h.2.1 h.2.2 v
    else 0

/-- Definitional unfolding of `PaperLib.Optimization.vectorFieldProj`. -/
theorem vectorFieldProj_def (P : Set E) (x v : E) :
    vectorFieldProj P x v =
      (by
        classical
        exact
          if h :
              (tangentConeAt ℝ≥0 P x).Nonempty ∧
                IsComplete (tangentConeAt ℝ≥0 P x) ∧
                Convex ℝ (tangentConeAt ℝ≥0 P x) then
            GameTheory.hilbertProjection (tangentConeAt ℝ≥0 P x) h.1 h.2.1 h.2.2 v
          else 0) :=
  rfl

private lemma tangentConeAt_nonempty_of_mem {P : Set E} {x : E} (hx : x ∈ P) :
    (tangentConeAt ℝ≥0 P x).Nonempty :=
  ⟨0, zero_mem_tangentConeAt (subset_closure hx)⟩

private lemma tangentConeAt_isComplete [CompleteSpace E] (P : Set E) (x : E) :
    IsComplete (tangentConeAt ℝ≥0 P x) :=
  (ODE.isClosed_tangentConeAt P x).isComplete

/-- Identification of `PaperLib.Optimization.vectorFieldProj` with `GameTheory.hilbertProjection`
onto `tangentConeAt ℝ≥0 P x` when `P` is convex and `x ∈ P`. -/
theorem vectorFieldProj_eq_hilbertProjection [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) :
    vectorFieldProj P x v =
      GameTheory.hilbertProjection (tangentConeAt ℝ≥0 P x)
        ⟨0, zero_mem_tangentConeAt (subset_closure hx)⟩
        (ODE.isClosed_tangentConeAt P x).isComplete
        (ODE.convex_tangentConeAt_of_convex hconv hx) v := by
  classical
  have h :
      (tangentConeAt ℝ≥0 P x).Nonempty ∧
        IsComplete (tangentConeAt ℝ≥0 P x) ∧
        Convex ℝ (tangentConeAt ℝ≥0 P x) :=
    ⟨tangentConeAt_nonempty_of_mem hx, tangentConeAt_isComplete P x,
      ODE.convex_tangentConeAt_of_convex hconv hx⟩
  rw [vectorFieldProj_def, dite_eq_left h]

/-- For a convex set `P` and `x ∈ P` in a real Hilbert space, `vectorFieldProj P x v` belongs to
the Bouligand tangent cone `tangentConeAt ℝ≥0 P x`. -/
theorem vectorFieldProj_mem_tangentConeAt [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) :
    vectorFieldProj P x v ∈ tangentConeAt ℝ≥0 P x := by
  rw [vectorFieldProj_eq_hilbertProjection hconv hx]
  exact GameTheory.hilbertProjection_mem _ _ _ _ v

/-- **Moreau cone-projection orthogonality**: for a convex set `P` and `x ∈ P` in a real Hilbert
space, `⟪v - vectorFieldProj P x v, vectorFieldProj P x v⟫_ℝ = 0`. -/
theorem inner_vectorFieldProj_sub_eq_zero [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) :
    ⟪v - vectorFieldProj P x v, vectorFieldProj P x v⟫_ℝ = 0 := by
  set T := tangentConeAt ℝ≥0 P x
  set w := vectorFieldProj P x v
  have hne : T.Nonempty := tangentConeAt_nonempty_of_mem hx
  have hcomp : IsComplete T := tangentConeAt_isComplete P x
  have hTconv : Convex ℝ T := ODE.convex_tangentConeAt_of_convex hconv hx
  have hw_eq : w = GameTheory.hilbertProjection T hne hcomp hTconv v :=
    vectorFieldProj_eq_hilbertProjection hconv hx v
  have hw_mem : GameTheory.hilbertProjection T hne hcomp hTconv v ∈ T :=
    GameTheory.hilbertProjection_mem T hne hcomp hTconv v
  have h0 : ⟪v - w, (0 : E) - w⟫_ℝ ≤ 0 := by
    rw [hw_eq]
    exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hTconv v
      (zero_mem_tangentConeAt (subset_closure hx))
  have h2 : ⟪v - w, (2 : ℝ≥0) • w - w⟫_ℝ ≤ 0 := by
    rw [hw_eq]
    exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hTconv v
      (ODE.smul_mem_tangentConeAt hw_mem 2)
  have h0' : -⟪v - w, w⟫_ℝ ≤ 0 := by simpa only [zero_sub, inner_neg_right] using h0
  have h2w : (2 : ℝ≥0) • w - w = w := by
    change (2 : ℝ) • w - w = w
    rw [two_smul, add_sub_cancel_right]
  rw [h2w] at h2
  linarith

/-- **Moreau cone-projection inequality**: for a convex set `P` and `x ∈ P` in a real Hilbert
space, `⟪v - vectorFieldProj P x v, w⟫_ℝ ≤ 0` for every tangent vector
`w ∈ tangentConeAt ℝ≥0 P x`. -/
theorem inner_sub_vectorFieldProj_le_zero_of_mem_tangentConeAt [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) {w : E}
    (hw : w ∈ tangentConeAt ℝ≥0 P x) :
    ⟪v - vectorFieldProj P x v, w⟫_ℝ ≤ 0 := by
  have hvi : ⟪v - vectorFieldProj P x v, w - vectorFieldProj P x v⟫_ℝ ≤ 0 := by
    rw [vectorFieldProj_eq_hilbertProjection hconv hx]
    exact GameTheory.inner_hilbertProjection_le_zero
      (tangentConeAt_nonempty_of_mem hx) (tangentConeAt_isComplete P x)
      (ODE.convex_tangentConeAt_of_convex hconv hx) v hw
  rw [inner_sub_right, inner_vectorFieldProj_sub_eq_zero hconv hx v, sub_zero] at hvi
  exact hvi

/-- Contractivity of `PaperLib.Optimization.vectorFieldProj`: `‖vectorFieldProj P x v‖ ≤ ‖v‖` for
any convex `P` and `x ∈ P` in a real Hilbert space. -/
theorem norm_vectorFieldProj_le [CompleteSpace E] {P : Set E} (hconv : Convex ℝ P) {x : E}
    (hx : x ∈ P) (v : E) : ‖vectorFieldProj P x v‖ ≤ ‖v‖ := by
  have horth := inner_vectorFieldProj_sub_eq_zero hconv hx v
  have hsq : ‖vectorFieldProj P x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hexp : ‖v‖ ^ 2 =
        ‖v - vectorFieldProj P x v‖ ^ 2 + ‖vectorFieldProj P x v‖ ^ 2 := by
      have hv : v = (v - vectorFieldProj P x v) + vectorFieldProj P x v := by abel
      conv_lhs => rw [hv]
      rw [norm_add_sq_real, horth]
      ring
    linarith [sq_nonneg ‖v - vectorFieldProj P x v‖]
  nlinarith [norm_nonneg (vectorFieldProj P x v), norm_nonneg v]

/-- For a convex set `P` and `x ∈ P` in a real Hilbert space, projecting `0` gives `0`. -/
@[simp]
theorem vectorFieldProj_zero [CompleteSpace E] {P : Set E} (hconv : Convex ℝ P) {x : E}
    (hx : x ∈ P) : vectorFieldProj P x 0 = 0 := by
  rw [vectorFieldProj_eq_hilbertProjection hconv hx]
  exact GameTheory.hilbertProjection_eq_self _ _ _ (zero_mem_tangentConeAt (subset_closure hx))

/-- On the entire Hilbert space `Set.univ`, `vectorFieldProj Set.univ x v = v`. -/
@[simp]
theorem vectorFieldProj_univ [CompleteSpace E] (x v : E) :
    vectorFieldProj Set.univ x v = v := by
  rw [vectorFieldProj_eq_hilbertProjection convex_univ (Set.mem_univ x)]
  exact GameTheory.hilbertProjection_eq_self _ _ _ (by rw [tangentConeAt_univ]; trivial)

/-- **Variational inequality for `vectorFieldProj`**: for a convex set `P` and `x, y ∈ P` in a
real Hilbert space, `⟪v - vectorFieldProj P x v, y - x⟫_ℝ ≤ 0`. -/
theorem inner_sub_vectorFieldProj_le_zero [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x y : E} (hx : x ∈ P) (hy : y ∈ P) (v : E) :
    ⟪v - vectorFieldProj P x v, y - x⟫_ℝ ≤ 0 :=
  inner_sub_vectorFieldProj_le_zero_of_mem_tangentConeAt hconv hx v
    (ODE.sub_mem_tangentConeAt_of_convex hconv hx hy)

/-- Symmetric form of the variational inequality for `vectorFieldProj`:
`⟪x - y, vectorFieldProj P x v - v⟫_ℝ ≤ 0` for `x, y ∈ P` when `P` is convex. -/
theorem inner_sub_vectorFieldProj_le_zero' [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x y : E} (hx : x ∈ P) (hy : y ∈ P) (v : E) :
    ⟪x - y, vectorFieldProj P x v - v⟫_ℝ ≤ 0 := by
  have h := inner_sub_vectorFieldProj_le_zero hconv hx hy v
  have h1 : x - y = -(y - x) := by abel
  have h2 : vectorFieldProj P x v - v = -(v - vectorFieldProj P x v) := by abel
  rw [h1, h2, inner_neg_neg, real_inner_comm]
  exact h

private lemma inner_le_zero_of_mem_tangentConeAt_of_forall_mem {P : Set E} {x u w : E}
    (hnorm : ∀ y ∈ P, ⟪u, y - x⟫_ℝ ≤ 0) (hw : w ∈ tangentConeAt ℝ≥0 P x) :
    ⟪u, w⟫_ℝ ≤ 0 := by
  rcases ODE.mem_tangentConeAt_nnreal_iff_seq.mp hw with ⟨h, y, hh_pos, _, hyP, hlim⟩
  have hcont : Tendsto (fun k ↦ ⟪u, (h k)⁻¹ • (y k - x)⟫_ℝ) atTop (𝓝 ⟪u, w⟫_ℝ) :=
    tendsto_const_nhds.inner hlim
  refine le_of_tendsto' hcont fun k ↦ ?_
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hh_pos k).le) (hnorm (y k) (hyP k))

/-- **Stationary-point equivalence**: for a convex set `P` and `x ∈ P` in a real Hilbert space,
`vectorFieldProj P x v = 0` if and only if `v` lies in the normal cone to `P` at `x`, i.e.,
`∀ y ∈ P, ⟪v, y - x⟫_ℝ ≤ 0`. -/
theorem vectorFieldProj_eq_zero_iff_inner_le_zero [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) :
    vectorFieldProj P x v = 0 ↔ ∀ y ∈ P, ⟪v, y - x⟫_ℝ ≤ 0 := by
  constructor
  · intro h0 y hy
    simpa only [h0, sub_zero] using inner_sub_vectorFieldProj_le_zero hconv hx hy v
  · intro hnorm
    symm
    rw [vectorFieldProj_eq_hilbertProjection hconv hx]
    refine (GameTheory.eq_hilbertProjection_iff _ _ _).mpr
      ⟨zero_mem_tangentConeAt (subset_closure hx), fun w hw ↦ ?_⟩
    simpa only [sub_zero] using inner_le_zero_of_mem_tangentConeAt_of_forall_mem hnorm hw

/-- **Tangent + normal cone uniqueness characterization**: if `P` is convex, `x ∈ P`,
`w ∈ tangentConeAt ℝ≥0 P x`, `v - w` lies in the normal cone to `P` at `x`
(`∀ y ∈ P, ⟪v - w, y - x⟫_ℝ ≤ 0`), and `⟪v - w, w⟫_ℝ = 0`, then `w = vectorFieldProj P x v`. -/
theorem vectorFieldProj_eq_of_mem_tangentConeAt_of_normal [CompleteSpace E] {P : Set E}
    (hconv : Convex ℝ P) {x v w : E} (hx : x ∈ P)
    (hw : w ∈ tangentConeAt ℝ≥0 P x)
    (hnorm : ∀ y ∈ P, ⟪v - w, y - x⟫_ℝ ≤ 0)
    (horth : ⟪v - w, w⟫_ℝ = 0) :
    w = vectorFieldProj P x v := by
  rw [vectorFieldProj_eq_hilbertProjection hconv hx]
  refine (GameTheory.eq_hilbertProjection_iff _ _ _).mpr ⟨hw, fun u hu ↦ ?_⟩
  rw [inner_sub_right, horth, sub_zero]
  exact inner_le_zero_of_mem_tangentConeAt_of_forall_mem hnorm hu

/-! ### Zarantonello's Directional Limit Theorem -/

private lemma eventually_norm_diffQuot_sub_le [CompleteSpace E] {P : Set E}
    (hcl : IsClosed P) (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E)
    {c : ℝ} (hc : 0 ≤ c) {y : E} (hy : y ∈ P) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ‖δ⁻¹ • (GameTheory.hilbertProjection P ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v) - x) - v‖ ≤
        ‖c • (y - x) - v‖ := by
  have h_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ * c ≤ 1 := by
    rw [eventually_nhdsWithin_iff]
    have hcont : ContinuousAt (fun δ : ℝ ↦ δ * c) 0 :=
      (continuous_id.mul continuous_const).continuousAt
    have hlt : ∀ᶠ δ : ℝ in 𝓝 0, δ * c < 1 := by
      simpa using hcont.tendsto.eventually (gt_mem_nhds (by simp : (0 : ℝ) * c < 1))
    filter_upwards [hlt] with δ hδ1 hδ0
    exact ⟨hδ0, hδ1.le⟩
  filter_upwards [h_ev] with δ ⟨hδ_pos, hδc⟩
  have hmem : x + (δ * c) • (y - x) ∈ P := by
    have heq : x + (δ * c) • (y - x) = (1 - δ * c) • x + (δ * c) • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hconv hx hy (sub_nonneg.mpr hδc) (mul_nonneg hδ_pos.le hc) (sub_add_cancel 1 _)
  set p := GameTheory.hilbertProjection P ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v)
  have hproj : ‖p - (x + δ • v)‖ ≤ ‖(x + (δ * c) • (y - x)) - (x + δ • v)‖ := by
    have hpyth := MonotoneEquation.norm_hilbertProjection_sub_sq_add_le
      ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v) hmem
    have hsq : ‖(x + δ • v) - p‖ ^ 2 ≤ ‖(x + δ • v) - (x + (δ * c) • (y - x))‖ ^ 2 := by
      linarith [sq_nonneg ‖p - (x + (δ * c) • (y - x))‖]
    rw [norm_sub_rev (x + δ • v) p, norm_sub_rev (x + δ • v)] at hsq
    nlinarith [norm_nonneg (p - (x + δ • v)),
      norm_nonneg ((x + (δ * c) • (y - x)) - (x + δ • v))]
  have hscale :
      ‖δ⁻¹ • (p - (x + δ • v))‖ ≤ ‖δ⁻¹ • ((x + (δ * c) • (y - x)) - (x + δ • v))‖ := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hδ_pos.le),
      norm_smul_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    exact mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr hδ_pos.le)
  have hlhs : δ⁻¹ • (p - (x + δ • v)) = δ⁻¹ • (p - x) - v := by
    rw [sub_add_eq_sub_sub, smul_sub, inv_smul_smul₀ hδ_pos.ne']
  have hrhs : δ⁻¹ • ((x + (δ * c) • (y - x)) - (x + δ • v)) = c • (y - x) - v := by
    have hsub : (x + (δ * c) • (y - x)) - (x + δ • v) = δ • (c • (y - x) - v) := by
      rw [mul_smul, smul_sub δ]
      abel
    rw [hsub, inv_smul_smul₀ hδ_pos.ne']
  rwa [hlhs, hrhs] at hscale

/-- **Zarantonello's directional limit theorem**: for a closed convex set `P` in a real Hilbert
space, `x ∈ P`, and `v : E`, the right-sided difference quotient
`δ ↦ δ⁻¹ • (GameTheory.hilbertProjection P _ _ _ (x + δ • v) - x)` converges along `𝓝[>] 0` to
`vectorFieldProj P x v`. -/
theorem tendsto_vectorFieldProj_nhdsGT_zero [CompleteSpace E] {P : Set E}
    (hcl : IsClosed P) (hconv : Convex ℝ P) {x : E} (hx : x ∈ P) (v : E) :
    Tendsto
      (fun δ : ℝ ↦
        δ⁻¹ • (GameTheory.hilbertProjection P ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v) - x))
      (𝓝[>] 0) (𝓝 (vectorFieldProj P x v)) := by
  set T := tangentConeAt ℝ≥0 P x
  set w := vectorFieldProj P x v
  have hne : T.Nonempty := tangentConeAt_nonempty_of_mem hx
  have hcomp : IsComplete T := tangentConeAt_isComplete P x
  have hTconv : Convex ℝ T := ODE.convex_tangentConeAt_of_convex hconv hx
  have hw_eq : w = GameTheory.hilbertProjection T hne hcomp hTconv v :=
    vectorFieldProj_eq_hilbertProjection hconv hx v
  have hw_mem : w ∈ T := vectorFieldProj_mem_tangentConeAt hconv hx v
  rcases ODE.mem_tangentConeAt_nnreal_iff_seq.mp hw_mem with ⟨h, y, hh_pos, _, hyP, hlim⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsq_lim :
      Tendsto (fun k ↦ ‖(h k)⁻¹ • (y k - x) - v‖ ^ 2) atTop (𝓝 (‖w - v‖ ^ 2)) :=
    ((hlim.sub tendsto_const_nhds).norm).pow 2
  rcases (hsq_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (sq_pos_of_pos hε)))).exists with
    ⟨k, hk_lt⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_norm_diffQuot_sub_le hcl hconv hx v (inv_nonneg.mpr (hh_pos k).le) (hyP k)] with
      δ hδ_pos hδ_le
  set q := δ⁻¹ • (GameTheory.hilbertProjection P ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v) - x)
  have hq_mem : q ∈ T := by
    have hmemP := GameTheory.hilbertProjection_mem P ⟨x, hx⟩ hcl.isComplete hconv (x + δ • v)
    have hsmul := ODE.smul_mem_tangentConeAt (ODE.sub_mem_tangentConeAt_of_convex hconv hx hmemP)
      ⟨δ⁻¹, inv_nonneg.mpr (Set.mem_Ioi.mp hδ_pos).le⟩
    exact hsmul
  have hpyth : ‖w - q‖ ^ 2 + ‖v - w‖ ^ 2 ≤ ‖v - q‖ ^ 2 := by
    rw [hw_eq]
    exact MonotoneEquation.norm_hilbertProjection_sub_sq_add_le hne hcomp hTconv v hq_mem
  have hq_sq : ‖q - v‖ ^ 2 ≤ ‖(h k)⁻¹ • (y k - x) - v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hδ_le 2
  rw [norm_sub_rev w q, norm_sub_rev v w, norm_sub_rev v q] at hpyth
  have hdist_sq : ‖q - w‖ ^ 2 < ε ^ 2 := by linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (q - w), hdist_sq]

end VectorFieldProj

/-! ### Product-Space Splitting on `WithLp 2 (E₁ × E₂)` -/

section ProductSplitting

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The Bouligand tangent cone of a product of convex sets `P₁`, `P₂` in the Hilbert product
`WithLp 2 (E₁ × E₂)` at `z` (`z.fst ∈ P₁`, `z.snd ∈ P₂`) is the product of the factor tangent
cones. -/
theorem tangentConeAt_prod_withLp_eq {P₁ : Set E₁} {P₂ : Set E₂}
    (hP₁ : Convex ℝ P₁) (hP₂ : Convex ℝ P₂) {z : WithLp 2 (E₁ × E₂)}
    (hz₁ : z.fst ∈ P₁) (hz₂ : z.snd ∈ P₂) :
    tangentConeAt ℝ≥0 {w : WithLp 2 (E₁ × E₂) | w.fst ∈ P₁ ∧ w.snd ∈ P₂} z =
      {u : WithLp 2 (E₁ × E₂) |
        u.fst ∈ tangentConeAt ℝ≥0 P₁ z.fst ∧ u.snd ∈ tangentConeAt ℝ≥0 P₂ z.snd} := by
  set P : Set (WithLp 2 (E₁ × E₂)) := {w | w.fst ∈ P₁ ∧ w.snd ∈ P₂}
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    rcases ODE.mem_tangentConeAt_nnreal_iff_seq.mp hu with ⟨h, y, hh_pos, hh0, hyP, hlim⟩
    have hfst_cont : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ w.fst) :=
      (WithLp.fstL 2 ℝ E₁ E₂).continuous
    have hsnd_cont : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ w.snd) :=
      (WithLp.sndL 2 ℝ E₁ E₂).continuous
    refine ⟨ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
      ⟨h, fun k ↦ (y k).fst, hh_pos, hh0, fun k ↦ (hyP k).1, ?_⟩,
      ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
      ⟨h, fun k ↦ (y k).snd, hh_pos, hh0, fun k ↦ (hyP k).2, ?_⟩⟩
    · exact ((hfst_cont.tendsto u).comp hlim).congr fun _ ↦ rfl
    · exact ((hsnd_cont.tendsto u).comp hlim).congr fun _ ↦ rfl
  · rintro ⟨hu₁, hu₂⟩
    rw [ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hP₁ hz₁] at hu₁
    rw [ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hP₂ hz₂] at hu₂
    have hP_conv : Convex ℝ P := by
      rintro w₁ ⟨hw₁₁, hw₁₂⟩ w₂ ⟨hw₂₁, hw₂₂⟩ a b ha hb hab
      exact ⟨hP₁ hw₁₁ hw₂₁ ha hb hab, hP₂ hw₁₂ hw₂₂ ha hb hab⟩
    rw [ODE.mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hP_conv ⟨hz₁, hz₂⟩]
    refine squeeze_zero'
      (by filter_upwards [self_mem_nhdsWithin] with h hh
          exact div_nonneg Metric.infDist_nonneg (Set.mem_Ioi.mp hh).le)
      (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_pos : 0 < h := Set.mem_Ioi.mp hh
        have hinf : Metric.infDist (z + h • u) P ≤
            Metric.infDist (z.fst + h • u.fst) P₁ + Metric.infDist (z.snd + h • u.snd) P₂ := by
          refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          rcases (Metric.infDist_lt_iff ⟨z.fst, hz₁⟩).mp
              (lt_add_of_pos_right (Metric.infDist (z.fst + h • u.fst) P₁) (half_pos hδ)) with
            ⟨y₁, hy₁, hdy₁⟩
          rcases (Metric.infDist_lt_iff ⟨z.snd, hz₂⟩).mp
              (lt_add_of_pos_right (Metric.infDist (z.snd + h • u.snd) P₂) (half_pos hδ)) with
            ⟨y₂, hy₂, hdy₂⟩
          have hmem : WithLp.toLp 2 (y₁, y₂) ∈ P := ⟨hy₁, hy₂⟩
          have hdist_le : dist (z + h • u) (WithLp.toLp 2 (y₁, y₂)) ≤
              dist (z.fst + h • u.fst) y₁ + dist (z.snd + h • u.snd) y₂ := by
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
            have hsq : ‖(z + h • u) - WithLp.toLp 2 (y₁, y₂)‖ ^ 2 =
                ‖z.fst + h • u.fst - y₁‖ ^ 2 + ‖z.snd + h • u.snd - y₂‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2]
              rfl
            nlinarith [norm_nonneg ((z + h • u) - WithLp.toLp 2 (y₁, y₂)),
              norm_nonneg (z.fst + h • u.fst - y₁), norm_nonneg (z.snd + h • u.snd - y₂)]
          have hle := (Metric.infDist_le_dist_of_mem hmem).trans hdist_le
          linarith
        simpa only [add_div] using div_le_div_of_nonneg_right hinf hh_pos.le)
      (by simpa only [add_zero] using hu₁.add hu₂)

/-- Product-space splitting of `vectorFieldProj` on `WithLp 2 (E₁ × E₂)` for a product of convex
sets `P₁`, `P₂`. -/
theorem vectorFieldProj_prod_withLp_eq [CompleteSpace E₁] [CompleteSpace E₂]
    {P₁ : Set E₁} {P₂ : Set E₂} (hP₁ : Convex ℝ P₁) (hP₂ : Convex ℝ P₂)
    {z : WithLp 2 (E₁ × E₂)} (hz₁ : z.fst ∈ P₁) (hz₂ : z.snd ∈ P₂)
    (v : WithLp 2 (E₁ × E₂)) :
    vectorFieldProj {w : WithLp 2 (E₁ × E₂) | w.fst ∈ P₁ ∧ w.snd ∈ P₂} z v =
      WithLp.toLp 2 (vectorFieldProj P₁ z.fst v.fst, vectorFieldProj P₂ z.snd v.snd) := by
  set P : Set (WithLp 2 (E₁ × E₂)) := {w | w.fst ∈ P₁ ∧ w.snd ∈ P₂}
  have hP_conv : Convex ℝ P := by
    rintro w₁ ⟨hw₁₁, hw₁₂⟩ w₂ ⟨hw₂₁, hw₂₂⟩ a b ha hb hab
    exact ⟨hP₁ hw₁₁ hw₂₁ ha hb hab, hP₂ hw₁₂ hw₂₂ ha hb hab⟩
  symm
  refine vectorFieldProj_eq_of_mem_tangentConeAt_of_normal hP_conv ⟨hz₁, hz₂⟩ ?_ ?_ ?_
  · rw [tangentConeAt_prod_withLp_eq hP₁ hP₂ hz₁ hz₂]
    exact ⟨vectorFieldProj_mem_tangentConeAt hP₁ hz₁ v.fst,
      vectorFieldProj_mem_tangentConeAt hP₂ hz₂ v.snd⟩
  · rintro y ⟨hy₁, hy₂⟩
    rw [WithLp.prod_inner_apply]
    have h₁ := inner_sub_vectorFieldProj_le_zero hP₁ hz₁ hy₁ v.fst
    have h₂ := inner_sub_vectorFieldProj_le_zero hP₂ hz₂ hy₂ v.snd
    exact add_nonpos h₁ h₂
  · rw [WithLp.prod_inner_apply]
    have h₁ := inner_vectorFieldProj_sub_eq_zero hP₁ hz₁ v.fst
    have h₂ := inner_vectorFieldProj_sub_eq_zero hP₂ hz₂ v.snd
    change ⟪v.fst - vectorFieldProj P₁ z.fst v.fst, vectorFieldProj P₁ z.fst v.fst⟫_ℝ +
        ⟪v.snd - vectorFieldProj P₂ z.snd v.snd, vectorFieldProj P₂ z.snd v.snd⟫_ℝ = 0
    rw [h₁, h₂, add_zero]

/-- First coordinate of `vectorFieldProj` on a convex product set in `WithLp 2 (E₁ × E₂)`. -/
theorem vectorFieldProj_prod_withLp_fst [CompleteSpace E₁] [CompleteSpace E₂]
    {P₁ : Set E₁} {P₂ : Set E₂} (hP₁ : Convex ℝ P₁) (hP₂ : Convex ℝ P₂)
    {z : WithLp 2 (E₁ × E₂)} (hz₁ : z.fst ∈ P₁) (hz₂ : z.snd ∈ P₂)
    (v : WithLp 2 (E₁ × E₂)) :
    (vectorFieldProj {w : WithLp 2 (E₁ × E₂) | w.fst ∈ P₁ ∧ w.snd ∈ P₂} z v).fst =
      vectorFieldProj P₁ z.fst v.fst := by
  rw [vectorFieldProj_prod_withLp_eq hP₁ hP₂ hz₁ hz₂ v]
  rfl

/-- Second coordinate of `vectorFieldProj` on a convex product set in `WithLp 2 (E₁ × E₂)`. -/
theorem vectorFieldProj_prod_withLp_snd [CompleteSpace E₁] [CompleteSpace E₂]
    {P₁ : Set E₁} {P₂ : Set E₂} (hP₁ : Convex ℝ P₁) (hP₂ : Convex ℝ P₂)
    {z : WithLp 2 (E₁ × E₂)} (hz₁ : z.fst ∈ P₁) (hz₂ : z.snd ∈ P₂)
    (v : WithLp 2 (E₁ × E₂)) :
    (vectorFieldProj {w : WithLp 2 (E₁ × E₂) | w.fst ∈ P₁ ∧ w.snd ∈ P₂} z v).snd =
      vectorFieldProj P₂ z.snd v.snd := by
  rw [vectorFieldProj_prod_withLp_eq hP₁ hP₂ hz₁ hz₂ v]
  rfl

end ProductSplitting

/-! ### Euclidean Orthants and Coordinatewise Projection Formula -/

section EuclidOrthants

/-- The closed nonnegative orthant $\{x \in \mathbb{R}^n \mid \forall i, 0 \le x_i\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclidNonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional unfolding of `PaperLib.Optimization.euclidNonnegOrthant`. -/
theorem euclidNonnegOrthant_def (n : ℕ) :
    euclidNonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.euclidNonnegOrthant`. -/
@[grind =]
theorem mem_euclidNonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclidNonnegOrthant n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The origin lies in `PaperLib.Optimization.euclidNonnegOrthant n`. -/
theorem zero_mem_euclidNonnegOrthant (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclidNonnegOrthant n :=
  fun _ ↦ le_rfl

/-- `PaperLib.Optimization.euclidNonnegOrthant n` is nonempty. -/
theorem nonempty_euclidNonnegOrthant (n : ℕ) : (euclidNonnegOrthant n).Nonempty :=
  ⟨0, zero_mem_euclidNonnegOrthant n⟩

/-- `PaperLib.Optimization.euclidNonnegOrthant n` is closed. -/
theorem isClosed_euclidNonnegOrthant (n : ℕ) : IsClosed (euclidNonnegOrthant n) := by
  have heq : euclidNonnegOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp [euclidNonnegOrthant_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- `PaperLib.Optimization.euclidNonnegOrthant n` is convex. -/
theorem convex_euclidNonnegOrthant (n : ℕ) : Convex ℝ (euclidNonnegOrthant n) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The strictly positive orthant $\{x \in \mathbb{R}^n \mid \forall i, 0 < x_i\}$ in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclidPosOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 < x i}

/-- Definitional unfolding of `PaperLib.Optimization.euclidPosOrthant`. -/
theorem euclidPosOrthant_def (n : ℕ) :
    euclidPosOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x i} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.euclidPosOrthant`. -/
@[grind =]
theorem mem_euclidPosOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclidPosOrthant n ↔ ∀ i, 0 < x i :=
  Iff.rfl

/-- `PaperLib.Optimization.euclidPosOrthant n` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_euclidPosOrthant (n : ℕ) : IsOpen (euclidPosOrthant n) := by
  have heq : euclidPosOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 < x i} := by
    ext x; simp [euclidPosOrthant_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)

/-- `PaperLib.Optimization.euclidPosOrthant n` is convex. -/
theorem convex_euclidPosOrthant (n : ℕ) : Convex ℝ (euclidPosOrthant n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos (hx i)) (mul_nonneg hb (hy i).le)

/-- Every point of `PaperLib.Optimization.euclidPosOrthant n` belongs to
`PaperLib.Optimization.euclidNonnegOrthant n`. -/
theorem euclidPosOrthant_subset_euclidNonnegOrthant {n : ℕ} :
    euclidPosOrthant n ⊆ euclidNonnegOrthant n :=
  fun _ hx i ↦ (hx i).le

/-- Scalar nonnegative-orthant vector-field projection $[v]_a^+$: equals `0` if `a ≤ 0` and
`v < 0`, and `v` otherwise. -/
@[expose] noncomputable def scalarPosProj (a v : ℝ) : ℝ :=
  if a ≤ 0 ∧ v < 0 then 0 else v

/-- Definitional unfolding of `PaperLib.Optimization.scalarPosProj`. -/
theorem scalarPosProj_def (a v : ℝ) :
    scalarPosProj a v = if a ≤ 0 ∧ v < 0 then 0 else v :=
  rfl

/-- When `0 < a`, `scalarPosProj a v = v`. -/
@[simp]
theorem scalarPosProj_of_pos {a : ℝ} (ha : 0 < a) (v : ℝ) : scalarPosProj a v = v :=
  ite_eq_right (fun h ↦ not_le.mpr ha h.1)

/-- When `0 ≤ v`, `scalarPosProj a v = v`. -/
@[simp]
theorem scalarPosProj_of_nonneg (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : scalarPosProj a v = v :=
  ite_eq_right (fun h ↦ not_lt.mpr hv h.2)

/-- When `a ≤ 0` and `v < 0`, `scalarPosProj a v = 0`. -/
theorem scalarPosProj_of_nonpos_of_neg {a v : ℝ} (ha : a ≤ 0) (hv : v < 0) :
    scalarPosProj a v = 0 :=
  ite_eq_left ⟨ha, hv⟩

/-- When `a ≤ 0`, `scalarPosProj a v = max v 0`. -/
@[simp]
theorem scalarPosProj_of_nonpos {a : ℝ} (ha : a ≤ 0) (v : ℝ) :
    scalarPosProj a v = max v 0 := by
  rcases lt_or_ge v 0 with hv | hv
  · rw [scalarPosProj_of_nonpos_of_neg ha hv, max_eq_right hv.le]
  · rw [scalarPosProj_of_nonneg a hv, max_eq_left hv]

/-- Coordinatewise nonnegative-orthant vector-field projection on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def posOrthantProj {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ scalarPosProj (x i) (v i))

/-- Definitional unfolding of `PaperLib.Optimization.posOrthantProj`. -/
theorem posOrthantProj_def {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    posOrthantProj x v = WithLp.toLp 2 (fun i ↦ scalarPosProj (x i) (v i)) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.posOrthantProj`. -/
@[simp, grind =]
theorem posOrthantProj_apply {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    posOrthantProj x v i = scalarPosProj (x i) (v i) :=
  rfl

/-- Exact coordinatewise formula for `GameTheory.hilbertProjection` onto `euclidNonnegOrthant n`:
`(GameTheory.hilbertProjection (euclidNonnegOrthant n) _ _ _ x) i = max 0 (x i)`. -/
theorem hilbertProjection_euclidNonnegOrthant_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    GameTheory.hilbertProjection (euclidNonnegOrthant n) (nonempty_euclidNonnegOrthant n)
      (isClosed_euclidNonnegOrthant n).isComplete (convex_euclidNonnegOrthant n) x i =
        max 0 (x i) := by
  have heq :
      WithLp.toLp 2 (fun j : Fin n ↦ max (0 : ℝ) (x j)) =
        GameTheory.hilbertProjection (euclidNonnegOrthant n) (nonempty_euclidNonnegOrthant n)
          (isClosed_euclidNonnegOrthant n).isComplete (convex_euclidNonnegOrthant n) x := by
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun j ↦ le_max_left 0 (x j), fun y hy ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    change (y j - max 0 (x j)) * (x j - max 0 (x j)) ≤ 0
    rcases le_total 0 (x j) with hxj | hxj
    · simp [max_eq_right hxj]
    · rw [max_eq_left hxj, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hy j) hxj
  rw [← heq]

/-- For `x ∈ euclidNonnegOrthant n`, the directional vector-field projection
`vectorFieldProj (euclidNonnegOrthant n) x v` coincides with the explicit coordinatewise formula
`posOrthantProj x v`. -/
theorem vectorFieldProj_euclidNonnegOrthant_eq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclidNonnegOrthant n) (v : EuclideanSpace ℝ (Fin n)) :
    vectorFieldProj (euclidNonnegOrthant n) x v = posOrthantProj x v := by
  have hlim := tendsto_vectorFieldProj_nhdsGT_zero (isClosed_euclidNonnegOrthant n)
    (convex_euclidNonnegOrthant n) hx v
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      posOrthantProj x v =
        δ⁻¹ • (GameTheory.hilbertProjection (euclidNonnegOrthant n)
          (nonempty_euclidNonnegOrthant n) (isClosed_euclidNonnegOrthant n).isComplete
          (convex_euclidNonnegOrthant n) (x + δ • v) - x) := by
    have hall : ∀ i : Fin n, ∀ᶠ δ : ℝ in 𝓝[>] 0,
        posOrthantProj x v i =
          (δ⁻¹ • (GameTheory.hilbertProjection (euclidNonnegOrthant n)
            (nonempty_euclidNonnegOrthant n) (isClosed_euclidNonnegOrthant n).isComplete
            (convex_euclidNonnegOrthant n) (x + δ • v) - x)) i := by
      intro i
      rcases (hx i).eq_or_lt with hzero | hpos
      · filter_upwards [self_mem_nhdsWithin] with δ hδ_pos
        have hδ : 0 < δ := Set.mem_Ioi.mp hδ_pos
        simp only [posOrthantProj_apply, PiLp.smul_apply, PiLp.sub_apply,
          hilbertProjection_euclidNonnegOrthant_apply, PiLp.add_apply, smul_eq_mul, ← hzero,
          zero_add, sub_zero, scalarPosProj_of_nonpos le_rfl]
        rcases le_total 0 (v i) with hvi | hvi
        · rw [max_eq_left hvi, max_eq_right (mul_nonneg hδ.le hvi), inv_mul_cancel_left₀ hδ.ne']
        · rw [max_eq_right hvi, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hδ.le hvi), mul_zero]
      · have hcont : ContinuousAt (fun δ : ℝ ↦ x i + δ * v i) 0 :=
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        have hpos_nhds : ∀ᶠ δ : ℝ in 𝓝 0, 0 < x i + δ * v i := by
          simpa using hcont.tendsto.eventually (lt_mem_nhds (by simpa using hpos))
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds hpos_nhds] with δ hδ_pos hxi_pos
        have hδ : 0 < δ := Set.mem_Ioi.mp hδ_pos
        simp only [posOrthantProj_apply, PiLp.smul_apply, PiLp.sub_apply,
          hilbertProjection_euclidNonnegOrthant_apply, PiLp.add_apply, smul_eq_mul,
          scalarPosProj_of_pos hpos, max_eq_right hxi_pos.le, add_sub_cancel_left,
          inv_mul_cancel_left₀ hδ.ne']
    filter_upwards [eventually_all.mpr hall] with δ hδ
    ext i
    exact hδ i
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)

/-- Complementarity characterization of equilibrium for `posOrthantProj`: for
`x ∈ euclidNonnegOrthant n`, `posOrthantProj x v = 0` if and only if `∀ i, v i ≤ 0` and
`⟪x, v⟫_ℝ = 0`. -/
theorem posOrthantProj_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclidNonnegOrthant n) {v : EuclideanSpace ℝ (Fin n)} :
    posOrthantProj x v = 0 ↔ (∀ i, v i ≤ 0) ∧ ⟪x, v⟫_ℝ = 0 := by
  have hscalar (a s : ℝ) (ha : 0 ≤ a) : scalarPosProj a s = 0 ↔ s ≤ 0 ∧ a * s = 0 := by
    rcases ha.eq_or_lt with rfl | hpos
    · simp
    · rw [scalarPosProj_of_pos hpos]
      exact ⟨fun h ↦ ⟨h.le, by simp [h]⟩,
        fun ⟨_, hmul⟩ ↦ (mul_eq_zero.mp hmul).resolve_left hpos.ne'⟩
  constructor
  · intro h0
    have hcomp (i : Fin n) : v i ≤ 0 ∧ x i * v i = 0 :=
      (hscalar (x i) (v i) (hx i)).mp (by simpa using congrArg (fun w ↦ w i) h0)
    refine ⟨fun i ↦ (hcomp i).1, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simpa [mul_comm] using (hcomp i).2
  · rintro ⟨hv, hinner⟩
    ext i
    simp only [posOrthantProj_apply, PiLp.zero_apply, hscalar (x i) (v i) (hx i)]
    refine ⟨hv i, ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    have hnonpos : ∀ j ∈ Finset.univ, v j * x j ≤ 0 :=
      fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hv j) (hx j)
    have hi := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hinner i (Finset.mem_univ i)
    linarith

/-! ### Nontrivial Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Boundary witness on `euclidNonnegOrthant 2`: at `x = (0, 2)` with inward/outward direction
`v = (-3, -1)`, `vectorFieldProj` zeroes out the outward first component while preserving the
interior second component, yielding `(0, -1)`. -/
private theorem vectorFieldProj_euclidNonnegOrthant_boundary_witness :
    vectorFieldProj (euclidNonnegOrthant 2)
        (WithLp.toLp 2 (![(0 : ℝ), 2])) (WithLp.toLp 2 (![(-3 : ℝ), -1])) =
      WithLp.toLp 2 (![(0 : ℝ), -1]) := by
  have hx : WithLp.toLp 2 (![(0 : ℝ), 2]) ∈ euclidNonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  rw [vectorFieldProj_euclidNonnegOrthant_eq hx]
  ext i
  fin_cases i
  · change scalarPosProj 0 (-3) = 0
    exact scalarPosProj_of_nonpos_of_neg le_rfl (by norm_num)
  · change scalarPosProj 2 (-1) = -1
    exact scalarPosProj_of_pos (by norm_num) (-1)

/-- Interior witness on `euclidNonnegOrthant 2`: at the strictly positive point `x = (1, 3)`, every
direction `v = (-4, -5)` is left unchanged by `vectorFieldProj`. -/
private theorem vectorFieldProj_euclidNonnegOrthant_interior_witness :
    vectorFieldProj (euclidNonnegOrthant 2)
        (WithLp.toLp 2 (![(1 : ℝ), 3])) (WithLp.toLp 2 (![(-4 : ℝ), -5])) =
      WithLp.toLp 2 (![(-4 : ℝ), -5]) := by
  have hx : WithLp.toLp 2 (![(1 : ℝ), 3]) ∈ euclidNonnegOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  rw [vectorFieldProj_euclidNonnegOrthant_eq hx]
  ext i
  fin_cases i
  · change scalarPosProj 1 (-4) = -4
    exact scalarPosProj_of_pos (by norm_num) (-4)
  · change scalarPosProj 3 (-5) = -5
    exact scalarPosProj_of_pos (by norm_num) (-5)

end EuclidOrthants

end PaperLib.Optimization
