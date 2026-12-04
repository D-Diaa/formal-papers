/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscAutomorphism

import PaperLib.Geometry.Manifold.Diffeomorphism.CompactShiftIsotopy
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Disc Automorphism Base Connectivity, Nontriviality, and Anti-Collapse Witnesses

Establishes under standard Lean axioms nontriviality, low-dimensional path-connectedness, and
compact-open $C^\infty$-jet anti-collapse obstructions for boundary-fixing smooth disc
diffeomorphisms `DiscBoundaryDiffeomorph d` and collared smooth concordances `DiscPseudoisotopy d`.

## Main results

* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscBoundaryDiffeomorph.nontrivial`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscPseudoisotopy.nontrivial`: nontriviality of
  $\mathrm{Diff}_\partial(D^d)$ ($d \ge 1$) and $\mathcal{C}(D^d)$ (all $d \in \mathbb{N}$).
* `DiscBoundaryDiffeomorph.not_tendsto_alexanderRescale`: Alexander rescaling anti-collapse witness
  converging to `1` in `DiscBoundaryHomeomorph d` (compact-open $C^0$ topology) while failing to
  converge to `1` in `DiscBoundaryDiffeomorph d` (compact-open $C^\infty$-jet topology).
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscPseudoisotopy.not_tendsto_shrinkingSliding`:
  shrinking-and-sliding vertical shear converging to `1` in the pointwise $C^\infty$-jet topology
  (`∀ x m`) on both forward and inverse maps while failing to converge to `1` in
  `DiscPseudoisotopy d`.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscBoundaryDiffeomorph.pathConnectedSpace_one`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.DiscPseudoisotopy.pathConnectedSpace_zero`:
  base-case path-connectedness of $\mathrm{Diff}_\partial(D^1)$ and $\mathcal{C}(D^0)$.

## References

* J. W. Alexander, *On the deformation of an $n$-cell*, *Proc. Natl. Acad. Sci. USA* **9**
  (1923), 406–407.
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, *Publ. Math. Inst. Hautes Études Sci.* **39** (1970), 5–173.
* K. Igusa, *The stability theorem for smooth pseudoisotopies*, *K-Theory* **2** (1988), 1–355.
-/

public section
noncomputable section

open Metric Set Topology unitInterval
open scoped ContDiff

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

open PaperLib.Geometry.Manifold.Diffeomorphism

private def sampleDiscDiffeo (d : ℕ) (hd : 1 ≤ d) : DiscBoundaryDiffeomorph d where
  toEquiv := discRadialBumpShift d hd
  contDiff_toFun := contDiff_discRadialBumpShift d hd
  contDiff_invFun := contDiff_symm_discRadialBumpShift d hd
  fixes_exterior _ hx := discRadialBumpShift_fixes d hd hx

/-- For every $d \ge 1$, `DiscBoundaryDiffeomorph d` is nontrivial. -/
theorem DiscBoundaryDiffeomorph.nontrivial (d : ℕ) (hd : 1 ≤ d) :
    Nontrivial (DiscBoundaryDiffeomorph d) :=
  ⟨⟨sampleDiscDiffeo d hd, 1, fun h ↦
    discRadialBumpShift_zero_ne d hd
      (congrArg (fun φ : DiscBoundaryDiffeomorph d ↦ φ.toEquiv 0) h)⟩⟩

private lemma tendstoUniformly_alexanderRescale {d : ℕ} (f : DiscBoundaryHomeomorph d) :
    TendstoUniformly
      (fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
        if 0 < t ∧ t ≤ 1 then t • f.toHomeomorph (t⁻¹ • x) else x)
      id (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Ioc_mem_nhdsGT (lt_min one_pos (by positivity : (0 : ℝ) < ε / 4))] with t ht x
  have ht1 : 0 < t ∧ t ≤ 1 := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htε : t ≤ ε / 4 := ht.2.trans (min_le_right _ _)
  simp only [ht1, and_self, ↓reduceIte, id_eq, dist_eq_norm]
  have heq : x - t • f.toHomeomorph (t⁻¹ • x) =
      -(t • (f.toHomeomorph (t⁻¹ • x) - t⁻¹ • x)) := by
    rw [smul_sub, smul_inv_smul₀ ht1.1.ne', neg_sub]
  rw [heq, norm_neg, norm_smul_of_nonneg ht1.1.le]
  have hle := DiscBoundaryHomeomorph.norm_sub_le_two f (t⁻¹ • x)
  nlinarith

/-- **Compact-Open Anti-Collapse Witness on $\mathrm{Diff}_\partial(D^d)$**: for any $d \ge 1$,
rescaling `sampleDiscDiffeo d hd` into a $t$-shrinking ball via
$x \mapsto t \cdot \varphi(t^{-1} x)$ converges to `1` in `DiscBoundaryHomeomorph d`
(compact-open $C^0$ topology) as $t \to 0^+$, yet **fails** to converge to `1` in
`DiscBoundaryDiffeomorph d` under the compact-open $C^\infty$-jet topology
(`DiscBoundaryDiffeomorph.jetCoords`). -/
theorem DiscBoundaryDiffeomorph.not_tendsto_alexanderRescale (d : ℕ) (hd : 1 ≤ d) :
    ∃ γ : ℝ → DiscBoundaryDiffeomorph d,
      Filter.Tendsto (fun t ↦ DiscBoundaryDiffeomorph.toHomeomorphHom d (γ t)) (𝓝[>] 0) (𝓝 1) ∧
      ¬ Filter.Tendsto γ (𝓝[>] 0) (𝓝 1) := by
  let φ := sampleDiscDiffeo d hd
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
  obtain ⟨s₀, hs₀, hderiv_ne⟩ := discRadialBumpShift_deriv_ne d hd
  let rescale (t : ℝ) : DiscBoundaryDiffeomorph d :=
    if ht : 0 < t ∧ t ≤ 1 then
      { toEquiv := alexanderRescaleEquiv φ.toEquiv t ht.1.ne'
        contDiff_toFun := contDiff_alexanderRescaleEquiv φ.contDiff_toFun ht.1.ne'
        contDiff_invFun := contDiff_symm_alexanderRescaleEquiv φ.contDiff_invFun ht.1.ne'
        fixes_exterior x hx := by
          have hnorm : 1 ≤ ‖t⁻¹ • x‖ := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.1.le, inv_mul_eq_div,
              le_div_iff₀ ht.1, one_mul]
            exact ht.2.trans hx
          rw [alexanderRescaleEquiv_apply, φ.fixes_exterior _ hnorm, smul_inv_smul₀ ht.1.ne'] }
    else 1
  have hrt : ∀ {t} (ht : 0 < t ∧ t ≤ 1),
      (rescale t).toEquiv = alexanderRescaleEquiv φ.toEquiv t ht.1.ne' := fun ht ↦ by
    dsimp only [rescale]; simp [ht]
  refine ⟨rescale, ?_, ?_⟩
  · rw [(Topology.IsInducing.induced (DiscBoundaryHomeomorph.c0PairCoords d)).tendsto_nhds_iff,
      Function.comp_def, nhds_prod_eq, Filter.tendsto_prod_iff']
    refine ⟨ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr ?_,
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mpr ?_⟩
    · refine (tendstoUniformly_alexanderRescale
        (DiscBoundaryDiffeomorph.toHomeomorphHom d φ)).tendstoLocallyUniformly.congr
        fun t x ↦ ?_
      change (if 0 < t ∧ t ≤ 1 then t • φ.toEquiv (t⁻¹ • x) else x) = (rescale t).toEquiv x
      by_cases ht : 0 < t ∧ t ≤ 1
      · simp only [ht, and_self, ↓reduceIte, hrt ht, alexanderRescaleEquiv_apply]
      · simp only [ht, ↓reduceIte, rescale, ↓reduceDIte, DiscBoundaryDiffeomorph.toEquiv_one,
          Equiv.refl_apply]
    · refine (tendstoUniformly_alexanderRescale
        (DiscBoundaryDiffeomorph.toHomeomorphHom d φ⁻¹)).tendstoLocallyUniformly.congr
        fun t x ↦ ?_
      change (if 0 < t ∧ t ≤ 1 then t • φ.toEquiv.symm (t⁻¹ • x) else x) =
        (rescale t).toEquiv.symm x
      by_cases ht : 0 < t ∧ t ≤ 1
      · simp only [ht, and_self, ↓reduceIte, hrt ht]
        exact (Equiv.eq_symm_apply _).mpr (by
          rw [alexanderRescaleEquiv_apply, inv_smul_smul₀ ht.1.ne',
            φ.toEquiv.apply_symm_apply, smul_inv_smul₀ ht.1.ne'])
      · simp only [ht, ↓reduceIte, rescale, ↓reduceDIte, DiscBoundaryDiffeomorph.toEquiv_one,
          Equiv.refl_symm, Equiv.refl_apply]
  · intro htend
    have ht1 := ((continuous_fst.comp ((continuous_apply 1).comp (continuous_snd.comp
      (continuous_induced_dom (f := DiscBoundaryDiffeomorph.jetCoords d))))).tendsto 1).comp
      htend
    refine not_tendsto_jetOne_of_ridge
      (fun t ↦ ((DiscBoundaryDiffeomorph.jetCoords d (rescale t)).2 1).1)
      ((DiscBoundaryDiffeomorph.jetCoords d 1).2 1).1 1
      ‖fderiv ℝ φ.toEquiv (s₀ • e₀) e₀ - e₀‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hderiv_ne)) e₀ e₀
      (fun x _ ↦ by
        rw [DiscBoundaryDiffeomorph.jetCoords_snd_fst_apply]
        change iteratedFDeriv ℝ 1 id x _ = e₀
        simp [iteratedFDeriv_one_apply])
      (fun t ↦ t • (s₀ • e₀)) (fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_smul,
          Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hs₀.1.le, norm_basis_single k₀, mul_one]
        nlinarith [ht.1, ht.2, hs₀.1, hs₀.2])
      (fun t ht ↦ ?_) ht1
    rw [DiscBoundaryDiffeomorph.jetCoords_snd_fst_apply, iteratedFDeriv_one_apply, hrt ht,
      fderiv_alexanderRescaleEquiv φ.contDiff_toFun ht.1.ne' (s₀ • e₀) e₀]

/-- Base-case connectivity of $\mathrm{Diff}_\partial(D^1)$ via `oneDimCompactDiffFamily`. -/
theorem DiscBoundaryDiffeomorph.pathConnectedSpace_one :
    PathConnectedSpace (DiscBoundaryDiffeomorph 1) := by
  have hpath : ∀ φ : DiscBoundaryDiffeomorph 1, Joined 1 φ := by
    intro φ
    have hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ (-1 : ℝ) ∨ 1 ≤ x 0 → φ.toEquiv x = x :=
      fun x hx ↦ φ.fixes_exterior x <| by
        have hsq : 1 ≤ x 0 ^ 2 := by rcases hx with h | h <;> nlinarith
        have h2 : 1 ≤ ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq x]; simpa using hsq
        nlinarith [norm_nonneg x]
    let γ (t : I) : DiscBoundaryDiffeomorph 1 :=
      { toEquiv := oneDimCompactDiffFamily φ.toEquiv φ.contDiff_toFun φ.contDiff_invFun
          (by norm_num : (-1 : ℝ) < 1) hfix t
        contDiff_toFun := contDiff_oneDimCompactDiffFamily _ _ _ _ _ t
        contDiff_invFun := contDiff_symm_oneDimCompactDiffFamily _ _ _ _ _ t
        fixes_exterior x hx := oneDimCompactDiffFamily_fixes _ _ _ (by norm_num) _ t <| by
          have h2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
          rw [EuclideanSpace.real_norm_sq_eq x] at h2
          have hsq : 1 ≤ x 0 ^ 2 := by simpa using h2
          rcases le_or_gt 0 (x 0) with h | h
          · exact Or.inr (by nlinarith)
          · exact Or.inl (by nlinarith) }
    have hcont : Continuous γ := by
      refine continuous_induced_rng.mpr ?_
      have hjet := continuous_oneDimCompactDiffFamily_jet φ.toEquiv φ.contDiff_toFun
        φ.contDiff_invFun (by norm_num : (-1 : ℝ) < 1) hfix
      refine ((continuous_fst.comp (continuous_fst.comp hjet)).prodMk
        (continuous_snd.comp hjet)).congr fun t ↦ ?_
      refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (funext fun m ↦ Prod.ext
        (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_))
      · exact (DiscBoundaryDiffeomorph.jetCoords_fst_apply 1 (γ t) x).symm
      · exact (DiscBoundaryDiffeomorph.jetCoords_snd_fst_apply 1 (γ t) m x).symm
      · exact (DiscBoundaryDiffeomorph.jetCoords_snd_snd_apply 1 (γ t) m x).symm
    refine ⟨{
      toFun := γ
      continuous_toFun := hcont
      source' := DiscBoundaryDiffeomorph.ext (oneDimCompactDiffFamily_zero _ _ _ _ _)
      target' := DiscBoundaryDiffeomorph.ext (oneDimCompactDiffFamily_one _ _ _ _ _) }⟩
  exact ⟨⟨1⟩, fun φ ψ ↦ (hpath φ).symm.trans (hpath ψ)⟩

private def verticalShearPseudoisotopy (d : ℕ)
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ y, 0 ≤ β y ∧ β y ≤ 1)
    (hβext : ∀ y, 1 ≤ ‖y‖ ^ 2 → β y = 0) : DiscPseudoisotopy d :=
  let c := exists_smoothBump1D_coeff.choose; let hc := exists_smoothBump1D_coeff.choose_spec.2
  let E := verticalShearDiffeo d c hc β hβ hβ01
  have htop : ∀ x, 1 ≤ x (Fin.last d) → E x = x :=
    fun _ hx ↦ verticalShearDiffeo_fixes d c hc β hβ hβ01 (Or.inr (Or.inl hx))
  { toEquiv := E
    contDiff_toFun := contDiff_verticalShearDiffeo d c hc β hβ hβ01
    contDiff_invFun := contDiff_symm_verticalShearDiffeo d c hc β hβ hβ01
    fixes_bottom_sides x hx := by
      rcases hx with h | h
      · exact verticalShearDiffeo_fixes d c hc β hβ hβ01 (Or.inl h)
      · refine verticalShearDiffeo_fixes d c hc β hβ hβ01 (Or.inr (Or.inr (hβext _ ?_)))
        rw [EuclideanSpace.real_norm_sq_eq (shearSliceProj d x)]; simpa using h
    maps_top_collar x := ⟨fun hx ↦ by rw [htop x hx]; exact hx,
      fun hy ↦ by rw [← E.injective (htop (E x) hy)]; exact hy⟩
    fixes_top_height x hx := by rw [htop x hx]
    commutes_top_shift x s hx hs := by
      have hs1 : 1 ≤ (concordanceShift d s x) (Fin.last d) := by
        have hadd : (concordanceShift d s x) (Fin.last d) = x (Fin.last d) + s := by
          change (x + (WithLp.toLp 2 (Pi.single (Fin.last d) s) :
            EuclideanSpace ℝ (Fin (d + 1)))) (Fin.last d) = x (Fin.last d) + s
          simp
        linarith
      rw [htop (concordanceShift d s x) hs1, htop x hx] }

/-- For every $d \in \mathbb{N}$, `DiscPseudoisotopy d` is nontrivial. -/
theorem DiscPseudoisotopy.nontrivial (d : ℕ) : Nontrivial (DiscPseudoisotopy d) := by
  let Φ : DiscPseudoisotopy d := verticalShearPseudoisotopy d (smoothBumpDisc d)
    (contDiff_smoothBumpDisc d) (fun y ↦ ⟨smoothBumpDisc_nonneg y, smoothBumpDisc_le_one y⟩)
    fun y hy ↦ smoothBumpDisc_eq_zero (by rwa [← EuclideanSpace.real_norm_sq_eq y])
  refine ⟨⟨Φ, 1, fun h ↦ ?_⟩⟩
  let x₀ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Pi.single (Fin.last d) (1 / 2))
  have hx0 : (Φ.toEquiv x₀) (Fin.last d) = 1 / 2 + exists_smoothBump1D_coeff.choose := by
    change (verticalShearDiffeo d _ _ _ _ _ x₀) (Fin.last d) = _
    have hproj : shearSliceProj d x₀ = 0 := by ext i; simp [x₀, Fin.castSucc_ne_last]
    have hxlast : x₀ (Fin.last d) = 1 / 2 := by simp [x₀]
    rw [verticalShearDiffeo_apply, hproj, smoothBumpDisc_zero, hxlast, smoothBump1D_half]
    simp [x₀]
  have heq := congrArg (fun Ψ : DiscPseudoisotopy d ↦ (Ψ.toEquiv x₀) (Fin.last d)) h
  have h1 : ((1 : DiscPseudoisotopy d).toEquiv x₀) (Fin.last d) = 1 / 2 := by
    change x₀ (Fin.last d) = 1 / 2; simp [x₀]
  linarith [exists_smoothBump1D_coeff.choose_spec.1]

/-- **Shrinking-and-Sliding Anti-Collapse Witness on $\mathcal{C}(D^d)$**: for any $d \ge 1$,
there is a path $H_t \in \mathcal{C}(D^d)$ ($t > 0$) that converges to `1` in the pointwise
$C^\infty$-jet topology (`∀ x m`, both `H_t` and `H_t⁻¹`), yet **fails** to converge to `1` in
`DiscPseudoisotopy d` under the compact-open $C^\infty$-jet topology
(`DiscPseudoisotopy.jetCoords`). -/
theorem DiscPseudoisotopy.not_tendsto_shrinkingSliding (d : ℕ) (hd : 1 ≤ d) :
    ∃ H : ℝ → DiscPseudoisotopy d,
      (∀ x m,
        Filter.Tendsto (fun t ↦ iteratedFDeriv ℝ m (H t).toEquiv x) (𝓝[>] 0)
          (𝓝 (iteratedFDeriv ℝ m id x)) ∧
        Filter.Tendsto (fun t ↦ iteratedFDeriv ℝ m (H t).toEquiv.symm x) (𝓝[>] 0)
          (𝓝 (iteratedFDeriv ℝ m id x))) ∧
      ¬ Filter.Tendsto H (𝓝[>] 0) (𝓝 1) := by
  let k₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single k₀ 1)
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Pi.single (Fin.last d) 1)
  have hc₁ := exists_smoothBump1D_coeff.choose_spec
  obtain ⟨u₀, hu₀, hdu₀⟩ := exists_deriv_smoothBump1D_ne_zero
  let H (t : ℝ) : DiscPseudoisotopy d :=
    if ht : 0 < t ∧ t ≤ 1 then
      verticalShearPseudoisotopy d (slidingBumpDisc d hd t) (contDiff_slidingBumpDisc d hd t)
        (slidingBumpDisc_bounds d hd t) fun _ hy ↦ slidingBumpDisc_exterior d hd ht hy
    else 1
  have hH : ∀ {t}, 0 < t ∧ t ≤ 1 → (H t).toEquiv =
      verticalShearDiffeo d exists_smoothBump1D_coeff.choose exists_smoothBump1D_coeff.choose_spec.2
        (slidingBumpDisc d hd t) (contDiff_slidingBumpDisc d hd t)
        (slidingBumpDisc_bounds d hd t) := fun ht ↦ by
    dsimp only [H]; simp only [ht, and_self, ↓reduceDIte]; rfl
  refine ⟨H, fun x m ↦ ?_, ?_⟩
  · have hev := (slidingVerticalShear_eventuallyEq_id d hd
      exists_smoothBump1D_coeff.choose exists_smoothBump1D_coeff.choose_spec.2 x).and
      (Ioc_mem_nhdsGT one_pos)
    refine ⟨tendsto_const_nhds.congr' (hev.mono fun t ⟨⟨h1, _⟩, ht⟩ ↦ ?_),
      tendsto_const_nhds.congr' (hev.mono fun t ⟨⟨_, h2⟩, ht⟩ ↦ ?_)⟩ <;>
      · dsimp only; rw [hH ht]
        first | exact (h1.iteratedFDeriv ℝ m).eq_of_nhds.symm
              | exact (h2.iteratedFDeriv ℝ m).eq_of_nhds.symm
  · intro htend
    have ht1 := ((continuous_fst.comp ((continuous_apply 1).comp (continuous_snd.comp
      (continuous_induced_dom (f := DiscPseudoisotopy.jetCoords d))))).tendsto 1).comp htend
    let p (t : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc ((t / 2) • e₀) u₀)
    refine not_tendsto_jetOne_of_ridge
      (fun t ↦ ((DiscPseudoisotopy.jetCoords d (H t)).2 1).1)
      ((DiscPseudoisotopy.jetCoords d 1).2 1).1 1
      |exists_smoothBump1D_coeff.choose * deriv smoothBump1D u₀|
      (abs_pos.mpr (mul_ne_zero hc₁.1.ne' hdu₀)) eLast eLast
      (fun x _ ↦ by
        rw [DiscPseudoisotopy.jetCoords_snd_fst_apply]
        change iteratedFDeriv ℝ 1 id x _ = eLast
        simp [iteratedFDeriv_one_apply])
      p (fun t ht ↦ ?_) (fun t ht ↦ ?_) ht1
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖p t‖ ^ 2 ≤ 1 := by
        have hnorm := (EuclideanSpace.real_norm_sq_eq ((t / 2) • e₀)).symm
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1]), norm_basis_single k₀,
          mul_one] at hnorm
        rw [EuclideanSpace.real_norm_sq_eq (p t), Fin.sum_univ_castSucc,
          show (∑ i : Fin d, (p t i.castSucc) ^ 2) = (t / 2) ^ 2 by simpa [p] using hnorm,
          show p t (Fin.last d) = u₀ by simp [p]]
        nlinarith [ht.1, ht.2, hu₀.1, hu₀.2]
      nlinarith [norm_nonneg (p t)]
    · rw [DiscPseudoisotopy.jetCoords_snd_fst_apply, iteratedFDeriv_one_apply]
      have hf : fderiv ℝ (H t).toEquiv (p t) eLast =
          eLast + (exists_smoothBump1D_coeff.choose * deriv smoothBump1D u₀) • eLast := by
        rw [hH ht]
        exact slidingVerticalShear_fderiv_last d hd exists_smoothBump1D_coeff.choose
          exists_smoothBump1D_coeff.choose_spec.2 t u₀
      rw [hf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_basis_single (Fin.last d),
        mul_one]

/-- Base-case connectivity of $\mathcal{C}(D^0)$ via `oneDimCompactDiffFamily`. -/
theorem DiscPseudoisotopy.pathConnectedSpace_zero :
    PathConnectedSpace (DiscPseudoisotopy 0) := by
  have hpath : ∀ Φ : DiscPseudoisotopy 0, Joined 1 Φ := by
    intro Φ
    have hfix : ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ≤ 0 ∨ 1 ≤ x 0 → Φ.toEquiv x = x :=
      fun x hx ↦ by
        rcases hx with h | h
        · exact Φ.fixes_bottom_sides x (Or.inl h)
        · ext i; fin_cases i; exact Φ.fixes_top_height x h
    let γ (t : I) : DiscPseudoisotopy 0 :=
      let E := oneDimCompactDiffFamily Φ.toEquiv Φ.contDiff_toFun Φ.contDiff_invFun zero_lt_one
        hfix t
      have hEfix : ∀ {x : EuclideanSpace ℝ (Fin 1)}, x 0 ≤ 0 ∨ 1 ≤ x 0 → E x = x := fun hx ↦
        oneDimCompactDiffFamily_fixes _ _ _ zero_lt_one hfix t hx
      { toEquiv := E
        contDiff_toFun := contDiff_oneDimCompactDiffFamily _ _ _ _ _ t
        contDiff_invFun := contDiff_symm_oneDimCompactDiffFamily _ _ _ _ _ t
        fixes_bottom_sides x hx := by
          rcases hx with h | h
          · exact hEfix (Or.inl h)
          · exfalso; simp at h; linarith
        maps_top_collar x := ⟨fun hx ↦ by rw [hEfix (Or.inr hx)]; exact hx,
          fun hy ↦ by rw [← E.injective (hEfix (Or.inr hy))]; exact hy⟩
        fixes_top_height x hx := by rw [hEfix (Or.inr hx)]
        commutes_top_shift x s hx hs := by
          have hx0 : 1 ≤ x 0 := by simpa [Fin.last_zero] using hx
          have hs1 : 1 ≤ (concordanceShift 0 s x) (Fin.last 0) := by
            have hadd : (concordanceShift 0 s x) (Fin.last 0) = x (Fin.last 0) + s := by
              change (x + (WithLp.toLp 2 (Pi.single (Fin.last 0) s) :
                EuclideanSpace ℝ (Fin 1))) (Fin.last 0) = x (Fin.last 0) + s
              simp
            linarith
          rw [hEfix (Or.inr hs1), hEfix (Or.inr hx0)] }
    have hcont : Continuous γ := by
      refine continuous_induced_rng.mpr ?_
      have hjet := continuous_oneDimCompactDiffFamily_jet Φ.toEquiv Φ.contDiff_toFun
        Φ.contDiff_invFun zero_lt_one hfix
      refine ((continuous_fst.comp (continuous_fst.comp hjet)).prodMk
        (continuous_snd.comp hjet)).congr fun t ↦ ?_
      refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (funext fun m ↦ Prod.ext
        (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_))
      · exact (DiscPseudoisotopy.jetCoords_fst_apply 0 (γ t) x).symm
      · exact (DiscPseudoisotopy.jetCoords_snd_fst_apply 0 (γ t) m x).symm
      · exact (DiscPseudoisotopy.jetCoords_snd_snd_apply 0 (γ t) m x).symm
    refine ⟨{
      toFun := γ
      continuous_toFun := hcont
      source' := DiscPseudoisotopy.ext (oneDimCompactDiffFamily_zero _ _ _ _ _)
      target' := DiscPseudoisotopy.ext (oneDimCompactDiffFamily_one _ _ _ _ _) }⟩
  exact ⟨⟨1⟩, fun Φ Ψ ↦ (hpath Φ).symm.trans (hpath Ψ)⟩

end PaperLib.AlgebraicTopology.ChromaticHomotopy
