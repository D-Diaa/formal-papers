/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelStarDomain
import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelTubularChart
import PaperLib.Analysis.PDE.BoundaryDirichletRegularity
import PaperLib.Analysis.PDE.HalfBallReflection

/-!
# $C^1(\overline{D})$ Boundary Regularity for Harmonic Dirichlet Problems on Smooth Star Domains

Given a smooth star-shaped domain `D : SmoothStarDomain` in $\mathbb{R}^3$ and smooth boundary
data $g \in C^\infty(\mathbb{R}^3)$, this module instantiates the general `C^2` boundary-chart
regularity theorem
(`PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_of_c2BoundaryCharts`) on
`D.openSet` via `PaperLib.Analysis.PDE.exists_tubularChart` to construct the unique
harmonic function $u$ on $D$ with $u|_{\partial D} = g|_{\partial D}$ and prove that both $u$ and
its gradient $\nabla u$ extend continuously to $\overline{D}$. All results are proved under
standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.exists_harmonic_grad_continuousOn_closure_smoothStarDomain`: existence
  of a harmonic solution $u$ on `D.openSet` with continuous extensions of $u$ and $\nabla u$ to
  `closure D.openSet`.

## References

* E. B. Fabes, M. Jodeit Jr., and N. M. Rivière, *Potential techniques for boundary value problems
  on $C^1$-domains*, Acta Math. **141** (1978), 165–186, `doi:10.1007/bf02545747`.
* B. E. J. Dahlberg, *On the Poisson integral for Lipschitz and $C^1$-domains*, Studia Math.
  **66** (1979), 13–24, `doi:10.4064/sm-66-1-13-24`.
* G. Verchota, *Layer potentials and regularity for the Dirichlet problem for Laplace's equation in
  Lipschitz domains*, J. Funct. Anal. **59** (1984), 572–611, `doi:10.1016/0022-1236(84)90066-1`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Matrix
open scoped ContDiff Gradient

namespace PaperLib.Analysis.PDE

private lemma coordZeroReflectMatrix_two_eq_reflM :
    coordZeroReflectMatrix 2 = reflM := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).injective
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (coordZeroReflectMatrix 2) =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) reflM
  rw [toEuclideanCLM_coordZeroReflectMatrix, toEuclideanCLM_reflMat]
  ext x i
  change (coordZeroReflect 2 x) i = (refl0 x) i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [coordZeroReflect_apply_zero, refl0_apply_zero]
  · rw [coordZeroReflect_apply_succ, refl0_apply_ne _ (Fin.succ_ne_zero j)]

private def tubularChartToC2BoundaryChart {D : SmoothStarDomain} {Q : Euclid3}
    (C : TubularChart D Q) : C2BoundaryChart 2 D.openSet Q where
  δ := C.δ
  hδ_pos := C.hδ_pos
  Φ := C.Φ
  Ψ := C.Ψ
  U := C.U
  hΦ_cd := C.hΦ_cd.contDiffOn.of_le (by simp)
  hΦ0 := C.hΦ0
  hx₀_U := C.hQ_U
  hmaps_Φ := C.hmaps_Φ
  hmaps_Ψ := C.hmaps_Ψ
  hleft := C.hleft
  hright := C.hright
  hΨ_cd := C.hΨ_cd.of_le (by simp)
  LΦ := C.LΦ
  LΨ := C.LΨ
  cΦ := C.cΦ
  cΨ := C.cΨ
  hcΦ_pos := C.hcΦ_pos
  hcΨ_pos := C.hcΨ_pos
  hLΦ := C.hLΦ
  hLΨ := C.hLΨ
  hdetΦ := C.hdetΦ
  hdetΨ := C.hdetΨ
  hopen_iff := C.hopen_iff
  hbdry_iff := C.hbdry_iff
  hblk := fun y hy hy0 ↦ by
    rw [coordZeroReflectMatrix_two_eq_reflM]
    exact C.hblk y hy hy0

public section

/-- **Smooth Dirichlet problem with $C^1(\overline{D})$ regularity on a `SmoothStarDomain`**.
For every smooth boundary datum $g \in C^\infty(\mathbb{R}^3)$, there exist
$u : \mathbb{R}^3 \to \mathbb{R}$ and $G : \mathbb{R}^3 \to \mathbb{R}^3$ such that:
1. $u$ is harmonic on $D$;
2. $u$ is continuous on $\overline{D}$ and agrees with $g$ on $\partial D$;
3. $G$ is continuous on $\overline{D}$ and agrees with $\nabla u$ on $D$. -/
theorem exists_harmonic_grad_continuousOn_closure_smoothStarDomain
    (D : SmoothStarDomain) {g : Euclid3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ (u : Euclid3 → ℝ) (G : Euclid3 → Euclid3),
      HarmonicOnNhd u D.openSet ∧
      ContinuousOn u (closure D.openSet) ∧
      EqOn u g (frontier D.openSet) ∧
      ContinuousOn G (closure D.openSet) ∧
      EqOn (gradReal u) G D.openSet := by
  have hcharts : ∀ Q ∈ frontier D.openSet, Nonempty (C2BoundaryChart 2 D.openSet Q) := fun Q hQ ↦
    let ⟨C⟩ := exists_tubularChart D hQ
    ⟨tubularChartToC2BoundaryChart C⟩
  obtain ⟨u, G, hu_harm, hu_cont, hu_fr, hG_cont, hG_eq⟩ :=
    exists_harmonic_grad_continuousOn_closure_of_c2BoundaryCharts
      D.isOpen_openSet D.isBounded_openSet hcharts (hg.of_le (by simp))
  exact ⟨u, G, hu_harm, hu_cont, hu_fr, hG_cont, fun x hx ↦ by
    rw [gradReal_eq_gradient]
    exact hG_eq hx⟩

end

end PaperLib.Analysis.PDE

end
