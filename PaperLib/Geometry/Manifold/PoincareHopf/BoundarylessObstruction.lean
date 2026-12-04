/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Euler Characteristic Obstruction for General Boundaryless Manifolds

Extends the Poincaré–Hopf Euler characteristic obstruction to compact smooth boundaryless
manifolds modelled on arbitrary boundaryless models `I : ModelWithCorners ℝ E H` (such as
embedded submanifolds and hyperspheres modelled on `𝓡 n`), by transporting the manifold along
the canonical model-flattening diffeomorphism to a self-modelled smooth manifold.

## Main declarations

- `PaperLib.PoincareHopf.eulerChar_eq_zero_of_forall_ne_zero_of_boundaryless`: if a compact smooth
  manifold `M` modelled on a boundaryless model `I : ModelWithCorners ℝ E H` of dimension
  `n + 1 ≥ 1` admits a continuous nowhere-vanishing tangent vector field, then
  `TauCeti.eulerChar M = 0`.
- `PaperLib.PoincareHopf.exists_eq_zero_of_eulerChar_ne_zero_of_boundaryless`: contrapositive
  zero-existence theorem when `TauCeti.eulerChar M ≠ 0`.
-/

public section

noncomputable section

open Bundle Manifold Module TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.PoincareHopf

/-- **Euler characteristic obstruction for general boundaryless models.** If a compact smooth
manifold `M` modelled on a boundaryless model `I : ModelWithCorners ℝ E H` of dimension
`n + 1 ≥ 1` admits a continuous nowhere-vanishing tangent vector field, then
`TauCeti.eulerChar M = 0`. -/
theorem eulerChar_eq_zero_of_forall_ne_zero_of_boundaryless
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] {v : (x : M) → TangentSpace I x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hne : ∀ x, v x ≠ 0) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := I) M
    eulerChar M = 0 := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := I) M
  let fDiffeo := (BoundarylessModel.diffeomorph I (M := M) (1 : ℕ∞ω)).symm
  let _ : T2Space (BoundarylessModel I M) :=
    (BoundarylessModel.homeomorph I M).symm.isEmbedding.t2Space
  let _ : CompactSpace (BoundarylessModel I M) := (BoundarylessModel.homeomorph I M).compactSpace
  have : FiniteCWType (BoundarylessModel I M) :=
    FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) (BoundarylessModel I M)
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) I 1 fDiffeo := fDiffeo.isLocalDiffeomorph
  have hvb : Continuous fun x : BoundarylessModel I M ↦
      TotalSpace.mk' E x (pullbackVectorField hf v x) :=
    continuous_pullbackVectorField hf hv
  have hneb : ∀ x : BoundarylessModel I M, pullbackVectorField hf v x ≠ 0 := by
    intro x
    rw [ne_eq, pullbackVectorField_eq_zero_iff]
    exact hne (fDiffeo x)
  rw [(BoundarylessModel.homeomorph I M).eulerChar_eq]
  exact eulerChar_eq_zero_of_forall_ne_zero hE hvb hneb

/-- **Existence of a zero whenever `χ(M) ≠ 0` for general boundaryless models.** On a compact
smooth manifold `M` modelled on a boundaryless model `I : ModelWithCorners ℝ E H` of dimension
`n + 1 ≥ 1` with `TauCeti.eulerChar M ≠ 0`, every continuous tangent vector field vanishes at
some point. -/
theorem exists_eq_zero_of_eulerChar_ne_zero_of_boundaryless
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] (hχ : have : FiniteCWType M := FiniteCWType.of_isManifold (I := I) M
      eulerChar M ≠ 0)
    {v : (x : M) → TangentSpace I x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) :
    ∃ x : M, v x = 0 := by
  by_contra h
  push Not at h
  exact hχ (eulerChar_eq_zero_of_forall_ne_zero_of_boundaryless hE hv h)

end PaperLib.PoincareHopf

end
