module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.NestAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Modulus

import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Halmos's Two-Subspaces Theorem, Generic Position, Positive Angle, and Papadakis Similarity

Halmos's (1969) canonical two-subspace decomposition and Papadakis's block-diagonal similarity for
pairs of closed subspaces on a complete complex Hilbert space $H$. Two closed subspaces $N, M$ are
in **generic position** (`ClosedSubmodule.IsInGenericPosition`) when $N \cap M$, $N^\perp \cap M$,
$M^\perp \cap N$, and $M^\perp \cap N^\perp$ vanish, and have **positive angle**
(`ClosedSubmodule.HasPositiveAngle`) when $N + M$ is closed. Every generic pair is unitarily
equivalent to the graph pair $(N_B, M_B)$ of a positive contraction $B$ with $\ker B = \ker(I - B)
= \{0\}$ (`ClosedSubmodule.exists_halmosModel_of_isInGenericPosition`), proved via the operator
modulus and polar factor without Borel functional calculus, has invariant-subspace lattice
$\{0, N, M, H\}$ (`ClosedSubmodule.lat_nestAlgebra_pair_eq_of_isInGenericPosition`), and when $B$
is strictly positive satisfies $\mathrm{Alg}\{N_B, M_B\} = S_B(\mathcal{B}(H_0) \oplus
\mathcal{B}(H_0))S_B^{-1}$ (`ContinuousLinearMap.mem_nestAlgebra_halmosSubspaces_iff`).

## Main declarations

* `ClosedSubmodule.IsInGenericPosition`, `ClosedSubmodule.HasPositiveAngle`,
  `ClosedSubmodule.isInGenericPosition_mapEquiv_iff`,
  `ClosedSubmodule.hasPositiveAngle_mapEquiv_iff`,
  `ClosedSubmodule.hasPositiveAngle_of_finiteDimensional`: generic position and positive angle.
* `ContinuousLinearMap.halmosGamma`, `ClosedSubmodule.halmosSubspacePos`,
  `ClosedSubmodule.halmosSubspaceNeg`,
  `ClosedSubmodule.proj_halmosSubspacePos`--`proj_orthogonal_halmosSubspaceNeg`,
  `ClosedSubmodule.isInGenericPosition_halmosSubspace_iff`,
  `ClosedSubmodule.hasPositiveAngle_halmosSubspace_iff`: Halmos graph model and block projections.
* `ClosedSubmodule.mem_lat_nestAlgebra_pair_iff`,
  `ClosedSubmodule.lat_nestAlgebra_pair_eq_of_isInGenericPosition`: invariant-subspace lattice of a
  generic pair.
* `ClosedSubmodule.exists_halmosModel_of_isInGenericPosition`: Halmos's two-subspace theorem.
* `ContinuousLinearMap.papadakisSim`, `ContinuousLinearMap.papadakisSimInv`,
  `ContinuousLinearMap.isUnit_papadakisSim`, `ContinuousLinearMap.ringInverse_papadakisSim`,
  `ContinuousLinearMap.adjoint_papadakisSim`,
  `ContinuousLinearMap.mem_nestAlgebra_halmosSubspaces_iff`: Papadakis similarity.
* `ClosedSubmodule.exists_isInGenericPosition_and_hasPositiveAngle_euclideanSpace`,
  `ClosedSubmodule.exists_not_isInGenericPosition_euclideanSpace`,
  `ClosedSubmodule.exists_isInGenericPosition_and_not_hasPositiveAngle_lp`: finite-dimensional and
  $\ell^2(\mathbb{N})$ non-vacuity and sharpness witnesses.
-/

@[expose] public section
noncomputable section

open InnerProductSpace
open scoped ENNReal InnerProduct InnerProductSpace NNReal lp

/-! ### Part 1: Generic Position and Positive Angle -/

namespace ClosedSubmodule

section GenericPositionAndAngle

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- A linear isometric equivalence commutes with orthogonal complementation on `ClosedSubmodule`. -/
@[simp]
theorem mapEquiv_orthogonal (U : H₁ ≃ₗᵢ[ℂ] H₂) (N : ClosedSubmodule ℂ H₁) :
    (N.mapEquiv U.toContinuousLinearEquiv)ᗮ = Nᗮ.mapEquiv U.toContinuousLinearEquiv := by
  refine SetLike.ext fun y ↦ ?_
  rw [(N.mapEquiv U.toContinuousLinearEquiv).mem_orthogonal y,
    ClosedSubmodule.mem_mapEquiv_iff, N.mem_orthogonal]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxy := h (U x) (by
      rw [ClosedSubmodule.mem_mapEquiv_iff]
      change U.symm (U x) ∈ N
      rwa [U.symm_apply_apply])
    rwa [← U.apply_symm_apply y, U.inner_map_map] at hxy
  · have hx' : U.symm x ∈ N :=
      (ClosedSubmodule.mem_mapEquiv_iff U.toContinuousLinearEquiv N x).mp hx
    have hxy : ⟪U.symm x, U.symm y⟫_ℂ = 0 := h (U.symm x) hx'
    rwa [U.symm.inner_map_map] at hxy

/-- Two closed subspaces `N, M` of a complex Hilbert space are in **generic position** when all four
intersections `N ⊓ M`, `Nᗮ ⊓ M`, `Mᗮ ⊓ N`, and `Mᗮ ⊓ Nᗮ` are trivial. -/
def IsInGenericPosition (N M : ClosedSubmodule ℂ H) : Prop :=
  N ⊓ M = ⊥ ∧ Nᗮ ⊓ M = ⊥ ∧ Mᗮ ⊓ N = ⊥ ∧ Mᗮ ⊓ Nᗮ = ⊥

theorem isInGenericPosition_def (N M : ClosedSubmodule ℂ H) :
    IsInGenericPosition N M = (N ⊓ M = ⊥ ∧ Nᗮ ⊓ M = ⊥ ∧ Mᗮ ⊓ N = ⊥ ∧ Mᗮ ⊓ Nᗮ = ⊥) := rfl

@[grind =]
theorem isInGenericPosition_iff {N M : ClosedSubmodule ℂ H} :
    IsInGenericPosition N M ↔ N ⊓ M = ⊥ ∧ Nᗮ ⊓ M = ⊥ ∧ Mᗮ ⊓ N = ⊥ ∧ Mᗮ ⊓ Nᗮ = ⊥ := Iff.rfl

/-- Generic position is symmetric in the two subspaces. -/
theorem IsInGenericPosition.symm {N M : ClosedSubmodule ℂ H}
    (h : IsInGenericPosition N M) : IsInGenericPosition M N :=
  ⟨inf_comm (a := M) (b := N) ▸ h.1, h.2.2.1, h.2.1, inf_comm (a := Nᗮ) (b := Mᗮ) ▸ h.2.2.2⟩

theorem isInGenericPosition_comm {N M : ClosedSubmodule ℂ H} :
    IsInGenericPosition N M ↔ IsInGenericPosition M N :=
  ⟨IsInGenericPosition.symm, IsInGenericPosition.symm⟩

/-- Generic position is preserved by passing to orthogonal complements on a complete space. -/
theorem IsInGenericPosition.orthogonal [CompleteSpace H] {N M : ClosedSubmodule ℂ H}
    (h : IsInGenericPosition N M) : IsInGenericPosition Nᗮ Mᗮ := by
  refine ⟨inf_comm (a := Nᗮ) (b := Mᗮ) ▸ h.2.2.2, ?_, ?_, ?_⟩
  · rw [ClosedSubmodule.orthogonal_orthogonal_eq, inf_comm]; exact h.2.2.1
  · rw [ClosedSubmodule.orthogonal_orthogonal_eq, inf_comm]; exact h.2.1
  · rw [ClosedSubmodule.orthogonal_orthogonal_eq, ClosedSubmodule.orthogonal_orthogonal_eq,
      inf_comm]
    exact h.1

@[simp]
theorem isInGenericPosition_orthogonal_iff [CompleteSpace H] {N M : ClosedSubmodule ℂ H} :
    IsInGenericPosition Nᗮ Mᗮ ↔ IsInGenericPosition N M :=
  ⟨fun h ↦ by simpa only [ClosedSubmodule.orthogonal_orthogonal_eq] using h.orthogonal,
    IsInGenericPosition.orthogonal⟩

/-- Generic position is invariant under unitary equivalences (`LinearIsometryEquiv`). -/
@[simp]
theorem isInGenericPosition_mapEquiv_iff (U : H₁ ≃ₗᵢ[ℂ] H₂) (N M : ClosedSubmodule ℂ H₁) :
    IsInGenericPosition (N.mapEquiv U.toContinuousLinearEquiv)
      (M.mapEquiv U.toContinuousLinearEquiv) ↔ IsInGenericPosition N M := by
  have heq (K : ClosedSubmodule ℂ H₁) :
      K.mapEquiv U.toContinuousLinearEquiv = ⊥ ↔ K = ⊥ := by
    rw [← ClosedSubmodule.mapEquiv_bot_eq_bot U.toContinuousLinearEquiv]
    exact (ClosedSubmodule.mapEquiv U.toContinuousLinearEquiv).injective.eq_iff
  simp only [isInGenericPosition_iff, mapEquiv_orthogonal, ← ClosedSubmodule.mapEquiv_inf_eq, heq]

/-- Two closed subspaces `N, M` have **positive angle** when their algebraic sum `N + M` is closed
in `H`. -/
def HasPositiveAngle (N M : ClosedSubmodule ℂ H) : Prop :=
  IsClosed (((N.toSubmodule ⊔ M.toSubmodule : Submodule ℂ H) : Set H))

theorem hasPositiveAngle_def (N M : ClosedSubmodule ℂ H) :
    HasPositiveAngle N M =
      IsClosed (((N.toSubmodule ⊔ M.toSubmodule : Submodule ℂ H) : Set H)) := rfl

@[grind =]
theorem hasPositiveAngle_iff {N M : ClosedSubmodule ℂ H} :
    HasPositiveAngle N M ↔
      IsClosed (((N.toSubmodule ⊔ M.toSubmodule : Submodule ℂ H) : Set H)) := Iff.rfl

/-- Having positive angle is symmetric in the two subspaces. -/
theorem HasPositiveAngle.symm {N M : ClosedSubmodule ℂ H}
    (h : HasPositiveAngle N M) : HasPositiveAngle M N := by
  rwa [hasPositiveAngle_iff, sup_comm]

theorem hasPositiveAngle_comm {N M : ClosedSubmodule ℂ H} :
    HasPositiveAngle N M ↔ HasPositiveAngle M N :=
  ⟨HasPositiveAngle.symm, HasPositiveAngle.symm⟩

/-- Positive angle holds iff the closed join `N ⊔ M` coincides with the algebraic sum `N + M`. -/
theorem hasPositiveAngle_iff_toSubmodule_sup_eq {N M : ClosedSubmodule ℂ H} :
    HasPositiveAngle N M ↔ (N ⊔ M).toSubmodule = N.toSubmodule ⊔ M.toSubmodule := by
  rw [hasPositiveAngle_iff, ClosedSubmodule.toSubmodule_sup]
  refine ⟨fun h ↦ h.submodule_topologicalClosure_eq, fun h ↦ ?_⟩
  rw [← h]
  exact Submodule.isClosed_topologicalClosure _

/-- Positive angle is invariant under continuous linear equivalences (and hence under unitary
equivalences). -/
@[simp]
theorem hasPositiveAngle_mapEquiv_iff (f : H₁ ≃L[ℂ] H₂) (N M : ClosedSubmodule ℂ H₁) :
    HasPositiveAngle (N.mapEquiv f) (M.mapEquiv f) ↔ HasPositiveAngle N M := by
  have himage : (((N.mapEquiv f).toSubmodule ⊔ (M.mapEquiv f).toSubmodule : Submodule ℂ H₂) :
      Set H₂) = f '' (((N.toSubmodule ⊔ M.toSubmodule : Submodule ℂ H₁) : Set H₁)) := by
    rw [ClosedSubmodule.mapEquiv_apply, ClosedSubmodule.mapEquiv_apply, ← Submodule.map_sup,
      Submodule.map_coe]
    rfl
  rw [hasPositiveAngle_iff, hasPositiveAngle_iff, himage]
  exact f.toHomeomorph.isClosed_image

/-- On a finite-dimensional complex inner product space, every pair of closed subspaces has positive
angle. -/
theorem hasPositiveAngle_of_finiteDimensional [FiniteDimensional ℂ H]
    (N M : ClosedSubmodule ℂ H) : HasPositiveAngle N M :=
  Submodule.isClosed_of_finiteDimensional (N.toSubmodule ⊔ M.toSubmodule)

end GenericPositionAndAngle

end ClosedSubmodule

/-! ### Part 2: Canonical Halmos Graph-Subspace Model and Projection Calculus -/

namespace ContinuousLinearMap

section HalmosGammaDef

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- The Halmos resolvent operator `Γ_B = (1 + B * B)⁻¹` for a bounded operator `B : H₀ →L[ℂ] H₀`.
When `B` is self-adjoint on a complete space, `1 + B * B` is strictly positive, so `halmosGamma B`
is strictly positive, self-adjoint, and commutes with `B`. -/
def halmosGamma (B : H₀ →L[ℂ] H₀) : H₀ →L[ℂ] H₀ :=
  Ring.inverse (1 + B * B)

theorem halmosGamma_def (B : H₀ →L[ℂ] H₀) : halmosGamma B = Ring.inverse (1 + B * B) := rfl

/-- Negating `B` leaves `halmosGamma B` unchanged. -/
@[simp]
theorem halmosGamma_neg (B : H₀ →L[ℂ] H₀) : halmosGamma (-B) = halmosGamma B := by
  simp only [halmosGamma_def, neg_mul_neg]

end HalmosGammaDef

section HalmosGammaComplete

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- For self-adjoint `B`, `1 + B * B` is strictly positive (`≥ 1`). -/
theorem isStrictlyPositive_one_add_mul_self {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    IsStrictlyPositive (1 + B * B) := by
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, 1, zero_lt_one, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_add, star_one, star_mul, hB.star_eq]
  · have hBx : ⟪x, (B * B) x⟫_ℂ = ⟪B x, B x⟫_ℂ := by
      change ⟪x, B (B x)⟫_ℂ = ⟪B x, B x⟫_ℂ
      rw [← adjoint_inner_left, hB.adjoint_eq]
    change 1 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x + (B * B) x⟫_ℂ
    rw [inner_add_right, hBx, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg ‖B x‖)

/-- For self-adjoint `B`, `1 + B * B` is a unit in `H₀ →L[ℂ] H₀`. -/
theorem isUnit_one_add_mul_self {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) : IsUnit (1 + B * B) :=
  (isStrictlyPositive_one_add_mul_self hB).isUnit

/-- For self-adjoint `B`, `halmosGamma B` is strictly positive. -/
theorem isStrictlyPositive_halmosGamma {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    IsStrictlyPositive (halmosGamma B) := (isStrictlyPositive_one_add_mul_self hB).ringInverse

/-- For self-adjoint `B`, `halmosGamma B` is nonnegative in the Loewner order. -/
theorem halmosGamma_nonneg {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) : 0 ≤ halmosGamma B :=
  (isStrictlyPositive_halmosGamma hB).nonneg

/-- For self-adjoint `B`, `halmosGamma B` is self-adjoint. -/
theorem isSelfAdjoint_halmosGamma {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (halmosGamma B) :=
  (nonneg_iff_isPositive.mp (halmosGamma_nonneg hB)).isSelfAdjoint

@[simp]
theorem adjoint_halmosGamma {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (halmosGamma B).adjoint = halmosGamma B := (isSelfAdjoint_halmosGamma hB).adjoint_eq

/-- Left inverse identity `halmosGamma B * (1 + B * B) = 1` for self-adjoint `B`. -/
@[simp]
theorem halmosGamma_mul_one_add {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    halmosGamma B * (1 + B * B) = 1 := Ring.inverse_mul_cancel _ (isUnit_one_add_mul_self hB)

/-- Right inverse identity `(1 + B * B) * halmosGamma B = 1` for self-adjoint `B`. -/
@[simp]
theorem one_add_mul_halmosGamma {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (1 + B * B) * halmosGamma B = 1 := Ring.mul_inverse_cancel _ (isUnit_one_add_mul_self hB)

/-- For self-adjoint `B`, `halmosGamma B` commutes with `B`. -/
theorem commute_halmosGamma {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    Commute (halmosGamma B) B := by
  have hcomm : (1 + B * B) * B = B * (1 + B * B) := by
    rw [add_mul, mul_add, one_mul, mul_one, mul_assoc]
  calc halmosGamma B * B
      = halmosGamma B * B * ((1 + B * B) * halmosGamma B) := by
          rw [one_add_mul_halmosGamma hB, mul_one]
    _ = halmosGamma B * (B * (1 + B * B)) * halmosGamma B := by simp only [mul_assoc]
    _ = (halmosGamma B * (1 + B * B)) * (B * halmosGamma B) := by
          rw [← hcomm]; simp only [mul_assoc]
    _ = B * halmosGamma B := by rw [halmosGamma_mul_one_add hB, one_mul]

end HalmosGammaComplete
end ContinuousLinearMap

namespace ClosedSubmodule

section HalmosSubspaces

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- The positive Halmos graph subspace `{(x, B x) | x ∈ H₀}` in `WithLp 2 (H₀ × H₀)`. -/
def halmosSubspacePos (B : H₀ →L[ℂ] H₀) : ClosedSubmodule ℂ (WithLp 2 (H₀ × H₀)) where
  toSubmodule := (B ∘L WithLp.fstL 2 ℂ H₀ H₀ - WithLp.sndL 2 ℂ H₀ H₀).ker
  isClosed' := ContinuousLinearMap.isClosed_ker _

/-- The negative Halmos graph subspace `{(x, -B x) | x ∈ H₀}` in `WithLp 2 (H₀ × H₀)`. -/
def halmosSubspaceNeg (B : H₀ →L[ℂ] H₀) : ClosedSubmodule ℂ (WithLp 2 (H₀ × H₀)) :=
  halmosSubspacePos (-B)

theorem halmosSubspacePos_def (B : H₀ →L[ℂ] H₀) :
    halmosSubspacePos B =
      ⟨(B ∘L WithLp.fstL 2 ℂ H₀ H₀ - WithLp.sndL 2 ℂ H₀ H₀).ker,
        ContinuousLinearMap.isClosed_ker _⟩ := rfl

theorem halmosSubspaceNeg_def (B : H₀ →L[ℂ] H₀) :
    halmosSubspaceNeg B = halmosSubspacePos (-B) := rfl

@[simp, grind =]
theorem mem_halmosSubspacePos_iff (B : H₀ →L[ℂ] H₀) (v : WithLp 2 (H₀ × H₀)) :
    v ∈ halmosSubspacePos B ↔ v.snd = B v.fst := by
  change B v.fst - v.snd = 0 ↔ v.snd = B v.fst
  rw [sub_eq_zero, eq_comm]

@[simp, grind =]
theorem mem_halmosSubspaceNeg_iff (B : H₀ →L[ℂ] H₀) (v : WithLp 2 (H₀ × H₀)) :
    v ∈ halmosSubspaceNeg B ↔ v.snd = -B v.fst := by
  simp [halmosSubspaceNeg_def]

/-- Algebraic sum membership for the Halmos graph pair: `v ∈ N_B + M_B` iff `v.snd ∈ B.range`. -/
theorem mem_sup_halmosSubspace_iff (B : H₀ →L[ℂ] H₀) (v : WithLp 2 (H₀ × H₀)) :
    v ∈ (halmosSubspacePos B).toSubmodule ⊔ (halmosSubspaceNeg B).toSubmodule ↔
      v.snd ∈ B.range := by
  rw [Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [ClosedSubmodule.mem_toSubmodule_iff, mem_halmosSubspacePos_iff] at hv₁
    rw [ClosedSubmodule.mem_toSubmodule_iff, mem_halmosSubspaceNeg_iff] at hv₂
    refine ⟨v₁.fst - v₂.fst, ?_⟩
    change B (v₁.fst - v₂.fst) = v₁.snd + v₂.snd
    rw [map_sub, hv₁, hv₂, sub_eq_add_neg]
  · rintro ⟨w, hw⟩
    have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
    let x₁ : H₀ := (2 : ℂ)⁻¹ • (v.fst + w)
    let x₂ : H₀ := (2 : ℂ)⁻¹ • (v.fst - w)
    refine ⟨WithLp.toLp 2 (x₁, B x₁), by simp, WithLp.toLp 2 (x₂, -B x₂), by simp, ?_⟩
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change x₁ + x₂ = v.fst
      dsimp only [x₁, x₂]
      rw [← smul_add, show v.fst + w + (v.fst - w) = (2 : ℂ) • v.fst by rw [two_smul]; abel,
        inv_smul_smul₀ htwo]
    · change B x₁ + -B x₂ = v.snd
      dsimp only [x₁, x₂]
      rw [map_smul, map_smul, map_add, map_sub, ← smul_neg, ← smul_add,
        show B v.fst + B w + -(B v.fst - B w) = (2 : ℂ) • B w by rw [two_smul]; abel,
        inv_smul_smul₀ htwo]
      exact hw

/-- For any bounded operator `B`, the Halmos graph pair has positive angle iff `B.range` is
closed. -/
theorem hasPositiveAngle_halmosSubspace_iff_isClosed_range (B : H₀ →L[ℂ] H₀) :
    HasPositiveAngle (halmosSubspacePos B) (halmosSubspaceNeg B) ↔
      IsClosed (B.range : Set H₀) := by
  have hpre : (((halmosSubspacePos B).toSubmodule ⊔ (halmosSubspaceNeg B).toSubmodule :
      Submodule ℂ (WithLp 2 (H₀ × H₀))) : Set (WithLp 2 (H₀ × H₀))) =
      WithLp.sndL 2 ℂ H₀ H₀ ⁻¹' (B.range : Set H₀) := by
    ext v; exact mem_sup_halmosSubspace_iff B v
  rw [hasPositiveAngle_iff, hpre]
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage (WithLp.sndL 2 ℂ H₀ H₀).continuous⟩
  have heq : (B.range : Set H₀) =
      WithLp.inrL 2 ℂ H₀ H₀ ⁻¹' (WithLp.sndL 2 ℂ H₀ H₀ ⁻¹' (B.range : Set H₀)) := by
    ext y; simp
  rw [heq]
  exact h.preimage (WithLp.inrL 2 ℂ H₀ H₀).continuous

/-- Orthogonal complement characterization of `halmosSubspacePos B` when `B` is self-adjoint. -/
@[grind =]
theorem mem_orthogonal_halmosSubspacePos_iff [CompleteSpace H₀] {B : H₀ →L[ℂ] H₀}
    (hB : IsSelfAdjoint B) (v : WithLp 2 (H₀ × H₀)) :
    v ∈ (halmosSubspacePos B)ᗮ ↔ v.fst = -B v.snd := by
  rw [mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun hv w hw ↦ ?_⟩
  · refine eq_neg_of_add_eq_zero_left (ext_inner_left ℂ fun x ↦ ?_)
    have hx := h (WithLp.toLp 2 (x, B x)) (by simp)
    rw [WithLp.prod_inner_apply] at hx
    change ⟪x, v.fst⟫_ℂ + ⟪B x, v.snd⟫_ℂ = 0 at hx
    rw [← ContinuousLinearMap.adjoint_inner_right, hB.adjoint_eq] at hx
    rw [inner_add_right, hx, inner_zero_right]
  · rw [mem_halmosSubspacePos_iff] at hw
    rw [WithLp.prod_inner_apply]
    change ⟪w.fst, v.fst⟫_ℂ + ⟪w.snd, v.snd⟫_ℂ = 0
    rw [hv, hw, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_right, hB.adjoint_eq,
      neg_add_cancel]

/-- Orthogonal complement characterization of `halmosSubspaceNeg B` when `B` is self-adjoint. -/
@[grind =]
theorem mem_orthogonal_halmosSubspaceNeg_iff [CompleteSpace H₀] {B : H₀ →L[ℂ] H₀}
    (hB : IsSelfAdjoint B) (v : WithLp 2 (H₀ × H₀)) :
    v ∈ (halmosSubspaceNeg B)ᗮ ↔ v.fst = B v.snd := by
  simpa [halmosSubspaceNeg_def] using mem_orthogonal_halmosSubspacePos_iff hB.neg v

section ProjectionsAndCharacterization

variable [CompleteSpace H₀]

/-- Explicit `2 × 2` block-operator formula for the orthogonal projection onto
`halmosSubspacePos B` when `B` is self-adjoint. -/
theorem proj_halmosSubspacePos {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (halmosSubspacePos B).proj =
      ContinuousLinearMap.blockOp B.halmosGamma (B.halmosGamma ∘L B)
        (B.halmosGamma ∘L B) (B.halmosGamma ∘L B ∘L B) := by
  set Γ := B.halmosGamma
  set P := ContinuousLinearMap.blockOp Γ (Γ ∘L B) (Γ ∘L B) (Γ ∘L B ∘L B)
  have hΓsa : IsSelfAdjoint Γ := ContinuousLinearMap.isSelfAdjoint_halmosGamma hB
  have hcomm : Γ * B = B * Γ := ContinuousLinearMap.commute_halmosGamma hB
  have hΓB (x : H₀) : Γ (B x) = B (Γ x) := DFunLike.congr_fun hcomm x
  have hΓBB (x : H₀) : Γ x + Γ (B (B x)) = x := by
    have h := DFunLike.congr_fun (ContinuousLinearMap.halmosGamma_mul_one_add hB) x
    change Γ (x + B (B x)) = x at h
    rwa [map_add] at h
  have hPsa : IsSelfAdjoint P := by
    refine ContinuousLinearMap.isSelfAdjoint_blockOp_iff.mpr ⟨hΓsa, ?_, ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, hB.adjoint_eq, hΓsa.adjoint_eq]
      change (B * B) * Γ = Γ * (B * B)
      rw [mul_assoc, ← hcomm, ← mul_assoc, ← hcomm, mul_assoc]
    · rw [ContinuousLinearMap.adjoint_comp, hB.adjoint_eq, hΓsa.adjoint_eq]
      exact hcomm
  ext v : 1
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [ClosedSubmodule.mem_toSubmodule_iff, mem_halmosSubspacePos_iff]
    simp only [P, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      ContinuousLinearMap.comp_apply, map_add, hΓB]
  · have hPw : P w = w := by
      rw [ClosedSubmodule.mem_toSubmodule_iff, mem_halmosSubspacePos_iff] at hw
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change Γ w.fst + Γ (B w.snd) = w.fst
        rw [hw, hΓBB]
      · change Γ (B w.fst) + Γ (B (B w.snd)) = w.snd
        rw [hw, hΓB, hΓB (B (B w.fst)), ← map_add, hΓBB]
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hPsa.adjoint_eq, hPw, sub_self]

/-- Explicit `2 × 2` block-operator formula for the orthogonal projection onto
`(halmosSubspacePos B)ᗮ` when `B` is self-adjoint. -/
theorem proj_orthogonal_halmosSubspacePos {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (halmosSubspacePos B)ᗮ.proj =
      ContinuousLinearMap.blockOp (B.halmosGamma ∘L B ∘L B) (-(B.halmosGamma ∘L B))
        (-(B.halmosGamma ∘L B)) B.halmosGamma := by
  have h1 : 1 - B.halmosGamma = B.halmosGamma ∘L B ∘L B := by
    have h := ContinuousLinearMap.halmosGamma_mul_one_add hB
    rw [mul_add, mul_one] at h
    exact (eq_sub_of_add_eq' h).symm
  have h2 : 1 - B.halmosGamma ∘L B ∘L B = B.halmosGamma := by rw [← h1, sub_sub_cancel]
  rw [ClosedSubmodule.proj_orthogonal, proj_halmosSubspacePos hB,
    ← ContinuousLinearMap.blockOp_one, ← ContinuousLinearMap.blockOp_sub, h1, h2, zero_sub]

/-- Explicit `2 × 2` block-operator formula for the orthogonal projection onto
`halmosSubspaceNeg B` when `B` is self-adjoint. -/
theorem proj_halmosSubspaceNeg {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (halmosSubspaceNeg B).proj =
      ContinuousLinearMap.blockOp B.halmosGamma (-(B.halmosGamma ∘L B))
        (-(B.halmosGamma ∘L B)) (B.halmosGamma ∘L B ∘L B) := by
  rw [halmosSubspaceNeg_def, proj_halmosSubspacePos hB.neg, ContinuousLinearMap.halmosGamma_neg]
  simp [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]

/-- Explicit `2 × 2` block-operator formula for the orthogonal projection onto
`(halmosSubspaceNeg B)ᗮ` when `B` is self-adjoint. -/
theorem proj_orthogonal_halmosSubspaceNeg {B : H₀ →L[ℂ] H₀} (hB : IsSelfAdjoint B) :
    (halmosSubspaceNeg B)ᗮ.proj =
      ContinuousLinearMap.blockOp (B.halmosGamma ∘L B ∘L B) (B.halmosGamma ∘L B)
        (B.halmosGamma ∘L B) B.halmosGamma := by
  rw [halmosSubspaceNeg_def, proj_orthogonal_halmosSubspacePos hB.neg,
    ContinuousLinearMap.halmosGamma_neg]
  simp [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]

/-- For self-adjoint `B`, the Halmos graph pair `(halmosSubspacePos B, halmosSubspaceNeg B)` is in
generic position iff `ker B = ⊥` and `ker (1 - B * B) = ⊥`. -/
theorem isInGenericPosition_halmosSubspace_iff_ker_one_sub_mul {B : H₀ →L[ℂ] H₀}
    (hB : IsSelfAdjoint B) :
    IsInGenericPosition (halmosSubspacePos B) (halmosSubspaceNeg B) ↔
      B.ker = ⊥ ∧ (1 - B * B).ker = ⊥ := by
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  have hbot (K : ClosedSubmodule ℂ (WithLp 2 (H₀ × H₀))) : K = ⊥ ↔ ∀ v ∈ K, v = 0 :=
    ⟨fun h v hv ↦ by rwa [h, ClosedSubmodule.mem_bot] at hv,
      fun h ↦ le_bot_iff.mp fun v hv ↦ ClosedSubmodule.mem_bot.mpr (h v hv)⟩
  have h1 : halmosSubspacePos B ⊓ halmosSubspaceNeg B = ⊥ ↔ B.ker = ⊥ := by
    rw [hbot, Submodule.eq_bot_iff]
    refine ⟨fun h x hx ↦ ?_, fun h v hv ↦ ?_⟩
    · have hBx : B x = 0 := hx
      exact congrArg WithLp.fst (h (WithLp.toLp 2 (x, (0 : H₀))) (by simp [hBx]))
    · obtain ⟨hp, hn⟩ := ClosedSubmodule.mem_inf.mp hv
      rw [mem_halmosSubspacePos_iff] at hp; rw [mem_halmosSubspaceNeg_iff] at hn
      have h2B : (2 : ℂ) • B v.fst = 0 := by
        rw [two_smul]
        exact (congrArg₂ (· + ·) hp.symm (neg_eq_iff_eq_neg.mp hn.symm)).trans
          (add_neg_cancel v.snd)
      have hfst : v.fst = 0 := h v.fst ((smul_eq_zero.mp h2B).resolve_left htwo)
      have hsnd : v.snd = 0 := by rw [hp, hfst, map_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  have h4 : (halmosSubspaceNeg B)ᗮ ⊓ (halmosSubspacePos B)ᗮ = ⊥ ↔ B.ker = ⊥ := by
    rw [hbot, Submodule.eq_bot_iff]
    refine ⟨fun h x hx ↦ ?_, fun h v hv ↦ ?_⟩
    · have hBx : B x = 0 := hx
      exact congrArg WithLp.snd (h (WithLp.toLp 2 ((0 : H₀), x))
        (by simp [mem_orthogonal_halmosSubspacePos_iff hB,
          mem_orthogonal_halmosSubspaceNeg_iff hB, hBx]))
    · obtain ⟨hn, hp⟩ := ClosedSubmodule.mem_inf.mp hv
      rw [mem_orthogonal_halmosSubspaceNeg_iff hB] at hn
      rw [mem_orthogonal_halmosSubspacePos_iff hB] at hp
      have h2B : (2 : ℂ) • B v.snd = 0 := by
        rw [two_smul]
        exact (congrArg₂ (· + ·) hn.symm (neg_eq_iff_eq_neg.mp hp.symm)).trans
          (add_neg_cancel v.fst)
      have hsnd : v.snd = 0 := h v.snd ((smul_eq_zero.mp h2B).resolve_left htwo)
      have hfst : v.fst = 0 := by rw [hn, hsnd, map_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  have h2 : (halmosSubspacePos B)ᗮ ⊓ halmosSubspaceNeg B = ⊥ ↔ (1 - B * B).ker = ⊥ := by
    rw [hbot, Submodule.eq_bot_iff]
    refine ⟨fun h x hx ↦ ?_, fun h v hv ↦ ?_⟩
    · have hBB : B (B x) = x := (sub_eq_zero.mp (show x - B (B x) = 0 from hx)).symm
      exact congrArg WithLp.fst (h (WithLp.toLp 2 (x, -B x))
        (by simp [mem_orthogonal_halmosSubspacePos_iff hB, hBB]))
    · obtain ⟨hp, hn⟩ := ClosedSubmodule.mem_inf.mp hv
      rw [mem_orthogonal_halmosSubspacePos_iff hB] at hp; rw [mem_halmosSubspaceNeg_iff] at hn
      have hBB : B (B v.fst) = v.fst := by
        calc B (B v.fst) = -B (-B v.fst) := by rw [map_neg, neg_neg]
          _ = -B v.snd := by rw [← hn]
          _ = v.fst := hp.symm
      have hfst : v.fst = 0 := h v.fst (show v.fst - B (B v.fst) = 0 by rw [hBB, sub_self])
      have hsnd : v.snd = 0 := by rw [hn, hfst, map_zero, neg_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  have h3 : (halmosSubspaceNeg B)ᗮ ⊓ halmosSubspacePos B = ⊥ ↔ (1 - B * B).ker = ⊥ := by
    rw [hbot, Submodule.eq_bot_iff]
    refine ⟨fun h x hx ↦ ?_, fun h v hv ↦ ?_⟩
    · have hBB : B (B x) = x := (sub_eq_zero.mp (show x - B (B x) = 0 from hx)).symm
      exact congrArg WithLp.fst (h (WithLp.toLp 2 (x, B x))
        (by simp [mem_orthogonal_halmosSubspaceNeg_iff hB, hBB]))
    · obtain ⟨hn, hp⟩ := ClosedSubmodule.mem_inf.mp hv
      rw [mem_orthogonal_halmosSubspaceNeg_iff hB] at hn; rw [mem_halmosSubspacePos_iff] at hp
      have hBB : B (B v.fst) = v.fst := by rw [← hp, ← hn]
      have hfst : v.fst = 0 := h v.fst (show v.fst - B (B v.fst) = 0 by rw [hBB, sub_self])
      have hsnd : v.snd = 0 := by rw [hp, hfst, map_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)
  rw [isInGenericPosition_iff, h1, h2, h3, h4]; tauto

/-- For a positive operator `0 ≤ B`, the Halmos graph pair
`(halmosSubspacePos B, halmosSubspaceNeg B)` is in generic position if and only if `B.ker = ⊥` and
`(1 - B).ker = ⊥`. -/
theorem isInGenericPosition_halmosSubspace_iff {B : H₀ →L[ℂ] H₀} (hB : 0 ≤ B) :
    IsInGenericPosition (halmosSubspacePos B) (halmosSubspaceNeg B) ↔
      B.ker = ⊥ ∧ (1 - B).ker = ⊥ := by
  have hBpos : B.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  rw [isInGenericPosition_halmosSubspace_iff_ker_one_sub_mul hBpos.isSelfAdjoint]
  refine and_congr_right fun _ ↦ ?_
  have h1B : IsStrictlyPositive (1 + B) :=
    ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨(IsSelfAdjoint.one _).add hBpos.isSelfAdjoint, 1, zero_lt_one, fun x ↦ by
        change 1 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x + B x⟫_ℂ
        rw [inner_add_right, map_add, inner_self_eq_norm_sq, one_mul]
        exact le_add_of_nonneg_right (hBpos.re_inner_nonneg_right x)⟩
  have hfac : (1 - B * B : H₀ →L[ℂ] H₀) = (1 + B) * (1 - B) := by
    ext x; change x - B (B x) = (x - B x) + B (x - B x); rw [map_sub]; abel
  have hker : (1 - B * B).ker = (1 - B).ker := by
    ext x; change (1 - B * B) x = 0 ↔ (1 - B) x = 0
    rw [hfac]; change (1 + B) ((1 - B) x) = 0 ↔ (1 - B) x = 0
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp h1B.isUnit).injective
    exact ⟨fun hx ↦ hinj (hx.trans (map_zero _).symm), fun hx ↦ by rw [hx, map_zero]⟩
  rw [hker]

/-- For self-adjoint `B` with `B.ker = ⊥`, the Halmos graph pair
`(halmosSubspacePos B, halmosSubspaceNeg B)` has positive angle if and only if `IsUnit B`. -/
theorem hasPositiveAngle_halmosSubspace_iff_of_isSelfAdjoint {B : H₀ →L[ℂ] H₀}
    (hB : IsSelfAdjoint B) (hker : B.ker = ⊥) :
    HasPositiveAngle (halmosSubspacePos B) (halmosSubspaceNeg B) ↔ IsUnit B := by
  rw [hasPositiveAngle_halmosSubspace_iff_isClosed_range, ContinuousLinearMap.isUnit_iff_bijective]
  have hdense : B.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
      hB.adjoint_eq, hker]
  refine ⟨fun hcl ↦ ⟨LinearMap.ker_eq_bot.mp hker, fun y ↦ ?_⟩, fun ⟨_, hsurj⟩ ↦ ?_⟩
  · have htop : B.range = ⊤ := by rw [← hcl.submodule_topologicalClosure_eq, hdense]
    have hy : y ∈ B.range := by rw [htop]; trivial
    exact hy
  · have htop : (B.range : Set H₀) = Set.univ := Set.eq_univ_of_forall fun y ↦ hsurj y
    rw [htop]; exact isClosed_univ

/-- For a positive operator `0 ≤ B` with `B.ker = ⊥`, the Halmos graph pair
`(halmosSubspacePos B, halmosSubspaceNeg B)` has positive angle if and only if `IsUnit B`. -/
theorem hasPositiveAngle_halmosSubspace_iff {B : H₀ →L[ℂ] H₀}
    (hB : 0 ≤ B) (hker : B.ker = ⊥) :
    HasPositiveAngle (halmosSubspacePos B) (halmosSubspaceNeg B) ↔ IsUnit B :=
  hasPositiveAngle_halmosSubspace_iff_of_isSelfAdjoint
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint hker

end ProjectionsAndCharacterization

end HalmosSubspaces

/-! ### Part 2b: Invariant-Subspace Lattice of a Generic Pair -/

section LatGenericPair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma rankOne_mem_nestAlgebra_pair_left {N M : ClosedSubmodule ℂ H}
    {x y : H} (hx : x ∈ N) (hy : y ∈ Mᗮ) :
    rankOne ℂ x y ∈ NestAlgebra.nestAlgebra ({N, M} : Set (ClosedSubmodule ℂ H)) := by
  rw [NestAlgebra.mem_nestAlgebra_iff]
  rintro P (rfl | rfl) z hz
  · rw [rankOne_apply]; exact P.toSubmodule.smul_mem _ hx
  · have h0 : ⟪y, z⟫_ℂ = 0 := inner_eq_zero_symm.mp ((P.mem_orthogonal y).mp hy z hz)
    rw [rankOne_apply, h0, zero_smul]; exact P.toSubmodule.zero_mem

private lemma le_of_not_le_pair {N M L : ClosedSubmodule ℂ H}
    (hL : ∀ T ∈ NestAlgebra.nestAlgebra ({N, M} : Set (ClosedSubmodule ℂ H)), ∀ x ∈ L, T x ∈ L)
    (hnot : ¬ L ≤ M) : N ≤ L := by
  obtain ⟨z, hzL, hzM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  set y : H := Mᗮ.proj z
  have hyM : y ∈ Mᗮ := Mᗮ.proj_apply_mem z
  have hy0 : y ≠ 0 := by
    intro h0
    rw [ClosedSubmodule.proj_apply_eq_zero_iff, ClosedSubmodule.orthogonal_orthogonal_eq] at h0
    exact hzM h0
  have hinner : ⟪y, z⟫_ℂ ≠ 0 := by
    have heq : ⟪y, z⟫_ℂ = (‖y‖ ^ 2 : ℂ) := by
      calc ⟪y, z⟫_ℂ = ⟪Mᗮ.proj (Mᗮ.proj z), z⟫_ℂ := by rw [ClosedSubmodule.proj_apply_idem]
        _ = ⟪Mᗮ.proj z, Mᗮ.proj z⟫_ℂ := ClosedSubmodule.inner_proj_left_eq_right Mᗮ _ z
        _ = (‖y‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K y
    rw [heq]
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
  intro x hx
  have hmem : rankOne ℂ x y z ∈ L :=
    hL _ (rankOne_mem_nestAlgebra_pair_left hx hyM) z hzL
  rw [rankOne_apply] at hmem
  have hsmul : (⟪y, z⟫_ℂ)⁻¹ • (⟪y, z⟫_ℂ • x) ∈ L := L.toSubmodule.smul_mem (⟪y, z⟫_ℂ)⁻¹ hmem
  rwa [inv_smul_smul₀ hinner] at hsmul

/-- If `N ⊓ M = ⊥` and `Mᗮ ⊓ Nᗮ = ⊥` (equivalently `N ⊔ M = ⊤`), then a closed subspace `L` is
invariant under `NestAlgebra.nestAlgebra {N, M}` iff `L ∈ {⊥, N, M, ⊤}`. -/
theorem mem_lat_nestAlgebra_pair_iff {N M L : ClosedSubmodule ℂ H}
    (hinf : N ⊓ M = ⊥) (hinf_orth : Mᗮ ⊓ Nᗮ = ⊥) :
    (∀ T ∈ NestAlgebra.nestAlgebra ({N, M} : Set (ClosedSubmodule ℂ H)), ∀ x ∈ L, T x ∈ L) ↔
      L ∈ ({⊥, N, M, ⊤} : Set (ClosedSubmodule ℂ H)) := by
  refine ⟨fun hL ↦ ?_, fun hmem T hT x hx ↦ ?_⟩
  · have hpair : ({N, M} : Set (ClosedSubmodule ℂ H)) = {M, N} := Set.pair_comm N M
    by_cases hLN : L ≤ N <;> by_cases hLM : L ≤ M
    · left; exact le_bot_iff.mp (hinf ▸ le_inf hLN hLM)
    · right; left; exact le_antisymm hLN (le_of_not_le_pair hL hLM)
    · right; right; left; exact le_antisymm hLM (le_of_not_le_pair (hpair ▸ hL) hLN)
    · right; right; right
      have hNL : N ≤ L := le_of_not_le_pair hL hLM
      have hML : M ≤ L := le_of_not_le_pair (hpair ▸ hL) hLN
      have hsup : N ⊔ M = ⊤ := by
        rw [← ClosedSubmodule.orthogonal_eq_bot_iff, ← ClosedSubmodule.inf_orthogonal, inf_comm]
        exact hinf_orth
      exact top_le_iff.mp (hsup ▸ sup_le hNL hML)
  · rcases hmem with rfl | rfl | rfl | rfl
    · rw [ClosedSubmodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    · exact hT L (by simp) x hx
    · exact hT L (by simp) x hx
    · exact ClosedSubmodule.mem_top

/-- For any pair of closed subspaces `N, M` in generic position, the invariant-subspace lattice of
`NestAlgebra.nestAlgebra {N, M}` is precisely `{⊥, N, M, ⊤}`. -/
theorem lat_nestAlgebra_pair_eq_of_isInGenericPosition {N M L : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    (∀ T ∈ NestAlgebra.nestAlgebra ({N, M} : Set (ClosedSubmodule ℂ H)), ∀ x ∈ L, T x ∈ L) ↔
      L ∈ ({⊥, N, M, ⊤} : Set (ClosedSubmodule ℂ H)) :=
  mem_lat_nestAlgebra_pair_iff hgen.1 hgen.2.2.2

end LatGenericPair

/-! ### Part 3: Halmos's Two-Subspaces Unitary Equivalence Theorem -/

section HalmosTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma ker_proj_add_proj_sub_one {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    (N.proj + M.proj - 1).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : N.proj x + M.proj x = x :=
    sub_eq_zero.mp (show N.proj x + M.proj x - x = 0 from hx)
  have hPx : N.proj x = Mᗮ.proj x := by
    rw [ClosedSubmodule.proj_orthogonal_apply]
    exact eq_sub_of_add_eq hx'
  have hmem1 : N.proj x ∈ Mᗮ ⊓ N := ⟨hPx ▸ Mᗮ.proj_apply_mem x, N.proj_apply_mem x⟩
  rw [hgen.2.2.1, ClosedSubmodule.mem_bot] at hmem1
  have hxN : x ∈ Nᗮ := (ClosedSubmodule.proj_apply_eq_zero_iff N).mp hmem1
  have hQx : M.proj x = x := by rw [hmem1, zero_add] at hx'; exact hx'
  have hmem2 : x ∈ Nᗮ ⊓ M := ⟨hxN, (ClosedSubmodule.proj_apply_eq_self_iff M).mp hQx⟩
  rwa [hgen.2.1, ClosedSubmodule.mem_bot] at hmem2

private lemma ker_proj_sub_proj {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    (N.proj - M.proj).ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : N.proj x = M.proj x := sub_eq_zero.mp (show N.proj x - M.proj x = 0 from hx)
  have hmem1 : N.proj x ∈ N ⊓ M := ⟨N.proj_apply_mem x, hx' ▸ M.proj_apply_mem x⟩
  rw [hgen.1, ClosedSubmodule.mem_bot] at hmem1
  have hmem2 : x ∈ Mᗮ ⊓ Nᗮ :=
    ⟨(ClosedSubmodule.proj_apply_eq_zero_iff M).mp (hx'.symm.trans hmem1),
      (ClosedSubmodule.proj_apply_eq_zero_iff N).mp hmem1⟩
  rwa [hgen.2.2.2, ClosedSubmodule.mem_bot] at hmem2

private lemma isPositive_comp_of_commute {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) (hcomm : Commute A B) :
    (A ∘L B).IsPositive := by
  have hA0 : 0 ≤ A := ContinuousLinearMap.nonneg_iff_isPositive.mpr hA
  set R : E →L[ℂ] E := CFC.sqrt A
  have hRsa : IsSelfAdjoint R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  have hRR : R ∘L R = A := CFC.sqrt_mul_sqrt_self A hA0
  have hcommR : Commute R B := hcomm.cfcₙ_nnreal NNReal.sqrt
  have hAB : A ∘L B = R ∘L B ∘L R.adjoint := by
    rw [hRsa.adjoint_eq, ← hRR, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_assoc, hcommR.eq,
      ← mul_assoc]
  rw [hAB]
  exact hB.conj_adjoint R

private def restrictSubspaceCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : ClosedSubmodule ℂ E) {T : E →L[ℂ] E} (hinv : ∀ x ∈ K, T x ∈ K) : K →L[ℂ] K :=
  (T.comp K.toSubmodule.subtypeL).codRestrict K.toSubmodule fun x ↦ hinv x.1 x.2

@[simp]
private lemma coe_restrictSubspaceCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : ClosedSubmodule ℂ E) {T : E →L[ℂ] E} (hinv : ∀ x ∈ K, T x ∈ K) (x : K) :
    (restrictSubspaceCLM K hinv x : E) = T x := rfl

private lemma isPositive_restrictSubspaceCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℂ E) {T : E →L[ℂ] E}
    (hinv : ∀ x ∈ K, T x ∈ K) (hT : T.IsPositive) :
    (restrictSubspaceCLM K hinv).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; exact hT.isSymmetric x.1 y.1
  · change 0 ≤ RCLike.re ⟪(restrictSubspaceCLM K hinv x : E), (x : E)⟫_ℂ
    exact hT.re_inner_nonneg_left x.1

private lemma halmosNeg_eq_orthogonal {D : H →L[ℂ] H} (hDsa : IsSelfAdjoint D)
    (hkerD : D.ker = ⊥) :
    (ClosedSubmodule.mk (D.modulus - D).ker (ContinuousLinearMap.isClosed_ker _))ᗮ =
      ⟨(D.modulus + D).ker, ContinuousLinearMap.isClosed_ker _⟩ := by
  set H₀ : ClosedSubmodule ℂ H := ⟨(D.modulus - D).ker, ContinuousLinearMap.isClosed_ker _⟩
  set Hneg : ClosedSubmodule ℂ H := ⟨(D.modulus + D).ker, ContinuousLinearMap.isClosed_ker _⟩
  set L : ClosedSubmodule ℂ H := ⟨(D.modulus + D).range.topologicalClosure, isClosed_closure⟩
  have hcommD : Commute D D.modulus := ContinuousLinearMap.commute_modulus_of_commute (by
    rw [hDsa.adjoint_eq, ← ContinuousLinearMap.mul_def]
    exact Commute.mul_right (Commute.refl D) (Commute.refl D))
  have hDmod_sq : D.modulus * D.modulus = D * D := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hDsa.adjoint_eq,
      ContinuousLinearMap.mul_def]
  have hprod0 : (D.modulus - D) * (D.modulus + D) = 0 := by
    rw [sub_mul, mul_add, mul_add, hDmod_sq, hcommD.eq]; abel
  have hL_orth : Lᗮ = Hneg := by
    apply ClosedSubmodule.toSubmodule_injective
    change ((D.modulus + D).range.topologicalClosure)ᗮ = (D.modulus + D).ker
    rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range,
      (D.isSelfAdjoint_modulus.add hDsa).adjoint_eq]
  have hL_le : L ≤ H₀ := Submodule.topologicalClosure_minimal _
    (by rintro _ ⟨z, rfl⟩; exact DFunLike.congr_fun hprod0 z) H₀.isClosed
  have hdisj : H₀ ⊓ Lᗮ = ⊥ := by
    rw [hL_orth, eq_bot_iff]; intro w ⟨hw0, hw1⟩
    have h2w : (2 : ℂ) • D.modulus w = 0 := by
      rw [two_smul]
      calc D.modulus w + D.modulus w = (D.modulus w - D w) + (D.modulus w + D w) := by abel
        _ = 0 := by rw [show D.modulus w - D w = 0 from hw0,
          show D.modulus w + D w = 0 from hw1, add_zero]
    have hwker : w ∈ D.ker := by
      rw [← ContinuousLinearMap.ker_modulus]
      exact (smul_eq_zero.mp h2w).resolve_left two_ne_zero
    rwa [hkerD, Submodule.mem_bot] at hwker
  have hH₀_eq_L : H₀ = L := le_antisymm (fun x hx ↦ by
    have hsub : Lᗮ.proj x ∈ H₀ ⊓ Lᗮ := ⟨by
      rw [ClosedSubmodule.proj_orthogonal_apply]
      exact H₀.sub_mem hx (hL_le (L.proj_apply_mem x)), Lᗮ.proj_apply_mem x⟩
    rw [hdisj, ClosedSubmodule.mem_bot, ClosedSubmodule.proj_apply_eq_zero_iff,
      ClosedSubmodule.orthogonal_orthogonal_eq] at hsub
    exact hsub) hL_le
  rw [hH₀_eq_L, hL_orth]

private lemma halmosPolar_properties {D E : H →L[ℂ] H}
    (hDsa : IsSelfAdjoint D) (hEsa : IsSelfAdjoint E) (hkerE : E.ker = ⊥)
    (hDE : D * E = -(E * D)) (hD2E2 : D * D + E * E = 1) :
    let J := E.factorThru E.modulus
    J ∘L E.modulus = E ∧ E.modulus ∘L J = E ∧ J ∘L J = 1 ∧ (∀ x, ‖J x‖ = ‖x‖) ∧
      J ∘L D = -(D ∘L J) ∧ J ∘L D.modulus = D.modulus ∘L J ∧
      Commute D E.modulus ∧ Commute D.modulus E.modulus := by
  intro J
  have hDmod_sq : D.modulus * D.modulus = D * D := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hDsa.adjoint_eq,
      ContinuousLinearMap.mul_def]
  have hE_comm_Dmod : Commute E D.modulus := ContinuousLinearMap.commute_modulus_of_commute <| by
    rw [hDsa.adjoint_eq, ← ContinuousLinearMap.mul_def]
    calc E * (D * D) = (E * D) * D := (mul_assoc _ _ _).symm
      _ = (-(D * E)) * D := by rw [hDE, neg_neg]
      _ = -(D * (-(D * E))) := by rw [neg_mul, mul_assoc, hDE, neg_neg]
      _ = (D * D) * E := by rw [mul_neg, neg_neg, mul_assoc]
  have hD_comm_Emod : Commute D E.modulus := ContinuousLinearMap.commute_modulus_of_commute <| by
    rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def, eq_sub_of_add_eq' hD2E2]
    exact Commute.sub_right (Commute.one_right D)
      (Commute.mul_right (Commute.refl D) (Commute.refl D))
  have hDmod_comm_Emod : Commute D.modulus E.modulus :=
    ContinuousLinearMap.commute_modulus_of_commute <| by
      rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def, eq_sub_of_add_eq' hD2E2, ← hDmod_sq]
      exact Commute.sub_right (Commute.one_right D.modulus)
        (Commute.mul_right (Commute.refl D.modulus) (Commute.refl D.modulus))
  have hE_comm_Emod : Commute E E.modulus := ContinuousLinearMap.commute_modulus_of_commute <| by
    rw [hEsa.adjoint_eq, ← ContinuousLinearMap.mul_def]
    exact Commute.mul_right (Commute.refl E) (Commute.refl E)
  have hnormE (x : H) : ‖E x‖ = ‖E.modulus x‖ := (E.norm_modulus_apply x).symm
  have hJEmod : J ∘L E.modulus = E :=
    ContinuousLinearMap.factorThru_comp ⟨1, fun x ↦ by rw [one_mul, hnormE x]⟩
  have hEmod_dense : E.modulus.range.topologicalClosure = ⊤ := by
    rw [ContinuousLinearMap.topologicalClosure_range_modulus, hkerE,
      Submodule.bot_orthogonal_eq_top]
  have hJadjJ : J† ∘L J = 1 := by
    rw [ContinuousLinearMap.adjoint_factorThru_comp_factorThru hnormE]
    ext x; refine Submodule.starProjection_eq_self_iff.mpr (by rw [hEmod_dense]; trivial)
  have hEmodJadj : E.modulus ∘L J† = E := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_modulus,
      hEsa.adjoint_eq] using congrArg ContinuousLinearMap.adjoint hJEmod
  have hJadj : J† = J := by
    have hinj : Function.Injective E.modulus :=
      LinearMap.ker_eq_bot.mp (by rw [ContinuousLinearMap.ker_modulus, hkerE])
    have hcomp : E.modulus ∘L (J† ∘L E.modulus) = E.modulus ∘L (J ∘L E.modulus) := by
      rw [← ContinuousLinearMap.comp_assoc, hEmodJadj, hJEmod]; exact hE_comm_Emod.eq
    refine ContinuousLinearMap.eq_factorThru (by
      ext x; exact (hinj (DFunLike.congr_fun hcomp x)).trans (DFunLike.congr_fun hJEmod x))
      fun y hy ↦ ?_
    rw [ContinuousLinearMap.orthogonal_range_modulus, hkerE, Submodule.mem_bot] at hy
    rw [hy, map_zero]
  have hJJ : J ∘L J = 1 := by simpa only [hJadj] using hJadjJ
  have hEmodJ : E.modulus ∘L J = E := by simpa only [hJadj] using hEmodJadj
  have hdense (A₁ A₂ : H →L[ℂ] H) (hA : A₁ ∘L E.modulus = A₂ ∘L E.modulus) : A₁ = A₂ := by
    have heqOn : Set.EqOn A₁ A₂ (E.modulus.range : Set H) := by
      rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hA x
    ext y; exact heqOn.closure A₁.continuous A₂.continuous
      (by rw [← Submodule.topologicalClosure_coe, hEmod_dense]; trivial)
  have hJD : J ∘L D = -(D ∘L J) := hdense _ _ <| by
    have h1 : D ∘L E.modulus = E.modulus ∘L D := hD_comm_Emod.eq
    calc (J ∘L D) ∘L E.modulus = J ∘L (E.modulus ∘L D) := by
          rw [ContinuousLinearMap.comp_assoc, h1]
      _ = E ∘L D := by rw [← ContinuousLinearMap.comp_assoc, hJEmod]
      _ = -(D ∘L E) := by
          rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hDE, neg_neg]
      _ = (-(D ∘L J)) ∘L E.modulus := by
          rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, hJEmod]
  have hJDmod : J ∘L D.modulus = D.modulus ∘L J := hdense _ _ <| by
    have h1 : D.modulus ∘L E.modulus = E.modulus ∘L D.modulus := hDmod_comm_Emod.eq
    calc (J ∘L D.modulus) ∘L E.modulus = J ∘L (E.modulus ∘L D.modulus) := by
          rw [ContinuousLinearMap.comp_assoc, h1]
      _ = D.modulus ∘L E := by rw [← ContinuousLinearMap.comp_assoc, hJEmod]; exact hE_comm_Dmod.eq
      _ = (D.modulus ∘L J) ∘L E.modulus := by rw [ContinuousLinearMap.comp_assoc, hJEmod]
  have hJnorm (x : H) : ‖J x‖ = ‖x‖ := by
    have h : ⟪J x, J x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hJadjJ]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re h
  exact ⟨hJEmod, hEmodJ, hJJ, hJnorm, hJD, hJDmod, hD_comm_Emod, hDmod_comm_Emod⟩

private def halmosModelUnitary (H₀ : ClosedSubmodule ℂ H) (J : H →L[ℂ] H)
    (hJJ : J ∘L J = 1) (hJnorm : ∀ x, ‖J x‖ = ‖x‖)
    (hpos : ∀ u ∈ H₀, J u ∈ H₀ᗮ) (hneg : ∀ v ∈ H₀ᗮ, J v ∈ H₀) :
    WithLp 2 (H₀ × H₀) ≃ₗᵢ[ℂ] H :=
  let fwd : WithLp 2 (H₀ × H₀) →L[ℂ] H :=
    H₀.toSubmodule.subtypeL ∘L WithLp.fstL 2 ℂ H₀ H₀ +
      J ∘L H₀.toSubmodule.subtypeL ∘L WithLp.sndL 2 ℂ H₀ H₀
  { toLinearEquiv :=
      { toLinearMap := fwd.toLinearMap
        invFun := fun w ↦ WithLp.toLp 2
          (⟨H₀.proj w, H₀.proj_apply_mem w⟩, ⟨J (H₀ᗮ.proj w), hneg _ (H₀ᗮ.proj_apply_mem w)⟩)
        left_inv := fun v ↦ by
          have hJJx (x : H) : J (J x) = x := DFunLike.congr_fun hJJ x
          refine WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · change H₀.proj ((v.fst : H) + J (v.snd : H)) = (v.fst : H)
            rw [map_add, (ClosedSubmodule.proj_apply_eq_self_iff H₀).mpr v.fst.2,
              (ClosedSubmodule.proj_apply_eq_zero_iff H₀).mpr (hpos _ v.snd.2), add_zero]
          · change J (H₀ᗮ.proj ((v.fst : H) + J (v.snd : H))) = (v.snd : H)
            rw [map_add, (ClosedSubmodule.proj_apply_eq_zero_iff H₀ᗮ).mpr
                (by rw [ClosedSubmodule.orthogonal_orthogonal_eq]; exact v.fst.2),
              (ClosedSubmodule.proj_apply_eq_self_iff H₀ᗮ).mpr (hpos _ v.snd.2), zero_add, hJJx]
        right_inv := fun w ↦ by
          have hJJx : J (J (H₀ᗮ.proj w)) = H₀ᗮ.proj w := DFunLike.congr_fun hJJ (H₀ᗮ.proj w)
          change H₀.proj w + J (J (H₀ᗮ.proj w)) = w
          rw [hJJx, ClosedSubmodule.proj_orthogonal_apply, add_sub_cancel] }
    norm_map' := fun v ↦ by
      change ‖(v.fst : H) + J (v.snd : H)‖ = ‖v‖
      have horth : ⟪(v.fst : H), J (v.snd : H)⟫_ℂ = 0 :=
        (H₀.mem_orthogonal (J (v.snd : H))).mp (hpos _ v.snd.2) v.fst v.fst.2
      have hsq : ‖(v.fst : H) + J (v.snd : H)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
          hJnorm, WithLp.prod_norm_sq_eq_of_L2]; rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

@[simp]
private lemma halmosModelUnitary_apply (H₀ : ClosedSubmodule ℂ H) (J : H →L[ℂ] H)
    (hJJ : J ∘L J = 1) (hJnorm : ∀ x, ‖J x‖ = ‖x‖)
    (hpos : ∀ u ∈ H₀, J u ∈ H₀ᗮ) (hneg : ∀ v ∈ H₀ᗮ, J v ∈ H₀)
    (v : WithLp 2 (H₀ × H₀)) :
    halmosModelUnitary H₀ J hJJ hJnorm hpos hneg v = (v.fst : H) + J (v.snd : H) := rfl

private lemma halmosContraction_properties {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℂ E₀] [CompleteSpace E₀] {C S : E₀ →L[ℂ] E₀}
    (hCpos : C.IsPositive) (hSpos : S.IsPositive) (hCS : Commute C S)
    (hC2S2 : C * C + S * S = 1) (hkerC : C.ker = ⊥) (hkerS : S.ker = ⊥) :
    let B := S * Ring.inverse (1 + C)
    0 ≤ B ∧ B ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B.ker = ⊥ ∧ (1 - B).ker = ⊥ ∧
      B.halmosGamma = (2 : ℂ)⁻¹ • (1 + C) ∧ B.halmosGamma ∘L B = (2 : ℂ)⁻¹ • S ∧
      B.halmosGamma ∘L B ∘L B = (2 : ℂ)⁻¹ • (1 - C) := by
  intro B
  have h1C_sp : IsStrictlyPositive (1 + C) :=
    ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
      ⟨(IsSelfAdjoint.one _).add hCpos.isSelfAdjoint, 1, zero_lt_one, fun u ↦ by
        change 1 * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, u + C u⟫_ℂ
        rw [inner_add_right, map_add, inner_self_eq_norm_sq, one_mul]
        exact le_add_of_nonneg_right (hCpos.re_inner_nonneg_right u)⟩
  set R : E₀ →L[ℂ] E₀ := Ring.inverse (1 + C)
  have hRpos : R.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp h1C_sp.ringInverse.nonneg
  have hR1C : R * (1 + C) = 1 := Ring.inverse_mul_cancel _ h1C_sp.isUnit
  have h1CR : (1 + C) * R = 1 := Ring.mul_inverse_cancel _ h1C_sp.isUnit
  have hRcomm {X : E₀ →L[ℂ] E₀} (hX : Commute (1 + C) X) : Commute R X := by
    calc R * X = R * X * ((1 + C) * R) := by rw [h1CR, mul_one]
      _ = R * (X * (1 + C)) * R := by simp only [mul_assoc]
      _ = (R * (1 + C)) * (X * R) := by rw [← hX.eq]; simp only [mul_assoc]
      _ = X * R := by rw [hR1C, one_mul]
  have hRcommC : Commute R C := hRcomm <| by
    change (1 + C) * C = C * (1 + C); rw [add_mul, mul_add, one_mul, mul_one]
  have hRcommS : Commute R S := hRcomm <| by
    change (1 + C) * S = S * (1 + C); rw [add_mul, mul_add, one_mul, mul_one, hCS.eq]
  have hBpos : B.IsPositive := isPositive_comp_of_commute hSpos hRpos hRcommS.symm
  have hBnonneg : 0 ≤ B := ContinuousLinearMap.nonneg_iff_isPositive.mpr hBpos
  have hS2 : S * S = (1 - C) * (1 + C) := by
    rw [eq_sub_of_add_eq' hC2S2]
    ext u; change u - C (C u) = (u + C u) - C (u + C u); rw [map_add]; abel
  have hB2 : B * B = (1 - C) * R := by
    calc B * B = (S * S) * (R * R) := by
          dsimp only [B]; simp only [mul_assoc]; rw [← mul_assoc R S R, hRcommS.eq, mul_assoc]
      _ = (1 - C) * ((1 + C) * R) * R := by rw [hS2]; simp only [mul_assoc]
      _ = (1 - C) * R := by rw [h1CR, mul_one]
  have h1subB2 : 1 - B * B = (2 : ℂ) • (C * R) := by
    rw [← h1CR, hB2, ← sub_mul,
      show (1 + C) - (1 - C) = (2 : ℂ) • C by rw [two_smul]; abel, smul_mul_assoc]
  have hBnorm : ‖B‖ ≤ 1 := ((ContinuousLinearMap.contraction_blockOp_tfae B).out 2 1).mp <| by
    rw [hBpos.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.le_def,
      ← ContinuousLinearMap.mul_def, h1subB2]
    exact (isPositive_comp_of_commute hCpos hRpos hRcommC.symm).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2))
  have hBle1 : B ≤ 1 :=
    ((ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hBnonneg zero_le_one).mp
      hBnorm).trans_eq (one_smul ℝ 1)
  have hRinj {u : E₀} (hRu : R u = 0) : u = 0 := by
    have h := DFunLike.congr_fun h1CR u
    change (1 + C) (R u) = u at h; rwa [hRu, map_zero, eq_comm] at h
  have hkerB : B.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    exact hRinj (by have hm : R u ∈ S.ker := hu; rwa [hkerS, Submodule.mem_bot] at hm)
  have hker1B : (1 - B).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have hBu : B u = u := (sub_eq_zero.mp (show u - B u = 0 from hu)).symm
    have h0 : (1 - B * B) u = 0 := by change u - B (B u) = 0; rw [hBu, hBu, sub_self]
    rw [h1subB2, smul_apply] at h0
    have hCRu : R u ∈ C.ker := (smul_eq_zero.mp h0).resolve_left two_ne_zero
    rw [hkerC, Submodule.mem_bot] at hCRu; exact hRinj hCRu
  have h1addB2 : 1 + B * B = (2 : ℂ) • R := by
    rw [← h1CR, hB2, ← add_mul, show (1 + C) + (1 - C) = (2 : ℂ) • (1 : E₀ →L[ℂ] E₀) by
      rw [two_smul]; abel, smul_mul_assoc, one_mul]
  have hΓ : B.halmosGamma = (2 : ℂ)⁻¹ • (1 + C) := by
    have hmul : ((2 : ℂ)⁻¹ • (1 + C)) * (1 + B * B) = 1 := by
      rw [h1addB2, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul, h1CR]
    calc B.halmosGamma
        = (((2 : ℂ)⁻¹ • (1 + C)) * (1 + B * B)) * B.halmosGamma := by rw [hmul, one_mul]
      _ = (2 : ℂ)⁻¹ • (1 + C) := by
          rw [mul_assoc, ContinuousLinearMap.one_add_mul_halmosGamma hBpos.isSelfAdjoint, mul_one]
  have hΓB : B.halmosGamma ∘L B = (2 : ℂ)⁻¹ • S := by
    change B.halmosGamma * (S * R) = (2 : ℂ)⁻¹ • S
    rw [hΓ, smul_mul_assoc, ← hRcommS.eq, ← mul_assoc, h1CR, one_mul]
  have hΓB2 : B.halmosGamma ∘L B ∘L B = (2 : ℂ)⁻¹ • (1 - C) := by
    change (B.halmosGamma ∘L B) * (S * R) = (2 : ℂ)⁻¹ • (1 - C)
    rw [hΓB, smul_mul_assoc, ← mul_assoc, hS2, mul_assoc, h1CR, mul_one]
  exact ⟨hBnonneg, hBle1, hBnorm, hkerB, hker1B, hΓ, hΓB, hΓB2⟩

/-- **Halmos's Two-Subspaces Unitary Equivalence Theorem.** Every pair of closed subspaces `N, M`
in generic position on a complete complex Hilbert space `H` is unitarily equivalent to the canonical
Halmos graph pair `(halmosSubspacePos B, halmosSubspaceNeg B)` on `WithLp 2 (H₀ × H₀)`, where
`H₀ = ((N.proj + M.proj - 1).modulus - (N.proj + M.proj - 1)).ker` and `B : H₀ →L[ℂ] H₀` is a
positive contraction with `B.ker = ⊥` and `(1 - B).ker = ⊥`. -/
theorem exists_halmosModel_of_isInGenericPosition {N M : ClosedSubmodule ℂ H}
    (hgen : IsInGenericPosition N M) :
    let H₀ : ClosedSubmodule ℂ H :=
      ⟨((N.proj + M.proj - 1).modulus - (N.proj + M.proj - 1)).ker,
        ContinuousLinearMap.isClosed_ker _⟩
    ∃ (U : WithLp 2 (H₀ × H₀) ≃ₗᵢ[ℂ] H) (B : H₀ →L[ℂ] H₀),
      0 ≤ B ∧ B ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B.ker = ⊥ ∧ (1 - B).ker = ⊥ ∧
        (∀ v, U v ∈ N ↔ v ∈ halmosSubspacePos B) ∧
        (∀ v, U v ∈ M ↔ v ∈ halmosSubspaceNeg B) := by
  intro H₀
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  set D : H →L[ℂ] H := P + Q - 1; set E : H →L[ℂ] H := P - Q
  have hDsa : IsSelfAdjoint D := (N.proj_selfAdjoint.add M.proj_selfAdjoint).sub (.one _)
  have hEsa : IsSelfAdjoint E := N.proj_selfAdjoint.sub M.proj_selfAdjoint
  have hDE : D * E = -(E * D) := by
    have h1 : D * E = Q * P - P * Q := by
      dsimp only [D, E]
      rw [sub_mul, add_mul, mul_sub, mul_sub, one_mul, N.proj_idem, M.proj_idem]; abel
    have h2 : E * D = P * Q - Q * P := by
      dsimp only [D, E]
      rw [mul_sub, mul_add, sub_mul, sub_mul, mul_one, N.proj_idem, M.proj_idem]; abel
    rw [h1, h2, neg_sub]
  have hD2E2 : D * D + E * E = 1 := by
    have h1 : D * D = P * Q + Q * P - P - Q + 1 := by
      dsimp only [D]
      rw [sub_mul, add_mul, mul_sub, mul_add, mul_sub, mul_add, one_mul, mul_one,
        N.proj_idem, M.proj_idem]; abel
    have h2 : E * E = P - P * Q - Q * P + Q := by
      dsimp only [E]; rw [sub_mul, mul_sub, mul_sub, N.proj_idem, M.proj_idem]; abel
    rw [h1, h2]; abel
  have hkerD : D.ker = ⊥ := ker_proj_add_proj_sub_one hgen
  have hkerE : E.ker = ⊥ := ker_proj_sub_proj hgen
  have hHneg_eq : H₀ᗮ = ⟨(D.modulus + D).ker, ContinuousLinearMap.isClosed_ker _⟩ :=
    halmosNeg_eq_orthogonal hDsa hkerD
  obtain ⟨hJEmod, hEmodJ, hJJ, hJnorm, hJD, hJDmod, hD_comm_Emod, hDmod_comm_Emod⟩ :=
    halmosPolar_properties hDsa hEsa hkerE hDE hD2E2
  set J : H →L[ℂ] H := E.factorThru E.modulus
  have hJpos (u : H) (hu : u ∈ H₀) : J u ∈ H₀ᗮ := by
    rw [hHneg_eq]; change D.modulus (J u) + D (J u) = 0
    have hDmj : D.modulus (J u) = J (D.modulus u) := (DFunLike.congr_fun hJDmod u).symm
    have hDj : D (J u) = -J (D u) := neg_eq_iff_eq_neg.mp (DFunLike.congr_fun hJD u).symm
    rw [hDmj, hDj, ← sub_eq_add_neg, ← map_sub, show D.modulus u - D u = 0 from hu, map_zero]
  have hJneg (v : H) (hv : v ∈ H₀ᗮ) : J v ∈ H₀ := by
    rw [hHneg_eq] at hv; change D.modulus (J v) - D (J v) = 0
    have hDmj : D.modulus (J v) = J (D.modulus v) := (DFunLike.congr_fun hJDmod v).symm
    have hDj : D (J v) = -J (D v) := neg_eq_iff_eq_neg.mp (DFunLike.congr_fun hJD v).symm
    rw [hDmj, hDj, sub_neg_eq_add, ← map_add, show D.modulus v + D v = 0 from hv, map_zero]
  let U := halmosModelUnitary H₀ J hJJ hJnorm hJpos hJneg
  have hcommD : Commute D D.modulus := ContinuousLinearMap.commute_modulus_of_commute (by
    rw [hDsa.adjoint_eq, ← ContinuousLinearMap.mul_def]
    exact Commute.mul_right (Commute.refl D) (Commute.refl D))
  have hDmod_inv (x : H) (hx : x ∈ H₀) : D.modulus x ∈ H₀ := by
    have h := DFunLike.congr_fun (show (D.modulus - D) * D.modulus = D.modulus * (D.modulus - D) by
      rw [sub_mul, mul_sub, hcommD.eq]) x
    change (D.modulus - D) (D.modulus x) = D.modulus ((D.modulus - D) x) at h
    rwa [show (D.modulus - D) x = 0 from hx, map_zero] at h
  have hEmod_inv (x : H) (hx : x ∈ H₀) : E.modulus x ∈ H₀ := by
    have h := DFunLike.congr_fun (show (D.modulus - D) * E.modulus = E.modulus * (D.modulus - D) by
      rw [sub_mul, mul_sub, hDmod_comm_Emod.eq, hD_comm_Emod.eq]) x
    change (D.modulus - D) (E.modulus x) = E.modulus ((D.modulus - D) x) at h
    rwa [show (D.modulus - D) x = 0 from hx, map_zero] at h
  set C : H₀ →L[ℂ] H₀ := restrictSubspaceCLM H₀ hDmod_inv
  set S : H₀ →L[ℂ] H₀ := restrictSubspaceCLM H₀ hEmod_inv
  have hCpos : C.IsPositive := isPositive_restrictSubspaceCLM H₀ hDmod_inv D.isPositive_modulus
  have hSpos : S.IsPositive := isPositive_restrictSubspaceCLM H₀ hEmod_inv E.isPositive_modulus
  have hCS : Commute C S := by ext u : 2; exact DFunLike.congr_fun hDmod_comm_Emod.eq u.1
  have hC2S2 : C * C + S * S = 1 := by
    have hDm : D.modulus * D.modulus = D * D := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hDsa.adjoint_eq,
        ContinuousLinearMap.mul_def]
    have hEm : E.modulus * E.modulus = E * E := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.modulus_comp_modulus, hEsa.adjoint_eq,
        ContinuousLinearMap.mul_def]
    ext u : 2; change (D.modulus * D.modulus) u.1 + (E.modulus * E.modulus) u.1 = u.1
    rw [hDm, hEm]; exact DFunLike.congr_fun hD2E2 u.1
  have hkerC : C.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; apply Subtype.ext
    have hm : u.1 ∈ D.ker := by
      rw [← ContinuousLinearMap.ker_modulus]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    rwa [hkerD, Submodule.mem_bot] at hm
  have hkerS : S.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; apply Subtype.ext
    have hm : u.1 ∈ E.ker := by
      rw [← ContinuousLinearMap.ker_modulus]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    rwa [hkerE, Submodule.mem_bot] at hm
  obtain ⟨hB0, hBle1, hBnorm, hkerB, hker1B, hΓ, hΓB, hΓB2⟩ :=
    halmosContraction_properties hCpos hSpos hCS hC2S2 hkerC hkerS
  set B : H₀ →L[ℂ] H₀ := S * Ring.inverse (1 + C)
  have hBsa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB0).isSelfAdjoint
  have hDU (v : WithLp 2 (H₀ × H₀)) : D (U v) = U (WithLp.toLp 2 (C v.fst, -C v.snd)) := by
    have hDu : D v.fst.1 = D.modulus v.fst.1 :=
      (sub_eq_zero.mp (show D.modulus v.fst.1 - D v.fst.1 = 0 from v.fst.2)).symm
    have hDv : D v.snd.1 = D.modulus v.snd.1 :=
      (sub_eq_zero.mp (show D.modulus v.snd.1 - D v.snd.1 = 0 from v.snd.2)).symm
    have hDJ : D (J v.snd.1) = -J (D v.snd.1) :=
      neg_eq_iff_eq_neg.mp (DFunLike.congr_fun hJD v.snd.1).symm
    simp only [U, halmosModelUnitary_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [map_add, hDu, hDJ, hDv, Submodule.coe_neg, map_neg,
      coe_restrictSubspaceCLM, coe_restrictSubspaceCLM]
  have hEU (v : WithLp 2 (H₀ × H₀)) : E (U v) = U (WithLp.toLp 2 (S v.snd, S v.fst)) := by
    have hEu : E v.fst.1 = J (E.modulus v.fst.1) := (DFunLike.congr_fun hJEmod v.fst.1).symm
    have hEJ : E (J v.snd.1) = E.modulus v.snd.1 := by
      calc E (J v.snd.1) = (E.modulus ∘L J) (J v.snd.1) := by rw [hEmodJ]
        _ = E.modulus v.snd.1 := congrArg E.modulus (DFunLike.congr_fun hJJ v.snd.1)
    simp only [U, halmosModelUnitary_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [map_add, hEu, hEJ, add_comm, coe_restrictSubspaceCLM, coe_restrictSubspaceCLM]
  have hPU (v : WithLp 2 (H₀ × H₀)) : P (U v) = U ((halmosSubspacePos B).proj v) := by
    have h2P : (2 : ℂ) • P (U v) = U v + D (U v) + E (U v) := by
      rw [two_smul]
      change P (U v) + P (U v) = U v + (P (U v) + Q (U v) - U v) + (P (U v) - Q (U v)); abel
    have hrhs : U v + D (U v) + E (U v) = (2 : ℂ) • U ((halmosSubspacePos B).proj v) := by
      rw [hDU v, hEU v, ← map_add, ← map_add, ← map_smul]; congr 1
      rw [proj_halmosSubspacePos hBsa, hΓB2, hΓB, hΓ]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change v.fst + C v.fst + S v.snd =
          (2 : ℂ) • ((2 : ℂ)⁻¹ • (v.fst + C v.fst) + (2 : ℂ)⁻¹ • S v.snd)
        rw [smul_add, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero, add_assoc]
      · change v.snd + -C v.snd + S v.fst =
          (2 : ℂ) • ((2 : ℂ)⁻¹ • S v.fst + (2 : ℂ)⁻¹ • (v.snd - C v.snd))
        rw [smul_add, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero]; abel
    exact smul_right_injective H (two_ne_zero (α := ℂ)) (h2P.trans hrhs)
  have hQU (v : WithLp 2 (H₀ × H₀)) : Q (U v) = U ((halmosSubspaceNeg B).proj v) := by
    have h2Q : (2 : ℂ) • Q (U v) = U v + D (U v) - E (U v) := by
      rw [two_smul]
      change Q (U v) + Q (U v) = U v + (P (U v) + Q (U v) - U v) - (P (U v) - Q (U v)); abel
    have hrhs : U v + D (U v) - E (U v) = (2 : ℂ) • U ((halmosSubspaceNeg B).proj v) := by
      rw [hDU v, hEU v, ← map_add, ← map_sub, ← map_smul]; congr 1
      rw [proj_halmosSubspaceNeg hBsa, hΓB2, hΓB, hΓ]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change v.fst + C v.fst - S v.snd =
          (2 : ℂ) • ((2 : ℂ)⁻¹ • (v.fst + C v.fst) + -((2 : ℂ)⁻¹ • S v.snd))
        rw [smul_add, smul_neg, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero]; abel
      · change v.snd + -C v.snd - S v.fst =
          (2 : ℂ) • (-((2 : ℂ)⁻¹ • S v.fst) + (2 : ℂ)⁻¹ • (v.snd - C v.snd))
        rw [smul_add, smul_neg, smul_inv_smul₀ two_ne_zero, smul_inv_smul₀ two_ne_zero]; abel
    exact smul_right_injective H (two_ne_zero (α := ℂ)) (h2Q.trans hrhs)
  refine ⟨U, B, hB0, hBle1, hBnorm, hkerB, hker1B, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [← ClosedSubmodule.proj_apply_eq_self_iff N, ← ClosedSubmodule.proj_apply_eq_self_iff,
      show N.proj = P from rfl, hPU v, U.injective.eq_iff]
  · rw [← ClosedSubmodule.proj_apply_eq_self_iff M, ← ClosedSubmodule.proj_apply_eq_self_iff,
      show M.proj = Q from rfl, hQU v, U.injective.eq_iff]

end HalmosTheorem

end ClosedSubmodule

/-! ### Part 4: Papadakis Similarity -/

namespace ContinuousLinearMap

section PapadakisSimilarity

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]

/-- The invertible `2 × 2` Papadakis similarity operator
`S_B = diag(B⁻¹/², B¹/²) ∘L (√2 / 2) • [[1, -1], [1, 1]]` sending the coordinate axes of
`WithLp 2 (H₀ × H₀)` onto `halmosSubspacePos B` and `halmosSubspaceNeg B`. -/
def papadakisSim (B : H₀ →L[ℂ] H₀) :
    WithLp 2 (H₀ × H₀) →L[ℂ] WithLp 2 (H₀ × H₀) :=
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  blockOp (invSqrt B) 0 0 (CFC.sqrt B) ∘L blockOp (a • 1) (-(a • 1)) (a • 1) (a • 1)

/-- Explicit inverse of `papadakisSim B` when `B` is strictly positive:
`S_B⁻¹ = (√2 / 2) • [[1, 1], [-1, 1]] ∘L diag(B¹/², B⁻¹/²)`. -/
def papadakisSimInv (B : H₀ →L[ℂ] H₀) :
    WithLp 2 (H₀ × H₀) →L[ℂ] WithLp 2 (H₀ × H₀) :=
  let a : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  blockOp (a • 1) (a • 1) (-(a • 1)) (a • 1) ∘L blockOp (CFC.sqrt B) 0 0 (invSqrt B)

theorem papadakisSim_def (B : H₀ →L[ℂ] H₀) :
    papadakisSim B =
      blockOp (invSqrt B) 0 0 (CFC.sqrt B) ∘L
        blockOp (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1) (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1))
          (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1) := rfl

theorem papadakisSimInv_def (B : H₀ →L[ℂ] H₀) :
    papadakisSimInv B =
      blockOp (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1)
        (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1)) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • 1) ∘L
        blockOp (CFC.sqrt B) 0 0 (invSqrt B) := rfl

private lemma sqrt_two_div_two_sq_add :
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) +
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1 := by
  have hreal : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) =
      (1 : ℝ) := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact_mod_cast hreal

/-- Expanded `2 × 2` block form of `papadakisSim B`. -/
theorem papadakisSim_eq_blockOp (B : H₀ →L[ℂ] H₀) :
    papadakisSim B =
      blockOp (((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B)
        (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B))
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B)
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B) := by
  rw [papadakisSim_def, blockOp_comp_blockOp]
  simp [← mul_def]

/-- Expanded `2 × 2` block form of `papadakisSimInv B`. -/
theorem papadakisSimInv_eq_blockOp (B : H₀ →L[ℂ] H₀) :
    papadakisSimInv B =
      blockOp (((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B)
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B)
        (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B))
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B) := by
  rw [papadakisSimInv_def, blockOp_comp_blockOp]
  simp [← mul_def]

/-- Right inverse identity `papadakisSim B ∘L papadakisSimInv B = 1` for strictly positive `B`. -/
@[simp]
theorem papadakisSim_comp_papadakisSimInv {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B) :
    papadakisSim B ∘L papadakisSimInv B = 1 := by
  rw [papadakisSim_eq_blockOp, papadakisSimInv_eq_blockOp, blockOp_comp_blockOp, ← blockOp_one,
    blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [neg_comp, comp_neg, smul_comp, comp_smul, invSqrt_comp_cfcSqrt hB, smul_neg,
      neg_neg, smul_smul, ← add_smul, sqrt_two_div_two_sq_add, one_smul]
  · simp only [neg_comp, smul_comp, comp_smul, smul_neg, add_neg_cancel]
  · simp only [comp_neg, smul_comp, comp_smul, add_neg_cancel]
  · simp only [smul_comp, comp_smul, cfcSqrt_comp_invSqrt hB, smul_smul, ← add_smul,
      sqrt_two_div_two_sq_add, one_smul]

/-- Left inverse identity `papadakisSimInv B ∘L papadakisSim B = 1` for strictly positive `B`. -/
@[simp]
theorem papadakisSimInv_comp_papadakisSim {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B) :
    papadakisSimInv B ∘L papadakisSim B = 1 := by
  rw [papadakisSim_eq_blockOp, papadakisSimInv_eq_blockOp, blockOp_comp_blockOp, ← blockOp_one,
    blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [smul_comp, comp_smul, cfcSqrt_comp_invSqrt hB, invSqrt_comp_cfcSqrt hB, smul_smul,
      ← add_smul, sqrt_two_div_two_sq_add, one_smul]
  · simp only [comp_neg, smul_comp, comp_smul, cfcSqrt_comp_invSqrt hB, invSqrt_comp_cfcSqrt hB,
      neg_add_cancel]
  · simp only [neg_comp, smul_comp, comp_smul, cfcSqrt_comp_invSqrt hB, invSqrt_comp_cfcSqrt hB,
      smul_neg, neg_add_cancel]
  · simp only [neg_comp, comp_neg, smul_comp, comp_smul, cfcSqrt_comp_invSqrt hB,
      invSqrt_comp_cfcSqrt hB, smul_neg, neg_neg, smul_smul, ← add_smul,
      sqrt_two_div_two_sq_add, one_smul]

/-- For strictly positive `B` (equivalently `0 ≤ B` and `IsUnit B`), `papadakisSim B` is a unit. -/
theorem isUnit_papadakisSim {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B) :
    IsUnit (papadakisSim B) :=
  ⟨⟨papadakisSim B, papadakisSimInv B, papadakisSim_comp_papadakisSimInv hB,
    papadakisSimInv_comp_papadakisSim hB⟩, rfl⟩

/-- Explicit `Ring.inverse` formula for `papadakisSim B` when `B` is strictly positive. -/
@[simp]
theorem ringInverse_papadakisSim {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B) :
    Ring.inverse (papadakisSim B) = papadakisSimInv B :=
  Ring.inverse_unit ⟨papadakisSim B, papadakisSimInv B, papadakisSim_comp_papadakisSimInv hB,
    papadakisSimInv_comp_papadakisSim hB⟩

/-- Explicit `2 × 2` block adjoint formula for `papadakisSim B`. -/
@[simp]
theorem adjoint_papadakisSim (B : H₀ →L[ℂ] H₀) :
    (papadakisSim B).adjoint =
      blockOp (((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B)
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B)
        (-(((Real.sqrt 2 / 2 : ℝ) : ℂ) • invSqrt B))
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • CFC.sqrt B) := by
  rw [papadakisSim_eq_blockOp, adjoint_blockOp]
  simp only [map_neg, map_smulₛₗ, Complex.conj_ofReal, adjoint_invSqrt, adjoint_cfcSqrt]

private lemma comp_invSqrt_self {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B) :
    B ∘L invSqrt B = CFC.sqrt B := by
  calc B ∘L invSqrt B = (CFC.sqrt B ∘L CFC.sqrt B) ∘L invSqrt B := by
        rw [cfcSqrt_comp_cfcSqrt hB.nonneg]
    _ = CFC.sqrt B ∘L (CFC.sqrt B ∘L invSqrt B) := comp_assoc _ _ _
    _ = CFC.sqrt B := by rw [cfcSqrt_comp_invSqrt hB, one_def, comp_id]

private lemma papadakisSim_apply_mem_halmosSubspacePos_iff {B : H₀ →L[ℂ] H₀}
    (hB : IsStrictlyPositive B) (v : WithLp 2 (H₀ × H₀)) :
    papadakisSim B v ∈ ClosedSubmodule.halmosSubspacePos B ↔ v.snd = 0 := by
  have ha0 : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
  rw [ClosedSubmodule.mem_halmosSubspacePos_iff, papadakisSim_eq_blockOp]
  simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply, neg_apply, map_add,
    map_neg, map_smul, ← comp_apply, comp_invSqrt_self hB]
  have hiff (u w : H₀) : u + w = u + -w ↔ (2 : ℂ) • w = 0 := by
    rw [two_smul]
    exact ⟨fun h ↦ eq_neg_iff_add_eq_zero.mp (add_left_cancel h),
      fun h ↦ by rw [← eq_neg_iff_add_eq_zero.mpr h]⟩
  rw [hiff, smul_eq_zero, smul_eq_zero, or_iff_right (two_ne_zero (α := ℂ)), or_iff_right ha0]
  have hinj := (isUnit_iff_bijective.mp (isUnit_cfcSqrt hB)).injective
  exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

private lemma papadakisSim_apply_mem_halmosSubspaceNeg_iff {B : H₀ →L[ℂ] H₀}
    (hB : IsStrictlyPositive B) (v : WithLp 2 (H₀ × H₀)) :
    papadakisSim B v ∈ ClosedSubmodule.halmosSubspaceNeg B ↔ v.fst = 0 := by
  have ha0 : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
  rw [ClosedSubmodule.mem_halmosSubspaceNeg_iff, papadakisSim_eq_blockOp]
  simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply, neg_apply, map_add,
    map_neg, map_smul, ← comp_apply, comp_invSqrt_self hB, neg_add_rev, neg_neg]
  have hiff (u w : H₀) : u + w = w + -u ↔ (2 : ℂ) • u = 0 := by
    rw [two_smul, add_comm u w]
    exact ⟨fun h ↦ eq_neg_iff_add_eq_zero.mp (add_left_cancel h),
      fun h ↦ by rw [← eq_neg_iff_add_eq_zero.mpr h]⟩
  rw [hiff, smul_eq_zero, smul_eq_zero, or_iff_right (two_ne_zero (α := ℂ)), or_iff_right ha0]
  have hinj := (isUnit_iff_bijective.mp (isUnit_cfcSqrt hB)).injective
  exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

/-- **Papadakis Similarity Theorem.** When `B : H₀ →L[ℂ] H₀` is strictly positive (`0 ≤ B` and
`IsUnit B`), an operator `T` leaves both `halmosSubspacePos B` and `halmosSubspaceNeg B` invariant
iff `T = papadakisSim B ∘L blockOp C 0 0 D ∘L Ring.inverse (papadakisSim B)` for some
`C D : H₀ →L[ℂ] H₀`. -/
theorem mem_nestAlgebra_halmosSubspaces_iff {B : H₀ →L[ℂ] H₀} (hB : IsStrictlyPositive B)
    (T : WithLp 2 (H₀ × H₀) →L[ℂ] WithLp 2 (H₀ × H₀)) :
    T ∈ NestAlgebra.nestAlgebra
        ({ClosedSubmodule.halmosSubspacePos B, ClosedSubmodule.halmosSubspaceNeg B} :
          Set (ClosedSubmodule ℂ (WithLp 2 (H₀ × H₀)))) ↔
      ∃ C D : H₀ →L[ℂ] H₀,
        T = papadakisSim B ∘L blockOp C 0 0 D ∘L Ring.inverse (papadakisSim B) := by
  set S := papadakisSim B
  set Sinv := papadakisSimInv B
  have hSSinv : S ∘L Sinv = 1 := papadakisSim_comp_papadakisSimInv hB
  rw [ringInverse_papadakisSim hB]
  set X : WithLp 2 (H₀ × H₀) →L[ℂ] WithLp 2 (H₀ × H₀) := Sinv ∘L T ∘L S
  have hT_eq : T = S ∘L X ∘L Sinv := by
    simp only [X, comp_assoc, hSSinv, one_def, comp_id]
    rw [← comp_assoc, hSSinv, one_def, id_comp]
  have hSX (v : WithLp 2 (H₀ × H₀)) : T (S v) = S (X v) := by
    change T (S v) = (S ∘L Sinv ∘L T ∘L S) v
    rw [← comp_assoc, hSSinv, one_def, id_comp]; rfl
  refine ⟨fun hT ↦ ?_, ?_⟩
  · have h21 : X.blockEntry21 = 0 := by
      ext x
      have hmem : S (WithLp.toLp 2 (x, (0 : H₀))) ∈ ClosedSubmodule.halmosSubspacePos B :=
        (papadakisSim_apply_mem_halmosSubspacePos_iff hB _).mpr rfl
      have hTmem := hT _ (by simp) _ hmem
      rwa [hSX, papadakisSim_apply_mem_halmosSubspacePos_iff hB] at hTmem
    have h12 : X.blockEntry12 = 0 := by
      ext y
      have hmem : S (WithLp.toLp 2 ((0 : H₀), y)) ∈ ClosedSubmodule.halmosSubspaceNeg B :=
        (papadakisSim_apply_mem_halmosSubspaceNeg_iff hB _).mpr rfl
      have hTmem := hT _ (by simp) _ hmem
      rwa [hSX, papadakisSim_apply_mem_halmosSubspaceNeg_iff hB] at hTmem
    refine ⟨X.blockEntry11, X.blockEntry22, ?_⟩
    have hX : X = blockOp X.blockEntry11 0 0 X.blockEntry22 := by
      conv_lhs => rw [← blockOp_blockEntries X]
      rw [h12, h21]
    rw [← hX, ← hT_eq]
  · rintro ⟨C, D, rfl⟩
    rw [NestAlgebra.mem_nestAlgebra_iff]
    rintro P (rfl | rfl) w hw
    · set v := Sinv w
      have hSv : S v = w := DFunLike.congr_fun hSSinv w
      rw [← hSv, papadakisSim_apply_mem_halmosSubspacePos_iff hB] at hw
      change S (blockOp C 0 0 D v) ∈ ClosedSubmodule.halmosSubspacePos B
      rw [papadakisSim_apply_mem_halmosSubspacePos_iff hB]; simp [hw]
    · set v := Sinv w
      have hSv : S v = w := DFunLike.congr_fun hSSinv w
      rw [← hSv, papadakisSim_apply_mem_halmosSubspaceNeg_iff hB] at hw
      change S (blockOp C 0 0 D v) ∈ ClosedSubmodule.halmosSubspaceNeg B
      rw [papadakisSim_apply_mem_halmosSubspaceNeg_iff hB]; simp [hw]

end PapadakisSimilarity

end ContinuousLinearMap

/-! ### Part 5: Non-Vacuity and Infinite-Dimensional Sharpness Witnesses -/

namespace ClosedSubmodule

section Witnesses

private theorem antitone_inv_add_two_nnreal :
    Antitone (fun n : ℕ ↦ ((n + 2 : ℝ≥0)⁻¹)) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)

/-- Active finite-dimensional witness on
`WithLp 2 (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1))`: taking `B = (1/2) • 1` yields a
Halmos pair in generic position with positive angle. -/
theorem exists_isInGenericPosition_and_hasPositiveAngle_euclideanSpace :
    ∃ (B : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)),
      0 ≤ B ∧ B ≤ 1 ∧ ‖B‖ ≤ 1 ∧ IsUnit B ∧
        IsInGenericPosition (halmosSubspacePos B) (halmosSubspaceNeg B) ∧
        HasPositiveAngle (halmosSubspacePos B) (halmosSubspaceNeg B) := by
  let B : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := ((2 : ℂ)⁻¹) • 1
  have hBpos : B.IsPositive :=
    ContinuousLinearMap.isPositive_one.smul_of_nonneg (by
      rw [RCLike.nonneg_iff]; exact ⟨by norm_num, by simp⟩)
  have hB0 : 0 ≤ B := ContinuousLinearMap.nonneg_iff_isPositive.mpr hBpos
  have hsub : (1 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) - B = B := by
    ext x i; change x i - ((2 : ℂ)⁻¹ * x i) = (2 : ℂ)⁻¹ * x i; ring
  have hBle1 : B ≤ 1 := by rw [ContinuousLinearMap.le_def, hsub]; exact hBpos
  have hBnorm : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖((2 : ℂ)⁻¹) • x‖ ≤ 1 * ‖x‖
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    nlinarith [norm_nonneg x]
  have hunit : IsUnit B :=
    ⟨⟨B, (2 : ℂ) • 1, by ext x i; simp [B], by ext x i; simp [B]⟩, rfl⟩
  have hkerB : B.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).injective
  have hker1B : (1 - B).ker = ⊥ := by rw [hsub]; exact hkerB
  exact ⟨B, hB0, hBle1, hBnorm, hunit,
    (isInGenericPosition_halmosSubspace_iff hB0).mpr ⟨hkerB, hker1B⟩,
    hasPositiveAngle_of_finiteDimensional _ _⟩

/-- Negative witness on `WithLp 2 (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1))`:
taking `B = 0` yields a pair of subspaces not in generic position. -/
theorem exists_not_isInGenericPosition_euclideanSpace :
    ∃ (N M : ClosedSubmodule ℂ (WithLp 2 (EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1)))),
      ¬ IsInGenericPosition N M := by
  refine ⟨halmosSubspacePos 0, halmosSubspaceNeg 0, fun h ↦ ?_⟩
  have hker : (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)).ker = ⊥ :=
    ((isInGenericPosition_halmosSubspace_iff
      (le_refl (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)))).mp h).1
  have h0 : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) = 0 := by
    have hmem : EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ∈
        (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)).ker := rfl
    rwa [hker, Submodule.mem_bot] at hmem
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h0
  simp at h1

/-- Infinite-dimensional sharpness witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the diagonal contraction
`B e_n = (n + 2)⁻¹ e_n` satisfies `0 ≤ B ≤ 1` and `B.ker = (1 - B).ker = ⊥`, so its Halmos pair
is in generic position yet fails to have positive angle (`¬ IsUnit B`). -/
theorem exists_isInGenericPosition_and_not_hasPositiveAngle_lp :
    ∃ (B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      0 ≤ B ∧ B ≤ 1 ∧ ‖B‖ ≤ 1 ∧ B.ker = ⊥ ∧ (1 - B).ker = ⊥ ∧
        IsInGenericPosition (halmosSubspacePos B) (halmosSubspaceNeg B) ∧
        ¬ HasPositiveAngle (halmosSubspacePos B) (halmosSubspaceNeg B) := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ antitone_inv_add_two_nnreal
  let B : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hBpos : B.IsPositive := lp.isPositive_diagonalCLM_ofAntitone antitone_inv_add_two_nnreal
  have hB0 : 0 ≤ B := ContinuousLinearMap.nonneg_iff_isPositive.mpr hBpos
  have hBnorm : ‖B‖ ≤ 1 := by
    rw [show ‖B‖ = ‖d‖ from lp.norm_diagonalCLM d]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    rw [lp.norm_ofAntitone_apply]
    exact_mod_cast inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
  have hBle1 : B ≤ 1 :=
    ((ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hB0 zero_le_one).mp
      hBnorm).trans_eq (one_smul ℝ 1)
  have hdn (n : ℕ) : d n = ((n + 2 : ℂ)⁻¹) := by simp [d]
  have hkerB : B.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; ext n
    have hn : B u n = 0 := by rw [show B u = 0 from hu, lp.coeFn_zero, Pi.zero_apply]
    rw [lp.diagonalCLM_apply, hdn, mul_eq_zero] at hn
    exact hn.resolve_left (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (n + 1)))
  have hker1B : (1 - B).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; ext n
    have hn : (u - B u) n = 0 := by
      have h0 : u - B u = 0 := hu
      rw [h0, lp.coeFn_zero, Pi.zero_apply]
    rw [lp.coeFn_sub, Pi.sub_apply, lp.diagonalCLM_apply, hdn] at hn
    have hfactor : (1 - ((n + 2 : ℂ)⁻¹)) * u n = 0 := by rw [sub_mul, one_mul]; exact hn
    have hne : (1 - ((n + 2 : ℂ)⁻¹)) ≠ 0 := by
      intro heq
      have hcast : ((n + 2 : ℕ) : ℂ) = 1 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using inv_eq_one.mp (sub_eq_zero.mp heq).symm
      have hnat : n + 2 = 1 := by exact_mod_cast hcast
      omega
    exact (mul_eq_zero.mp hfactor).resolve_left hne
  have hnotUnit : ¬ IsUnit B := by
    rintro ⟨u, hu⟩
    set Binv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ↑u⁻¹
    obtain ⟨n, hn⟩ := exists_nat_gt ‖Binv‖
    let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hBe : B e = ((n + 2 : ℂ)⁻¹) • e := by
      rw [show B e = lp.diagonalCLM d (lp.single 2 n (1 : ℂ)) from rfl, lp.diagonalCLM_single,
        hdn, ← lp.single_smul, smul_eq_mul]
    have hinv_e : Binv (B e) = e := by
      have h := DFunLike.congr_fun u.inv_mul e
      rwa [hu] at h
    have hle : (1 : ℝ) ≤ ‖Binv‖ * ((n : ℝ) + 2)⁻¹ := by
      calc (1 : ℝ) = ‖e‖ := he_norm.symm
        _ = ‖Binv (B e)‖ := by rw [hinv_e]
        _ ≤ ‖Binv‖ * ‖B e‖ := Binv.le_opNorm (B e)
        _ = ‖Binv‖ * ((n : ℝ) + 2)⁻¹ := by
              rw [hBe, norm_smul, he_norm, mul_one, norm_inv]
              have hcast : ‖(n + 2 : ℂ)‖ = (n : ℝ) + 2 := by
                have hc : ((n + 2 : ℕ) : ℂ) = (n + 2 : ℂ) := by push_cast; rfl
                rw [← hc, RCLike.norm_natCast]; push_cast; rfl
              rw [hcast]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle2 : (n : ℝ) + 2 ≤ ‖Binv‖ := by
      have h := (le_div_iff₀ hpos).mp (by simpa only [div_eq_mul_inv] using hle)
      linarith
    linarith
  exact ⟨B, hB0, hBle1, hBnorm, hkerB, hker1B,
    (isInGenericPosition_halmosSubspace_iff hB0).mpr ⟨hkerB, hker1B⟩,
    mt (hasPositiveAngle_halmosSubspace_iff hB0 hkerB).mp hnotUnit⟩

end Witnesses

end ClosedSubmodule
