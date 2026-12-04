/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Connected.Basic

/-!
# Spectral Subtrace, Drift Viscosity Strong Minimum Principle, and Subtrace Viscosity Lemma

This module provides reusable Riemannian-geometric infrastructure for constant-rank and splitting
theorems:

1. **Spectral subtrace `σ_ℓ(A)`**: `subtrace A ℓ = inf { ∑ᵢ A(eᵢ, eᵢ) | e : Fin ℓ → W orthonormal }`
   and its Ky Fan spectral representation via `symmBilinOp A`, positive-semidefinite kernel-rank
   characterization, operator-norm Lipschitz bound, and continuity along smooth `(0, 2)`-tensors.
2. **Drift + zero-order viscosity strong minimum principle**: `IsDriftViscositySupersolution` for
   `Δ u + ⟪X, ∇ u⟫ ≤ c u`, and the strong minimum principle on connected boundaryless Riemannian
   manifolds for continuous `X` and `c ≥ 0` (plus the zero-drift specialization).
3. **Bryan–Ivaki–Scheuer subtrace viscosity lemma**: first-order equality and second-order
   Laplacian comparison for any `C²` lower support function of `x ↦ subtrace (A x) ℓ`.
4. **Non-vacuity and sharpness witnesses** on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Matrix Metric Module Set
open Riemannian.Tensor TauCeti TauCeti.PDE Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Spectral subtrace `σ_ℓ(A)` of a symmetric bilinear form -/

section SpectralSubtrace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section NoFiniteDim

/-- The spectral subtrace `σ_ℓ(A)`, defined as the infimum of `∑ᵢ A(eᵢ, eᵢ)` over all
orthonormal `ℓ`-tuples `e : Fin ℓ → W`. -/
def subtrace (A : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : ℕ) : ℝ :=
  sInf { s : ℝ | ∃ e : Fin ℓ → W, Orthonormal ℝ e ∧ s = ∑ i : Fin ℓ, A (e i) (e i) }

/-- Unfolding identity for `subtrace`. -/
theorem subtrace_def (A : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : ℕ) :
    subtrace A ℓ = sInf { s : ℝ |
      ∃ e : Fin ℓ → W, Orthonormal ℝ e ∧ s = ∑ i : Fin ℓ, A (e i) (e i) } := by
  rw [subtrace]

/-- For `ℓ = 0`, the subtrace is `0`. -/
@[simp, grind =]
theorem subtrace_zero (A : W →L[ℝ] W →L[ℝ] ℝ) : subtrace A 0 = 0 := by
  have hset : { s : ℝ |
      ∃ e : Fin 0 → W, Orthonormal ℝ e ∧ s = ∑ i : Fin 0, A (e i) (e i) } = {0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hs⟩ ↦ hs,
      fun hs ↦ ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, hs⟩⟩
  rw [subtrace_def, hset, csInf_singleton]

private theorem bddBelow_subtrace_set (A : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : ℕ) :
    BddBelow { s : ℝ |
      ∃ e : Fin ℓ → W, Orthonormal ℝ e ∧ s = ∑ i : Fin ℓ, A (e i) (e i) } := by
  refine ⟨-(ℓ : ℝ) * ‖A‖, ?_⟩
  rintro s ⟨e, he, rfl⟩
  have hterm : ∀ i : Fin ℓ, -‖A‖ ≤ A (e i) (e i) := fun i ↦ by
    have habs : |A (e i) (e i)| ≤ ‖A‖ := by
      calc |A (e i) (e i)| = ‖A (e i) (e i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖A (e i)‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖A‖ * ‖e i‖) * ‖e i‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm A (e i)) (norm_nonneg _)
        _ = ‖A‖ := by rw [he.1 i, mul_one, mul_one]
    exact neg_le_of_abs_le habs
  calc -(ℓ : ℝ) * ‖A‖ = ∑ _i : Fin ℓ, (-‖A‖) := by simp [Finset.sum_const]
    _ ≤ ∑ i : Fin ℓ, A (e i) (e i) := Finset.sum_le_sum fun i _ ↦ hterm i

/-- The spectral subtrace `σ_ℓ(A)` is bounded above by the sum of diagonal values on any
orthonormal `ℓ`-tuple. -/
theorem subtrace_le_sum_orthonormal (A : W →L[ℝ] W →L[ℝ] ℝ) {ℓ : ℕ}
    {e : Fin ℓ → W} (he : Orthonormal ℝ e) :
    subtrace A ℓ ≤ ∑ i : Fin ℓ, A (e i) (e i) :=
  csInf_le (bddBelow_subtrace_set A ℓ) ⟨e, he, rfl⟩

/-- Pulling back a bilinear form by a linear isometry equivalence preserves `subtrace`. -/
theorem subtrace_bilinearComp_linearIsometryEquiv {W' : Type*} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (A : W →L[ℝ] W →L[ℝ] ℝ)
    (Φ : W' ≃ₗᵢ[ℝ] W) (ℓ : ℕ) :
    subtrace (A.bilinearComp Φ.toLinearIsometry.toContinuousLinearMap
      Φ.toLinearIsometry.toContinuousLinearMap) ℓ = subtrace A ℓ := by
  let L : W' →L[ℝ] W := Φ.toLinearIsometry.toContinuousLinearMap
  have hset : { s : ℝ | ∃ e : Fin ℓ → W', Orthonormal ℝ e ∧
        s = ∑ i : Fin ℓ, (A.bilinearComp L L) (e i) (e i) } =
      { s : ℝ | ∃ e : Fin ℓ → W, Orthonormal ℝ e ∧
        s = ∑ i : Fin ℓ, A (e i) (e i) } := by
    ext s
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨fun i ↦ Φ (e i), ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩, rfl⟩
      · rw [Φ.norm_map, he.1 i]
      · change ⟪Φ (e i), Φ (e j)⟫_ℝ = 0
        rw [Φ.inner_map_map, he.2 hij]
    · rintro ⟨e, he, rfl⟩
      refine ⟨fun i ↦ Φ.symm (e i), ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩, ?_⟩
      · rw [Φ.symm.norm_map, he.1 i]
      · change ⟪Φ.symm (e i), Φ.symm (e j)⟫_ℝ = 0
        rw [Φ.symm.inner_map_map, he.2 hij]
      · exact Finset.sum_congr rfl fun i _ ↦ by
          change A (e i) (e i) = A (Φ (Φ.symm (e i))) (Φ (Φ.symm (e i)))
          rw [Φ.apply_symm_apply]
  rw [subtrace_def, subtrace_def, hset]

end NoFiniteDim

variable [FiniteDimensional ℝ W]

/-- The linear operator `T : W →ₗ[ℝ] W` characterized by `⟪T u, v⟫_ℝ = A u v`. -/
def symmBilinOp (A : W →L[ℝ] W →L[ℝ] ℝ) : W →ₗ[ℝ] W where
  toFun u := (InnerProductSpace.toDual ℝ W).symm (A u)
  map_add' u₁ u₂ := by simp
  map_smul' c u := by simp

/-- Unfolding identity for `symmBilinOp`. -/
theorem symmBilinOp_def (A : W →L[ℝ] W →L[ℝ] ℝ) (u : W) :
    symmBilinOp A u = (InnerProductSpace.toDual ℝ W).symm (A u) := by
  rw [symmBilinOp]; rfl

/-- Fundamental pairing identity `⟪symmBilinOp A u, v⟫_ℝ = A u v`. -/
@[simp, grind =]
theorem inner_symmBilinOp (A : W →L[ℝ] W →L[ℝ] ℝ) (u v : W) :
    ⟪symmBilinOp A u, v⟫_ℝ = A u v := by
  rw [symmBilinOp_def, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- When `A` is symmetric, `symmBilinOp A` is self-adjoint (`LinearMap.IsSymmetric`). -/
theorem isSymmetric_symmBilinOp {A : W →L[ℝ] W →L[ℝ] ℝ}
    (hA : ∀ u v : W, A u v = A v u) : (symmBilinOp A).IsSymmetric := fun u v ↦ by
  rw [inner_symmBilinOp, real_inner_comm, inner_symmBilinOp, hA u v]

private theorem fin_castLE_ne {m n : ℕ} (hmn : m ≤ n) {i j : Fin m} (hij : i ≠ j) :
    (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n) ≠ ⟨j.1, lt_of_lt_of_le j.2 hmn⟩ :=
  fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))

private theorem nonempty_subtrace_set (A : W →L[ℝ] W →L[ℝ] ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≤ Module.finrank ℝ W) :
    { s : ℝ | ∃ e : Fin ℓ → W, Orthonormal ℝ e ∧
      s = ∑ i : Fin ℓ, A (e i) (e i) }.Nonempty := by
  let b := stdOrthonormalBasis ℝ W
  refine ⟨_, fun i : Fin ℓ ↦ b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩,
    ⟨fun i ↦ b.orthonormal.1 _, fun {_ _} hij ↦ b.orthonormal.2 (fin_castLE_ne hℓ hij)⟩, rfl⟩

/-- **Ky Fan variational identity.** For a symmetric bilinear form `A` and `ℓ ≤ dim W`, there
exists an orthonormal eigenbasis `b` with nondecreasing eigenvalues `lam` such that
`subtrace A ℓ` equals both `∑_{i < ℓ} lam i` and `∑_{i < ℓ} A (b i) (b i)`. -/
theorem exists_orthonormalBasis_subtrace_eq {A : W →L[ℝ] W →L[ℝ] ℝ}
    (hA : ∀ u v : W, A u v = A v u) {ℓ : ℕ} (hℓ : ℓ ≤ Module.finrank ℝ W) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W)
      (lam : Fin (Module.finrank ℝ W) → ℝ),
      Monotone lam ∧
      (∀ i v, A (b i) v = lam i * ⟪b i, v⟫_ℝ) ∧
      subtrace A ℓ = ∑ i : Fin ℓ, lam ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ ∧
      subtrace A ℓ = ∑ i : Fin ℓ,
        A (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) := by
  let d := Module.finrank ℝ W
  have hT : (symmBilinOp A).IsSymmetric := isSymmetric_symmBilinOp hA
  let rev : Fin d ≃ Fin d := Fin.revPerm
  let b : OrthonormalBasis (Fin d) ℝ W := (hT.eigenvectorBasis rfl).reindex rev
  let lam : Fin d → ℝ := fun i ↦ hT.eigenvalues rfl (rev i)
  have hmono : Monotone lam := fun _ _ hij ↦ hT.eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)
  have heig : ∀ (i : Fin d) (v : W), A (b i) v = lam i * ⟪b i, v⟫_ℝ := fun i v ↦ by
    have hbv : b i = hT.eigenvectorBasis rfl (rev i) := by
      simp [b, rev, OrthonormalBasis.reindex_apply]
    rw [← inner_symmBilinOp, hbv, hT.apply_eigenvectorBasis rfl (rev i), real_inner_smul_left]
    rfl
  have hdiag : ∀ i : Fin d, A (b i) (b i) = lam i := fun i ↦ by
    rw [heig i (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hsub_eq : subtrace A ℓ = ∑ i : Fin ℓ, lam ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ := by
    apply le_antisymm
    · have he₀ : Orthonormal ℝ (fun i : Fin ℓ ↦ b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
        ⟨fun i ↦ b.orthonormal.1 _,
          fun {_ _} hij ↦ b.orthonormal.2 (fin_castLE_ne hℓ hij)⟩
      simpa only [hdiag] using subtrace_le_sum_orthonormal A he₀
    · refine le_csInf (nonempty_subtrace_set A hℓ) ?_
      rintro s ⟨e, he, rfl⟩
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0; simp
      have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
      let j₀ : Fin d := ⟨ℓ - 1, lt_of_lt_of_le (Nat.sub_lt hℓ_pos zero_lt_one) hℓ⟩
      let w : Fin d → ℝ := fun k ↦ ∑ i : Fin ℓ, ⟪b k, e i⟫_ℝ ^ 2
      have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hw_le_one : ∀ k, w k ≤ 1 := fun k ↦ by
        have hparseval : ∑ i : Fin ℓ, ⟪e i, b k⟫_ℝ ^ 2 ≤ ‖b k‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (b k)
        calc w k = ∑ i : Fin ℓ, ⟪e i, b k⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
          _ ≤ ‖b k‖ ^ 2 := hparseval
          _ = 1 := by rw [b.orthonormal.1 k, one_pow]
      have hw_sum : ∑ k : Fin d, w k = (ℓ : ℝ) := by
        calc ∑ k : Fin d, w k
            = ∑ i : Fin ℓ, ∑ k : Fin d, ⟪b k, e i⟫_ℝ ^ 2 := Finset.sum_comm
          _ = ∑ i : Fin ℓ, ‖e i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
                simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (e i)
          _ = ∑ _i : Fin ℓ, (1 : ℝ) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [he.1 i, one_pow]
          _ = (ℓ : ℝ) := by simp
      have hAe : ∑ i : Fin ℓ, A (e i) (e i) = ∑ k : Fin d, lam k * w k := by
        have hsingle : ∀ i : Fin ℓ,
            A (e i) (e i) = ∑ k : Fin d, lam k * ⟪b k, e i⟫_ℝ ^ 2 := fun i ↦ by
          have hexp := b.sum_repr' (e i)
          have h1 : A (e i) (e i) = A (∑ k : Fin d, ⟪b k, e i⟫_ℝ • b k) (e i) := by
            rw [hexp]
          rw [h1, map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heig k (e i)]; ring
        simp_rw [hsingle]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hAe]
      let S : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ k.1 < ℓ
      let emb : Fin ℓ → Fin d := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩
      have hemb_inj : ∀ i₁ i₂ : Fin ℓ, emb i₁ = emb i₂ → i₁ = i₂ :=
        fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
      have hS_sum : ∑ k ∈ S, lam k = ∑ i : Fin ℓ, lam (emb i) :=
        (Finset.sum_nbij emb (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun i₁ _ i₂ _ h ↦ hemb_inj i₁ i₂ h)
          (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      have hS_card : (S.card : ℝ) = (ℓ : ℝ) := by
        have h1 : ∑ _k ∈ S, (1 : ℝ) = ∑ _i : Fin ℓ, (1 : ℝ) :=
          (Finset.sum_nbij emb (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun i₁ _ i₂ _ h ↦ hemb_inj i₁ i₂ h)
            (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        simpa [Finset.sum_const] using h1
      rw [← hS_sum]
      have hdiff : ∑ k : Fin d, lam k * w k - ∑ k ∈ S, lam k =
          ∑ k ∈ Sᶜ, (lam k - lam j₀) * w k +
            ∑ k ∈ S, (lam j₀ - lam k) * (1 - w k) := by
        have hsplit1 : ∑ k : Fin d, lam k * w k =
            ∑ k ∈ S, lam k * w k + ∑ k ∈ Sᶜ, lam k * w k := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hsplit2 : ∑ k : Fin d, w k = ∑ k ∈ S, w k + ∑ k ∈ Sᶜ, w k := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hbal : ∑ k ∈ Sᶜ, w k = ∑ k ∈ S, (1 - w k) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]; linarith
        have h1 : ∑ k ∈ Sᶜ, (lam k - lam j₀) * w k =
            ∑ k ∈ Sᶜ, lam k * w k - lam j₀ * ∑ k ∈ Sᶜ, w k := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : ∑ k ∈ S, (lam j₀ - lam k) * (1 - w k) =
            lam j₀ * ∑ k ∈ S, (1 - w k) - ∑ k ∈ S, lam k + ∑ k ∈ S, lam k * w k := by
          have : ∑ k ∈ S, (lam j₀ - lam k) * (1 - w k) =
              ∑ k ∈ S, (lam j₀ * (1 - w k) - lam k + lam k * w k) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit1, h1, h2, hbal]; ring
      have hterm1 : 0 ≤ ∑ k ∈ Sᶜ, (lam k - lam j₀) * w k := by
        refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (hw_nonneg k)
        have hge : ℓ ≤ k.1 := by
          simpa only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, S]
            using hk
        exact sub_nonneg.mpr (hmono (Nat.le_trans (Nat.sub_le ℓ 1) hge))
      have hterm2 : 0 ≤ ∑ k ∈ S, (lam j₀ - lam k) * (1 - w k) := by
        refine Finset.sum_nonneg fun k hk ↦ mul_nonneg ?_ (sub_nonneg.mpr (hw_le_one k))
        exact sub_nonneg.mpr (hmono (Nat.le_sub_one_of_lt (Finset.mem_filter.mp hk).2))
      linarith
  exact ⟨b, lam, hmono, heig, hsub_eq,
    hsub_eq.trans (Finset.sum_congr rfl fun i _ ↦ (hdiag _).symm)⟩

/-- For a positive semidefinite bilinear form `A` and `ℓ ≤ dim W`, `0 ≤ subtrace A ℓ`. -/
theorem subtrace_nonneg_of_posSemidef {A : W →L[ℝ] W →L[ℝ] ℝ}
    (hpos : ∀ v : W, 0 ≤ A v v) {ℓ : ℕ} (hℓ : ℓ ≤ Module.finrank ℝ W) :
    0 ≤ subtrace A ℓ := by
  refine le_csInf (nonempty_subtrace_set A hℓ) ?_
  rintro s ⟨e, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ hpos (e i)

/-- For a symmetric positive semidefinite form `A` and `ℓ ≤ dim W`, `subtrace A ℓ = 0` iff
`ℓ ≤ finrank (ker (symmBilinOp A))`. -/
theorem subtrace_eq_zero_iff_le_finrank_ker {A : W →L[ℝ] W →L[ℝ] ℝ}
    (hA : ∀ u v : W, A u v = A v u) (hpos : ∀ v : W, 0 ≤ A v v)
    {ℓ : ℕ} (hℓ : ℓ ≤ Module.finrank ℝ W) :
    subtrace A ℓ = 0 ↔ ℓ ≤ Module.finrank ℝ (LinearMap.ker (symmBilinOp A)) := by
  obtain ⟨b, lam, -, heig, hsub_lam, _⟩ := exists_orthonormalBasis_subtrace_eq hA hℓ
  have hlam_nn : ∀ i : Fin (Module.finrank ℝ W), 0 ≤ lam i := fun i ↦ by
    have h := hpos (b i)
    rwa [heig i (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at h
  have hker_vec : ∀ i : Fin (Module.finrank ℝ W),
      b i ∈ LinearMap.ker (symmBilinOp A) ↔ lam i = 0 := fun i ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ext_inner_right ℝ fun v ↦ ?_⟩
    · have h := inner_symmBilinOp A (b i) (b i)
      rw [h0, inner_zero_left, heig i (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one] at h
      exact h.symm
    · rw [inner_symmBilinOp, heig i v, h0, zero_mul, inner_zero_left]
  constructor
  · intro hzero
    rw [hsub_lam] at hzero
    have hlam0 : ∀ i : Fin ℓ, lam ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hlam_nn _).mp hzero i (Finset.mem_univ i)
    let f : Fin ℓ → LinearMap.ker (symmBilinOp A) :=
      fun i ↦ ⟨b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩, (hker_vec _).mpr (hlam0 i)⟩
    have horth : Orthonormal ℝ (fun i : Fin ℓ ↦ b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
      ⟨fun i ↦ b.orthonormal.1 _, fun {_ _} hij ↦ b.orthonormal.2 (fin_castLE_ne hℓ hij)⟩
    have hli : LinearIndependent ℝ f :=
      horth.linearIndependent.of_comp (Submodule.subtype (LinearMap.ker (symmBilinOp A)))
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  · intro hle_ker
    let K := LinearMap.ker (symmBilinOp A)
    let eK := stdOrthonormalBasis ℝ K
    let e : Fin ℓ → W := fun i ↦ (eK ⟨i.1, lt_of_lt_of_le i.2 hle_ker⟩ : W)
    have he : Orthonormal ℝ e := ⟨fun i ↦ eK.orthonormal.1 ⟨i.1, lt_of_lt_of_le i.2 hle_ker⟩,
      fun {_ _} hij ↦ by
        simpa only [e, Submodule.coe_inner] using
          eK.orthonormal.2 (fin_castLE_ne hle_ker hij)⟩
    have hle0 : subtrace A ℓ ≤ 0 :=
      (subtrace_le_sum_orthonormal A he).trans_eq <|
        (Finset.sum_congr rfl fun i _ ↦ by
          rw [← inner_symmBilinOp, LinearMap.mem_ker.mp (eK _).2, inner_zero_left]).trans
          Finset.sum_const_zero
    exact le_antisymm hle0 (subtrace_nonneg_of_posSemidef hpos hℓ)

/-- Operator-norm Lipschitz bound for `subtrace`:
`|subtrace A ℓ - subtrace B ℓ| ≤ ℓ * ‖A - B‖` for `ℓ ≤ dim W`. -/
theorem abs_subtrace_sub_le (A B : W →L[ℝ] W →L[ℝ] ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≤ Module.finrank ℝ W) :
    |subtrace A ℓ - subtrace B ℓ| ≤ (ℓ : ℝ) * ‖A - B‖ := by
  have hle_one_side : ∀ X Y : W →L[ℝ] W →L[ℝ] ℝ,
      subtrace X ℓ - subtrace Y ℓ ≤ (ℓ : ℝ) * ‖X - Y‖ := fun X Y ↦ by
    suffices h : subtrace X ℓ - (ℓ : ℝ) * ‖X - Y‖ ≤ subtrace Y ℓ by linarith
    refine le_csInf (nonempty_subtrace_set Y hℓ) ?_
    rintro s ⟨e, he, rfl⟩
    have hX : subtrace X ℓ ≤ ∑ i : Fin ℓ, X (e i) (e i) := subtrace_le_sum_orthonormal X he
    have hdiff : ∑ i : Fin ℓ, X (e i) (e i) - ∑ i : Fin ℓ, Y (e i) (e i) ≤
        (ℓ : ℝ) * ‖X - Y‖ := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin ℓ, (X (e i) (e i) - Y (e i) (e i))
          = ∑ i : Fin ℓ, (X - Y) (e i) (e i) := by simp
        _ ≤ ∑ i : Fin ℓ, ‖(X - Y) (e i) (e i)‖ :=
            Finset.sum_le_sum fun i _ ↦ le_abs_self _
        _ ≤ ∑ _i : Fin ℓ, ‖X - Y‖ := Finset.sum_le_sum fun i _ ↦ by
              calc ‖(X - Y) (e i) (e i)‖ ≤ ‖(X - Y) (e i)‖ * ‖e i‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ (‖X - Y‖ * ‖e i‖) * ‖e i‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (X - Y) _)
                      (norm_nonneg _)
                _ = ‖X - Y‖ := by rw [he.1 i, mul_one, mul_one]
        _ = (ℓ : ℝ) * ‖X - Y‖ := by simp [Finset.sum_const]
    linarith
  rw [abs_le]
  have hba := hle_one_side B A
  have hnorm_symm : ‖B - A‖ = ‖A - B‖ := by
    rw [← norm_neg (A - B), neg_sub]
  rw [hnorm_symm] at hba
  exact ⟨by linarith, hle_one_side A B⟩

end SpectralSubtrace

/-! ### 2. Continuity of `subtrace` along smooth `(0, 2)`-tensor fields -/

section ContinuousSubtrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a smooth `(0, 2)`-tensor field `A` on `M` and `ℓ ≤ dim M`, the subtrace function
`x ↦ subtrace (A x) ℓ` is continuous on `M`. -/
theorem continuous_subtrace
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hA : CMDiff ∞ (bilinTensorSection I M A))
    {ℓ : ℕ} (hℓ : ℓ ≤ Module.finrank ℝ E) :
    Continuous (fun x : M ↦ subtrace (A x) ℓ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨U, hUopen, hx₀U, u, huFrame, huOrth⟩ := TauCeti.exists_isLocalFrameOn_orthonormal
    (I := I) (F := E) (V := TangentSpace I) (n := ∞) x₀
  let d := Module.finrank ℝ E
  let bx : ∀ x ∈ U, OrthonormalBasis (Fin d) ℝ (TangentSpace I x) := fun x hx ↦
    OrthonormalBasis.mk (huOrth x hx)
      ((huOrth x hx).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp [TauCeti.finrank_tangentSpace])).ge
  let B : M → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, A x (u i x) (u j x) •
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).smulRight
        (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
  have hcoeff_cont : ∀ i j : Fin d, ContinuousAt (fun x ↦ A x (u i x) (u j x)) x₀ :=
    fun i j ↦ ((contMDiffAt_totalSpace_iff.mp ((hA x₀).clm_bundle_apply₂ (F₃ := ℝ)
      (E₃ := Bundle.Trivial M ℝ) (huFrame.contMDiffAt hUopen hx₀U i)
      (huFrame.contMDiffAt hUopen hx₀U j))).2).continuousAt
  have hB_eq : ∀ x (hx : x ∈ U),
      B x = (A x).bilinearComp (bx x hx).repr.symm.toLinearIsometry.toContinuousLinearMap
        (bx x hx).repr.symm.toLinearIsometry.toContinuousLinearMap := by
    intro x hx; ext v w
    have htoEuc : ∀ z : EuclideanSpace ℝ (Fin d),
        (bx x hx).repr.symm z = ∑ k : Fin d, z k • u k x := fun z ↦ by
      rw [← (bx x hx).sum_repr_symm z]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [bx, OrthonormalBasis.coe_mk]
    have hL : B x v w = ∑ i : Fin d, ∑ j : Fin d, A x (u i x) (u j x) * (v i * w j) := by
      simp only [B, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_left, map_one, one_mul]
    have hR : ((A x).bilinearComp (bx x hx).repr.symm.toLinearIsometry.toContinuousLinearMap
        (bx x hx).repr.symm.toLinearIsometry.toContinuousLinearMap) v w =
        ∑ i : Fin d, ∑ j : Fin d, A x (u i x) (u j x) * (v i * w j) := by
      change A x ((bx x hx).repr.symm v) ((bx x hx).repr.symm w) = _
      rw [htoEuc v, htoEuc w, map_sum (A x), FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul (A x), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
    rw [hL, hR]
  have hsub_ev :
      (fun x : M ↦ subtrace (A x) ℓ) =ᶠ[𝓝 x₀] fun x : M ↦ subtrace (B x) ℓ := by
    filter_upwards [hUopen.mem_nhds hx₀U] with x hx
    rw [hB_eq x hx, subtrace_bilinearComp_linearIsometryEquiv]
  have hℓE : ℓ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hℓ
  have hB_sub_cont : ContinuousAt (fun x ↦ subtrace (B x) ℓ) x₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := ((ℓ : ℝ) + 1) * (((d : ℝ) * (d : ℝ)) + 1)
    have hC_pos : 0 < C := by positivity
    have hnear : ∀ᶠ x in 𝓝 x₀, ∀ i j : Fin d,
        |A x (u i x) (u j x) - A x₀ (u i x₀) (u j x₀)| < ε / C := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (Metric.tendsto_nhds.mp (hcoeff_cont i j).tendsto (ε / C) (by positivity)).mono
        fun x hx ↦ by simpa only [Real.dist_eq] using hx
    refine hnear.mono fun x hx ↦ ?_
    rw [Real.dist_eq]
    have hnorm_le : ‖B x - B x₀‖ ≤ (d : ℝ) * (d : ℝ) * (ε / C) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      have heval : (B x - B x₀) v w = ∑ i : Fin d, ∑ j : Fin d,
          (A x (u i x) (u j x) - A x₀ (u i x₀) (u j x₀)) * (v i * w j) := by
        simp only [B, sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          EuclideanSpace.inner_single_left, map_one, one_mul, ← Finset.sum_sub_distrib, ← sub_mul]
      rw [heval, Real.norm_eq_abs]
      calc |∑ i : Fin d, ∑ j : Fin d,
              (A x (u i x) (u j x) - A x₀ (u i x₀) (u j x₀)) * (v i * w j)|
          ≤ ∑ i : Fin d, ∑ j : Fin d,
              |A x (u i x) (u j x) - A x₀ (u i x₀) (u j x₀)| * (|v i| * |w j|) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_mul]
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (ε / C) * (‖v‖ * ‖w‖) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hvi : |v i| ≤ ‖v‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
            have hwj : |w j| ≤ ‖w‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
            exact mul_le_mul (hx i j).le (mul_le_mul hvi hwj (abs_nonneg _) (norm_nonneg _))
              (by positivity) (by positivity)
        _ = (d : ℝ) * (d : ℝ) * (ε / C) * ‖v‖ * ‖w‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc |subtrace (B x) ℓ - subtrace (B x₀) ℓ|
        ≤ (ℓ : ℝ) * ‖B x - B x₀‖ := abs_subtrace_sub_le (B x) (B x₀) hℓE
      _ ≤ (ℓ : ℝ) * ((d : ℝ) * (d : ℝ) * (ε / C)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg ℓ)
      _ < C * (ε / C) := by
          have hlt : (ℓ : ℝ) * ((d : ℝ) * (d : ℝ)) < C := by
            dsimp only [C]; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) d]
          linarith [mul_lt_mul_of_pos_right hlt (div_pos hε hC_pos)]
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact hB_sub_cont.congr hsub_ev.symm

end ContinuousSubtrace

/-! ### 3. Drift + zero-order viscosity strong minimum principle -/

section DriftViscosityDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Viscosity supersolution** of `Δ u + ⟪X, ∇ u⟫ ≤ c u`: `u` is continuous, and for every
`p : M` and every `C²` lower support function `ξ` touching `u` from below at `p`,
`laplaceBeltrami I ξ p + ⟪X p, mgradient I ξ p⟫_ℝ ≤ c p * u p`. -/
def IsDriftViscositySupersolution (X : Π x : M, TangentSpace I x) (c u : M → ℝ) : Prop :=
  Continuous u ∧ ∀ (p : M) (ξ : M → ℝ), ContMDiffAt I 𝓘(ℝ) 2 ξ p → ξ p = u p →
    (∀ᶠ x in 𝓝 p, ξ x ≤ u x) →
    laplaceBeltrami I ξ p + ⟪X p, mgradient I ξ p⟫_ℝ ≤ c p * u p

/-- Characterization of `IsDriftViscositySupersolution`. -/
@[simp, grind =]
theorem isDriftViscositySupersolution_iff {X : Π x : M, TangentSpace I x} {c u : M → ℝ} :
    IsDriftViscositySupersolution I X c u ↔
      Continuous u ∧ ∀ (p : M) (ξ : M → ℝ),
        ContMDiffAt I 𝓘(ℝ) 2 ξ p → ξ p = u p → (∀ᶠ x in 𝓝 p, ξ x ≤ u x) →
        laplaceBeltrami I ξ p + ⟪X p, mgradient I ξ p⟫_ℝ ≤ c p * u p := Iff.rfl

end DriftViscosityDefs

section DriftViscosityMinimumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_eq_coord_fderiv {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {y : M} (hy : y ∈ (chartAt H α).source) {f : M → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (v : TangentSpace I y) :
    mvfderiv I f y v =
      fderiv ℝ (f ∘ coordFromEuc I hdim α) (coordToEuc I hdim α y)
        (∑ i : Fin (n + 1),
          (Module.finBasis ℝ E).repr
            ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y v)
            ((finCongr hdim).symm i) • EuclideanSpace.single i (1 : ℝ)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hy_base : y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  have hv_expand : v = ∑ i : Fin (n + 1),
      b.repr (e.continuousLinearMapAt ℝ y v) ((finCongr hdim).symm i) •
        chartLocalFrame (I := I) α ((finCongr hdim).symm i) y := by
    rw [Equiv.sum_comp (finCongr hdim).symm
      (fun j ↦ b.repr (e.continuousLinearMapAt ℝ y v) j • chartLocalFrame (I := I) α j y)]
    simpa only [chartLocalFrame_def] using
      b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy_base v
  conv_lhs => rw [hv_expand]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mvfderiv_chartLocalFrame_coordFromEuc hdim α hy hf i]

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem continuousOn_coordDriftVec {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (α : M)
    {X : Π x : M, TangentSpace I x} (hX : Continuous (T% X)) :
    ContinuousOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∑ i : Fin (n + 1),
        (Module.finBasis ℝ E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
            (coordFromEuc I hdim α z) (X (coordFromEuc I hdim α z)))
          ((finCongr hdim).symm i) • EuclideanSpace.single i (1 : ℝ))
      (coordTarget I hdim α) := by
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  refine continuousOn_finsetSum _ fun i _ ↦ ?_
  have hcomp : ContinuousOn (fun z ↦ TotalSpace.mk' E (coordFromEuc I hdim α z)
      (X (coordFromEuc I hdim α z))) (coordTarget I hdim α) :=
    hX.comp_continuousOn (contMDiffOn_coordFromEuc hdim α).continuousOn
  have hbase_mem : ∀ z ∈ coordTarget I hdim α,
      coordFromEuc I hdim α z ∈ e.baseSet := fun z hz ↦ by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using
      coordFromEuc_mem_chart_source hdim hz
  have htriv : ContinuousOn (fun z ↦ (e (TotalSpace.mk' E (coordFromEuc I hdim α z)
      (X (coordFromEuc I hdim α z)))).2) (coordTarget I hdim α) :=
    ContinuousOn.snd (e.continuousOn.comp hcomp fun z hz ↦ by
      rw [e.source_eq, Set.mem_preimage]; exact hbase_mem z hz)
  have hlin : ContinuousOn (fun z ↦ b.coord ((finCongr hdim).symm i)
      (e (TotalSpace.mk' E (coordFromEuc I hdim α z) (X (coordFromEuc I hdim α z)))).2)
      (coordTarget I hdim α) :=
    (LinearMap.toContinuousLinearMap
      (b.coord ((finCongr hdim).symm i))).continuous.comp_continuousOn htriv
  have hcoeff : ContinuousOn (fun z ↦ b.repr (e.continuousLinearMapAt ℝ
      (coordFromEuc I hdim α z) (X (coordFromEuc I hdim α z)))
      ((finCongr hdim).symm i)) (coordTarget I hdim α) := by
    refine hlin.congr fun z hz ↦ ?_
    dsimp only
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hbase_mem z hz),
      Basis.coord_apply]
  exact hcoeff.smul continuousOn_const

private theorem fderiv_and_laplaceBeltrami_barrier_support {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (x : M)
    {z_star y' : EuclideanSpace ℝ (Fin (n + 1))} (hz_star_s : z_star ∈ coordTarget I hdim x)
    (α_g r η C₀ : ℝ) {X : Π q : M, TangentSpace I q} :
    let φ := coordToEuc I hdim x
    let φ_inv := coordFromEuc I hdim x
    let y_star := φ_inv z_star
    let wg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
      Real.exp (-α_g * ‖z - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2)
    let ξ : M → ℝ := fun q ↦ η * wg (φ q) + C₀
    let bX : EuclideanSpace ℝ (Fin (n + 1)) :=
      ∑ i : Fin (n + 1),
        (Module.finBasis ℝ E).repr
          ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y_star (X y_star))
          ((finCongr hdim).symm i) • EuclideanSpace.single i (1 : ℝ)
    ContMDiffAt I 𝓘(ℝ) 2 ξ y_star ∧
      laplaceBeltrami I ξ y_star + ⟪X y_star, mgradient I ξ y_star⟫_ℝ =
        η * ((4 * α_g ^ 2 * (chartMetricInv I hdim x z_star).toQuadraticForm' (z_star - y') -
          2 * α_g * (chartMetricInv I hdim x z_star).trace -
          2 * α_g * ⟪z_star - y', chartDrift I hdim x z_star + bX⟫) *
          Real.exp (-α_g * ‖z_star - y'‖ ^ 2)) := by
  intro φ φ_inv y_star wg ξ bX
  have hy_star_src : y_star ∈ (chartAt H x).source := coordFromEuc_mem_chart_source hdim hz_star_s
  have hφ_star : coordToEuc I hdim x y_star = z_star := coordToEuc_coordFromEuc hdim hz_star_s
  have hexp_sm : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-α_g * ‖w - y'‖ ^ 2)) :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp
  have hwg_sm : ContDiff ℝ ∞ wg := hexp_sm.sub contDiff_const
  have hξ_c2 : ContMDiffAt I 𝓘(ℝ) 2 ξ y_star :=
    (contMDiffAt_const.mul
      (contMDiffAt_comp_coordToEuc hdim hy_star_src (hwg_sm.contDiffAt.of_le (by simp)))).add
      contMDiffAt_const
  refine ⟨hξ_c2, ?_⟩
  have hcomp_ev : ξ ∘ φ_inv =ᶠ[𝓝 z_star] fun w ↦ η * wg w + C₀ := by
    filter_upwards [(isOpen_coordTarget hdim x).mem_nhds hz_star_s] with w hw
    simp only [ξ, Function.comp_apply, φ, φ_inv, coordToEuc_coordFromEuc hdim hw]
  have hfd_ev : fderiv ℝ (ξ ∘ φ_inv) =ᶠ[𝓝 z_star]
      fun w ↦ η • fderiv ℝ (fun t ↦ Real.exp (-α_g * ‖t - y'‖ ^ 2)) w := by
    filter_upwards [hcomp_ev.eventuallyEq_nhds] with w hw
    have hdiff_wg : DifferentiableAt ℝ wg w := hwg_sm.contDiffAt.differentiableAt (by simp)
    rw [hw.fderiv_eq, fderiv_add_const, fderiv_const_mul hdiff_wg,
      show wg = fun t ↦ Real.exp (-α_g * ‖t - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2) from rfl,
      fderiv_sub_const]
  have hfd_ξ : fderiv ℝ (ξ ∘ φ_inv) z_star =
      η • fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star := hfd_ev.eq_of_nhds
  have hfd2_ξ : fderiv ℝ (fderiv ℝ (ξ ∘ φ_inv)) z_star =
      η • fderiv ℝ (fderiv ℝ fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star := by
    have hc2 : ContDiff ℝ 2 (fun t : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Real.exp (-α_g * ‖t - y'‖ ^ 2)) := hexp_sm.of_le (by simp)
    have hdiff_fexp : DifferentiableAt ℝ
        (fderiv ℝ fun t ↦ Real.exp (-α_g * ‖t - y'‖ ^ 2)) z_star :=
      (hc2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [hfd_ev.fderiv_eq]; exact fderiv_const_smul (R := ℝ) hdiff_fexp η
  rw [laplaceBeltrami_eq_nondivergence hdim x hy_star_src hξ_c2,
    real_inner_comm, inner_mgradient,
    mvfderiv_eq_coord_fderiv hdim x hy_star_src (hξ_c2.mdifferentiableAt two_ne_zero) (X y_star),
    hφ_star]
  change ∑ i, ∑ j, chartMetricInv I hdim x z_star i j *
      fderiv ℝ (fderiv ℝ (ξ ∘ φ_inv)) z_star (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      fderiv ℝ (ξ ∘ φ_inv) z_star (chartDrift I hdim x z_star) +
      fderiv ℝ (ξ ∘ φ_inv) z_star bX = _
  rw [add_assoc, ← map_add, hfd_ξ, hfd2_ξ]
  have hfact : ∑ i, ∑ j, chartMetricInv I hdim x z_star i j *
      ((η • fderiv ℝ (fderiv ℝ fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star)
        (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) +
      (η • fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star)
        (chartDrift I hdim x z_star + bX) =
      η * (∑ i, ∑ j, chartMetricInv I hdim x z_star i j *
        ((fderiv ℝ (fderiv ℝ fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star)
          (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) +
        (fderiv ℝ (fun w ↦ Real.exp (-α_g * ‖w - y'‖ ^ 2)) z_star)
          (chartDrift I hdim x z_star + bX)) := by
    simp only [smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfact, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]

private theorem mem_ball_of_touching_annulus {n : ℕ}
    {y e z₂ z : EuclideanSpace ℝ (Fin (n + 1))} {R r : ℝ}
    (hr_pos : 0 < r) (hr_R : r ≤ R / 2) (he : ‖e‖ = 1) (hz₂ : z₂ = y + R • e)
    (hz : z ∈ closedBall (z₂ - r • e) r) (hne : z ≠ z₂) : z ∈ ball y R := by
  set y' := z₂ - r • e
  rw [mem_closedBall, dist_eq_norm] at hz
  have hsq_le : ‖z - y'‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - y')]
  have hsq_pos : 0 < ‖z - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hz_sub : z - z₂ = (z - y') - r • e := by dsimp only [y']; abel
  have hzy : z - y = (z - y') + (R - r) • e := by dsimp only [y']; rw [hz₂, sub_smul]; abel
  have hexp1 : ‖z - z₂‖ ^ 2 = ‖z - y'‖ ^ 2 - 2 * r * ⟪z - y', e⟫ + r ^ 2 := by
    rw [hz_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one,
      real_inner_smul_right]; ring
  have hexp2 : ‖z - y‖ ^ 2 =
      ‖z - y'‖ ^ 2 + 2 * (R - r) * ⟪z - y', e⟫ + (R - r) ^ 2 := by
    rw [hzy, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R - r), he,
      mul_one, real_inner_smul_right]; ring
  have hinner_lt : ⟪z - y', e⟫ < r := by nlinarith
  have hnorm_sq_lt : ‖z - y‖ ^ 2 < R ^ 2 := by nlinarith
  rw [mem_ball, dist_eq_norm]; nlinarith [norm_nonneg (z - y)]

private theorem not_touchingBall_of_isDriftViscositySupersolution {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {X : Π x : M, TangentSpace I x} (hX : Continuous (T% X))
    {c u : M → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ x : M, 0 ≤ c x)
    (hu : IsDriftViscositySupersolution I X c u) (hnn : ∀ x : M, 0 ≤ u x) (x : M)
    {y e : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1)
    (hsub : closedBall y R ⊆ coordTarget I hdim x)
    (hval : u (coordFromEuc I hdim x (y + R • e)) = 0)
    (hpos : ∀ z ∈ ball y R, 0 < u (coordFromEuc I hdim x z)) : False := by
  set φ := coordToEuc I hdim x; set φ_inv := coordFromEuc I hdim x
  set s := coordTarget I hdim x; set z₂ := y + R • e
  have hz₂_s : z₂ ∈ s := hsub (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le,
      he, mul_one])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_coordTarget hdim x) z₂ hz₂_s
  set r : ℝ := min (R / 2) (δ / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_R : r ≤ R / 2 := min_le_left _ _
  have hr_δ : r ≤ δ / 3 := min_le_right _ _
  set y' := z₂ - r • e; set K := closedBall z₂ (r / 2)
  have hKsub : K ⊆ s := fun z hz ↦
    hδ_sub (by rw [mem_ball]; rw [mem_closedBall] at hz; linarith)
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨z₂, mem_closedBall_self (by positivity)⟩
  obtain ⟨lam, Λ, β₀, hlam, hA, htr, hb₀⟩ :=
    exists_nondivergence_bounds_on_compact hdim x hKc hKsub
  set bX : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    ∑ i : Fin (n + 1),
      (Module.finBasis ℝ E).repr
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ
          (φ_inv z) (X (φ_inv z))) ((finCongr hdim).symm i) • EuclideanSpace.single i (1 : ℝ)
  obtain ⟨z_bX, -, hz_bX⟩ :=
    hKc.exists_isMaxOn hKne ((continuousOn_coordDriftVec hdim x hX).mono hKsub).norm
  have hcK_cont : ContinuousOn (fun z ↦ c (φ_inv z)) K :=
    hc_cont.comp_continuousOn ((contMDiffOn_coordFromEuc hdim x).continuousOn.mono hKsub)
  obtain ⟨z_c, -, hz_c⟩ := hKc.exists_isMaxOn hKne hcK_cont
  set γ : ℝ := c (φ_inv z_c); have hγ_nn : 0 ≤ γ := hc_nn (φ_inv z_c)
  set β : ℝ := |β₀| + ‖bX z_bX‖; have hβ_nn : 0 ≤ β := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hdist_y'_z₂ : dist z₂ y' = r := by
    rw [dist_eq_norm, show z₂ - y' = r • e by dsimp only [y']; abel, norm_smul,
      Real.norm_of_nonneg hr_pos.le, he, mul_one]
  set α_g : ℝ := max 1 ((1 + γ + 2 * |Λ| + 3 * r * β) / (4 * lam * (r / 2) ^ 2))
  have hα_ge1 : 1 ≤ α_g := le_max_left _ _; have hα_pos : 0 < α_g := zero_lt_one.trans_le hα_ge1
  have hα_big : 1 + γ + 2 * |Λ| + 3 * r * β ≤ 4 * lam * (r / 2) ^ 2 * α_g :=
    (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
  set wg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦
    Real.exp (-α_g * ‖z - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2)
  have hwg_sm : ContDiff ℝ ∞ wg :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  set F₁ := sphere z₂ (r / 2) ∩ closedBall y' r
  have hF₁_comp : IsCompact F₁ :=
    (isCompact_sphere z₂ (r / 2)).inter_right isClosed_closedBall
  have hF₁_cont : ContinuousOn (fun z ↦ u (φ_inv z)) F₁ :=
    hu.1.comp_continuousOn ((contMDiffOn_coordFromEuc hdim x).continuousOn.mono
      (fun _ hz ↦ hKsub (sphere_subset_closedBall hz.1)))
  obtain ⟨m, hm_pos, hm_le⟩ : ∃ m > 0, ∀ z ∈ F₁, m ≤ u (φ_inv z) := by
    by_cases hF₁_ne : F₁.Nonempty
    · obtain ⟨z_m, hz_m, hmin_m⟩ := hF₁_comp.exists_isMinOn hF₁_ne hF₁_cont
      have hne : z_m ≠ z₂ := fun h0 ↦ by
        have h1 := hz_m.1; rw [h0, mem_sphere, dist_self] at h1; linarith
      exact ⟨u (φ_inv z_m),
        hpos z_m (mem_ball_of_touching_annulus hr_pos hr_R he rfl hz_m.2 hne),
        fun _ hz ↦ hmin_m hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hF₁_ne
      exact ⟨1, zero_lt_one, fun _ hz ↦ by simp [hF₁_ne] at hz⟩
  set η : ℝ := m / 2; have hη_pos : 0 < η := half_pos hm_pos
  set f_test : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ u (φ_inv z) - η * wg z
  have hf_cont : ContinuousOn f_test K :=
    (hu.1.comp_continuousOn ((contMDiffOn_coordFromEuc hdim x).continuousOn.mono hKsub)).sub
      (continuousOn_const.mul hwg_sm.continuous.continuousOn)
  obtain ⟨z_star, hz_star_K, hz_star_min⟩ := hKc.exists_isMinOn hKne hf_cont
  have hf_star_le : f_test z_star ≤ 0 := by
    have hwg_z₂ : wg z₂ = 0 := by
      dsimp only [wg]; rw [← dist_eq_norm, hdist_y'_z₂, sub_self]
    have hf_z₂ : f_test z₂ = 0 := by simp [f_test, φ_inv, z₂, hval, hwg_z₂]
    rw [← hf_z₂]; exact hz_star_min (mem_closedBall_self (by positivity))
  have hz_star_ball : z_star ∈ ball z₂ (r / 2) := by
    by_contra hnot_ball
    have hsph : z_star ∈ sphere z₂ (r / 2) := by
      rw [mem_sphere]; rw [mem_closedBall] at hz_star_K; rw [mem_ball] at hnot_ball; linarith
    by_cases hcb : z_star ∈ closedBall y' r
    · have h1 := hm_le z_star ⟨hsph, hcb⟩
      have hwg_le1 : wg z_star ≤ 1 := by
        have := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z_star - y'‖] :
          -α_g * ‖z_star - y'‖ ^ 2 ≤ 0)
        linarith [Real.exp_pos (-α_g * r ^ 2)]
      dsimp only [f_test, η] at hf_star_le; nlinarith
    · rw [mem_closedBall, dist_eq_norm, not_le] at hcb
      have hsq : r ^ 2 < ‖z_star - y'‖ ^ 2 := by nlinarith [norm_nonneg (z_star - y')]
      have hwg_neg : wg z_star < 0 := by
        dsimp only [wg]; have hlt : -α_g * ‖z_star - y'‖ ^ 2 < -α_g * r ^ 2 := by nlinarith
        linarith [Real.exp_lt_exp.mpr hlt]
      have hnn_star := hnn (φ_inv z_star)
      dsimp only [f_test] at hf_star_le; nlinarith
  set y_star := φ_inv z_star; have hz_star_s : z_star ∈ s := hKsub hz_star_K
  have hy_star_src : y_star ∈ (chartAt H x).source := coordFromEuc_mem_chart_source hdim hz_star_s
  have hφ_star : φ y_star = z_star := coordToEuc_coordFromEuc hdim hz_star_s
  set C₀ : ℝ := u y_star - η * wg z_star; set ξ : M → ℝ := fun q ↦ η * wg (φ q) + C₀
  obtain ⟨hξ_c2, hlap_ξ⟩ :=
    fderiv_and_laplaceBeltrami_barrier_support hdim x hz_star_s α_g r η C₀ (X := X)
  have hξ_eq : ξ y_star = u y_star := by dsimp only [ξ, C₀]; rw [hφ_star]; ring
  have hξ_le : ∀ᶠ q in 𝓝 y_star, ξ q ≤ u q := by
    have hφ_cont : ContinuousAt φ y_star :=
      (contMDiffOn_coordToEuc hdim x).continuousOn.continuousAt
        ((chartAt H x).open_source.mem_nhds hy_star_src)
    have hball_nhds : ∀ᶠ q in 𝓝 y_star, φ q ∈ ball z₂ (r / 2) :=
      hφ_cont.preimage_mem_nhds (by rw [hφ_star]; exact isOpen_ball.mem_nhds hz_star_ball)
    filter_upwards [(chartAt H x).open_source.mem_nhds hy_star_src, hball_nhds] with q hq_src hq_b
    have hmin_q := hz_star_min (ball_subset_closedBall hq_b)
    change u y_star - η * wg z_star ≤ u (φ_inv (φ q)) - η * wg (φ q) at hmin_q
    rw [show φ_inv (φ q) = q from coordFromEuc_coordToEuc hdim hq_src] at hmin_q
    dsimp only [ξ, C₀]; linarith
  have hvisc := hu.2 y_star ξ hξ_c2 hξ_eq hξ_le
  have hlo : r / 2 ≤ ‖z_star - y'‖ := by
    have htri := dist_triangle z₂ z_star y'
    rw [dist_comm z₂ z_star, dist_eq_norm z_star y'] at htri; rw [mem_closedBall] at hz_star_K
    linarith
  have hhi : ‖z_star - y'‖ ≤ 3 * r / 2 := by
    have htri := dist_triangle z_star z₂ y'
    rw [dist_eq_norm z_star y'] at htri; rw [mem_closedBall] at hz_star_K; linarith
  have hQ : lam * (r / 2) ^ 2 ≤ (chartMetricInv I hdim x z_star).toQuadraticForm' (z_star - y') :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hlam.le).trans
      (hA z_star hz_star_K (z_star - y'))
  have hdrift_norm : ‖chartDrift I hdim x z_star + bX z_star‖ ≤ β :=
    (norm_add_le _ _).trans (add_le_add ((hb₀ z_star hz_star_K).trans (le_abs_self β₀))
      (hz_bX hz_star_K))
  have hinner : ⟪z_star - y', chartDrift I hdim x z_star + bX z_star⟫ ≤ (3 * r / 2) * β :=
    (real_inner_le_norm _ _).trans (mul_le_mul hhi hdrift_norm (norm_nonneg _) (by positivity))
  have htr_le : (chartMetricInv I hdim x z_star).trace ≤ |Λ| :=
    (htr z_star hz_star_K).trans (le_abs_self Λ)
  have hcoef_ge : 1 + γ ≤
      4 * α_g ^ 2 * (chartMetricInv I hdim x z_star).toQuadraticForm' (z_star - y') -
      2 * α_g * (chartMetricInv I hdim x z_star).trace -
      2 * α_g * ⟪z_star - y', chartDrift I hdim x z_star + bX z_star⟫ := by
    have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α_g ^ 2)
    have h2 : α_g * (1 + γ + 2 * |Λ| + 3 * r * β) ≤ 4 * α_g ^ 2 * (lam * (r / 2) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hα_big hα_pos.le; linarith
    have h3 : (1 + γ) ≤ α_g * (1 + γ) := le_mul_of_one_le_left (by linarith) hα_ge1
    have h4 := mul_le_mul_of_nonneg_left htr_le (by positivity : (0 : ℝ) ≤ 2 * α_g)
    have h5 := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * α_g)
    linarith
  have hexp_pos : 0 < Real.exp (-α_g * ‖z_star - y'‖ ^ 2) := Real.exp_pos _
  have hu_le : u y_star ≤ η * Real.exp (-α_g * ‖z_star - y'‖ ^ 2) := by
    have : u y_star - η *
        (Real.exp (-α_g * ‖z_star - y'‖ ^ 2) - Real.exp (-α_g * r ^ 2)) ≤ 0 := hf_star_le
    linarith [mul_pos hη_pos (Real.exp_pos (-α_g * r ^ 2))]
  have hcu_le : c y_star * u y_star ≤ γ * (η * Real.exp (-α_g * ‖z_star - y'‖ ^ 2)) :=
    mul_le_mul (hz_c hz_star_K) hu_le (hnn y_star) hγ_nn
  have hlap_gt : γ * (η * Real.exp (-α_g * ‖z_star - y'‖ ^ 2)) <
      laplaceBeltrami I ξ y_star + ⟪X y_star, mgradient I ξ y_star⟫_ℝ := by
    rw [hlap_ξ]
    have hpos_prod : 0 < η * Real.exp (-α_g * ‖z_star - y'‖ ^ 2) := mul_pos hη_pos hexp_pos
    linarith [mul_le_mul_of_nonneg_right hcoef_ge hpos_prod.le]
  linarith

/-- **Drift + zero-order viscosity strong minimum principle on connected manifolds.**
On a connected boundaryless smooth Riemannian manifold of dimension `n + 1`, let `X` be a
continuous vector field, `c ≥ 0` continuous, and `u ≥ 0` a viscosity supersolution of
`Δ u + ⟪X, ∇ u⟫ ≤ c u`. If `u` vanishes at `x₀`, then `u` vanishes identically. -/
theorem eq_zero_of_isDriftViscositySupersolution_of_nonneg [ConnectedSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {X : Π x : M, TangentSpace I x} (hX : Continuous (T% X))
    {c u : M → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ x : M, 0 ≤ c x)
    (hu : IsDriftViscositySupersolution I X c u) (hnn : ∀ x : M, 0 ≤ u x)
    {x₀ : M} (hx₀ : u x₀ = 0) :
    ∀ x : M, u x = 0 := by
  have heqOn := isPreconnected_univ.eqOn_const_of_eventually_eq (mem_univ x₀)
    (fun _ _ ↦ hu.1.continuousAt) fun x _ hx ↦ ?_
  · intro x; simpa only [Function.const_apply, hx₀] using heqOn (mem_univ x)
  rw [hx₀] at hx
  set φ := coordToEuc I hdim x; set φ_inv := coordFromEuc I hdim x; set z_x := φ x
  have hx_src : x ∈ (chartAt H x).source := mem_chart_source H x
  have hzx_mem : z_x ∈ coordTarget I hdim x := coordToEuc_mem_coordTarget hdim hx_src
  set u_neg : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z ↦ -(u (φ_inv z))
  have hu_x : u (φ_inv z_x) = 0 := by
    simp only [φ_inv, z_x, φ, coordFromEuc_coordToEuc hdim hx_src, hx]
  have hu_neg_zx : u_neg z_x = 0 := by simp [u_neg, hu_x]
  have hcont_near : ∀ᶠ z in 𝓝 z_x, ContinuousAt u_neg z := by
    filter_upwards [(isOpen_coordTarget hdim x).mem_nhds hzx_mem] with z hz
    exact (hu.1.continuousAt.comp
      ((contMDiffOn_coordFromEuc hdim x).continuousOn.continuousAt
        ((isOpen_coordTarget hdim x).mem_nhds hz))).neg
  have hmax_zx : IsLocalMax u_neg z_x := Filter.Eventually.of_forall fun z ↦ by
    change -(u (φ_inv z)) ≤ u_neg z_x; rw [hu_neg_zx]; linarith [hnn (φ_inv z)]
  have hzero_coord : ∀ᶠ z in 𝓝 z_x, u_neg z = u_neg z_x := by
    refine eventually_eq_of_isLocalMax_of_forall_not_lt_ball
      ((isOpen_coordTarget hdim x).mem_nhds hzx_mem) hcont_near hmax_zx
      fun y e R hR he hsub _ hval hlt ↦ ?_
    have hval0 : u (φ_inv (y + R • e)) = 0 := by
      rw [hu_neg_zx] at hval; change -(u (φ_inv (y + R • e))) = 0 at hval; linarith
    have hpos : ∀ z ∈ ball y R, 0 < u (φ_inv z) := fun z hz ↦ by
      have hz' := hlt z hz; rw [hval, hu_neg_zx] at hz'; change -(u (φ_inv z)) < 0 at hz'; linarith
    exact not_touchingBall_of_isDriftViscositySupersolution hdim hX hc_cont hc_nn hu hnn x
      hR he hsub hval0 hpos
  have hφ_cont : ContinuousAt φ x :=
    (contMDiffOn_coordToEuc hdim x).continuousOn.continuousAt
      ((chartAt H x).open_source.mem_nhds hx_src)
  filter_upwards [(chartAt H x).open_source.mem_nhds hx_src, hφ_cont.preimage_mem_nhds hzero_coord]
    with y hy_src hy_eq
  rw [hu_neg_zx] at hy_eq; change -(u (φ_inv (φ y))) = 0 at hy_eq
  rw [show φ_inv (φ y) = y from coordFromEuc_coordToEuc hdim hy_src] at hy_eq; linarith

/-- **Zero-drift viscosity strong minimum principle on connected manifolds.**
Specialization of `eq_zero_of_isDriftViscositySupersolution_of_nonneg` to `X = 0`. -/
theorem eq_zero_of_isViscositySupersolution_of_nonneg [ConnectedSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    {c u : M → ℝ} (hc_cont : Continuous c) (hc_nn : ∀ x : M, 0 ≤ c x)
    (hu : IsDriftViscositySupersolution I (0 : Π x : M, TangentSpace I x) c u)
    (hnn : ∀ x : M, 0 ≤ u x) {x₀ : M} (hx₀ : u x₀ = 0) :
    ∀ x : M, u x = 0 := by
  have hX0 : Continuous (T% (0 : Π x : M, TangentSpace I x)) :=
    (contMDiff_zeroSection (IB := I) (F := E) (E := TangentSpace I) (n := ∞) ℝ).continuous
  exact eq_zero_of_isDriftViscositySupersolution_of_nonneg hdim hX0 hc_cont hc_nn hu hnn hx₀

end DriftViscosityMinimumPrinciple

/-! ### 4. Bryan–Ivaki–Scheuer Subtrace Viscosity Lemma -/

section SubtraceViscosityLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem hasDerivAt_and_deriv_deriv_comp_riemannianExp_smul
    {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (v : TangentSpace I p) :
    HasDerivAt (fun t : ℝ ↦ f (riemannianExp I M p (t • v))) (mvfderiv I f p v) 0 ∧
      deriv (deriv fun t : ℝ ↦ f (riemannianExp I M p (t • v))) 0 = hessian I f p v v := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
  have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ t • v) := contDiff_id.smul contDiff_const
  have hopen_s : IsOpen {t : ℝ | t • v ∈ U} :=
    hU.isOpen.preimage (continuous_id.smul continuous_const)
  have h0s : (0 : ℝ) ∈ {t : ℝ | t • v ∈ U} := by simp [hU.zero_mem]
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ {t : ℝ | t • v ∈ U} :=
    (contMDiffOn_riemannianExp p).comp hlin.contMDiff.contMDiffOn
      (fun _ ht ↦ hU.subset_expDomain ht)
  have hγ0 : γ 0 = p := by simp [γ]
  have hvel : ∀ t ∈ {t : ℝ | t • v ∈ U},
      curveVelocity I γ t = normalCoordinateField I M p U v (γ t) := fun t ht ↦
    hU.curveVelocity_riemannianExp_smul_eq_normalCoordinateField ht
  have hvel0 : curveVelocity I γ 0 = v := by
    simpa only [γ] using curveVelocity_riemannianExp_smul_zero p v
  have hγ_mdiff : ∀ t ∈ {t : ℝ | t • v ∈ U}, MDiffAt γ t := fun t ht ↦
    ((hγ_sm t ht).contMDiffAt (hopen_s.mem_nhds ht)).mdifferentiableAt (by simp)
  have hfirst0 : HasDerivAt (fun t ↦ f (γ t)) (mvfderiv I f p v) 0 := by
    have h := hasDerivAt_comp_curve (g := f) (γ := γ) (t := 0)
      (by rw [hγ0]; exact hf.mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity (hγ_mdiff 0 h0s))
    have hval : mvfderiv I f (γ 0) (curveVelocity I γ 0) = mvfderiv I f p v := by
      have hdep : ∀ (q : M) (hq : q = p) (u : TangentSpace I q),
          HEq u v → mvfderiv I f q u = mvfderiv I f p v := by
        rintro q rfl u h; cases eq_of_heq h; rfl
      exact hdep (γ 0) hγ0 (curveVelocity I γ 0) (by rw [hvel0]; exact HEq.rfl)
    simpa only [Function.comp_def, hval] using h
  refine ⟨hfirst0, ?_⟩
  let Xv := normalCoordinateField I M p U v
  have hf_ev : {q : M | ContMDiffAt I 𝓘(ℝ) 2 f q} ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    exact (TauCeti.isOpen_setOfPred_contMDiffAt (I := I) (I' := 𝓘(ℝ)) (n := 2) (f := f)
      (by simp)).mem_nhds hf
  have hderiv_ev : deriv (fun t ↦ f (γ t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ mvfderiv I f (γ t) (Xv (γ t)) := by
    filter_upwards [hopen_s.mem_nhds h0s, (hγ_mdiff 0 h0s).continuousAt.preimage_mem_nhds hf_ev]
      with t ht hft
    have hd := hasDerivAt_comp_curve (g := f) (γ := γ) (t := t)
      (hft.mdifferentiableAt two_ne_zero) (hasMFDerivAt_curveVelocity (hγ_mdiff t ht))
    simpa only [Function.comp_def, hvel t ht] using hd.deriv
  have hXv_c1 : ContMDiffAt I I.tangent 1 (T% Xv) p :=
    ((hU.contMDiffOn_normalCoordinateField v).contMDiffAt hU.image_mem_nhds).of_le (by simp)
  have hXv_md : MDiffAt (T% Xv) p := hXv_c1.mdifferentiableAt one_ne_zero
  have hgrad_c1 : ContMDiffAt I I.tangent 1 (T% (mgradient I f)) p := by
    let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    exact contMDiffAt_mgradient (I := I) (f := f) (x := p) (n := 1)
      (by simpa only [one_add_one_eq_two] using hf)
  have hfun_md : MDiffAt (fun q ↦ mvfderiv I f q (Xv q)) p := by
    have heq : (fun q ↦ mvfderiv I f q (Xv q)) = fun q ↦ ⟪mgradient I f q, Xv q⟫_ℝ :=
      funext fun q ↦ (inner_mgradient (I := I) (f := f) (x := q) (Xv q)).symm
    rw [heq]
    exact MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun q : M ↦ TangentSpace I q)
      (hgrad_c1.mdifferentiableAt one_ne_zero) hXv_md
  have hsec := hasDerivAt_comp_curve (g := fun q ↦ mvfderiv I f q (Xv q)) (γ := γ) (t := 0)
    (by rw [hγ0]; exact hfun_md) (hasMFDerivAt_curveVelocity (hγ_mdiff 0 h0s))
  change deriv (deriv fun t ↦ f (γ t)) 0 = _
  rw [hderiv_ev.deriv_eq]
  have hsec_eq : deriv (fun t ↦ mvfderiv I f (γ t) (Xv (γ t))) 0 =
      mvfderiv I (fun q ↦ mvfderiv I f q (Xv q)) p v := by
    have hval : mvfderiv I (fun q ↦ mvfderiv I f q (Xv q)) (γ 0) (curveVelocity I γ 0) =
        mvfderiv I (fun q ↦ mvfderiv I f q (Xv q)) p v := by
      have hdep : ∀ (q : M) (hq : q = p) (u : TangentSpace I q),
          HEq u v → mvfderiv I (fun z ↦ mvfderiv I f z (Xv z)) q u =
            mvfderiv I (fun z ↦ mvfderiv I f z (Xv z)) p v := by
        rintro q rfl u h; cases eq_of_heq h; rfl
      exact hdep (γ 0) hγ0 (curveVelocity I γ 0) (by rw [hvel0]; exact HEq.rfl)
    simpa only [Function.comp_def, hval] using hsec.deriv
  rw [hsec_eq]
  have hhess := hessian_apply_eq_mvfderiv_sub p hf Xv Xv hXv_md
  have hXv_p : Xv p = v := hU.normalCoordinateField_self v
  have hDXv_p : leviCivitaConnection I M Xv p v = 0 := by
    simpa [Xv] using congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p ↦ L v)
      (hU.leviCivitaConnection_normalCoordinateField_self v)
  rw [hXv_p, hDXv_p, map_zero, sub_zero] at hhess
  exact hhess.symm

private theorem bilinear_sum_self_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ι → ℝ) (e : ι → V) :
    B (∑ i : ι, c i • e i) (∑ j : ι, c j • e j) =
      ∑ i : ι, ∑ j : ι, c i * c j * B (e i) (e j) := by
  rw [map_sum B, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul B, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]

private theorem bilinear_sum_left_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (B : V →L[ℝ] V →L[ℝ] ℝ) (d c : ι → ℝ) (e f : ι → V) :
    B (∑ i : ι, (d i • e i + c i • f i)) (∑ j : ι, c j • e j) =
      ∑ i : ι, ∑ j : ι, (d i * c j * B (e i) (e j) + c i * c j * B (f i) (e j)) := by
  rw [map_sum B, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add B, add_apply, map_smul B, map_smul B, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_sum (B (e i)), map_sum (B (f i)),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private theorem bilinear_sum_right_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] (B : V →L[ℝ] V →L[ℝ] ℝ) (d c : ι → ℝ) (e f : ι → V) :
    B (∑ i : ι, c i • e i) (∑ j : ι, (d j • e j + c j • f j)) =
      ∑ i : ι, ∑ j : ι, (c i * d j * B (e i) (e j) + c i * c j * B (e i) (f j)) := by
  rw [map_sum B, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul B, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private theorem hasDerivAt_and_deriv_deriv_bilinTensor_parallel
    {p : M} {U : Set (TangentSpace I p)} (hU : IsNormalDomain I M p U)
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (b₀ : OrthonormalBasis ι ℝ (TangentSpace I p))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hA : CMDiff ∞ (bilinTensorSection I M A)) (v w : TangentSpace I p) {ε : ℝ} (hε : 0 < ε)
    (hseg : ∀ t ∈ Icc (-ε) ε, t • v ∈ U) :
    let γ := fun t : ℝ ↦ riemannianExp I M p (t • v)
    let W := fun t : ℝ ↦ hU.radialParallelLinearMap b₀ v (by linarith : -ε ≤ ε) hseg t w
    HasDerivAt (fun t ↦ A (γ t) (W t) (W t)) (bilinTensorConn I M A p v w w) 0 ∧
      deriv (deriv fun t ↦ A (γ t) (W t) (W t)) 0 =
        (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) A p v v w w := by
  intro γ W
  have hneg_lt : -ε < ε := by linarith
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hγ_md : ∀ t ∈ Ioo (-ε) ε, MDiffAt γ t := fun t ht ↦
    ((contMDiffAt_riemannianExp (hU.subset_expDomain (hseg t (Ioo_subset_Icc_self ht)))).comp t
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hW_par : ∀ t ∈ Ioo (-ε) ε, alongCurve (leviCivitaConnection I M) γ W t = 0 := fun t ht ↦ by
    rw [show W = fun s ↦ b₀.normalFrameExpansion (U := U) (γ s)
      (hU.radialParallelCoefficients b₀ v hneg_lt.le hseg s w) from
      funext fun s ↦ hU.radialParallelLinearMap_apply b₀ v hneg_lt.le hseg s w]
    exact hU.alongCurve_radialParallel_eq_zero b₀ v hneg_lt.le hseg w (Ioo_subset_Icc_self ht)
  have hdiff_along : ∀ {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ},
      CMDiff ∞ (bilinTensorSection I M B) → ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s ↦ B (γ s) (W s) (W s))
          (bilinTensorConn I M B (γ t) (curveVelocity I γ t) (W t) (W t)) t := by
    intro B hB t ht
    have hq : γ t ∈ riemannianExp I M p '' U := mem_image_of_mem _ (hseg t (Ioo_subset_Icc_self ht))
    let E_k : ι → Π q : M, TangentSpace I q := fun k ↦ normalOrthonormalFrame I M p U b₀ k
    let c_k : ι → ℝ → ℝ := fun k s ↦
      ⟪b₀ k, hU.radialParallelCoefficients b₀ v hneg_lt.le hseg s w⟫_ℝ
    have hW_exp : ∀ s, W s = ∑ k : ι, c_k k s • E_k k (γ s) := fun s ↦ by
      change hU.radialParallelLinearMap b₀ v hneg_lt.le hseg s w = _
      rw [hU.radialParallelLinearMap_apply, OrthonormalBasis.normalFrameExpansion_apply]
    have hE_md : ∀ k, MDiffAt (T% (E_k k)) (γ t) := fun k ↦
      ((hU.contMDiffOn_normalOrthonormalFrame b₀ k).contMDiffAt
        (hU.isOpen_image.mem_nhds hq)).mdifferentiableAt (by simp)
    have hE_coord : ∀ k, DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) γ (fun s ↦ E_k k (γ s)) (γ t)) t := fun k ↦
      differentiableAt_sectionCoord γ _ ((hE_md k).comp t (hγ_md t ht))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hc_diff : ∀ k, DifferentiableAt ℝ (c_k k) t := fun k ↦
      (innerSL ℝ (b₀ k)).differentiableAt.comp t
        (hU.hasDerivAt_radialParallelCoefficients_apply b₀ v hneg_lt.le hseg w
          (Ioo_subset_Icc_self ht)).differentiableAt
    have hBij : ∀ i j : ι, HasDerivAt (fun s ↦ B (γ s) (E_k i (γ s)) (E_k j (γ s)))
        (bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t)) +
          B (γ t) (leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)) (E_k j (γ t)) +
          B (γ t) (E_k i (γ t))
            (leviCivitaConnection I M (E_k j) (γ t) (curveVelocity I γ t))) t := fun i j ↦ by
      have hmd_fn : MDiffAt (fun q ↦ B q (E_k i q) (E_k j q)) (γ t) :=
        ((mdifferentiableAt_totalSpace I _).mp
          (((hB (γ t)).mdifferentiableAt (by simp)).clm_bundle_apply₂
            (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hE_md i) (hE_md j))).2
      have hch := hasDerivAt_comp_curve hmd_fn (hasMFDerivAt_curveVelocity (hγ_md t ht))
      have happ := bilinTensorConn_apply I M ((hB (γ t)).mdifferentiableAt (by simp))
        (hE_md i) (hE_md j) (curveVelocity I γ t)
      have heq : mvfderiv I (fun q ↦ B q (E_k i q) (E_k j q)) (γ t) (curveVelocity I γ t) =
          bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t)) +
            B (γ t) (leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)) (E_k j (γ t)) +
            B (γ t) (E_k i (γ t))
              (leviCivitaConnection I M (E_k j) (γ t) (curveVelocity I γ t)) := by linarith
      simpa only [Function.comp_def, heq] using hch
    have hsum_deriv : HasDerivAt (fun s ↦ B (γ s) (W s) (W s))
        (∑ i : ι, ∑ j : ι,
          ((deriv (c_k i) t * c_k j t + c_k i t * deriv (c_k j) t) *
              B (γ t) (E_k i (γ t)) (E_k j (γ t)) +
            c_k i t * c_k j t *
              (bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t)) +
                B (γ t) (leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t))
                  (E_k j (γ t)) +
                B (γ t) (E_k i (γ t))
                  (leviCivitaConnection I M (E_k j) (γ t) (curveVelocity I γ t))))) t := by
      rw [show (fun s ↦ B (γ s) (W s) (W s)) = fun s ↦
        ∑ i : ι, ∑ j : ι, c_k i s * c_k j s * B (γ s) (E_k i (γ s)) (E_k j (γ s)) from
        funext fun s ↦ by rw [hW_exp s, bilinear_sum_self_eq]]
      exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hc_diff i).hasDerivAt.mul (hc_diff j).hasDerivAt).mul (hBij i j)
    have hDW : ∑ i : ι, (deriv (c_k i) t • E_k i (γ t) +
        c_k i t • leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)) = 0 := by
      have h1 := hW_par t ht
      have htc : ∀ i : ι, DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun s ↦ c_k i s • E_k i (γ s)) (γ t)) t := fun i ↦ by
        rw [sectionCoord_fun_smul]; exact (hc_diff i).smul (hE_coord i)
      rw [funext hW_exp, alongCurve_sum _ _ Finset.univ _ (fun i _ ↦ htc i)] at h1; rw [← h1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [alongCurve_smul _ _ _ _ (hc_diff i) (hE_coord i),
          alongCurve_pullback _ γ _ (hasMFDerivAt_curveVelocity (hγ_md t ht)) (hE_md i)]
    have h1' : ∑ i : ι, ∑ j : ι, (deriv (c_k i) t * c_k j t * B (γ t) (E_k i (γ t)) (E_k j (γ t)) +
        c_k i t * c_k j t * B (γ t) (leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t))
          (E_k j (γ t))) = 0 := by
      rw [← bilinear_sum_left_eq (B (γ t)) (fun i ↦ deriv (c_k i) t) (fun i ↦ c_k i t)
        (fun i ↦ E_k i (γ t))
        (fun i ↦ leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)),
        hDW, map_zero, zero_apply]
    have h2' : ∑ i : ι, ∑ j : ι, (c_k i t * deriv (c_k j) t * B (γ t) (E_k i (γ t)) (E_k j (γ t)) +
        c_k i t * c_k j t * B (γ t) (E_k i (γ t))
          (leviCivitaConnection I M (E_k j) (γ t) (curveVelocity I γ t))) = 0 := by
      rw [← bilinear_sum_right_eq (B (γ t)) (fun i ↦ deriv (c_k i) t) (fun i ↦ c_k i t)
        (fun i ↦ E_k i (γ t))
        (fun i ↦ leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)), hDW, map_zero]
    have h3 : bilinTensorConn I M B (γ t) (curveVelocity I γ t) (W t) (W t) = ∑ i : ι, ∑ j : ι,
        c_k i t * c_k j t *
          bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t)) := by
      rw [hW_exp t, bilinear_sum_self_eq]
    have hcomb : (∑ i : ι, ∑ j : ι,
        ((deriv (c_k i) t * c_k j t + c_k i t * deriv (c_k j) t) *
            B (γ t) (E_k i (γ t)) (E_k j (γ t)) +
          c_k i t * c_k j t *
            (bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t)) +
              B (γ t) (leviCivitaConnection I M (E_k i) (γ t) (curveVelocity I γ t)) (E_k j (γ t)) +
              B (γ t) (E_k i (γ t))
                (leviCivitaConnection I M (E_k j) (γ t) (curveVelocity I γ t))))) =
        bilinTensorConn I M B (γ t) (curveVelocity I γ t) (W t) (W t) := by
      rw [h3, ← add_zero (∑ i : ι, ∑ j : ι, c_k i t * c_k j t *
        bilinTensorConn I M B (γ t) (curveVelocity I γ t) (E_k i (γ t)) (E_k j (γ t))),
        ← h2', ← add_zero (_ + _), ← h1']
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hcomb] at hsum_deriv
  have hγ0 : γ 0 = p := by simp [γ]
  have hvel0 : curveVelocity I γ 0 = v := curveVelocity_riemannianExp_smul_zero p v
  have hW0 : W 0 = w := hU.radialParallelLinearMap_apply_zero b₀ v hneg_lt.le hseg w
  have hdep_eval : ∀ (C : Π q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ),
      bilinTensorConn I M C (γ 0) (curveVelocity I γ 0) (W 0) (W 0) =
        bilinTensorConn I M C p v w w := fun C ↦ by
    have hdep : ∀ (q : M) (hq : q = p) (u a b : TangentSpace I q),
        HEq u v → HEq a w → HEq b w →
        bilinTensorConn I M C q u a b = bilinTensorConn I M C p v w w := by
      rintro q rfl u a b hu ha hb; cases eq_of_heq hu; cases eq_of_heq ha; cases eq_of_heq hb; rfl
    exact hdep (γ 0) hγ0 (curveVelocity I γ 0) (W 0) (W 0)
      (by rw [hvel0]; exact HEq.rfl) (by rw [hW0]; exact HEq.rfl) (by rw [hW0]; exact HEq.rfl)
  have hfirst0 : HasDerivAt (fun t ↦ A (γ t) (W t) (W t)) (bilinTensorConn I M A p v w w) 0 := by
    have h := hdiff_along hA 0 h0_mem; rwa [hdep_eval A] at h
  refine ⟨hfirst0, ?_⟩
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp
    hU.image_mem_nhds
  let Y : Π q : M, TangentSpace I q := (ρ : M → ℝ) • normalCoordinateField I M p U v
  have hY : CMDiff ∞ (T% Y) :=
    (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport hU.isOpen_image hρ
      (hU.contMDiffOn_normalCoordinateField v)
  have hY_ev : Y =ᶠ[𝓝 p] normalCoordinateField I M p U v := ρ.eventuallyEq_one.mono fun q hq ↦ by
    change ρ q • normalCoordinateField I M p U v q = _; rw [hq, Pi.one_apply, one_smul]
  have hY_p : Y p = v := by rw [hY_ev.eq_of_nhds, hU.normalCoordinateField_self v]
  have hDY_p : leviCivitaConnection I M Y p v = 0 := by
    have hXv_md : MDiffAt (T% (normalCoordinateField I M p U v)) p :=
      hU.mdifferentiableAt_normalCoordinateField v hU.self_mem_image
    have heq := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hY.mdifferentiableAt (by simp)) hXv_md Filter.univ_mem hY_ev
    rw [heq, hU.leviCivitaConnection_normalCoordinateField_self v, zero_apply]
  let B : Π q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ :=
    fun q ↦ bilinTensorConn I M A q (Y q)
  have hB : CMDiff ∞ (bilinTensorSection I M B) := (bilinTensorConn I M).contMDiff_apply hY hA
  have hY_nhds0 : {q : M | Y q = normalCoordinateField I M p U v q} ∈ 𝓝 (γ 0) := by rwa [hγ0]
  have hderiv_ev : deriv (fun s ↦ A (γ s) (W s) (W s)) =ᶠ[𝓝 0] fun s ↦ B (γ s) (W s) (W s) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem,
      (hγ_md 0 h0_mem).continuousAt.preimage_mem_nhds hY_nhds0] with s hs hYs
    rw [(hdiff_along hA s hs).deriv,
      hU.curveVelocity_riemannianExp_smul_eq_normalCoordinateField
        (hseg s (Ioo_subset_Icc_self hs)), ← hYs]
  rw [hderiv_ev.deriv_eq, (hdiff_along hB 0 h0_mem).deriv, hdep_eval B]
  have h2nd := congrArg (fun T : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ ↦ T w w)
    ((bilinTensorConn I M).secondCovariantDerivative_apply (leviCivitaConnection I M) hA p hY v)
  rw [hY_p, hDY_p] at h2nd
  simpa only [B, sub_apply, map_zero, zero_apply, sub_zero] using h2nd.symm

/-- **Bryan–Ivaki–Scheuer subtrace viscosity lemma.**
Let `A` be a smooth `(0, 2)`-tensor field on a smooth boundaryless Hausdorff Riemannian
manifold `M`, `p : M`, `ℓ ≤ finrank ℝ E`, and `b` an orthonormal basis of `T_p M` attaining
`subtrace (A p) ℓ = ∑_{i < ℓ} A p (b i) (b i)`. For any `C²` lower support function `ξ` of
`x ↦ subtrace (A x) ℓ` at `p`:
1. `mvfderiv I ξ p v = ∑_{i < ℓ} (∇ A)_p(v)(b i, b i)` for all `v : T_p M`, and
2. `laplaceBeltrami I ξ p ≤ ∑_{i < ℓ} (Δ A)_p(b i, b i)`. -/
theorem subtrace_viscosity_deriv_and_laplacian
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hA : CMDiff ∞ (bilinTensorSection I M A))
    (p : M) {ℓ : ℕ} (hℓ : ℓ ≤ Module.finrank ℝ E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    (hb : subtrace (A p) ℓ = ∑ i : Fin ℓ,
      A p (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩))
    {ξ : M → ℝ} (hξ : ContMDiffAt I 𝓘(ℝ) 2 ξ p)
    (hξ_eq : ξ p = subtrace (A p) ℓ)
    (hξ_le : ∀ᶠ x in 𝓝 p, ξ x ≤ subtrace (A x) ℓ) :
    (∀ v : TangentSpace I p,
      mvfderiv I ξ p v =
        ∑ i : Fin ℓ, bilinTensorConn I M A p v
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)) ∧
    laplaceBeltrami I ξ p ≤
      ∑ i : Fin ℓ, bilinTensorLaplacian I M A p
        (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) := by
  obtain ⟨R, hR, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) p
  have hdir : ∀ v : TangentSpace I p,
      mvfderiv I ξ p v =
        ∑ i : Fin ℓ, bilinTensorConn I M A p v
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) ∧
      hessian I ξ p v v ≤
        ∑ i : Fin ℓ, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) A p v v
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) := by
    intro v
    set ε : ℝ := R / (2 * (‖v‖ + 1))
    have hε : 0 < ε := by positivity
    have hseg : ∀ t ∈ Icc (-ε) ε,
        t • v ∈ Metric.ball (0 : TangentSpace I p) R := fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖v‖
          ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)
        _ < ε * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
        _ = R / 2 := by dsimp only [ε]; field_simp
        _ < R := half_lt_self hR
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • v)
    let W : Fin ℓ → ∀ t : ℝ, TangentSpace I (γ t) := fun i t ↦
      hU.radialParallelLinearMap b v (by linarith : -ε ≤ ε) hseg t
        (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)
    let g : ℝ → ℝ := fun t ↦ ξ (γ t) - ∑ i : Fin ℓ, A (γ t) (W i t) (W i t)
    have hξ_d := hasDerivAt_and_deriv_deriv_comp_riemannianExp_smul hU hξ v
    have hA_d : ∀ i : Fin ℓ,
        HasDerivAt (fun t ↦ A (γ t) (W i t) (W i t))
          (bilinTensorConn I M A p v
            (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)) 0 ∧
        deriv (deriv fun t ↦ A (γ t) (W i t) (W i t)) 0 =
          (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) A p v v
            (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
      fun i ↦ hasDerivAt_and_deriv_deriv_bilinTensor_parallel hU b hA v
        (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) hε hseg
    have hg_deriv : HasDerivAt g
        (mvfderiv I ξ p v - ∑ i : Fin ℓ, bilinTensorConn I M A p v
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)) 0 :=
      hξ_d.1.sub (HasDerivAt.fun_sum fun i _ ↦ (hA_d i).1)
    have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ t • v) := contDiff_id.smul contDiff_const
    have hγ_sm0 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0 :=
      (contMDiffAt_riemannianExp (by simp : ((0 : ℝ) • v) ∈ expDomain I M p)).comp 0
        hlin.contMDiff.contMDiffAt
    have hγ0 : γ 0 = p := by simp [γ]
    have hg_max : IsLocalMax g 0 := by
      have hg0 : g 0 = 0 := by
        have hsum0 : ∑ i : Fin ℓ, A (γ 0) (W i 0) (W i 0) =
            ∑ i : Fin ℓ, A p (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩)
              (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hW0 : W i 0 = b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩ :=
              hU.radialParallelLinearMap_apply_zero b v (by linarith) hseg _
            have hdep : ∀ (q : M) (hq : q = p) (u : TangentSpace I q),
                HEq u (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) →
                A q u u = A p (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
              by rintro q rfl u h; cases eq_of_heq h; rfl
            exact hdep (γ 0) hγ0 (W i 0) (by rw [hW0]; exact HEq.rfl)
        change ξ (γ 0) - ∑ i : Fin ℓ, A (γ 0) (W i 0) (W i 0) = 0
        rw [hsum0, hγ0, hξ_eq, hb, sub_self]
      have hle_nhds : {q : M | ξ q ≤ subtrace (A q) ℓ} ∈ 𝓝 (γ 0) := by rwa [hγ0]
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hε⟩ : (0 : ℝ) ∈ Ioo (-ε) ε),
        hγ_sm0.continuousAt.preimage_mem_nhds hle_nhds] with t ht hξt
      have htIcc : t ∈ Icc (-ε) ε := Ioo_subset_Icc_self ht
      have h0Icc : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
      have hW_orth : Orthonormal ℝ (fun i : Fin ℓ ↦ W i t) :=
        ⟨fun i ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
          rw [one_pow, ← real_inner_self_eq_norm_sq]
          simpa only [W, hU.radialParallelLinearMap_apply, real_inner_self_eq_norm_sq,
            b.orthonormal.1, one_pow] using hU.inner_radialParallel b v (by linarith) hseg h0Icc
              (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) htIcc,
         fun {i j} hij ↦ by
          simpa only [W, hU.radialParallelLinearMap_apply,
            b.orthonormal.2 (fin_castLE_ne hℓ hij)] using
            hU.inner_radialParallel b v (by linarith) hseg h0Icc
              (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨j.1, lt_of_lt_of_le j.2 hℓ⟩) htIcc⟩
      have hsub_le := subtrace_le_sum_orthonormal (A (γ t)) hW_orth
      change g t ≤ g 0; rw [hg0]
      change ξ (γ t) - ∑ i : Fin ℓ, A (γ t) (W i t) (W i t) ≤ 0
      linarith [show ξ (γ t) ≤ subtrace (A (γ t)) ℓ from hξt]
    have hfirst_eq : mvfderiv I ξ p v = ∑ i : Fin ℓ, bilinTensorConn I M A p v
        (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) := by
      have h0 : deriv g 0 = 0 := hg_max.deriv_eq_zero; rw [hg_deriv.deriv] at h0; linarith
    refine ⟨hfirst_eq, ?_⟩
    have hg_dd_nonpos : deriv (deriv g) 0 ≤ 0 :=
      TauCeti.deriv_deriv_nonpos_of_isLocalMax hg_deriv.continuousAt hg_max
    have hξ_c2_t : ContDiffAt ℝ 2 (fun t ↦ ξ (γ t)) 0 := by
      have hξ_γ0 : ContMDiffAt I 𝓘(ℝ) 2 ξ (γ 0) := by rwa [hγ0]
      exact contMDiffAt_iff_contDiffAt.mp (hξ_γ0.comp 0 (hγ_sm0.of_le (by simp)))
    have hA_c2_t : ∀ i : Fin ℓ, ContDiffAt ℝ 2 (fun t ↦ A (γ t) (W i t) (W i t)) 0 := fun i ↦ by
      have hWi_sm0 : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (W i t)) 0 :=
        hU.contMDiffAt_radialParallelLinearMap_apply b v (by linarith) hseg
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (by simp [hU.zero_mem])
      have hval := (contMDiffAt_totalSpace_iff.mp (((hA (γ 0)).comp 0 hγ_sm0).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hWi_sm0 hWi_sm0)).2
      exact (contMDiffAt_iff_contDiffAt.mp hval).of_le (by simp)
    have hderiv_g_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv (fun s ↦ ξ (γ s)) t -
        ∑ i : Fin ℓ, deriv (fun s ↦ A (γ s) (W i s) (W i s)) t := by
      have hξ_d_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s ↦ ξ (γ s)) t :=
        (hξ_c2_t.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
      have hA_d_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin ℓ,
          DifferentiableAt ℝ (fun s ↦ A (γ s) (W i s) (W i s)) t :=
        Filter.eventually_all.mpr fun i ↦
          ((hA_c2_t i).eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
      filter_upwards [hξ_d_ev, hA_d_ev] with t htξ htA
      rw [show g = (fun s ↦ ξ (γ s)) - fun s ↦ ∑ i : Fin ℓ, A (γ s) (W i s) (W i s) from rfl,
        deriv_sub htξ (DifferentiableAt.fun_sum fun i _ ↦ htA i),
        deriv_fun_sum fun i _ ↦ htA i]
    have hdd_g : deriv (deriv g) 0 = deriv (deriv fun s ↦ ξ (γ s)) 0 -
        ∑ i : Fin ℓ, deriv (deriv fun s ↦ A (γ s) (W i s) (W i s)) 0 := by
      rw [hderiv_g_ev.deriv_eq]
      have hξ_d2 : DifferentiableAt ℝ (deriv fun s ↦ ξ (γ s)) 0 :=
        (hξ_c2_t.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hA_d2 : ∀ i : Fin ℓ,
          DifferentiableAt ℝ (deriv fun s ↦ A (γ s) (W i s) (W i s)) 0 := fun i ↦
        ((hA_c2_t i).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [show (fun t ↦ deriv (fun s ↦ ξ (γ s)) t -
          ∑ i : Fin ℓ, deriv (fun s ↦ A (γ s) (W i s) (W i s)) t) =
          (deriv fun s ↦ ξ (γ s)) - fun t ↦ ∑ i : Fin ℓ, deriv (fun s ↦ A (γ s) (W i s) (W i s)) t
          from rfl,
        deriv_sub hξ_d2 (DifferentiableAt.fun_sum fun i _ ↦ hA_d2 i),
        deriv_fun_sum fun i _ ↦ hA_d2 i]
    rw [hdd_g, hξ_d.2] at hg_dd_nonpos
    linarith [show ∑ i : Fin ℓ, deriv (deriv fun s ↦ A (γ s) (W i s) (W i s)) 0 =
      ∑ i : Fin ℓ, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) A p v v
        (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) from
      Finset.sum_congr rfl fun i _ ↦ (hA_d i).2]
  refine ⟨fun v ↦ (hdir v).1, ?_⟩
  rw [laplaceBeltrami_eq_sum_hessian I ξ p b]
  calc ∑ j : Fin (Module.finrank ℝ E), hessian I ξ p (b j) (b j)
      ≤ ∑ j : Fin (Module.finrank ℝ E), ∑ i : Fin ℓ,
          (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) A p (b j) (b j)
            (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
        Finset.sum_le_sum fun j _ ↦ (hdir (b j)).2
    _ = ∑ i : Fin ℓ, ∑ j : Fin (Module.finrank ℝ E),
          (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) A p (b j) (b j)
            (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) := Finset.sum_comm
    _ = ∑ i : Fin ℓ, bilinTensorLaplacian I M A p
          (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) (b ⟨i.1, lt_of_lt_of_le i.2 hℓ⟩) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [bilinTensorLaplacian_eq_sum I M A p b]; simp

end SubtraceViscosityLemma

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: the constant zero function on `ℝ` is a drift viscosity supersolution
for `X = 0` and `c = 1`. -/
theorem isDriftViscositySupersolution_zero_real :
    IsDriftViscositySupersolution 𝓘(ℝ) (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨continuous_const, fun p ξ hξ hξp hξle ↦ ?_⟩
  have hmax : IsLocalMax ξ p := by filter_upwards [hξle] with x hx; rwa [hξp]
  simpa only [Pi.zero_apply, inner_zero_left, add_zero, mul_zero] using
    laplaceBeltrami_nonpos_of_isLocalMax hξ hmax

/-- Sharpness witness: on `ℝ`, `u(x) = x ^ 2` is NOT a viscosity supersolution of `Δ u ≤ u`
(because at `p = 0`, `Δ(x²) = 2 > 0 = 1 * 0²`). -/
theorem not_isDriftViscositySupersolution_sq_real :
    ¬ IsDriftViscositySupersolution 𝓘(ℝ) (0 : Π _ : ℝ, TangentSpace 𝓘(ℝ) _)
      (fun _ : ℝ ↦ (1 : ℝ)) (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have hξ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun x : ℝ ↦ x ^ 2) 0 :=
    (contDiff_id.pow 2).contMDiff.contMDiffAt
  have hv := h.2 0 (fun x : ℝ ↦ x ^ 2) hξ rfl (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  simp only [Pi.zero_apply, inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hv
  rw [show (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ ^ 2 from
    funext fun x ↦ by rw [Real.norm_eq_abs, sq_abs],
    laplaceBeltrami_norm_sq, Module.finrank_self] at hv
  norm_num at hv

/-- Explicit `subtrace` computation on `EuclideanSpace ℝ (Fin 2)`: the diagonal symmetric
bilinear form `diag(2, 5)` has `subtrace A 1 = 2` and `subtrace A 2 = 7`. -/
theorem subtrace_diag_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (2 : ℝ) • (innerSL ℝ e₀).smulRight (innerSL ℝ e₀) +
      (5 : ℝ) • (innerSL ℝ e₁).smulRight (innerSL ℝ e₁)
    subtrace A 1 = 2 ∧ subtrace A 2 = 7 := by
  intro e₀ e₁ A
  have hA_self : ∀ u : EuclideanSpace ℝ (Fin 2), A u u = 2 * u 0 ^ 2 + 5 * u 1 ^ 2 := fun u ↦ by
    simp only [A, e₀, e₁, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul, smul_eq_mul]; ring
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have he_orth : Orthonormal ℝ (![e₀, e₁] : Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun i ↦ by fin_cases i <;> simp [e₀, e₁],
     fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [e₀, e₁,
       EuclideanSpace.inner_single_left]⟩
  constructor
  · apply le_antisymm
    · have hle := subtrace_le_sum_orthonormal A
        (e := fun _ : Fin 1 ↦ e₀) ⟨fun _ ↦ by simp [e₀],
          fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
      rw [Fin.sum_univ_one, hA_self] at hle; simpa [e₀] using hle
    · refine le_csInf (nonempty_subtrace_set A (by simp)) ?_
      rintro s ⟨f, hf, rfl⟩; rw [Fin.sum_univ_one, hA_self]
      have hsq : f 0 0 ^ 2 + f 0 1 ^ 2 = 1 := by rw [hnorm_sq, hf.1 0, one_pow]
      nlinarith [sq_nonneg (f 0 1)]
  · apply le_antisymm
    · have hle := subtrace_le_sum_orthonormal A he_orth
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hA_self, hA_self] at hle
      have hval : 2 * e₀ 0 ^ 2 + 5 * e₀ 1 ^ 2 + (2 * e₁ 0 ^ 2 + 5 * e₁ 1 ^ 2) = 7 := by
        simp [e₀, e₁]; norm_num
      linarith
    · refine le_csInf (nonempty_subtrace_set A (by simp)) ?_
      rintro s ⟨f, hf, rfl⟩
      let hbasis : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        OrthonormalBasis.mk hf
          (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
      have h0 : f 0 0 ^ 2 + f 1 0 ^ 2 = 1 := by
        have h := hbasis.sum_sq_norm_inner_right e₀; rw [Fin.sum_univ_two] at h
        simpa [hbasis, OrthonormalBasis.coe_mk, e₀, EuclideanSpace.inner_single_right,
          Real.norm_eq_abs, sq_abs] using h
      have h1 : f 0 1 ^ 2 + f 1 1 ^ 2 = 1 := by
        have h := hbasis.sum_sq_norm_inner_right e₁; rw [Fin.sum_univ_two] at h
        simpa [hbasis, OrthonormalBasis.coe_mk, e₁, EuclideanSpace.inner_single_right,
          Real.norm_eq_abs, sq_abs] using h
      rw [Fin.sum_univ_two, hA_self, hA_self]; linarith

end Witnesses

end TauCeti.Manifold
