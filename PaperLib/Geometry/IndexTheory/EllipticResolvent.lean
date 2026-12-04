/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticRegularity
public import PaperLib.Geometry.IndexTheory.McKeanSinger
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Resolvent, Smooth Eigenbasis, Hilbert–Schmidt Bounds, and McKean–Singer Trace Identity

This file develops the spectral theory of the positive elliptic Laplacian `Δ₁ = D^* D` for a
positive-order elliptic differential operator `D` on a closed smooth manifold:

1. **Shifted Laplacian `laplacianPosAdd`**: `Δ₁ + λ · id` is formally self-adjoint, elliptic of
   order `2d`, and strictly coercive on `H^{2d}(M; V)` for every `λ > 0`.
2. **Resolvent `laplacianResolvent`**: `(Δ₁ + λ)⁻¹ : L²(M; V) →L[ℂ] L²(M; V)` is compact,
   symmetric, injective, bounded by `λ⁻¹`, and lifts `H^k` to `H^{k + 2d}` for every `k : ℕ`.
3. **Smooth orthonormal eigenbasis and Hilbert–Schmidt powers**: spectral diagonalization of
   `(Δ₁ + 1)⁻¹` yields a Hilbert basis `(b_k)` of `L²(M; V)` represented by smooth sections
   `e_k ∈ Cₛ^∞(M; V_ℂ)` with real eigenvalues `ν_k ≥ 0`. Sobolev embedding gives
   `∑' k, (ν_k + λ)^{-2(n + 1)} < ∞` and `hilbertSchmidtEnergy (R(λ)^{n+1}) b < ⊤`.
4. **Hilbert–Schmidt trace product bound and McKean–Singer resolvent trace identity**: for
   `N = 2(n + 1)` and every `λ > 0`,
   `(index D_ℂ : ℂ) = λ^N (Tr((Δ₁ + λ)^{-N}) - Tr((Δ₂ + λ)^{-N}))`.

## Main declarations

- `TauCeti.laplacianPosAdd`, `TauCeti.laplacianResolvent`, `TauCeti.laplacianResolventLift`,
  `TauCeti.laplacianResolventPowLift`: shifted elliptic Laplacian, compact symmetric resolvent,
  and Sobolev lifting powers.
- `TauCeti.isCompactOperator_laplacianResolvent`, `TauCeti.isSymmetric_laplacianResolvent`,
  `TauCeti.ker_laplacianResolvent_eq_bot`, `TauCeti.norm_laplacianResolvent_apply_le`.
- Smooth eigenbasis, Hilbert–Schmidt bounds, and the McKean–Singer resolvent trace identity.
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Topology Real
open scoped Manifold ContDiff ENNReal InnerProductSpace SchwartzMap BesselPotentialSpace

namespace TauCeti
open PaperLib

/-! ### Hilbert–Schmidt trace product bound -/

section HilbertSchmidtTrace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem summable_norm_sq_of_hilbertSchmidtEnergy_lt_top (T : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (hT : T.hilbertSchmidtEnergy b < ⊤) :
    Summable (fun k : ι ↦ ‖T (b k)‖ ^ 2) := by
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := (T.hilbertSchmidtEnergy b).toReal)
    fun s ↦ ?_
  have hle : ∑ k ∈ s, ENNReal.ofReal (‖T (b k)‖ ^ 2) ≤ T.hilbertSchmidtEnergy b := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine (sum_le_tsum s).trans (le_of_eq ?_)
    refine tsum_congr fun k ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hT.ne).1 hle

private theorem tsum_norm_sq_eq_sq_hilbertSchmidtNorm (T : H →L[ℂ] H)
    (b : HilbertBasis ι ℂ H) (hT : T.hilbertSchmidtEnergy b < ⊤) :
    ∑' k : ι, ‖T (b k)‖ ^ 2 = T.hilbertSchmidtNorm ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hsum := summable_norm_sq_of_hilbertSchmidtEnergy_lt_top T b hT
  have hof : ENNReal.ofReal (∑' k : ι, ‖T (b k)‖ ^ 2) = ∑' k : ι, ‖T (b k)‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
    refine tsum_congr fun k ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]

/-- For two Hilbert–Schmidt operators `S` and `T`, the diagonal series `⟪b k, (S ∘L T) (b k)⟫` is
summable. -/
theorem summable_inner_comp_of_hilbertSchmidt (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hS : S.hilbertSchmidtEnergy b < ⊤) (hT : T.hilbertSchmidtEnergy b < ⊤) :
    Summable (fun k : ι ↦ inner ℂ (b k) ((S.comp T) (b k))) := by
  have hSadj : (ContinuousLinearMap.adjoint S).hilbertSchmidtEnergy b < ⊤ := by
    rwa [ContinuousLinearMap.hilbertSchmidtEnergy_adjoint S b b]
  have hs1 := summable_norm_sq_of_hilbertSchmidtEnergy_lt_top
    (ContinuousLinearMap.adjoint S) b hSadj
  have hs2 := summable_norm_sq_of_hilbertSchmidtEnergy_lt_top T b hT
  refine Summable.of_norm ?_
  refine ((hs1.add hs2).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  change ‖inner ℂ (b k) (S (T (b k)))‖ ≤
    (1 / 2) * (‖(ContinuousLinearMap.adjoint S) (b k)‖ ^ 2 + ‖T (b k)‖ ^ 2)
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) ((ContinuousLinearMap.adjoint S) (b k)) (T (b k))
  have ham : ‖(ContinuousLinearMap.adjoint S) (b k)‖ * ‖T (b k)‖ ≤
      (1 / 2) * (‖(ContinuousLinearMap.adjoint S) (b k)‖ ^ 2 + ‖T (b k)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖(ContinuousLinearMap.adjoint S) (b k)‖ - ‖T (b k)‖)]
  exact hcs.trans ham

/-- Cauchy–Schwarz trace bound for a product of two Hilbert–Schmidt operators:
`‖∑' k, ⟪b k, (S ∘L T) (b k)⟫‖ ≤ ‖S‖_HS * ‖T‖_HS`. -/
theorem norm_tsum_inner_comp_le_hilbertSchmidtNorm_mul (S T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (hS : S.hilbertSchmidtEnergy b < ⊤) (hT : T.hilbertSchmidtEnergy b < ⊤) :
    ‖∑' k : ι, inner ℂ (b k) ((S.comp T) (b k))‖ ≤
      S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
  have hSadj : (ContinuousLinearMap.adjoint S).hilbertSchmidtEnergy b < ⊤ := by
    rwa [ContinuousLinearMap.hilbertSchmidtEnergy_adjoint S b b]
  have hs1 := summable_norm_sq_of_hilbertSchmidtEnergy_lt_top
    (ContinuousLinearMap.adjoint S) b hSadj
  have hs2 := summable_norm_sq_of_hilbertSchmidtEnergy_lt_top T b hT
  have hsum : Summable (fun k : ι ↦ inner ℂ (b k) ((S.comp T) (b k))) :=
    summable_inner_comp_of_hilbertSchmidt S T b hS hT
  have hnorm_sum : Summable (fun k : ι ↦ ‖inner ℂ (b k) ((S.comp T) (b k))‖) := hsum.norm
  have h1 : ‖∑' k : ι, inner ℂ (b k) ((S.comp T) (b k))‖ ≤
      ∑' k : ι, ‖inner ℂ (b k) ((S.comp T) (b k))‖ := norm_tsum_le_tsum_norm hnorm_sum
  have h2 : ∑' k : ι, ‖inner ℂ (b k) ((S.comp T) (b k))‖ ≤
      S.hilbertSchmidtNorm * T.hilbertSchmidtNorm := by
    have hM_nn : 0 ≤ S.hilbertSchmidtNorm * T.hilbertSchmidtNorm :=
      mul_nonneg S.hilbertSchmidtNorm_nonneg T.hilbertSchmidtNorm_nonneg
    refine hnorm_sum.tsum_le_of_sum_le fun F ↦ ?_
    have hsum_le : ∑ k ∈ F, ‖inner ℂ (b k) ((S.comp T) (b k))‖ ≤
        ∑ k ∈ F, ‖(ContinuousLinearMap.adjoint S) (b k)‖ * ‖T (b k)‖ :=
      Finset.sum_le_sum fun k _ ↦ by
        change ‖inner ℂ (b k) (S (T (b k)))‖ ≤ _
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact norm_inner_le_norm (𝕜 := ℂ) _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun k ↦ ‖(ContinuousLinearMap.adjoint S) (b k)‖) (fun k ↦ ‖T (b k)‖)
    have hle1 : ∑ k ∈ F, ‖(ContinuousLinearMap.adjoint S) (b k)‖ ^ 2 ≤
        S.hilbertSchmidtNorm ^ 2 := by
      have hts := hs1.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
      rwa [tsum_norm_sq_eq_sq_hilbertSchmidtNorm _ b hSadj,
        ContinuousLinearMap.hilbertSchmidtNorm_adjoint] at hts
    have hle2 : ∑ k ∈ F, ‖T (b k)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
      have hts := hs2.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
      rwa [tsum_norm_sq_eq_sq_hilbertSchmidtNorm _ b hT] at hts
    have hsq : (∑ k ∈ F, ‖inner ℂ (b k) ((S.comp T) (b k))‖) ^ 2 ≤
        (S.hilbertSchmidtNorm * T.hilbertSchmidtNorm) ^ 2 := by
      calc (∑ k ∈ F, ‖inner ℂ (b k) ((S.comp T) (b k))‖) ^ 2
          ≤ (∑ k ∈ F, ‖(ContinuousLinearMap.adjoint S) (b k)‖ * ‖T (b k)‖) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le 2
        _ ≤ (∑ k ∈ F, ‖(ContinuousLinearMap.adjoint S) (b k)‖ ^ 2) *
              (∑ k ∈ F, ‖T (b k)‖ ^ 2) := hcs
        _ ≤ S.hilbertSchmidtNorm ^ 2 * T.hilbertSchmidtNorm ^ 2 :=
            mul_le_mul hle1 hle2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (S.hilbertSchmidtNorm * T.hilbertSchmidtNorm) ^ 2 := (mul_pow _ _ 2).symm
    nlinarith [Finset.sum_nonneg (s := F) fun k (_ : k ∈ F) ↦
      norm_nonneg (inner ℂ (b k) ((S.comp T) (b k)))]
  exact h1.trans h2

end HilbertSchmidtTrace

/-! ### Shifted positive elliptic Laplacian and its resolvent -/

section ResolventSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {n rV rW : ℕ} {A : BallAtlas I M n}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- The identity map on smooth sections is a differential operator of every order `m : ℕ`. -/
theorem id_mem_differentialOperators (m : ℕ) :
    (LinearMap.id : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ m := by
  refine differentialOperators_mono (Nat.zero_le m) ?_
  rw [mem_differentialOperators_zero_iff_smulCommutator]
  intro g
  ext s x
  simp [smulCommutator_apply_apply]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M] in
/-- Shifted positive Laplacian `Δ₁ + λ · id` of order `2d` on `Cₛ^∞(V)`. -/
def laplacianPosAdd (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (lam : ℝ) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d) :=
  ⟨(laplacianPos FrmV FrmW D).1 + lam • LinearMap.id,
    Submodule.add_mem _ (laplacianPos FrmV FrmW D).2
      (Submodule.smul_mem _ lam (id_mem_differentialOperators (d + d)))⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M] in
@[simp] theorem laplacianPosAdd_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (s : Cₛ^∞⟮I; F, V⟯) :
    (laplacianPosAdd FrmV FrmW D lam).1 s = (laplacianPos FrmV FrmW D).1 s + lam • s := by
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BoundarylessManifold I M] in
/-- Action of the complexified shifted Laplacian `Δ₁ + λ · id` on a complexified smooth section. -/
theorem complexifyLinearMap_laplacianPosAdd_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (s : ComplexSection I F V) :
    complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1 s =
      complexifyLinearMap (laplacianPos FrmV FrmW D).1 s + (lam : ℂ) • s := by
  apply Complexification.ext
  · rw [complexifyLinearMap_re, laplacianPosAdd_apply, Complexification.add_re,
      complexifyLinearMap_re, Complexification.smul_re]
    simp
  · rw [complexifyLinearMap_im, laplacianPosAdd_apply, Complexification.add_im,
      complexifyLinearMap_im, Complexification.smul_im]
    simp

/-- Adding a zero-order scalar multiple does not change the principal symbol of `Δ₁` for `1 ≤ d`,
so `Δ₁ + λ · id` is elliptic. -/
theorem isElliptic_laplacianPosAdd (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (lam : ℝ) :
    IsEllipticDifferentialOperator (laplacianPosAdd FrmV FrmW D lam) := by
  rw [isEllipticDifferentialOperator_iff]
  intro x hx ξ hξ
  have hsym : bundlePrincipalSymbol I F V F V (laplacianPosAdd FrmV FrmW D lam) x hx ξ =
      bundlePrincipalSymbol I F V F V (laplacianPos FrmV FrmW D) x hx ξ := by
    obtain ⟨f₀, hf₀⟩ := (smoothVanishingIdeal I x).toCotangent_surjective
      ((smoothCotangentEquiv hx).symm ξ)
    have hmvf : mvfderiv I f₀.1 x = ξ := by
      have h1 := congrArg (smoothCotangentEquiv hx) hf₀
      rwa [smoothCotangentEquiv_toCotangent, LinearEquiv.apply_symm_apply] at h1
    have hfx : f₀.1 x = 0 := mem_smoothVanishingIdeal_iff.1 f₀.2
    ext v
    obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ ((smoothSectionFiberEquiv I F V x).symm v)
    have hsx : s x = v := by
      have h1 := congrArg (smoothSectionFiberEquiv I F V x) hs
      rwa [smoothSectionFiberEquiv_mk, LinearEquiv.apply_symm_apply] at h1
    rw [← hmvf, ← hsx,
      bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow _ hx hfx s,
      bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow _ hx hfx s]
    congr 1
    rw [laplacianPosAdd_apply]
    have hpow0 : (f₀.1 ^ (d + d)) x = 0 := by
      change (f₀.1 x) ^ (d + d) = 0
      rw [hfx, zero_pow (by omega)]
    simp [hpow0]
  rw [hsym]
  exact (isEllipticDifferentialOperator_iff _).1 (isElliptic_laplacianPos FrmV FrmW hD) x hx ξ hξ

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- `Δ₁ + λ · id` is formally self-adjoint. -/
theorem formalAdjoint_laplacianPosAdd (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) (lam : ℝ) :
    (formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam)).1 =
      (laplacianPosAdd FrmV FrmW D lam).1 := by
  have hsym_real : ∀ s t : Cₛ^∞⟮I; F, V⟯,
      FrmV.realInner ((laplacianPosAdd FrmV FrmW D lam).1 s) t =
        FrmV.realInner s ((laplacianPosAdd FrmV FrmW D lam).1 t) := fun s t ↦ by
    simp only [laplacianPosAdd_apply, FrmV.realInner_add_left, FrmV.realInner_add_right,
      FrmV.realInner_smul_left, FrmV.realInner_smul_right]
    congr 1
    rw [laplacianPos_apply, laplacianPos_apply, FrmV.realInner_comm,
      ← realInner_apply_eq_formalAdjoint FrmV FrmW D t (D.1 s), FrmW.realInner_comm,
      realInner_apply_eq_formalAdjoint FrmV FrmW D s (D.1 t)]
  ext s x
  set diff := (formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam)).1 s -
    (laplacianPosAdd FrmV FrmW D lam).1 s
  have hall : ∀ t : Cₛ^∞⟮I; F, V⟯, FrmV.realInner diff t = 0 := fun t ↦ by
    have hsub : diff = (formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam)).1 s +
        (-1 : ℝ) • (laplacianPosAdd FrmV FrmW D lam).1 s := by
      dsimp only [diff]
      rw [sub_eq_add_neg, neg_one_smul]
    rw [hsub, FrmV.realInner_add_left, FrmV.realInner_smul_left, FrmV.realInner_comm,
      ← realInner_apply_eq_formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) t s,
      FrmV.realInner_comm, hsym_real s t]
    ring
  have hdiff0 : diff = 0 := (FrmV.realInner_self_eq_zero_iff diff).1 (hall diff)
  exact congrArg (fun u : Cₛ^∞⟮I; F, V⟯ ↦ u x) (sub_eq_zero.1 hdiff0)

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Action of the Sobolev realization of `Δ₁ + λ · id` on `H^{k + 2d}`. -/
theorem diffOpSobolev_laplacianPosAdd_apply (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (k : ℕ) (u : BundleSobolev FrmV (k + (d + d))) :
    diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) k u =
      diffOpSobolev FrmV FrmV (laplacianPos FrmV FrmW D) k u +
        (lam : ℂ) • bundleInclusion FrmV (Nat.le_add_right k (d + d)) u := by
  have heq : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) k =
      diffOpSobolev FrmV FrmV (laplacianPos FrmV FrmW D) k +
        (lam : ℂ) • bundleInclusion FrmV (Nat.le_add_right k (d + d)) :=
    bundleSobolev_clm_ext FrmV (k + (d + d)) fun s ↦ by
      simp only [add_apply, smul_apply, diffOpSobolev_toBundleSobolev,
        bundleInclusion_toBundleSobolev, complexifyLinearMap_laplacianPosAdd_apply,
        map_add, map_smul]
  exact DFunLike.congr_fun heq u

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Symmetry of `diffOpSobolev (Δ₁ + λ · id) 0` on `H^{2d}(M; V)`. -/
theorem inner_diffOpSobolev_laplacianPosAdd_symm (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (u v : BundleSobolev FrmV (0 + (d + d))) :
    inner ℂ (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u)
        (bundleInclusion FrmV (Nat.zero_le _) v) =
      inner ℂ (bundleInclusion FrmV (Nat.zero_le _) u)
        (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 v) := by
  have h1 : ∀ s : ComplexSection I F V,
      inner ℂ (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u) (toBundleL2 FrmV s) =
        inner ℂ (bundleInclusion FrmV (Nat.zero_le _) u)
          (toBundleL2 FrmV (complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1 s)) := by
    intro s
    rw [← inner_conj_symm (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u)
        (toBundleL2 FrmV s),
      inner_diffOpSobolev_eq_formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) s u,
      formalAdjoint_laplacianPosAdd FrmV FrmW D lam, inner_conj_symm]
  have heq : (innerSL ℂ (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u)).comp
        (bundleInclusion FrmV (Nat.zero_le _)) =
      (innerSL ℂ (bundleInclusion FrmV (Nat.zero_le _) u)).comp
        (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0) :=
    bundleSobolev_clm_ext FrmV (0 + (d + d)) fun s ↦ by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        bundleInclusion_toBundleSobolev, diffOpSobolev_toBundleSobolev]
      exact h1 s
  have hv := DFunLike.congr_fun heq v
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hv

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Coercivity of `Δ₁ + λ · id`: `λ ‖u‖_{L²}^2 ≤ Re ⟪u, (Δ₁ + λ) u⟫_{L²}` for any `λ : ℝ`. -/
theorem re_inner_diffOpSobolev_laplacianPosAdd (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (lam : ℝ) (u : BundleSobolev FrmV (0 + (d + d))) :
    lam * ‖bundleInclusion FrmV (Nat.zero_le _) u‖ ^ 2 ≤
      (inner ℂ (bundleInclusion FrmV (Nat.zero_le _) u)
        (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u)).re := by
  let f : BundleSobolev FrmV (0 + (d + d)) → ℝ := fun w ↦
    lam * ‖bundleInclusion FrmV (Nat.zero_le _) w‖ ^ 2
  let g : BundleSobolev FrmV (0 + (d + d)) → ℝ := fun w ↦
    (inner ℂ (bundleInclusion FrmV (Nat.zero_le _) w)
      (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 w)).re
  have hf : Continuous f :=
    continuous_const.mul ((bundleInclusion FrmV (Nat.zero_le _)).continuous.norm.pow 2)
  have hg : Continuous g :=
    Complex.continuous_re.comp <|
      (bundleInclusion FrmV (Nat.zero_le _)).continuous.inner
        (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0).continuous
  have hdense : ∀ s : ComplexSection I F V,
      f (toBundleSobolev FrmV (0 + (d + d)) s) ≤ g (toBundleSobolev FrmV (0 + (d + d)) s) := by
    intro s
    have hre_self : (inner ℂ (toBundleL2 FrmV s) (toBundleL2 FrmV s)).re =
        ‖toBundleL2 FrmV s‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hnn : 0 ≤ (inner ℂ (toBundleL2 FrmV s)
        (toBundleL2 FrmV (complexifyLinearMap (laplacianPos FrmV FrmW D).1 s))).re := by
      have hre_D : (inner ℂ (toBundleL2 FrmW (complexifyLinearMap D.1 s))
            (toBundleL2 FrmW (complexifyLinearMap D.1 s))).re =
          ‖toBundleL2 FrmW (complexifyLinearMap D.1 s)‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [inner_toBundleL2_eq_complexInner, ← complexInner_laplacianPos_symm FrmV FrmW D s s,
        complexInner_laplacianPos_left FrmV FrmW D s s, ← inner_toBundleL2_eq_complexInner,
        hre_D]
      exact sq_nonneg _
    simp only [f, g, bundleInclusion_toBundleSobolev, diffOpSobolev_toBundleSobolev,
      complexifyLinearMap_laplacianPosAdd_apply, map_add, map_smul, inner_add_right,
      inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    change lam * ‖toBundleL2 FrmV s‖ ^ 2 ≤
      (inner ℂ (toBundleL2 FrmV s)
        (toBundleL2 FrmV (complexifyLinearMap (laplacianPos FrmV FrmW D).1 s))).re +
        lam * (inner ℂ (toBundleL2 FrmV s) (toBundleL2 FrmV s)).re
    rw [hre_self]
    linarith
  have hclosed : IsClosed {w : BundleSobolev FrmV (0 + (d + d)) | f w ≤ g w} :=
    isClosed_le hf hg
  have hsub : Set.range (toBundleSobolev FrmV (0 + (d + d))) ⊆ {w | f w ≤ g w} := by
    rintro _ ⟨s, rfl⟩
    exact hdense s
  have hall : (Set.univ : Set (BundleSobolev FrmV (0 + (d + d)))) ⊆ {w | f w ≤ g w} := by
    rw [← (denseRange_toBundleSobolev FrmV (0 + (d + d))).closure_eq]
    exact closure_minimal hsub hclosed
  exact hall (Set.mem_univ u)

/-- Bijectivity of `diffOpSobolev (Δ₁ + λ · id) 0 : H^{2d}(M; V) →L[ℂ] L²(M; V)` for `λ > 0`. -/
theorem bijective_diffOpSobolev_laplacianPosAdd (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0) := by
  set L := diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0
  have hinj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hcoer := re_inner_diffOpSobolev_laplacianPosAdd FrmV FrmW D lam u
    change L u = 0 at hu
    rw [hu, inner_zero_right, Complex.zero_re] at hcoer
    have hsq : ‖bundleInclusion FrmV (Nat.zero_le _) u‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hcoer hlam
    have h0 : bundleInclusion FrmV (Nat.zero_le _) u = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
    exact bundleInclusion_injective FrmV (Nat.zero_le _) (h0.trans (map_zero _).symm)
  have hsurj : Function.Surjective L := by
    have hcl : IsClosed (LinearMap.range L.toLinearMap : Set (BundleL2 FrmV)) :=
      isClosed_range_diffOpSobolev_zero FrmV FrmV (by omega : 1 ≤ d + d)
        (isElliptic_laplacianPosAdd FrmV FrmW hd hD lam)
    let _ : CompleteSpace (LinearMap.range L.toLinearMap) := hcl.completeSpace_coe
    intro y
    obtain ⟨r, hr, hw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
      (K := LinearMap.range L.toLinearMap) y
    obtain ⟨t, ht_eq, ht_ker⟩ :=
      (mem_orthogonal_range_diffOpSobolev_iff FrmV FrmV
        (isElliptic_laplacianPosAdd FrmV FrmW hd hD lam) _).1 hw
    rw [formalAdjoint_laplacianPosAdd FrmV FrmW D lam] at ht_ker
    have ht0 : t = 0 := by
      have hu0 : toBundleSobolev FrmV (0 + (d + d)) t = 0 := hinj (by
        rw [map_zero]
        change diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0
          (toBundleSobolev FrmV (0 + (d + d)) t) = 0
        rw [diffOpSobolev_toBundleSobolev, ht_ker, map_zero])
      exact toBundleSobolev_injective FrmV (0 + (d + d)) (hu0.trans (map_zero _).symm)
    have hyr : y = r := by
      have : y - r = 0 := by rw [← ht_eq, ht0, map_zero]
      exact sub_eq_zero.1 this
    rw [hyr]
    exact hr
  exact ⟨hinj, hsurj⟩

/-- The bounded inverse `(Δ₁ + λ · id)⁻¹ : L²(M; V) ≃L[ℂ] H^{2d}(M; V)` for `λ > 0`. -/
def laplacianResolventEquiv (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    BundleSobolev FrmV (0 + (d + d)) ≃L[ℂ] BundleL2 FrmV :=
  ContinuousLinearEquiv.ofBijective
    (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0)
    (LinearMap.ker_eq_bot.2 (bijective_diffOpSobolev_laplacianPosAdd FrmV FrmW hd hD hlam).1)
    (LinearMap.range_eq_top.2 (bijective_diffOpSobolev_laplacianPosAdd FrmV FrmW hd hD hlam).2)

/-- The compact self-adjoint resolvent `R(λ) = (Δ₁ + λ · id)⁻¹ : L²(M; V) →L[ℂ] L²(M; V)`. -/
def laplacianResolvent (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    BundleL2 FrmV →L[ℂ] BundleL2 FrmV :=
  (bundleInclusion FrmV (Nat.zero_le (0 + (d + d)))).comp
    (laplacianResolventEquiv FrmV FrmW hd hD hlam).symm.toContinuousLinearMap

@[simp] theorem laplacianResolvent_diffOpSobolev (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam)
    (u : BundleSobolev FrmV (0 + (d + d))) :
    laplacianResolvent FrmV FrmW hd hD hlam
        (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u) =
      bundleInclusion FrmV (Nat.zero_le (0 + (d + d))) u := by
  simp only [laplacianResolvent, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, laplacianResolventEquiv,
    ContinuousLinearEquiv.ofBijective_symm_apply_apply]

/-- Left-inverse property `R(λ) ((Δ₁ + λ) s) = s` in `L²(M; V)` for smooth sections `s`. -/
theorem laplacianResolvent_toBundleL2_laplacianPosAdd (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam)
    (s : ComplexSection I F V) :
    laplacianResolvent FrmV FrmW hd hD hlam
        (toBundleL2 FrmV (complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1 s)) =
      toBundleL2 FrmV s := by
  rw [← diffOpSobolev_toBundleSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 s,
    laplacianResolvent_diffOpSobolev, bundleInclusion_toBundleSobolev]

/-- Compactness of the elliptic resolvent `(Δ₁ + λ)⁻¹` on `L²(M; V)`. -/
theorem isCompactOperator_laplacianResolvent (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    IsCompactOperator (laplacianResolvent FrmV FrmW hd hD hlam) :=
  (isCompactOperator_bundleInclusion FrmV (by omega : 0 < 0 + (d + d))).comp_clm _

/-- Symmetry (self-adjointness) of the elliptic resolvent `(Δ₁ + λ)⁻¹` on `L²(M; V)`. -/
theorem isSymmetric_laplacianResolvent (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    (laplacianResolvent FrmV FrmW hd hD hlam :
      BundleL2 FrmV →ₗ[ℂ] BundleL2 FrmV).IsSymmetric := by
  intro x y
  set e := laplacianResolventEquiv FrmV FrmW hd hD hlam
  have hx : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 (e.symm x) = x :=
    e.apply_symm_apply x
  have hy : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 (e.symm y) = y :=
    e.apply_symm_apply y
  change inner ℂ (bundleInclusion FrmV (Nat.zero_le _) (e.symm x)) y =
    inner ℂ x (bundleInclusion FrmV (Nat.zero_le _) (e.symm y))
  calc inner ℂ (bundleInclusion FrmV (Nat.zero_le _) (e.symm x)) y
      = inner ℂ (bundleInclusion FrmV (Nat.zero_le _) (e.symm x))
          (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 (e.symm y)) := by rw [hy]
    _ = inner ℂ (diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 (e.symm x))
          (bundleInclusion FrmV (Nat.zero_le _) (e.symm y)) :=
        (inner_diffOpSobolev_laplacianPosAdd_symm FrmV FrmW D lam (e.symm x) (e.symm y)).symm
    _ = inner ℂ x (bundleInclusion FrmV (Nat.zero_le _) (e.symm y)) := by rw [hx]

/-- Injectivity (trivial kernel) of the elliptic resolvent `(Δ₁ + λ)⁻¹` on `L²(M; V)`. -/
theorem ker_laplacianResolvent_eq_bot (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.ker (laplacianResolvent FrmV FrmW hd hD hlam :
      BundleL2 FrmV →ₗ[ℂ] BundleL2 FrmV) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  exact (bundleInclusion_injective FrmV (Nat.zero_le _)).comp
    (laplacianResolventEquiv FrmV FrmW hd hD hlam).symm.injective

/-- Operator-norm bound `‖R(λ) f‖ ≤ λ⁻¹ ‖f‖` for the elliptic resolvent on `L²(M; V)`. -/
theorem norm_laplacianResolvent_apply_le (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) (f : BundleL2 FrmV) :
    ‖laplacianResolvent FrmV FrmW hd hD hlam f‖ ≤ lam⁻¹ * ‖f‖ := by
  set e := laplacianResolventEquiv FrmV FrmW hd hD hlam
  set u := e.symm f
  have hcoer := re_inner_diffOpSobolev_laplacianPosAdd FrmV FrmW D lam u
  have heq : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0 u = f :=
    e.apply_symm_apply f
  rw [heq] at hcoer
  have hcs : (inner ℂ (bundleInclusion FrmV (Nat.zero_le _) u) f).re ≤
      ‖bundleInclusion FrmV (Nat.zero_le _) u‖ * ‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hle : lam * ‖bundleInclusion FrmV (Nat.zero_le _) u‖ ^ 2 ≤
      ‖bundleInclusion FrmV (Nat.zero_le _) u‖ * ‖f‖ := hcoer.trans hcs
  change ‖bundleInclusion FrmV (Nat.zero_le _) u‖ ≤ lam⁻¹ * ‖f‖
  by_cases h0 : ‖bundleInclusion FrmV (Nat.zero_le _) u‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖bundleInclusion FrmV (Nat.zero_le _) u‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : lam * ‖bundleInclusion FrmV (Nat.zero_le _) u‖ ≤ ‖f‖ := by
      nlinarith
    rwa [le_inv_mul_iff₀ hlam]

private theorem exists_laplacianResolventLift (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    ∃ L : BundleSobolev FrmV k →L[ℂ] BundleSobolev FrmV (k + (d + d)),
      (∀ f : BundleSobolev FrmV k,
        bundleInclusion FrmV (Nat.zero_le (k + (d + d))) (L f) =
          laplacianResolvent FrmV FrmW hd hD hlam (bundleInclusion FrmV (Nat.zero_le k) f)) ∧
      (∀ f : BundleSobolev FrmV k,
        diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) k (L f) = f) := by
  classical
  have hex : ∀ f : BundleSobolev FrmV k,
      ∃ v : BundleSobolev FrmV (k + (d + d)),
        bundleInclusion FrmV (Nat.zero_le _) v =
            laplacianResolvent FrmV FrmW hd hD hlam (bundleInclusion FrmV (Nat.zero_le k) f) ∧
          diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) k v = f := by
    intro f
    set u := laplacianResolvent FrmV FrmW hd hD hlam (bundleInclusion FrmV (Nat.zero_le k) f)
    have hweak : ∀ t : ComplexSection I F V,
        inner ℂ (toBundleL2 FrmV (complexifyLinearMap
            (formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam)).1 t)) u =
          inner ℂ (toBundleL2 FrmV t) (bundleInclusion FrmV (Nat.zero_le k) f) := fun t ↦ by
      set e := laplacianResolventEquiv FrmV FrmW hd hD hlam
      have heq : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) 0
            (e.symm (bundleInclusion FrmV (Nat.zero_le k) f)) =
          bundleInclusion FrmV (Nat.zero_le k) f := e.apply_symm_apply _
      change inner ℂ (toBundleL2 FrmV (complexifyLinearMap
            (formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam)).1 t))
          (bundleInclusion FrmV (Nat.zero_le _)
            (e.symm (bundleInclusion FrmV (Nat.zero_le k) f))) = _
      rw [← inner_diffOpSobolev_eq_formalAdjoint FrmV FrmV (laplacianPosAdd FrmV FrmW D lam) t
        (e.symm (bundleInclusion FrmV (Nat.zero_le k) f)), heq]
    exact elliptic_weak_regularity FrmV FrmV
      (isElliptic_laplacianPosAdd FrmV FrmW hd hD lam) u f hweak
  choose toFun hinc hop using hex
  obtain ⟨C, hC0, hC⟩ := elliptic_apriori_estimate FrmV FrmV
    (isElliptic_laplacianPosAdd FrmV FrmW hd hD lam) k
  refine ⟨LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun f₁ f₂ ↦ bundleInclusion_injective FrmV (Nat.zero_le _) (by
        rw [map_add, hinc, hinc, hinc, map_add, map_add])
      map_smul' := fun c f ↦ bundleInclusion_injective FrmV (Nat.zero_le _) (by
        rw [map_smul, hinc, hinc, map_smul, map_smul]; rfl) }
    (C * (1 + lam⁻¹)) fun f ↦ ?_, hinc, hop⟩
  have h1 := hC (toFun f)
  rw [hop f, hinc f] at h1
  have h2 := norm_laplacianResolvent_apply_le FrmV FrmW hd hD hlam
    (bundleInclusion FrmV (Nat.zero_le k) f)
  have h3 := norm_bundleInclusion_apply_le FrmV (Nat.zero_le k) f
  calc ‖toFun f‖
      ≤ C * (‖f‖ + ‖laplacianResolvent FrmV FrmW hd hD hlam
          (bundleInclusion FrmV (Nat.zero_le k) f)‖) := h1
    _ ≤ C * (‖f‖ + lam⁻¹ * ‖bundleInclusion FrmV (Nat.zero_le k) f‖) := by gcongr
    _ ≤ C * (‖f‖ + lam⁻¹ * ‖f‖) := by
        have hinv : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
        gcongr
    _ = C * (1 + lam⁻¹) * ‖f‖ := by ring

/-- One-step Sobolev lifting of the resolvent: `R(λ) : H^k(M; V) →L[ℂ] H^{k + 2d}(M; V)`. -/
def laplacianResolventLift (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    BundleSobolev FrmV k →L[ℂ] BundleSobolev FrmV (k + (d + d)) :=
  Classical.choose (exists_laplacianResolventLift FrmV FrmW hd hD hlam k)

/-- Compatibility of the Sobolev lift `laplacianResolventLift` with the `L²` resolvent
`laplacianResolvent`. -/
theorem bundleInclusion_laplacianResolventLift (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam)
    (k : ℕ) (f : BundleSobolev FrmV k) :
    bundleInclusion FrmV (Nat.zero_le (k + (d + d)))
        (laplacianResolventLift FrmV FrmW hd hD hlam k f) =
      laplacianResolvent FrmV FrmW hd hD hlam (bundleInclusion FrmV (Nat.zero_le k) f) :=
  (Classical.choose_spec (exists_laplacianResolventLift FrmV FrmW hd hD hlam k)).1 f

/-- Iterated Sobolev lifting `R(λ)^M : L²(M; V) →L[ℂ] H^{M(2d)}(M; V)`. -/
def laplacianResolventPowLift (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    (M : ℕ) → BundleL2 FrmV →L[ℂ] BundleSobolev FrmV (M * (d + d))
  | 0 => bundleInclusion FrmV (le_of_eq (Nat.zero_mul (d + d)))
  | M + 1 =>
    (bundleInclusion FrmV (le_of_eq (Nat.succ_mul M (d + d)))).comp <|
      (laplacianResolventLift FrmV FrmW hd hD hlam (M * (d + d))).comp
        (laplacianResolventPowLift FrmV FrmW hd hD hlam M)

/-- Compatibility of the iterated Sobolev lift `laplacianResolventPowLift` with powers of the `L²`
resolvent `laplacianResolvent ^ M`. -/
theorem bundleInclusion_laplacianResolventPowLift (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) {lam : ℝ} (hlam : 0 < lam) :
    ∀ (M : ℕ) (f : BundleL2 FrmV),
      bundleInclusion FrmV (Nat.zero_le (M * (d + d)))
          (laplacianResolventPowLift FrmV FrmW hd hD hlam M f) =
        ((laplacianResolvent FrmV FrmW hd hD hlam) ^ M) f
  | 0, f => by
    rw [laplacianResolventPowLift, bundleInclusion_comp, pow_zero, one_apply_eq_self]
    apply Subtype.ext
    apply PiLp.ext
    intro i
    apply BesselPotentialSpace.ext
    simp
  | M + 1, f => by
    rw [laplacianResolventPowLift, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      bundleInclusion_comp, bundleInclusion_laplacianResolventLift,
      bundleInclusion_laplacianResolventPowLift FrmV FrmW hd hD hlam M f, pow_succ',
      mul_apply_eq_comp]

/-! ### Smooth orthonormal eigenbasis and Hilbert–Schmidt resolvent powers -/

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] in
private theorem forall_norm_weightedComplex_le_of_gt (FrmV : BundleFraming A F V rV)
    {s : ℕ} (hs : n < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ComplexSection I F V) (i : Fin A.card) (y : CoordinateSpace n),
      ‖FrmV.weightedComplex u i y‖ ≤ C * ‖toBundleSobolev FrmV s u‖ := by
  have hs' : Module.finrank ℝ (CoordinateSpace n) < 2 * (s : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hs
  obtain ⟨C, hC0, hC⟩ :=
    TemperedDistribution.exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
      (E := CoordinateSpace n) (F := EuclideanSpace ℂ (Fin rV)) hs'
  refine ⟨C, hC0, fun u i y ↦ ?_⟩
  set ψ := FrmV.weightedComplexSchwartz u i
  have hmem : TemperedDistribution.MemSobolev (s : ℝ) 2
      ((ψ.toLp 2 volume : Lp (EuclideanSpace ℂ (Fin rV)) 2 volume) :
        𝓢'(CoordinateSpace n, EuclideanSpace ℂ (Fin rV))) := by
    have h0 := (SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) (2 : ℝ≥0∞) ψ).memSobolev_toDistr
    rwa [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      ← Lp.toTemperedDistribution_toLp_eq (p := 2)] at h0
  have hEqB : hmem.toBesselPotentialSpace =
      SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) (2 : ℝ≥0∞) ψ := by
    apply BesselPotentialSpace.ext
    rw [hmem.toBesselPotentialSpace_toDistr,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq]
  have hae : ∀ᵐ z ∂volume, ‖FrmV.weightedComplex u i z‖ ≤ C * ‖toBundleSobolev FrmV s u‖ := by
    filter_upwards [hC hmem, SchwartzMap.coeFn_toLp ψ 2 volume] with z hz1 hz2
    have hnorm_le : ‖(toBundleSobolev FrmV s u).1.ofLp i‖ ≤ ‖toBundleSobolev FrmV s u‖ := by
      change ‖(toBundleSobolev FrmV s u).1.ofLp i‖ ≤ ‖(toBundleSobolev FrmV s u).1‖
      exact PiLp.norm_apply_le _ i
    rw [← FrmV.weightedComplexSchwartz_apply u i z, ← hz2]
    calc ‖(ψ.toLp 2 volume) z‖ ≤ C * ‖hmem.toBesselPotentialSpace‖ := hz1
      _ = C * ‖(toBundleSobolev FrmV s u).1.ofLp i‖ := by rw [hEqB, toBundleSobolev_coe_ofLp]
      _ ≤ C * ‖toBundleSobolev FrmV s u‖ := mul_le_mul_of_nonneg_left hnorm_le hC0
  by_contra hlt
  push Not at hlt
  set U : Set (CoordinateSpace n) :=
    {z | C * ‖toBundleSobolev FrmV s u‖ < ‖FrmV.weightedComplex u i z‖}
  have hUopen : IsOpen U :=
    isOpen_lt continuous_const (FrmV.contDiff_weightedComplex u i).continuous.norm
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨y, hlt⟩
  have hUzero : volume U = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun z hz ↦ not_le.2 hz) hae
  exact hUpos.ne' hUzero

private theorem clm_pow_apply_real_eigen {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (T : H' →L[ℂ] H') (x : H') (r : ℝ) (hx : T x = (r : ℂ) • x) (m : ℕ) :
    (T ^ m) x = ((r ^ m : ℝ) : ℂ) • x := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, ← Complex.ofReal_mul,
      ← pow_succ]

private theorem norm_sq_sum_smul_hilbertBasis {H' κ : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (b : HilbertBasis κ ℂ H')
    (S : Finset κ) (c : κ → ℂ) :
    ‖∑ k ∈ S, c k • b k‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sum]
  change (∑ k ∈ S, inner ℂ (∑ j ∈ S, c j • b j) (c k • b k)).re = ∑ k ∈ S, ‖c k‖ ^ 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [sum_inner, Finset.sum_eq_single k]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp [Complex.conj_mul', ← Complex.ofReal_pow]
  · intro j _ hjk
    rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hjk, mul_zero, mul_zero]
  · intro hk'; exact absurd hk hk'

private theorem summable_eigenvalue_pow_one (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D)
    {κ : Type*} (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (ν : κ → ℝ)
    (he : ∀ k, toBundleL2 FrmV (e k) = b k) (hν : ∀ k, 0 ≤ ν k)
    (hres1 : ∀ k, laplacianResolvent FrmV FrmW hd hD zero_lt_one (b k) =
      (((ν k + 1 : ℝ) : ℂ)⁻¹) • b k) :
    Summable (fun k : κ ↦ ((ν k + 1)⁻¹ : ℝ) ^ (2 * (n + 1))) := by
  set M₁ : ℕ := n + 1
  set R₁ := laplacianResolvent FrmV FrmW hd hD zero_lt_one
  set T := laplacianResolventPowLift FrmV FrmW hd hD zero_lt_one M₁
  have hs_gt : n < 2 * (M₁ * (d + d)) := by
    dsimp only [M₁]
    nlinarith
  obtain ⟨Cemb, hCemb0, hCemb⟩ := forall_norm_weightedComplex_le_of_gt FrmV hs_gt
  have hpow : ∀ (k : κ) (m : ℕ),
      (R₁ ^ m) (b k) = ((((ν k + 1)⁻¹ : ℝ) ^ m : ℝ) : ℂ) • b k := fun k m ↦
    clm_pow_apply_real_eigen R₁ (b k) (ν k + 1)⁻¹ (by rw [Complex.ofReal_inv]; exact hres1 k) m
  have hwc_sum : ∀ (S : Finset κ) (coeff : κ → ℂ) (i : Fin A.card) (y : CoordinateSpace n),
      FrmV.weightedComplex (∑ k ∈ S, coeff k • e k) i y =
        ∑ k ∈ S, coeff k • FrmV.weightedComplex (e k) i y := by
    classical
    intro S coeff i y
    induction S using Finset.induction_on with
    | empty =>
      have h0 : FrmV.weightedComplex 0 i y = 0 := by
        have hsm := FrmV.weightedComplex_smul (0 : ℂ) (0 : ComplexSection I F V) i y
        simpa using hsm
      simpa using h0
    | insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, FrmV.weightedComplex_add,
        FrmV.weightedComplex_smul, ih]
  have hpt : ∀ (S : Finset κ) (i : Fin A.card) (y : CoordinateSpace n) (a : Fin rV),
      ∑ k ∈ S, (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖(FrmV.weightedComplex (e k) i y).ofLp a‖ ^ 2 ≤
        (Cemb * ‖T‖) ^ 2 := by
    intro S i y a
    let α : κ → ℝ := fun k ↦ ((ν k + 1)⁻¹ : ℝ) ^ M₁
    have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ pow_nonneg (inv_nonneg.2 (by linarith [hν k])) _
    let v : κ → ℂ := fun k ↦ (FrmV.weightedComplex (e k) i y).ofLp a
    let c : κ → ℂ := fun k ↦ star ((α k : ℂ) * v k)
    set secS : ComplexSection I F V := ∑ k ∈ S, c k • e k
    set uS : ComplexSection I F V := ∑ k ∈ S, (c k * (α k : ℂ)) • e k
    have huS_eq : toBundleSobolev FrmV (M₁ * (d + d)) uS = T (toBundleL2 FrmV secS) := by
      apply bundleInclusion_injective FrmV (Nat.zero_le _)
      rw [bundleInclusion_toBundleSobolev, bundleInclusion_laplacianResolventPowLift]
      simp only [uS, secS, map_sum, map_smul, he]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpow k M₁, smul_smul]
    set X : ℝ := ∑ k ∈ S, (α k) ^ 2 * ‖v k‖ ^ 2
    have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hnorm_secS : ‖toBundleL2 FrmV secS‖ ^ 2 = X := by
      have h1 : toBundleL2 FrmV secS = ∑ k ∈ S, c k • b k := by
        simp only [secS, map_sum, map_smul, he]
      rw [h1, norm_sq_sum_smul_hilbertBasis]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]
      rw [norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα_nn k), mul_pow]
    have hval_uS : (FrmV.weightedComplex uS i y).ofLp a = (X : ℂ) := by
      rw [hwc_sum, WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, c, v]
      rw [mul_assoc, Complex.star_def, Complex.conj_mul', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hα_nn k), ← Complex.ofReal_pow, mul_pow]
    have hbound : X ≤ Cemb * ‖T‖ * Real.sqrt X := by
      have h1 : X = ‖(FrmV.weightedComplex uS i y).ofLp a‖ := by
        rw [hval_uS, Complex.norm_real, Real.norm_of_nonneg hX_nn]
      have h2 : ‖(FrmV.weightedComplex uS i y).ofLp a‖ ≤ ‖FrmV.weightedComplex uS i y‖ :=
        PiLp.norm_apply_le _ a
      have h3 := hCemb uS i y
      rw [huS_eq] at h3
      have h4 : ‖T (toBundleL2 FrmV secS)‖ ≤ ‖T‖ * ‖toBundleL2 FrmV secS‖ := T.le_opNorm _
      have h5 : ‖toBundleL2 FrmV secS‖ = Real.sqrt X := by
        rw [← hnorm_secS, Real.sqrt_sq (norm_nonneg _)]
      calc X ≤ ‖FrmV.weightedComplex uS i y‖ := h1.le.trans h2
        _ ≤ Cemb * ‖T (toBundleL2 FrmV secS)‖ := h3
        _ ≤ Cemb * (‖T‖ * ‖toBundleL2 FrmV secS‖) := mul_le_mul_of_nonneg_left h4 hCemb0
        _ = Cemb * ‖T‖ * Real.sqrt X := by rw [h5]; ring
    have hsq : X ^ 2 ≤ (Cemb * ‖T‖) ^ 2 * X := by
      have h1 := pow_le_pow_left₀ hX_nn hbound 2
      rw [mul_pow, Real.sq_sqrt hX_nn] at h1
      exact h1
    by_cases hX0 : X = 0
    · rw [hX0]; positivity
    · have hXpos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
      nlinarith
  have hnorm_sum : ∀ (S : Finset κ) (i : Fin A.card) (y : CoordinateSpace n),
      ∑ k ∈ S, (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖FrmV.weightedComplex (e k) i y‖ ^ 2 ≤
        (rV : ℝ) * (Cemb * ‖T‖) ^ 2 := fun S i y ↦ by
    have hre : ∑ k ∈ S, (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖FrmV.weightedComplex (e k) i y‖ ^ 2 =
        ∑ a : Fin rV, ∑ k ∈ S,
          (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖(FrmV.weightedComplex (e k) i y).ofLp a‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    rw [hre]
    calc ∑ a : Fin rV, ∑ k ∈ S,
            (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖(FrmV.weightedComplex (e k) i y).ofLp a‖ ^ 2
        ≤ ∑ _a : Fin rV, (Cemb * ‖T‖) ^ 2 := Finset.sum_le_sum fun a _ ↦ hpt S i y a
      _ = (rV : ℝ) * (Cemb * ‖T‖) ^ 2 := by simp
  set B : Set (CoordinateSpace n) := Metric.closedBall 0 2
  have hB_fin : volume B < ⊤ := (isCompact_closedBall (0 : CoordinateSpace n) 2).measure_lt_top
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  refine summable_of_sum_le (fun k ↦ pow_nonneg (inv_nonneg.2 (by linarith [hν k])) _)
    (c := (A.card : ℝ) * (volume B).toReal * ((rV : ℝ) * (Cemb * ‖T‖) ^ 2)) fun S ↦ ?_
  have hone : ∀ k : κ, ∑ i : Fin A.card,
      ∫ y in B, ‖FrmV.weightedComplex (e k) i y‖ ^ 2 = 1 := fun k ↦ by
    have h1 : (inner ℂ (toBundleL2 FrmV (e k)) (toBundleL2 FrmV (e k))).re = 1 := by
      rw [he k, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    rw [inner_toBundleL2_eq_complexInner, FrmV.complexInner_eq, Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (FrmV.integrable_complexInner_term (e k) (e k) i)]
    have hpt_eq : (fun y ↦ Complex.reCLM
          (inner ℂ (FrmV.weightedComplex (e k) i y) (FrmV.weightedComplex (e k) i y))) =
        fun y ↦ ‖FrmV.weightedComplex (e k) i y‖ ^ 2 :=
      funext fun y ↦ by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hpt_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have h0 : FrmV.weightedComplex (e k) i y = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦ hy (FrmV.tsupport_weightedComplex_subset _ _ ht)
      simp [h0]
  have hint_k : ∀ (k : κ) (i : Fin A.card),
      IntegrableOn (fun y ↦ (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 *
        ‖FrmV.weightedComplex (e k) i y‖ ^ 2) B := fun k i ↦
    ((FrmV.contDiff_weightedComplex (e k) i).continuous.norm.pow 2).const_mul _ |>.continuousOn
      |>.integrableOn_compact (isCompact_closedBall _ _)
  calc ∑ k ∈ S, ((ν k + 1)⁻¹ : ℝ) ^ (2 * M₁)
      = ∑ k ∈ S, (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 *
          (∑ i : Fin A.card, ∫ y in B, ‖FrmV.weightedComplex (e k) i y‖ ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hone k, mul_one, ← pow_mul, mul_comm]
    _ = ∑ i : Fin A.card, ∫ y in B,
          ∑ k ∈ S, (((ν k + 1)⁻¹ : ℝ) ^ M₁) ^ 2 * ‖FrmV.weightedComplex (e k) i y‖ ^ 2 := by
        simp_rw [Finset.mul_sum, ← integral_const_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (integral_finsetSum S fun k _ ↦ hint_k k i).symm
    _ ≤ ∑ _i : Fin A.card, ∫ _y in B, ((rV : ℝ) * (Cemb * ‖T‖) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine setIntegral_mono_on (integrable_finsetSum S fun k _ ↦ hint_k k i)
          (integrableOn_const hB_fin.ne) hB_meas fun y _ ↦ hnorm_sum S i y
    _ = (A.card : ℝ) * (volume B).toReal * ((rV : ℝ) * (Cemb * ‖T‖) ^ 2) := by
        simp [Measure.real, mul_assoc]

/-- **Smooth orthonormal eigenbasis and Hilbert–Schmidt spectral bound for `Δ₁ = D^* D`.** -/
theorem exists_smooth_eigenbasis_laplacianPos (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (BundleL2 FrmV))
      (e : κ → ComplexSection I F V) (ν : κ → ℝ),
      (∀ k, toBundleL2 FrmV (e k) = b k) ∧
      (∀ k, 0 ≤ ν k) ∧
      (∀ k, complexifyLinearMap (laplacianPos FrmV FrmW D).1 (e k) = (ν k : ℂ) • e k) ∧
      (∀ {lam : ℝ} (hlam : 0 < lam) (k : κ),
        laplacianResolvent FrmV FrmW hd hD hlam (b k) =
          (((ν k + lam : ℝ) : ℂ)⁻¹) • b k) ∧
      (∀ {lam : ℝ}, 0 < lam →
        Summable (fun k : κ ↦ ((ν k + lam)⁻¹ : ℝ) ^ (2 * (n + 1)))) ∧
      (∀ {lam : ℝ} (hlam : 0 < lam),
        ((laplacianResolvent FrmV FrmW hd hD hlam) ^ (n + 1)).hilbertSchmidtEnergy b < ⊤) := by
  set R₁ := laplacianResolvent FrmV FrmW hd hD zero_lt_one
  obtain ⟨s, b, mu, hb_coe, hmu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_laplacianResolvent FrmV FrmW hd hD zero_lt_one)
      (isSymmetric_laplacianResolvent FrmV FrmW hd hD zero_lt_one)
      (ker_laplacianResolvent_eq_bot FrmV FrmW hd hD zero_lt_one)
  have happly : ∀ k : s, R₁ (b k) = mu k • b k := fun k ↦ by
    have h1 := Module.End.mem_eigenspace_iff.1 (hev k).1
    simpa only [R₁, hb_coe, ContinuousLinearMap.coe_coe] using h1
  have hmu_im : ∀ k : s, (mu k).im = 0 := fun k ↦ by
    have hsym := isSymmetric_laplacianResolvent FrmV FrmW hd hD zero_lt_one
    have hconj := hsym.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev k))
    exact Complex.conj_eq_iff_im.1 hconj
  have hmu_pos : ∀ k : s, 0 < (mu k).re := fun k ↦ by
    have hcoer := re_inner_diffOpSobolev_laplacianPosAdd FrmV FrmW D 1
      ((laplacianResolventEquiv FrmV FrmW hd hD zero_lt_one).symm (b k))
    have hR : bundleInclusion FrmV (Nat.zero_le _)
        ((laplacianResolventEquiv FrmV FrmW hd hD zero_lt_one).symm (b k)) = R₁ (b k) := rfl
    have heq : diffOpSobolev FrmV FrmV (laplacianPosAdd FrmV FrmW D 1) 0
        ((laplacianResolventEquiv FrmV FrmW hd hD zero_lt_one).symm (b k)) = b k :=
      (laplacianResolventEquiv FrmV FrmW hd hD zero_lt_one).apply_symm_apply (b k)
    have hbb : inner ℂ (b k) (b k) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
      simp
    rw [hR, heq, happly k, inner_smul_left, norm_smul, b.orthonormal.1 k, hbb] at hcoer
    simp only [mul_one, one_mul, Complex.conj_re] at hcoer
    have hpos_sq : 0 < ‖mu k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hmu_ne k))
    linarith
  have hmu_le_one : ∀ k : s, (mu k).re ≤ 1 := fun k ↦ by
    have hnb := norm_laplacianResolvent_apply_le FrmV FrmW hd hD zero_lt_one (b k)
    rw [happly k, norm_smul, b.orthonormal.1 k, mul_one, inv_one, one_mul] at hnb
    exact (Complex.re_le_norm (mu k)).trans hnb
  have hmu_eq : ∀ k : s, mu k = ((mu k).re : ℂ) := fun k ↦
    Complex.ext rfl (by simp [hmu_im k])
  let ν : s → ℝ := fun k ↦ ((mu k).re)⁻¹ - 1
  have hν_nonneg : ∀ k : s, 0 ≤ ν k := fun k ↦ by
    dsimp only [ν]
    have h1 : 1 ≤ ((mu k).re)⁻¹ := (one_le_inv₀ (hmu_pos k)).2 (hmu_le_one k)
    linarith
  have hmu_ν : ∀ k : s, mu k = (((ν k + 1 : ℝ) : ℂ)⁻¹) := fun k ↦ by
    rw [hmu_eq k]
    dsimp only [ν]
    rw [sub_add_cancel, Complex.ofReal_inv, inv_inv]
  have hsmooth : ∀ k : s, ∃ ek : ComplexSection I F V, toBundleL2 FrmV ek = b k := fun k ↦ by
    refine exists_toBundleL2_eq_of_forall_lift FrmV (b k) fun m ↦ ?_
    have hpow : (R₁ ^ m) (b k) = (mu k) ^ m • b k := by
      induction m with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, happly k, smul_smul, ← pow_succ]
    have hne : (mu k) ^ m ≠ 0 := pow_ne_zero m (hmu_ne k)
    have hle : m ≤ m * (d + d) := Nat.le_mul_of_pos_right m (by omega)
    refine ⟨bundleInclusion FrmV hle
      (((mu k) ^ m)⁻¹ • laplacianResolventPowLift FrmV FrmW hd hD zero_lt_one m (b k)), ?_⟩
    rw [bundleInclusion_comp, map_smul, bundleInclusion_laplacianResolventPowLift, hpow,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  choose e he using hsmooth
  have he_eig : ∀ k : s,
      complexifyLinearMap (laplacianPos FrmV FrmW D).1 (e k) = (ν k : ℂ) • e k := fun k ↦ by
    have h1 : toBundleL2 FrmV (complexifyLinearMap (laplacianPosAdd FrmV FrmW D 1).1 (e k)) =
        (((ν k + 1 : ℝ) : ℂ)) • b k := by
      have hR1 :
          R₁ (toBundleL2 FrmV (complexifyLinearMap (laplacianPosAdd FrmV FrmW D 1).1 (e k))) =
            R₁ (((ν k + 1 : ℝ) : ℂ) • b k) := by
        rw [laplacianResolvent_toBundleL2_laplacianPosAdd, he k, map_smul, happly k, hmu_ν k,
          smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [hν_nonneg k])),
          one_smul]
      exact (LinearMap.ker_eq_bot.1
        (ker_laplacianResolvent_eq_bot FrmV FrmW hd hD zero_lt_one)) hR1
    apply toBundleL2_injective FrmV
    rw [complexifyLinearMap_laplacianPosAdd_apply, map_add, map_smul, Complex.ofReal_one,
      one_smul, he k] at h1
    rw [map_smul, he k]
    have hadd : (((ν k + 1 : ℝ) : ℂ)) • b k = (ν k : ℂ) • b k + b k := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rw [hadd] at h1
    exact add_right_cancel h1
  have hres_eig : ∀ {lam : ℝ} (hlam : 0 < lam) (k : s),
      laplacianResolvent FrmV FrmW hd hD hlam (b k) = (((ν k + lam : ℝ) : ℂ)⁻¹) • b k := by
    intro lam hlam k
    have hne : (((ν k + lam : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [hν_nonneg k])
    have hL : toBundleL2 FrmV (complexifyLinearMap (laplacianPosAdd FrmV FrmW D lam).1 (e k)) =
        (((ν k + lam : ℝ) : ℂ)) • b k := by
      rw [complexifyLinearMap_laplacianPosAdd_apply, he_eig k, ← add_smul, ← Complex.ofReal_add,
        map_smul, he k]
    have h2 := laplacianResolvent_toBundleL2_laplacianPosAdd FrmV FrmW hd hD hlam (e k)
    rw [hL, map_smul, he k] at h2
    calc laplacianResolvent FrmV FrmW hd hD hlam (b k)
        = (((ν k + lam : ℝ) : ℂ)⁻¹) •
            ((((ν k + lam : ℝ) : ℂ)) • laplacianResolvent FrmV FrmW hd hD hlam (b k)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (((ν k + lam : ℝ) : ℂ)⁻¹) • b k := by rw [h2]
  have hsum_one : Summable (fun k : s ↦ ((ν k + 1)⁻¹ : ℝ) ^ (2 * (n + 1))) :=
    summable_eigenvalue_pow_one FrmV FrmW hd hD b e ν he hν_nonneg (hres_eig zero_lt_one)
  have hsum_all : ∀ {lam : ℝ} (hlam : 0 < lam),
      Summable (fun k : s ↦ ((ν k + lam)⁻¹ : ℝ) ^ (2 * (n + 1))) := by
    intro lam hlam
    set C : ℝ := max 1 (lam⁻¹)
    refine (hsum_one.mul_left (C ^ (2 * (n + 1)))).of_nonneg_of_le
      (fun k ↦ pow_nonneg (inv_nonneg.2 (by linarith [hν_nonneg k])) _) fun k ↦ ?_
    have hinv : (ν k + lam)⁻¹ ≤ C * (ν k + 1)⁻¹ := by
      have hpos1 : 0 < ν k + 1 := by linarith [hν_nonneg k]
      have hpos2 : 0 < ν k + lam := by linarith [hν_nonneg k]
      rw [inv_le_iff_one_le_mul₀ hpos2]
      have h1 : 1 ≤ C * lam := by
        calc (1 : ℝ) = lam⁻¹ * lam := (inv_mul_cancel₀ hlam.ne').symm
          _ ≤ C * lam := mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le
      have h2 : ν k + 1 ≤ C * (ν k + lam) := by
        calc ν k + 1 ≤ C * ν k + C * lam := by
              nlinarith [hν_nonneg k, le_max_left (1 : ℝ) lam⁻¹]
          _ = C * (ν k + lam) := by ring
      calc (1 : ℝ) = (ν k + 1)⁻¹ * (ν k + 1) := (inv_mul_cancel₀ hpos1.ne').symm
        _ ≤ (ν k + 1)⁻¹ * (C * (ν k + lam)) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hpos1.le)
        _ = C * (ν k + 1)⁻¹ * (ν k + lam) := by ring
    rw [← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith [hν_nonneg k])) hinv _
  refine ⟨↥s, b, e, ν, he, hν_nonneg, he_eig, hres_eig, hsum_all, fun {lam} hlam ↦ ?_⟩
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm : ∀ k : s,
      ‖((laplacianResolvent FrmV FrmW hd hD hlam) ^ (n + 1)) (b k)‖ₑ ^ 2 =
        ENNReal.ofReal (((ν k + lam)⁻¹ : ℝ) ^ (2 * (n + 1))) := fun k ↦ by
    have hpow := clm_pow_apply_real_eigen (laplacianResolvent FrmV FrmW hd hD hlam) (b k)
      (ν k + lam)⁻¹ (by rw [Complex.ofReal_inv]; exact hres_eig hlam k) (n + 1)
    have hnn : 0 ≤ ((ν k + lam)⁻¹ : ℝ) ^ (n + 1) :=
      pow_nonneg (inv_nonneg.2 (by linarith [hν_nonneg k])) _
    rw [hpow, ← ofReal_norm, norm_smul, b.orthonormal.1 k, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hnn, ← ENNReal.ofReal_pow hnn, ← pow_mul, mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ pow_nonneg (inv_nonneg.2 (by linarith [hν_nonneg k])) _) (hsum_all hlam)]
  exact ENNReal.ofReal_lt_top

/-- Uniform-in-`λ ≥ 1` Hilbert–Schmidt norm bound for resolvent powers `R(λ)^M` (`M ≥ n + 1`). -/
theorem hilbertSchmidtNorm_laplacianResolvent_pow_le (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D)
    {κ : Type*} (b : HilbertBasis κ ℂ (BundleL2 FrmV)) (ν : κ → ℝ)
    (hν : ∀ k, 0 ≤ ν k)
    (hres : ∀ {lam : ℝ} (hlam : 0 < lam) (k : κ),
      laplacianResolvent FrmV FrmW hd hD hlam (b k) = (((ν k + lam : ℝ) : ℂ)⁻¹) • b k)
    (hE1 : ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtEnergy b < ⊤)
    {lam : ℝ} (hlam : 1 ≤ lam) {M : ℕ} (hM : n + 1 ≤ M) :
    ((laplacianResolvent FrmV FrmW hd hD
        (lt_of_lt_of_le zero_lt_one hlam)) ^ M).hilbertSchmidtEnergy b < ⊤ ∧
      ((laplacianResolvent FrmV FrmW hd hD
          (lt_of_lt_of_le zero_lt_one hlam)) ^ M).hilbertSchmidtNorm ≤
        ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtNorm := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hpow : ∀ {μ : ℝ} (hμ : 0 < μ) (m : ℕ) (k : κ),
      ((laplacianResolvent FrmV FrmW hd hD hμ) ^ m) (b k) =
        ((((ν k + μ)⁻¹ : ℝ) ^ m : ℝ) : ℂ) • b k := fun {μ} hμ m k ↦
    clm_pow_apply_real_eigen (laplacianResolvent FrmV FrmW hd hD hμ) (b k) (ν k + μ)⁻¹
      (by rw [Complex.ofReal_inv]; exact hres hμ k) m
  have hterm : ∀ k : κ,
      ‖((laplacianResolvent FrmV FrmW hd hD hlam_pos) ^ M) (b k)‖ₑ ^ 2 ≤
        ‖((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)) (b k)‖ₑ ^ 2 := fun k ↦ by
    rw [hpow hlam_pos M k, hpow zero_lt_one (n + 1) k, ← ofReal_norm, ← ofReal_norm,
      norm_smul, norm_smul, b.orthonormal.1 k, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 (by linarith [hν k])) _),
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 (by linarith [hν k])) _)]
    have hinv_le : (ν k + lam)⁻¹ ≤ (ν k + 1)⁻¹ :=
      inv_anti₀ (by linarith [hν k]) (by linarith)
    have hle1 : (ν k + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hν k])
    have hpow_le : ((ν k + lam)⁻¹ : ℝ) ^ M ≤ ((ν k + 1)⁻¹ : ℝ) ^ (n + 1) := by
      calc ((ν k + lam)⁻¹ : ℝ) ^ M
          ≤ ((ν k + 1)⁻¹ : ℝ) ^ M :=
            pow_le_pow_left₀ (inv_nonneg.2 (by linarith [hν k])) hinv_le M
        _ ≤ ((ν k + 1)⁻¹ : ℝ) ^ (n + 1) :=
            pow_le_pow_of_le_one (inv_nonneg.2 (by linarith [hν k])) hle1 hM
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hpow_le) 2
  have hEle : ((laplacianResolvent FrmV FrmW hd hD hlam_pos) ^ M).hilbertSchmidtEnergy b ≤
      ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtEnergy b := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_le_tsum hterm
  refine ⟨lt_of_le_of_lt hEle hE1, ?_⟩
  have hsq : ((laplacianResolvent FrmV FrmW hd hD hlam_pos) ^ M).hilbertSchmidtNorm ^ 2 ≤
      ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1)).hilbertSchmidtNorm ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b,
      ContinuousLinearMap.sq_hilbertSchmidtNorm _ b]
    exact ENNReal.toReal_mono hE1.ne hEle
  nlinarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg
      ((laplacianResolvent FrmV FrmW hd hD hlam_pos) ^ M),
    ContinuousLinearMap.hilbertSchmidtNorm_nonneg
      ((laplacianResolvent FrmV FrmW hd hD zero_lt_one) ^ (n + 1))]

/-! ### McKean–Singer resolvent trace identity -/

private theorem tsum_fiberwise_real {κ : Type*} (ν : κ → ℝ) (lam : ℝ) (N : ℕ)
    (hν : ∀ k, 0 ≤ ν k) (hlam : 0 < lam)
    (hfin : ∀ r : ℝ, Finite (ν ⁻¹' {r}))
    (hs : Summable (fun k : κ ↦ ((ν k + lam)⁻¹ : ℝ) ^ N)) :
    ∑' k : κ, ((ν k + lam)⁻¹ : ℝ) ^ N =
      ∑' r : ℝ, (Nat.card (ν ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N ∧
    Summable (fun r : ℝ ↦ (Nat.card (ν ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N) := by
  let f : (Σ r : ℝ, (ν ⁻¹' {r})) → ℝ := fun p ↦ ((ν p.2.1 + lam)⁻¹ : ℝ) ^ N
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ pow_nonneg (inv_nonneg.2 (by linarith [hν p.2.1])) _
  have hsig : Summable f := (Equiv.sigmaFiberEquiv ν).summable_iff.2 hs
  have hsplit := (summable_sigma_of_nonneg hf_nn).1 hsig
  have hinner : ∀ r : ℝ, ∑' k : ν ⁻¹' {r}, f ⟨r, k⟩ =
      (Nat.card (ν ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N := fun r ↦ by
    let _ : Finite (ν ⁻¹' {r}) := hfin r
    let _ : Fintype (ν ⁻¹' {r}) := Fintype.ofFinite _
    rw [tsum_fintype]
    have hconst : ∀ k : ν ⁻¹' {r}, f ⟨r, k⟩ = ((r + lam)⁻¹ : ℝ) ^ N := fun k ↦ by
      have hk : ν k.1 = r := k.2
      simp [f, hk]
    simp [hconst, Nat.card_eq_fintype_card]
  have heq : ∑' k : κ, ((ν k + lam)⁻¹ : ℝ) ^ N =
      ∑' r : ℝ, (Nat.card (ν ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N := by
    rw [← (Equiv.sigmaFiberEquiv ν).tsum_eq (fun k : κ ↦ ((ν k + lam)⁻¹ : ℝ) ^ N)]
    change ∑' p : (Σ r : ℝ, ν ⁻¹' {r}), f p = _
    rw [hsig.tsum_sigma' hsplit.1]
    exact tsum_congr hinner
  refine ⟨heq, ?_⟩
  simpa only [hinner] using hsplit.2

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem finrank_eigenspace_laplacianPos_eq_ncard (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    {κ : Type*} (b : HilbertBasis κ ℂ (BundleL2 FrmV))
    (e : κ → ComplexSection I F V) (ν : κ → ℝ)
    (he : ∀ k, toBundleL2 FrmV (e k) = b k)
    (hν : ∀ k, 0 ≤ ν k)
    (heig : ∀ k, complexifyLinearMap (laplacianPos FrmV FrmW D).1 (e k) = (ν k : ℂ) • e k)
    (hsum : Summable (fun k : κ ↦ ((ν k + 1)⁻¹ : ℝ) ^ (2 * (n + 1))))
    (r : ℝ) :
    Finite (ν ⁻¹' {r}) ∧
      Nat.card (ν ⁻¹' {r}) =
        Module.finrank ℂ (Module.End.eigenspace
          (chiralLaplacianPos (complexifyLinearMap D.1)
            (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) (r : ℂ)) := by
  have hfin : (ν ⁻¹' {r}).Finite := by
    have hpos : 0 < ((max r 0 + 1)⁻¹ : ℝ) ^ (2 * (n + 1)) := by positivity
    have hlt := (hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos))
    refine hlt.subset fun k hk ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
    have hge : ((max r 0 + 1)⁻¹ : ℝ) ^ (2 * (n + 1)) ≤ ((ν k + 1)⁻¹ : ℝ) ^ (2 * (n + 1)) := by
      have hr : ν k = r := hk
      have hmax : max r 0 = r := max_eq_left (hr ▸ hν k)
      rw [hr, hmax]
    exact not_lt.2 hge
  let _ : Finite (ν ⁻¹' {r}) := hfin.to_subtype
  let _ : Fintype (ν ⁻¹' {r}) := Fintype.ofFinite _
  refine ⟨hfin.to_subtype, ?_⟩
  set L : Module.End ℂ (ComplexSection I F V) :=
    chiralLaplacianPos (complexifyLinearMap D.1)
      (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)
  have hL_eq : ∀ u : ComplexSection I F V,
      L u = complexifyLinearMap (laplacianPos FrmV FrmW D).1 u := fun u ↦
    Complexification.ext (by simp [L, laplacianPos_apply, complexifyLinearMap_re])
      (by simp [L, laplacianPos_apply, complexifyLinearMap_im])
  have hmem_e : ∀ k : ν ⁻¹' {r}, e k.1 ∈ Module.End.eigenspace L (r : ℂ) := fun k ↦ by
    rw [Module.End.mem_eigenspace_iff, hL_eq, heig k.1, k.2]
  let v : (ν ⁻¹' {r}) → Module.End.eigenspace L (r : ℂ) := fun k ↦ ⟨e k.1, hmem_e k⟩
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro S c hc k hk
    have hval : ∑ j ∈ S, c j • b j.1 = 0 := by
      have h0 : toBundleL2 FrmV (∑ j ∈ S, c j • e j.1) = 0 := by
        have hsub : (∑ j ∈ S, c j • v j : Module.End.eigenspace L (r : ℂ)).1 = 0 :=
          congrArg Subtype.val hc
        simpa [v] using congrArg (toBundleL2 FrmV) hsub
      simpa only [map_sum, map_smul, he] using h0
    have hin : inner ℂ (b k.1) (∑ j ∈ S, c j • b j.1) = c k := by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k.1]
        simp
      · intro j _ hjk
        rw [inner_smul_right, b.orthonormal.2 (fun h ↦ hjk (Subtype.ext h.symm)), mul_zero]
      · intro hk'; exact absurd hk hk'
    rw [hval, inner_zero_right] at hin
    exact hin.symm
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro u _
    have horth : ∀ k : κ, ν k ≠ r → inner ℂ (b k) (toBundleL2 FrmV u.1) = 0 := fun k hne ↦ by
      have h1 : inner ℂ (toBundleL2 FrmV (complexifyLinearMap (laplacianPos FrmV FrmW D).1 (e k)))
            (toBundleL2 FrmV u.1) =
          inner ℂ (toBundleL2 FrmV (e k))
            (toBundleL2 FrmV (complexifyLinearMap (laplacianPos FrmV FrmW D).1 u.1)) := by
        rw [inner_toBundleL2_eq_complexInner, inner_toBundleL2_eq_complexInner,
          complexInner_laplacianPos_symm FrmV FrmW D (e k) u.1]
      rw [heig k, ← hL_eq, Module.End.mem_eigenspace_iff.1 u.2, map_smul, map_smul, he k,
        inner_smul_left, inner_smul_right] at h1
      simp only [Complex.conj_ofReal] at h1
      have hdiff : ((ν k : ℂ) - (r : ℂ)) * inner ℂ (b k) (toBundleL2 FrmV u.1) = 0 := by
        linear_combination h1
      have hneC : (ν k : ℂ) - (r : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.2 hne
      exact (mul_eq_zero.1 hdiff).resolve_left hneC
    have hu_eq : u = ∑ k : ν ⁻¹' {r}, inner ℂ (b k.1) (toBundleL2 FrmV u.1) • v k := by
      apply Subtype.ext
      apply toBundleL2_injective FrmV
      have hsum_repr : HasSum (fun k : κ ↦ inner ℂ (b k) (toBundleL2 FrmV u.1) • b k)
          (toBundleL2 FrmV u.1) := by
        simpa only [b.repr_apply_apply] using b.hasSum_repr (toBundleL2 FrmV u.1)
      have hfin_sum : HasSum (fun k : κ ↦ inner ℂ (b k) (toBundleL2 FrmV u.1) • b k)
          (∑ k : ν ⁻¹' {r}, inner ℂ (b k.1) (toBundleL2 FrmV u.1) • b k.1) := by
        have hsum_eq : (∑ k : ν ⁻¹' {r}, inner ℂ (b k.1) (toBundleL2 FrmV u.1) • b k.1) =
            ∑ k ∈ hfin.toFinset, inner ℂ (b k) (toBundleL2 FrmV u.1) • b k := by
          rw [← Finset.sum_coe_sort hfin.toFinset]
          let eqv : (ν ⁻¹' {r}) ≃ hfin.toFinset :=
            Equiv.subtypeEquivRight fun x ↦ hfin.mem_toFinset.symm
          exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl
        rw [hsum_eq]
        refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
        have hne : ν k ≠ r := fun hr ↦ hk (hfin.mem_toFinset.2 hr)
        rw [horth k hne, zero_smul]
      have heqL2 := hsum_repr.unique hfin_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, he, v]
      exact heqL2
    rw [hu_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let bas : Module.Basis (ν ⁻¹' {r}) ℂ (Module.End.eigenspace L (r : ℂ)) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bas, Nat.card_eq_fintype_card]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem ker_chiralLaplacianPos_eq (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    Module.End.eigenspace
        (chiralLaplacianPos (complexifyLinearMap D.1)
          (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) 0 =
      LinearMap.ker (complexifyLinearMap D.1) := by
  ext s
  rw [Module.End.mem_eigenspace_iff, zero_smul, LinearMap.mem_ker]
  constructor
  · intro h
    have h0 : FrmW.complexInner (complexifyLinearMap D.1 s) (complexifyLinearMap D.1 s) = 0 := by
      rw [← complexInner_laplacianPos_left FrmV FrmW D s s]
      have hlap : complexifyLinearMap (laplacianPos FrmV FrmW D).1 s = 0 := by
        have h1 : complexifyLinearMap (laplacianPos FrmV FrmW D).1 s =
            chiralLaplacianPos (complexifyLinearMap D.1)
              (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) s :=
          Complexification.ext (by simp [laplacianPos_apply, complexifyLinearMap_re])
            (by simp [laplacianPos_apply, complexifyLinearMap_im])
        rw [h1, h]
      rw [hlap, ← inner_toBundleL2_eq_complexInner, map_zero, inner_zero_left]
    exact (FrmW.complexInner_self_eq_zero_iff _).1 h0
  · intro h
    simp [chiralLaplacianPos_apply, h]

/-- **McKean–Singer resolvent trace identity**: for `N = 2(n + 1)` and any `λ > 0`, the complexified
analytical index equals `λ^N (Tr((Δ₁ + λ)^{-N}) - Tr((Δ₂ + λ)^{-N}))`. -/
theorem index_complexify_eq_resolvent_supertrace (FrmV : BundleFraming A F V rV)
    (FrmW : BundleFraming A G W rW) {d : ℕ} (hd : 1 ≤ d)
    {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D)
    {κ₁ κ₂ : Type*}
    (b₁ : HilbertBasis κ₁ ℂ (BundleL2 FrmV)) (e₁ : κ₁ → ComplexSection I F V) (ν₁ : κ₁ → ℝ)
    (he₁ : ∀ k, toBundleL2 FrmV (e₁ k) = b₁ k) (hν₁ : ∀ k, 0 ≤ ν₁ k)
    (heig₁ : ∀ k, complexifyLinearMap (laplacianPos FrmV FrmW D).1 (e₁ k) = (ν₁ k : ℂ) • e₁ k)
    (hsum₁ : ∀ {lam : ℝ} (_ : 0 < lam),
      Summable (fun k : κ₁ ↦ ((ν₁ k + lam)⁻¹ : ℝ) ^ (2 * (n + 1))))
    (b₂ : HilbertBasis κ₂ ℂ (BundleL2 FrmW)) (e₂ : κ₂ → ComplexSection I G W) (ν₂ : κ₂ → ℝ)
    (he₂ : ∀ k, toBundleL2 FrmW (e₂ k) = b₂ k) (hν₂ : ∀ k, 0 ≤ ν₂ k)
    (heig₂ : ∀ k, complexifyLinearMap
        (laplacianPos FrmW FrmV (formalAdjoint FrmV FrmW D)).1 (e₂ k) = (ν₂ k : ℂ) • e₂ k)
    (hsum₂ : ∀ {lam : ℝ} (_ : 0 < lam),
      Summable (fun k : κ₂ ↦ ((ν₂ k + lam)⁻¹ : ℝ) ^ (2 * (n + 1))))
    {lam : ℝ} (hlam : 0 < lam) :
    ((LinearMap.index (complexifyLinearMap D.1) : ℤ) : ℂ) =
      ((lam ^ (2 * (n + 1)) : ℝ) : ℂ) *
        ((∑' k₁ : κ₁, (((ν₁ k₁ + lam : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹) -
          (∑' k₂ : κ₂, (((ν₂ k₂ + lam : ℝ) : ℂ) ^ (2 * (n + 1)))⁻¹)) := by
  set N : ℕ := 2 * (n + 1)
  have hswap : chiralLaplacianPos (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)
        (complexifyLinearMap (formalAdjoint FrmW FrmV (formalAdjoint FrmV FrmW D)).1) =
      chiralLaplacianNeg (complexifyLinearMap D.1)
        (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) := by
    apply LinearMap.ext
    intro s
    apply Complexification.ext <;>
      simp [chiralLaplacianPos_apply, chiralLaplacianNeg_apply, formalAdjoint_formalAdjoint]
  have hcard₁ : ∀ r : ℝ, Finite (ν₁ ⁻¹' {r}) ∧
      Nat.card (ν₁ ⁻¹' {r}) =
        Module.finrank ℂ (Module.End.eigenspace
          (chiralLaplacianPos (complexifyLinearMap D.1)
            (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) (r : ℂ)) :=
    fun r ↦ finrank_eigenspace_laplacianPos_eq_ncard FrmV FrmW b₁ e₁ ν₁ he₁ hν₁ heig₁
      (hsum₁ zero_lt_one) r
  have hcard₂ : ∀ r : ℝ, Finite (ν₂ ⁻¹' {r}) ∧
      Nat.card (ν₂ ⁻¹' {r}) =
        Module.finrank ℂ (Module.End.eigenspace
          (chiralLaplacianNeg (complexifyLinearMap D.1)
            (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) (r : ℂ)) := fun r ↦ by
    have h := finrank_eigenspace_laplacianPos_eq_ncard FrmW FrmV b₂ e₂ ν₂ he₂ hν₂ heig₂
      (hsum₂ zero_lt_one) r
    rwa [hswap] at h
  obtain ⟨hf1_eq, hf1_sum⟩ :=
    tsum_fiberwise_real ν₁ lam N hν₁ hlam (fun r ↦ (hcard₁ r).1) (hsum₁ hlam)
  obtain ⟨hf2_eq, hf2_sum⟩ :=
    tsum_fiberwise_real ν₂ lam N hν₂ hlam (fun r ↦ (hcard₂ r).1) (hsum₂ hlam)
  have hreal_sub : (∑' k₁ : κ₁, ((ν₁ k₁ + lam)⁻¹ : ℝ) ^ N) -
      (∑' k₂ : κ₂, ((ν₂ k₂ + lam)⁻¹ : ℝ) ^ N) =
      (((Module.finrank ℂ (LinearMap.ker (complexifyLinearMap D.1)) : ℤ) -
        (Module.finrank ℂ
          (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) : ℤ) : ℤ) : ℝ) *
        (lam⁻¹ : ℝ) ^ N := by
    rw [hf1_eq, hf2_eq, ← hf1_sum.tsum_sub hf2_sum]
    have hzero_ne : ∀ r : ℝ, r ≠ 0 →
        (Nat.card (ν₁ ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N -
          (Nat.card (ν₂ ⁻¹' {r}) : ℝ) * ((r + lam)⁻¹ : ℝ) ^ N = 0 := fun r hr ↦ by
      have heq_card : Nat.card (ν₁ ⁻¹' {r}) = Nat.card (ν₂ ⁻¹' {r}) := by
        rw [(hcard₁ r).2, (hcard₂ r).2]
        exact finrank_eigenspace_chiralLaplacianPos_eq (complexifyLinearMap D.1)
          (complexifyLinearMap (formalAdjoint FrmV FrmW D).1) (Complex.ofReal_ne_zero.2 hr)
      rw [heq_card, sub_self]
    rw [tsum_eq_single (0 : ℝ) hzero_ne, zero_add]
    have hker1 : Nat.card (ν₁ ⁻¹' {0}) =
        Module.finrank ℂ (LinearMap.ker (complexifyLinearMap D.1)) := by
      rw [(hcard₁ 0).2, Complex.ofReal_zero, ker_chiralLaplacianPos_eq FrmV FrmW D]
    have hker2 : Nat.card (ν₂ ⁻¹' {0}) =
        Module.finrank ℂ (LinearMap.ker (complexifyLinearMap (formalAdjoint FrmV FrmW D).1)) := by
      rw [(hcard₂ 0).2, Complex.ofReal_zero, ← hswap,
        ker_chiralLaplacianPos_eq FrmW FrmV (formalAdjoint FrmV FrmW D)]
    rw [hker1, hker2]
    push_cast
    ring
  have hcast₁ : (∑' k₁ : κ₁, (((ν₁ k₁ + lam : ℝ) : ℂ) ^ N)⁻¹) =
      ((∑' k₁ : κ₁, ((ν₁ k₁ + lam)⁻¹ : ℝ) ^ N : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow]
  have hcast₂ : (∑' k₂ : κ₂, (((ν₂ k₂ + lam : ℝ) : ℂ) ^ N)⁻¹) =
      ((∑' k₂ : κ₂, ((ν₂ k₂ + lam)⁻¹ : ℝ) ^ N : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_pow, Complex.ofReal_inv, inv_pow]
  rw [index_complexify_eq_sub_finrank FrmV FrmW hd hD, hcast₁, hcast₂, ← Complex.ofReal_sub,
    hreal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_intCast]
  congr 1
  rw [inv_pow, mul_comm (lam ^ N), mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hlam.ne'), mul_one]

end ResolventSection

end TauCeti
