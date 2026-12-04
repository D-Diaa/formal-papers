module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior-Power Operator Norms and Horn–Weyl Singular-Value Inequalities

This module establishes the exact operator norm formula for the `k`-th exterior power of a
linear endomorphism on a finite-dimensional real inner product space, together with the Horn–Weyl
multiplicative and log-subadditive inequalities for partial products of singular values and
continuity of the exterior-power map.

## Main results

- `Dynamics.LivsicOseledetsBSG.norm_exteriorPowerMap_eq_prod_singularValues`: operator norm of
  `⋀^k L` equals `∏ i < k, σ_i(L)`.
- `Dynamics.LivsicOseledetsBSG.exteriorPower_singularValue_submultiplicative` and
  `Dynamics.LivsicOseledetsBSG.exteriorPower_singularValue_subadditive`: Horn–Weyl
  submultiplicativity and log-subadditivity of partial products of singular values.
- `Dynamics.LivsicOseledetsBSG.abs_det_eq_prod_singularValues`,
  `Dynamics.LivsicOseledetsBSG.singularValue_bounds_of_equiv`,
  `Dynamics.LivsicOseledetsBSG.abs_log_singularValue_le_posLog`, and
  `Dynamics.LivsicOseledetsBSG.continuous_exteriorPowerMap_toCLM`.
-/

public section

namespace Dynamics.LivsicOseledetsBSG

open scoped Topology BigOperators RealInnerProductSpace

private theorem exteriorPower_map_linearIsometryEquiv_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (k : ℕ) (U : V ≃ₗᵢ[ℝ] V) (x : ⋀[ℝ]^k V) :
    ‖exteriorPower.map k U.toLinearMap x‖ = ‖x‖ := by
  have hsq : ‖exteriorPower.map k U.toLinearMap x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact exteriorPower.inner_map_map U.toLinearIsometry x x
  nlinarith [norm_nonneg (exteriorPower.map k U.toLinearMap x), norm_nonneg x]

private theorem norm_exteriorPowerMap_diagonal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d k : ℕ} (hk : k ≤ d) (e : OrthonormalBasis (Fin d) ℝ V)
    (σ : ℕ → ℝ) (hσ_nonneg : ∀ i, 0 ≤ σ i) (hσ_anti : Antitone σ) :
    let D := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun i : Fin d ↦ σ i)
    ‖(exteriorPower.map k D).toContinuousLinearMap‖ = ∏ i ∈ Finset.range k, σ i := by
  intro D
  let b : OrthonormalBasis (Set.powersetCard (Fin d) k) ℝ (⋀[ℝ]^k V) := e.exteriorPower k
  let μ : Set.powersetCard (Fin d) k → ℝ := fun s ↦
    ∏ j : Fin k, σ (Set.powersetCard.ofFinEmbEquiv.symm s j)
  have hD_basis : ∀ s, exteriorPower.map k D (b s) = μ s • b s := by
    intro s
    have hbs : b s = exteriorPower.ιMulti_family ℝ k e s := by
      change (e.exteriorPower k).toBasis s = _
      rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]; rfl
    rw [hbs]
    have hcomp := congrFun (exteriorPower.map_comp_ιMulti_family (R := ℝ) (n := k) e D) s
    change exteriorPower.map k D (exteriorPower.ιMulti_family ℝ k e s) =
      exteriorPower.ιMulti_family ℝ k (D ∘ e) s at hcomp
    rw [hcomp]
    have hDe : ∀ j : Fin k, D (e (Set.powersetCard.ofFinEmbEquiv.symm s j)) =
        σ (Set.powersetCard.ofFinEmbEquiv.symm s j) • e (Set.powersetCard.ofFinEmbEquiv.symm s j) :=
      fun j ↦ Matrix.toLin_diagonal_apply_self e (fun i : Fin d ↦ σ i) _
    change exteriorPower.ιMulti ℝ k (fun j : Fin k ↦ D (e _)) = _
    simp_rw [hDe]
    exact (exteriorPower.ιMulti ℝ k).toMultilinearMap.map_smul_univ _ _
  have hμ_le : ∀ s, μ s ≤ ∏ i ∈ Finset.range k, σ i := by
    intro s; let f : Fin k ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
    have hsm : StrictMono (fun i : ℕ ↦ if h : i < k then (f ⟨i, h⟩ : ℕ) else d + i) := by
      intro a b hab; by_cases ha : a < k <;> by_cases hb : b < k
      · simp only [ha, hb, ↓reduceDIte]
        exact f.strictMono (show (⟨a, ha⟩ : Fin k) < ⟨b, hb⟩ from hab)
      · simp only [ha, hb, ↓reduceDIte]; have := (f ⟨a, ha⟩).2; omega
      · omega
      · simp only [ha, hb, ↓reduceDIte]; omega
    rw [← Fin.prod_univ_eq_prod_range]; dsimp only [μ]; gcongr with j _
    · exact fun _ _ ↦ hσ_nonneg _
    · exact hσ_anti (by simpa [j.2] using hsm.id_le j.1)
  have hM_nn : 0 ≤ ∏ i ∈ Finset.range k, σ i := Finset.prod_nonneg fun i _ ↦ hσ_nonneg i
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x ↦ ?_
    have hDx : exteriorPower.map k D x = ∑ s, (μ s * b.repr x s) • b s := by
      conv_lhs => rw [← b.sum_repr x]; rw [map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, hD_basis s, smul_smul, mul_comm]
    have hsq : ‖(exteriorPower.map k D).toContinuousLinearMap x‖ ^ 2 ≤
        (∏ i ∈ Finset.range k, σ i) ^ 2 * ‖x‖ ^ 2 := by
      change ‖exteriorPower.map k D x‖ ^ 2 ≤ _
      have hrepr : ∀ s, b.repr (exteriorPower.map k D x) s = μ s * b.repr x s := fun s ↦ by
        rw [hDx, map_sum]; simp [b.repr_self, Pi.single_apply]
      rw [← b.repr.norm_map (exteriorPower.map k D x), ← b.repr.norm_map x,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hrepr s, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hμ_nn : 0 ≤ μ s := Finset.prod_nonneg fun j _ ↦ hσ_nonneg _
      exact mul_le_mul_of_nonneg_right (by nlinarith [hμ_le s]) (sq_nonneg _)
    nlinarith [norm_nonneg ((exteriorPower.map k D).toContinuousLinearMap x),
      mul_nonneg hM_nn (norm_nonneg x)]
  · let s₀ : Set.powersetCard (Fin d) k := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb hk)
    have h1 := ContinuousLinearMap.le_opNorm (exteriorPower.map k D).toContinuousLinearMap (b s₀)
    have happly : (exteriorPower.map k D).toContinuousLinearMap (b s₀) =
        (∏ i ∈ Finset.range k, σ i) • b s₀ := by
      change exteriorPower.map k D (b s₀) = _; rw [hD_basis s₀]; congr 1
      rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun j _ ↦ by simp [s₀]
    rw [happly, norm_smul, b.orthonormal.1 s₀, mul_one, mul_one, Real.norm_of_nonneg hM_nn] at h1
    exact h1

/-- Exact operator norm formula for the `k`-th exterior power of a linear endomorphism on a
finite-dimensional real inner product space: it equals the product of the top `k` singular values.
-/
theorem norm_exteriorPowerMap_eq_prod_singularValues
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) {k : ℕ} (hk : k ≤ Module.finrank ℝ V) :
    ‖(exteriorPower.map k L).toContinuousLinearMap‖ =
      ∏ i ∈ Finset.range k, L.singularValues i := by
  let e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
  obtain ⟨U, W, hUW⟩ := L.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  let D := Matrix.toLin e.toBasis e.toBasis
    (Matrix.diagonal fun i : Fin (Module.finrank ℝ V) ↦ (L.singularValues i : ℝ))
  have hmap : exteriorPower.map k L =
      exteriorPower.map k (U : V →ₗ[ℝ] V) ∘ₗ
        (exteriorPower.map k D ∘ₗ exteriorPower.map k (W : V →ₗ[ℝ] V)) := by
    rw [hUW, exteriorPower.map_comp, exteriorPower.map_comp]; rfl
  have hnorm_eq : ‖(exteriorPower.map k L).toContinuousLinearMap‖ =
      ‖(exteriorPower.map k D).toContinuousLinearMap‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (exteriorPower.map k D).toContinuousLinearMap) fun x ↦ ?_
      change ‖exteriorPower.map k L x‖ ≤ _; rw [hmap]
      change ‖exteriorPower.map k U.toLinearMap _‖ ≤ _
      rw [exteriorPower_map_linearIsometryEquiv_norm k U]
      calc ‖(exteriorPower.map k D).toContinuousLinearMap (exteriorPower.map k W.toLinearMap x)‖
          ≤ ‖(exteriorPower.map k D).toContinuousLinearMap‖ *
              ‖exteriorPower.map k W.toLinearMap x‖ :=
            ContinuousLinearMap.le_opNorm (exteriorPower.map k D).toContinuousLinearMap _
        _ = ‖(exteriorPower.map k D).toContinuousLinearMap‖ * ‖x‖ := by
            rw [exteriorPower_map_linearIsometryEquiv_norm k W]
    · refine ContinuousLinearMap.opNorm_le_bound _
        (norm_nonneg (exteriorPower.map k L).toContinuousLinearMap) fun y ↦ ?_
      let x := exteriorPower.map k W.symm.toLinearMap y
      have hWx : exteriorPower.map k W.toLinearMap x = y := by
        dsimp only [x]; rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
        have : W.toLinearMap ∘ₗ W.symm.toLinearMap = LinearMap.id := by ext z; simp
        rw [this, exteriorPower.map_id, LinearMap.id_apply]
      have hLy : ‖(exteriorPower.map k L).toContinuousLinearMap x‖ =
          ‖(exteriorPower.map k D).toContinuousLinearMap y‖ := by
        change ‖exteriorPower.map k L x‖ = ‖exteriorPower.map k D y‖; rw [hmap]
        change ‖exteriorPower.map k U.toLinearMap
          (exteriorPower.map k D (exteriorPower.map k W.toLinearMap x))‖ = _
        rw [hWx, exteriorPower_map_linearIsometryEquiv_norm k U]
      calc ‖(exteriorPower.map k D).toContinuousLinearMap y‖
          = ‖(exteriorPower.map k L).toContinuousLinearMap x‖ := hLy.symm
        _ ≤ ‖(exteriorPower.map k L).toContinuousLinearMap‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm (exteriorPower.map k L).toContinuousLinearMap x
        _ = ‖(exteriorPower.map k L).toContinuousLinearMap‖ * ‖y‖ := by
            rw [exteriorPower_map_linearIsometryEquiv_norm k W.symm]
  rw [hnorm_eq]
  exact norm_exteriorPowerMap_diagonal hk e (fun i ↦ L.singularValues i)
    L.singularValues_nonneg L.singularValues_antitone

/-- Horn–Weyl submultiplicativity of partial products of singular values via exterior powers. -/
theorem exteriorPower_singularValue_submultiplicative
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L₁ L₂ : V →ₗ[ℝ] V) {k : ℕ} (hk : k ≤ Module.finrank ℝ V) :
    ∏ i ∈ Finset.range k, (L₂ ∘ₗ L₁).singularValues i ≤
      (∏ i ∈ Finset.range k, L₂.singularValues i) *
        ∏ i ∈ Finset.range k, L₁.singularValues i := by
  rw [← norm_exteriorPowerMap_eq_prod_singularValues (L₂ ∘ₗ L₁) hk,
    ← norm_exteriorPowerMap_eq_prod_singularValues L₂ hk,
    ← norm_exteriorPowerMap_eq_prod_singularValues L₁ hk]
  have hcomp : (exteriorPower.map k (L₂ ∘ₗ L₁)).toContinuousLinearMap =
      (exteriorPower.map k L₂).toContinuousLinearMap.comp
        (exteriorPower.map k L₁).toContinuousLinearMap := by ext x; simp [exteriorPower.map_comp]
  rw [hcomp]; exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Horn–Weyl log-subadditivity of partial sums of log singular values for injective linear
endomorphisms on a finite-dimensional real inner product space. -/
theorem exteriorPower_singularValue_subadditive
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L₁ L₂ : V →ₗ[ℝ] V} (hL₁ : Function.Injective L₁) (hL₂ : Function.Injective L₂)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ V) :
    ∑ i ∈ Finset.range k, Real.log ((L₂ ∘ₗ L₁).singularValues i) ≤
      (∑ i ∈ Finset.range k, Real.log (L₂.singularValues i)) +
        ∑ i ∈ Finset.range k, Real.log (L₁.singularValues i) := by
  have hp : ∀ (L : V →ₗ[ℝ] V), Function.Injective L →
      ∀ i ∈ Finset.range k, 0 < L.singularValues i :=
    fun L hL i hi ↦ (L.injective_iff_forall_lt_finrank_singularValues_pos.mp hL) i
      (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
  have hcomp_inj : Function.Injective (L₂ ∘ₗ L₁) := hL₂.comp hL₁
  rw [← Real.log_prod (fun i hi ↦ (hp (L₂ ∘ₗ L₁) hcomp_inj i hi).ne'),
    ← Real.log_prod (fun i hi ↦ (hp L₂ hL₂ i hi).ne'),
    ← Real.log_prod (fun i hi ↦ (hp L₁ hL₁ i hi).ne'),
    ← Real.log_mul (Finset.prod_pos (hp L₂ hL₂)).ne' (Finset.prod_pos (hp L₁ hL₁)).ne']
  exact Real.log_le_log (Finset.prod_pos (hp (L₂ ∘ₗ L₁) hcomp_inj))
    (exteriorPower_singularValue_submultiplicative L₁ L₂ hk)

/-- The absolute value of the determinant equals the product of all singular values. -/
theorem abs_det_eq_prod_singularValues
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] V) :
    |LinearMap.det L| = ∏ i ∈ Finset.range (Module.finrank ℝ V), L.singularValues i := by
  rw [← L.normDet_eq_abs_det, L.normDet_eq_prod_singularValues]

/-- Two-sided operator-norm bounds on every singular value of a continuous linear equivalence. -/
theorem singularValue_bounds_of_equiv
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃L[ℝ] V) {i : ℕ} (hi : i < Module.finrank ℝ V) :
    1 ≤ ‖(e : V →L[ℝ] V)‖ * ‖(e.symm : V →L[ℝ] V)‖ ∧
    ‖(e.symm : V →L[ℝ] V)‖⁻¹ ≤ (e : V →ₗ[ℝ] V).singularValues i ∧
    (e : V →ₗ[ℝ] V).singularValues i ≤ ‖(e : V →L[ℝ] V)‖ := by
  let L : V →ₗ[ℝ] V := (e : V →ₗ[ℝ] V)
  let b := L.rightSingularBasis
  let idx : Fin (Module.finrank ℝ V) := ⟨i, hi⟩
  have hbn : ‖b idx‖ = 1 := b.orthonormal.1 idx
  have hsv : ‖(e : V →L[ℝ] V) (b idx)‖ = L.singularValues i := by
    simpa [L] using L.norm_apply_rightSingularBasis idx
  have hup : L.singularValues i ≤ ‖(e : V →L[ℝ] V)‖ := by
    calc L.singularValues i = ‖(e : V →L[ℝ] V) (b idx)‖ := hsv.symm
      _ ≤ ‖(e : V →L[ℝ] V)‖ * ‖b idx‖ := (e : V →L[ℝ] V).le_opNorm _
      _ = ‖(e : V →L[ℝ] V)‖ := by rw [hbn, mul_one]
  have h1 : 1 ≤ ‖(e.symm : V →L[ℝ] V)‖ * L.singularValues i := by
    calc (1 : ℝ) = ‖b idx‖ := hbn.symm
      _ = ‖(e.symm : V →L[ℝ] V) ((e : V →L[ℝ] V) (b idx))‖ := by simp
      _ ≤ ‖(e.symm : V →L[ℝ] V)‖ * ‖(e : V →L[ℝ] V) (b idx)‖ := (e.symm : V →L[ℝ] V).le_opNorm _
      _ = ‖(e.symm : V →L[ℝ] V)‖ * L.singularValues i := by rw [hsv]
  have hspos : 0 < ‖(e.symm : V →L[ℝ] V)‖ := by
    by_contra h0; have he0 : ‖(e.symm : V →L[ℝ] V)‖ = 0 :=
      le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [he0, zero_mul] at h1; linarith
  exact ⟨h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hup (norm_nonneg _)),
    (inv_le_iff_one_le_mul₀ hspos).mpr (by rw [mul_comm]; exact h1), hup⟩

/-- Log-singular-value bound for continuous linear equivalences via `Real.posLog`. -/
theorem abs_log_singularValue_le_posLog
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] (e : V ≃L[ℝ] V) {i : ℕ} (hi : i < Module.finrank ℝ V) :
    |Real.log ((e : V →ₗ[ℝ] V).singularValues i)| ≤
      Real.posLog ‖(e : V →L[ℝ] V)‖ + Real.posLog ‖(e.symm : V →L[ℝ] V)‖ := by
  obtain ⟨_, hlo, hhi⟩ := singularValue_bounds_of_equiv e hi
  have hsv_pos : 0 < (e : V →ₗ[ℝ] V).singularValues i :=
    (e : V →ₗ[ℝ] V).injective_iff_forall_lt_finrank_singularValues_pos.mp e.injective i hi
  have hsymm_pos : 0 < ‖(e.symm : V →L[ℝ] V)‖ := e.norm_symm_pos
  have hle_posLog : ∀ x : ℝ, Real.log x ≤ Real.posLog x := fun x ↦ by
    rw [Real.posLog_def]; exact le_max_right 0 (Real.log x)
  have hpos_le : Real.log ((e : V →ₗ[ℝ] V).singularValues i) ≤ Real.posLog ‖(e : V →L[ℝ] V)‖ :=
    (Real.log_le_log hsv_pos hhi).trans (hle_posLog ‖(e : V →L[ℝ] V)‖)
  have hneg_le : -Real.log ((e : V →ₗ[ℝ] V).singularValues i) ≤
      Real.posLog ‖(e.symm : V →L[ℝ] V)‖ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr hsv_pos) ((inv_le_inv₀ hsv_pos (inv_pos.mpr hsymm_pos)).mpr
      hlo |>.trans_eq (inv_inv _))).trans (hle_posLog ‖(e.symm : V →L[ℝ] V)‖)
  rw [abs_le]
  exact ⟨by linarith [Real.posLog_nonneg (x := ‖(e : V →L[ℝ] V)‖)],
    by linarith [Real.posLog_nonneg (x := ‖(e.symm : V →L[ℝ] V)‖)]⟩

private lemma continuous_finset_sum_local {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact continuous_add.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma continuous_finset_prod_local {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [CommMonoid M] [ContinuousMul M]
    (s : Finset ι) (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact continuous_mul.comp ((hf i (Finset.mem_insert_self i s)).prodMk
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Continuity of `L ↦ (exteriorPower.map k L).toContinuousLinearMap` on finite-dimensional
real inner product spaces. -/
theorem continuous_exteriorPowerMap_toCLM
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (k : ℕ) :
    Continuous (fun L : V →L[ℝ] V ↦ (exteriorPower.map k (L : V →ₗ[ℝ] V)).toContinuousLinearMap)
      := by
  let b := stdOrthonormalBasis ℝ V
  let ι := Set.powersetCard (Fin (Module.finrank ℝ V)) k
  let b_ext : OrthonormalBasis ι ℝ (⋀[ℝ]^k V) := b.exteriorPower k
  let coeff : ι → (⋀[ℝ]^k V →L[ℝ] ℝ) := fun s ↦
    (EuclideanSpace.proj s).comp (b_ext.repr : (⋀[ℝ]^k V) →L[ℝ] EuclideanSpace ℝ ι)
  have hcont_eval : ∀ s : ι,
      Continuous (fun L : V →L[ℝ] V ↦ exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s)) := fun s ↦ by
    let f : Fin k → Fin (Module.finrank ℝ V) := fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j
    have hfun : (fun L : V →L[ℝ] V ↦ exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s)) =
        fun L ↦ ∑ φ : Fin k → Fin (Module.finrank ℝ V),
          (∏ j : Fin k, b.repr (L (b (f j))) (φ j)) •
            exteriorPower.ιMulti ℝ k (fun j ↦ b (φ j)) := by
      funext L
      have hbs : b_ext s = exteriorPower.ιMulti_family ℝ k b s := by
        change (b.exteriorPower k).toBasis s = _
        rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]; rfl
      have hcomp := congrFun
        (exteriorPower.map_comp_ιMulti_family (R := ℝ) (n := k) b (L : V →ₗ[ℝ] V)) s
      change exteriorPower.map k (L : V →ₗ[ℝ] V) (exteriorPower.ιMulti_family ℝ k b s) =
        exteriorPower.ιMulti_family ℝ k ((L : V →ₗ[ℝ] V) ∘ b) s at hcomp
      rw [hbs, hcomp]
      change exteriorPower.ιMulti ℝ k (fun j : Fin k ↦ L (b (f j))) = _
      have hlin : (fun j : Fin k ↦ L (b (f j))) = fun j : Fin k ↦
          ∑ c : Fin (Module.finrank ℝ V), b.repr (L (b (f j))) c • b c :=
        funext fun j ↦ (b.sum_repr (L (b (f j)))).symm
      rw [hlin]
      change (exteriorPower.ιMulti ℝ k).toMultilinearMap
        (fun j : Fin k ↦ ∑ c : Fin (Module.finrank ℝ V), b.repr (L (b (f j))) c • b c) = _
      rw [MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      exact (exteriorPower.ιMulti ℝ k).toMultilinearMap.map_smul_univ _ _
    rw [hfun]
    refine continuous_finset_sum_local Finset.univ (fun (φ : Fin k → Fin (Module.finrank ℝ V))
      (L : V →L[ℝ] V) ↦ (∏ j : Fin k, b.repr (L (b (f j))) (φ j)) •
        exteriorPower.ιMulti ℝ k (fun j ↦ b (φ j))) fun φ _ ↦ ?_
    refine continuous_smul.comp ((continuous_finset_prod_local Finset.univ
      (fun j (L : V →L[ℝ] V) ↦ b.repr (L (b (f j))) (φ j)) fun j _ ↦ ?_).prodMk
      continuous_const)
    exact (EuclideanSpace.proj (φ j)).continuous.comp
      (b.repr.continuous.comp (ContinuousLinearMap.apply ℝ V (b (f j))).continuous)
  have heq : (fun L : V →L[ℝ] V ↦ (exteriorPower.map k (L : V →ₗ[ℝ] V)).toContinuousLinearMap) =
      fun L : V →L[ℝ] V ↦ ∑ s : ι,
        (coeff s).smulRight (exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s)) := by
    funext L
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hsum : x = ∑ s, b_ext.repr x s • b_ext s := (b_ext.sum_repr x).symm
    conv_lhs => rw [hsum]
    have hx : (∑ s : ι, (coeff s).smulRight (exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s))) x =
        ∑ s : ι, b_ext.repr x s • exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s) := by
      simp [coeff]
    rw [hx]
    change exteriorPower.map k (L : V →ₗ[ℝ] V) (∑ s, b_ext.repr x s • b_ext s) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _
  rw [heq]
  exact continuous_finset_sum_local Finset.univ (fun s (L : V →L[ℝ] V) ↦
    (coeff s).smulRight (exteriorPower.map k (L : V →ₗ[ℝ] V) (b_ext s))) fun s _ ↦
    (ContinuousLinearMap.smulRightL ℝ (⋀[ℝ]^k V) (⋀[ℝ]^k V) (coeff s)).continuous.comp
      (hcont_eval s)

end Dynamics.LivsicOseledetsBSG
