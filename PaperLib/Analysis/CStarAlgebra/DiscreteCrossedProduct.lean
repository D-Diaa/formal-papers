module

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.Cutoff
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Regular
public import TauCeti.Analysis.CStarAlgebra.Action.Ideal
public import TauCeti.MeasureTheory.Measure.Count.Topology

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Map
import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Discrete
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Expectation
import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Fourier
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.MapCLM
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Discrete Reduced Crossed Products and Translation Imprimitivity

This module defines the canonical discrete reduced crossed product $A \rtimes_{\alpha, r} G$ for a
point-norm continuous action $\alpha$ of a discrete group $G$ on a complex $C^*$-algebra $A$
(endowing $G$ internally with its discrete Borel $\sigma$-algebra so public signatures require no
`MeasurableSpace G` or `BorelSpace G` hypotheses), proves Brown--Ozawa Theorem 4.1.5 on
representation independence of the reduced norm, establishes functoriality and closed invariant
ideal embeddings, and proves Green's discrete Stone--von Neumann imprimitivity isomorphism
$C_0(G) \rtimes_r G \simeq_* \mathcal{K}(\ell^2(G))$.

## Main declarations

- `CStarAlgebra.DiscreteReducedCrossedProduct`: canonical $A \rtimes_{\alpha, r} G$ carrier with
  `NonUnitalCStarAlgebra`, `PartialOrder`, and `StarOrderedRing` instances.
- `CStarAlgebra.DiscreteReducedCrossedProduct.ofSingle`: generators $a u_g$, algebraic/norm
  relations (`ofSingle_*`, `mul_ofSingle`, `star_ofSingle`, `norm_ofSingle`), density
  (`dense_span_ofSingle`, `induction_on_ofSingle`), and extensionality (`*_ext_ofSingle`).
- `CStarAlgebra.norm_regular_eq_of_injective`: Brown--Ozawa Theorem 4.1.5 on representation
  independence of the discrete reduced norm.
- `CStarAlgebra.DiscreteReducedCrossedProduct.toDiscreteRegular`: regular representation on
  $\ell^2(G, H)$, pointwise formulas, and faithfulness (`norm_/isometry_/injective_*`).
- `CStarAlgebra.DiscreteReducedCrossedProduct.map` and `idealOfInvariant`: functoriality, closed
  invariant ideal embeddings (`idealOfInvariantEquiv`), and quotient annihilation.
- `CStarAlgebra.DiscreteReducedCrossedProduct.greenImprimitivityEquiv`: Green's discrete
  Stone--von Neumann isomorphism $C_0(G) \rtimes_r G \simeq_* \mathcal{K}(\ell^2(G))$.
-/

public section

namespace CStarAlgebra

open MeasureTheory TauCeti TauCeti.CStarAction
open scoped CompactlySupported CStarAlgebra InnerProductSpace Topology ZeroAtInfty

section BrownOzawa

private noncomputable def conjStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun T := (e.toContinuousLinearEquiv : H₁ →L[ℂ] H₂) ∘L T ∘L
    (e.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁)
  invFun S := (e.symm.toContinuousLinearEquiv : H₂ →L[ℂ] H₁) ∘L S ∘L
    (e.toContinuousLinearEquiv : H₁ →L[ℂ] H₂)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_star' T := ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ by
    symm; rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change ⟪e (T (e.symm z)), y⟫_ℂ = ⟪z, e ((star T) (e.symm y))⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint]
    conv_lhs =>
      rw [← e.apply_symm_apply y, e.inner_map_map, ← ContinuousLinearMap.adjoint_inner_right,
        ← e.inner_map_map, e.apply_symm_apply]

private theorem norm_conjStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) : ‖conjStarAlgEquiv e T‖ = ‖T‖ :=
  NonUnitalStarAlgHom.norm_map (conjStarAlgEquiv e).toNonUnitalStarAlgHom
    (conjStarAlgEquiv e).injective T

private noncomputable def singletonIndicatorLI {G H : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : G) : H →ₗᵢ[ℂ] Lp H 2 (Measure.count : Measure G) where
  toFun v := indicatorConstLp 2 (measurableSet_singleton g) (by simp) v
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' c v := indicatorConstLp_smul (measurableSet_singleton g) (by simp) c v
  norm_map' v := by
    change ‖indicatorConstLp 2 (measurableSet_singleton g) (μ := (Measure.count : Measure G))
      (by simp) v‖ = ‖v‖
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]; simp [Measure.real_def]

private theorem singletonIndicatorLI_apply {G H : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g : G) (v : H) :
    singletonIndicatorLI g v = indicatorConstLp 2 (measurableSet_singleton g) (by simp) v := rfl

private theorem orthogonalFamily_singletonIndicatorLI (G H : Type*) [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    OrthogonalFamily ℂ (fun _ : G ↦ H) (singletonIndicatorLI (G := G) (H := H)) := by
  intro i j hij x y
  change ⟪indicatorConstLp 2 (measurableSet_singleton i) (μ := (Measure.count : Measure G))
      (by simp) x, indicatorConstLp 2 (measurableSet_singleton j)
      (μ := (Measure.count : Measure G)) (by simp) y⟫_ℂ = 0
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, integral_singleton]
  have hy := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (μ := Measure.count) (p := 2)
    (hs := measurableSet_singleton j) (hμs := by simp) (c := y)) i
  simp [Measure.real_def, hy, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hij)]

private theorem isHilbertSum_singletonIndicatorLI (G H : Type*) [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsHilbertSum ℂ (fun _ : G ↦ H) (singletonIndicatorLI (G := G) (H := H)) := by
  refine IsHilbertSum.mk (orthogonalFamily_singletonIndicatorLI G H) ?_
  let K : Submodule ℂ (Lp H 2 (Measure.count : Measure G)) :=
    ⨆ g : G, LinearMap.range (singletonIndicatorLI g).toLinearMap
  have hKorth : Kᗮ = ⊥ := by
    rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
    exact Lp.eq_zero_of_inner_indicatorConstLp_singleton (𝕜 := ℂ) f fun g v ↦
      (Submodule.mem_orthogonal K f).mp hf _ (Submodule.mem_iSup_of_mem g ⟨v, rfl⟩)
  exact (Submodule.topologicalClosure_eq_top_iff.mpr hKorth).ge

private noncomputable def discreteLpEquiv (G H : Type*) [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    lp (fun _ : G ↦ H) 2 ≃ₗᵢ[ℂ] Lp H 2 (Measure.count : Measure G) :=
  (isHilbertSum_singletonIndicatorLI G H).linearIsometryEquiv.symm

private theorem discreteLpEquiv_single {G H : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [DecidableEq G] (g : G) (v : H) :
    discreteLpEquiv G H (lp.single 2 g v) = singletonIndicatorLI g v :=
  (isHilbertSum_singletonIndicatorLI G H).linearIsometryEquiv_symm_apply_single v

private theorem norm_sq_lp_eq_tsum {ι E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : ι ↦ E) 2) : HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) x

private noncomputable def piLpOfMatrixCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin n, M i j (w j)
      map_add' := fun _ _ ↦ by ext; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul, Finset.smul_sum] }
    (∑ i : Fin n, ∑ j : Fin n, ‖M i j‖)
    fun w ↦ by
      let a : Fin n → ℝ := fun i ↦ (∑ j : Fin n, ‖M i j‖) * ‖w‖
      have ha : ∀ i, 0 ≤ a i := fun _ ↦ by positivity
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin n, ‖∑ j : Fin n, M i j (w j)‖ ^ 2
          ≤ ∑ i : Fin n, a i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h1 : ‖∑ j : Fin n, M i j (w j)‖ ≤ a i := (norm_sum_le _ _).trans <| by
              simp only [a, Finset.sum_mul]
              exact Finset.sum_le_sum fun j _ ↦ ((M i j).le_opNorm (w j)).trans
                (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (norm_nonneg _))
            exact sq_le_sq' (by linarith [norm_nonneg (∑ j : Fin n, M i j (w j)), ha i]) h1
        _ ≤ ∑ i : Fin n, a i * ∑ k : Fin n, a k := Finset.sum_le_sum fun i _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun k _ ↦ ha k) (Finset.mem_univ i)) (ha i)
        _ = ((∑ i : Fin n, ∑ j : Fin n, ‖M i j‖) * ‖w‖) ^ 2 := by
            rw [← Finset.sum_mul, sq]; simp [a, Finset.sum_mul]

private theorem piLpOfMatrixCLM_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H))
    (w : PiLp 2 (fun _ : Fin n ↦ H)) (i : Fin n) :
    piLpOfMatrixCLM M w i = ∑ j : Fin n, M i j (w j) := by simp [piLpOfMatrixCLM]

private noncomputable def piLpOfMatrixHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H) →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun := piLpOfMatrixCLM
  map_zero' := by ext; simp [piLpOfMatrixCLM_apply]
  map_add' _ _ := by ext; simp [piLpOfMatrixCLM_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [piLpOfMatrixCLM_apply, Finset.smul_sum]
  map_mul' M N := by
    ext w i
    have hmul : ∀ j : Fin n, (M * N) i j = ∑ k : Fin n, M i k * N k j := fun j ↦ by
      change (CStarMatrix.ofMatrix.symm (M * N)) i j = _
      rw [CStarMatrix.ofMatrix_symm_mul, Matrix.mul_apply]; rfl
    simp only [piLpOfMatrixCLM_apply, mul_apply_eq_comp, hmul, FunLike.coe_sum,
      Finset.sum_apply, map_sum]
    exact Finset.sum_comm
  map_star' M := ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply, PiLp.inner_apply]
    have hstar : ∀ i j : Fin n, (star M) i j = star (M j i) := fun i j ↦ by
      change (CStarMatrix.ofMatrix.symm (star M)) i j = _
      rw [CStarMatrix.ofMatrix_symm_star]; rfl
    simp_rw [piLpOfMatrixCLM_apply, hstar, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem piLpOfMatrixHom_injective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) :
    Function.Injective (piLpOfMatrixHom H n) := by
  intro M N hMN; refine CStarMatrix.ext fun i j ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := congrArg (fun T ↦ T (PiLp.single 2 j v : PiLp 2 (fun _ : Fin n ↦ H)) i) hMN
  simp only [piLpOfMatrixHom, NonUnitalStarAlgHom.coe_mk, piLpOfMatrixCLM_apply,
    PiLp.single_apply] at h1
  rwa [Finset.sum_eq_single j (fun _ _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ j)).elim),
    Finset.sum_eq_single j (fun _ _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ j)).elim),
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h1

private noncomputable def finEmbedLI {G H : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (s : Fin n ↪ G) :
    PiLp 2 (fun _ : Fin n ↦ H) →ₗᵢ[ℂ] Lp H 2 (Measure.count : Measure G) where
  toFun v := ∑ i : Fin n, singletonIndicatorLI (s i) (v i)
  map_add' _ _ := by simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
  norm_map' v := by
    change ‖∑ i : Fin n, singletonIndicatorLI (s i) (v i)‖ = ‖v‖
    have hsq : ‖∑ i : Fin n, singletonIndicatorLI (s i) (v i)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sum, map_sum, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, map_sum, Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq (𝕜 := ℂ), LinearIsometry.norm_map]
      · intro j _ hji
        rw [orthogonalFamily_singletonIndicatorLI G H (s.injective.ne hji) (v j) (v i), map_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem inner_finEmbedLI_integratedOperator {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (α : CStarAction G A) (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    {n : ℕ} (s : Fin n ↪ G) (f : C_c(G, A)) (w v : PiLp 2 (fun _ : Fin n ↦ H)) :
    ⟪finEmbedLI s w, (CovariantRepresentation.regular α ρ Measure.count).integratedOperator
        Measure.count f (finEmbedLI s v)⟫_ℂ =
      ⟪w, piLpOfMatrixHom H n
        ((CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ α (s i)⁻¹ (f (s i * (s j)⁻¹)))).map
          ρ) v⟫_ℂ := by
  change ⟪∑ i : Fin n, singletonIndicatorLI (s i) (w i),
    (CovariantRepresentation.regular α ρ Measure.count).integratedOperator Measure.count f
      (∑ j : Fin n, singletonIndicatorLI (s j) (v j))⟫_ℂ = _
  rw [sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = ⟪w i, piLpOfMatrixCLM _ v i⟫_ℂ
  rw [map_sum, inner_sum, piLpOfMatrixCLM_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [singletonIndicatorLI_apply, singletonIndicatorLI_apply,
    CovariantRepresentation.inner_integratedOperator_regular_single,
    CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

private theorem exists_finset_lp_approx {G H : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ξ : Lp H 2 (Measure.count : Measure G)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S₀ : Finset G, ∀ S : Finset G, S₀ ⊆ S →
      ‖ξ - ∑ g ∈ S, singletonIndicatorLI g ((discreteLpEquiv G H).symm ξ g)‖ < δ := by
  classical
  have h := (isHilbertSum_singletonIndicatorLI G H).hasSum_linearIsometryEquiv_symm
    ((discreteLpEquiv G H).symm ξ)
  change HasSum (fun g ↦ singletonIndicatorLI g ((discreteLpEquiv G H).symm ξ g))
    (discreteLpEquiv G H ((discreteLpEquiv G H).symm ξ)) at h
  rw [(discreteLpEquiv G H).apply_symm_apply ξ, HasSum,
    SummationFilter.unconditional_filter] at h
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (h.eventually (Metric.ball_mem_nhds ξ hδ))
  exact ⟨S₀, fun S hS ↦ by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hS₀ S hS⟩

private theorem norm_piLp_comp_le {G H : Type*} [NormedAddCommGroup H]
    {n : ℕ} (x : lp (fun _ : G ↦ H) 2) (s : Fin n ↪ G) :
    ‖(WithLp.equiv 2 (Fin n → H)).symm (fun i ↦ x (s i))‖ ≤ ‖x‖ := by
  classical
  have hsq : ‖(WithLp.equiv 2 (Fin n → H)).symm (fun i ↦ x (s i))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum := norm_sq_lp_eq_tsum x
    calc ∑ i : Fin n, ‖x (s i)‖ ^ 2
        = ∑ g ∈ (Finset.univ : Finset (Fin n)).map s, ‖x g‖ ^ 2 :=
          (Finset.sum_map Finset.univ s fun g ↦ ‖x g‖ ^ 2).symm
      _ ≤ ∑' g, ‖x g‖ ^ 2 := hsum.summable.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
      _ = ‖x‖ ^ 2 := hsum.tsum_eq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem norm_integratedOperator_regular_le_of_injective {G A H₁ H₂ : Type*}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (α : CStarAction G A) (ρ₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (ρ₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hρ₂ : Function.Injective ρ₂) (f : C_c(G, A)) :
    ‖(CovariantRepresentation.regular α ρ₁ Measure.count).integratedOperator
        Measure.count f‖ ≤
      ‖(CovariantRepresentation.regular α ρ₂ Measure.count).integratedOperator
        Measure.count f‖ := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (H₂ →L[ℂ] H₂) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (H₂ →L[ℂ] H₂) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (H₁ →L[ℂ] H₁) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (H₁ →L[ℂ] H₁) := CStarAlgebra.spectralOrderedRing _
  let T₁ :=
    (CovariantRepresentation.regular α ρ₁ Measure.count).integratedOperator Measure.count f
  let T₂ :=
    (CovariantRepresentation.regular α ρ₂ Measure.count).integratedOperator Measure.count f
  have hfin : ∀ {n : ℕ} (s : Fin n ↪ G) (w v : PiLp 2 (fun _ : Fin n ↦ H₁)),
      ‖⟪finEmbedLI s w, T₁ (finEmbedLI s v)⟫_ℂ‖ ≤ ‖T₂‖ * ‖w‖ * ‖v‖ := by
    intro n s w v
    let M : CStarMatrix (Fin n) (Fin n) A :=
      CStarMatrix.ofMatrix (Matrix.of fun i j ↦ α (s i)⁻¹ (f (s i * (s j)⁻¹)))
    let Phi₁ := (piLpOfMatrixHom H₁ n).comp (CStarMatrix.mapₙₐ ρ₁)
    let Phi₂ := (piLpOfMatrixHom H₂ n).comp (CStarMatrix.mapₙₐ ρ₂)
    have hPhi₂_inj : Function.Injective Phi₂ := (piLpOfMatrixHom_injective H₂ n).comp fun _ _ h ↦
      CStarMatrix.ext fun i j ↦ hρ₂ (congrArg (fun Z ↦ Z i j) h)
    have hPhi₂_le : ‖Phi₂ M‖ ≤ ‖T₂‖ :=
      ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _) fun x y hx hy ↦ by
        have hre : (⟪Phi₂ M x, y⟫_ℂ).re = (⟪finEmbedLI s y, T₂ (finEmbedLI s x)⟫_ℂ).re := by
          rw [← Complex.conj_re, inner_conj_symm]
          exact congrArg Complex.re (inner_finEmbedLI_integratedOperator α ρ₂ s f y x).symm
        change (⟪Phi₂ M x, y⟫_ℂ).re ≤ ‖T₂‖; rw [hre]
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        rw [LinearIsometry.norm_map, hy, one_mul]
        exact (T₂.le_opNorm _).trans (by rw [LinearIsometry.norm_map, hx, mul_one])
    have hPhi₁_le : ‖Phi₁ M‖ ≤ ‖T₂‖ := (NonUnitalStarAlgHom.norm_apply_le Phi₁ M).trans
      ((NonUnitalStarAlgHom.norm_map Phi₂ hPhi₂_inj M).symm ▸ hPhi₂_le)
    rw [inner_finEmbedLI_integratedOperator]; change ‖⟪w, Phi₁ M v⟫_ℂ‖ ≤ ‖T₂‖ * ‖w‖ * ‖v‖
    exact (norm_inner_le_norm _ _).trans <| by
      calc ‖w‖ * ‖Phi₁ M v‖ ≤ ‖w‖ * (‖Phi₁ M‖ * ‖v‖) := by gcongr; exact (Phi₁ M).le_opNorm v
        _ ≤ ‖w‖ * (‖T₂‖ * ‖v‖) := by gcongr
        _ = ‖T₂‖ * ‖w‖ * ‖v‖ := by ring
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _) fun ξ η hξ hη ↦
    le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (‖T₁‖ + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨S₁, hS₁⟩ := exists_finset_lp_approx ξ hδ
  obtain ⟨S₂, hS₂⟩ := exists_finset_lp_approx η hδ
  let S : Finset G := S₁ ∪ S₂
  let x := (discreteLpEquiv G H₁).symm ξ; let y := (discreteLpEquiv G H₁).symm η
  let e : Fin S.card ≃ S := S.equivFin.symm
  let s : Fin S.card ↪ G := ⟨fun i ↦ (e i : G), fun _ _ hij ↦ e.injective (Subtype.ext hij)⟩
  let v : PiLp 2 (fun _ : Fin S.card ↦ H₁) := (WithLp.equiv 2 _).symm fun i ↦ x (s i)
  let w : PiLp 2 (fun _ : Fin S.card ↦ H₁) := (WithLp.equiv 2 _).symm fun i ↦ y (s i)
  have hfin_eq : ∀ z : lp (fun _ : G ↦ H₁) 2,
      finEmbedLI s ((WithLp.equiv 2 _).symm fun i ↦ z (s i)) =
        ∑ g ∈ S, singletonIndicatorLI g (z g) := fun z ↦ by
    change ∑ i : Fin S.card, singletonIndicatorLI (s i) (z (s i)) = _
    rw [← Finset.sum_coe_sort S]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hv_le : ‖v‖ ≤ 1 := (norm_piLp_comp_le x s).trans_eq (by simpa [x] using hξ)
  have hmain : ‖⟪T₁ (finEmbedLI s v), finEmbedLI s w⟫_ℂ‖ ≤ ‖T₂‖ := by
    rw [norm_inner_symm]; exact (hfin s w v).trans <| by
      calc ‖T₂‖ * ‖w‖ * ‖v‖ ≤ ‖T₂‖ * 1 * 1 := by
            gcongr; exact (norm_piLp_comp_le y s).trans_eq (by simpa [y] using hη)
        _ = ‖T₂‖ := by ring
  have hdiff_norm : ‖⟪T₁ ξ, η⟫_ℂ - ⟪T₁ (finEmbedLI s v), finEmbedLI s w⟫_ℂ‖ ≤ ε := by
    have hdiff : ⟪T₁ ξ, η⟫_ℂ - ⟪T₁ (finEmbedLI s v), finEmbedLI s w⟫_ℂ =
        ⟪T₁ (ξ - finEmbedLI s v), η⟫_ℂ + ⟪T₁ (finEmbedLI s v), η - finEmbedLI s w⟫_ℂ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]; ring
    have h1 : ‖⟪T₁ (ξ - finEmbedLI s v), η⟫_ℂ‖ ≤ ‖T₁‖ * δ :=
      (norm_inner_le_norm _ _).trans <| by
        rw [hη, mul_one]; exact (T₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hfin_eq x ▸ (hS₁ S Finset.subset_union_left).le) (norm_nonneg _))
    have h2 : ‖⟪T₁ (finEmbedLI s v), η - finEmbedLI s w⟫_ℂ‖ ≤ ‖T₁‖ * δ :=
      (norm_inner_le_norm _ _).trans <| mul_le_mul ((T₁.le_opNorm _).trans (by
        rw [LinearIsometry.norm_map]; exact mul_le_of_le_one_right (norm_nonneg _) hv_le))
        (hfin_eq y ▸ (hS₂ S Finset.subset_union_right).le) (norm_nonneg _) (norm_nonneg _)
    have hδ_le : ‖T₁‖ * δ + ‖T₁‖ * δ ≤ ε := by
      rw [← two_mul, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg T₁, hε]
    rw [hdiff]; exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans hδ_le)
  exact (Complex.re_le_norm _).trans <| by
    have hsum := norm_add_le (⟪T₁ (finEmbedLI s v), finEmbedLI s w⟫_ℂ)
      (⟪T₁ ξ, η⟫_ℂ - ⟪T₁ (finEmbedLI s v), finEmbedLI s w⟫_ℂ)
    rw [add_sub_cancel] at hsum; exact hsum.trans (add_le_add hmain hdiff_norm)

/-- **Brown--Ozawa Theorem 4.1.5**: for any discrete group `G`, complex $C^*$-algebra `A` with
action `α`, and faithful representations `ρ₁, ρ₂`, the integrated regular representations of any
`f : ConvolutionAlgebra α Measure.count` have the same operator norm. -/
theorem norm_regular_eq_of_injective {G A H₁ H₂ : Type*}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (α : CStarAction G A) (ρ₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (ρ₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hρ₁ : Function.Injective ρ₁)
    (hρ₂ : Function.Injective ρ₂) (f : ConvolutionAlgebra α Measure.count) :
    ‖(CovariantRepresentation.regular α ρ₁ Measure.count).integratedOperator
        Measure.count f.ofConv‖ =
      ‖(CovariantRepresentation.regular α ρ₂ Measure.count).integratedOperator
        Measure.count f.ofConv‖ :=
  le_antisymm
    (norm_integratedOperator_regular_le_of_injective α ρ₁ ρ₂ hρ₂ f.ofConv)
    (norm_integratedOperator_regular_le_of_injective α ρ₂ ρ₁ hρ₁ f.ofConv)

end BrownOzawa

section WithDiscreteBorel

@[instance_reducible]
private local instance instDCPMeasurableSpace (G : Type*) : MeasurableSpace G := ⊤

private local instance instDCPBorelSpace (G : Type*) [TopologicalSpace G] [DiscreteTopology G] :
    BorelSpace G := ⟨borel_eq_top_of_discrete.symm⟩

private local instance instDCPOpensMeasurableSpace (G : Type*) [TopologicalSpace G] :
    OpensMeasurableSpace G := ⟨le_top⟩

private local instance instDCPMeasurableSingletonClass (G : Type*) :
    MeasurableSingletonClass G := ⟨fun _ ↦ _root_.trivial⟩

private local instance instDCPMeasurableMul (G : Type*) [Mul G] : MeasurableMul G :=
  ⟨fun _ _ _ ↦ _root_.trivial, fun _ _ _ ↦ _root_.trivial⟩

private structure DiscreteRegularOps.{u, v} {G : Type u} {A : Type v}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : CStarAction G A) (C : Type (max u v)) [NonUnitalCStarAlgebra C] :
    Type (max u v + 1) where
  RepH : Type v
  instNormed : NormedAddCommGroup RepH
  instInner : InnerProductSpace ℂ RepH
  instComplete : CompleteSpace RepH
  rep : let _ := instNormed; let _ := instInner; A →⋆ₙₐ[ℂ] (RepH →L[ℂ] RepH)
  rep_injective : Function.Injective rep
  ofConv : ConvolutionAlgebra α Measure.count →⋆ₙₐ[ℂ] C
  norm_ofConv : ∀ f : ConvolutionAlgebra α Measure.count,
    let _ := instNormed; let _ := instInner; have _ := instComplete
    ‖ofConv f‖ =
      ‖(CovariantRepresentation.regular α rep Measure.count).integratedOperator
        Measure.count f.ofConv‖
  norm_ofConv_le : ∀ f : ConvolutionAlgebra α Measure.count, ‖ofConv f‖ ≤ ‖f‖
  denseRange_ofConv : DenseRange ofConv
  induction_on : ∀ {p : C → Prop} (x : C), IsClosed {x | p x} → (∀ f, p (ofConv f)) → p x

private noncomputable def univCarrierBundle.{u, v} {G : Type u} {A : Type v}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : CStarAction G A) :
    Σ (C : Type (max u v)) (_ : NonUnitalCStarAlgebra C), DiscreteRegularOps α C :=
  let hex := CStarAlgebra.exists_isometric_starAlgHom A
  let H := Classical.choose hex
  let s₁ := Classical.choose_spec hex
  let _ : NormedAddCommGroup H := Classical.choose s₁
  let s₂ := Classical.choose_spec s₁
  let _ : InnerProductSpace ℂ H := Classical.choose s₂
  let s₃ := Classical.choose_spec s₂
  have _ : CompleteSpace H := Classical.choose s₃
  let s₄ := Classical.choose_spec s₃
  let ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := Classical.choose s₄
  ⟨↥(regularAlgebra α ρ Measure.count), inferInstance,
    { RepH := H, instNormed := Classical.choose s₁, instInner := Classical.choose s₂
      instComplete := Classical.choose s₃, rep := ρ
      rep_injective := (Classical.choose_spec s₄).injective
      ofConv := RegularCrossedProduct.of α ρ Measure.count
      norm_ofConv := RegularCrossedProduct.norm_of α ρ Measure.count
      norm_ofConv_le := RegularCrossedProduct.norm_of_le α ρ Measure.count
      denseRange_ofConv := RegularCrossedProduct.denseRange_of α ρ Measure.count
      induction_on x hp ih := RegularCrossedProduct.induction_on α ρ Measure.count x hp ih }⟩

/-- The canonical discrete reduced crossed product $A \rtimes_{\alpha, r} G$ associated to a
point-norm continuous action $\alpha$ of a discrete group $G$ on a complex $C^*$-algebra $A$.
Internally, $G$ is equipped with its discrete Borel $\sigma$-algebra and counting measure, and
$A$ is represented via a faithful Hilbert-space representation. -/
def DiscreteReducedCrossedProduct.{u, v} {G : Type u} {A : Type v}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : CStarAction G A) : Type (max u v) :=
  (univCarrierBundle α).1

/-- Underlying `NonUnitalCStarAlgebra` structure on `DiscreteReducedCrossedProduct α`. -/
@[instance_reducible]
noncomputable def DiscreteReducedCrossedProduct.cstarAlgebra.{u, v} {G : Type u}
    {A : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : CStarAction G A) : NonUnitalCStarAlgebra (DiscreteReducedCrossedProduct α) :=
  (univCarrierBundle α).2.1

/-- Canonical `NonUnitalCStarAlgebra` instance on `DiscreteReducedCrossedProduct α`. -/
noncomputable instance instNonUnitalCStarAlgebraDiscreteReducedCrossedProduct.{u, v}
    {G : Type u} {A : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] {α : CStarAction G A} :
    NonUnitalCStarAlgebra (DiscreteReducedCrossedProduct α) :=
  DiscreteReducedCrossedProduct.cstarAlgebra α

/-- Canonical spectral `PartialOrder` instance on `DiscreteReducedCrossedProduct α`. -/
noncomputable instance instPartialOrderDiscreteReducedCrossedProduct
    {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] {α : CStarAction G A} :
    PartialOrder (DiscreteReducedCrossedProduct α) :=
  CStarAlgebra.spectralOrder _

/-- Canonical `StarOrderedRing` instance on `DiscreteReducedCrossedProduct α`. -/
instance instStarOrderedRingDiscreteReducedCrossedProduct
    {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] {α : CStarAction G A} :
    StarOrderedRing (DiscreteReducedCrossedProduct α) :=
  CStarAlgebra.spectralOrderedRing _

namespace DiscreteReducedCrossedProduct

private noncomputable def univOps.{u, v} {G : Type u} {A : Type v}
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : CStarAction G A) :
    @DiscreteRegularOps G A _ _ _ _ α (DiscreteReducedCrossedProduct α) (cstarAlgebra α) :=
  (univCarrierBundle α).2.2

private noncomputable def ccSingle {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Zero A] [TopologicalSpace A] (g : G) (a : A) : C_c(G, A) :=
  let _ := Classical.decEq G
  { toFun := fun x ↦ if x = g then a else 0
    continuous_toFun := continuous_of_discreteTopology
    hasCompactSupport' :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_singleton (x := g)) fun _ hx ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne
        exact (Function.mem_support.mp hx) (ite_eq_right_iff.mpr fun h ↦ (hne h).elim) }

private theorem ccSingle_apply_self {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Zero A] [TopologicalSpace A] (g : G) (a : A) :
    ccSingle g a g = a := by classical simp [ccSingle]

private theorem ccSingle_apply_of_ne {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Zero A] [TopologicalSpace A] {g x : G} (h : x ≠ g) (a : A) :
    ccSingle g a x = 0 := by classical simp [ccSingle, h]

private theorem ccSingle_zero {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [Zero A] [TopologicalSpace A] (g : G) :
    (ccSingle g (0 : A) : C_c(G, A)) = 0 := by ext; classical simp [ccSingle]

private theorem ccSingle_add {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] (g : G) (a b : A) :
    ccSingle g (a + b) = ccSingle g a + ccSingle g b := by
  ext; classical simp [ccSingle]; split_ifs <;> simp

private theorem ccSingle_smul {G A : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [AddCommMonoid A] [TopologicalSpace A] [Module ℂ A] [ContinuousConstSMul ℂ A]
    (g : G) (c : ℂ) (a : A) : ccSingle g (c • a) = c • ccSingle g a := by
  ext; classical simp [ccSingle]

private theorem convolution_ccSingle {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    (g h : G) (a b : A) :
    α.convolution Measure.count (ccSingle g a) (ccSingle h b) = ccSingle (g * h) (a * α g b) := by
  ext s; rw [CStarAction.convolution_apply]
  have hind : (fun r ↦ ccSingle g a r * α r (ccSingle h b (r⁻¹ * s))) =
      ({g} : Set G).indicator (fun r ↦ ccSingle g a r * α r (ccSingle h b (r⁻¹ * s))) := by
    ext r; by_cases hr : r = g <;> simp [hr, ccSingle_apply_of_ne]
  rw [hind, integral_indicator (measurableSet_singleton g), integral_singleton]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    ccSingle_apply_self]
  by_cases hs : s = g * h
  · subst hs; simp [ccSingle_apply_self]
  · have hne : g⁻¹ * s ≠ h := fun hc ↦ hs (by rw [← hc, mul_inv_cancel_left])
    rw [ccSingle_apply_of_ne hs, ccSingle_apply_of_ne hne, map_zero, mul_zero]

private theorem twistedInvolution_ccSingle {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A) (g : G) (a : A) :
    α.twistedInvolution (ccSingle g a) = ccSingle g⁻¹ (α g⁻¹ (star a)) := by
  ext s; rw [CStarAction.twistedInvolution_apply]
  have hc : Measure.modularCharacter s = 1 := by
    rw [modularCharacter_apply,
      Measure.modularCharacterFun_eq_haarScalarFactor (Measure.count : Measure G)]
    simp only [map_mul_right_eq_self, Measure.haarScalarFactor_self]
  rw [hc]; simp only [NNReal.coe_one, Complex.ofReal_one, one_smul]
  by_cases hs : s = g⁻¹
  · subst hs; simp [ccSingle_apply_self]
  · have hne : s⁻¹ ≠ g := fun hc ↦ hs (by rw [← hc, inv_inv])
    rw [ccSingle_apply_of_ne hs, ccSingle_apply_of_ne hne, star_zero, map_zero]

private theorem conv_eq_sum_toConv_ccSingle {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    (f : ConvolutionAlgebra α Measure.count) :
    ∃ s : Finset G, f = ∑ g ∈ s, ConvolutionAlgebra.toConv (ccSingle g (f.ofConv g)) := by
  classical
  let s : Finset G := f.ofConv.hasCompactSupport.isCompact.finite_of_discrete.toFinset
  refine ⟨s, (ConvolutionAlgebra.linearEquiv α Measure.count).injective ?_⟩
  simp only [map_sum, ConvolutionAlgebra.linearEquiv_apply]
  ext x
  let evalHom : C_c(G, A) →+ A :=
    { toFun := fun φ ↦ φ x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change f.ofConv x = evalHom (∑ g ∈ s, ccSingle g (f.ofConv g))
  rw [map_sum, show (∑ g ∈ s, evalHom (ccSingle g (f.ofConv g))) =
      ∑ g ∈ s, if g = x then f.ofConv g else 0 from Finset.sum_congr rfl fun g _ ↦ by
    change ccSingle g (f.ofConv g) x = _
    by_cases hgx : g = x
    · subst hgx; simp [ccSingle_apply_self]
    · simp [hgx, ccSingle_apply_of_ne (Ne.symm hgx)],
    Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · by_contra hfx
    exact hx (f.ofConv.hasCompactSupport.isCompact.finite_of_discrete.mem_toFinset.mpr
      (subset_tsupport _ hfx))

/-- The canonical generator $a u_g \in A \rtimes_{\alpha, r} G$ for $g \in G$ and $a \in A$,
represented by the convolution kernel supported at $g$ with value $a$. -/
noncomputable def ofSingle {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] (α : CStarAction G A) (g : G) (a : A) :
    DiscreteReducedCrossedProduct α :=
  (univOps α).ofConv (ConvolutionAlgebra.toConv (ccSingle g a))

section GeneratorLemmas

variable {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [NonUnitalCStarAlgebra A] (α : CStarAction G A)

@[simp] theorem ofSingle_zero (g : G) : ofSingle α g 0 = 0 := by
  dsimp only [ofSingle]; rw [ccSingle_zero, ConvolutionAlgebra.toConv_zero, map_zero]

@[simp] theorem ofSingle_add (g : G) (a b : A) :
    ofSingle α g (a + b) = ofSingle α g a + ofSingle α g b := by
  dsimp only [ofSingle]; rw [ccSingle_add, ConvolutionAlgebra.toConv_add, map_add]

@[simp] theorem ofSingle_smul (g : G) (c : ℂ) (a : A) :
    ofSingle α g (c • a) = c • ofSingle α g a := by
  dsimp only [ofSingle]; rw [ccSingle_smul, ConvolutionAlgebra.toConv_smul, map_smul]

@[simp] theorem ofSingle_neg (g : G) (a : A) : ofSingle α g (-a) = -ofSingle α g a := by
  rw [← neg_one_smul ℂ a, ofSingle_smul, neg_one_smul]

@[simp] theorem ofSingle_sub (g : G) (a b : A) :
    ofSingle α g (a - b) = ofSingle α g a - ofSingle α g b := by
  rw [sub_eq_add_neg, ofSingle_add, ofSingle_neg, sub_eq_add_neg]

@[simp] theorem mul_ofSingle (g h : G) (a b : A) :
    ofSingle α g a * ofSingle α h b = ofSingle α (g * h) (a * α g b) := by
  dsimp only [ofSingle]
  rw [← map_mul, ← ConvolutionAlgebra.toConv_convolution, convolution_ccSingle]

@[simp] theorem star_ofSingle (g : G) (a : A) :
    star (ofSingle α g a) = ofSingle α g⁻¹ (α g⁻¹ (star a)) := by
  dsimp only [ofSingle]
  rw [← map_star, ← ConvolutionAlgebra.toConv_twistedInvolution, twistedInvolution_ccSingle]

@[simp]
theorem norm_ofSingle (g : G) (a : A) : ‖ofSingle α g a‖ = ‖a‖ := by
  let _ := (univOps α).instNormed; let _ := (univOps α).instInner
  have _ := (univOps α).instComplete
  refine le_antisymm (((univOps α).norm_ofConv_le _).trans_eq ?_) ?_
  · rw [ConvolutionAlgebra.norm_eq_integral_norm]
    have hind : (fun s ↦ ‖(ConvolutionAlgebra.toConv (ccSingle g a) :
        ConvolutionAlgebra α Measure.count).ofConv s‖) =
        ({g} : Set G).indicator fun _ ↦ ‖a‖ := by
      ext s; rw [ConvolutionAlgebra.ofConv_toConv]
      by_cases hs : s = g <;> simp [hs, ccSingle_apply_self, ccSingle_apply_of_ne]
    rw [hind, integral_indicator (measurableSet_singleton g), integral_singleton]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  · have h1 := CovariantRepresentation.norm_apply_le_norm_integratedOperator_regular α
      (univOps α).rep (univOps α).rep_injective (ccSingle g a) g
    rw [ccSingle_apply_self] at h1
    exact h1.trans_eq ((univOps α).norm_ofConv (ConvolutionAlgebra.toConv (ccSingle g a))).symm

/-- The complex linear span of the single-element generators `ofSingle α g a` is norm-dense in
`DiscreteReducedCrossedProduct α`. -/
theorem dense_span_ofSingle :
    Dense (Submodule.span ℂ (Set.range fun p : G × A ↦ ofSingle α p.1 p.2) :
      Set (DiscreteReducedCrossedProduct α)) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro x
  refine closure_mono ?_ ((univOps α).denseRange_ofConv x)
  rintro _ ⟨f, rfl⟩; obtain ⟨s, hf⟩ := conv_eq_sum_toConv_ccSingle α f
  rw [hf, map_sum, SetLike.mem_coe]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.subset_span ⟨⟨g, f.ofConv g⟩, rfl⟩

/-- Induction principle on `DiscreteReducedCrossedProduct α`: a closed predicate holding at
`0`, on all generators `ofSingle α g a`, and closed under addition holds everywhere. -/
theorem induction_on_ofSingle
    {p : DiscreteReducedCrossedProduct α → Prop} (x : DiscreteReducedCrossedProduct α)
    (hp : IsClosed {x | p x}) (h0 : p 0) (hsingle : ∀ g a, p (ofSingle α g a))
    (hadd : ∀ x y, p x → p y → p (x + y)) : p x := by
  classical
  refine (univOps α).induction_on x hp fun f ↦ ?_
  obtain ⟨s, hf⟩ := conv_eq_sum_toConv_ccSingle α f; rw [hf, map_sum]; clear hf
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert g s hg ih => rw [Finset.sum_insert hg]; exact hadd _ _ (hsingle g (f.ofConv g)) ih

/-- Two non-unital $\ast$-homomorphisms out of `DiscreteReducedCrossedProduct α` are equal if
and only if they agree on all generators `ofSingle α g a`. -/
@[ext]
theorem starAlgHom_ext_ofSingle {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : DiscreteReducedCrossedProduct α →⋆ₙₐ[ℂ] B}
    (h : ∀ g a, φ (ofSingle α g a) = ψ (ofSingle α g a)) : φ = ψ :=
  NonUnitalStarAlgHom.ext fun x ↦
    induction_on_ofSingle α x (isClosed_eq (map_continuous φ) (map_continuous ψ))
      (by simp) h fun _ _ ha hb ↦ by simp [map_add, ha, hb]

/-- Two continuous $\mathbb{C}$-linear maps out of `DiscreteReducedCrossedProduct α` are equal
if they agree on all generators `ofSingle α g a`. -/
theorem continuousLinearMap_ext_ofSingle {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommMonoid E] [Module ℂ E] {S T : DiscreteReducedCrossedProduct α →L[ℂ] E}
    (h : ∀ g a, S (ofSingle α g a) = T (ofSingle α g a)) : S = T :=
  ContinuousLinearMap.ext fun x ↦
    induction_on_ofSingle α x (isClosed_eq S.continuous T.continuous)
      (by simp) h fun _ _ ha hb ↦ by simp [map_add, ha, hb]

end GeneratorLemmas

section DiscreteRegular

private noncomputable def extendOfConvHom {G A B : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : CStarAction G A) (ψ : ConvolutionAlgebra α Measure.count →⋆ₙₐ[ℂ] B)
    (hbound : ∃ C : ℝ, ∀ f : ConvolutionAlgebra α Measure.count,
      ‖ψ f‖ ≤ C * ‖(univOps α).ofConv f‖) :
    DiscreteReducedCrossedProduct α →⋆ₙₐ[ℂ] B :=
  let L := LinearMap.extendOfNorm (LinearMap.ofClass ψ) (LinearMap.ofClass (univOps α).ofConv)
  have hL_of : ∀ f : ConvolutionAlgebra α Measure.count, L ((univOps α).ofConv f) = ψ f :=
    LinearMap.extendOfNorm_eq (f := LinearMap.ofClass ψ)
      (e := LinearMap.ofClass (univOps α).ofConv) (univOps α).denseRange_ofConv hbound
  { toFun := L, map_zero' := L.map_zero, map_add' := L.map_add, map_smul' := L.map_smul
    map_mul' := fun x y ↦ by
      refine (univOps α).induction_on x (isClosed_eq (L.continuous.comp (continuous_mul_const _))
        ((continuous_mul_const _).comp L.continuous)) fun f ↦
          (univOps α).induction_on y (isClosed_eq (L.continuous.comp (continuous_const_mul _))
            ((continuous_const_mul _).comp L.continuous)) fun g ↦ ?_
      dsimp only [Function.comp_def]; rw [← map_mul, hL_of, hL_of, hL_of, map_mul]
    map_star' := fun x ↦ by
      refine (univOps α).induction_on x (isClosed_eq (L.continuous.comp continuous_star)
        (continuous_star.comp L.continuous)) fun f ↦ ?_
      dsimp only [Function.comp_def]; rw [← map_star, hL_of, hL_of, map_star] }

private theorem extendOfConvHom_apply {G A B : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (α : CStarAction G A) (ψ : ConvolutionAlgebra α Measure.count →⋆ₙₐ[ℂ] B)
    (hbound : ∃ C : ℝ, ∀ f : ConvolutionAlgebra α Measure.count,
      ‖ψ f‖ ≤ C * ‖(univOps α).ofConv f‖) (f : ConvolutionAlgebra α Measure.count) :
    extendOfConvHom α ψ hbound ((univOps α).ofConv f) = ψ f :=
  LinearMap.extendOfNorm_eq (f := LinearMap.ofClass ψ)
    (e := LinearMap.ofClass (univOps α).ofConv) (univOps α).denseRange_ofConv hbound f

private theorem toDiscreteRegular_bound {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    ∃ C : ℝ, ∀ f : ConvolutionAlgebra α Measure.count,
      ‖(conjStarAlgEquiv (discreteLpEquiv G H).symm).toNonUnitalStarAlgHom.comp
        ((CovariantRepresentation.regular α ρ Measure.count).integratedStarAlgHom
          Measure.count) f‖ ≤ C * ‖(univOps α).ofConv f‖ := by
  let _ := (univOps α).instNormed; let _ := (univOps α).instInner
  have _ := (univOps α).instComplete
  refine ⟨1, fun f ↦ ?_⟩; rw [one_mul, (univOps α).norm_ofConv f]
  simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    CovariantRepresentation.integratedStarAlgHom_apply, norm_conjStarAlgEquiv]
  exact norm_integratedOperator_regular_le_of_injective α ρ (univOps α).rep
    (univOps α).rep_injective f.ofConv

/-- The canonical discrete regular representation of `DiscreteReducedCrossedProduct α` on
$\ell^2(G, H)$ induced by a representation `ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`. -/
noncomputable def toDiscreteRegular {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    DiscreteReducedCrossedProduct α →⋆ₙₐ[ℂ]
      (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) :=
  extendOfConvHom α
    ((conjStarAlgEquiv (discreteLpEquiv G H).symm).toNonUnitalStarAlgHom.comp
      ((CovariantRepresentation.regular α ρ Measure.count).integratedStarAlgHom Measure.count))
    (toDiscreteRegular_bound α ρ)

/-- Action of `toDiscreteRegular α ρ (ofSingle α g a)` on a standard basis vector
`lp.single 2 h v` in $\ell^2(G, H)$. -/
@[simp]
theorem toDiscreteRegular_ofSingle_single {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [DecidableEq G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (g h : G) (a : A) (v : H) :
    toDiscreteRegular α ρ (ofSingle α g a) (lp.single 2 h v) =
      lp.single 2 (g * h) (ρ (α (g * h)⁻¹ a) v) := by
  change toDiscreteRegular α ρ ((univOps α).ofConv (ConvolutionAlgebra.toConv (ccSingle g a)))
    (lp.single 2 h v) = _
  rw [toDiscreteRegular, extendOfConvHom_apply]; let E := discreteLpEquiv G H
  have heq : (CovariantRepresentation.regular α ρ Measure.count).integratedStarAlgHom
      Measure.count (ConvolutionAlgebra.toConv (ccSingle g a)) (E (lp.single 2 h v)) =
      E (lp.single 2 (g * h) (ρ (α (g * h)⁻¹ a) v)) := by
    rw [discreteLpEquiv_single, discreteLpEquiv_single]; apply sub_eq_zero.mp
    refine Lp.eq_zero_of_inner_indicatorConstLp_singleton (𝕜 := ℂ) _ fun r w ↦ ?_
    rw [inner_sub_right, sub_eq_zero, CovariantRepresentation.integratedStarAlgHom_apply,
      ConvolutionAlgebra.ofConv_toConv]
    conv_lhs => rw [singletonIndicatorLI_apply,
      CovariantRepresentation.inner_integratedOperator_regular_single]
    conv_rhs => rw [← singletonIndicatorLI_apply]
    by_cases hr : r = g * h
    · subst hr; rw [(singletonIndicatorLI (G := G) (H := H) (g * h)).inner_map_map,
        mul_inv_cancel_right, ccSingle_apply_self]
    · have hne : r * h⁻¹ ≠ g := fun hc ↦ hr (by rw [← hc, inv_mul_cancel_right])
      simp [orthogonalFamily_singletonIndicatorLI G H hr, ccSingle_apply_of_ne hne]
  change E.symm ((CovariantRepresentation.regular α ρ Measure.count).integratedStarAlgHom
    Measure.count (ConvolutionAlgebra.toConv (ccSingle g a)) (E (lp.single 2 h v))) = _
  rw [heq, E.symm_apply_apply]

/-- Pointwise evaluation formula for `toDiscreteRegular α ρ (ofSingle α g a)` on $\ell^2(G, H)$:
$(\pi_{\mathrm{reg}}(a u_g) \xi)(r) = \rho(\alpha_{r^{-1}}(a))(\xi(g^{-1} r))$. -/
@[simp]
theorem toDiscreteRegular_ofSingle_apply {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (g : G) (a : A) (x : lp (fun _ : G ↦ H) 2) (r : G) :
    toDiscreteRegular α ρ (ofSingle α g a) x r = ρ (α r⁻¹ a) (x (g⁻¹ * r)) := by
  classical
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [← lp.inner_single_left r w (toDiscreteRegular α ρ (ofSingle α g a) x),
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_ofSingle, toDiscreteRegular_ofSingle_single, lp.inner_single_left]
  have hinv : α (g⁻¹ * r)⁻¹ (α g⁻¹ (star a)) = star (α r⁻¹ a) := by
    rw [mul_inv_rev, inv_inv, ← CStarAction.mul_apply, mul_inv_cancel_right, map_star]
  rw [hinv, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- For a faithful representation `ρ`, the regular representation `toDiscreteRegular α ρ`
preserves norms. -/
theorem norm_toDiscreteRegular {G A H : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ)
    (x : DiscreteReducedCrossedProduct α) : ‖toDiscreteRegular α ρ x‖ = ‖x‖ := by
  let _ := (univOps α).instNormed; let _ := (univOps α).instInner
  have _ := (univOps α).instComplete
  refine (univOps α).induction_on x
    (isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm) fun f ↦ ?_
  dsimp only [Function.comp_def]; rw [toDiscreteRegular, extendOfConvHom_apply]
  simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    norm_conjStarAlgEquiv, CovariantRepresentation.integratedStarAlgHom_apply,
    (univOps α).norm_ofConv]
  exact norm_regular_eq_of_injective α ρ (univOps α).rep hρ (univOps α).rep_injective f

/-- For a faithful representation `ρ`, `toDiscreteRegular α ρ` is an isometry. -/
theorem isometry_toDiscreteRegular {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ) :
    Isometry (toDiscreteRegular α ρ) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_toDiscreteRegular α ρ hρ)

/-- For a faithful representation `ρ`, `toDiscreteRegular α ρ` is injective. -/
theorem injective_toDiscreteRegular {G A H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : Function.Injective ρ) :
    Function.Injective (toDiscreteRegular α ρ) :=
  (isometry_toDiscreteRegular α ρ hρ).injective

end DiscreteRegular

section Functoriality

private theorem norm_ofConv_convolutionMap_le {G A B : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : CStarAction G A} {β : CStarAction G B} (φ : CStarAction.Hom α β) :
    ∃ C : ℝ, ∀ f : ConvolutionAlgebra α Measure.count,
      ‖((univOps β).ofConv.comp (φ.convolutionMap Measure.count)) f‖ ≤
        C * ‖(univOps α).ofConv f‖ := by
  let _ := (univOps α).instNormed; let _ := (univOps α).instInner
  have _ := (univOps α).instComplete
  let _ := (univOps β).instNormed; let _ := (univOps β).instInner
  have _ := (univOps β).instComplete
  refine ⟨1, fun f ↦ ?_⟩
  rw [one_mul, NonUnitalStarAlgHom.comp_apply, (univOps β).norm_ofConv, (univOps α).norm_ofConv]
  let ρB := (univOps β).rep
  let T₁ := (CovariantRepresentation.regular β ρB Measure.count).integratedOperator
    Measure.count (φ.convolutionMap Measure.count f).ofConv
  let T₂ := (CovariantRepresentation.regular α (ρB.comp φ.toNonUnitalStarAlgHom)
    Measure.count).integratedOperator Measure.count f.ofConv
  have hsingle : ∀ (h : G) (v : (univOps β).RepH),
      T₁ (singletonIndicatorLI h v) = T₂ (singletonIndicatorLI h v) := fun h v ↦ by
    apply sub_eq_zero.mp
    refine Lp.eq_zero_of_inner_indicatorConstLp_singleton (𝕜 := ℂ) _ fun r w ↦ ?_
    rw [inner_sub_right, sub_eq_zero, singletonIndicatorLI_apply]
    dsimp only [T₁, T₂]; rw [CovariantRepresentation.inner_integratedOperator_regular_single,
      CovariantRepresentation.inner_integratedOperator_regular_single]
    simp [CStarAction.Hom.convolutionMap_apply, φ.map_action]
  have heq : T₁ = T₂ := ContinuousLinearMap.ext fun ξ ↦ by
    let x := (discreteLpEquiv G (univOps β).RepH).symm ξ
    have hxsum : HasSum (fun h ↦ singletonIndicatorLI h (x h)) ξ := by
      have h :=
        (isHilbertSum_singletonIndicatorLI G (univOps β).RepH).hasSum_linearIsometryEquiv_symm x
      change HasSum _ (discreteLpEquiv G (univOps β).RepH x) at h
      rwa [(discreteLpEquiv G (univOps β).RepH).apply_symm_apply ξ] at h
    have h1 : HasSum (fun h ↦ T₁ (singletonIndicatorLI h (x h))) (T₁ ξ) :=
      hxsum.map T₁.toLinearMap.toAddMonoidHom T₁.continuous
    have h2 : HasSum (fun h ↦ T₂ (singletonIndicatorLI h (x h))) (T₂ ξ) :=
      hxsum.map T₂.toLinearMap.toAddMonoidHom T₂.continuous
    simp only [← hsingle] at h2; exact h1.unique h2
  change ‖T₁‖ ≤ _; rw [heq]
  exact norm_integratedOperator_regular_le_of_injective α (ρB.comp φ.toNonUnitalStarAlgHom)
    (univOps α).rep (univOps α).rep_injective f.ofConv

/-- Functoriality of the discrete reduced crossed product: any equivariant
$\ast$-homomorphism `φ : CStarAction.Hom α β` induces a canonical non-unital
$\ast$-homomorphism `DiscreteReducedCrossedProduct α →⋆ₙₐ[ℂ] DiscreteReducedCrossedProduct β`. -/
noncomputable def map {G A B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {α : CStarAction G A}
    {β : CStarAction G B} (φ : CStarAction.Hom α β) :
    DiscreteReducedCrossedProduct α →⋆ₙₐ[ℂ] DiscreteReducedCrossedProduct β :=
  extendOfConvHom α ((univOps β).ofConv.comp (φ.convolutionMap Measure.count))
    (norm_ofConv_convolutionMap_le φ)

@[simp] theorem map_ofSingle {G A B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {α : CStarAction G A}
    {β : CStarAction G B} (φ : CStarAction.Hom α β) (g : G) (a : A) :
    map φ (ofSingle α g a) = ofSingle β g (φ a) := by
  change map φ ((univOps α).ofConv (ConvolutionAlgebra.toConv (ccSingle g a))) =
    (univOps β).ofConv (ConvolutionAlgebra.toConv (ccSingle g (φ a)))
  rw [map, extendOfConvHom_apply]; dsimp only [NonUnitalStarAlgHom.comp_apply]; congr 1
  apply (ConvolutionAlgebra.linearEquiv β Measure.count).injective; ext s
  simp only [ConvolutionAlgebra.linearEquiv_apply, CStarAction.Hom.convolutionMap_apply]
  by_cases hs : s = g <;> simp [hs, ccSingle_apply_self, ccSingle_apply_of_ne]

@[simp] theorem map_id {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] (α : CStarAction G A) :
    map (CStarAction.Hom.id α) = NonUnitalStarAlgHom.id ℂ (DiscreteReducedCrossedProduct α) := by
  ext g a; simp

@[simp] theorem map_comp {G A B C : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    {α : CStarAction G A} {β : CStarAction G B} {γ : CStarAction G C}
    (ψ : CStarAction.Hom β γ) (φ : CStarAction.Hom α β) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by ext g a; simp

/-- Composition of `toDiscreteRegular` with `map φ` equals `toDiscreteRegular` of `ρ ∘ φ`. -/
theorem toDiscreteRegular_comp_map {G A B H : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : CStarAction G A} {β : CStarAction G B} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (φ : CStarAction.Hom α β)
    (ρ : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (toDiscreteRegular β ρ).comp (map φ) =
      toDiscreteRegular α (ρ.comp φ.toNonUnitalStarAlgHom) := by
  refine starAlgHom_ext_ofSingle α fun g a ↦
    ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun r ↦ ?_)
  simp only [NonUnitalStarAlgHom.comp_apply, map_ofSingle, toDiscreteRegular_ofSingle_apply,
    CStarAction.Hom.coe_toNonUnitalStarAlgHom, φ.map_action]

/-- Surjectivity of `DiscreteReducedCrossedProduct.map φ` for surjective equivariant `φ`. -/
theorem surjective_map {G A B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {α : CStarAction G A}
    {β : CStarAction G B} {φ : CStarAction.Hom α β} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := by
  refine NonUnitalStarAlgHom.surjective_of_denseRange ?_; rw [denseRange_iff_closure_range]
  have hsub : Submodule.span ℂ (Set.range fun p : G × B ↦ ofSingle β p.1 p.2) ≤
      (map φ).range.toSubmodule := Submodule.span_le.mpr <| by
    rintro _ ⟨⟨g, b⟩, rfl⟩; obtain ⟨a, rfl⟩ := hφ b; exact ⟨ofSingle α g a, map_ofSingle φ g a⟩
  exact Set.eq_univ_of_univ_subset ((dense_span_ofSingle β).closure_eq ▸
    closure_mono (SetLike.coe_subset_coe.mpr hsub))

/-- Isometricity of `DiscreteReducedCrossedProduct.map φ` for injective equivariant `φ`. -/
theorem isometry_map {G A B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {α : CStarAction G A}
    {β : CStarAction G B} {φ : CStarAction.Hom α β} (hφ : Function.Injective φ) :
    Isometry (map φ) := by
  obtain ⟨H, _, _, _, ρ, hρ⟩ := CStarAlgebra.exists_isometric_starAlgHom B
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
  have h1 := norm_toDiscreteRegular β ρ hρ.injective (map φ x)
  have h2 := norm_toDiscreteRegular α (ρ.comp φ.toNonUnitalStarAlgHom) (hρ.injective.comp hφ) x
  have h3 := congrArg (fun f ↦ f x) (toDiscreteRegular_comp_map φ ρ)
  dsimp only [NonUnitalStarAlgHom.comp_apply] at h3; rw [← h1, h3, h2]

/-- Injectivity of `DiscreteReducedCrossedProduct.map φ` for injective equivariant `φ`. -/
theorem injective_map {G A B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] {α : CStarAction G A}
    {β : CStarAction G B} {φ : CStarAction.Hom α β} (hφ : Function.Injective φ) :
    Function.Injective (map φ) := (isometry_map hφ).injective

end Functoriality

section Ideals

variable {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A}

private theorem mul_mem_range_idealSubtypeHom_left {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    (x : DiscreteReducedCrossedProduct α) {y : DiscreteReducedCrossedProduct α}
    (hy : y ∈ Set.range (map hI.idealSubtypeHom)) :
    x * y ∈ Set.range (map hI.idealSubtypeHom) := by
  let ι := map hI.idealSubtypeHom
  have hcl : IsClosed (Set.range ι) := NonUnitalStarAlgHom.isClosed_setRange ι
  rcases hy with ⟨z, rfl⟩
  refine induction_on_ofSingle (p := fun x ↦ x * ι z ∈ Set.range ι) α x
    (hcl.preimage (continuous_mul_const _)) ⟨0, by simp⟩
    (fun g a ↦ ?_) fun _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, add_mul]⟩
  refine induction_on_ofSingle (p := fun z ↦ ofSingle α g a * ι z ∈ Set.range ι)
    hI.restrictIdeal z (hcl.preimage ((continuous_const_mul _).comp (map_continuous ι)))
    ⟨0, by simp⟩ (fun h b ↦ ?_) fun _ _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦
      ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂, map_add, mul_add]⟩
  refine ⟨ofSingle hI.restrictIdeal (g * h)
    ⟨a * α g (b : A), I.mul_mem_left a _ (hI.apply_mem g b.2)⟩, ?_⟩
  simp [ι, map_ofSingle, hI.idealSubtypeHom_apply, mul_ofSingle]

private theorem mul_mem_range_idealSubtypeHom_right {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) {x : DiscreteReducedCrossedProduct α}
    (hx : x ∈ Set.range (map hI.idealSubtypeHom)) (y : DiscreteReducedCrossedProduct α) :
    x * y ∈ Set.range (map hI.idealSubtypeHom) := by
  rcases hx with ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := mul_mem_range_idealSubtypeHom_left hI (star y) ⟨star z, rfl⟩
  exact ⟨star w, by rw [map_star, hw, star_mul, ← map_star, star_star, star_star]⟩

/-- The canonical closed two-sided ideal $I \rtimes_r G \subseteq A \rtimes_{\alpha, r} G$
associated to a closed $\alpha$-invariant two-sided ideal `I : TwoSidedIdeal A`. -/
noncomputable def idealOfInvariant {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    TwoSidedIdeal (DiscreteReducedCrossedProduct α) :=
  let ι := map hI.idealSubtypeHom
  TwoSidedIdeal.mk' (Set.range ι) ⟨0, map_zero ι⟩
    (fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ⟨u + v, hu ▸ hv ▸ map_add ι u v⟩)
    (fun ⟨u, hu⟩ ↦ ⟨-u, hu ▸ map_neg ι u⟩)
    (fun a {_} hy ↦ mul_mem_range_idealSubtypeHom_left hI a hy)
    (fun {_} b hx ↦ mul_mem_range_idealSubtypeHom_right hI hx b)

/-- Membership characterization for `DiscreteReducedCrossedProduct.idealOfInvariant hI`. -/
theorem mem_idealOfInvariant_iff {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    {x : DiscreteReducedCrossedProduct α} :
    x ∈ idealOfInvariant hI ↔ x ∈ Set.range (map hI.idealSubtypeHom) := by
  rw [idealOfInvariant]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- Norm-closedness of `DiscreteReducedCrossedProduct.idealOfInvariant hI`. -/
instance instIsClosedIdealOfInvariant {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    IsClosed ((idealOfInvariant hI : TwoSidedIdeal (DiscreteReducedCrossedProduct α)) :
      Set (DiscreteReducedCrossedProduct α)) := by
  rw [show ((idealOfInvariant hI : TwoSidedIdeal (DiscreteReducedCrossedProduct α)) :
      Set (DiscreteReducedCrossedProduct α)) = Set.range (map hI.idealSubtypeHom) from
    Set.ext fun _ ↦ mem_idealOfInvariant_iff hI]
  exact NonUnitalStarAlgHom.isClosed_setRange (map hI.idealSubtypeHom)

/-- Canonical $\ast$-isomorphism $I \rtimes_r G \simeq_* \mathrm{idealOfInvariant}(hI)$. -/
noncomputable def idealOfInvariantEquiv {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    DiscreteReducedCrossedProduct hI.restrictIdeal ≃⋆ₐ[ℂ] ↥(idealOfInvariant hI) :=
  let ι := map hI.idealSubtypeHom
  { __ := Equiv.ofBijective (fun z : DiscreteReducedCrossedProduct hI.restrictIdeal ↦
      (⟨ι z, (mem_idealOfInvariant_iff hI).mpr ⟨z, rfl⟩⟩ : ↥(idealOfInvariant hI)))
      ⟨fun _ _ h ↦ injective_map hI.idealSubtypeHom_injective (congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ by obtain ⟨z, rfl⟩ := (mem_idealOfInvariant_iff hI).mp hy; exact ⟨z, rfl⟩⟩
    map_mul' := fun x y ↦ Subtype.ext (map_mul ι x y)
    map_add' := fun x y ↦ Subtype.ext (map_add ι x y)
    map_smul' := fun c x ↦ Subtype.ext (map_smul ι c x)
    map_star' := fun x ↦ Subtype.ext (map_star ι x) }

@[simp] theorem coe_idealOfInvariantEquiv_apply {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A))
    (z : DiscreteReducedCrossedProduct hI.restrictIdeal) :
    (idealOfInvariantEquiv hI z : DiscreteReducedCrossedProduct α) =
      map hI.idealSubtypeHom z := by dsimp [idealOfInvariantEquiv]; rfl

/-- The crossed product map of the quotient projection annihilates the invariant ideal. -/
theorem map_quotientMkHom_comp_idealSubtypeHom {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    (map (α.quotientMkHom I hI)).comp (map hI.idealSubtypeHom) = 0 := by
  ext g a; simp [hI.idealSubtypeHom_apply, α.quotientMkHom_apply,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr a.2]

/-- `idealOfInvariant hI` lies in the kernel of `map (α.quotientMkHom I hI)`. -/
theorem idealOfInvariant_le_ker_quotientMkHom {I : TwoSidedIdeal A} [IsClosed (I : Set A)]
    (hI : _root_.IsInvariant (fun g a ↦ α g a) (I : Set A)) :
    idealOfInvariant hI ≤ TwoSidedIdeal.ker (map (α.quotientMkHom I hI)) := by
  intro x hx; obtain ⟨z, rfl⟩ := (mem_idealOfInvariant_iff hI).mp hx
  rw [TwoSidedIdeal.mem_ker]
  exact congrArg (fun φ ↦ φ z) (map_quotientMkHom_comp_idealSubtypeHom hI)

end Ideals

section GreenImprimitivity

open PaperLib (ell2Basis ell2Basis_apply_self ell2Basis_apply_of_ne inner_ell2Basis_left
  leftRegularCLM leftRegularCLM_apply leftRegularCLM_ell2Basis)
open PaperLib.CStarAction (ofZeroAtInfty ofZeroAtInfty_apply_apply)

private noncomputable def multRepCLM (G : Type*) [TopologicalSpace G] (f : C₀(G, ℂ)) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun x ↦ ContinuousLinearMap.lsmul ℂ ℂ (f x)) (norm_nonneg f) fun x ↦
    (ContinuousLinearMap.opNorm_lsmul_apply_le (f x)).trans
      (ZeroAtInftyContinuousMap.norm_coe_le_norm f x)

private theorem multRepCLM_apply (G : Type*) [TopologicalSpace G] (f : C₀(G, ℂ))
    (ξ : lp (fun _ : G ↦ ℂ) 2) (x : G) : multRepCLM G f ξ x = f x * ξ x := by
  change (lp.evalCLM ℂ _ 2 x ∘L multRepCLM G f) ξ = _
  rw [multRepCLM, lp.evalCLM_comp_mapCLM]; simp [lp.evalCLM_apply, smul_eq_mul]

private theorem multRepCLM_ell2Basis (G : Type*) [TopologicalSpace G]
    (f : C₀(G, ℂ)) (x : G) : multRepCLM G f (ell2Basis G x) = f x • ell2Basis G x := by
  classical
  ext y; rw [multRepCLM_apply]
  by_cases hy : y = x <;> simp [hy, ell2Basis_apply_self, ell2Basis_apply_of_ne]

private noncomputable def multRep (G : Type*) [TopologicalSpace G] :
    C₀(G, ℂ) →⋆ₙₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) where
  toFun := multRepCLM G
  map_zero' := ContinuousLinearMap.ext fun _ ↦ lp.ext (funext fun _ ↦ by simp [multRepCLM_apply])
  map_add' _ _ := by ext; simp [multRepCLM_apply, add_mul]
  map_smul' _ _ := by ext; simp [multRepCLM_apply, mul_assoc]
  map_mul' _ _ := by ext; simp [multRepCLM_apply, mul_assoc]
  map_star' f := ContinuousLinearMap.ext fun ξ ↦ lp.ext <| funext fun x ↦ by
    classical
    change multRepCLM G (star f) ξ x = (star (multRepCLM G f) ξ) x
    rw [multRepCLM_apply, ContinuousLinearMap.star_eq_adjoint]
    conv_rhs => rw [← inner_ell2Basis_left, ContinuousLinearMap.adjoint_inner_right]
    rw [multRepCLM_ell2Basis, inner_smul_left, inner_ell2Basis_left]; simp

private theorem multRep_injective (G : Type*) [TopologicalSpace G] :
    Function.Injective (multRep G) := fun _ _ hfg ↦ by
  ext x; simpa [multRep, multRepCLM_apply, ell2Basis_apply_self] using
    congrArg (fun T ↦ T (ell2Basis G x) x) hfg

private theorem multRep_single_one_comp_leftRegularCLM (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [DecidableEq G] (r s : G) :
    multRep G (ZeroAtInftyContinuousMap.single r 1) ∘L leftRegularCLM G (r * s⁻¹) =
      InnerProductSpace.rankOne ℂ (ell2Basis G r) (ell2Basis G s) := by
  refine ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun x ↦ ?_)
  change multRepCLM G (ZeroAtInftyContinuousMap.single r 1) (leftRegularCLM G (r * s⁻¹) ξ) x = _
  rw [multRepCLM_apply, leftRegularCLM_apply, ZeroAtInftyContinuousMap.single_apply,
    InnerProductSpace.rankOne_apply, lp.coeFn_smul, Pi.smul_apply, inner_ell2Basis_left,
    smul_eq_mul]
  by_cases hxr : x = r
  · subst hxr; simp [ell2Basis_apply_self, mul_inv_rev, mul_assoc]
  · simp [hxr]

private theorem summable_prod_lp_norm_sq (G : Type*)
    (ξ : lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :
    Summable (fun p : G × G ↦ ‖ξ p.1 p.2‖ ^ 2) ∧ ∑' p : G × G, ‖ξ p.1 p.2‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have hts : ∀ h : G, ∑' y, ‖ξ h y‖ ^ 2 = ‖ξ h‖ ^ 2 := fun h ↦ (norm_sq_lp_eq_tsum (ξ h)).tsum_eq
  have hprod : Summable fun p : G × G ↦ ‖ξ p.1 p.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr
      ⟨fun h ↦ (norm_sq_lp_eq_tsum (ξ h)).summable,
        by simp_rw [hts]; exact (norm_sq_lp_eq_tsum ξ).summable⟩
  exact ⟨hprod, by rw [hprod.tsum_prod]; simp_rw [hts]; exact (norm_sq_lp_eq_tsum ξ).tsum_eq⟩

private theorem memLp_reindex (G : Type*) (σ : G × G ≃ G × G)
    (ξ : lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :
    (∀ k : G, Memℓp (fun z ↦ ξ (σ (k, z)).1 (σ (k, z)).2) 2) ∧
      ∀ hrow : ∀ k : G, Memℓp (fun z ↦ ξ (σ (k, z)).1 (σ (k, z)).2) 2,
        Memℓp (fun k ↦ (⟨fun z ↦ ξ (σ (k, z)).1 (σ (k, z)).2, hrow k⟩ : lp (fun _ : G ↦ ℂ) 2))
          2 := by
  obtain ⟨hrow_sum, houter_sum⟩ := (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mp
    ((Equiv.summable_iff σ).mpr (summable_prod_lp_norm_sq G ξ).1)
  refine ⟨fun k ↦ (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hrow_sum k),
    fun hrow' ↦ (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr ?_⟩
  have hnorm_eq : ∀ k : G, ‖(⟨fun z ↦ ξ (σ (k, z)).1 (σ (k, z)).2, hrow' k⟩ :
      lp (fun _ : G ↦ ℂ) 2)‖ ^ (2 : ENNReal).toReal =
      ∑' z, ‖ξ (σ (k, z)).1 (σ (k, z)).2‖ ^ 2 := fun k ↦ by
    have hs := (norm_sq_lp_eq_tsum ⟨fun z ↦ ξ (σ (k, z)).1 (σ (k, z)).2, hrow' k⟩).tsum_eq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]; exact hs.symm
  simpa only [hnorm_eq] using houter_sum

private noncomputable def reindexLpLM (G : Type*) (σ : G × G ≃ G × G) :
    lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 →ₗ[ℂ] lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 where
  toFun ξ := ⟨fun k ↦ ⟨_, (memLp_reindex G σ ξ).1 k⟩, (memLp_reindex G σ ξ).2 _⟩
  map_add' _ _ := by ext _ _; rfl
  map_smul' _ _ := by ext _ _; rfl

private theorem norm_reindexLpLM_le (G : Type*) (σ : G × G ≃ G × G)
    (ξ : lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) : ‖reindexLpLM G σ ξ‖ ≤ ‖ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  obtain ⟨hprod, hsum⟩ := summable_prod_lp_norm_sq G ξ
  have hinner : ∀ k : G, ‖reindexLpLM G σ ξ k‖ ^ 2 = ∑' z, ‖ξ (σ (k, z)).1 (σ (k, z)).2‖ ^ 2 :=
    fun k ↦ (norm_sq_lp_eq_tsum (reindexLpLM G σ ξ k)).tsum_eq.symm
  rw [← (norm_sq_lp_eq_tsum (reindexLpLM G σ ξ)).tsum_eq, ← hsum]
  simp_rw [hinner]
  exact le_of_eq <| (((Equiv.summable_iff σ).mpr hprod).tsum_prod).symm.trans
    (Equiv.tsum_eq σ fun q ↦ ‖ξ q.1 q.2‖ ^ 2)

private noncomputable def greenSwapLI (G : Type*) [Group G] :
    lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 :=
  let σ : G × G ≃ G × G := ⟨fun p ↦ (p.2 * p.1, p.1⁻¹), fun p ↦ (p.2⁻¹, p.1 * p.2),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  LinearIsometryEquiv.ofBounds
    { __ := reindexLpLM G σ, invFun := reindexLpLM G σ.symm
      left_inv := fun _ ↦ by ext; simp [reindexLpLM, σ]
      right_inv := fun _ ↦ by ext; simp [reindexLpLM, σ] }
    (norm_reindexLpLM_le G σ) (norm_reindexLpLM_le G σ.symm)

private theorem greenSwapLI_symm_single (G : Type*) [Group G] [DecidableEq G] (k z : G) :
    (greenSwapLI G).symm (lp.single 2 k (ell2Basis G z)) =
      lp.single 2 (z * k) (ell2Basis G k⁻¹) := by
  refine lp.ext (funext fun h ↦ lp.ext (funext fun y ↦ ?_))
  change (lp.single (E := fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 k (ell2Basis G z) y⁻¹) (h * y) =
    (lp.single (E := fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 (z * k) (ell2Basis G k⁻¹) h) y
  by_cases hh : h = z * k <;> by_cases hy : y = k⁻¹
  · subst hh hy; simp [ell2Basis_apply_self]
  · subst hh; have hyk : y⁻¹ ≠ k := fun hc ↦ hy (by rw [← hc, inv_inv])
    simp [hyk, ell2Basis_apply_of_ne hy]
  · subst hy; have hne : h * k⁻¹ ≠ z := fun hc ↦ hh (by rw [← hc, inv_mul_cancel_right])
    simp [hh, ell2Basis_apply_of_ne hne]
  · have hyk : y⁻¹ ≠ k := fun hc ↦ hy (by rw [← hc, inv_inv])
    simp [hh, hyk]

private theorem greenSwapLI_single (G : Type*) [Group G] [DecidableEq G] (h y : G) :
    greenSwapLI G (lp.single 2 h (ell2Basis G y)) = lp.single 2 y⁻¹ (ell2Basis G (h * y)) := by
  simpa using congrArg (greenSwapLI G) (greenSwapLI_symm_single G y⁻¹ (h * y)).symm

private theorem conj_greenSwap_toDiscreteRegular_ofSingle (G : Type*) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (g : G) (a : C₀(G, ℂ)) :
    conjStarAlgEquiv (greenSwapLI G)
        (toDiscreteRegular (ofZeroAtInfty G G) (multRep G)
          (ofSingle (ofZeroAtInfty G G) g a)) =
      lp.ampliation G 2 (multRep G a ∘L leftRegularCLM G g) := by
  classical
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤) fun k ↦
    lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤) fun z ↦
      ContinuousLinearMap.ext fun c ↦ ?_
  let emb : ℂ →L[ℂ] lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 :=
    (lp.singleContinuousLinearMap ℂ (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 k).comp
      (lp.singleContinuousLinearMap ℂ (fun _ : G ↦ ℂ) 2 z)
  have h1 : ((conjStarAlgEquiv (greenSwapLI G) (toDiscreteRegular (ofZeroAtInfty G G) (multRep G)
      (ofSingle (ofZeroAtInfty G G) g a))).comp emb) (1 : ℂ) =
      ((lp.ampliation G 2 (multRep G a ∘L leftRegularCLM G g)).comp emb) (1 : ℂ) := by
    simp only [emb, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
    change greenSwapLI G (toDiscreteRegular (ofZeroAtInfty G G) (multRep G)
      (ofSingle (ofZeroAtInfty G G) g a) ((greenSwapLI G).symm (lp.single 2 k (ell2Basis G z)))) =
      lp.ampliation G 2 (multRep G a ∘L leftRegularCLM G g) (lp.single 2 k (ell2Basis G z))
    rw [greenSwapLI_symm_single, toDiscreteRegular_ofSingle_single, lp.ampliation_single,
      ContinuousLinearMap.comp_apply, leftRegularCLM_ell2Basis]
    change greenSwapLI G (lp.single 2 (g * (z * k))
      (multRepCLM G (ofZeroAtInfty G G (g * (z * k))⁻¹ a) (ell2Basis G k⁻¹))) =
      lp.single 2 k (multRepCLM G a (ell2Basis G (g * z)))
    rw [multRepCLM_ell2Basis, multRepCLM_ell2Basis, ofZeroAtInfty_apply_apply, smul_eq_mul,
      inv_inv, mul_assoc, mul_inv_cancel_right, lp.single_smul, map_smul, greenSwapLI_single,
      lp.single_smul, inv_inv, mul_assoc, mul_inv_cancel_right]
  simpa only [emb, ContinuousLinearMap.comp_apply, ← map_smul, smul_eq_mul, mul_one] using
    congrArg (c • ·) h1

private theorem rankOne_mem_compactTwoSidedIdeal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u v : H) :
    InnerProductSpace.rankOne ℂ u v ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
  rw [← SetLike.mem_coe, ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
  refine subset_closure ((Submodule.fg_iff_finiteDimensional _).mpr ?_)
  exact Submodule.finiteDimensional_of_le (show _ ≤ Submodule.span ℂ {u} from by
    rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))

private noncomputable def greenPsi (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    DiscreteReducedCrossedProduct (ofZeroAtInfty G G) →⋆ₙₐ[ℂ]
      (lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 →L[ℂ]
        lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :=
  (conjStarAlgEquiv (greenSwapLI G)).toNonUnitalStarAlgHom.comp
    (toDiscreteRegular (ofZeroAtInfty G G) (multRep G))

private theorem isometry_greenPsi (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Isometry (greenPsi G) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    simp only [greenPsi, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      norm_conjStarAlgEquiv, norm_toDiscreteRegular _ _ (multRep_injective G)]

private theorem isClosed_range_greenPsi (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsClosed (Set.range (greenPsi G)) :=
  (isometry_greenPsi G).isClosedEmbedding.isClosed_range

private noncomputable def greenAmp (G : Type*) :
    (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →⋆ₙₐ[ℂ]
      (lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 →L[ℂ]
        lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :=
  { toFun := lp.ampliation G 2, map_zero' := map_zero _
    map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ map_smul _ _ _
    map_mul' := lp.ampliation_mul, map_star' := fun T ↦ (lp.star_ampliation T).symm }

private theorem isometry_greenAmp (G : Type*) [Nonempty G] : Isometry (greenAmp G) :=
  AddMonoidHomClass.isometry_of_norm _ fun T ↦ NonUnitalStarAlgHom.norm_map (greenAmp G)
    (lp.ampliation_injective (ι := G) (p := 2) (X := lp (fun _ : G ↦ ℂ) 2)) T

private theorem isClosed_greenAmp_compact (G : Type*) [Nonempty G] :
    IsClosed ((greenAmp G) '' (ContinuousLinearMap.compactTwoSidedIdeal ℂ
      (lp (fun _ : G ↦ ℂ) 2) :
      Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))) :=
  (isometry_greenAmp G).isClosedEmbedding.isClosed_iff_image_isClosed.mp
    ContinuousLinearMap.instIsClosedCompactTwoSidedIdeal

private theorem greenAmp_rankOne_eq_greenPsi (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [DecidableEq G] (r s : G) :
    greenAmp G (InnerProductSpace.rankOne ℂ (ell2Basis G r) (ell2Basis G s)) =
      greenPsi G (ofSingle (ofZeroAtInfty G G) (r * s⁻¹)
        (ZeroAtInftyContinuousMap.single r 1)) := by
  simp only [greenPsi, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply]
  rw [conj_greenSwap_toDiscreteRegular_ofSingle, multRep_single_one_comp_leftRegularCLM]; rfl

private theorem greenPsi_ofSingle_mem_image_compact (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) (a : C₀(G, ℂ)) :
    greenPsi G (ofSingle (ofZeroAtInfty G G) g a) ∈
      (greenAmp G) '' (ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2) :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) := by
  classical
  let φ : C₀(G, ℂ) →+ DiscreteReducedCrossedProduct (ofZeroAtInfty G G) :=
    { toFun := ofSingle (ofZeroAtInfty G G) g, map_zero' := ofSingle_zero _ g
      map_add' := ofSingle_add _ g }
  have hcont : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun f ↦ by
    rw [one_mul]; exact (norm_ofSingle (ofZeroAtInfty G G) g f).le
  have hsum : HasSum (fun r ↦ greenPsi G (ofSingle (ofZeroAtInfty G G) g
      (a r • ZeroAtInftyContinuousMap.single r 1)))
      (greenPsi G (ofSingle (ofZeroAtInfty G G) g a)) :=
    ((ZeroAtInftyContinuousMap.hasSum_smul_single_one a).map φ hcont).map
      (greenPsi G).toAddMonoidHom (isometry_greenPsi G).continuous
  rw [HasSum, SummationFilter.unconditional_filter] at hsum
  refine (isClosed_greenAmp_compact G).mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun s ↦ ?_)
  refine ⟨∑ r ∈ s, a r • InnerProductSpace.rankOne ℂ (ell2Basis G r) (ell2Basis G (g⁻¹ * r)),
    sum_mem fun r _ ↦ TwoSidedIdeal.smul_mem_of_isClosed _ (a r)
      (rankOne_mem_compactTwoSidedIdeal _ _), ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hg : r * (g⁻¹ * r)⁻¹ = g := by simp [mul_inv_rev]
  rw [map_smul (greenAmp G), greenAmp_rankOne_eq_greenPsi G r (g⁻¹ * r), hg,
    ← map_smul (greenPsi G), ← ofSingle_smul]

private theorem greenPsi_mem_image_compact (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (x : DiscreteReducedCrossedProduct (ofZeroAtInfty G G)) :
    ∃ K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2),
      greenAmp G K = greenPsi G x :=
  induction_on_ofSingle (ofZeroAtInfty G G) x
    ((isClosed_greenAmp_compact G).preimage (isometry_greenPsi G).continuous)
    ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
    (fun g a ↦ greenPsi_ofSingle_mem_image_compact G g a)
    fun _ _ ⟨K₁, hK₁, heq₁⟩ ⟨K₂, hK₂, heq₂⟩ ↦
      ⟨K₁ + K₂, add_mem hK₁ hK₂, by rw [map_add (greenAmp G), heq₁, heq₂, map_add]⟩

private theorem lp_single_eq_smul_ell2Basis {G : Type*} [DecidableEq G] (g : G) (c : ℂ) :
    lp.single 2 g c = c • ell2Basis G g := by
  ext x; by_cases hx : x = g <;> simp [hx, ell2Basis_apply_self, ell2Basis_apply_of_ne]

private theorem greenAmp_rankOne_ell2Basis_mem_range (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (r : G) (v : lp (fun _ : G ↦ ℂ) 2) :
    greenAmp G (InnerProductSpace.rankOne ℂ (ell2Basis G r) v) ∈ Set.range (greenPsi G) := by
  classical
  let Φr : lp (fun _ : G ↦ ℂ) 2 →+ (lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 →L[ℂ]
      lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :=
    { toFun := fun y ↦ greenAmp G (InnerProductSpace.rankOne ℂ (ell2Basis G r) y)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hcont : Continuous Φr := (isometry_greenAmp G).continuous.comp
    (InnerProductSpace.rankOne ℂ (ell2Basis G r)).continuous
  refine (isClosed_range_greenPsi G).mem_of_tendsto
    ((lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) v).map Φr hcont)
    (Filter.Eventually.of_forall fun s ↦ (greenPsi G).range.toSubmodule.sum_mem fun i _ ↦ ?_)
  change greenAmp G (InnerProductSpace.rankOne ℂ (ell2Basis G r) (lp.single 2 i (v i))) ∈
    (greenPsi G).range.toSubmodule
  rw [lp_single_eq_smul_ell2Basis, map_smulₛₗ, starRingEnd_apply, map_smul,
    greenAmp_rankOne_eq_greenPsi]
  exact (greenPsi G).range.toSubmodule.smul_mem _ ⟨_, rfl⟩

private theorem greenAmp_rankOne_mem_range (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (u v : lp (fun _ : G ↦ ℂ) 2) :
    greenAmp G (InnerProductSpace.rankOne ℂ u v) ∈ Set.range (greenPsi G) := by
  classical
  let Φv : lp (fun _ : G ↦ ℂ) 2 →+ (lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2 →L[ℂ]
      lp (fun _ : G ↦ lp (fun _ : G ↦ ℂ) 2) 2) :=
    { toFun := fun w ↦ greenAmp G ((InnerProductSpace.rankOne ℂ w) v)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  let L : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ InnerProductSpace.rankOne ℂ w v
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
      ‖v‖ fun w ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [InnerProductSpace.rankOne_apply, norm_smul]
        calc ‖⟪v, x⟫_ℂ‖ * ‖w‖ ≤ (‖v‖ * ‖x‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) v x) (norm_nonneg w)
          _ = ‖v‖ * ‖w‖ * ‖x‖ := by ring
  refine (isClosed_range_greenPsi G).mem_of_tendsto
    ((lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) u).map Φv
      ((isometry_greenAmp G).continuous.comp L.continuous))
    (Filter.Eventually.of_forall fun s ↦ (greenPsi G).range.toSubmodule.sum_mem fun r _ ↦ ?_)
  change greenAmp G (InnerProductSpace.rankOne ℂ (lp.single 2 r (u r)) v) ∈
    (greenPsi G).range.toSubmodule
  rw [lp_single_eq_smul_ell2Basis, map_smul, smul_apply, map_smul]
  exact (greenPsi G).range.toSubmodule.smul_mem _ (greenAmp_rankOne_ell2Basis_mem_range G r v)

private theorem compact_mem_range_greenPsi (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G]
    (y : ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2))) :
    ∃ x : DiscreteReducedCrossedProduct (ofZeroAtInfty G G),
      greenPsi G x = greenAmp G (y : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := by
  classical
  rcases y with ⟨K, hK⟩; change ∃ x, greenPsi G x = greenAmp G K
  rw [← SetLike.mem_coe, ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange]
    at hK
  refine closure_minimal (fun R hR ↦ ?_)
    ((isClosed_range_greenPsi G).preimage (isometry_greenAmp G).continuous) hK
  let W : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2) := LinearMap.range (R : lp (fun _ : G ↦ ℂ) 2 →ₗ[ℂ] _)
  have : FiniteDimensional ℂ W := .of_fg hR
  let b := stdOrthonormalBasis ℂ W
  have hsum : R = ∑ i, InnerProductSpace.rankOne ℂ (b i : lp (fun _ : G ↦ ℂ) 2)
      (ContinuousLinearMap.adjoint R (b i : lp (fun _ : G ↦ ℂ) 2)) :=
    ContinuousLinearMap.ext fun x ↦ by
      have hval := congrArg Subtype.val (b.sum_repr ⟨R x, ⟨x, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
        OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] at hval
      rw [← hval, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  change greenAmp G R ∈ Set.range (greenPsi G); rw [hsum, map_sum]
  exact (greenPsi G).range.toSubmodule.sum_mem fun i _ ↦ greenAmp_rankOne_mem_range G _ _

private noncomputable def greenToCompact (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (x : DiscreteReducedCrossedProduct (ofZeroAtInfty G G)) :
    ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2)) :=
  ⟨(greenPsi_mem_image_compact G x).choose, (greenPsi_mem_image_compact G x).choose_spec.1⟩

private theorem greenAmp_greenToCompact (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (x : DiscreteReducedCrossedProduct (ofZeroAtInfty G G)) :
    greenAmp G (greenToCompact G x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) =
      greenPsi G x := (greenPsi_mem_image_compact G x).choose_spec.2

private theorem greenToCompact_eq (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {x : DiscreteReducedCrossedProduct (ofZeroAtInfty G G)}
    {y : ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2))}
    (h : greenAmp G (y : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = greenPsi G x) :
    greenToCompact G x = y :=
  Subtype.ext <| lp.ampliation_injective (ι := G) (p := 2) (X := lp (fun _ : G ↦ ℂ) 2) <|
    (greenAmp_greenToCompact G x).trans h.symm

/-- **Green's discrete Stone--von Neumann imprimitivity theorem**: $C_0(G) \rtimes_r G$ (under
left translation) is $\ast$-isomorphic to $\mathcal{K}(\ell^2(G))$. -/
noncomputable def greenImprimitivityEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    @StarAlgEquiv ℂ (DiscreteReducedCrossedProduct (ofZeroAtInfty G G))
      ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2))
      inferInstance inferInstance inferInstance
      (inferInstance : NonUnitalRing
        ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2))).toMul
      inferInstance inferInstance inferInstance inferInstance :=
  let m := (inferInstance : NonUnitalRing
    ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : G ↦ ℂ) 2))).toMul
  @StarAlgEquiv.mk ℂ _ _ inferInstance inferInstance inferInstance m
    inferInstance inferInstance inferInstance inferInstance
    (@StarRingEquiv.mk _ _ inferInstance inferInstance inferInstance m inferInstance inferInstance
      (@RingEquiv.mk _ _ inferInstance m inferInstance inferInstance
        { toFun := greenToCompact G, invFun := fun y ↦ (compact_mem_range_greenPsi G y).choose
          left_inv := fun x ↦ (isometry_greenPsi G).injective
            (((compact_mem_range_greenPsi G (greenToCompact G x)).choose_spec).trans
              (greenAmp_greenToCompact G x))
          right_inv := fun y ↦ Subtype.ext (lp.ampliation_injective (ι := G) (p := 2)
            (X := lp (fun _ : G ↦ ℂ) 2)
            ((greenAmp_greenToCompact G _).trans (compact_mem_range_greenPsi G y).choose_spec)) }
        (fun _ _ ↦ greenToCompact_eq G <| by
          change greenAmp G ((greenToCompact G _ : _) * (greenToCompact G _ : _)) = _
          rw [map_mul (greenAmp G), greenAmp_greenToCompact, greenAmp_greenToCompact, map_mul])
        (fun _ _ ↦ greenToCompact_eq G <| by
          change greenAmp G ((greenToCompact G _ : _) + (greenToCompact G _ : _)) = _
          rw [map_add (greenAmp G), greenAmp_greenToCompact, greenAmp_greenToCompact, map_add]))
      (fun _ ↦ greenToCompact_eq G <| by
        rw [TwoSidedIdeal.coe_star, map_star (greenAmp G), greenAmp_greenToCompact, map_star]))
    (fun _ _ ↦ greenToCompact_eq G <| by
      rw [TwoSidedIdeal.coe_smul_complex, map_smul (greenAmp G),
        greenAmp_greenToCompact, map_smul])

@[simp] theorem coe_greenImprimitivityEquiv_ofSingle (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) (a : C₀(G, ℂ)) (ξ : lp (fun _ : G ↦ ℂ) 2) (r : G) :
    (greenImprimitivityEquiv G (ofSingle (ofZeroAtInfty G G) g a) :
        lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) ξ r = a r * ξ (g⁻¹ * r) := by
  have heq : (greenImprimitivityEquiv G (ofSingle (ofZeroAtInfty G G) g a) :
      lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = multRep G a ∘L leftRegularCLM G g := by
    apply lp.ampliation_injective (ι := G) (p := 2) (X := lp (fun _ : G ↦ ℂ) 2)
    change greenAmp G (greenToCompact G (ofSingle (ofZeroAtInfty G G) g a) : _) = _
    rw [greenAmp_greenToCompact]; exact conj_greenSwap_toDiscreteRegular_ofSingle G g a
  rw [heq]; change multRepCLM G a (leftRegularCLM G g ξ) r = _
  rw [multRepCLM_apply, leftRegularCLM_apply]

end GreenImprimitivity
end DiscreteReducedCrossedProduct
end WithDiscreteBorel
end CStarAlgebra
