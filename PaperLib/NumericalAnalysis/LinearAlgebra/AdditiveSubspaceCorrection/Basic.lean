module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Oswald Additive Subspace Correction, Splitting Preconditioners, and Weighted Nodal Riesz Maps

Hilbert-space additive subspace correction (Oswald's lemma), splitting preconditioners, and
weighted nodal diagonal Riesz operators:

1. **Oswald additive subspace correction**: for bounded linear maps $E_i : U_i \to U$ with
   surjective sum and coercive symmetric Riesz maps $R_i : U_i' \xrightarrow{\sim} U_i$,
   $G = \sum_i E_i R_i E_i'$ is a topological isomorphism $U' \xrightarrow{\sim} U$ satisfying
   $(G^{-1} u)(u) = \inf_{\sum_i E_i u_i = u} \sum_i (R_i^{-1} u_i)(u_i)$ with unique minimizer
   $u_i = R_i (E_i' G^{-1} u)$, Rayleigh spectral sandwich, and sharpness counterexamples.
2. **Splitting preconditioners**: spectral equivalence preservation with constants
   $(\min_j \alpha_j) / c_2$ and $(\max_j \beta_j) / c_1$, plus two-component specialization.
3. **Weighted diagonal / nodal Riesz operator**: $\psi \mapsto \sum_k w_k^{-1} \psi(b_k) b_k$ with
   exact inverse energy $\sum_k w_k (b^{\mathrm{repr}}(u)_k)^2$.

## Main declarations

- `InnerProductSpace.additiveSubspaceOp`, `InnerProductSpace.additiveSubspaceEquiv`,
  `InnerProductSpace.subspaceDecompInf`, `InnerProductSpace.subspaceDecomp_pythagorean`,
  `InnerProductSpace.isLeast_subspaceDecomp`,
  `InnerProductSpace.additiveSubspaceEquiv_symm_apply_eq_subspaceDecompInf`,
  `InnerProductSpace.existsUnique_subspaceDecomp_minimizer`,
  `InnerProductSpace.additiveSubspaceEquiv_spectral_sandwich`,
  `InnerProductSpace.additiveSubspace_partialSum_tendsto_atTop_nat`,
  `InnerProductSpace.exists_surjective_sum_union_range_ne_univ`.
- `InnerProductSpace.splittingPreconditioner_bounds`,
  `InnerProductSpace.splittingPreconditioner_two_bounds`.
- `InnerProductSpace.weightedNodalRiesz`, `InnerProductSpace.weightedNodalRieszInv`,
  `InnerProductSpace.weightedNodalRieszEquiv`,
  `InnerProductSpace.weightedNodalRieszEquiv_symm_apply_self`,
  `InnerProductSpace.exists_weightedNodalRiesz_fin_two`.
-/

public section

open scoped InnerProductSpace

namespace InnerProductSpace

section DualHelpers

private lemma clm_apply_le_opNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (φ : StrongDual ℝ X) (u : X) : φ u ≤ ‖φ‖ * ‖u‖ :=
  (le_abs_self (φ u)).trans (by simpa only [Real.norm_eq_abs] using φ.le_opNorm u)

private lemma symm_quad_cs {X : Type*} [AddCommGroup X] [Module ℝ X]
    (B : X → X → ℝ) (h_add_l : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y)
    (h_smul_l : ∀ (r : ℝ) x y, B (r • x) y = r * B x y) (h_symm : ∀ x y, B x y = B y x)
    (h_nonneg : ∀ x, 0 ≤ B x x) (x y : X) : (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad : ∀ t : ℝ, 0 ≤ B y y * t ^ 2 + 2 * B x y * t + B x x := fun t ↦ by
    have h0 := h_nonneg (x + t • y)
    have hexp : B (x + t • y) (x + t • y) = B y y * t ^ 2 + 2 * B x y * t + B x x := by
      rw [h_add_l, h_smul_l, h_symm x (x + t • y), h_symm y (x + t • y),
        h_add_l, h_add_l, h_smul_l, h_smul_l, h_symm y x]
      ring
    linarith
  by_cases hy : B y y = 0
  · have hxy : B x y = 0 := by
      by_contra hne
      have hbad := hquad (-(B x x + 1) / (2 * B x y))
      rw [hy, zero_mul, zero_add, show 2 * B x y * (-(B x x + 1) / (2 * B x y)) + B x x = -1 by
        field_simp [mul_ne_zero two_ne_zero hne]; ring] at hbad
      linarith
    simp [hy, hxy]
  · have hy_pos : 0 < B y y := lt_of_le_of_ne (h_nonneg y) (Ne.symm hy)
    have hmin := hquad (-(B x y) / B y y)
    rw [show B y y * (-(B x y) / B y y) ^ 2 + 2 * B x y * (-(B x y) / B y y) + B x x =
        (B x x * B y y - (B x y) ^ 2) / B y y by field_simp [hy_pos.ne']; ring,
      div_nonneg_iff] at hmin
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma dualToPrimal_symm_symm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : StrongDual ℝ X ≃L[ℝ] X) (h_symm : ∀ φ ψ : StrongDual ℝ X, φ (R ψ) = ψ (R φ))
    (u v : X) : (R.symm u) v = (R.symm v) u := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h_symm (R.symm u) (R.symm v)

private lemma dualToPrimal_symm_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : StrongDual ℝ X ≃L[ℝ] X) (h_nonneg : ∀ φ : StrongDual ℝ X, 0 ≤ φ (R φ))
    (u : X) : 0 ≤ (R.symm u) u := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h_nonneg (R.symm u)

private lemma primalToDual_cs {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] StrongDual ℝ X) (h_symm : ∀ x y, (T x) y = (T y) x)
    (h_nonneg : ∀ x, 0 ≤ (T x) x) (x y : X) : ((T x) y) ^ 2 ≤ (T x) x * (T y) y :=
  symm_quad_cs (fun u v ↦ (T u) v) (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]) h_symm h_nonneg x y

private lemma dualToPrimal_symm_eq_zero_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : StrongDual ℝ X ≃L[ℝ] X) {c : ℝ} (hc : 0 < c)
    (h_coerc : ∀ φ : StrongDual ℝ X, c * ‖φ‖ ^ 2 ≤ φ (R φ)) (u : X) :
    (R.symm u) u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  have hle : c * ‖R.symm u‖ ^ 2 ≤ 0 := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, h0] using h_coerc (R.symm u)
  have hsymm0 : R.symm u = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)))
  calc u = R (R.symm u) := (R.apply_symm_apply u).symm
    _ = 0 := by rw [hsymm0, map_zero]

private lemma dual_bounds_of_primal_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : StrongDual ℝ X ≃L[ℝ] X) (hG_symm : ∀ ψ χ : StrongDual ℝ X, ψ (G χ) = χ (G ψ))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hprimal : ∀ u : X, c₁ * ‖u‖ ^ 2 ≤ (G.symm u) u ∧ (G.symm u) u ≤ c₂ * ‖u‖ ^ 2)
    (φ : StrongDual ℝ X) : c₂⁻¹ * ‖φ‖ ^ 2 ≤ φ (G φ) ∧ φ (G φ) ≤ c₁⁻¹ * ‖φ‖ ^ 2 := by
  let u : X := G φ
  have hφ_eq : G.symm u = φ := G.symm_apply_apply φ
  have hval : φ (G φ) = (G.symm u) u := by rw [hφ_eq]
  have hG_nonneg : ∀ w : X, 0 ≤ (G.symm w) w := fun w ↦ le_trans (by positivity) (hprimal w).1
  constructor
  · have hφ_le : ‖φ‖ ≤ Real.sqrt (c₂ * φ (G φ)) := by
      apply ContinuousLinearMap.opNorm_le_bound φ (Real.sqrt_nonneg _) fun v ↦ ?_
      have hcs := primalToDual_cs G.symm.toContinuousLinearMap
        (dualToPrimal_symm_symm G hG_symm) hG_nonneg u v
      change ((G.symm u) v) ^ 2 ≤ (G.symm u) u * (G.symm v) v at hcs
      rw [← hval, hφ_eq] at hcs
      have hsq : (φ v) ^ 2 ≤ (Real.sqrt (c₂ * φ (G φ)) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hc₂.le (hval ▸ hG_nonneg u))]
        linarith [mul_le_mul_of_nonneg_left (hprimal v).2 (hval ▸ hG_nonneg u)]
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))]
      exact Real.sqrt_le_sqrt hsq
    rw [inv_mul_le_iff₀ hc₂]
    calc ‖φ‖ ^ 2 ≤ (Real.sqrt (c₂ * φ (G φ))) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg φ, Real.sqrt_nonneg (c₂ * φ (G φ))]) hφ_le
      _ = c₂ * φ (G φ) := Real.sq_sqrt (mul_nonneg hc₂.le (hval ▸ hG_nonneg u))
  · have hle : c₁ * ‖u‖ ^ 2 ≤ ‖φ‖ * ‖u‖ :=
      (hprimal u).1.trans (by rw [hφ_eq]; exact clm_apply_le_opNorm φ u)
    by_cases hu : ‖u‖ = 0
    · rw [show φ (G φ) = φ u from rfl, norm_eq_zero.mp hu, map_zero]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      have hu_le : ‖u‖ ≤ c₁⁻¹ * ‖φ‖ := by rw [le_inv_mul_iff₀ hc₁]; nlinarith
      calc φ (G φ) = φ u := rfl
        _ ≤ ‖φ‖ * (c₁⁻¹ * ‖φ‖) := (clm_apply_le_opNorm φ u).trans
            (mul_le_mul_of_nonneg_left hu_le (norm_nonneg φ))
        _ = c₁⁻¹ * ‖φ‖ ^ 2 := by ring

private lemma primal_bounds_of_dual_bounds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X]
    (G : StrongDual ℝ X ≃L[ℝ] X) (h_symm : ∀ φ ψ : StrongDual ℝ X, φ (G ψ) = ψ (G φ))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h_bounds : ∀ φ : StrongDual ℝ X, α * ‖φ‖ ^ 2 ≤ φ (G φ) ∧ φ (G φ) ≤ β * ‖φ‖ ^ 2)
    (u : X) : β⁻¹ * ‖u‖ ^ 2 ≤ (G.symm u) u ∧ (G.symm u) u ≤ α⁻¹ * ‖u‖ ^ 2 := by
  let φ : StrongDual ℝ X := G.symm u
  have hGu : G φ = u := G.apply_symm_apply u
  have hnonneg : ∀ ψ : StrongDual ℝ X, 0 ≤ ψ (G ψ) := fun ψ ↦
    le_trans (by positivity) (h_bounds ψ).1
  constructor
  · have hcs := symm_quad_cs (fun ψ χ : StrongDual ℝ X ↦ ψ (G χ))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) h_symm hnonneg (toDual ℝ X u) φ
    have h1 : (toDual ℝ X u) (G φ) = ‖u‖ ^ 2 := by
      rw [hGu, toDual_apply_apply, real_inner_self_eq_norm_sq]
    have h2 : (toDual ℝ X u) (G (toDual ℝ X u)) ≤ β * ‖u‖ ^ 2 := by
      simpa only [LinearIsometryEquiv.norm_map] using (h_bounds (toDual ℝ X u)).2
    rw [h1, hGu] at hcs
    have h4 : (‖u‖ ^ 2) ^ 2 ≤ β * ‖u‖ ^ 2 * φ u :=
      hcs.trans (mul_le_mul_of_nonneg_right h2 (dualToPrimal_symm_nonneg G hnonneg u))
    by_cases hu : ‖u‖ = 0
    · rw [hu]; simp [dualToPrimal_symm_nonneg G hnonneg u]
    · have := sq_pos_of_ne_zero hu; rw [inv_mul_le_iff₀ hβ]; nlinarith
  · have hle : α * ‖φ‖ ^ 2 ≤ ‖φ‖ * ‖u‖ :=
      (h_bounds φ).1.trans (by rw [hGu]; exact clm_apply_le_opNorm φ u)
    by_cases hφ : ‖φ‖ = 0
    · rw [show (G.symm u) u = φ u from rfl, norm_eq_zero.mp hφ, zero_apply]; positivity
    · have := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ)
      have hφ_le : ‖φ‖ ≤ α⁻¹ * ‖u‖ := by rw [le_inv_mul_iff₀ hα]; nlinarith
      calc (G.symm u) u = φ u := rfl
        _ ≤ (α⁻¹ * ‖u‖) * ‖u‖ := (clm_apply_le_opNorm φ u).trans
            (mul_le_mul_of_nonneg_right hφ_le (norm_nonneg u))
        _ = α⁻¹ * ‖u‖ ^ 2 := by ring

private lemma ker_bot_and_range_top_of_dual_coercive {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (G : StrongDual ℝ U →L[ℝ] U)
    (h : ∃ c > 0, ∀ φ : StrongDual ℝ U, c * ‖φ‖ ^ 2 ≤ φ (G φ)) :
    LinearMap.ker G.toLinearMap = ⊥ ∧ LinearMap.range G.toLinearMap = ⊤ := by
  rcases h with ⟨c, hc, hG_coerc⟩
  let td : U ≃L[ℝ] StrongDual ℝ U := (toDual ℝ U).toContinuousLinearEquiv
  let B : U →L[ℝ] U →L[ℝ] ℝ := (innerSL ℝ).comp (G.comp td.toContinuousLinearMap)
  have hB_apply : ∀ u v : U, B u v = (toDual ℝ U v) (G (toDual ℝ U u)) := fun u v ↦ by
    change ⟪G (toDual ℝ U u), v⟫_ℝ = _; rw [real_inner_comm, toDual_apply_apply]
  have hB_coerc : IsCoercive B := ⟨c, hc, fun u ↦ by
    rw [hB_apply u u, show c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 by ring]
    simpa only [LinearIsometryEquiv.norm_map] using hG_coerc (toDual ℝ U u)⟩
  let L : U ≃L[ℝ] U := hB_coerc.continuousLinearEquivOfBilin
  have hG_eq : ∀ φ : StrongDual ℝ U, G φ = L (td.symm φ) := fun φ ↦ by
    have hL : L (td.symm φ) = G (td (td.symm φ)) := ext_inner_right ℝ fun v ↦ by
      rw [hB_coerc.continuousLinearEquivOfBilin_apply, hB_apply, toDual_apply_apply,
        real_inner_comm]
      rfl
    rw [hL, td.apply_symm_apply]
  refine ⟨LinearMap.ker_eq_bot.mpr fun φ₁ φ₂ h12 ↦ ?_, LinearMap.range_eq_top.mpr fun u ↦ ?_⟩
  · have h12' : G φ₁ = G φ₂ := h12; rw [hG_eq φ₁, hG_eq φ₂] at h12'
    exact td.symm.injective (L.injective h12')
  · exact ⟨td (L.symm u), by change G (td (L.symm u)) = u; rw [hG_eq, td.symm_apply_apply,
      L.apply_symm_apply]⟩

end DualHelpers

/-! ### Section 1: Oswald Additive Subspace Correction -/

section AdditiveSubspaceDefs

variable {ι : Type*} [Fintype ι] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {U_i : ι → Type*} [∀ i, NormedAddCommGroup (U_i i)] [∀ i, NormedSpace ℝ (U_i i)]
  (E : (i : ι) → U_i i →L[ℝ] U) (R : (i : ι) → StrongDual ℝ (U_i i) ≃L[ℝ] U_i i)

/-- The **additive subspace correction operator** $G = \sum_i E_i R_i E_i' : U' \to U$. -/
noncomputable def additiveSubspaceOp : StrongDual ℝ U →L[ℝ] U :=
  ∑ i : ι, (E i).comp ((R i : StrongDual ℝ (U_i i) →L[ℝ] U_i i).comp ((E i).precomp ℝ))

/-- Definitional expansion of `InnerProductSpace.additiveSubspaceOp`. -/
theorem additiveSubspaceOp_def : additiveSubspaceOp E R =
    ∑ i : ι, (E i).comp ((R i : StrongDual ℝ (U_i i) →L[ℝ] U_i i).comp ((E i).precomp ℝ)) := by
  rfl

@[simp, grind =] theorem additiveSubspaceOp_apply (φ : StrongDual ℝ U) :
    additiveSubspaceOp E R φ = ∑ i : ι, E i (R i (φ.comp (E i))) := by
  simp [additiveSubspaceOp_def]

/-- Dual pairing identity for `InnerProductSpace.additiveSubspaceOp`. -/
theorem apply_additiveSubspaceOp (φ ψ : StrongDual ℝ U) :
    φ (additiveSubspaceOp E R ψ) = ∑ i : ι, (φ.comp (E i)) (R i (ψ.comp (E i))) := by
  simp [additiveSubspaceOp_apply, map_sum]

/-- Self-adjointness of `InnerProductSpace.additiveSubspaceOp` when each `R i` is symmetric. -/
theorem additiveSubspaceOp_symm
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ)) (φ ψ : StrongDual ℝ U) :
    φ (additiveSubspaceOp E R ψ) = ψ (additiveSubspaceOp E R φ) := by
  rw [apply_additiveSubspaceOp, apply_additiveSubspaceOp]
  exact Finset.sum_congr rfl fun i _ ↦ hR_symm i (φ.comp (E i)) (ψ.comp (E i))

/-- Positive semidefiniteness of `InnerProductSpace.additiveSubspaceOp`. -/
theorem additiveSubspaceOp_nonneg (hR_nonneg : ∀ i (φ : StrongDual ℝ (U_i i)), 0 ≤ φ (R i φ))
    (φ : StrongDual ℝ U) : 0 ≤ φ (additiveSubspaceOp E R φ) := by
  rw [apply_additiveSubspaceOp]; exact Finset.sum_nonneg fun i _ ↦ hR_nonneg i (φ.comp (E i))

/-- The **Oswald minimum-energy subspace decomposition infimum**
$\inf \{ \sum_i (R_i^{-1} v_i)(v_i) : \sum_i E_i v_i = u \}$. -/
noncomputable def subspaceDecompInf (u : U) : ℝ :=
  sInf { x : ℝ | ∃ v : (i : ι) → U_i i, (∑ i : ι, E i (v i) = u) ∧
    x = ∑ i : ι, ((R i).symm (v i)) (v i) }

/-- Definitional expansion of `InnerProductSpace.subspaceDecompInf`. -/
theorem subspaceDecompInf_def (u : U) : subspaceDecompInf E R u =
    sInf { x : ℝ | ∃ v : (i : ι) → U_i i, (∑ i : ι, E i (v i) = u) ∧
      x = ∑ i : ι, ((R i).symm (v i)) (v i) } := by
  rfl

end AdditiveSubspaceDefs

section AdditiveSubspaceCorrection

variable {ι : Type*} [Fintype ι]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {U_i : ι → Type*} [∀ i, NormedAddCommGroup (U_i i)]
  [∀ i, InnerProductSpace ℝ (U_i i)] [∀ i, CompleteSpace (U_i i)]
  (E : (i : ι) → U_i i →L[ℝ] U) (R : (i : ι) → StrongDual ℝ (U_i i) ≃L[ℝ] U_i i)

/-- Coercivity of `InnerProductSpace.additiveSubspaceOp` under surjectivity of the sum map
`(u_i) ↦ ∑ i, E i (u_i i)` and coercivity of each local Riesz map `R i`. -/
theorem additiveSubspaceOp_coercive
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) :
    ∃ c > 0, ∀ φ : StrongDual ℝ U, c * ‖φ‖ ^ 2 ≤ φ (additiveSubspaceOp E R φ) := by
  classical
  by_cases hι : Nonempty ι
  · let S : ((i : ι) → U_i i) →L[ℝ] U := ∑ i : ι, (E i).comp (ContinuousLinearMap.proj i)
    have hS_apply : ∀ v : (i : ι) → U_i i, S v = ∑ i : ι, E i (v i) := fun v ↦ by simp [S]
    obtain ⟨M, hM_pos, hM⟩ := S.exists_preimage_norm_le fun u ↦ by
      obtain ⟨v, hv⟩ := hSurj u; exact ⟨v, by rwa [hS_apply]⟩
    choose c_i hc_i_pos hc_i using hR_coerc
    let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c_i
    have hc_min_pos : 0 < c_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hc_i_pos i
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hι
    refine ⟨c_min / (M ^ 2 * (Fintype.card ι : ℝ)), by positivity, fun φ ↦ ?_⟩
    have hφ_le : ‖φ‖ ≤ M * ∑ i : ι, ‖φ.comp (E i)‖ := by
      apply ContinuousLinearMap.opNorm_le_bound φ
        (mul_nonneg hM_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun u ↦ ?_
      obtain ⟨v, hv_eq, hv_norm⟩ := hM u
      calc ‖φ u‖ = ‖∑ i : ι, φ (E i (v i))‖ := by rw [← hv_eq, hS_apply, map_sum]
        _ ≤ ∑ i : ι, ‖φ.comp (E i)‖ * ‖v i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (φ.comp (E i)).le_opNorm (v i))
        _ ≤ ∑ i : ι, ‖φ.comp (E i)‖ * (M * ‖u‖) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ((norm_le_pi_norm v i).trans hv_norm) (norm_nonneg _)
        _ = M * (∑ i : ι, ‖φ.comp (E i)‖) * ‖u‖ := by rw [← Finset.sum_mul]; ring
    have hcs_sum : (∑ i : ι, ‖φ.comp (E i)‖) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, ‖φ.comp (E i)‖ ^ 2 := by
      simpa only [Finset.card_univ] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i ↦ ‖φ.comp (E i)‖)
    have hφ_sq : ‖φ‖ ^ 2 ≤ M ^ 2 * (Fintype.card ι : ℝ) * ∑ i : ι, ‖φ.comp (E i)‖ ^ 2 :=
      (sq_le_sq' (by linarith [norm_nonneg φ]) hφ_le).trans <| by
        nlinarith [mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg M)]
    have hG_ge : c_min * ∑ i : ι, ‖φ.comp (E i)‖ ^ 2 ≤ φ (additiveSubspaceOp E R φ) := by
      rw [apply_additiveSubspaceOp, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
        (Finset.inf'_le c_i (Finset.mem_univ i)) (sq_nonneg _)).trans (hc_i i (φ.comp (E i)))
    have hdiv : ‖φ‖ ^ 2 / (M ^ 2 * (Fintype.card ι : ℝ)) ≤ ∑ i : ι, ‖φ.comp (E i)‖ ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc c_min / (M ^ 2 * (Fintype.card ι : ℝ)) * ‖φ‖ ^ 2
        = c_min * (‖φ‖ ^ 2 / (M ^ 2 * (Fintype.card ι : ℝ))) := by ring
      _ ≤ c_min * ∑ i : ι, ‖φ.comp (E i)‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hc_min_pos.le
      _ ≤ φ (additiveSubspaceOp E R φ) := hG_ge
  · refine ⟨1, zero_lt_one, fun φ ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hι
    have hφ0 : φ = 0 := by
      ext u; obtain ⟨v, hv⟩ := hSurj u; rw [show u = 0 by simpa using hv.symm, map_zero, zero_apply]
    simp [hφ0]

/-- Topological isomorphism upgrade `StrongDual ℝ U ≃L[ℝ] U` of `additiveSubspaceOp E R`. -/
noncomputable def additiveSubspaceEquiv
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) :
    StrongDual ℝ U ≃L[ℝ] U :=
  let hbij := ker_bot_and_range_top_of_dual_coercive (additiveSubspaceOp E R)
    (additiveSubspaceOp_coercive E R hR_coerc hSurj)
  ContinuousLinearEquiv.ofBijective (additiveSubspaceOp E R) hbij.1 hbij.2

@[simp, grind =] theorem coe_additiveSubspaceEquiv
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) :
    (additiveSubspaceEquiv E R hR_coerc hSurj : StrongDual ℝ U →L[ℝ] U) =
      additiveSubspaceOp E R := by
  ext φ; rfl

@[simp, grind =] theorem additiveSubspaceEquiv_apply
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i)))
    (φ : StrongDual ℝ U) :
    additiveSubspaceEquiv E R hR_coerc hSurj φ = ∑ i : ι, E i (R i (φ.comp (E i))) := by
  change (additiveSubspaceEquiv E R hR_coerc hSurj : StrongDual ℝ U →L[ℝ] U) φ = _
  rw [coe_additiveSubspaceEquiv, additiveSubspaceOp_apply]

/-- **Pythagorean decomposition identity for Oswald subspace correction**: for any feasible
decomposition $\sum_i E_i v_i = u$, the decomposition energy splits orthogonally into
$(G^{-1} u)(u)$ plus the energy of the discrepancy $v_i - R_i (E_i' G^{-1} u)$. -/
theorem subspaceDecomp_pythagorean
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ))
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i)))
    (u : U) (v : (i : ι) → U_i i) (hv : ∑ i : ι, E i (v i) = u) :
    let G := additiveSubspaceEquiv E R hR_coerc hSurj
    let u_opt : (i : ι) → U_i i := fun i ↦ R i ((G.symm u).comp (E i))
    ∑ i : ι, ((R i).symm (v i)) (v i) =
      (G.symm u) u + ∑ i : ι, ((R i).symm (v i - u_opt i)) (v i - u_opt i) := by
  intro G u_opt
  let φ : StrongDual ℝ U := G.symm u
  have hopt_sum : ∑ i : ι, E i (u_opt i) = u :=
    (additiveSubspaceEquiv_apply E R hR_coerc hSurj φ).symm.trans (G.apply_symm_apply u)
  have hopt_energy : ∑ i : ι, ((R i).symm (u_opt i)) (u_opt i) = φ u := by
    calc ∑ i : ι, ((R i).symm (u_opt i)) (u_opt i)
        = ∑ i : ι, φ (E i (u_opt i)) := Finset.sum_congr rfl fun i _ ↦ by
          change ((R i).symm (R i (φ.comp (E i)))) (u_opt i) = _; rw [(R i).symm_apply_apply]; rfl
      _ = φ u := by rw [← map_sum φ, hopt_sum]
  let w : (i : ι) → U_i i := fun i ↦ v i - u_opt i
  have hw_sum : ∑ i : ι, E i (w i) = 0 := by
    calc ∑ i : ι, E i (w i) = ∑ i : ι, (E i (v i) - E i (u_opt i)) :=
          Finset.sum_congr rfl fun i _ ↦ map_sub (E i) _ _
      _ = 0 := by rw [Finset.sum_sub_distrib, hv, hopt_sum, sub_self]
  have hcross : ∑ i : ι, ((R i).symm (u_opt i)) (w i) = 0 := by
    calc ∑ i : ι, ((R i).symm (u_opt i)) (w i)
        = ∑ i : ι, φ (E i (w i)) := Finset.sum_congr rfl fun i _ ↦ by
          change ((R i).symm (R i (φ.comp (E i)))) (w i) = _; rw [(R i).symm_apply_apply]; rfl
      _ = 0 := by rw [← map_sum φ, hw_sum, map_zero]
  have hterm : ∀ i : ι, ((R i).symm (v i)) (v i) = ((R i).symm (u_opt i)) (u_opt i) +
      2 * ((R i).symm (u_opt i)) (w i) + ((R i).symm (w i)) (w i) := fun i ↦ by
    have hv_eq : v i = u_opt i + w i := by simp [w]
    have hsym := dualToPrimal_symm_symm (R i) (hR_symm i) (w i) (u_opt i)
    have h1 : ((R i).symm (u_opt i + w i)) (u_opt i + w i) =
        ((R i).symm (u_opt i) + (R i).symm (w i)) (u_opt i) +
          ((R i).symm (u_opt i) + (R i).symm (w i)) (w i) := by
      rw [← map_add ((R i).symm), map_add]
    rw [hv_eq, h1, add_apply, add_apply, hsym]; ring
  calc ∑ i : ι, ((R i).symm (v i)) (v i)
      = (∑ i : ι, ((R i).symm (u_opt i)) (u_opt i)) + 2 * (∑ i : ι, ((R i).symm (u_opt i)) (w i)) +
          ∑ i : ι, ((R i).symm (w i)) (w i) := by
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = φ u + ∑ i : ι, ((R i).symm (w i)) (w i) := by rw [hopt_energy, hcross]; ring

/-- Attainment of the minimum decomposition energy at `(G.symm u) u`. -/
theorem isLeast_subspaceDecomp
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ))
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) (u : U) :
    IsLeast { x : ℝ | ∃ v : (i : ι) → U_i i, (∑ i : ι, E i (v i) = u) ∧
      x = ∑ i : ι, ((R i).symm (v i)) (v i) }
      (((additiveSubspaceEquiv E R hR_coerc hSurj).symm u) u) := by
  let G := additiveSubspaceEquiv E R hR_coerc hSurj
  let u_opt : (i : ι) → U_i i := fun i ↦ R i ((G.symm u).comp (E i))
  have hopt_sum : ∑ i : ι, E i (u_opt i) = u :=
    (additiveSubspaceEquiv_apply E R hR_coerc hSurj (G.symm u)).symm.trans (G.apply_symm_apply u)
  have hpyth_opt := subspaceDecomp_pythagorean E R hR_symm hR_coerc hSurj u u_opt hopt_sum
  dsimp only at hpyth_opt
  have hzero_opt : ∑ i : ι, ((R i).symm (u_opt i - R i ((G.symm u).comp (E i))))
      (u_opt i - R i ((G.symm u).comp (E i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [sub_self, map_zero]
  refine ⟨⟨u_opt, hopt_sum, by linarith⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hpyth := subspaceDecomp_pythagorean E R hR_symm hR_coerc hSurj u v hv
  dsimp only at hpyth
  have hnonneg : 0 ≤ ∑ i : ι, ((R i).symm (v i - u_opt i)) (v i - u_opt i) :=
    Finset.sum_nonneg fun i _ ↦ by
      obtain ⟨c, hc, hci⟩ := hR_coerc i
      exact dualToPrimal_symm_nonneg (R i) (fun φ ↦ le_trans (by positivity) (hci φ)) _
  linarith

/-- **Oswald's additive subspace correction identity**:
`(G.symm u) u = subspaceDecompInf E R u` for every `u : U`. -/
theorem additiveSubspaceEquiv_symm_apply_eq_subspaceDecompInf
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ))
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) (u : U) :
    ((additiveSubspaceEquiv E R hR_coerc hSurj).symm u) u = subspaceDecompInf E R u :=
  (isLeast_subspaceDecomp E R hR_symm hR_coerc hSurj u).csInf_eq.symm

/-- **Uniqueness of the Oswald optimal decomposition**: the decomposition infimum is uniquely
attained at `fun i ↦ R i ((G.symm u).comp (E i))`. -/
theorem existsUnique_subspaceDecomp_minimizer
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ))
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i))) (u : U) :
    let G := additiveSubspaceEquiv E R hR_coerc hSurj
    let u_opt : (i : ι) → U_i i := fun i ↦ R i ((G.symm u).comp (E i))
    (∑ i : ι, E i (u_opt i) = u ∧
      ∑ i : ι, ((R i).symm (u_opt i)) (u_opt i) = subspaceDecompInf E R u) ∧
    ∃! v : (i : ι) → U_i i, (∑ i : ι, E i (v i) = u) ∧
      ∑ i : ι, ((R i).symm (v i)) (v i) = subspaceDecompInf E R u := by
  intro G u_opt
  have hopt_sum : ∑ i : ι, E i (u_opt i) = u :=
    (additiveSubspaceEquiv_apply E R hR_coerc hSurj (G.symm u)).symm.trans (G.apply_symm_apply u)
  have hpyth_opt := subspaceDecomp_pythagorean E R hR_symm hR_coerc hSurj u u_opt hopt_sum
  dsimp only at hpyth_opt
  have hzero_opt : ∑ i : ι, ((R i).symm (u_opt i - R i ((G.symm u).comp (E i))))
      (u_opt i - R i ((G.symm u).comp (E i))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [sub_self, map_zero]
  have hopt_val : ∑ i : ι, ((R i).symm (u_opt i)) (u_opt i) = subspaceDecompInf E R u := by
    rw [← additiveSubspaceEquiv_symm_apply_eq_subspaceDecompInf E R hR_symm hR_coerc hSurj u]
    linarith
  refine ⟨⟨hopt_sum, hopt_val⟩, u_opt, ⟨hopt_sum, hopt_val⟩, fun v ⟨hv, hmin⟩ ↦ ?_⟩
  have hpyth := subspaceDecomp_pythagorean E R hR_symm hR_coerc hSurj u v hv
  dsimp only at hpyth
  rw [hmin, ← additiveSubspaceEquiv_symm_apply_eq_subspaceDecompInf E R hR_symm hR_coerc hSurj u]
    at hpyth
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ ((R i).symm (v i - u_opt i)) (v i - u_opt i) := fun i _ ↦ by
    obtain ⟨c, hc, hci⟩ := hR_coerc i
    exact dualToPrimal_symm_nonneg (R i) (fun φ ↦ le_trans (by positivity) (hci φ)) _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (by linarith)
  funext i; obtain ⟨c, hc, hci⟩ := hR_coerc i
  exact sub_eq_zero.mp ((dualToPrimal_symm_eq_zero_iff (R i) hc hci (v i - u_opt i)).mp
    (hzero i (Finset.mem_univ i)))

/-- **Rayleigh spectral sandwich for Oswald additive subspace correction**: if
$c_1 \|u\|^2 \le \mathrm{subspaceDecompInf}(u) \le c_2 \|u\|^2$ ($c_1, c_2 > 0$), then
$c_1 \|u\|^2 \le (G^{-1} u)(u) \le c_2 \|u\|^2$ and
$c_2^{-1} \|\varphi\|^2 \le \varphi(G \varphi) \le c_1^{-1} \|\varphi\|^2$. -/
theorem additiveSubspaceEquiv_spectral_sandwich
    (hR_symm : ∀ i (φ ψ : StrongDual ℝ (U_i i)), φ (R i ψ) = ψ (R i φ))
    (hR_coerc : ∀ i, ∃ c > 0, ∀ φ : StrongDual ℝ (U_i i), c * ‖φ‖ ^ 2 ≤ φ (R i φ))
    (hSurj : Function.Surjective (fun v : (i : ι) → U_i i ↦ ∑ i : ι, E i (v i)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h_equiv : ∀ u : U, c₁ * ‖u‖ ^ 2 ≤ subspaceDecompInf E R u ∧
      subspaceDecompInf E R u ≤ c₂ * ‖u‖ ^ 2) :
    let G := additiveSubspaceEquiv E R hR_coerc hSurj
    (∀ u : U, c₁ * ‖u‖ ^ 2 ≤ (G.symm u) u ∧ (G.symm u) u ≤ c₂ * ‖u‖ ^ 2) ∧
    (∀ φ : StrongDual ℝ U, c₂⁻¹ * ‖φ‖ ^ 2 ≤ φ (G φ) ∧ φ (G φ) ≤ c₁⁻¹ * ‖φ‖ ^ 2) := by
  intro G
  have hprimal : ∀ u : U, c₁ * ‖u‖ ^ 2 ≤ (G.symm u) u ∧ (G.symm u) u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    rw [additiveSubspaceEquiv_symm_apply_eq_subspaceDecompInf E R hR_symm hR_coerc hSurj u]
    exact h_equiv u
  have hG_symm : ∀ ψ χ : StrongDual ℝ U, ψ (G χ) = χ (G ψ) := fun ψ χ ↦ by
    change ψ ((G : StrongDual ℝ U →L[ℝ] U) χ) = χ ((G : StrongDual ℝ U →L[ℝ] U) ψ)
    rw [coe_additiveSubspaceEquiv]; exact additiveSubspaceOp_symm E R hR_symm ψ χ
  exact ⟨hprimal, dual_bounds_of_primal_bounds G hG_symm hc₁ hc₂ hprimal⟩

end AdditiveSubspaceCorrection

/-! ### Sharpness Counterexamples (Infinite Index Sets and Union vs. Sum) -/

section AdditiveSubspaceCounterexamples

/-- **Counterexample to unguarded infinite index sets in Oswald's theorem**: for
$\iota = \mathbb{N}$, $U = U_i = \mathbb{R}$, $E_i = \mathrm{id}$, and $R_i = \mathrm{toDual}^{-1}$,
the partial sums $\sum_{i < N} E_i R_i E_i' \varphi = N \cdot \varphi(1)$ diverge in norm to
$+\infty$ for every nonzero functional $\varphi \in \mathbb{R}'$. -/
theorem additiveSubspace_partialSum_tendsto_atTop_nat (φ : StrongDual ℝ ℝ) (hφ : φ ≠ 0) :
    let E : ℕ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let R : ℕ → StrongDual ℝ ℝ ≃L[ℝ] ℝ := fun _ ↦ (toDual ℝ ℝ).symm.toContinuousLinearEquiv
    (∀ N : ℕ, ∑ i ∈ Finset.range N, E i (R i (φ.comp (E i))) = (N : ℝ) * φ 1) ∧
    Filter.Tendsto (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, E i (R i (φ.comp (E i)))‖)
      Filter.atTop Filter.atTop := by
  intro E R
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, E i (R i (φ.comp (E i))) = (N : ℝ) * φ 1 := fun N ↦ by
    have hterm : ∀ i : ℕ, E i (R i (φ.comp (E i))) = φ 1 := fun _ ↦ by
      change (toDual ℝ ℝ).symm (φ.comp (ContinuousLinearMap.id ℝ ℝ)) = φ 1
      simpa only [RCLike.inner_apply, conj_trivial, one_mul, ContinuousLinearMap.comp_id] using
        toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ)) (y := φ.comp (ContinuousLinearMap.id ℝ ℝ))
    simp [hterm]
  have hφ1 : φ 1 ≠ 0 := fun h0 ↦ hφ <| ContinuousLinearMap.ext fun x ↦ by
    rw [show x = x • (1 : ℝ) by simp, map_smul, h0, smul_zero, zero_apply]
  refine ⟨hsum, ?_⟩
  rw [show (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, E i (R i (φ.comp (E i)))‖) =
      fun N : ℕ ↦ (N : ℝ) * |φ 1| from funext fun N ↦ by
    rw [hsum N, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]]
  exact Filter.Tendsto.atTop_mul_const (abs_pos.mpr hφ1) tendsto_natCast_atTop_atTop

/-- **Counterexample distinguishing surjective sum from union of ranges**: on
$\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), the two coordinate embeddings
$E_0(x) = (x, 0)$ and $E_1(y) = (0, y)$ have surjective sum $\sum_i E_i(\mathbb{R}) = \mathbb{R}^2$,
yet $\bigcup_i \mathrm{range}(E_i) \ne \mathbb{R}^2$ since $(1, 1)$ lies in neither range. -/
theorem exists_surjective_sum_union_range_ne_univ :
    ∃ E : Fin 2 → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Function.Surjective (fun v : Fin 2 → ℝ ↦ ∑ i : Fin 2, E i (v i)) ∧
      (⋃ i : Fin 2, Set.range (E i)) ≠ Set.univ := by
  let E : Fin 2 → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))
  refine ⟨E, fun u ↦ ⟨fun i ↦ u.ofLp i, ?_⟩, fun huniv ↦ ?_⟩
  · apply WithLp.ofLp_injective 2; ext j
    fin_cases j <;> simp [E, Fin.sum_univ_two, EuclideanSpace.single]
  · let target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ target) with ⟨i, x, hx⟩
    fin_cases i
    · simpa [E, target, EuclideanSpace.single] using congrFun (congrArg WithLp.ofLp hx) 1
    · simpa [E, target, EuclideanSpace.single] using congrFun (congrArg WithLp.ofLp hx) 0

end AdditiveSubspaceCounterexamples

/-! ### Section 2: Splitting Preconditioners -/

section SplittingPreconditioner

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {U_j : ι → Type*} [∀ j, NormedAddCommGroup (U_j j)]
  [∀ j, InnerProductSpace ℝ (U_j j)] [∀ j, CompleteSpace (U_j j)]

/-- **Splitting preconditioner spectral equivalence**: given bounded linear maps $E_j : U_j \to U$
with surjective sum and norm equivalence
$c_1 \|u\|^2 \le \inf_{\sum_j E_j v_j = u} \sum_j \|v_j\|^2 \le c_2 \|u\|^2$ ($c_1, c_2 > 0$),
and symmetric preconditioners $G_j : U_j' \to U_j$ with spectral bounds $[\alpha_j, \beta_j]$,
$G_{\mathrm{tot}} = \sum_j E_j G_j E_j'$ is a topological isomorphism satisfying
$(\min_j \alpha_j / c_2) \|\varphi\|^2 \le \varphi(G_{\mathrm{tot}} \varphi) \le
(\max_j \beta_j / c_1) \|\varphi\|^2$ and
$(c_1 / \max_j \beta_j) \|u\|^2 \le (G_{\mathrm{tot}}^{-1} u)(u) \le
(c_2 / \min_j \alpha_j) \|u\|^2$. -/
theorem splittingPreconditioner_bounds
    (E : (j : ι) → U_j j →L[ℝ] U) (G : (j : ι) → StrongDual ℝ (U_j j) →L[ℝ] U_j j)
    (hG_symm : ∀ j (φ ψ : StrongDual ℝ (U_j j)), φ (G j ψ) = ψ (G j φ))
    {α β : ι → ℝ} (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j)
    (hG_bounds : ∀ j (φ : StrongDual ℝ (U_j j)),
      α j * ‖φ‖ ^ 2 ≤ φ (G j φ) ∧ φ (G j φ) ≤ β j * ‖φ‖ ^ 2)
    (hSurj : Function.Surjective (fun v : (j : ι) → U_j j ↦ ∑ j : ι, E j (v j)))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h_norm_equiv : ∀ u : U,
      c₁ * ‖u‖ ^ 2 ≤ sInf { x : ℝ | ∃ v : (j : ι) → U_j j,
        (∑ j : ι, E j (v j) = u) ∧ x = ∑ j : ι, ‖v j‖ ^ 2 } ∧
      sInf { x : ℝ | ∃ v : (j : ι) → U_j j,
        (∑ j : ι, E j (v j) = u) ∧ x = ∑ j : ι, ‖v j‖ ^ 2 } ≤ c₂ * ‖u‖ ^ 2) :
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let β_max := Finset.univ.sup' Finset.univ_nonempty β
    let G_tot : StrongDual ℝ U →L[ℝ] U := ∑ j : ι, (E j).comp ((G j).comp ((E j).precomp ℝ))
    ∃ G_eq : StrongDual ℝ U ≃L[ℝ] U,
      (G_eq : StrongDual ℝ U →L[ℝ] U) = G_tot ∧
      (∀ φ : StrongDual ℝ U,
        (α_min / c₂) * ‖φ‖ ^ 2 ≤ φ (G_tot φ) ∧ φ (G_tot φ) ≤ (β_max / c₁) * ‖φ‖ ^ 2) ∧
      (∀ u : U,
        (c₁ / β_max) * ‖u‖ ^ 2 ≤ (G_eq.symm u) u ∧ (G_eq.symm u) u ≤ (c₂ / α_min) * ‖u‖ ^ 2) := by
  intro α_min β_max G_tot
  have hα_min_pos : 0 < α_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hα j
  have hβ_max_pos : 0 < β_max := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hβ j₀) (Finset.le_sup' β (Finset.mem_univ j₀))
  have hbij_j : ∀ j, LinearMap.ker (G j).toLinearMap = ⊥ ∧
      LinearMap.range (G j).toLinearMap = ⊤ := fun j ↦
    ker_bot_and_range_top_of_dual_coercive (G j) ⟨α j, hα j, fun φ ↦ (hG_bounds j φ).1⟩
  let R : (j : ι) → StrongDual ℝ (U_j j) ≃L[ℝ] U_j j := fun j ↦
    ContinuousLinearEquiv.ofBijective (G j) (hbij_j j).1 (hbij_j j).2
  have hR_coe : ∀ j, (R j : StrongDual ℝ (U_j j) →L[ℝ] U_j j) = G j := fun _ ↦ by ext; rfl
  have hR_coerc : ∀ j, ∃ c > 0, ∀ φ : StrongDual ℝ (U_j j), c * ‖φ‖ ^ 2 ≤ φ (R j φ) := fun j ↦
    ⟨α j, hα j, fun φ ↦ (hG_bounds j φ).1⟩
  have hR_inv_bounds : ∀ j (v : U_j j),
      β_max⁻¹ * ‖v‖ ^ 2 ≤ ((R j).symm v) v ∧ ((R j).symm v) v ≤ α_min⁻¹ * ‖v‖ ^ 2 := fun j v ↦ by
    have hb := primal_bounds_of_dual_bounds (R j) (hG_symm j) (hα j) (hβ j) (hG_bounds j) v
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ (hβ j) (Finset.le_sup' β (Finset.mem_univ j))) (sq_nonneg _)) hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ hα_min_pos (Finset.inf'_le α (Finset.mem_univ j))) (sq_nonneg _))⟩
  have hdecomp_equiv : ∀ u : U, (c₁ / β_max) * ‖u‖ ^ 2 ≤ subspaceDecompInf E R u ∧
      subspaceDecompInf E R u ≤ (c₂ / α_min) * ‖u‖ ^ 2 := fun u ↦ by
    let S_norm : Set ℝ := { x : ℝ | ∃ v : (j : ι) → U_j j,
      (∑ j : ι, E j (v j) = u) ∧ x = ∑ j : ι, ‖v j‖ ^ 2 }
    let S_R : Set ℝ := { x : ℝ | ∃ v : (j : ι) → U_j j,
      (∑ j : ι, E j (v j) = u) ∧ x = ∑ j : ι, ((R j).symm (v j)) (v j) }
    obtain ⟨v₀, hv₀⟩ := hSurj u
    have hS_norm_bdd : BddBelow S_norm := ⟨0, by
      rintro _ ⟨v, _, rfl⟩; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _⟩
    have hS_R_bdd : BddBelow S_R := ⟨0, by
      rintro _ ⟨v, _, rfl⟩
      exact Finset.sum_nonneg fun j _ ↦ le_trans (by positivity) (hR_inv_bounds j (v j)).1⟩
    rw [subspaceDecompInf_def]
    constructor
    · refine le_trans (b := β_max⁻¹ * sInf S_norm) ?_ (le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_)
      · calc (c₁ / β_max) * ‖u‖ ^ 2 = β_max⁻¹ * (c₁ * ‖u‖ ^ 2) := by ring
          _ ≤ β_max⁻¹ * sInf S_norm := mul_le_mul_of_nonneg_left (h_norm_equiv u).1 (by positivity)
      · rintro _ ⟨v, hv, rfl⟩
        calc β_max⁻¹ * sInf S_norm ≤ β_max⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (csInf_le hS_norm_bdd ⟨v, hv, rfl⟩) (by positivity)
          _ = ∑ j : ι, β_max⁻¹ * ‖v j‖ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ j : ι, ((R j).symm (v j)) (v j) :=
              Finset.sum_le_sum fun j _ ↦ (hR_inv_bounds j (v j)).1
    · have hinf_le : sInf S_R ≤ α_min⁻¹ * sInf S_norm := by
        rw [← inv_mul_le_iff₀ (inv_pos.mpr hα_min_pos), inv_inv]
        refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [← le_inv_mul_iff₀ hα_min_pos]
        calc sInf S_R ≤ ∑ j : ι, ((R j).symm (v j)) (v j) := csInf_le hS_R_bdd ⟨v, hv, rfl⟩
          _ ≤ ∑ j : ι, α_min⁻¹ * ‖v j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ (hR_inv_bounds j (v j)).2
          _ = α_min⁻¹ * ∑ j : ι, ‖v j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      exact hinf_le.trans ((mul_le_mul_of_nonneg_left (h_norm_equiv u).2 (by positivity)).trans_eq
        (by ring))
  let G_eq := additiveSubspaceEquiv E R hR_coerc hSurj
  have hG_eq_coe : (G_eq : StrongDual ℝ U →L[ℝ] U) = G_tot := by
    rw [coe_additiveSubspaceEquiv, additiveSubspaceOp_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hR_coe j]
  have hsand := additiveSubspaceEquiv_spectral_sandwich E R hG_symm hR_coerc hSurj
    (div_pos hc₁ hβ_max_pos) (div_pos hc₂ hα_min_pos) hdecomp_equiv
  dsimp only at hsand
  refine ⟨G_eq, hG_eq_coe, fun φ ↦ ?_, hsand.1⟩
  have hdual := hsand.2 φ
  rw [inv_div, inv_div] at hdual
  change (α_min / c₂) * ‖φ‖ ^ 2 ≤ φ ((G_eq : StrongDual ℝ U →L[ℝ] U) φ) ∧
    φ ((G_eq : StrongDual ℝ U →L[ℝ] U) φ) ≤ (β_max / c₁) * ‖φ‖ ^ 2 at hdual
  rwa [hG_eq_coe] at hdual

end SplittingPreconditioner

section TwoComponentSplitting

universe u v

private abbrev twoSpaceFam (V₀ B : Type v) : Bool → Type v | false => V₀ | true => B

private instance instTwoSpaceNACG (V₀ B : Type v) [NormedAddCommGroup V₀] [NormedAddCommGroup B] :
    ∀ b : Bool, NormedAddCommGroup (twoSpaceFam V₀ B b)
  | false => inferInstanceAs (NormedAddCommGroup V₀)
  | true => inferInstanceAs (NormedAddCommGroup B)

private instance instTwoSpaceIPS (V₀ B : Type v) [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    ∀ b : Bool, InnerProductSpace ℝ (twoSpaceFam V₀ B b)
  | false => inferInstanceAs (InnerProductSpace ℝ V₀)
  | true => inferInstanceAs (InnerProductSpace ℝ B)

private instance instTwoSpaceCS (V₀ B : Type v) [NormedAddCommGroup V₀] [CompleteSpace V₀]
    [NormedAddCommGroup B] [CompleteSpace B] : ∀ b : Bool, CompleteSpace (twoSpaceFam V₀ B b)
  | false => inferInstanceAs (CompleteSpace V₀)
  | true => inferInstanceAs (CompleteSpace B)

variable {U : Type u} {V₀ B : Type v}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- **Two-component direct-sum splitting preconditioner**: for $U = E_0(V_0) + E_1(B)$ satisfying
$c_1 \|E_0 v + E_1 b\|^2 \le \|v\|^2 + \|b\|^2 \le c_2 \|E_0 v + E_1 b\|^2$ and local SPD
preconditioners $G_0, G_1$ with uniform bounds $[\alpha, \beta]$, $G = E_0 G_0 E_0' + E_1 G_1 E_1'$
satisfies $(c_1 / \beta) \|u\|^2 \le (G^{-1} u)(u) \le (c_2 / \alpha) \|u\|^2$ and
$(\alpha / c_2) \|\varphi\|^2 \le \varphi(G \varphi) \le (\beta / c_1) \|\varphi\|^2$. -/
theorem splittingPreconditioner_two_bounds
    (E₀ : V₀ →L[ℝ] U) (E₁ : B →L[ℝ] U)
    (G₀ : StrongDual ℝ V₀ →L[ℝ] V₀) (G₁ : StrongDual ℝ B →L[ℝ] B)
    (hG₀_symm : ∀ φ ψ : StrongDual ℝ V₀, φ (G₀ ψ) = ψ (G₀ φ))
    (hG₁_symm : ∀ φ ψ : StrongDual ℝ B, φ (G₁ ψ) = ψ (G₁ φ))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hG₀ : ∀ φ : StrongDual ℝ V₀, α * ‖φ‖ ^ 2 ≤ φ (G₀ φ) ∧ φ (G₀ φ) ≤ β * ‖φ‖ ^ 2)
    (hG₁ : ∀ φ : StrongDual ℝ B, α * ‖φ‖ ^ 2 ≤ φ (G₁ φ) ∧ φ (G₁ φ) ≤ β * ‖φ‖ ^ 2)
    (hSurj : ∀ u : U, ∃ (v : V₀) (b : B), E₀ v + E₁ b = u)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h_split : ∀ (v : V₀) (b : B),
      c₁ * ‖E₀ v + E₁ b‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖b‖ ^ 2 ∧
      ‖v‖ ^ 2 + ‖b‖ ^ 2 ≤ c₂ * ‖E₀ v + E₁ b‖ ^ 2) :
    let G_tot : StrongDual ℝ U →L[ℝ] U :=
      E₀.comp (G₀.comp (E₀.precomp ℝ)) + E₁.comp (G₁.comp (E₁.precomp ℝ))
    ∃ G_eq : StrongDual ℝ U ≃L[ℝ] U,
      (G_eq : StrongDual ℝ U →L[ℝ] U) = G_tot ∧
      (∀ φ : StrongDual ℝ U,
        (α / c₂) * ‖φ‖ ^ 2 ≤ φ (G_tot φ) ∧ φ (G_tot φ) ≤ (β / c₁) * ‖φ‖ ^ 2) ∧
      (∀ u : U,
        (c₁ / β) * ‖u‖ ^ 2 ≤ (G_eq.symm u) u ∧ (G_eq.symm u) u ≤ (c₂ / α) * ‖u‖ ^ 2) := by
  intro G_tot
  let E_fam : (j : Bool) → twoSpaceFam V₀ B j →L[ℝ] U | false => E₀ | true => E₁
  let G_fam : (j : Bool) → StrongDual ℝ (twoSpaceFam V₀ B j) →L[ℝ] twoSpaceFam V₀ B j
    | false => G₀ | true => G₁
  have hSurj_fam : Function.Surjective
      (fun w : (j : Bool) → twoSpaceFam V₀ B j ↦ ∑ j : Bool, E_fam j (w j)) := fun u ↦ by
    obtain ⟨v, b, hvb⟩ := hSurj u
    exact ⟨fun j ↦ match j with | false => v | true => b, by simpa [add_comm, E_fam] using hvb⟩
  have h_norm_equiv : ∀ u : U,
      c₁ * ‖u‖ ^ 2 ≤ sInf { x : ℝ | ∃ w : (j : Bool) → twoSpaceFam V₀ B j,
        (∑ j : Bool, E_fam j (w j) = u) ∧ x = ∑ j : Bool, ‖w j‖ ^ 2 } ∧
      sInf { x : ℝ | ∃ w : (j : Bool) → twoSpaceFam V₀ B j,
        (∑ j : Bool, E_fam j (w j) = u) ∧ x = ∑ j : Bool, ‖w j‖ ^ 2 } ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    let S : Set ℝ := { x : ℝ | ∃ w : (j : Bool) → twoSpaceFam V₀ B j,
      (∑ j : Bool, E_fam j (w j) = u) ∧ x = ∑ j : Bool, ‖w j‖ ^ 2 }
    obtain ⟨v₀, b₀, hv₀b₀⟩ := hSurj u
    let w₀ : (j : Bool) → twoSpaceFam V₀ B j := fun j ↦ match j with | false => v₀ | true => b₀
    have hw₀ : ∑ j : Bool, E_fam j (w₀ j) = u := by simpa [add_comm, E_fam, w₀] using hv₀b₀
    have hS_bdd : BddBelow S := ⟨0, by
      rintro _ ⟨w, _, rfl⟩; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _⟩
    refine ⟨le_csInf ⟨_, w₀, hw₀, rfl⟩ ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [show ∑ j : Bool, ‖w j‖ ^ 2 = ‖w false‖ ^ 2 + ‖w true‖ ^ 2 by simp [add_comm],
        ← show E₀ (w false) + E₁ (w true) = u by simpa [add_comm, E_fam] using hw]
      exact (h_split (w false) (w true)).1
    · calc sInf S ≤ ∑ j : Bool, ‖w₀ j‖ ^ 2 := csInf_le hS_bdd ⟨w₀, hw₀, rfl⟩
        _ = ‖v₀‖ ^ 2 + ‖b₀‖ ^ 2 := by simp [add_comm, w₀]
        _ ≤ c₂ * ‖u‖ ^ 2 := by rw [← hv₀b₀]; exact (h_split v₀ b₀).2
  obtain ⟨G_eq, hG_coe, hG_dual, hG_primal⟩ := splittingPreconditioner_bounds E_fam G_fam
    (fun | false => hG₀_symm | true => hG₁_symm) (α := fun _ ↦ α) (β := fun _ ↦ β)
    (fun _ ↦ hα) (fun _ ↦ hβ) (fun | false => hG₀ | true => hG₁) hSurj_fam hc₁ hc₂ h_norm_equiv
  have hG_sum : (∑ j : Bool, (E_fam j).comp ((G_fam j).comp ((E_fam j).precomp ℝ))) = G_tot := by
    rw [Fintype.sum_bool, add_comm]
  rw [hG_sum] at hG_coe hG_dual
  simp only [Finset.inf'_const, Finset.sup'_const] at hG_dual hG_primal
  exact ⟨G_eq, hG_coe, hG_dual, hG_primal⟩

end TwoComponentSplitting

/-! ### Section 3: Weighted Diagonal / Nodal Riesz Operator -/

section WeightedNodalRiesz

variable {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (b : Module.Basis ι ℝ W) (w : ι → ℝ)

/-- The **weighted diagonal (nodal) Riesz operator**
$\psi \mapsto \sum_k w_k^{-1} \psi(b_k)\, b_k$. -/
noncomputable def weightedNodalRiesz : StrongDual ℝ W →L[ℝ] W :=
  ∑ k : ι, ((w k)⁻¹ • ContinuousLinearMap.apply ℝ ℝ (b k)).smulRight (b k)

/-- Definitional expansion of `InnerProductSpace.weightedNodalRiesz`. -/
theorem weightedNodalRiesz_def : weightedNodalRiesz b w =
    ∑ k : ι, ((w k)⁻¹ • ContinuousLinearMap.apply ℝ ℝ (b k)).smulRight (b k) := by
  rfl

@[simp, grind =] theorem weightedNodalRiesz_apply (ψ : StrongDual ℝ W) :
    weightedNodalRiesz b w ψ = ∑ k : ι, ((w k)⁻¹ * ψ (b k)) • b k := by
  simp [weightedNodalRiesz_def]

/-- Dual pairing formula for `InnerProductSpace.weightedNodalRiesz`. -/
theorem apply_weightedNodalRiesz (φ ψ : StrongDual ℝ W) :
    φ (weightedNodalRiesz b w ψ) = ∑ k : ι, (w k)⁻¹ * ψ (b k) * φ (b k) := by
  simp [weightedNodalRiesz_apply, map_sum, map_smul, smul_eq_mul]

/-- Self-adjointness of `InnerProductSpace.weightedNodalRiesz`. -/
theorem weightedNodalRiesz_symm (φ ψ : StrongDual ℝ W) :
    φ (weightedNodalRiesz b w ψ) = ψ (weightedNodalRiesz b w φ) := by
  rw [apply_weightedNodalRiesz, apply_weightedNodalRiesz]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive semidefiniteness of `InnerProductSpace.weightedNodalRiesz` for positive weights. -/
theorem weightedNodalRiesz_nonneg {w : ι → ℝ} (hw : ∀ k, 0 < w k) (ψ : StrongDual ℝ W) :
    0 ≤ ψ (weightedNodalRiesz b w ψ) := by
  rw [apply_weightedNodalRiesz]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hwk := hw k
  rw [show (w k)⁻¹ * ψ (b k) * ψ (b k) = (w k)⁻¹ * (ψ (b k)) ^ 2 by ring]; positivity

/-- Coercivity of `InnerProductSpace.weightedNodalRiesz` for positive weights. -/
theorem weightedNodalRiesz_coercive {w : ι → ℝ} (hw : ∀ k, 0 < w k) :
    ∃ c > 0, ∀ ψ : StrongDual ℝ W, c * ‖ψ‖ ^ 2 ≤ ψ (weightedNodalRiesz b w ψ) := by
  classical
  have : FiniteDimensional ℝ W := Module.Finite.of_basis b
  by_cases hι : Nonempty ι
  · let coord : ι → StrongDual ℝ W := fun k ↦ (b.coord k).toContinuousLinearMap
    let C : ℝ := 1 + ∑ k : ι, ‖coord k‖
    have hC_pos : 0 < C := by
      have : 0 ≤ ∑ k : ι, ‖coord k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      linarith
    have hcoord_le : ∀ k (u : W), |b.repr u k| ≤ C * ‖u‖ := fun k u ↦ by
      have h2 : ‖coord k‖ ≤ C := by
        have := Finset.single_le_sum (fun j _ ↦ norm_nonneg (coord j)) (Finset.mem_univ k)
        linarith
      calc |b.repr u k| = ‖coord k u‖ := by simp [coord, Module.Basis.coord_apply, Real.norm_eq_abs]
        _ ≤ C * ‖u‖ := ((coord k).le_opNorm u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
    let w_max : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    have hw_max_pos : 0 < w_max := by
      obtain ⟨k₀⟩ := hι; exact lt_of_lt_of_le (hw k₀) (Finset.le_sup' w (Finset.mem_univ k₀))
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr hι
    refine ⟨(C ^ 2 * (Fintype.card ι : ℝ) * w_max)⁻¹, by positivity, fun ψ ↦ ?_⟩
    have hψ_le : ‖ψ‖ ≤ C * ∑ k : ι, |ψ (b k)| := by
      apply ContinuousLinearMap.opNorm_le_bound ψ
        (mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun u ↦ ?_
      calc ‖ψ u‖ = ‖∑ k : ι, ψ (b.repr u k • b k)‖ := by rw [← map_sum, b.sum_repr u]
        _ ≤ ∑ k : ι, |b.repr u k| * |ψ (b k)| := (norm_sum_le _ _).trans_eq <|
            Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        _ ≤ ∑ k : ι, (C * ‖u‖) * |ψ (b k)| :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hcoord_le k u) (abs_nonneg _)
        _ = C * (∑ k : ι, |ψ (b k)|) * ‖u‖ := by rw [← Finset.mul_sum]; ring
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun k ↦ |ψ (b k)|)
    simp only [Finset.card_univ, sq_abs] at hcs
    have hψ_sq : ‖ψ‖ ^ 2 ≤ C ^ 2 * (Fintype.card ι : ℝ) * ∑ k : ι, (ψ (b k)) ^ 2 :=
      (sq_le_sq' (by linarith [norm_nonneg ψ]) hψ_le).trans <| by
        nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg C)]
    have hsum_le : w_max⁻¹ * ∑ k : ι, (ψ (b k)) ^ 2 ≤ ψ (weightedNodalRiesz b w ψ) := by
      rw [apply_weightedNodalRiesz, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show (w k)⁻¹ * ψ (b k) * ψ (b k) = (w k)⁻¹ * (ψ (b k)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (hw k) (Finset.le_sup' w (Finset.mem_univ k))) (sq_nonneg _)
    have hdiv : ‖ψ‖ ^ 2 / (C ^ 2 * (Fintype.card ι : ℝ)) ≤ ∑ k : ι, (ψ (b k)) ^ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc (C ^ 2 * (Fintype.card ι : ℝ) * w_max)⁻¹ * ‖ψ‖ ^ 2
        = w_max⁻¹ * (‖ψ‖ ^ 2 / (C ^ 2 * (Fintype.card ι : ℝ))) := by field_simp
      _ ≤ w_max⁻¹ * ∑ k : ι, (ψ (b k)) ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ ψ (weightedNodalRiesz b w ψ) := hsum_le
  · refine ⟨1, zero_lt_one, fun ψ ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hι
    have hψ0 : ψ = 0 := by ext u; rw [← b.sum_repr u]; simp
    simp [hψ0]

/-- Explicit continuous linear inverse of `weightedNodalRiesz b w`, mapping $u \in W$ to
$v \mapsto \sum_k w_k\, b^{\mathrm{repr}}(u)_k\, b^{\mathrm{repr}}(v)_k$. -/
noncomputable def weightedNodalRieszInv : W →L[ℝ] StrongDual ℝ W :=
  let _ : FiniteDimensional ℝ W := Module.Finite.of_basis b
  ∑ k : ι, (w k • (b.coord k).toContinuousLinearMap).smulRight (b.coord k).toContinuousLinearMap

/-- Definitional expansion of `InnerProductSpace.weightedNodalRieszInv`. -/
theorem weightedNodalRieszInv_def : weightedNodalRieszInv b w =
    let _ : FiniteDimensional ℝ W := Module.Finite.of_basis b
    ∑ k : ι, (w k • (b.coord k).toContinuousLinearMap).smulRight
      (b.coord k).toContinuousLinearMap := by
  rfl

@[simp, grind =] theorem weightedNodalRieszInv_apply (u v : W) :
    weightedNodalRieszInv b w u v = ∑ k : ι, w k * b.repr u k * b.repr v k := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis b
  simp [weightedNodalRieszInv_def, Module.Basis.coord_apply, mul_assoc]

/-- The **weighted nodal Riesz topological isomorphism** `StrongDual ℝ W ≃L[ℝ] W`. -/
noncomputable def weightedNodalRieszEquiv (hw : ∀ k, w k ≠ 0) : StrongDual ℝ W ≃L[ℝ] W :=
  ContinuousLinearEquiv.equivOfInverse (weightedNodalRiesz b w) (weightedNodalRieszInv b w)
    (fun ψ ↦ by
      classical
      ext v; rw [weightedNodalRieszInv_apply]
      calc ∑ k : ι, w k * b.repr (weightedNodalRiesz b w ψ) k * b.repr v k
          = ∑ k : ι, w k * ((w k)⁻¹ * ψ (b k)) * b.repr v k := Finset.sum_congr rfl fun k _ ↦ by
              rw [weightedNodalRiesz_apply, ← b.coord_apply, map_sum]
              have hrep : ∑ j : ι, b.coord k (((w j)⁻¹ * ψ (b j)) • b j) = (w k)⁻¹ * ψ (b k) := by
                simp [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
              rw [hrep]
        _ = ∑ k : ι, b.repr v k * ψ (b k) := Finset.sum_congr rfl fun k _ ↦ by
            rw [← mul_assoc, mul_inv_cancel₀ (hw k), one_mul, mul_comm]
        _ = ψ (∑ k : ι, b.repr v k • b k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
        _ = ψ v := by rw [b.sum_repr v])
    (fun u ↦ by
      classical
      rw [weightedNodalRiesz_apply]
      calc ∑ k : ι, ((w k)⁻¹ * weightedNodalRieszInv b w u (b k)) • b k
          = ∑ k : ι, ((w k)⁻¹ * (w k * b.repr u k)) • b k := Finset.sum_congr rfl fun k _ ↦ by
              rw [weightedNodalRieszInv_apply]
              have hbk : ∑ j : ι, w j * b.repr u j * b.repr (b k) j = w k * b.repr u k := by
                simp [b.repr_self, Finsupp.single_apply]
              rw [hbk]
        _ = ∑ k : ι, b.repr u k • b k := Finset.sum_congr rfl fun k _ ↦ by
            rw [← mul_assoc, inv_mul_cancel₀ (hw k), one_mul]
        _ = u := b.sum_repr u)

@[simp, grind =] theorem coe_weightedNodalRieszEquiv (hw : ∀ k, w k ≠ 0) :
    (weightedNodalRieszEquiv b w hw : StrongDual ℝ W →L[ℝ] W) = weightedNodalRiesz b w := by
  ext ψ; rfl

@[simp, grind =] theorem weightedNodalRieszEquiv_apply (hw : ∀ k, w k ≠ 0) (ψ : StrongDual ℝ W) :
    weightedNodalRieszEquiv b w hw ψ = ∑ k : ι, ((w k)⁻¹ * ψ (b k)) • b k :=
  weightedNodalRiesz_apply b w ψ

@[simp, grind =] theorem weightedNodalRieszEquiv_symm_apply (hw : ∀ k, w k ≠ 0) (u v : W) :
    ((weightedNodalRieszEquiv b w hw).symm u) v = ∑ k : ι, w k * b.repr u k * b.repr v k :=
  weightedNodalRieszInv_apply b w u v

/-- **Exact inverse energy of the weighted nodal Riesz operator**:
`((weightedNodalRieszEquiv b w hw).symm u) u = ∑ k, w k * (b.repr u k)^2`. -/
theorem weightedNodalRieszEquiv_symm_apply_self (hw : ∀ k, w k ≠ 0) (u : W) :
    ((weightedNodalRieszEquiv b w hw).symm u) u = ∑ k : ι, w k * (b.repr u k) ^ 2 := by
  rw [weightedNodalRieszEquiv_symm_apply]; exact Finset.sum_congr rfl fun k _ ↦ by ring

end WeightedNodalRiesz

/-- Concrete example on `EuclideanSpace ℝ (Fin 2)` with weights `(2, 5)`:
`weightedNodalRieszEquiv` yields inverse energy `2 * 3^2 + 5 * (-1)^2 = 23` at `(3, -1)`. -/
theorem exists_weightedNodalRiesz_fin_two :
    ∃ (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (w : Fin 2 → ℝ)
      (hw : ∀ k, w k ≠ 0) (u : EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 < w k) ∧ ((weightedNodalRieszEquiv b w hw).symm u) u = 23 ∧ ‖u‖ ^ 2 = 10 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let w : Fin 2 → ℝ := ![2, 5]
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by fin_cases k <;> norm_num [w]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -1]
  refine ⟨b, w, fun k ↦ (hw_pos k).ne', u, hw_pos, ?_, ?_⟩
  · rw [weightedNodalRieszEquiv_symm_apply_self]
    simp only [Fin.sum_univ_two, b, w, u, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]; norm_num
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, u, Real.norm_eq_abs, sq_abs]; norm_num

end InnerProductSpace
