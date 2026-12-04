module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TensorSpace

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Day's Trick, Finite-Dimensional Powers–Størmer Inequality, and Hilbert–Schmidt Bilinear Bound

This module establishes the key representation-theoretic and Hilbert–Schmidt estimates for an
injective von Neumann subalgebra $Q \le L(G)$:

- `finRankDual` and `exists_op_of_strongDual_finRankDual`: every bounded linear functional on the
  span of rank-one functionals on $\mathcal{B}(H)$ is represented by a bounded operator on $H$;
- `exists_finRankState_approx_of_centralState` (Day's trick): a $Q$-central state $\Phi$ on
  $\mathcal{B}(H)$ is approximated on finitely many operators by a finite-rank normal state that
  is almost invariant under finitely many unitaries in $Q$;
- `exists_orthonormal_repr_finRankState` and `exists_powers_stormer_diff_decomp`: diagonalization
  of a finite-rank normal state and the finite-dimensional Powers–Størmer operator inequality;
- `centralState_bilinear_tensor_bound` and `injective_bilinear_tensor_bound`: the Ozawa–Popa
  Hilbert–Schmidt bilinear tensor norm bound for $Q$-central states and injective $Q \le L(G)$.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

section DayTrick

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rank-one bounded linear functional $T \mapsto \langle \xi, T \eta \rangle$ on
$\mathcal{B}(H)$. -/
noncomputable def rankOneDual (ξ η : H) : StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟪ξ, T η⟫_ℂ
      map_add' := fun S T ↦ by simp
      map_smul' := fun c T ↦ by simp }
    (‖ξ‖ * ‖η‖) fun T ↦ by
      change ‖⟪ξ, T η⟫_ℂ‖ ≤ ‖ξ‖ * ‖η‖ * ‖T‖
      calc ‖⟪ξ, T η⟫_ℂ‖ ≤ ‖ξ‖ * ‖T η‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖T‖ * ‖η‖) := mul_le_mul_of_nonneg_left (T.le_opNorm η) (norm_nonneg ξ)
        _ = ‖ξ‖ * ‖η‖ * ‖T‖ := by ring

@[simp] theorem rankOneDual_apply (ξ η : H) (T : H →L[ℂ] H) :
    rankOneDual ξ η T = ⟪ξ, T η⟫_ℂ := rfl

theorem norm_rankOneDual_le (ξ η : H) : ‖rankOneDual ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg ξ) (norm_nonneg η)) _

theorem rankOneDual_add_left (ξ₁ ξ₂ η : H) :
    rankOneDual (ξ₁ + ξ₂) η = rankOneDual ξ₁ η + rankOneDual ξ₂ η := by
  ext T
  change ⟪ξ₁ + ξ₂, T η⟫_ℂ = ⟪ξ₁, T η⟫_ℂ + ⟪ξ₂, T η⟫_ℂ
  exact inner_add_left _ _ _

theorem rankOneDual_add_right (ξ η₁ η₂ : H) :
    rankOneDual ξ (η₁ + η₂) = rankOneDual ξ η₁ + rankOneDual ξ η₂ := by
  ext T
  change ⟪ξ, T (η₁ + η₂)⟫_ℂ = ⟪ξ, T η₁⟫_ℂ + ⟪ξ, T η₂⟫_ℂ
  rw [map_add, inner_add_right]

theorem rankOneDual_smul_left (c : ℂ) (ξ η : H) :
    rankOneDual (c • ξ) η = (starRingEnd ℂ) c • rankOneDual ξ η := by
  ext T
  change ⟪c • ξ, T η⟫_ℂ = (starRingEnd ℂ) c * ⟪ξ, T η⟫_ℂ
  rw [inner_smul_left]

theorem rankOneDual_smul_right (c : ℂ) (ξ η : H) :
    rankOneDual ξ (c • η) = c • rankOneDual ξ η := by
  ext T
  change ⟪ξ, T (c • η)⟫_ℂ = c * ⟪ξ, T η⟫_ℂ
  rw [map_smul, inner_smul_right]

/-- The subspace of finite-rank normal linear functionals on $\mathcal{B}(H)$. -/
noncomputable def finRankDual (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] :
    Submodule ℂ (StrongDual ℂ (K →L[ℂ] K)) :=
  Submodule.span ℂ {ω : StrongDual ℂ (K →L[ℂ] K) | ∃ ξ η : K, ω = rankOneDual ξ η}

theorem rankOneDual_mem_finRankDual (ξ η : H) : rankOneDual ξ η ∈ finRankDual H :=
  Submodule.subset_span ⟨ξ, η, rfl⟩

/-- Finite-rank positive normal functional $\sum_i \langle \xi_i, (\cdot)\xi_i \rangle$. -/
noncomputable def finRankState {m : ℕ} (ξ : Fin m → H) : finRankDual H :=
  ∑ i : Fin m, ⟨rankOneDual (ξ i) (ξ i), rankOneDual_mem_finRankDual (ξ i) (ξ i)⟩

@[simp] theorem finRankState_apply {m : ℕ} (ξ : Fin m → H) (T : H →L[ℂ] H) :
    (finRankState ξ).1 T = ∑ i : Fin m, ⟪ξ i, T (ξ i)⟫_ℂ := by
  change (∑ i : Fin m, (⟨rankOneDual (ξ i) (ξ i),
    rankOneDual_mem_finRankDual (ξ i) (ξ i)⟩ : finRankDual H)).1 T = _
  rw [Submodule.coe_sum, sum_apply]
  rfl

variable [CompleteSpace H]

/-- Every bounded linear functional on `finRankDual H` is given by evaluation at a bounded
operator $T \in \mathcal{B}(H)$. -/
theorem exists_op_of_strongDual_finRankDual (Λ : StrongDual ℂ (finRankDual H)) :
    ∃ T : H →L[ℂ] H, ∀ ω : finRankDual H, Λ ω = ω.1 T := by
  let φ : H → StrongDual ℂ H := fun ξ ↦
    LinearMap.mkContinuous
      { toFun := fun η ↦ Λ ⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩
        map_add' := fun η₁ η₂ ↦ by
          have h : (⟨rankOneDual ξ (η₁ + η₂), rankOneDual_mem_finRankDual ξ (η₁ + η₂)⟩ :
              finRankDual H) =
              ⟨rankOneDual ξ η₁, rankOneDual_mem_finRankDual ξ η₁⟩ +
              ⟨rankOneDual ξ η₂, rankOneDual_mem_finRankDual ξ η₂⟩ :=
            Subtype.ext (rankOneDual_add_right ξ η₁ η₂)
          rw [h, map_add]
        map_smul' := fun c η ↦ by
          have h : (⟨rankOneDual ξ (c • η), rankOneDual_mem_finRankDual ξ (c • η)⟩ :
              finRankDual H) =
              c • ⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩ :=
            Subtype.ext (rankOneDual_smul_right c ξ η)
          rw [h, map_smul]; rfl }
      (‖Λ‖ * ‖ξ‖) fun η ↦ by
        change ‖Λ ⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩‖ ≤ ‖Λ‖ * ‖ξ‖ * ‖η‖
        calc ‖Λ ⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩‖
            ≤ ‖Λ‖ * ‖(⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩ : finRankDual H)‖ :=
              Λ.le_opNorm _
          _ = ‖Λ‖ * ‖rankOneDual ξ η‖ := rfl
          _ ≤ ‖Λ‖ * (‖ξ‖ * ‖η‖) :=
              mul_le_mul_of_nonneg_left (norm_rankOneDual_le ξ η) (norm_nonneg Λ)
          _ = ‖Λ‖ * ‖ξ‖ * ‖η‖ := by ring
  have hφ_add : ∀ ξ₁ ξ₂ : H, φ (ξ₁ + ξ₂) = φ ξ₁ + φ ξ₂ := fun ξ₁ ξ₂ ↦ by
    ext η
    have h : (⟨rankOneDual (ξ₁ + ξ₂) η, rankOneDual_mem_finRankDual (ξ₁ + ξ₂) η⟩ :
        finRankDual H) =
        ⟨rankOneDual ξ₁ η, rankOneDual_mem_finRankDual ξ₁ η⟩ +
        ⟨rankOneDual ξ₂ η, rankOneDual_mem_finRankDual ξ₂ η⟩ :=
      Subtype.ext (rankOneDual_add_left ξ₁ ξ₂ η)
    change Λ ⟨rankOneDual (ξ₁ + ξ₂) η, _⟩ =
      Λ ⟨rankOneDual ξ₁ η, _⟩ + Λ ⟨rankOneDual ξ₂ η, _⟩
    rw [h, map_add]
  have hφ_smul : ∀ (c : ℂ) (ξ : H), φ (c • ξ) = (starRingEnd ℂ) c • φ ξ := fun c ξ ↦ by
    ext η
    have h : (⟨rankOneDual (c • ξ) η, rankOneDual_mem_finRankDual (c • ξ) η⟩ :
        finRankDual H) =
        (starRingEnd ℂ) c • ⟨rankOneDual ξ η, rankOneDual_mem_finRankDual ξ η⟩ :=
      Subtype.ext (rankOneDual_smul_left c ξ η)
    change Λ ⟨rankOneDual (c • ξ) η, _⟩ = (starRingEnd ℂ) c * Λ ⟨rankOneDual ξ η, _⟩
    rw [h, map_smul, smul_eq_mul]
  let S : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ (InnerProductSpace.toDual ℂ H).symm (φ ξ)
        map_add' := fun ξ₁ ξ₂ ↦ by rw [hφ_add, map_add]
        map_smul' := fun c ξ ↦ by
          rw [hφ_smul, map_smulₛₗ, starRingEnd_self_apply]; rfl }
      ‖Λ‖ fun ξ ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (φ ξ)‖ ≤ ‖Λ‖ * ‖ξ‖
        rw [(InnerProductSpace.toDual ℂ H).symm.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg Λ) (norm_nonneg ξ)) _
  refine ⟨S.adjoint, fun ω ↦ ?_⟩
  rcases ω with ⟨ω, hω⟩
  refine Submodule.span_induction
    (p := fun v hv ↦ Λ ⟨v, hv⟩ = v S.adjoint) ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨ξ, η, rfl⟩
    change φ ξ η = ⟪ξ, S.adjoint η⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hS : InnerProductSpace.toDual ℂ H (S ξ) = φ ξ :=
      (InnerProductSpace.toDual ℂ H).apply_symm_apply (φ ξ)
    have hSη := congrArg (fun f : StrongDual ℂ H ↦ f η) hS
    simpa [InnerProductSpace.toDual_apply_apply] using hSη.symm
  · change Λ 0 = (0 : StrongDual ℂ (H →L[ℂ] H)) S.adjoint
    simp
  · intro x y hx hy ihx ihy
    have hadd : (⟨x + y, add_mem hx hy⟩ : finRankDual H) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, map_add, ihx, ihy]; rfl
  · intro c x hx ihx
    have hsm : (⟨c • x, Submodule.smul_mem _ c hx⟩ : finRankDual H) = c • ⟨x, hx⟩ := rfl
    rw [hsm, map_smul, ihx]; rfl

/-- Conjugation action $T \mapsto \omega(U^* T U)$ on bounded linear functionals on
$\mathcal{B}(H)$. -/
noncomputable def conjDual (U : H →L[ℂ] H) (ω : StrongDual ℂ (H →L[ℂ] H)) :
    StrongDual ℂ (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ω (star U * T * U)
      map_add' := fun S T ↦ by rw [mul_add, add_mul, map_add]
      map_smul' := fun c T ↦ by
        rw [mul_smul_comm, smul_mul_assoc, map_smul]; rfl }
    (‖ω‖ * ‖U‖ ^ 2) fun T ↦ by
      change ‖ω (star U * T * U)‖ ≤ ‖ω‖ * ‖U‖ ^ 2 * ‖T‖
      calc ‖ω (star U * T * U)‖ ≤ ‖ω‖ * ‖star U * T * U‖ := ω.le_opNorm _
        _ ≤ ‖ω‖ * (‖star U * T‖ * ‖U‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg ω)
        _ ≤ ‖ω‖ * ((‖star U‖ * ‖T‖) * ‖U‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg U)) (norm_nonneg ω)
        _ = ‖ω‖ * ‖U‖ ^ 2 * ‖T‖ := by rw [norm_star]; ring

@[simp] theorem conjDual_apply (U : H →L[ℂ] H) (ω : StrongDual ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) :
    conjDual U ω T = ω (star U * T * U) := rfl

theorem conjDual_rankOneDual (U : H →L[ℂ] H) (ξ η : H) :
    conjDual U (rankOneDual ξ η) = rankOneDual (U ξ) (U η) := by
  ext T
  change ⟪ξ, (star U * T * U) η⟫_ℂ = ⟪U ξ, T (U η)⟫_ℂ
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem conjDual_add (U : H →L[ℂ] H) (ω₁ ω₂ : StrongDual ℂ (H →L[ℂ] H)) :
    conjDual U (ω₁ + ω₂) = conjDual U ω₁ + conjDual U ω₂ := by
  ext T; rfl

theorem conjDual_smul (U : H →L[ℂ] H) (c : ℂ) (ω : StrongDual ℂ (H →L[ℂ] H)) :
    conjDual U (c • ω) = c • conjDual U ω := by
  ext T; rfl

theorem conjDual_mem_finRankDual (U : H →L[ℂ] H) {ω : StrongDual ℂ (H →L[ℂ] H)}
    (hω : ω ∈ finRankDual H) :
    conjDual U ω ∈ finRankDual H := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨ξ, η, rfl⟩
    rw [conjDual_rankOneDual]
    exact rankOneDual_mem_finRankDual (U ξ) (U η)
  · have : conjDual U 0 = 0 := by ext T; simp
    rw [this]; exact zero_mem _
  · intro x y _ _ ihx ihy
    rw [conjDual_add]; exact add_mem ihx ihy
  · intro c x _ ihx
    rw [conjDual_smul]; exact Submodule.smul_mem _ c ihx

/-- Conjugation action restricted to `finRankDual H`. -/
noncomputable def conjDualSub (U : H →L[ℂ] H) (ω : finRankDual H) : finRankDual H :=
  ⟨conjDual U ω.1, conjDual_mem_finRankDual U ω.2⟩

/-- **Day's trick for central states:** given a state $\Phi$ on $\mathcal{B}(H)$ invariant under
finitely many unitaries $U_0, \dots, U_{s-1}$ and finitely many operators $X_0, \dots, X_{r-1}$,
there exists a finite-rank normal state $\omega = \sum_i \langle \xi_i, (\cdot)\xi_i \rangle$
approximating $\Phi$ on each $X_k$ and almost invariant in norm under conjugation by each $U_j$. -/
theorem exists_finRankState_approx_of_centralState
    {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T) (hΦ_one : Φ 1 = 1)
    {r s : ℕ} (X : Fin r → (H →L[ℂ] H)) (U : Fin s → (H →L[ℂ] H))
    (hU_unit : ∀ j, U j ∈ unitary (H →L[ℂ] H))
    (hΦ_U : ∀ j T, Φ (U j * T) = Φ (T * U j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ξ : Fin m → H),
      (∑ i, ‖ξ i‖ ^ 2 = 1) ∧
      (∀ k, ‖(finRankState ξ).1 (X k) - Φ (X k)‖ < ε) ∧
      (∀ j, ‖conjDualSub (U j) (finRankState ξ) - finRankState ξ‖ < ε) := by
  let E := (Fin r → ℂ) × (Fin s → finRankDual H)
  let A : Set E := {v : E | ∃ (m : ℕ) (ξ : Fin m → H),
    (∑ i, ‖ξ i‖ ^ 2 = 1) ∧
    v = (fun k ↦ (finRankState ξ).1 (X k) - Φ (X k),
         fun j ↦ conjDualSub (U j) (finRankState ξ) - finRankState ξ)}
  have hA_conv : Convex ℝ A := by
    rintro v₁ ⟨m₁, ξ₁, hξ₁, rfl⟩ v₂ ⟨m₂, ξ₂, hξ₂, rfl⟩ a b ha hb hab
    let ξ : Fin (m₁ + m₂) → H :=
      Fin.addCases (fun i ↦ ((Real.sqrt a : ℝ) : ℂ) • ξ₁ i)
        (fun j ↦ ((Real.sqrt b : ℝ) : ℂ) • ξ₂ j)
    refine ⟨m₁ + m₂, ξ, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin m₁, ‖ξ (Fin.castAdd m₂ i)‖ ^ 2 = a := by
        simp only [ξ, Fin.addCases_left, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha,
          ← Finset.mul_sum, hξ₁, mul_one]
      have h2 : ∑ j : Fin m₂, ‖ξ (Fin.natAdd m₁ j)‖ ^ 2 = b := by
        simp only [ξ, Fin.addCases_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg b), mul_pow, Real.sq_sqrt hb,
          ← Finset.mul_sum, hξ₂, mul_one]
      rw [h1, h2, hab]
    · have hstate : finRankState ξ =
          (a : ℂ) • finRankState ξ₁ + (b : ℂ) • finRankState ξ₂ := by
        apply Subtype.ext; ext T
        change (finRankState ξ).1 T =
          (a : ℂ) * (finRankState ξ₁).1 T + (b : ℂ) * (finRankState ξ₂).1 T
        rw [finRankState_apply, finRankState_apply, finRankState_apply, Fin.sum_univ_add]
        have h1 : ∑ i : Fin m₁, ⟪ξ (Fin.castAdd m₂ i), T (ξ (Fin.castAdd m₂ i))⟫_ℂ =
            (a : ℂ) * ∑ i : Fin m₁, ⟪ξ₁ i, T (ξ₁ i)⟫_ℂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [ξ, Fin.addCases_left, map_smul, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          have hsq : ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) = (a : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
          calc ((Real.sqrt a : ℝ) : ℂ) * (((Real.sqrt a : ℝ) : ℂ) * ⟪ξ₁ i, T (ξ₁ i)⟫_ℂ)
              = (((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ)) * ⟪ξ₁ i, T (ξ₁ i)⟫_ℂ := by
                  ring
            _ = (a : ℂ) * ⟪ξ₁ i, T (ξ₁ i)⟫_ℂ := by rw [hsq]
        have h2 : ∑ j : Fin m₂, ⟪ξ (Fin.natAdd m₁ j), T (ξ (Fin.natAdd m₁ j))⟫_ℂ =
            (b : ℂ) * ∑ j : Fin m₂, ⟪ξ₂ j, T (ξ₂ j)⟫_ℂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [ξ, Fin.addCases_right, map_smul, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          have hsq : ((Real.sqrt b : ℝ) : ℂ) * ((Real.sqrt b : ℝ) : ℂ) = (b : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb]
          calc ((Real.sqrt b : ℝ) : ℂ) * (((Real.sqrt b : ℝ) : ℂ) * ⟪ξ₂ j, T (ξ₂ j)⟫_ℂ)
              = (((Real.sqrt b : ℝ) : ℂ) * ((Real.sqrt b : ℝ) : ℂ)) * ⟪ξ₂ j, T (ξ₂ j)⟫_ℂ := by
                  ring
            _ = (b : ℂ) * ⟪ξ₂ j, T (ξ₂ j)⟫_ℂ := by rw [hsq]
        rw [h1, h2]
      refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
      · change a • ((finRankState ξ₁).1 (X k) - Φ (X k)) +
            b • ((finRankState ξ₂).1 (X k) - Φ (X k)) =
          (finRankState ξ).1 (X k) - Φ (X k)
        have hst := congrArg (fun ω : finRankDual H ↦ ω.1 (X k)) hstate
        change (finRankState ξ).1 (X k) =
          (a : ℂ) * (finRankState ξ₁).1 (X k) + (b : ℂ) * (finRankState ξ₂).1 (X k) at hst
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        rw [hst, Complex.real_smul, Complex.real_smul]
        calc (a : ℂ) * ((finRankState ξ₁).1 (X k) - Φ (X k)) +
              (b : ℂ) * ((finRankState ξ₂).1 (X k) - Φ (X k))
            = (a : ℂ) * (finRankState ξ₁).1 (X k) + (b : ℂ) * (finRankState ξ₂).1 (X k) -
              ((a : ℂ) + (b : ℂ)) * Φ (X k) := by ring
          _ = (a : ℂ) * (finRankState ξ₁).1 (X k) + (b : ℂ) * (finRankState ξ₂).1 (X k) -
              Φ (X k) := by rw [habC, one_mul]
      · apply Subtype.ext; ext T
        change (a : ℂ) * ((conjDualSub (U k) (finRankState ξ₁) - finRankState ξ₁).1 T) +
            (b : ℂ) * ((conjDualSub (U k) (finRankState ξ₂) - finRankState ξ₂).1 T) =
          (conjDualSub (U k) (finRankState ξ) - finRankState ξ).1 T
        change (a : ℂ) * ((finRankState ξ₁).1 (star (U k) * T * U k) - (finRankState ξ₁).1 T) +
            (b : ℂ) * ((finRankState ξ₂).1 (star (U k) * T * U k) - (finRankState ξ₂).1 T) =
          (finRankState ξ).1 (star (U k) * T * U k) - (finRankState ξ).1 T
        have h1 := congrArg (fun ω : finRankDual H ↦ ω.1 (star (U k) * T * U k)) hstate
        have h2 := congrArg (fun ω : finRankDual H ↦ ω.1 T) hstate
        change (finRankState ξ).1 (star (U k) * T * U k) =
          (a : ℂ) * (finRankState ξ₁).1 (star (U k) * T * U k) +
          (b : ℂ) * (finRankState ξ₂).1 (star (U k) * T * U k) at h1
        change (finRankState ξ).1 T =
          (a : ℂ) * (finRankState ξ₁).1 T + (b : ℂ) * (finRankState ξ₂).1 T at h2
        rw [h1, h2]; ring
  have h0_mem : (0 : E) ∈ closure A := by
    by_contra h0_not
    obtain ⟨f, u, hfu0, hfuA⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ)
      hA_conv.closure isClosed_closure h0_not
    have hu_pos : 0 < u := by
      have : RCLike.re (f 0) = 0 := by simp
      linarith
    let _ : DecidableEq (Fin r) := inferInstance
    let _ : DecidableEq (Fin s) := inferInstance
    let c : Fin r → ℂ := fun k ↦ f (Pi.single k (1 : ℂ), (0 : Fin s → finRankDual H))
    let inj₂ : Fin s → finRankDual H → E := fun j ω ↦
      ((0 : Fin r → ℂ), (Pi.single j ω : Fin s → finRankDual H))
    let Λ : Fin s → StrongDual ℂ (finRankDual H) := fun j ↦
      LinearMap.mkContinuous
        { toFun := fun ω ↦ f (inj₂ j ω)
          map_add' := fun ω₁ ω₂ ↦ by
            have h : inj₂ j (ω₁ + ω₂) = inj₂ j ω₁ + inj₂ j ω₂ := by
              dsimp only [inj₂]
              refine Prod.ext ?_ ?_
              · change (0 : Fin r → ℂ) = 0 + 0; simp
              · change (Pi.single j (ω₁ + ω₂) : Fin s → finRankDual H) =
                  (Pi.single j ω₁ : Fin s → finRankDual H) +
                  (Pi.single j ω₂ : Fin s → finRankDual H)
                rw [Pi.single_add]
            rw [h, map_add]
          map_smul' := fun z ω ↦ by
            have h : inj₂ j (z • ω) = z • inj₂ j ω := by
              dsimp only [inj₂]
              refine Prod.ext ?_ ?_
              · change (0 : Fin r → ℂ) = z • 0; simp
              · change (Pi.single j (z • ω) : Fin s → finRankDual H) =
                  z • (Pi.single j ω : Fin s → finRankDual H)
                rw [Pi.single_smul]
            rw [h, map_smul]; rfl }
        ‖f‖ fun ω ↦ by
          change ‖f (inj₂ j ω)‖ ≤ ‖f‖ * ‖ω‖
          calc ‖f (inj₂ j ω)‖ ≤ ‖f‖ * ‖inj₂ j ω‖ := f.le_opNorm _
            _ ≤ ‖f‖ * ‖ω‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg f)
                rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single]
    choose T hT using fun j ↦ exists_op_of_strongDual_finRankDual (Λ j)
    have hf_eval : ∀ v : E, f v = ∑ k : Fin r, c k * v.1 k + ∑ j : Fin s, (v.2 j).1 (T j) := by
      rintro ⟨a, b⟩
      have hdecomp : (a, b) =
          (∑ k : Fin r, a k • ((Pi.single k (1 : ℂ) : Fin r → ℂ), (0 : Fin s → finRankDual H))) +
          ∑ j : Fin s, ((0 : Fin r → ℂ), Pi.single j (b j)) := by
        refine Prod.ext (funext fun k ↦ ?_) (funext fun j ↦ ?_)
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact hT j (b j)
    let S₀ : H →L[ℂ] H :=
      ∑ k : Fin r, c k • X k + ∑ j : Fin s, (star (U j) * T j * U j - T j)
    have hΦ_S₀ : Φ S₀ = ∑ k : Fin r, c k * Φ (X k) := by
      simp only [S₀, map_add, map_sum, map_smul, smul_eq_mul, map_sub]
      have hzero : ∑ j : Fin s, (Φ (star (U j) * T j * U j) - Φ (T j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hunit := (Unitary.mem_iff.mp (hU_unit j)).2
        have h1 : Φ (star (U j) * T j * U j) = Φ (U j * (star (U j) * T j)) :=
          (hΦ_U j (star (U j) * T j)).symm
        rw [h1, ← mul_assoc, hunit, one_mul, sub_self]
      rw [hzero, add_zero]
    have hunit_gt : ∀ x : H, ‖x‖ = 1 → u < (⟪x, S₀ x⟫_ℂ - Φ S₀).re := fun x hx ↦ by
      let ξ₁ : Fin 1 → H := fun _ ↦ x
      let v : E := (fun k ↦ (finRankState ξ₁).1 (X k) - Φ (X k),
        fun j ↦ conjDualSub (U j) (finRankState ξ₁) - finRankState ξ₁)
      have hvA : v ∈ closure A := subset_closure ⟨1, ξ₁, by simp [ξ₁, hx], rfl⟩
      have hfv : f v = ⟪x, S₀ x⟫_ℂ - Φ S₀ := by
        rw [hf_eval v]
        have h1 : ∑ k : Fin r, c k * ((finRankState ξ₁).1 (X k) - Φ (X k)) =
            ⟪x, (∑ k : Fin r, c k • X k) x⟫_ℂ - Φ S₀ := by
          rw [hΦ_S₀, sum_apply, inner_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [ξ₁, mul_sub]
        have h2 : ∑ j : Fin s,
            (conjDualSub (U j) (finRankState ξ₁) - finRankState ξ₁).1 (T j) =
            ⟪x, (∑ j : Fin s, (star (U j) * T j * U j - T j)) x⟫_ℂ := by
          rw [sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (finRankState ξ₁).1 (star (U j) * T j * U j) - (finRankState ξ₁).1 (T j) =
            ⟪x, (star (U j) * T j * U j - T j) x⟫_ℂ
          simp [ξ₁]
        rw [h1, h2]
        have hsum : ⟪x, S₀ x⟫_ℂ =
            ⟪x, (∑ k : Fin r, c k • X k) x⟫_ℂ +
            ⟪x, (∑ j : Fin s, (star (U j) * T j * U j - T j)) x⟫_ℂ := by
          simp [S₀]
        rw [hsum]; ring
      have hgt := hfuA v hvA
      rw [hfv] at hgt
      exact hgt
    let S : H →L[ℂ] H := (2⁻¹ : ℂ) • (S₀ + star S₀)
    let α : ℝ := (Φ S₀).re
    let P : H →L[ℂ] H := S - ((α + u : ℝ) : ℂ) • (1 : H →L[ℂ] H)
    have hP_sa : star P = P := by
      have hS_sa : star S = S := by
        simp only [S, star_smul, star_add, star_star, add_comm]
        congr 1; simp
      simp only [P, star_sub, hS_sa, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    have hS_inner : ∀ x : H, ⟪x, S x⟫_ℂ = ((⟪x, S₀ x⟫_ℂ).re : ℂ) := fun x ↦ by
      change ⟪x, (2⁻¹ : ℂ) • (S₀ x + (star S₀) x)⟫_ℂ = _
      rw [inner_smul_right, inner_add_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (S₀ x) x,
        Complex.add_conj]
      push_cast; ring
    have hP_pos : 0 ≤ P := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
      · change ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hP_sa]
      · change (0 : ℂ) ≤ ⟪P x, x⟫_ℂ
        have hPx : ⟪P x, x⟫_ℂ = ⟪x, P x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            hP_sa]
        rw [hPx]
        have hP_eq : ⟪x, P x⟫_ℂ = (((⟪x, S₀ x⟫_ℂ).re - (α + u) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
          have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
          change ⟪x, S x - ((α + u : ℝ) : ℂ) • x⟫_ℂ = _
          rw [inner_sub_right, hS_inner, inner_smul_right, hxx]
          push_cast; ring
        rw [hP_eq]
        refine Complex.le_def.mpr ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
        simp only [Complex.zero_re, Complex.ofReal_re]
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let y : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
          have hy : ‖y‖ = 1 := by
            simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
              inv_mul_cancel₀ hnx.ne']
          have hgt := hunit_gt y hy
          have hy_in : ⟪y, S₀ y⟫_ℂ = ((‖x‖⁻¹ ^ 2 : ℝ) : ℂ) * ⟪x, S₀ x⟫_ℂ := by
            simp only [y, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          rw [Complex.sub_re, hy_in, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at hgt
          have hpos_mul : 0 < ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * (⟪x, S₀ x⟫_ℂ).re - α - u) :=
            mul_pos (pow_pos hnx 2) (by linarith)
          have hsimp : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * (⟪x, S₀ x⟫_ℂ).re - α - u) =
              (⟪x, S₀ x⟫_ℂ).re - (α + u) * ‖x‖ ^ 2 := by
            field_simp [hnx.ne']; ring
          linarith
    have hΦ_P : 0 ≤ (Φ P).re := by
      simpa using (Complex.le_def.mp (hΦ_pos P hP_pos)).1
    have hΦ_S : Φ S = (α : ℂ) := by
      have hstar : Φ (star S₀) = star (Φ S₀) := by
        simpa using posLinear_conj_symm hΦ_pos 1 S₀
      change Φ ((2⁻¹ : ℂ) • (S₀ + star S₀)) = (α : ℂ)
      rw [map_smul, map_add, hstar, smul_eq_mul, Complex.star_def, Complex.add_conj]
      push_cast; ring
    have hΦ_P_eq : (Φ P).re = -u := by
      change (Φ (S - ((α + u : ℝ) : ℂ) • (1 : H →L[ℂ] H))).re = -u
      rw [map_sub, hΦ_S, map_smul, hΦ_one, smul_eq_mul, mul_one, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_re]
      ring
    linarith
  obtain ⟨v, hvA, hv_dist⟩ := Metric.mem_closure_iff.mp h0_mem ε hε
  rcases hvA with ⟨m, ξ, hξ, rfl⟩
  rw [dist_zero_left] at hv_dist
  refine ⟨m, ξ, hξ, fun k ↦ ?_, fun j ↦ ?_⟩
  · calc ‖(finRankState ξ).1 (X k) - Φ (X k)‖
        ≤ ‖(fun k' : Fin r ↦ (finRankState ξ).1 (X k') - Φ (X k'))‖ :=
            norm_le_pi_norm (fun k' : Fin r ↦ (finRankState ξ).1 (X k') - Φ (X k')) k
      _ ≤ ‖((fun k' : Fin r ↦ (finRankState ξ).1 (X k') - Φ (X k')),
            (fun j' : Fin s ↦ conjDualSub (U j') (finRankState ξ) - finRankState ξ))‖ := by
            rw [Prod.norm_def]; exact le_max_left _ _
      _ < ε := hv_dist
  · calc ‖conjDualSub (U j) (finRankState ξ) - finRankState ξ‖
        ≤ ‖(fun j' : Fin s ↦ conjDualSub (U j') (finRankState ξ) - finRankState ξ)‖ :=
            norm_le_pi_norm
              (fun j' : Fin s ↦ conjDualSub (U j') (finRankState ξ) - finRankState ξ) j
      _ ≤ ‖((fun k' : Fin r ↦ (finRankState ξ).1 (X k') - Φ (X k')),
            (fun j' : Fin s ↦ conjDualSub (U j') (finRankState ξ) - finRankState ξ))‖ := by
            rw [Prod.norm_def]; exact le_max_right _ _
      _ < ε := hv_dist

end DayTrick

section FiniteDimPowersStormer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every finite-rank normal state $\sum_i \langle \xi_i, (\cdot)\xi_i \rangle$ admits an
orthonormal diagonal representation $\sum_a \lambda_a \langle e_a, (\cdot) e_a \rangle$ with
$\lambda_a \ge 0$. -/
theorem exists_orthonormal_repr_finRankState {m : ℕ} (ξ : Fin m → H) :
    ∃ (n : ℕ) (e : Fin n → H) (lam : Fin n → ℝ),
      Orthonormal ℂ e ∧
      (∀ a, 0 ≤ lam a) ∧
      (∀ T : H →L[ℂ] H, (finRankState ξ).1 T = ∑ a, (lam a : ℂ) * ⟪e a, T (e a)⟫_ℂ) := by
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range ξ)
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range ξ)
  let A : W →ₗ[ℂ] W :=
    { toFun := fun v ↦
        ∑ i : Fin m, ⟪ξ i, v.1⟫_ℂ • (⟨ξ i, Submodule.subset_span ⟨i, rfl⟩⟩ : W)
      map_add' := fun v w ↦ by
        simp only [Submodule.coe_add, inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, mul_smul, ← Finset.smul_sum]; rfl }
  have hA_sym : A.IsSymmetric := fun v w ↦ by
    change ⟪(∑ i : Fin m, ⟪ξ i, v.1⟫_ℂ • (⟨ξ i, _⟩ : W)).1, w.1⟫_ℂ =
      ⟪v.1, (∑ i : Fin m, ⟪ξ i, w.1⟫_ℂ • (⟨ξ i, _⟩ : W)).1⟫_ℂ
    rw [Submodule.coe_sum, Submodule.coe_sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  let n : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin n) ℂ W := hA_sym.eigenvectorBasis rfl
  let lam : Fin n → ℝ := hA_sym.eigenvalues rfl
  let e : Fin n → H := fun a ↦ (b a).1
  refine ⟨n, e, lam, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro a c
    exact (orthonormal_iff_ite.mp b.orthonormal) a c
  · intro a
    have h1 : (lam a : ℂ) = ⟪b a, A (b a)⟫_ℂ := by
      have hba : ⟪b a, b a⟫_ℂ = 1 := by simp
      rw [hA_sym.apply_eigenvectorBasis rfl a, inner_smul_right, hba, mul_one]; rfl
    have h2 : ⟪b a, A (b a)⟫_ℂ = ∑ i : Fin m, ((‖⟪ξ i, e a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪e a, (∑ i : Fin m, ⟪ξ i, e a⟫_ℂ • (⟨ξ i, _⟩ : W)).1⟫_ℂ = _
      rw [Submodule.coe_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SetLike.val_smul, inner_smul_right, ← inner_conj_symm (e a) (ξ i), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  · intro T
    rw [finRankState_apply]
    have hexp : ∀ i : Fin m, ξ i = ∑ a : Fin n, ⟪e a, ξ i⟫_ℂ • e a := fun i ↦ by
      have hb := b.sum_repr' ⟨ξ i, Submodule.subset_span ⟨i, rfl⟩⟩
      have hval := congrArg Subtype.val hb
      simpa [e] using hval.symm
    calc ∑ i : Fin m, ⟪ξ i, T (ξ i)⟫_ℂ
        = ∑ i : Fin m, ∑ a : Fin n, ∑ c : Fin n,
            (⟪ξ i, e a⟫_ℂ * ⟪e c, ξ i⟫_ℂ) * ⟪e a, T (e c)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hexp i]
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [map_smul, inner_smul_left, inner_smul_right, inner_conj_symm]; ring
      _ = ∑ a : Fin n, ∑ c : Fin n,
            (∑ i : Fin m, ⟪e c, ξ i⟫_ℂ * ⟪ξ i, e a⟫_ℂ) * ⟪e a, T (e c)⟫_ℂ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ a : Fin n, (lam a : ℂ) * ⟪e a, T (e a)⟫_ℂ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hinner : ∀ c : Fin n,
              ∑ i : Fin m, ⟪e c, ξ i⟫_ℂ * ⟪ξ i, e a⟫_ℂ =
                if c = a then (lam a : ℂ) else 0 := fun c ↦ by
            have hAac : ⟪b c, A (b a)⟫_ℂ = ∑ i : Fin m, ⟪e c, ξ i⟫_ℂ * ⟪ξ i, e a⟫_ℂ := by
              change ⟪e c, (∑ i : Fin m, ⟪ξ i, e a⟫_ℂ • (⟨ξ i, _⟩ : W)).1⟫_ℂ = _
              rw [Submodule.coe_sum, inner_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [SetLike.val_smul, inner_smul_right, mul_comm]
            rw [← hAac, hA_sym.apply_eigenvectorBasis rfl a, inner_smul_right,
              (orthonormal_iff_ite.mp b.orthonormal) c a]
            split_ifs <;> simp [lam]
          simp_rw [hinner]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca]
          · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma bessel_sum_sq_le {d : ℕ} {f : Fin d → H} (hf : Orthonormal ℂ f) (w : H) :
    ∑ k : Fin d, ‖⟪f k, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let p : H := ∑ k : Fin d, ⟪f k, w⟫_ℂ • f k
  have hp_norm_sq : ‖p‖ ^ 2 = ∑ k : Fin d, ‖⟪f k, w⟫_ℂ‖ ^ 2 := by
    have hin : ⟪p, p⟫_ℂ = ∑ k : Fin d, ((‖⟪f k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · have hkk : ⟪f k, f k⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.mp hf) k k
        rw [hkk, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro j _ hjk
        have hjk0 : ⟪f j, f k⟫_ℂ = 0 := by
          simpa [hjk] using (orthonormal_iff_ite.mp hf) j k
        rw [hjk0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hpp_c : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hpp_c] at hin
    have hre := congrArg Complex.re hin
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    simp_rw [Complex.ofReal_re] at hre
    exact hre
  have horth : ⟪w - p, p⟫_ℂ = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    have hwp : ⟪w, p⟫_ℂ = ∑ k : Fin d, ((‖⟪f k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← inner_conj_symm w (f k), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpp : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hwp, hpp, hp_norm_sq]; push_cast; rfl
  have hpyth : ‖w‖ ^ 2 = ‖w - p‖ ^ 2 + ‖p‖ ^ 2 := by
    have h1 : w = (w - p) + p := by abel
    have h2 : ⟪w, w⟫_ℂ = ⟪w - p, w - p⟫_ℂ + ⟪p, p⟫_ℂ := by
      conv_lhs => rw [h1]
      rw [inner_add_left, inner_add_right, inner_add_right, horth,
        ← inner_conj_symm p (w - p), horth, map_zero, add_zero, zero_add]
    have hww : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    have hwp2 : ⟪w - p, w - p⟫_ℂ = ((‖w - p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    have hpp2 : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hww, hwp2, hpp2] at h2
    have hre := congrArg Complex.re h2
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  rw [← hp_norm_sq]
  linarith [sq_nonneg ‖w - p‖]

variable [CompleteSpace H]

/-- **Finite-dimensional Powers–Størmer operator inequality:** given an orthonormal family
$\{e_a\}$, weights $\lambda_a \ge 0$, a normal functional
$\omega(T) = \sum_a \lambda_a \langle e_a, T e_a \rangle$, and a unitary $U \in \mathcal{B}(H)$,
the difference of square-root operators $R - K$ admits an orthonormal eigendecomposition
$\sum_k \mu_k |f_k\rangle\langle f_k|$ with $\sum_k \mu_k^2 \le \|U \cdot \omega - \omega\|$. -/
theorem exists_powers_stormer_diff_decomp
    {n : ℕ} (e : Fin n → H) (lam : Fin n → ℝ)
    (he : Orthonormal ℂ e) (hlam : ∀ a, 0 ≤ lam a)
    (ω : StrongDual ℂ (H →L[ℂ] H))
    (hω : ∀ T : H →L[ℂ] H, ω T = ∑ a, (lam a : ℂ) * ⟪e a, T (e a)⟫_ℂ)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ∃ (d : ℕ) (f : Fin d → H) (μ : Fin d → ℝ),
      Orthonormal ℂ f ∧
      (∑ k, (μ k) ^ 2 ≤ ‖conjDual U ω - ω‖) ∧
      ∀ v : H,
        (∑ a, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), v⟫_ℂ) • U (e a)) -
          (∑ a, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, v⟫_ℂ) • e a) =
          ∑ k, ((μ k : ℂ) * ⟪f k, v⟫_ℂ) • f k := by
  have hU_inner : ∀ x y : H, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, (Unitary.mem_iff.mp hU).1, one_apply_eq_self]
  have hUe : Orthonormal ℂ (fun a ↦ U (e a)) := by
    rw [orthonormal_iff_ite]; intro a b
    rw [hU_inner, (orthonormal_iff_ite.mp he) a b]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range e ∪ Set.range (fun a ↦ U (e a)))
  let _ : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range e).union (Set.finite_range _))
  have heW : ∀ a, e a ∈ W := fun a ↦ Submodule.subset_span (Or.inl ⟨a, rfl⟩)
  have hUeW : ∀ a, U (e a) ∈ W := fun a ↦ Submodule.subset_span (Or.inr ⟨a, rfl⟩)
  let K : W →ₗ[ℂ] W :=
    { toFun := fun w ↦
        ∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, w.1⟫_ℂ) • (⟨e a, heW a⟩ : W)
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, ← mul_assoc, mul_left_comm _ c,
          mul_smul, ← Finset.smul_sum]; rfl }
  let R : W →ₗ[ℂ] W :=
    { toFun := fun w ↦
        ∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), w.1⟫_ℂ) •
          (⟨U (e a), hUeW a⟩ : W)
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Submodule.coe_smul, inner_smul_right, ← mul_assoc, mul_left_comm _ c,
          mul_smul, ← Finset.smul_sum]; rfl }
  have hK_sym : K.IsSymmetric := fun v w ↦ by
    change ⟪(K v).1, w.1⟫_ℂ = ⟪v.1, (K w).1⟫_ℂ
    dsimp only [K, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_sum, Submodule.coe_sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right, map_mul,
      Complex.conj_ofReal, inner_conj_symm]
    ring
  have hR_sym : R.IsSymmetric := fun v w ↦ by
    change ⟪(R v).1, w.1⟫_ℂ = ⟪v.1, (R w).1⟫_ℂ
    dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_sum, Submodule.coe_sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right, map_mul,
      Complex.conj_ofReal, inner_conj_symm]
    ring
  have hK_pos : ∀ w : W, 0 ≤ (⟪w, K w⟫_ℂ).re := fun w ↦ by
    have hin : ⟪w, K w⟫_ℂ =
        ∑ a : Fin n, ((Real.sqrt (lam a) * ‖⟪e a, w.1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪w.1, (K w).1⟫_ℂ = _
      dsimp only [K, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_sum, inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SetLike.val_smul, inner_smul_right]
      change (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, w.1⟫_ℂ) * ⟪w.1, e a⟫_ℂ = _
      rw [← inner_conj_symm w.1 (e a), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul]
    rw [hin, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ ↦ by
      rw [Complex.ofReal_re]; exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hR_pos : ∀ w : W, 0 ≤ (⟪w, R w⟫_ℂ).re := fun w ↦ by
    have hin : ⟪w, R w⟫_ℂ =
        ∑ a : Fin n, ((Real.sqrt (lam a) * ‖⟪U (e a), w.1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪w.1, (R w).1⟫_ℂ = _
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_sum, inner_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SetLike.val_smul, inner_smul_right]
      change (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), w.1⟫_ℂ) * ⟪w.1, U (e a)⟫_ℂ = _
      rw [← inner_conj_symm w.1 (U (e a)), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul]
    rw [hin, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ ↦ by
      rw [Complex.ofReal_re]; exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hKK : ∀ w : W, ⟪w, (K * K) w⟫_ℂ = ∑ a : Fin n, (lam a : ℂ) * (⟪w.1, e a⟫_ℂ * ⟪e a, w.1⟫_ℂ) :=
    fun w ↦ by
      change ⟪w, K (K w)⟫_ℂ = _
      rw [← hK_sym w (K w)]
      change ⟪(K w).1, (K w).1⟫_ℂ = _
      dsimp only [K, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_sum, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · rw [SetLike.val_smul, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
          inner_conj_symm]
        have haa : ⟪e a, e a⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.mp he) a a
        rw [haa, mul_one]
        have hsq : ((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ) = (lam a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam a)]
        calc ((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪w.1, e a⟫_ℂ *
              (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, w.1⟫_ℂ)
            = (((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ)) *
              (⟪w.1, e a⟫_ℂ * ⟪e a, w.1⟫_ℂ) := by ring
          _ = (lam a : ℂ) * (⟪w.1, e a⟫_ℂ * ⟪e a, w.1⟫_ℂ) := by rw [hsq]
      · intro b _ hba
        rw [SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right]
        have hab : ⟪e a, e b⟫_ℂ = 0 := by
          simpa [Ne.symm hba] using (orthonormal_iff_ite.mp he) a b
        rw [hab, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  have hRR : ∀ w : W,
      ⟪w, (R * R) w⟫_ℂ = ∑ a : Fin n, (lam a : ℂ) * (⟪w.1, U (e a)⟫_ℂ * ⟪U (e a), w.1⟫_ℂ) :=
    fun w ↦ by
      change ⟪w, R (R w)⟫_ℂ = _
      rw [← hR_sym w (R w)]
      change ⟪(R w).1, (R w).1⟫_ℂ = _
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.coe_sum, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · rw [SetLike.val_smul, inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
          inner_conj_symm]
        have haa : ⟪U (e a), U (e a)⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.mp hUe) a a
        rw [haa, mul_one]
        have hsq : ((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ) = (lam a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam a)]
        calc ((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪w.1, U (e a)⟫_ℂ *
              (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), w.1⟫_ℂ)
            = (((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ)) *
              (⟪w.1, U (e a)⟫_ℂ * ⟪U (e a), w.1⟫_ℂ) := by ring
          _ = (lam a : ℂ) * (⟪w.1, U (e a)⟫_ℂ * ⟪U (e a), w.1⟫_ℂ) := by rw [hsq]
      · intro b _ hba
        rw [SetLike.val_smul, SetLike.val_smul, inner_smul_left, inner_smul_right]
        have hab : ⟪U (e a), U (e b)⟫_ℂ = 0 := by
          simpa [Ne.symm hba] using (orthonormal_iff_ite.mp hUe) a b
        rw [hab, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
  let X : W →ₗ[ℂ] W := R - K
  let Y : W →ₗ[ℂ] W := R + K
  have hX_sym : X.IsSymmetric := hR_sym.sub hK_sym
  let d : ℕ := Module.finrank ℂ W
  let c : OrthonormalBasis (Fin d) ℂ W := hX_sym.eigenvectorBasis rfl
  let μ : Fin d → ℝ := hX_sym.eigenvalues rfl
  let f : Fin d → H := fun k ↦ (c k).1
  have hf_orth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]; intro k j; exact (orthonormal_iff_ite.mp c.orthonormal) k j
  refine ⟨d, f, μ, hf_orth, ?_, ?_⟩
  · let sgn : Fin d → ℝ := fun k ↦ if 0 ≤ μ k then 1 else -1
    let V : H →L[ℂ] H :=
      LinearMap.mkContinuous
        { toFun := fun w ↦ ∑ k : Fin d, ((sgn k : ℝ) : ℂ) • (⟪f k, w⟫_ℂ • f k)
          map_add' := fun x y ↦ by
            simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
          map_smul' := fun z x ↦ by
            change ∑ k : Fin d, ((sgn k : ℝ) : ℂ) • (⟪f k, z • x⟫_ℂ • f k) =
              z • ∑ k : Fin d, ((sgn k : ℝ) : ℂ) • (⟪f k, x⟫_ℂ • f k)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_right, smul_smul, smul_smul, smul_smul]; congr 1; ring }
        1 fun w ↦ by
          change ‖∑ k : Fin d, ((sgn k : ℝ) : ℂ) • (⟪f k, w⟫_ℂ • f k)‖ ≤ 1 * ‖w‖
          rw [one_mul]
          let v : H := ∑ k : Fin d, ((sgn k : ℝ) : ℂ) • (⟪f k, w⟫_ℂ • f k)
          have hv_sq : ‖v‖ ^ 2 = ∑ k : Fin d, ‖⟪f k, w⟫_ℂ‖ ^ 2 := by
            have hin : ⟪v, v⟫_ℂ = ∑ k : Fin d, ((‖⟪f k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
                Complex.conj_ofReal]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_eq_single k]
              · have hkk : ⟪f k, f k⟫_ℂ = 1 := by
                  simpa using (orthonormal_iff_ite.mp hf_orth) k k
                rw [hkk, mul_one]
                have hs : ((sgn k : ℝ) : ℂ) * ((sgn k : ℝ) : ℂ) = 1 := by
                  dsimp [sgn]; split_ifs <;> norm_num
                calc ((sgn k : ℝ) : ℂ) * (⟪f k, w⟫_ℂ *
                      (((sgn k : ℝ) : ℂ) * (starRingEnd ℂ) ⟪f k, w⟫_ℂ))
                    = (((sgn k : ℝ) : ℂ) * ((sgn k : ℝ) : ℂ)) *
                      (⟪f k, w⟫_ℂ * (starRingEnd ℂ) ⟪f k, w⟫_ℂ) := by ring
                  _ = ((‖⟪f k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                      rw [hs, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · intro j _ hjk
                have hjk0 : ⟪f j, f k⟫_ℂ = 0 := by
                  simpa [hjk] using (orthonormal_iff_ite.mp hf_orth) j k
                rw [hjk0, mul_zero, mul_zero]
              · intro hk; exact absurd (Finset.mem_univ k) hk
            have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
            rw [hvv] at hin
            have hre := congrArg Complex.re hin
            rw [Complex.ofReal_re, Complex.re_sum] at hre
            simp_rw [Complex.ofReal_re] at hre
            exact hre
          have hle := bessel_sum_sq_le hf_orth w
          rw [← hv_sq] at hle
          nlinarith [norm_nonneg v, norm_nonneg w]
    have hV_norm : ‖V‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hdiff_V : (conjDual U ω - ω) V =
        ∑ k : Fin d, (sgn k : ℂ) * ⟪c k, (R * R - K * K) (c k)⟫_ℂ := by
      have h1 : ω V = ∑ k : Fin d, (sgn k : ℂ) * ⟪c k, (K * K) (c k)⟫_ℂ := by
        rw [hω V]
        calc ∑ a : Fin n, (lam a : ℂ) * ⟪e a, V (e a)⟫_ℂ
            = ∑ a : Fin n, ∑ k : Fin d,
                (sgn k : ℂ) * ((lam a : ℂ) * (⟪f k, e a⟫_ℂ * ⟪e a, f k⟫_ℂ)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              change (lam a : ℂ) * ⟪e a, ∑ k : Fin d, ((sgn k : ℝ) : ℂ) •
                (⟪f k, e a⟫_ℂ • f k)⟫_ℂ = _
              simp only [inner_sum, inner_smul_right, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k : Fin d, (sgn k : ℂ) * ⟪c k, (K * K) (c k)⟫_ℂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.mul_sum, hKK (c k)]
      have h2 : conjDual U ω V = ∑ k : Fin d, (sgn k : ℂ) * ⟪c k, (R * R) (c k)⟫_ℂ := by
        rw [conjDual_apply, hω (star U * V * U)]
        calc ∑ a : Fin n, (lam a : ℂ) * ⟪e a, (star U * V * U) (e a)⟫_ℂ
            = ∑ a : Fin n, (lam a : ℂ) * ⟪U (e a), V (U (e a))⟫_ℂ := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [mul_apply_eq_comp, mul_apply_eq_comp,
                ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          _ = ∑ a : Fin n, ∑ k : Fin d,
                (sgn k : ℂ) * ((lam a : ℂ) * (⟪f k, U (e a)⟫_ℂ * ⟪U (e a), f k⟫_ℂ)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              change (lam a : ℂ) * ⟪U (e a), ∑ k : Fin d, ((sgn k : ℝ) : ℂ) •
                (⟪f k, U (e a)⟫_ℂ • f k)⟫_ℂ = _
              simp only [inner_sum, inner_smul_right, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k : Fin d, (sgn k : ℂ) * ⟪c k, (R * R) (c k)⟫_ℂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.mul_sum, hRR (c k)]
      change conjDual U ω V - ω V = _
      rw [h2, h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.sub_apply, inner_sub_right, mul_sub]
    have hterm_ge : ∀ k : Fin d,
        (μ k) ^ 2 ≤ ((sgn k : ℂ) * ⟪c k, (R * R - K * K) (c k)⟫_ℂ).re := fun k ↦ by
      have halg : (2 : ℂ) • (R * R - K * K) = X * Y + Y * X := by
        ext1 w
        change (2 : ℂ) • (R (R w) - K (K w)) = (R - K) ((R + K) w) + (R + K) ((R - K) w)
        simp only [LinearMap.sub_apply, LinearMap.add_apply, map_add, map_sub, two_smul]
        abel
      have h2eq : (2 : ℂ) * ⟪c k, (R * R - K * K) (c k)⟫_ℂ =
          (2 : ℂ) * (μ k : ℂ) * ⟪c k, Y (c k)⟫_ℂ := by
        calc (2 : ℂ) * ⟪c k, (R * R - K * K) (c k)⟫_ℂ
            = ⟪c k, ((2 : ℂ) • (R * R - K * K)) (c k)⟫_ℂ := by
                rw [LinearMap.smul_apply, inner_smul_right]
          _ = ⟪c k, (X (Y (c k))) + Y (X (c k))⟫_ℂ := by rw [halg]; rfl
          _ = ⟪X (c k), Y (c k)⟫_ℂ + ⟪c k, Y (X (c k))⟫_ℂ := by
                rw [inner_add_right, hX_sym (c k) (Y (c k))]
          _ = (2 : ℂ) * (μ k : ℂ) * ⟪c k, Y (c k)⟫_ℂ := by
                have heig : X (c k) = (μ k : ℂ) • c k := by simp [c, μ]
                rw [heig, inner_smul_left, map_smul, inner_smul_right, Complex.conj_ofReal]
                ring
      have h1eq : ⟪c k, (R * R - K * K) (c k)⟫_ℂ = (μ k : ℂ) * ⟪c k, Y (c k)⟫_ℂ :=
        mul_left_cancel₀ two_ne_zero (by rw [h2eq]; ring)
      rw [h1eq]
      have hre : ((sgn k : ℂ) * ((μ k : ℂ) * ⟪c k, Y (c k)⟫_ℂ)).re =
          (sgn k * μ k) * (⟪c k, Y (c k)⟫_ℂ).re := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]
      have hμ_eq : μ k = (⟪c k, R (c k)⟫_ℂ).re - (⟪c k, K (c k)⟫_ℂ).re := by
        have h1 : (μ k : ℂ) = ⟪c k, X (c k)⟫_ℂ := by
          have heig : X (c k) = (μ k : ℂ) • c k := by simp [c, μ]
          have hck : ⟪c k, c k⟫_ℂ = 1 := by simp
          rw [heig, inner_smul_right, hck, mul_one]
        have h2 := congrArg Complex.re h1
        simpa [X, inner_sub_right] using h2
      have hY_eq : (⟪c k, Y (c k)⟫_ℂ).re = (⟪c k, R (c k)⟫_ℂ).re + (⟪c k, K (c k)⟫_ℂ).re := by
        simp [Y]
      have hR0 := hR_pos (c k)
      have hK0 := hK_pos (c k)
      have habs : |μ k| ≤ (⟪c k, Y (c k)⟫_ℂ).re := by
        rw [hμ_eq, hY_eq, abs_le]; constructor <;> linarith
      have hsgn : sgn k * μ k = |μ k| := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      rw [hsgn]
      nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
    calc ∑ k : Fin d, (μ k) ^ 2
        ≤ ∑ k : Fin d, ((sgn k : ℂ) * ⟪c k, (R * R - K * K) (c k)⟫_ℂ).re :=
          Finset.sum_le_sum fun k _ ↦ hterm_ge k
      _ = ((conjDual U ω - ω) V).re := by rw [hdiff_V, Complex.re_sum]
      _ ≤ ‖(conjDual U ω - ω) V‖ := Complex.re_le_norm _
      _ ≤ ‖conjDual U ω - ω‖ * ‖V‖ := (conjDual U ω - ω).le_opNorm V
      _ ≤ ‖conjDual U ω - ω‖ := by
          calc ‖conjDual U ω - ω‖ * ‖V‖ ≤ ‖conjDual U ω - ω‖ * 1 :=
                mul_le_mul_of_nonneg_left hV_norm (norm_nonneg _)
            _ = ‖conjDual U ω - ω‖ := mul_one _
  · intro v
    let pW : W := W.orthogonalProjectionOnto v
    have horth : ∀ w : W, ⟪w.1, v⟫_ℂ = ⟪w, pW⟫_ℂ := fun w ↦ by
      have hmem : v - pW.1 ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have h0 : ⟪w.1, v - pW.1⟫_ℂ = 0 := hmem w.1 w.2
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0
    have hLHS :
        (∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), v⟫_ℂ) • U (e a)) -
          (∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, v⟫_ℂ) • e a) =
          (X pW).1 := by
      change _ = (R pW).1 - (K pW).1
      congr 1
      · change _ = (∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪U (e a), pW.1⟫_ℂ) •
          (⟨U (e a), hUeW a⟩ : W)).1
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [SetLike.val_smul, horth ⟨U (e a), hUeW a⟩]; rfl
      · change _ = (∑ a : Fin n, (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, pW.1⟫_ℂ) •
          (⟨e a, heW a⟩ : W)).1
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [SetLike.val_smul, horth ⟨e a, heW a⟩]; rfl
    rw [hLHS]
    have hXpW : X pW = ∑ k : Fin d, ((μ k : ℂ) * ⟪c k, pW⟫_ℂ) • c k := by
      conv_lhs => rw [← c.sum_repr' pW]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heig : X (c k) = (μ k : ℂ) • c k := by simp [c, μ]
      rw [map_smul, heig, smul_smul, mul_comm]
    rw [hXpW, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SetLike.val_smul, ← horth (c k)]

end FiniteDimPowersStormer

section HilbertSchmidtBilinear

variable {G E : Type*} [Group G]

private lemma rightMulOp_add (x y : groupVonNeumannAlgebra G) :
    rightMulOp (x + y) = rightMulOp x + rightMulOp y := by
  ext ξ g; simp [rightMulOp_apply, star_add]

private lemma rightMulOp_smul (c : ℂ) (x : groupVonNeumannAlgebra G) :
    rightMulOp (c • x) = c • rightMulOp x := by
  ext ξ g
  change groupTomitaJ ((star (c • x.1)) (groupTomitaJ ξ)) g =
    c * groupTomitaJ ((star x.1) (groupTomitaJ ξ)) g
  rw [star_smul, smul_apply, map_smulₛₗ, Complex.star_def, starRingEnd_self_apply]
  rfl

private lemma rightMulOp_sum {ι : Type*} (s : Finset ι) (x : ι → groupVonNeumannAlgebra G) :
    rightMulOp (∑ i ∈ s, x i) = ∑ i ∈ s, rightMulOp (x i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · ext ξ g; simp [rightMulOp_apply]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, rightMulOp_add, ih]

/-- Finite-sum Hilbert–Schmidt tensor vector
$\sum_a \sqrt{\lambda_a} (S e_a) \otimes J e_a \in \ell^2((G \times E) \times G)$. -/
noncomputable def vecHS {n : ℕ}
    (S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (e : Fin n → lp (fun _ : G ↦ ℂ) 2) (lam : Fin n → ℝ) :
    lp (fun _ : (G × E) × G ↦ ℂ) 2 :=
  ∑ a : Fin n, lpTensorVec (((Real.sqrt (lam a) : ℝ) : ℂ) • S (e a)) (groupTomitaJ (e a))

private lemma vecHS_add_op {n : ℕ}
    (S₁ S₂ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (e : Fin n → lp (fun _ : G ↦ ℂ) 2) (lam : Fin n → ℝ) :
    vecHS (S₁ + S₂) e lam = vecHS S₁ e lam + vecHS S₂ e lam := by
  simp only [vecHS, add_apply, smul_add, lpTensorVec_add_left, Finset.sum_add_distrib]

private lemma vecHS_smul_op {n : ℕ} (c : ℂ)
    (S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (e : Fin n → lp (fun _ : G ↦ ℂ) 2) (lam : Fin n → ℝ) :
    vecHS (c • S) e lam = c • vecHS S e lam := by
  simp only [vecHS, smul_apply, smul_comm _ c, lpTensorVec_smul_left, Finset.smul_sum]

private lemma vecHS_sum_op {ι : Type*} (s : Finset ι) {n : ℕ}
    (S : ι → (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2))
    (e : Fin n → lp (fun _ : G ↦ ℂ) 2) (lam : Fin n → ℝ) :
    vecHS (∑ i ∈ s, S i) e lam = ∑ i ∈ s, vecHS (S i) e lam := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [vecHS]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, vecHS_add_op, ih]

private lemma inner_vecHS {n : ℕ}
    (S₁ S₂ : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    {e : Fin n → lp (fun _ : G ↦ ℂ) 2} {lam : Fin n → ℝ}
    (he : Orthonormal ℂ e) (hlam : ∀ a, 0 ≤ lam a) :
    ⟪vecHS S₁ e lam, vecHS S₂ e lam⟫_ℂ =
      ∑ a : Fin n, (lam a : ℂ) * ⟪e a, (S₁.adjoint.comp S₂) (e a)⟫_ℂ := by
  simp only [vecHS, sum_inner, inner_sum, inner_lpTensorVec, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_groupTomitaJ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · have haa : ⟪e a, e a⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.mp he) a a
    rw [haa, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    have hsq : ((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ) = (lam a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam a)]
    calc ((Real.sqrt (lam a) : ℝ) : ℂ) *
          (((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪S₁ (e a), S₂ (e a)⟫_ℂ)
        = (((Real.sqrt (lam a) : ℝ) : ℂ) * ((Real.sqrt (lam a) : ℝ) : ℂ)) *
          ⟪S₁ (e a), S₂ (e a)⟫_ℂ := by ring
      _ = (lam a : ℂ) * ⟪S₁ (e a), S₂ (e a)⟫_ℂ := by rw [hsq]
  · intro b _ hba
    have hab : ⟪e a, e b⟫_ℂ = 0 := by
      simpa [Ne.symm hba] using (orthonormal_iff_ite.mp he) a b
    rw [hab, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma tensorLeftOp_vecHS {n : ℕ}
    (L : lp (fun _ : G × E ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (e : Fin n → lp (fun _ : G ↦ ℂ) 2) (lam : Fin n → ℝ) :
    tensorLeftOp G L (vecHS S e lam) = vecHS (L.comp S) e lam := by
  simp only [vecHS, map_sum, tensorLeftOp_lpTensorVec, map_smul, ContinuousLinearMap.comp_apply]

private lemma groupTomitaJ_eq_inner_groupDelta (ξ : lp (fun _ : G ↦ ℂ) 2) (h : G) :
    groupTomitaJ ξ h = ⟪ξ, groupDelta h⁻¹⟫_ℂ := by
  rw [groupTomitaJ_apply, ← inner_groupDelta_left, RCLike.star_def, inner_conj_symm]

private lemma norm_vecHS_comp_unitary_sub_rightMulOp_le {n : ℕ}
    (S : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    {e : Fin n → lp (fun _ : G ↦ ℂ) 2} {lam : Fin n → ℝ}
    (he : Orthonormal ℂ e) (hlam : ∀ a, 0 ≤ lam a)
    (ω : StrongDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (hω : ∀ T, ω T = ∑ a, (lam a : ℂ) * ⟪e a, T (e a)⟫_ℂ)
    {u : groupVonNeumannAlgebra G} (hu : u.1 ∈ unitary _) :
    ‖vecHS (S.comp u.1) e lam -
        tensorRightOp (G × E) (rightMulOp u) (vecHS S e lam)‖ ≤
      Real.sqrt ‖conjDual u.1 ω - ω‖ * ‖S‖ := by
  obtain ⟨d, f, μ, hf_orth, hμ_sum, hdiff_v⟩ :=
    exists_powers_stormer_diff_decomp e lam he hlam ω hω hu
  have hU_inner : ∀ x y : lp (fun _ : G ↦ ℂ) 2, ⟪u.1 x, u.1 y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, (Unitary.mem_iff.mp hu).1, one_apply_eq_self]
  have hvec_eq :
      vecHS (S.comp u.1) e lam - tensorRightOp (G × E) (rightMulOp u) (vecHS S e lam) =
        ∑ k : Fin d, lpTensorVec ((μ k : ℂ) • S (f k)) (groupTomitaJ ((star u.1) (f k))) := by
    classical
    refine lp.ext (funext fun ⟨p, h⟩ ↦ ?_)
    have hcoeff : ∀ z : lp (fun _ : (G × E) × G ↦ ℂ) 2,
        z (p, h) = ⟪lp.single 2 (p, h) (1 : ℂ), z⟫_ℂ := fun z ↦
      (inner_lp_single_left (p, h) z).symm
    rw [hcoeff, hcoeff, inner_sub_right]
    simp only [vecHS, map_sum, tensorRightOp_lpTensorVec, inner_sum]
    simp_rw [← hcoeff]
    have h1 : ∀ a : Fin n,
        lpTensorVec (((Real.sqrt (lam a) : ℝ) : ℂ) • (S.comp u.1) (e a))
            (groupTomitaJ (e a)) (p, h) =
          S ((((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪u.1 (e a), u.1 (groupDelta h⁻¹)⟫_ℂ) •
            u.1 (e a)) p := fun a ↦ by
      rw [lpTensorVec_apply, lp.coeFn_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        groupTomitaJ_eq_inner_groupDelta, ← hU_inner (e a) (groupDelta h⁻¹), map_smul,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h2 : ∀ a : Fin n,
        lpTensorVec (((Real.sqrt (lam a) : ℝ) : ℂ) • S (e a))
            (rightMulOp u (groupTomitaJ (e a))) (p, h) =
          S ((((Real.sqrt (lam a) : ℝ) : ℂ) * ⟪e a, u.1 (groupDelta h⁻¹)⟫_ℂ) • e a) p := fun a ↦ by
      rw [lpTensorVec_apply, lp.coeFn_smul, Pi.smul_apply, rightMulOp_apply, groupTomitaJ_invol,
        groupTomitaJ_eq_inner_groupDelta, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      ring
    have h3 : ∀ k : Fin d,
        lpTensorVec ((μ k : ℂ) • S (f k)) (groupTomitaJ ((star u.1) (f k))) (p, h) =
          S (((μ k : ℂ) * ⟪f k, u.1 (groupDelta h⁻¹)⟫_ℂ) • f k) p := fun k ↦ by
      rw [lpTensorVec_apply, lp.coeFn_smul, Pi.smul_apply, groupTomitaJ_eq_inner_groupDelta,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, map_smul,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [h1, h2, h3]
    have hcoeffG : ∀ z : lp (fun _ : G × E ↦ ℂ) 2,
        z p = ⟪lp.single 2 p (1 : ℂ), z⟫_ℂ := fun z ↦
      (inner_lp_single_left p z).symm
    simp_rw [hcoeffG, ← inner_sum, ← map_sum]
    rw [← inner_sub_right, ← map_sub, hdiff_v (u.1 (groupDelta h⁻¹))]
  let D : lp (fun _ : (G × E) × G ↦ ℂ) 2 :=
    ∑ k : Fin d, lpTensorVec ((μ k : ℂ) • S (f k)) (groupTomitaJ ((star u.1) (f k)))
  rw [hvec_eq]
  change ‖D‖ ≤ Real.sqrt ‖conjDual u.1 ω - ω‖ * ‖S‖
  have hD_sq : ‖D‖ ^ 2 = ∑ k : Fin d, (μ k) ^ 2 * ‖S (f k)‖ ^ 2 := by
    have hin : ⟪D, D⟫_ℂ = ∑ k : Fin d, (((μ k) ^ 2 * ‖S (f k)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [D, sum_inner, inner_sum, inner_lpTensorVec, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_groupTomitaJ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · have hfk : ⟪(star u.1) (f k), (star u.1) (f k)⟫_ℂ = 1 := by
          have hkk : ⟪f k, f k⟫_ℂ = 1 := by simpa using (orthonormal_iff_ite.mp hf_orth) k k
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
            (Unitary.mem_iff.mp hu).2, one_apply_eq_self, hkk]
        have hSf : ⟪S (f k), S (f k)⟫_ℂ = ((‖S (f k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
        rw [hfk, mul_one, hSf]
        push_cast; ring
      · intro j _ hjk
        have hfkj : ⟪(star u.1) (f k), (star u.1) (f j)⟫_ℂ = 0 := by
          have hkj : ⟪f k, f j⟫_ℂ = 0 := by
            simpa [Ne.symm hjk] using (orthonormal_iff_ite.mp hf_orth) k j
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
            (Unitary.mem_iff.mp hu).2, one_apply_eq_self, hkj]
        rw [hfkj, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hDD : ⟪D, D⟫_ℂ = ((‖D‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hDD] at hin
    have hre := congrArg Complex.re hin
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    simp_rw [Complex.ofReal_re] at hre
    exact hre
  have hbound_sq : ‖D‖ ^ 2 ≤ (Real.sqrt ‖conjDual u.1 ω - ω‖ * ‖S‖) ^ 2 := by
    rw [hD_sq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    calc ∑ k : Fin d, (μ k) ^ 2 * ‖S (f k)‖ ^ 2
        ≤ ∑ k : Fin d, (μ k) ^ 2 * ‖S‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hfn : ‖f k‖ = 1 := hf_orth.1 k
          have h1 : ‖S (f k)‖ ≤ ‖S‖ := by simpa [hfn] using S.le_opNorm (f k)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ k : Fin d, (μ k) ^ 2) * ‖S‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖conjDual u.1 ω - ω‖ * ‖S‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hμ_sum (sq_nonneg _)
  nlinarith [norm_nonneg D, mul_nonneg (Real.sqrt_nonneg ‖conjDual u.1 ω - ω‖) (norm_nonneg S)]

/-- **Hilbert–Schmidt bilinear tensor bound for a $Q$-central state:** for any $Q$-central state
$\Phi$ on $\mathcal{B}(\ell^2(G))$ and any bounded operators
$A, B : \ell^2(G) \to \ell^2(G \times E)$, $x_i \in \mathcal{B}(\ell^2(G))$, and $b_i \in Q$,
$$
  \left\|\sum_{i \in s} \Phi\!\left(A^*(x_i \otimes 1_E) B b_i\right)\right\|
  \le \left\|\sum_{i \in s} (x_i \otimes 1_G)(1_G \otimes R_{b_i})\right\|
      \sqrt{\mathrm{Re}\Phi(A^* A)} \sqrt{\mathrm{Re}\Phi(B^* B)}.
$$ -/
theorem centralState_bilinear_tensor_bound
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G)
    {Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T) (hΦ_one : Φ 1 = 1)
    (hΦ_Q : ∀ a ∈ Q, ∀ T, Φ (a * T) = Φ (T * a))
    {ι : Type*} (s : Finset ι)
    (A B : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (x : ι → (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (b : ι → Q) :
    ‖∑ i ∈ s, Φ (A.adjoint.comp ((tensorLeftOp E (x i)).comp (B.comp (b i).1)))‖ ≤
      ‖∑ i ∈ s, tensorLeftOp G (x i) *
          tensorRightOp G (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
        Real.sqrt (Φ (A.adjoint.comp A)).re * Real.sqrt (Φ (B.adjoint.comp B)).re := by
  let H := lp (fun _ : G ↦ ℂ) 2
  let C : ℝ := ‖∑ i ∈ s, tensorLeftOp G (x i) *
      tensorRightOp G (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖
  let αA : ℝ := (Φ (A.adjoint.comp A)).re
  let αB : ℝ := (Φ (B.adjoint.comp B)).re
  have hAA_pos : 0 ≤ A.adjoint.comp A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · change ⟪A.adjoint (A u), v⟫_ℂ = ⟪u, A.adjoint (A v)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · change (0 : ℂ) ≤ ⟪A.adjoint (A u), u⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact Complex.le_def.mpr ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩
  have hBB_pos : 0 ≤ B.adjoint.comp B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · change ⟪B.adjoint (B u), v⟫_ℂ = ⟪u, B.adjoint (B v)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · change (0 : ℂ) ≤ ⟪B.adjoint (B u), u⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact Complex.le_def.mpr ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩
  have hαA : 0 ≤ αA := by simpa [αA] using (Complex.le_def.mp (hΦ_pos _ hAA_pos)).1
  have hαB : 0 ≤ αB := by simpa [αB] using (Complex.le_def.mp (hΦ_pos _ hBB_pos)).1
  choose c u hu_unit _ hb_eq using fun i : ι ↦ exists_decomp_four_unitaries (b i)
  let K : ℝ := ∑ i ∈ s, ‖x i‖ * (∑ j : Fin 4, ‖c i j‖) * ‖B‖
  have hK_nonneg : 0 ≤ K :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (norm_nonneg _)
  let Tsum : H →L[ℂ] H :=
    ∑ i ∈ s, A.adjoint.comp ((tensorLeftOp E (x i)).comp (B.comp (b i).1))
  have hLHS_eq :
      ∑ i ∈ s, Φ (A.adjoint.comp ((tensorLeftOp E (x i)).comp (B.comp (b i).1))) = Φ Tsum :=
    (map_sum Φ _ s).symm
  have hstep : ∀ δ > 0,
      ‖Φ Tsum‖ ≤ δ + C * Real.sqrt (αA + δ) * Real.sqrt (αB + δ) +
        Real.sqrt (αA + δ) * K * Real.sqrt δ := fun δ hδ ↦ by
    let es := s.equivFin
    let ePair : Fin s.card × Fin 4 ≃ Fin (s.card * 4) := finProdFinEquiv
    let U : Fin (s.card * 4) → (H →L[ℂ] H) :=
      fun idx ↦ (u (es.symm (ePair.symm idx).1).1 (ePair.symm idx).2).1
    have hU_unit : ∀ idx, U idx ∈ unitary (H →L[ℂ] H) := fun idx ↦
      hu_unit (es.symm (ePair.symm idx).1).1 (ePair.symm idx).2
    have hΦ_U : ∀ idx T, Φ (U idx * T) = Φ (T * U idx) := fun idx T ↦
      hΦ_Q _ (u (es.symm (ePair.symm idx).1).1 (ePair.symm idx).2).2 T
    let Xop : Fin 3 → (H →L[ℂ] H) := ![A.adjoint.comp A, B.adjoint.comp B, Tsum]
    obtain ⟨m, ξ, _, hξ_X, hξ_U⟩ :=
      exists_finRankState_approx_of_centralState hΦ_pos hΦ_one Xop U hU_unit hΦ_U hδ
    obtain ⟨n, e, lam, he, hlam, hrepr⟩ := exists_orthonormal_repr_finRankState ξ
    let vA := vecHS A e lam
    let vB := vecHS B e lam
    have hvA_sq : ‖vA‖ ^ 2 = ((finRankState ξ).1 (A.adjoint.comp A)).re := by
      have hin := inner_vecHS A A he hlam
      have hvA_c : ⟪vA, vA⟫_ℂ = ((‖vA‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      rw [← hrepr (A.adjoint.comp A)] at hin
      change ⟪vA, vA⟫_ℂ = _ at hin
      rw [hvA_c] at hin
      have hre := congrArg Complex.re hin
      rw [Complex.ofReal_re] at hre
      exact hre
    have hvB_sq : ‖vB‖ ^ 2 = ((finRankState ξ).1 (B.adjoint.comp B)).re := by
      have hin := inner_vecHS B B he hlam
      have hvB_c : ⟪vB, vB⟫_ℂ = ((‖vB‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
      rw [← hrepr (B.adjoint.comp B)] at hin
      change ⟪vB, vB⟫_ℂ = _ at hin
      rw [hvB_c] at hin
      have hre := congrArg Complex.re hin
      rw [Complex.ofReal_re] at hre
      exact hre
    have hvA_le : ‖vA‖ ≤ Real.sqrt (αA + δ) := by
      have hX0 : ‖(finRankState ξ).1 (A.adjoint.comp A) - Φ (A.adjoint.comp A)‖ < δ := hξ_X 0
      have hre : ((finRankState ξ).1 (A.adjoint.comp A)).re ≤ αA + δ := by
        have := (Complex.re_le_norm _).trans hX0.le
        rw [Complex.sub_re] at this; linarith
      rw [← Real.sqrt_sq (norm_nonneg vA), hvA_sq]
      exact Real.sqrt_le_sqrt hre
    have hvB_le : ‖vB‖ ≤ Real.sqrt (αB + δ) := by
      have hX1 : ‖(finRankState ξ).1 (B.adjoint.comp B) - Φ (B.adjoint.comp B)‖ < δ := hξ_X 1
      have hre : ((finRankState ξ).1 (B.adjoint.comp B)).re ≤ αB + δ := by
        have := (Complex.re_le_norm _).trans hX1.le
        rw [Complex.sub_re] at this; linarith
      rw [← Real.sqrt_sq (norm_nonneg vB), hvB_sq]
      exact Real.sqrt_le_sqrt hre
    have hTsum_inner : (finRankState ξ).1 Tsum =
        ⟪vA, ∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i))
          (vecHS (B.comp (b i).1) e lam)⟫_ℂ := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr, ← inner_vecHS A ((tensorLeftOp E (x i)).comp (B.comp (b i).1)) he hlam,
        tensorLeftOp_vecHS]
    let mainVec : lp (fun _ : (G × E) × G ↦ ℂ) 2 :=
      (∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i)) *
        tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)) vB
    let errVec : lp (fun _ : (G × E) × G ↦ ℂ) 2 :=
      ∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i))
        (vecHS (B.comp (b i).1) e lam -
          tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩) vB)
    have hsplit_vec :
        ∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i)) (vecHS (B.comp (b i).1) e lam) =
          mainVec + errVec := by
      simp only [mainVec, errVec, sum_apply, mul_apply_eq_comp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub, add_sub_cancel]
    have hmain_bound : ‖⟪vA, mainVec⟫_ℂ‖ ≤ C * Real.sqrt (αA + δ) * Real.sqrt (αB + δ) := by
      have hOp_norm :
          ‖∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i)) *
              tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ ≤ C :=
        norm_sum_tensorLeft_tensorRight_triple_le s x
          (fun i ↦ rightMulOp ⟨(b i).1, hQM (b i).2⟩)
      calc ‖⟪vA, mainVec⟫_ℂ‖ ≤ ‖vA‖ * ‖mainVec‖ := norm_inner_le_norm _ _
        _ ≤ ‖vA‖ * (C * ‖vB‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg vA)
            exact ((∑ i ∈ s, tensorLeftOp G (tensorLeftOp E (x i)) *
              tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)).le_opNorm vB).trans
              (mul_le_mul_of_nonneg_right hOp_norm (norm_nonneg vB))
        _ = C * ‖vA‖ * ‖vB‖ := by ring
        _ ≤ C * Real.sqrt (αA + δ) * Real.sqrt (αB + δ) := by
            have hC0 : 0 ≤ C := norm_nonneg _
            exact mul_le_mul (mul_le_mul_of_nonneg_left hvA_le hC0) hvB_le (norm_nonneg vB)
              (mul_nonneg hC0 (Real.sqrt_nonneg _))
    have herr_bound : ‖errVec‖ ≤ K * Real.sqrt δ := by
      have hterm : ∀ i ∈ s,
          ‖tensorLeftOp G (tensorLeftOp E (x i))
            (vecHS (B.comp (b i).1) e lam -
              tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩) vB)‖ ≤
          ‖x i‖ * (∑ j : Fin 4, ‖c i j‖) * ‖B‖ * Real.sqrt δ := fun i hi ↦ by
        have hdecomp_diff :
            vecHS (B.comp (b i).1) e lam -
              tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩) vB =
              ∑ j : Fin 4, c i j •
                (vecHS (B.comp (u i j).1) e lam -
                  tensorRightOp (G × E) (rightMulOp ⟨(u i j).1, hQM (u i j).2⟩) vB) := by
          have hb_sum : (⟨(b i).1, hQM (b i).2⟩ : groupVonNeumannAlgebra G) =
              ∑ j : Fin 4, c i j • (⟨(u i j).1, hQM (u i j).2⟩ : groupVonNeumannAlgebra G) := by
            apply Subtype.ext
            rw [hb_eq i]
            simp only [Fin.sum_univ_four]
            rfl
          have hB_sum : B.comp (b i).1 = ∑ j : Fin 4, c i j • B.comp (u i j).1 := by
            ext1 w
            simp only [ContinuousLinearMap.comp_apply, hb_eq i, sum_apply, smul_apply,
              map_sum, map_smul]
          rw [hB_sum, vecHS_sum_op, hb_sum, rightMulOp_sum]
          simp_rw [rightMulOp_smul, vecHS_smul_op, smul_sub, Finset.sum_sub_distrib]
          congr 1
        have hdiff_norm :
            ‖vecHS (B.comp (b i).1) e lam -
              tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩) vB‖ ≤
            (∑ j : Fin 4, ‖c i j‖) * (Real.sqrt δ * ‖B‖) := by
          rw [hdecomp_diff]
          calc ‖∑ j : Fin 4, c i j • (vecHS (B.comp (u i j).1) e lam -
                  tensorRightOp (G × E) (rightMulOp ⟨(u i j).1, hQM (u i j).2⟩) vB)‖
              ≤ ∑ j : Fin 4, ‖c i j • (vecHS (B.comp (u i j).1) e lam -
                  tensorRightOp (G × E) (rightMulOp ⟨(u i j).1, hQM (u i j).2⟩) vB)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ j : Fin 4, ‖c i j‖ * (Real.sqrt δ * ‖B‖) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_smul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                let idx : Fin (s.card * 4) := ePair (es ⟨i, hi⟩, j)
                have hU_idx : U idx = (u i j).1 := by
                  dsimp [U, idx]
                  rw [ePair.symm_apply_apply]
                  simp [es]
                have hconj_lt :
                    ‖conjDual (u i j).1 (finRankState ξ).1 - (finRankState ξ).1‖ < δ := by
                  have h1 := hξ_U idx
                  rw [hU_idx] at h1
                  exact h1
                have hps := norm_vecHS_comp_unitary_sub_rightMulOp_le B he hlam
                  (finRankState ξ).1 hrepr (u := ⟨(u i j).1, hQM (u i j).2⟩) (hu_unit i j)
                exact hps.trans (mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_sqrt hconj_lt.le) (norm_nonneg B))
            _ = (∑ j : Fin 4, ‖c i j‖) * (Real.sqrt δ * ‖B‖) := (Finset.sum_mul _ _ _).symm
        have htx : ‖tensorLeftOp G (tensorLeftOp E (x i))‖ ≤ ‖x i‖ :=
          (norm_tensorLeftOp_le G _).trans (norm_tensorLeftOp_le E (x i))
        calc ‖tensorLeftOp G (tensorLeftOp E (x i)) _‖
            ≤ ‖tensorLeftOp G (tensorLeftOp E (x i))‖ *
              ‖vecHS (B.comp (b i).1) e lam -
                tensorRightOp (G × E) (rightMulOp ⟨(b i).1, hQM (b i).2⟩) vB‖ :=
              (tensorLeftOp G (tensorLeftOp E (x i))).le_opNorm _
          _ ≤ ‖x i‖ * ((∑ j : Fin 4, ‖c i j‖) * (Real.sqrt δ * ‖B‖)) :=
              mul_le_mul htx hdiff_norm (norm_nonneg _) (norm_nonneg _)
          _ = ‖x i‖ * (∑ j : Fin 4, ‖c i j‖) * ‖B‖ * Real.sqrt δ := by ring
      calc ‖errVec‖ ≤ ∑ i ∈ s, ‖tensorLeftOp G (tensorLeftOp E (x i)) _‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ s, ‖x i‖ * (∑ j : Fin 4, ‖c i j‖) * ‖B‖ * Real.sqrt δ :=
            Finset.sum_le_sum hterm
        _ = K * Real.sqrt δ := (Finset.sum_mul _ _ _).symm
    have hX2 : ‖(finRankState ξ).1 Tsum - Φ Tsum‖ < δ := hξ_X 2
    have htri : ‖Φ Tsum‖ ≤ ‖(finRankState ξ).1 Tsum - Φ Tsum‖ + ‖(finRankState ξ).1 Tsum‖ := by
      have := norm_add_le (Φ Tsum - (finRankState ξ).1 Tsum) ((finRankState ξ).1 Tsum)
      rw [norm_sub_rev] at this
      simpa using this
    have hinner_tri : ‖(finRankState ξ).1 Tsum‖ ≤
        ‖⟪vA, mainVec⟫_ℂ‖ + ‖⟪vA, errVec⟫_ℂ‖ := by
      rw [hTsum_inner, hsplit_vec, inner_add_right]
      exact norm_add_le _ _
    have herr_in : ‖⟪vA, errVec⟫_ℂ‖ ≤ Real.sqrt (αA + δ) * K * Real.sqrt δ := by
      calc ‖⟪vA, errVec⟫_ℂ‖ ≤ ‖vA‖ * ‖errVec‖ := norm_inner_le_norm _ _
        _ ≤ Real.sqrt (αA + δ) * (K * Real.sqrt δ) :=
            mul_le_mul hvA_le herr_bound (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (αA + δ) * K * Real.sqrt δ := by ring
    linarith
  rw [hLHS_eq]
  change ‖Φ Tsum‖ ≤ C * Real.sqrt αA * Real.sqrt αB
  let g : ℝ → ℝ := fun δ ↦
    δ + C * Real.sqrt (αA + δ) * Real.sqrt (αB + δ) + Real.sqrt (αA + δ) * K * Real.sqrt δ
  have hg_cont : Continuous g := by
    fun_prop
  have hgtend : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle0 : ‖Φ Tsum‖ ≤ g 0 :=
    ge_of_tendsto hgtend (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hstep δ hδ)
  simpa [g] using hle0

/-- **Hilbert–Schmidt bilinear tensor bound for an injective subalgebra $Q \le L(G)$:** when
$Q \le L(G)$ is injective and $A^*(x_i \otimes 1_E) B b_i, A^* A, B^* B \in L(G)$, the canonical
trace satisfies the Ozawa–Popa bilinear tensor norm bound. -/
theorem injective_bilinear_tensor_bound
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQinj : Q.IsInjective)
    {ι : Type*} (s : Finset ι)
    (A B : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G × E ↦ ℂ) 2)
    (x : ι → (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2))
    (b : ι → Q)
    (hAB_mem : ∀ i ∈ s,
      A.adjoint.comp ((tensorLeftOp E (x i)).comp (B.comp (b i).1)) ∈ groupVonNeumannAlgebra G)
    (hA_mem : A.adjoint.comp A ∈ groupVonNeumannAlgebra G)
    (hB_mem : B.adjoint.comp B ∈ groupVonNeumannAlgebra G) :
    ‖∑ i ∈ s.attach, groupTrace G
        ⟨A.adjoint.comp ((tensorLeftOp E (x i.1)).comp (B.comp (b i.1).1)),
          hAB_mem i.1 i.2⟩‖ ≤
      ‖∑ i ∈ s, tensorLeftOp G (x i) *
          tensorRightOp G (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
        Real.sqrt (groupTrace G ⟨A.adjoint.comp A, hA_mem⟩).re *
        Real.sqrt (groupTrace G ⟨B.adjoint.comp B, hB_mem⟩).re := by
  obtain ⟨Φ, hΦ_pos, hΦ_one, hΦ_Q, hΦ_tr⟩ := exists_centralState_of_isInjective hQM hQinj
  have hbound := centralState_bilinear_tensor_bound hQM hΦ_pos hΦ_one hΦ_Q s A B x b
  have hsum :
      ∑ i ∈ s, Φ (A.adjoint.comp ((tensorLeftOp E (x i)).comp (B.comp (b i).1))) =
        ∑ i ∈ s.attach, groupTrace G
          ⟨A.adjoint.comp ((tensorLeftOp E (x i.1)).comp (B.comp (b i.1).1)),
            hAB_mem i.1 i.2⟩ := by
    rw [← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hΦ_tr ⟨A.adjoint.comp ((tensorLeftOp E (x i.1)).comp (B.comp (b i.1).1)),
      hAB_mem i.1 i.2⟩
  rw [hsum, hΦ_tr ⟨A.adjoint.comp A, hA_mem⟩, hΦ_tr ⟨B.adjoint.comp B, hB_mem⟩] at hbound
  exact hbound

end HilbertSchmidtBilinear

end VonNeumannAlgebra
