module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyShift
public import PaperLib.Probability.Ergodic.KingmanSubadditive
public import Mathlib.Dynamics.BirkhoffSum.Average
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Subadditive Symplectic Cocycles and Backward Projective Limit on the Natural Extension

This module establishes the subadditive ergodic cocycles and backward Oseledets direction on the
natural extension `(RvNatExt π γ₀, rvNatExtShift, rvNatExtMeasure)` for every fundamental
representation `wedgeFund g k hkg` (`1 ≤ k ≤ g`):

1. **Universal log-norm bounds and subadditive cocycles (`CocycleSubadditivity`)**:
   - Universal bounds `|log ‖Λ^k(A) ∘L P.1‖| ≤ k * log ‖euclidOp g A‖` and
     `|log ‖Λ^k(A) ∘L (id - P.1)‖| ≤ k * log ‖euclidOp g A‖` for any rank-one
     projection `P : Proj1 (wedgeFund g k hkg)`.
   - `IsSubadditiveCocycle` and `BddBelow` for `F_n(y) = log ‖A_k^{(n)}(y)‖` and
     `U_n(y) = log ‖A_k^{(n)}(y) ∘L (id - P^*(y))‖` over `(rvInducedMap, rvInvMeasure)`.
2. **Backward projective martingale limit (`BackProjLimit`)**:
   - The natural filtration `rvNatExtFiltration` and Markov transition identity `rvNatExt_markov`
     via `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure` and Doob–Dynkin
     factorization (`Measurable.exists_eq_measurable_comp`).
   - Extraction of the measurable backward projective limit `P_back : RvNatExt π γ₀ → Proj1 E`
     (`exists_rvBackProjLimit`) satisfying forward-shift equivariance, a.e. transversality to
     `P_fwd (x 0).1`, telescoping Birkhoff sums, and the Furstenberg expectation identity
     `∫ log ‖M_{η(x 0)} ∘L P_back(x)‖ dν̂ = Λ_k`. -/

@[expose] public section

universe u

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. Universal Log-Norm Bounds and Subadditive Cocycles -/

section CocycleSubadditivity

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

private lemma one_le_norm_euclidOp_of_isSympMat {g : ℕ} (hg : 1 ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    1 ≤ ‖(euclidOp g A).toContinuousLinearMap‖ := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  exact one_le_singularValues_of_lt_half hA (i := ⟨0, by omega⟩) (by dsimp; omega)

private lemma measurable_of_countable_range {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {ι : Type*} [Countable ι]
    {idx : α → ι} (hidx : ∀ i, MeasurableSet (idx ⁻¹' {i}))
    {P : α → β} (hP : Measurable P)
    {F : ι → β → γ} (hF : ∀ i, Measurable (F i)) :
    Measurable fun x ↦ F (idx x) (P x) := by
  intro S hS
  have hpre : (fun x ↦ F (idx x) (P x)) ⁻¹' S =
      ⋃ i : ι, idx ⁻¹' {i} ∩ P ⁻¹' (F i ⁻¹' S) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨idx x, rfl, hx⟩, fun ⟨i, hi, hx⟩ ↦ hi ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx i).inter (hP (hF i hS))

private lemma measurable_log_norm_const_comp_proj1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : E →L[ℝ] E) :
    Measurable fun Q : Proj1 E ↦ Real.log ‖M ∘L Q.1‖ := by
  have hc : Continuous fun Q : Proj1 E ↦ ‖M ∘L Q.1‖ :=
    ((compL ℝ E E E M).continuous.comp continuous_subtype_val).norm
  exact Real.measurable_log.comp hc.measurable

private lemma measurable_log_norm_const_comp_sub_proj1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : E →L[ℝ] E) :
    Measurable fun Q : Proj1 E ↦ Real.log ‖M ∘L (ContinuousLinearMap.id ℝ E - Q.1)‖ := by
  have hc : Continuous fun Q : Proj1 E ↦ ‖M ∘L (ContinuousLinearMap.id ℝ E - Q.1)‖ :=
    ((compL ℝ E E E M).continuous.comp (continuous_const.sub continuous_subtype_val)).norm
  exact Real.measurable_log.comp hc.measurable

private lemma clm_comp_sub_proj1_factor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B M : E →L[ℝ] E) (P Q : Proj1 E)
    (hsub : M ∘L (ContinuousLinearMap.id ℝ E - P.1) =
      (ContinuousLinearMap.id ℝ E - Q.1) ∘L (M ∘L (ContinuousLinearMap.id ℝ E - P.1))) :
    (B ∘L M) ∘L (ContinuousLinearMap.id ℝ E - P.1) =
      (B ∘L (ContinuousLinearMap.id ℝ E - Q.1)) ∘L
        (M ∘L (ContinuousLinearMap.id ℝ E - P.1)) :=
  calc (B ∘L M) ∘L (ContinuousLinearMap.id ℝ E - P.1)
      = B ∘L (M ∘L (ContinuousLinearMap.id ℝ E - P.1)) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = B ∘L ((ContinuousLinearMap.id ℝ E - Q.1) ∘L
          (M ∘L (ContinuousLinearMap.id ℝ E - P.1))) := congrArg (fun X ↦ B ∘L X) hsub
    _ = (B ∘L (ContinuousLinearMap.id ℝ E - Q.1)) ∘L
          (M ∘L (ContinuousLinearMap.id ℝ E - P.1)) :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- Universal log-norm bound `|log ‖Λ^k(A) ∘ P‖| ≤ k * log ‖A‖` for symplectic `A` and
any rank-one orthogonal projection `P` on `wedgeFund g k hkg`. -/
lemma abs_log_norm_comp_proj1_le {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A)
    (P : Proj1 (wedgeFund g k hkg)) :
    |Real.log ‖wedgeFundCLM hkg A hA ∘L P.1‖| ≤
      (k : ℝ) * Real.log ‖(euclidOp g A).toContinuousLinearMap‖ := by
  set M := wedgeFundCLM hkg A hA
  set Minv := wedgeFundCLM hkg (sympMatInv A) (isSympMat_sympMatInv hA)
  set a := ‖(euclidOp g A).toContinuousLinearMap‖
  have ha_ge1 : 1 ≤ a := one_le_norm_euclidOp_of_isSympMat (le_trans hk1 hkg) hA
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha_ge1
  rcases P.2 with ⟨u, hu, hP⟩
  have hnorm_eq : ‖M ∘L P.1‖ = ‖M u‖ := norm_comp_proj1_of_unit M hu hP
  have hpos : 0 < ‖M ∘L P.1‖ := norm_comp_proj1_pos (wedgeFundCLM_injective hkg hA) P
  have hup : ‖M ∘L P.1‖ ≤ a ^ k := by
    rw [hnorm_eq]
    calc ‖M u‖ ≤ ‖M‖ * ‖u‖ := M.le_opNorm u
      _ = ‖M‖ := by rw [hu, mul_one]
      _ ≤ a ^ k := norm_wedgeFundCLM_le_pow hk1 hkg hA
  have hMinv_M : Minv ∘L M = ContinuousLinearMap.id ℝ (wedgeFund g k hkg) := by
    change wedgeFundCLM hkg (sympMatInv A) (isSympMat_sympMatInv hA) *
        wedgeFundCLM hkg A hA = 1
    rw [← wedgeFundCLM_mul]
    have hmul : sympMatInv A * A = 1 := sympMatInv_mul hA
    simp_rw [hmul]
    exact wedgeFundCLM_one hkg
  have hlow : (a ^ k)⁻¹ ≤ ‖M ∘L P.1‖ := by
    have h1 : (1 : ℝ) ≤ a ^ k * ‖M ∘L P.1‖ := by
      rw [hnorm_eq]
      calc (1 : ℝ) = ‖u‖ := hu.symm
        _ = ‖(Minv ∘L M) u‖ := by rw [hMinv_M]; rfl
        _ = ‖Minv (M u)‖ := rfl
        _ ≤ ‖Minv‖ * ‖M u‖ := Minv.le_opNorm (M u)
        _ ≤ a ^ k * ‖M u‖ :=
            mul_le_mul_of_nonneg_right (norm_wedgeFundCLM_sympMatInv_le_pow hk1 hkg hA)
              (norm_nonneg _)
    rwa [inv_le_iff_one_le_mul₀' (pow_pos ha_pos k)]
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log (inv_pos.mpr (pow_pos ha_pos k)) hlow
    rwa [Real.log_inv, Real.log_pow] at hlog
  · have hlog := Real.log_le_log hpos hup
    rwa [Real.log_pow] at hlog

/-- Universal bound `|log ‖Λ^k(A) ∘ (id - P)‖| ≤ k * log ‖A‖` for symplectic `A` and
any rank-one orthogonal projection `P` on `wedgeFund g k hkg`. -/
lemma abs_log_norm_comp_sub_proj1_le {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A)
    (P : Proj1 (wedgeFund g k hkg)) :
    |Real.log ‖wedgeFundCLM hkg A hA ∘L
        (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - P.1)‖| ≤
      (k : ℝ) * Real.log ‖(euclidOp g A).toContinuousLinearMap‖ := by
  let M := wedgeFundCLM hkg A hA
  let Minv := wedgeFundCLM hkg (sympMatInv A) (isSympMat_sympMatInv hA)
  let Q : wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg :=
    ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - P.1
  let a := ‖(euclidOp g A).toContinuousLinearMap‖
  have ha_ge1 : 1 ≤ a := one_le_norm_euclidOp_of_isSympMat (le_trans hk1 hkg) hA
  have ha_pos : 0 < a := lt_of_lt_of_le one_pos ha_ge1
  have hQ_le1 : ‖Q‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun x ↦ ?_
    rw [one_mul]
    have horth : ⟪P.1 x, Q x⟫_ℝ = 0 := by
      have hQx : Q x = x - P.1 x := rfl
      calc ⟪P.1 x, Q x⟫_ℝ = ⟪x, P.1.adjoint (Q x)⟫_ℝ := (adjoint_inner_right _ _ _).symm
        _ = ⟪x, P.1 (x - P.1 x)⟫_ℝ := by rw [proj1_adjoint_eq, hQx]
        _ = ⟪x, 0⟫_ℝ := by
            congr 1; rw [map_sub]
            change P.1 x - (P.1 ∘L P.1) x = 0
            rw [proj1_idem, sub_self]
        _ = 0 := inner_zero_right _
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    have hsum : P.1 x + Q x = x := by change P.1 x + (x - P.1 x) = x; abel
    rw [hsum] at hpyth
    have hsq : ‖Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg (P.1 x)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hpos : 0 < ‖M ∘L Q‖ :=
    norm_comp_sub_proj1_pos (two_le_finrank_wedgeFund hk1 hkg) (wedgeFundCLM_injective hkg hA) P
  have hup : ‖M ∘L Q‖ ≤ a ^ k := by
    calc ‖M ∘L Q‖ ≤ ‖M‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le M Q
      _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hQ_le1 (norm_nonneg _)
      _ = ‖M‖ := mul_one _
      _ ≤ a ^ k := norm_wedgeFundCLM_le_pow hk1 hkg hA
  rcases P.2 with ⟨u, hu, hP⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hsp : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu0
  have horth_pos : 0 < Module.finrank ℝ (Submodule.span ℝ {u})ᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
    have hdim := two_le_finrank_wedgeFund hk1 hkg
    omega
  have hne_bot : (Submodule.span ℝ {u})ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot ℝ (wedgeFund g k hkg)] at horth_pos; exact lt_irrefl 0 horth_pos
  obtain ⟨v₀, hv₀_orth, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let v : wedgeFund g k hkg := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hv_orth : ⟪u, v⟫_ℝ = 0 := by
    rw [inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv₀_orth, mul_zero]
  have hPv : P.1 v = 0 := by rw [hP, rankOne_apply, hv_orth, zero_smul]
  have hQv : Q v = v := by change v - P.1 v = v; rw [hPv, sub_zero]
  have hMinv_M : Minv ∘L M = ContinuousLinearMap.id ℝ (wedgeFund g k hkg) := by
    change wedgeFundCLM hkg (sympMatInv A) (isSympMat_sympMatInv hA) *
        wedgeFundCLM hkg A hA = 1
    rw [← wedgeFundCLM_mul]
    have hmul : sympMatInv A * A = 1 := sympMatInv_mul hA
    simp_rw [hmul]
    exact wedgeFundCLM_one hkg
  have hlow : (a ^ k)⁻¹ ≤ ‖M ∘L Q‖ := by
    have h1 : (1 : ℝ) ≤ a ^ k * ‖M ∘L Q‖ := by
      calc (1 : ℝ) = ‖v‖ := hv_norm.symm
        _ = ‖(Minv ∘L M) v‖ := by rw [hMinv_M]; rfl
        _ = ‖Minv (M v)‖ := rfl
        _ ≤ ‖Minv‖ * ‖M v‖ := Minv.le_opNorm (M v)
        _ = ‖Minv‖ * ‖(M ∘L Q) v‖ := by rw [ContinuousLinearMap.comp_apply, hQv]
        _ ≤ ‖Minv‖ * (‖M ∘L Q‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((M ∘L Q).le_opNorm v) (norm_nonneg _)
        _ = ‖Minv‖ * ‖M ∘L Q‖ := by rw [hv_norm, mul_one]
        _ ≤ a ^ k * ‖M ∘L Q‖ :=
            mul_le_mul_of_nonneg_right (norm_wedgeFundCLM_sympMatInv_le_pow hk1 hkg hA)
              (norm_nonneg _)
    rwa [inv_le_iff_one_le_mul₀' (pow_pos ha_pos k)]
  change |Real.log ‖M ∘L Q‖| ≤ (k : ℝ) * Real.log a
  rw [abs_le]
  constructor
  · have hlog := Real.log_le_log (inv_pos.mpr (pow_pos ha_pos k)) hlow
    rwa [Real.log_inv, Real.log_pow] at hlog
  · have hlog := Real.log_le_log hpos hup
    rwa [Real.log_pow] at hlog

private lemma exists_factor_rvInducedWedgeOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) :
    ∃ F : (Fin n → FirstReturnWord π γ₀) →
        (wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg),
      ∀ y : 𝒜 → ℝ, rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y =
        F fun j : Fin n ↦ rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ (wedgeFund g k hkg), fun y ↦ ?_⟩
    exact rvInducedWedgeOp_zero hπ hm hkg e he hγ₀_loop hunb y
  | succ n ih =>
    rcases ih with ⟨F, hF⟩
    refine ⟨fun w ↦ rvWordWedgeOp hπ hm hkg e he (w (Fin.last n)) ∘L
        F (fun j : Fin n ↦ w j.castSucc), fun y ↦ ?_⟩
    rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb n 1 y, rvInducedWedgeOp_one, hF y]
    rfl

private lemma measurableSet_preimage_rvWordTuple {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hunb : IsUnbordered γ₀) (n : ℕ) (w : Fin n → FirstReturnWord π γ₀) :
    MeasurableSet ((fun y (j : Fin n) ↦
        rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y)) ⁻¹' {w}) := by
  have heq : (fun y (j : Fin n) ↦
        rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y)) ⁻¹' {w} =
      ⋂ j : Fin n,
        ((rvInducedMap π γ₀)^[j.1]) ⁻¹' (rvInducedWord π γ₀ ⁻¹' {(w j).1}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    exact ⟨fun h j ↦ congrArg Subtype.val (congrFun h j),
      fun h ↦ funext fun j ↦ Subtype.ext (h j)⟩
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    ((measurable_rvInducedMap hπ hm hunb.1).iterate j.1)
      (measurableSet_preimage_rvInducedWord hπ hm hunb.1 {(w j).1})

/-- Measurability of the `n`-step induced wedge cocycle operator `y ↦ A_k^{(n)}(y)`. -/
lemma measurable_rvInducedWedgeOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) :
    Measurable (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n) := by
  obtain ⟨F, hF⟩ := exists_factor_rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n
  have heq : rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n =
      fun y ↦ F (fun j : Fin n ↦
        rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y)) :=
    funext hF
  rw [heq]
  exact measurable_of_countable_range
    (measurableSet_preimage_rvWordTuple hπ hm hγ₀_loop hunb n)
    measurable_id (fun _ ↦ measurable_const)

/-- Submultiplicativity bound for `log ‖euclidOp g (rvInducedMatSp ... n y)‖`. -/
lemma log_norm_rvInducedMatSp_le_birkhoffSum {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ} (hg : 1 ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (n : ℕ) (y : 𝒜 → ℝ) :
    Real.log
        ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ ≤
      birkhoffSum (rvInducedMap π γ₀)
        (fun z ↦ Real.log ‖(euclidOp g
          (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖) n y := by
  induction n with
  | zero =>
    rw [birkhoffSum_zero_apply, rvInducedMatSp_zero]
    have h1 : (euclidOp g (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 * g))) := by
      ext x i; change ((1 : Matrix _ _ ℝ) *ᵥ x.ofLp) i = x.ofLp i; simp
    have _ : Nontrivial (EuclideanSpace ℝ (Fin (2 * g))) := by
      refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * g)) ↦ v.ofLp ⟨0, by omega⟩) h
      simp at h0
    rw [h1, ContinuousLinearMap.norm_id, Real.log_one]
  | succ n ih =>
    rw [birkhoffSum_succ_apply]
    have hadd := rvInducedMatSp_add hπ hm e hγ₀_loop hunb n 1 y
    have hcomp :
        (euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb (n + 1) y)).toContinuousLinearMap =
          (euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1
            ((rvInducedMap π γ₀)^[n] y))).toContinuousLinearMap ∘L
          (euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap := by
      ext x i
      change (rvInducedMatSp hπ hm e hγ₀_loop hunb (n + 1) y *ᵥ x.ofLp) i =
        (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 ((rvInducedMap π γ₀)^[n] y) *ᵥ
          (rvInducedMatSp hπ hm e hγ₀_loop hunb n y *ᵥ x.ofLp)) i
      rw [hadd, Matrix.mulVec_mulVec]
    have hge : ∀ m z, 1 ≤
        ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb m z)).toContinuousLinearMap‖ :=
      fun m z ↦ one_le_norm_euclidOp_of_isSympMat hg
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb m z)
    have hpos_next := lt_of_lt_of_le one_pos (hge (n + 1) y)
    have hpos_1 := lt_of_lt_of_le one_pos (hge 1 ((rvInducedMap π γ₀)^[n] y))
    have hpos_n := lt_of_lt_of_le one_pos (hge n y)
    have hle :
        Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb (n + 1) y)).toContinuousLinearMap‖ ≤
          Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1
            ((rvInducedMap π γ₀)^[n] y))).toContinuousLinearMap‖ +
          Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ := by
      rw [← Real.log_mul hpos_1.ne' hpos_n.ne']
      refine Real.log_le_log hpos_next ?_
      rw [hcomp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    linarith

private lemma integrable_birkhoffSum_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffSum T f n) μ := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact integrable_zero X ℝ μ
  | succ n ih =>
    rw [birkhoffSum_succ]
    exact ih.add ((hT.iterate n).integrable_comp_of_integrable hf)

/-- `F_n(y) = log ‖A_k^{(n)}(y)‖` is an integrable subadditive cocycle over
`(rvInducedMap, rvInvMeasure)`. -/
theorem isSubadditiveCocycle_log_norm_rvInducedWedgeOp {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    IsSubadditiveCocycle (rvInducedMap π γ₀)
      (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
      (rvInvMeasure π γ₀) := by
  have hg : 1 ≤ g := le_trans hk1 hkg
  have hmp := measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  have hint1 :=
    integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb
  refine ⟨fun n _ ↦ ?_, fun m n _ _ ↦ Eventually.of_forall fun y ↦ ?_⟩
  · have hmeas : Measurable
        (fun y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) :=
      Real.measurable_log.comp
        ((measurable_rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n).norm)
    have hdom : Integrable
        (fun y ↦ (k : ℝ) * birkhoffSum (rvInducedMap π γ₀)
          (fun z ↦ Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖) n y)
        (rvInvMeasure π γ₀) :=
      (integrable_birkhoffSum_of_integrable hmp hint1 n).const_mul (k : ℝ)
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hge1 : 1 ≤ ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖ :=
      one_le_norm_wedgeFundCLM hk1 hkg (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)
    have hpos := lt_of_lt_of_le one_pos hge1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
    have hpow := norm_wedgeFundCLM_le_pow hk1 hkg
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)
    calc Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖
        ≤ Real.log (‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ ^ k) :=
          Real.log_le_log hpos hpow
      _ = (k : ℝ) * Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ :=
          Real.log_pow _ _
      _ ≤ (k : ℝ) * birkhoffSum (rvInducedMap π γ₀)
            (fun z ↦ Real.log ‖(euclidOp g
              (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖) n y :=
          mul_le_mul_of_nonneg_left
            (log_norm_rvInducedMatSp_le_birkhoffSum hπ hm hg e he hγ₀_loop hunb n y)
            (Nat.cast_nonneg k)
  · dsimp only
    have hpos_mn : 0 < ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (m + n) y‖ :=
      lt_of_lt_of_le one_pos (one_le_norm_wedgeFundCLM hk1 hkg
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb (m + n) y))
    have hpos_m : 0 < ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb m y‖ :=
      lt_of_lt_of_le one_pos (one_le_norm_wedgeFundCLM hk1 hkg
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb m y))
    have hpos_n : 0 <
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n ((rvInducedMap π γ₀)^[m] y)‖ :=
      lt_of_lt_of_le one_pos (one_le_norm_wedgeFundCLM hk1 hkg
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n _))
    rw [← Real.log_mul hpos_m.ne' hpos_n.ne']
    refine Real.log_le_log hpos_mn ?_
    rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb m n y]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)

/-- Normalized expectations of `log ‖A_k^{(n)}(y)‖` are bounded below by `0`. -/
theorem bddBelow_log_norm_rvInducedWedgeOp {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    BddBelow ((fun n : ℕ ↦
      (∫ y, Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖
        ∂(rvInvMeasure π γ₀)) / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, -, rfl⟩
  refine div_nonneg (integral_nonneg fun y ↦ Real.log_nonneg ?_) (Nat.cast_nonneg n)
  exact one_le_norm_wedgeFundCLM hk1 hkg (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)

private lemma rvFwdProj_iterate_eqv {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)}
    (hPfwd_eqv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y)))
    (m : ℕ) :
    ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb m y).adjoint
        (by
          rw [rvInducedWedgeOp_def, wedgeFundCLM_adjoint]
          exact wedgeFundCLM_injective hkg _)
        (P_fwd ((rvInducedMap π γ₀)^[m] y)) := by
  have hmp := measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  induction m with
  | zero =>
    refine Eventually.of_forall fun y ↦ ?_
    have h0 : (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb 0 y).adjoint =
        ContinuousLinearMap.id ℝ (wedgeFund g k hkg) := by
      rw [rvInducedWedgeOp_zero]; exact ContinuousLinearMap.adjoint_id
    have hid : Function.Injective (ContinuousLinearMap.id ℝ (wedgeFund g k hkg)) :=
      fun _ _ h ↦ h
    rw [Function.iterate_zero_apply, projAct_congr h0 _ hid, projAct_id]
    rfl
  | succ m ih =>
    filter_upwards [hPfwd_eqv, hmp.quasiMeasurePreserving.ae ih] with y hy hFy
    have hadj_add : (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (m + 1) y).adjoint =
        (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y)) ∘L
        (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb m
          (rvInducedMap π γ₀ y)).adjoint := by
      rw [add_comm m 1, rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb 1 m y,
        rvInducedWedgeOp_one, Function.iterate_one, ContinuousLinearMap.adjoint_comp]
      rfl
    have hiter :
        (rvInducedMap π γ₀)^[m + 1] y =
          (rvInducedMap π γ₀)^[m] (rvInducedMap π γ₀ y) :=
      Function.iterate_succ_apply _ _ _
    rw [hiter, hy, hFy]
    rw [← projAct_comp _ _ (rvWordWedgeOpAdj_injective hπ hm hkg e he _)
      (by rw [rvInducedWedgeOp_def, wedgeFundCLM_adjoint]; exact wedgeFundCLM_injective hkg _)]
    exact projAct_congr hadj_add.symm _ _ _

private lemma log_norm_comp_sub_proj1_subadd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {B M BM : E →L[ℝ] E} (hBM : BM = B ∘L M)
    (hB_inj : Function.Injective B) (hM_inj : Function.Injective M)
    (hBM_inj : Function.Injective BM) {P Q : Proj1 E}
    (hsub : M ∘L (ContinuousLinearMap.id ℝ E - P.1) =
      (ContinuousLinearMap.id ℝ E - Q.1) ∘L (M ∘L (ContinuousLinearMap.id ℝ E - P.1))) :
    Real.log ‖BM ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ ≤
      Real.log ‖M ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ +
        Real.log ‖B ∘L (ContinuousLinearMap.id ℝ E - Q.1)‖ := by
  have hpos_mn : 0 < ‖BM ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ :=
    norm_comp_sub_proj1_pos hdim hBM_inj P
  have hpos_m : 0 < ‖M ∘L (ContinuousLinearMap.id ℝ E - P.1)‖ :=
    norm_comp_sub_proj1_pos hdim hM_inj P
  have hpos_n : 0 < ‖B ∘L (ContinuousLinearMap.id ℝ E - Q.1)‖ :=
    norm_comp_sub_proj1_pos hdim hB_inj Q
  rw [← Real.log_mul hpos_m.ne' hpos_n.ne', mul_comm]
  refine Real.log_le_log hpos_mn ?_
  rw [hBM, clm_comp_sub_proj1_factor B M P Q hsub]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `U_n(y) = log ‖A_k^{(n)}(y) ∘ (id - P^*(y))‖` is an integrable subadditive cocycle over
`(rvInducedMap, rvInvMeasure)` whenever `P_fwd` is measurable and a.e. adjoint-equivariant. -/
theorem isSubadditiveCocycle_log_norm_comp_sub_proj1 {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd)
    (hPfwd_eqv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y))) :
    IsSubadditiveCocycle (rvInducedMap π γ₀)
      (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
        (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖)
      (rvInvMeasure π γ₀) := by
  have hg : 1 ≤ g := le_trans hk1 hkg
  have hmp := measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  have hint1 :=
    integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb
  refine ⟨fun n _ ↦ ?_, fun m n _ _ ↦ ?_⟩
  · have hmeas : Measurable
        (fun y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
          (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖) := by
      obtain ⟨F, hF⟩ := exists_factor_rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n
      have heq : (fun y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖) =
          fun y ↦ Real.log ‖F (fun j : Fin n ↦
              rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j.1] y)) ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ :=
        funext fun y ↦ by rw [hF y]
      rw [heq]
      exact measurable_of_countable_range
        (measurableSet_preimage_rvWordTuple hπ hm hγ₀_loop hunb n)
        hPfwd_meas (fun w ↦ measurable_log_norm_const_comp_sub_proj1 (F w))
    have hdom : Integrable
        (fun y ↦ (k : ℝ) * birkhoffSum (rvInducedMap π γ₀)
          (fun z ↦ Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖) n y)
        (rvInvMeasure π γ₀) :=
      (integrable_birkhoffSum_of_integrable hmp hint1 n).const_mul (k : ℝ)
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, rvInducedWedgeOp_def]
    calc |Real.log ‖wedgeFundCLM hkg (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)
            (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y) ∘L
            (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖|
        ≤ (k : ℝ) * Real.log ‖(euclidOp g
            (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ :=
          abs_log_norm_comp_sub_proj1_le hk1 hkg
            (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y) (P_fwd y)
      _ ≤ (k : ℝ) * birkhoffSum (rvInducedMap π γ₀)
            (fun z ↦ Real.log ‖(euclidOp g
              (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖) n y :=
          mul_le_mul_of_nonneg_left
            (log_norm_rvInducedMatSp_le_birkhoffSum hπ hm hg e he hγ₀_loop hunb n y)
            (Nat.cast_nonneg k)
  · filter_upwards [rvFwdProj_iterate_eqv hπ hm hkg e he hγ₀_loop hγ₀_pos hunb hPfwd_eqv m]
      with y hy
    have hM_adj : Function.Injective
        (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb m y).adjoint := by
      rw [rvInducedWedgeOp_def, wedgeFundCLM_adjoint]; exact wedgeFundCLM_injective hkg _
    have hsub := sub_proj1_comp_of_adjoint_projAct hM_adj (P_fwd ((rvInducedMap π γ₀)^[m] y))
    rw [← hy] at hsub
    exact log_norm_comp_sub_proj1_subadd (two_le_finrank_wedgeFund hk1 hkg)
      (rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb m n y)
      (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n
        ((rvInducedMap π γ₀)^[m] y))
      (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb m y)
      (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb (m + n) y)
      hsub

/-- Normalized expectations of `U_n(y) = log ‖A_k^{(n)}(y) ∘ (id - P^*(y))‖` are
bounded below. -/
theorem bddBelow_log_norm_comp_sub_proj1 {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd)
    (hPfwd_eqv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y))) :
    BddBelow ((fun n : ℕ ↦
      (∫ y, Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
        (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖
        ∂(rvInvMeasure π γ₀)) / (n : ℝ)) '' Set.Ici 1) := by
  have hg : 1 ≤ g := le_trans hk1 hkg
  have hmp := measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  have hint1 :=
    integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb
  have hcoc := isSubadditiveCocycle_log_norm_comp_sub_proj1 hπ hm hk1 hkg e he hγ₀_loop
    hγ₀_pos hunb hPfwd_meas hPfwd_eqv
  let f1 : (𝒜 → ℝ) → ℝ := fun z ↦
    Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 z)).toContinuousLinearMap‖
  refine ⟨-((k : ℝ) * ∫ z, f1 z ∂(rvInvMeasure π γ₀)), ?_⟩
  rintro _ ⟨n, hn1, rfl⟩
  have hn1' : 1 ≤ n := hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdom_int : Integrable (fun y ↦ -((k : ℝ) * birkhoffSum (rvInducedMap π γ₀) f1 n y))
      (rvInvMeasure π γ₀) :=
    ((integrable_birkhoffSum_of_integrable hmp hint1 n).const_mul (k : ℝ)).neg
  have hle_int :
      ∫ y, -((k : ℝ) * birkhoffSum (rvInducedMap π γ₀) f1 n y)
          ∂(rvInvMeasure π γ₀) ≤
        ∫ y, Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
          (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖
          ∂(rvInvMeasure π γ₀) := by
    refine integral_mono hdom_int (hcoc.integrable hn1') fun y ↦ ?_
    have habs := abs_log_norm_comp_sub_proj1_le hk1 hkg
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y) (P_fwd y)
    rw [← rvInducedWedgeOp_def hπ hm hkg e he hγ₀_loop hunb n y] at habs
    have hlog_le := log_norm_rvInducedMatSp_le_birkhoffSum hπ hm hg e he hγ₀_loop hunb n y
    have h1 := (abs_le.mp habs).1
    have h2 : (k : ℝ) * Real.log
        ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb n y)).toContinuousLinearMap‖ ≤
        (k : ℝ) * birkhoffSum (rvInducedMap π γ₀) f1 n y :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)
    linarith
  have hint1' : Integrable f1 (rvInvMeasure π γ₀) := hint1
  have hsum_int : ∫ y, birkhoffSum (rvInducedMap π γ₀) f1 n y ∂(rvInvMeasure π γ₀) =
      (n : ℝ) * ∫ z, f1 z ∂(rvInvMeasure π γ₀) := by
    have hstep : ∀ j : ℕ,
        ∫ y, birkhoffSum (rvInducedMap π γ₀) f1 j y ∂(rvInvMeasure π γ₀) =
          (j : ℝ) * ∫ z, f1 z ∂(rvInvMeasure π γ₀) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        simp_rw [birkhoffSum_succ_apply]
        change ∫ y, (birkhoffSum (rvInducedMap π γ₀) f1 j y +
            (f1 ∘ (rvInducedMap π γ₀)^[j]) y) ∂(rvInvMeasure π γ₀) = _
        have hcomp_int : ∫ y, (f1 ∘ (rvInducedMap π γ₀)^[j]) y ∂(rvInvMeasure π γ₀) =
            ∫ z, f1 z ∂(rvInvMeasure π γ₀) := by
          change ∫ y, f1 ((rvInducedMap π γ₀)^[j] y) ∂(rvInvMeasure π γ₀) = _
          have haesm : AEStronglyMeasurable f1
              (Measure.map ((rvInducedMap π γ₀)^[j]) (rvInvMeasure π γ₀)) := by
            rw [(hmp.iterate j).map_eq]; exact hint1'.aestronglyMeasurable
          rw [← integral_map (hmp.iterate j).measurable.aemeasurable haesm,
            (hmp.iterate j).map_eq]
        rw [integral_add (integrable_birkhoffSum_of_integrable hmp hint1' j)
            ((hmp.iterate j).integrable_comp_of_integrable hint1'),
          ih, hcomp_int]
        push_cast; ring
    exact hstep n
  rw [integral_neg, integral_const_mul, hsum_int] at hle_int
  rw [le_div_iff₀ hn_pos]
  linarith

end CocycleSubadditivity

/-! ### 2. Backward Projective Martingale Limit on the Natural Extension -/

section BackProjLimit

variable {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]

/-- Natural coordinate filtration `ℱ n = comap (Preorder.frestrictLe n) _` on
`RvNatExt π γ₀`. -/
def rvNatExtFiltration (π : PermPair 𝒜) (γ₀ : List Bool) :
    Filtration ℕ (inferInstance : MeasurableSpace (RvNatExt π γ₀)) where
  seq n := MeasurableSpace.comap (Preorder.frestrictLe n) inferInstance
  mono' m n hmn := by
    dsimp only
    have hcomp : Preorder.frestrictLe (π := RvNatExtSpace π γ₀) m =
        Preorder.frestrictLe₂ (π := RvNatExtSpace π γ₀) hmn ∘ Preorder.frestrictLe n := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Preorder.measurable_frestrictLe₂ hmn).comap_le
  le' n := (Preorder.measurable_frestrictLe n).comap_le

lemma rvNatExtFiltration_apply (π : PermPair 𝒜) (γ₀ : List Bool) (n : ℕ) :
    rvNatExtFiltration π γ₀ n =
      MeasurableSpace.comap (Preorder.frestrictLe n) inferInstance := rfl

/-- Past first-return word coordinate `η_k(x) = (x (k + 1)).val.down` on `RvNatExt π γ₀`. -/
def rvNatExtWord {π : PermPair 𝒜} {γ₀ : List Bool} (k : ℕ) (x : RvNatExt π γ₀) :
    FirstReturnWord π γ₀ :=
  (x (k + 1)).val.down

lemma rvNatExtWord_def {π : PermPair 𝒜} {γ₀ : List Bool} (k : ℕ) (x : RvNatExt π γ₀) :
    rvNatExtWord k x = (x (k + 1)).val.down := rfl

lemma prefixWord_rvNatExtWord {π : PermPair 𝒜} {γ₀ : List Bool} (n : ℕ)
    (x : RvNatExt π γ₀) :
    prefixWord (rvNatExtWord (π := π) (γ₀ := γ₀)) n x =
      rvBackTuple n (Preorder.frestrictLe n x) := by
  rw [rvBackTuple_def]
  have hlen : ∀ m, (prefixWord (rvNatExtWord (π := π) (γ₀ := γ₀)) m x).length = m :=
    fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => simp [prefixWord_succ, ih]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · rw [hlen, List.length_ofFn]
  · rw [List.getElem_ofFn]
    have hget : ∀ m (j : ℕ)
        (hj : j < (prefixWord (rvNatExtWord (π := π) (γ₀ := γ₀)) m x).length),
        (prefixWord (rvNatExtWord (π := π) (γ₀ := γ₀)) m x)[j] = rvNatExtWord j x := by
      intro m
      induction m with
      | zero => intro j hj; simp at hj
      | succ m ih =>
        intro j hj
        simp only [prefixWord_succ] at hj ⊢
        by_cases hjm : j < m
        · rw [List.getElem_append_left (by rw [hlen]; omega)]
          exact ih j (by rw [hlen]; omega)
        · have hj_eq : j = m := by
            rw [List.length_append, hlen, List.length_singleton] at hj; omega
          subst hj_eq
          rw [List.getElem_append_right (by rw [hlen])]
          simp [hlen]
    exact hget n i hi₁

lemma stateSeq_rvNatExt_eq_rvBackState {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (n : ℕ)
    (x : RvNatExt π γ₀) :
    stateSeq (rvBackMap hπ hm hγ₀_pos) (fun z : RvNatExt π γ₀ ↦ z 0)
      (rvNatExtWord (π := π) (γ₀ := γ₀)) n x =
      rvBackState hπ hm hγ₀_pos n (Preorder.frestrictLe n x) := by
  rw [rvBackState_def, Preorder.frestrictLe_apply]
  exact congrArg (fun l ↦ wordMap (rvBackMap hπ hm hγ₀_pos) l (x 0))
    (prefixWord_rvNatExtWord n x)

/-- **Markov Transition Identity on the Natural Extension**: the one-step conditional distribution
of `rvNatExtWord n x` given `rvNatExtFiltration π γ₀ n` under `rvNatExtMeasure` is given by
`rvBackWeight π γ₀ · (stateSeq ...)`. -/
theorem rvNatExt_markov {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (n : ℕ) (S : Set (RvNatExt π γ₀)) (hS : MeasurableSet[rvNatExtFiltration π γ₀ n] S)
    (φ : RvNatExt π γ₀ → FirstReturnWord π γ₀ → ℝ≥0∞)
    (hφ : ∀ i, Measurable[rvNatExtFiltration π γ₀ n] fun x ↦ φ x i) :
    ∑' i : FirstReturnWord π γ₀,
        ∫⁻ x in S ∩ { x | rvNatExtWord n x = i }, φ x i
          ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb) =
      ∫⁻ x in S, (∑' i : FirstReturnWord π γ₀,
        ENNReal.ofReal (rvBackWeight π γ₀ i
          (stateSeq (rvBackMap hπ hm hγ₀_pos) (fun z : RvNatExt π γ₀ ↦ z 0)
            (rvNatExtWord (π := π) (γ₀ := γ₀)) n x)) * φ x i)
        ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb) := by
  classical
  have _ : IsProbabilityMeasure (rvInvMeasureCyl π γ₀) :=
    isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : ∀ m, ProbabilityTheory.IsMarkovKernel (rvBackKernel hπ hm hγ₀_pos hunb m) :=
    isMarkovKernel_rvBackKernel hπ hm hγ₀_pos hunb
  set νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  rcases hS with ⟨S₀, hS₀_meas, rfl⟩
  have hfac : ∀ i : FirstReturnWord π γ₀,
      ∃ ψ : (∀ j : Finset.Iic n, RvNatExtSpace π γ₀ j) → ℝ≥0∞,
        Measurable ψ ∧ (fun x : RvNatExt π γ₀ ↦ φ x i) = ψ ∘ Preorder.frestrictLe n :=
    fun i ↦ (hφ i).exists_eq_measurable_comp
  choose ψ hψ_meas hψ_eq using hfac
  have hterm : ∀ i : FirstReturnWord π γ₀,
      ∫⁻ x in Preorder.frestrictLe n ⁻¹' S₀ ∩ { x | rvNatExtWord n x = i },
          φ x i ∂νh =
        ∫⁻ x in Preorder.frestrictLe n ⁻¹' S₀,
          ENNReal.ofReal (rvBackWeight π γ₀ i
            (stateSeq (rvBackMap hπ hm hγ₀_pos) (fun z : RvNatExt π γ₀ ↦ z 0)
              (rvNatExtWord (π := π) (γ₀ := γ₀)) n x)) * φ x i ∂νh := by
    intro i
    let pair : RvNatExt π γ₀ →
        (∀ j : Finset.Iic n, RvNatExtSpace π γ₀ j) × RvWordAtom π γ₀ :=
      fun x ↦ (Preorder.frestrictLe n x, x (n + 1))
    have hpair_meas : Measurable pair :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    have hpre : Preorder.frestrictLe n ⁻¹' S₀ ∩ { x | rvNatExtWord n x = i } =
        pair ⁻¹' (S₀ ×ˢ ({⟨ULift.up i⟩} : Set (RvWordAtom π γ₀))) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred, Set.mem_prod,
        Set.mem_singleton_iff, pair, rvNatExtWord_def]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · apply RvDiscrete.ext; exact ULift.ext h
      · exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
    have hsing : MeasurableSet ({⟨ULift.up i⟩} : Set (RvWordAtom π γ₀)) := trivial
    have hcomp :
        (νh.map (Preorder.frestrictLe n)).compProd (rvBackKernel hπ hm hγ₀_pos hunb n) =
          νh.map pair :=
      ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hphi_eq : (fun x ↦ φ x i) = fun x ↦ (ψ i ∘ Prod.fst) (pair x) := by
      funext x; exact congrFun (hψ_eq i) x
    have _ : IsProbabilityMeasure νh := isProbabilityMeasure_rvNatExtMeasure hπ hm hγ₀_pos hunb
    rw [hpre, hphi_eq,
      ← setLIntegral_map (hS₀_meas.prod hsing) ((hψ_meas i).comp measurable_fst) hpair_meas,
      ← hcomp, Measure.setLIntegral_compProd ((hψ_meas i).comp measurable_fst) hS₀_meas hsing]
    dsimp only [Function.comp_apply]
    have hinner : ∀ u : ∀ j : Finset.Iic n, RvNatExtSpace π γ₀ j,
        ∫⁻ _a in ({⟨ULift.up i⟩} : Set (RvWordAtom π γ₀)), ψ i u
          ∂(rvBackKernel hπ hm hγ₀_pos hunb n u) =
        ENNReal.ofReal (rvBackWeight π γ₀ i (rvBackState hπ hm hγ₀_pos n u)) * ψ i u :=
      fun u ↦ by
        rw [setLIntegral_const, rvBackKernel_singleton hπ hm hγ₀_pos hunb n u i, mul_comm]
    simp_rw [hinner]
    have hrhs_meas : Measurable (fun u : ∀ j : Finset.Iic n, RvNatExtSpace π γ₀ j ↦
        ENNReal.ofReal (rvBackWeight π γ₀ i (rvBackState hπ hm hγ₀_pos n u)) * ψ i u) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_rvBackWeight hπ hm hγ₀_pos hunb i).measurable.comp
          (measurable_rvBackState hπ hm hγ₀_pos n))).mul (hψ_meas i)
    rw [setLIntegral_map hS₀_meas hrhs_meas (Preorder.measurable_frestrictLe n)]
    refine setLIntegral_congr_fun ((Preorder.measurable_frestrictLe n) hS₀_meas) fun x _ ↦ ?_
    rw [stateSeq_rvNatExt_eq_rvBackState hπ hm hγ₀_pos n x, congrFun (hψ_eq i) x]
    rfl
  simp_rw [hterm]
  rw [← lintegral_tsum fun i ↦ ?_]
  have hw_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (rvBackWeight π γ₀ i
      (stateSeq (rvBackMap hπ hm hγ₀_pos) (fun z : RvNatExt π γ₀ ↦ z 0)
        (rvNatExtWord (π := π) (γ₀ := γ₀)) n x)))
      (νh.restrict (Preorder.frestrictLe n ⁻¹' S₀)) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_rvBackWeight hπ hm hγ₀_pos hunb i).measurable.comp
        ((measurable_rvBackState hπ hm hγ₀_pos n).comp
          (Preorder.measurable_frestrictLe n)))).aemeasurable.congr
      (Eventually.of_forall fun x ↦ by
        simp only [Function.comp_apply, stateSeq_rvNatExt_eq_rvBackState hπ hm hγ₀_pos n x])
  exact hw_meas.mul ((hφ i).mono ((rvNatExtFiltration π γ₀).le n) le_rfl).aemeasurable

/-- Along `rvNatExtMeasure`-a.e. point `x`, coordinate 0 of `rvNatExtShift^[n] x` equals
`(rvInducedMap π γ₀)^[n] (x 0).1` for every `n : ℕ`. -/
lemma ae_rvNatExtShift_iterate_proj0_val {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb), ∀ n : ℕ,
      (((rvNatExtShift hπ hm hγ₀_loop hunb)^[n] x) 0).1 =
        (rvInducedMap π γ₀)^[n] (x 0).1 := by
  have hmpS := measurePreserving_rvNatExtShift hπ hm hγ₀_loop hγ₀_pos hunb
  have hmp0 := measurePreserving_rvNatExt_proj0 hπ hm hγ₀_pos hunb
  have hae_cyl0 : ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
      (x 0).1 ∈ rvSimplexCyl π γ₀ :=
    hmp0.quasiMeasurePreserving.ae (ae_mem_rvSimplexCyl_rvInvMeasureCyl hπ hm hγ₀_pos hunb)
  have hae_n : ∀ n : ℕ, ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
      (((rvNatExtShift hπ hm hγ₀_loop hunb)^[n] x) 0).1 ∈ rvSimplexCyl π γ₀ := by
    intro n
    induction n with
    | zero => exact hae_cyl0
    | succ n ih =>
      filter_upwards [hmpS.quasiMeasurePreserving.ae ih] with x hx
      simpa only [Function.iterate_succ_apply] using hx
  filter_upwards [ae_all_iff.mpr hae_n] with x hx n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rvNatExtShift_zero,
      rvInducedMapCyl_of_mem hπ hm hunb.1 (hx n), ih]

private lemma rvBackProjLimit_raw {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd) :
    ∃ P_back : RvNatExt π γ₀ → Proj1 (wedgeFund g k hkg), Measurable P_back ∧
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
        P_back (rvNatExtShift hπ hm hγ₀_loop hunb x) =
          projAct (rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1))
            (rvWordWedgeOp_injective hπ hm hkg e he _) (P_back x)) ∧
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
        (P_back x).1 ∘L (P_fwd (x 0).1).1 ≠ 0) := by
  classical
  have _ : CompactSpace (RvCylCompact π γ₀) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_rvSimplexCyl hπ hm hγ₀_pos)
  have _ : Nonempty (RvCylCompact π γ₀) := nonempty_rvCylCompact hπ hm γ₀
  have _ : IsProbabilityMeasure (rvNatExtMeasure hπ hm hγ₀_pos hunb) :=
    isProbabilityMeasure_rvNatExtMeasure hπ hm hγ₀_pos hunb
  set νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  set Fh := rvNatExtShift hπ hm hγ₀_loop hunb
  set ℱ := rvNatExtFiltration π γ₀
  set T := rvBackMap hπ hm hγ₀_pos
  set w := rvBackWeight π γ₀
  set G := rvWordWedgeOp hπ hm hkg e he
  set X₀ : RvNatExt π γ₀ → RvCylCompact π γ₀ := fun x ↦ x 0
  set η : ℕ → RvNatExt π γ₀ → FirstReturnWord π γ₀ :=
    rvNatExtWord (π := π) (γ₀ := γ₀)
  obtain ⟨μ, D, L, hD_pos, -, hμ_stat, hμ_dist, hμ_lip, hμ_null⟩ :=
    exists_rvBackProjFamily hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
  obtain ⟨l₀, μ₀, u₀, w₀, -, hμ₀_pos, hu₀, hwu₀, hBu₀, hBw₀, hBc₀⟩ :=
    exists_strictlyProximal_rvWordWedgeOp hπ hm hk1 hkg e he hunb hγ₀_loop
  have hX₀ : Measurable[ℱ 0] X₀ := by
    change Measurable[MeasurableSpace.comap (Preorder.frestrictLe (0 : ℕ)) inferInstance]
      ((fun u : ∀ i : Finset.Iic (0 : ℕ), RvNatExtSpace π γ₀ i ↦
        u (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ))) ∘
        Preorder.frestrictLe (0 : ℕ))
    exact (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (0 : ℕ))).comp
      (comap_measurable _)
  have hη_filt : ∀ k i, MeasurableSet[ℱ (k + 1)] { x : RvNatExt π γ₀ | η k x = i } := by
    intro k i
    refine ⟨(fun u : ∀ j : Finset.Iic (k + 1), RvNatExtSpace π γ₀ j ↦
        u (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1))) ⁻¹'
        ({⟨ULift.up i⟩} : Set (RvWordAtom π γ₀)),
      (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (k + 1)))
        (show MeasurableSet ({⟨ULift.up i⟩} : Set (RvWordAtom π γ₀)) from trivial), ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred,
      Preorder.frestrictLe_apply, η, rvNatExtWord_def]
    constructor
    · intro h; exact congrArg (fun a : RvWordAtom π γ₀ ↦ a.val.down) h
    · intro h; apply RvDiscrete.ext; exact ULift.ext h
  have hmarkov := rvNatExt_markov hπ hm hγ₀_pos hunb
  have hw_pos : ∀ i y, 0 < w i y := fun i y ↦ rvBackWeight_pos hπ hm hγ₀_pos hunb i y
  have hw_nn : ∀ i y, 0 ≤ w i y := fun i y ↦ (hw_pos i y).le
  have hw_sum : ∀ y, HasSum (fun i ↦ w i y) 1 :=
    fun y ↦ rvBackWeight_hasSum hπ hm hγ₀_pos hunb y
  have hDw_pos : 0 < (rvDistConst π γ₀) ^ 5 := pow_pos (rvDistConst_pos hπ hm γ₀) 5
  obtain ⟨P_back, hPback_meas, hae_back⟩ :=
    exists_ae_projMartingale_dirac_limit (ℙ := νh) (ℱ := ℱ) (T := T) (w := w) (G := G)
      (continuous_rvBackMap hπ hm hγ₀_pos)
      (continuous_rvBackWeight hπ hm hγ₀_pos hunb) hw_pos hw_sum
      hDw_pos (wordWeight_rvBackWeight_distortion hπ hm hγ₀_pos hunb)
      (rvWordWedgeOp_injective hπ hm hkg e he)
      (stronglyIrreducible_rvWordWedgeOp hπ hm hk1 hkg e he hunb hγ₀_loop)
      hμ₀_pos hu₀ hwu₀ hBu₀ hBw₀ hBc₀ hD_pos hμ_stat hμ_dist hμ_lip hμ_null
      hX₀ hη_filt hmarkov
  have hmpS := measurePreserving_rvNatExtShift hπ hm hγ₀_loop hγ₀_pos hunb
  have hae_eqv : ∀ᵐ x ∂νh,
      P_back (Fh x) = projAct (G (rvInducedFRWord hγ₀_loop hunb (x 0).1))
        (rvWordWedgeOp_injective hπ hm hkg e he _) (P_back x) := by
    filter_upwards [hae_back, hmpS.quasiMeasurePreserving.ae hae_back] with x hx hFx
    have hshift : ∀ n : ℕ, cocycleOp G η (n + 1) (Fh x) =
        G (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L cocycleOp G η n x := by
      intro n
      have hpref : prefixWord η (n + 1) (Fh x) =
          rvInducedFRWord hγ₀_loop hunb (x 0).1 :: prefixWord η n x := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [prefixWord_succ, ih, prefixWord_succ, List.cons_append]
          congr 2
      rw [cocycleOp_def, hpref, wordOp_cons, cocycleOp_def]
    refine projLim_eq_projAct_of_left_shift (rvWordWedgeOp_injective hπ hm hkg e he _)
      (M := fun n ↦ cocycleOp G η n (Fh x)) (N := fun n ↦ cocycleOp G η n x)
      (fun n h0 ↦ by
        obtain ⟨v, hv⟩ := exists_ne (0 : wedgeFund g k hkg)
        rw [cocycleOp_def] at h0
        exact hv (wordOp_injective (rvWordWedgeOp_injective hπ hm hkg e he) _
          (by rw [h0, zero_apply, map_zero])))
      hshift hFx.2.1 hx.2.1
  have hPref : Measurable[ℱ 0] (fun x : RvNatExt π γ₀ ↦ P_fwd (x 0).1) :=
    (hPfwd_meas.comp measurable_subtype_coe).comp hX₀
  have hae_trans : ∀ᵐ x ∂νh, (P_back x).1 ∘L (P_fwd (x 0).1).1 ≠ 0 :=
    ae_projLim_transverse (continuous_rvBackMap hπ hm hγ₀_pos) hw_nn hw_sum
      (rvWordWedgeOp_injective hπ hm hkg e he) hμ_stat hμ_lip hμ_null
      hX₀ hη_filt hmarkov hPback_meas (hae_back.mono fun _ h ↦ h.1) hPref
  exact ⟨P_back, hPback_meas, hae_eqv, hae_trans⟩

private lemma rvBackProjLimit_birkhoff {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_back : RvNatExt π γ₀ → Proj1 (wedgeFund g k hkg)} (hPback_meas : Measurable P_back)
    (hae_eqv : ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
      P_back (rvNatExtShift hπ hm hγ₀_loop hunb x) =
        projAct (rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1))
          (rvWordWedgeOp_injective hπ hm hkg e he _) (P_back x)) :
    let φ_back : RvNatExt π γ₀ → ℝ := fun x ↦
      Real.log ‖rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L
        (P_back x).1‖
    Integrable φ_back (rvNatExtMeasure hπ hm hγ₀_pos hunb) ∧
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb), ∀ n : ℕ,
        birkhoffSum (rvNatExtShift hπ hm hγ₀_loop hunb) φ_back n x =
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1 ∘L
            (P_back x).1‖) := by
  have hg : 1 ≤ g := le_trans hk1 hkg
  set νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  set Fh := rvNatExtShift hπ hm hγ₀_loop hunb
  set G := rvWordWedgeOp hπ hm hkg e he
  let φ_back : RvNatExt π γ₀ → ℝ := fun x ↦
    Real.log ‖G (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L (P_back x).1‖
  have hmpS := measurePreserving_rvNatExtShift hπ hm hγ₀_loop hγ₀_pos hunb
  have hmp0_val := measurePreserving_rvNatExt_proj0_val hπ hm hγ₀_pos hunb
  have hφ_meas : Measurable φ_back := by
    have hidx : ∀ i : FirstReturnWord π γ₀,
        MeasurableSet ((fun x : RvNatExt π γ₀ ↦
          rvInducedFRWord hγ₀_loop hunb (x 0).1) ⁻¹' {i}) := by
      intro i
      have hpre :
          (fun x : RvNatExt π γ₀ ↦ rvInducedFRWord hγ₀_loop hunb (x 0).1) ⁻¹' {i} =
            (fun x : RvNatExt π γ₀ ↦ (x 0).1) ⁻¹'
              (rvInducedWord π γ₀ ⁻¹' {i.1}) := by
        ext x; simp [Subtype.ext_iff]
      rw [hpre]
      exact hmp0_val.measurable (measurableSet_preimage_rvInducedWord hπ hm hunb.1 {i.1})
    exact measurable_of_countable_range hidx hPback_meas
      (fun i ↦ measurable_log_norm_const_comp_proj1 (G i))
  have hφ_int : Integrable φ_back νh := by
    have hint1 :=
      integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm hg e he hγ₀_loop hγ₀_pos hunb
    have hdom : Integrable (fun x : RvNatExt π γ₀ ↦
        (k : ℝ) * Real.log ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1
          (x 0).1)).toContinuousLinearMap‖) νh :=
      (hmp0_val.integrable_comp_of_integrable hint1).const_mul (k : ℝ)
    refine hdom.mono' hφ_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hG_eq : G (rvInducedFRWord hγ₀_loop hunb (x 0).1) =
        wedgeFundCLM hkg (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 (x 0).1)
          (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 (x 0).1) := by
      rw [← rvInducedWedgeOp_def hπ hm hkg e he hγ₀_loop hunb 1 (x 0).1, rvInducedWedgeOp_one]
    dsimp only [φ_back]
    rw [hG_eq]
    exact abs_log_norm_comp_proj1_le hk1 hkg
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 (x 0).1) (P_back x)
  have hae_eqv_n : ∀ n : ℕ, ∀ᵐ x ∂νh,
      P_back (Fh^[n + 1] x) =
        projAct (G (rvInducedFRWord hγ₀_loop hunb ((Fh^[n] x) 0).1))
          (rvWordWedgeOp_injective hπ hm hkg e he _) (P_back (Fh^[n] x)) := by
    intro n
    induction n with
    | zero => simpa using hae_eqv
    | succ n ih =>
      filter_upwards [hmpS.quasiMeasurePreserving.ae ih] with x hx
      simpa only [Function.iterate_succ_apply] using hx
  have hae_birkhoff : ∀ᵐ x ∂νh, ∀ n : ℕ,
      birkhoffSum Fh φ_back n x =
        Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1 ∘L
          (P_back x).1‖ := by
    filter_upwards [ae_all_iff.mpr hae_eqv_n,
      ae_rvNatExtShift_iterate_proj0_val hπ hm hγ₀_loop hγ₀_pos hunb] with x hxeq hx0
    have hP_iter : ∀ n : ℕ,
        P_back (Fh^[n] x) =
          projAct (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1)
            (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n _) (P_back x) := by
      intro n
      induction n with
      | zero =>
        have h0 : rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb 0 (x 0).1 =
            ContinuousLinearMap.id ℝ (wedgeFund g k hkg) :=
          rvInducedWedgeOp_zero hπ hm hkg e he hγ₀_loop hunb _
        have hid : Function.Injective (ContinuousLinearMap.id ℝ (wedgeFund g k hkg)) :=
          fun _ _ h ↦ h
        rw [Function.iterate_zero_apply, projAct_congr h0 _ hid, projAct_id]
        rfl
      | succ n ih =>
        rw [hxeq n, hx0 n, ih, ← projAct_comp]
        refine projAct_congr ?_ _ _ _
        rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb n 1 (x 0).1, rvInducedWedgeOp_one]
    intro n
    induction n with
    | zero =>
      rw [birkhoffSum_zero_apply, rvInducedWedgeOp_zero, ContinuousLinearMap.id_comp]
      rcases (P_back x).2 with ⟨u, hu, hP⟩
      have h1 : ‖(P_back x).1‖ = 1 := by rw [hP, norm_rankOne, hu, mul_one]
      rw [h1, Real.log_one]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih]
      dsimp only [φ_back]
      rw [hx0 n, hP_iter n]
      set An := rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1
      set B1 := G (rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] (x 0).1))
      have hAn_inj := rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n (x 0).1
      have hB1_inj := rvWordWedgeOp_injective hπ hm hkg e he
        (rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] (x 0).1))
      have hpos1 : 0 < ‖An ∘L (P_back x).1‖ := norm_comp_proj1_pos hAn_inj (P_back x)
      have hpos2 : 0 < ‖B1 ∘L (projAct An hAn_inj (P_back x)).1‖ :=
        norm_comp_proj1_pos hB1_inj _
      rw [← Real.log_mul hpos1.ne' hpos2.ne', mul_comm,
        ← norm_comp_projAct_mul B1 An hAn_inj (P_back x)]
      congr 2
      rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb n 1 (x 0).1, rvInducedWedgeOp_one]
  exact ⟨hφ_int, hae_birkhoff⟩

private lemma integral_eq_const_of_ae_tendsto_birkhoffAverage {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    ∫ x, f x ∂μ = c := by
  have hcond : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf, hlim] with x hx1 hx2
    exact tendsto_nhds_unique hx1 hx2
  calc ∫ x, f x ∂μ
      = ∫ x, μ[f | MeasurableSpace.invariants T] x ∂μ :=
        (integral_condExp (MeasurableSpace.invariants_le T)).symm
    _ = ∫ _x, c ∂μ := integral_congr_ae hcond
    _ = c := by simp

private lemma tendsto_inv_mul_of_log_norm_ratio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℕ → E →L[ℝ] E} (hA_inj : ∀ n, Function.Injective (A n))
    (hA_ge1 : ∀ n, 1 ≤ ‖A n‖)
    {P Q : Proj1 E} (hPQ : P.1 ∘L Q.1 ≠ 0)
    (hvec : ∀ v : E, Tendsto (fun n ↦ ‖A n v‖ / ‖A n‖) atTop (𝓝 ‖Q.1 v‖))
    {Λ : ℝ} (hΛ : Tendsto (fun n : ℕ ↦ Real.log ‖A n‖ / (n : ℝ)) atTop (𝓝 Λ))
    {s : ℕ → ℝ} (hs : ∀ n, s n = Real.log ‖A n ∘L P.1‖) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * s n) atTop (𝓝 Λ) := by
  rcases P.2 with ⟨u, hu, hPu⟩
  have hnorm_P : ∀ n, ‖A n ∘L P.1‖ = ‖A n u‖ :=
    fun n ↦ norm_comp_proj1_of_unit _ hu hPu
  have hPu_pos : 0 < ‖Q.1 u‖ := by
    have hcomm : Q.1 ∘L P.1 ≠ 0 := (proj1_comp_ne_zero_comm P Q).mp hPQ
    rw [← norm_comp_proj1_of_unit Q.1 hu hPu]
    exact norm_pos_iff.mpr hcomm
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (‖A n ∘L P.1‖ / ‖A n‖))
      atTop (𝓝 (Real.log ‖Q.1 u‖)) := by
    simp_rw [hnorm_P]
    exact (Real.continuousAt_log hPu_pos.ne').tendsto.comp (hvec u)
  have hdiv0 : Tendsto (fun n : ℕ ↦ Real.log (‖A n ∘L P.1‖ / ‖A n‖) / (n : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using hratio.mul hinv
  have hsum_lim : Tendsto (fun n : ℕ ↦
      Real.log (‖A n ∘L P.1‖ / ‖A n‖) / (n : ℝ) + Real.log ‖A n‖ / (n : ℝ))
      atTop (𝓝 Λ) := by
    simpa using hdiv0.add hΛ
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpos_P : 0 < ‖A n ∘L P.1‖ := norm_comp_proj1_pos (hA_inj n) P
  have hpos_A : 0 < ‖A n‖ := lt_of_lt_of_le one_pos (hA_ge1 n)
  rw [Real.log_div hpos_P.ne' hpos_A.ne', hs n]
  ring

/-- **Backward Projective Martingale Limit on the Natural Extension**: for every `1 ≤ k ≤ g` and
every measurable forward projective limit `P_fwd` satisfying the conclusions of
`exists_rvFwdProjLimit`, there exists a measurable map
`P_back : RvNatExt π γ₀ → Proj1 (wedgeFund g k hkg)` such that, setting
`φ_back x := log ‖M_{η(x 0)} ∘L (P_back x).1‖`:
1. `P_back (F̂ x) = projAct (M_{η(x 0)}) (P_back x)` for `ν̂`-a.e. `x`;
2. `(P_back x).1 ∘L (P_fwd (x 0).1).1 ≠ 0` for `ν̂`-a.e. `x` (a.e. transversality);
3. `Integrable φ_back ν̂`;
4. `birkhoffSum F̂ φ_back n x = log ‖A_k^{(n)}((x 0).1) ∘L (P_back x).1‖` a.e. for all `n`;
5. `∫ x, φ_back x ∂ν̂ = subadditiveConstant (fun n y ↦ log ‖A_k^{(n)}(y)‖) ν₀`. -/
theorem exists_rvBackProjLimit {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd)
    (hPfwd_vec : ∀ᵐ y ∂(rvInvMeasure π γ₀), ∀ v : wedgeFund g k hkg,
      Tendsto (fun n ↦
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y v‖ /
          ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
        atTop (𝓝 ‖(P_fwd y).1 v‖)) :
    ∃ P_back : RvNatExt π γ₀ → Proj1 (wedgeFund g k hkg), Measurable P_back ∧
      let φ_back : RvNatExt π γ₀ → ℝ := fun x ↦
        Real.log ‖rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L
          (P_back x).1‖
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
        P_back (rvNatExtShift hπ hm hγ₀_loop hunb x) =
          projAct (rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1))
            (rvWordWedgeOp_injective hπ hm hkg e he _) (P_back x)) ∧
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
        (P_back x).1 ∘L (P_fwd (x 0).1).1 ≠ 0) ∧
      Integrable φ_back (rvNatExtMeasure hπ hm hγ₀_pos hunb) ∧
      (∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb), ∀ n : ℕ,
        birkhoffSum (rvNatExtShift hπ hm hγ₀_loop hunb) φ_back n x =
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1 ∘L
            (P_back x).1‖) ∧
      ∫ x, φ_back x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb) =
        subadditiveConstant
          (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
          (rvInvMeasure π γ₀) := by
  have _ : IsProbabilityMeasure (rvInvMeasure π γ₀) :=
    isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have _ : IsProbabilityMeasure (rvNatExtMeasure hπ hm hγ₀_pos hunb) :=
    isProbabilityMeasure_rvNatExtMeasure hπ hm hγ₀_pos hunb
  obtain ⟨P_back, hPback_meas, hae_eqv, hae_trans⟩ :=
    rvBackProjLimit_raw hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb hPfwd_meas
  obtain ⟨hφ_int, hae_birkhoff⟩ :=
    rvBackProjLimit_birkhoff hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb hPback_meas hae_eqv
  let νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  let Fh := rvNatExtShift hπ hm hγ₀_loop hunb
  let φ_back : RvNatExt π γ₀ → ℝ := fun x ↦
    Real.log ‖rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L
      (P_back x).1‖
  have hmpS := measurePreserving_rvNatExtShift hπ hm hγ₀_loop hγ₀_pos hunb
  have hmp0_val := measurePreserving_rvNatExt_proj0_val hπ hm hγ₀_pos hunb
  let Fcoc : ℕ → (𝒜 → ℝ) → ℝ :=
    fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖
  let Λ : ℝ := subadditiveConstant Fcoc (rvInvMeasure π γ₀)
  have hkingman : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      Tendsto (fun n : ℕ ↦ Fcoc n y / (n : ℝ)) atTop (𝓝 Λ) :=
    (ergodic_rvInducedMap_rvInvMeasure hπ hm hγ₀_loop hγ₀_pos
        hunb).ae_tendsto_div_subadditiveConstant
      (isSubadditiveCocycle_log_norm_rvInducedWedgeOp hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos
        hunb)
      (bddBelow_log_norm_rvInducedWedgeOp hπ hm hk1 hkg e he hγ₀_loop hunb)
  have hge1 : ∀ (n : ℕ) (y : 𝒜 → ℝ),
      1 ≤ ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖ := fun n y ↦ by
    rw [rvInducedWedgeOp_def]
    exact one_le_norm_wedgeFundCLM hk1 hkg
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n y)
  have hae_avg_Λ : ∀ᵐ x ∂νh,
      Tendsto (fun n ↦ birkhoffAverage ℝ Fh φ_back n x) atTop (𝓝 Λ) := by
    filter_upwards [hae_birkhoff, hae_trans,
      hmp0_val.quasiMeasurePreserving.ae hPfwd_vec,
      hmp0_val.quasiMeasurePreserving.ae hkingman] with x hbx htx hvec hkx
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * birkhoffSum Fh φ_back n x) atTop (𝓝 Λ) :=
      tendsto_inv_mul_of_log_norm_ratio
        (A := fun n ↦ rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1)
        (fun n ↦ rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n (x 0).1)
        (fun n ↦ hge1 n (x 0).1)
        htx hvec hkx hbx
    exact hlim.congr fun n ↦ by
      rw [birkhoffAverage, smul_eq_mul]
  have hint_eq : ∫ x, φ_back x ∂νh = Λ :=
    integral_eq_const_of_ae_tendsto_birkhoffAverage hmpS hφ_int hae_avg_Λ
  exact ⟨P_back, hPback_meas, hae_eqv, hae_trans, hφ_int, hae_birkhoff, hint_eq⟩

end BackProjLimit

end Dynamics
