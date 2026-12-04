module

public import PaperLib.Analysis.MetricGraph.SchrodingerPerturbation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-!
# Multiplicity-`r` Cluster Reduction and Kato--Sz.-Nagy Isometric Frames on Metric Graphs

Building on `PaperLib.Analysis.MetricGraph.SchrodingerPerturbation`, this module constructs
the real-analytic Kato--Sz.-Nagy isometric cluster frame and `r × r` symmetric cluster matrix
for any isolated finite-multiplicity eigenvalue cluster `[a, a + r)` of a variational metric-graph
Schrödinger operator:

1. **Polymorphic Kato--Sz.-Nagy polar orthogonalization** (`TauCeti.sqrtNearOne`): given a
   real-analytic family of self-adjoint idempotents `P(q)` and an isometric reference frame `J₀`
   into `range (P q₀)`, produces a real-analytic isometric frame
   `W(q) = P(q) ∘ J₀ ∘ (J₀† P(q) J₀)^{-1/2}`.
2. **Exact isometric-sandwich Fréchet derivative cancellation**: when `T(q₀)` acts as a scalar
   `μ₀` on `range (W q₀)`, the Fréchet derivative of `q ↦ W(q)† T(q) W(q)` cancels all `D W(q₀)`
   terms identically, yielding `W(q₀)† D T(q₀)[h] W(q₀)`.
3. **Real-analytic multiplicity-`r` cluster frame and symmetric matrix reduction**:
   `MetricGraph.exists_analyticOnNhd_clusterFrameAndMatrix` and
   `MetricGraph.exists_analyticOnNhd_clusterMatrix` produce a real-analytic `r × r` symmetric matrix
   family `A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ` on an open neighborhood `U` of `q₀` whose
   characteristic polynomial is `∏ i : Fin r, (X - C (λ_{a+i}(q)))`, whose decreasingly sorted
   eigenvalues match `λ_{a+i}(q)` in reverse order, with `A(q₀) = lam • 1` and exact first-order
   interaction matrix `D A(q₀)[h]_{ij} = ⟪h, ψ_i · ψ_j⟫_ℝ`.

## Main declarations

* `MetricGraph.exists_analyticOnNhd_clusterFrameAndMatrix`: real-analytic Kato--Sz.-Nagy
  isometric frame `W(q)` and `r × r` symmetric cluster matrix `A(q)` for an isolated
  multiplicity-`r` eigenvalue cluster.
* `MetricGraph.exists_analyticOnNhd_clusterMatrix`: public real-analytic `r × r` symmetric
  cluster matrix reduction with `A(q₀) = lam • 1`, `D A(q₀)[h]_{ij} = ⟪h, ψ_i · ψ_j⟫_ℝ`,
  characteristic polynomial factorization, and sorted eigenvalue identification.
-/

public section

namespace MetricGraph

open Filter Finset MeasureTheory Polynomial Set TopologicalSpace Topology InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainCluster
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) :=
  Submodule.normedAddCommGroup (G.formDomainSubmodule D)

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainCluster
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) :=
  Submodule.innerProductSpace (G.formDomainSubmodule D)

section PolymorphicHelpers

private lemma analyticAt_clm_comp {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : X → (F →L[ℝ] G)} {R : X → (E →L[ℝ] F)} {x₀ : X}
    (hL : AnalyticAt ℝ L x₀) (hR : AnalyticAt ℝ R x₀) :
    AnalyticAt ℝ (fun x ↦ (L x).comp (R x)) x₀ :=
  ((ContinuousLinearMap.compL ℝ E F G).analyticAt_bilinear (L x₀, R x₀)).comp₂ hL hR

private lemma analyticAt_adjoint_comp {X H₁ H₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {V : X → (H₁ →L[ℝ] H₂)} {x₀ : X} (hV : AnalyticAt ℝ V x₀) :
    AnalyticAt ℝ (fun x ↦ (V x).adjoint) x₀ := by
  let adjCLM : (H₁ →L[ℝ] H₂) →L[ℝ] (H₂ →L[ℝ] H₁) :=
    (ContinuousLinearMap.adjoint :
      (H₁ →L[ℝ] H₂) ≃ₗᵢ⋆[ℝ] (H₂ →L[ℝ] H₁)).toLinearIsometry.toContinuousLinearMap
  exact (adjCLM.analyticAt (V x₀)).comp hV

private lemma analyticAt_ringInverse_endo {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : X → (E →L[ℝ] E)} {x₀ : X} (hA : AnalyticAt ℝ A x₀) (hunit : IsUnit (A x₀)) :
    AnalyticAt ℝ (fun x ↦ Ring.inverse (A x)) x₀ := by
  obtain ⟨u, hu⟩ := hunit
  exact (hu ▸ analyticAt_inverse u).comp hA

private lemma endo_conj_inv_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S K B : E →L[ℝ] E} (hSsq : S * S = B) (hSunit : IsUnit S) (hK : K = Ring.inverse S) :
    K * (B * K) = 1 := by
  obtain ⟨u, rfl⟩ := hSunit
  rw [hK, Ring.inverse_unit, ← hSsq, mul_assoc (u : E →L[ℝ] E), ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma isSelfAdjoint_adjoint_comp_sandwich {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W : E →L[ℝ] H) {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (W.adjoint.comp (T.comp W)) := by
  change (W.adjoint.comp (T.comp W)).adjoint = W.adjoint.comp (T.comp W)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hT.adjoint_eq, ContinuousLinearMap.comp_assoc]

/-- Polymorphic Kato--Sz.-Nagy polar orthogonalization of a real-analytic family of self-adjoint
idempotents `P : X → (H →L[ℝ] H)` relative to an isometric reference frame `J₀ : E →L[ℝ] H`
satisfying `(P x₀).comp J₀ = J₀`. -/
private lemma exists_analyticOnNhd_katoFrame {X E H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U₀ : Set X} {x₀ : X} {P : X → (H →L[ℝ] H)} {J₀ : E →L[ℝ] H}
    (hU₀_open : IsOpen U₀) (hx₀_U₀ : x₀ ∈ U₀) (hP_ana : AnalyticOnNhd ℝ P U₀)
    (hJ₀_iso : J₀.adjoint.comp J₀ = 1) (hPx₀_J₀ : (P x₀).comp J₀ = J₀)
    (hP_self : ∀ x ∈ U₀, IsSelfAdjoint (P x))
    (hP_idem : ∀ x ∈ U₀, P x * P x = P x) :
    ∃ (U : Set X) (W : X → (E →L[ℝ] H)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ U₀ ∧ AnalyticOnNhd ℝ W U ∧ W x₀ = J₀ ∧
      ∀ x ∈ U, (W x).adjoint.comp (W x) = 1 ∧ (P x).comp (W x) = W x := by
  let B : X → (E →L[ℝ] E) := fun x ↦ J₀.adjoint.comp ((P x).comp J₀)
  have hB_ana : AnalyticOnNhd ℝ B U₀ := fun x hx ↦
    analyticAt_clm_comp analyticAt_const (analyticAt_clm_comp (hP_ana x hx) analyticAt_const)
  have hB_x₀ : B x₀ = 1 := by dsimp only [B]; rw [hPx₀_J₀, hJ₀_iso]
  let S : X → (E →L[ℝ] E) := fun x ↦ TauCeti.sqrtNearOne (E →L[ℝ] E) (B x)
  have hS_ana_x₀ : AnalyticAt ℝ S x₀ :=
    (hB_x₀ ▸ TauCeti.analyticAt_sqrtNearOne).comp (hB_ana x₀ hx₀_U₀)
  have hS_x₀ : S x₀ = 1 := by dsimp only [S]; rw [hB_x₀, TauCeti.sqrtNearOne_one]
  have hB_tendsto : Tendsto B (𝓝 x₀) (𝓝 (1 : E →L[ℝ] E)) := by
    simpa [hB_x₀] using (hB_ana x₀ hx₀_U₀).continuousAt.tendsto
  have hS_self_ev : ∀ᶠ x in 𝓝 x₀, x ∈ U₀ → IsSelfAdjoint (S x) := by
    let adjMap : (E →L[ℝ] E) → (E →L[ℝ] E) := ContinuousLinearMap.adjoint
    have hadj_cont : ContinuousAt adjMap 1 :=
      (ContinuousLinearMap.adjoint : (E →L[ℝ] E) ≃ₗᵢ⋆[ℝ] (E →L[ℝ] E)).continuous.continuousAt
    have hadj_mul (A₁ A₂ : E →L[ℝ] E) : adjMap (A₁ * A₂) = adjMap A₂ * adjMap A₁ :=
      ContinuousLinearMap.adjoint_comp A₁ A₂
    filter_upwards [hB_tendsto.eventually (TauCeti.eventually_sqrtNearOne_fixed hadj_cont hadj_mul)]
      with x hx hxU₀
    exact hx (isSelfAdjoint_adjoint_comp_sandwich J₀ (hP_self x hxU₀))
  have hS_unit_ev : ∀ᶠ x in 𝓝 x₀, IsUnit (S x) :=
    hS_ana_x₀.continuousAt.eventually (by rw [hS_x₀]; exact Units.isOpen.mem_nhds isUnit_one)
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U₀ ∧ AnalyticAt ℝ S x ∧ S x * S x = B x ∧
      IsSelfAdjoint (S x) ∧ IsUnit (S x) := by
    filter_upwards [hU₀_open.mem_nhds hx₀_U₀, hS_ana_x₀.eventually_analyticAt,
      hB_tendsto.eventually TauCeti.eventually_mul_self_sqrtNearOne,
      hS_self_ev, hS_unit_ev] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4 h1, h5⟩
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := eventually_nhds_iff.mp hev
  let K : X → (E →L[ℝ] E) := fun x ↦ Ring.inverse (S x)
  let W : X → (E →L[ℝ] H) := fun x ↦ (P x).comp (J₀.comp (K x))
  have hK_ana : AnalyticOnNhd ℝ K U := fun x hx ↦
    analyticAt_ringInverse_endo (hU_sub x hx).2.1 (hU_sub x hx).2.2.2.2
  have hW_ana : AnalyticOnNhd ℝ W U := fun x hx ↦
    analyticAt_clm_comp (hP_ana x (hU_sub x hx).1)
      (analyticAt_clm_comp analyticAt_const (hK_ana x hx))
  have hW_x₀ : W x₀ = J₀ := by
    have hK_x₀ : K x₀ = 1 := by dsimp only [K]; rw [hS_x₀, Ring.inverse_one]
    dsimp only [W]; rw [hK_x₀]; exact hPx₀_J₀
  refine ⟨U, W, hU_open, hx₀_U, fun x hx ↦ (hU_sub x hx).1, hW_ana, hW_x₀, fun x hx ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hxU₀, -, hSsq, hSself, hSunit⟩ := hU_sub x hx
    have hKself : (K x).adjoint = K x := by
      dsimp only [K]; rw [← ContinuousLinearMap.ringInverse_adjoint, hSself.adjoint_eq]
    have hWadj : (W x).adjoint = (K x).comp (J₀.adjoint.comp (P x)) := by
      dsimp only [W]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        (hP_self x hxU₀).adjoint_eq, hKself]
      rfl
    rw [hWadj]
    dsimp only [W]
    have hmid : ((K x).comp (J₀.adjoint.comp (P x))).comp ((P x).comp (J₀.comp (K x))) =
        K x * (B x * K x) := by
      ext1 e
      simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, B]
      have h1 : P x (P x (J₀ (K x e))) = P x (J₀ (K x e)) := by
        rw [← mul_apply_eq_comp, hP_idem x hxU₀]
      rw [h1]
    rw [hmid]
    exact endo_conj_inv_eq_one hSsq hSunit rfl
  · dsimp only [W]
    ext1 e
    simp only [ContinuousLinearMap.comp_apply]
    rw [← mul_apply_eq_comp, hP_idem x (hU_sub x hx).1]

/-- Polymorphic strict Fréchet derivative of an isometric sandwich `x ↦ (V x)† ∘ T x ∘ V x`
at a point `x₀` where `T x₀` acts as scalar `μ₀` on `range (V x₀)` and `(V x)† ∘ V x = 1` near `x₀`:
the derivative of `V` cancels identically, leaving `(V x₀)† ∘ DT[h] ∘ V x₀`. -/
private lemma hasStrictFDerivAt_isometric_sandwich {X E H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : X → (H →L[ℝ] H)} {DT : X →L[ℝ] (H →L[ℝ] H)}
    {V : X → (E →L[ℝ] H)} {DV : X →L[ℝ] (E →L[ℝ] H)}
    {x₀ : X} {μ₀ : ℝ}
    (hT : HasStrictFDerivAt T DT x₀) (hV : HasStrictFDerivAt V DV x₀)
    (hself : IsSelfAdjoint (T x₀))
    (heig : (T x₀).comp (V x₀) = μ₀ • V x₀)
    (hiso : (fun x ↦ (V x).adjoint.comp (V x)) =ᶠ[𝓝 x₀] fun _ ↦ 1) :
    HasStrictFDerivAt (fun x ↦ (V x).adjoint.comp ((T x).comp (V x)))
      ((ContinuousLinearMap.compL ℝ E H E (V x₀).adjoint).comp
        ((ContinuousLinearMap.compL ℝ E H H).flip (V x₀) |>.comp DT)) x₀ := by
  let adjCLM : (E →L[ℝ] H) →L[ℝ] (H →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint :
      (E →L[ℝ] H) ≃ₗᵢ⋆[ℝ] (H →L[ℝ] E)).toLinearIsometry.toContinuousLinearMap
  have hVadj : HasStrictFDerivAt (fun x ↦ (V x).adjoint) (adjCLM.comp DV) x₀ :=
    adjCLM.hasStrictFDerivAt.comp x₀ hV
  have hTV : HasStrictFDerivAt (fun x ↦ (T x).comp (V x))
      ((ContinuousLinearMap.compL ℝ E H H).precompR X (T x₀) DV +
        (ContinuousLinearMap.compL ℝ E H H).precompL X DT (V x₀)) x₀ :=
    (ContinuousLinearMap.compL ℝ E H H).hasStrictFDerivAt_of_bilinear hT hV
  have hsand := (ContinuousLinearMap.compL ℝ E H E).hasStrictFDerivAt_of_bilinear hVadj hTV
  have hiso_deriv : HasStrictFDerivAt (fun x ↦ (V x).adjoint.comp (V x))
      (0 : X →L[ℝ] (E →L[ℝ] E)) x₀ :=
    (hasStrictFDerivAt_const (1 : E →L[ℝ] E) x₀).congr_of_eventuallyEq hiso.symm
  have hiso_prod := (ContinuousLinearMap.compL ℝ E H E).hasStrictFDerivAt_of_bilinear hVadj hV
  have hiso_zero := hiso_prod.hasFDerivAt.unique hiso_deriv.hasFDerivAt
  have heig_adj : (V x₀).adjoint.comp (T x₀) = μ₀ • (V x₀).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint heig
    simpa [ContinuousLinearMap.adjoint_comp, hself.adjoint_eq] using h
  refine hsand.congr_fderiv ?_
  ext1 h
  ext1 e
  have hzero_h := congrArg (fun L : X →L[ℝ] (E →L[ℝ] E) ↦ L h e) hiso_zero
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, zero_apply] at hzero_h ⊢
  change (V x₀).adjoint (T x₀ (DV h e) + DT h (V x₀ e)) + (DV h).adjoint (T x₀ (V x₀ e)) =
    (V x₀).adjoint (DT h (V x₀ e))
  have hsum0 : (V x₀).adjoint (DV h e) + (DV h).adjoint (V x₀ e) = 0 := hzero_h
  have h1 : (V x₀).adjoint (T x₀ (DV h e)) = μ₀ • ((V x₀).adjoint (DV h e)) := by
    change ((V x₀).adjoint.comp (T x₀)) (DV h e) = _
    rw [heig_adj, smul_apply]
  have h2 : (DV h).adjoint (T x₀ (V x₀ e)) = μ₀ • ((DV h).adjoint (V x₀ e)) := by
    change (DV h).adjoint (((T x₀).comp (V x₀)) e) = _
    rw [heig, smul_apply, map_smul]
  rw [map_add, h1, h2]
  have hkill : μ₀ • ((V x₀).adjoint (DV h e)) + μ₀ • ((DV h).adjoint (V x₀ e)) = 0 := by
    rw [← smul_add, hsum0, smul_zero]
  calc
    μ₀ • (V x₀).adjoint (DV h e) + (V x₀).adjoint (DT h (V x₀ e)) +
        μ₀ • (DV h).adjoint (V x₀ e)
      = (μ₀ • (V x₀).adjoint (DV h e) + μ₀ • (DV h).adjoint (V x₀ e)) +
          (V x₀).adjoint (DT h (V x₀ e)) := by abel
    _ = (V x₀).adjoint (DT h (V x₀ e)) := by rw [hkill, zero_add]

end PolymorphicHelpers

section EuclideanMatrixHelpers

private noncomputable def euclideanEmbedCLM {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (w : Fin r → H) : EuclideanSpace ℝ (Fin r) →L[ℝ] H :=
  ∑ i : Fin r, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (w i)

private lemma euclideanEmbedCLM_apply {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (w : Fin r → H) (x : EuclideanSpace ℝ (Fin r)) :
    euclideanEmbedCLM w x = ∑ i : Fin r, x i • w i := by
  simp [euclideanEmbedCLM]

private lemma euclideanEmbedCLM_single {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (w : Fin r → H) (i : Fin r) :
    euclideanEmbedCLM w (EuclideanSpace.single i 1) = w i := by
  rw [euclideanEmbedCLM_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma euclideanCLM_ext_single {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L₁ L₂ : EuclideanSpace ℝ (Fin r) →L[ℝ] F}
    (h : ∀ i : Fin r, L₁ (EuclideanSpace.single i 1) = L₂ (EuclideanSpace.single i 1)) :
    L₁ = L₂ := by
  apply ContinuousLinearMap.coe_inj.mp
  refine (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.ext fun i ↦ ?_
  have hbi : (EuclideanSpace.basisFun (Fin r) ℝ).toBasis i = EuclideanSpace.single i 1 := by
    change (EuclideanSpace.basisFun (Fin r) ℝ) i = EuclideanSpace.single i 1
    simp [EuclideanSpace.basisFun_apply]
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, hbi, h i]

private lemma adjoint_comp_euclideanEmbedCLM {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {w : Fin r → H} (hw : Orthonormal ℝ w) :
    (euclideanEmbedCLM w).adjoint.comp (euclideanEmbedCLM w) = 1 := by
  ext1 x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self,
    euclideanEmbedCLM_apply, euclideanEmbedCLM_apply, hw.inner_sum x y Finset.univ,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

private noncomputable def toEuclideanMatrixCLM (r : ℕ) :
    (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap

private lemma toEuclideanMatrixCLM_apply {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    toEuclideanMatrixCLM r L = (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L :=
  rfl

private lemma euclideanCLM_symm_entry {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) (i j : Fin r) :
    (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L i j =
      ⟪EuclideanSpace.single i 1, L (EuclideanSpace.single j 1)⟫_ℝ := by
  set M := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L
  have hL : L = Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) M :=
    ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).apply_symm_apply L).symm
  rw [hL, EuclideanSpace.inner_single_left, map_one, one_mul, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj; simp [EuclideanSpace.single, hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma isHermitian_toEuclideanCLM_symm {r : ℕ}
    {L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)} (hself : IsSelfAdjoint L) :
    ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial, euclideanCLM_symm_entry, euclideanCLM_symm_entry]
  have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
  rw [real_inner_comm]
  exact hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma charpoly_toEuclideanCLM_symm_of_orthonormal_eigenbasis {r : ℕ}
    {L : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)}
    {e : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))} {d : Fin r → ℝ}
    (heig : ∀ i : Fin r, L (e i) = d i • e i) :
    ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L).charpoly =
      ∏ i : Fin r, (X - C (d i)) := by
  set M := (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm L
  have hL : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) M = L :=
    (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).apply_symm_apply L
  let U : Matrix (Fin r) (Fin r) ℝ :=
    (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.toMatrix e.toBasis
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin r) ℝ :=
    (EuclideanSpace.basisFun (Fin r) ℝ).toMatrix_orthonormalBasis_mem_unitary e
  have hU_unit : IsUnit U :=
    isUnit_iff_exists.mpr ⟨star U, Unitary.coe_mul_star_self ⟨U, hU_mem⟩,
      Unitary.coe_star_mul_self ⟨U, hU_mem⟩⟩
  have hU_col (j : Fin r) :
      Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) U (EuclideanSpace.single j 1) = e j := by
    ext k
    rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single j]
    · simp [U, Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.single]
    · intro i _ hij; simp [EuclideanSpace.single, hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hconj : M * U = U * Matrix.diagonal d := by
    apply (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).injective
    rw [map_mul, map_mul]
    refine euclideanCLM_ext_single fun j ↦ ?_
    change Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) M
        (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) U (EuclideanSpace.single j 1)) =
      Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) U
        (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (Matrix.diagonal d)
          (EuclideanSpace.single j 1))
    rw [hL, hU_col j, heig j]
    have hdiag : Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℝ) (Matrix.diagonal d)
        (EuclideanSpace.single j 1) = d j • EuclideanSpace.single j 1 := by
      ext k
      rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single j]
      · by_cases hjk : j = k <;> simp [EuclideanSpace.single, hjk, eq_comm]
      · intro i _ hij; simp [EuclideanSpace.single, hij]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hdiag, map_smul, hU_col j]
  have hdet : U.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det U |>.mp hU_unit).ne_zero
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet hconj, Matrix.charpoly_diagonal]

private lemma eigenvalues₀_rev_eq_of_charpoly_eq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsHermitian) {d : Fin r → ℝ} (hmono : Monotone d)
    (hchar : M.charpoly = ∏ i : Fin r, (X - C (d i))) (i : Fin r) :
    hM.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i.rev) = d i := by
  have hchar_diag : (Matrix.diagonal (fun k : Fin r ↦ d k.rev)).charpoly = M.charpoly := by
    rw [Matrix.charpoly_diagonal, hchar]
    exact Equiv.prod_comp Fin.revPerm (fun k ↦ X - C (d k))
  have hanti_d : Antitone (fun k : Fin r ↦ d k.rev) := fun a b hab ↦
    hmono (Fin.rev_le_rev.mpr hab)
  have hroots_M := hM.sort_roots_charpoly_eq_eigenvalues₀
  have hroots_D : ((Matrix.diagonal (fun k : Fin r ↦ d k.rev)).charpoly.roots.map RCLike.re).sort
      (· ≥ ·) = List.ofFn (fun k : Fin r ↦ d k.rev) := by
    have h1 : (Matrix.diagonal (fun k : Fin r ↦ d k.rev)).charpoly.roots =
        Multiset.map (RCLike.ofReal ∘ fun k : Fin r ↦ d k.rev) Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    simp_rw [h1, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti_d.sortedGE_ofFn
  rw [hchar_diag] at hroots_D
  have hlist_eq : List.ofFn hM.eigenvalues₀ = List.ofFn (fun k : Fin r ↦ d k.rev) :=
    hroots_M.symm.trans hroots_D
  have hget := congrArg (fun l : List ℝ ↦ l[i.rev.1]?) hlist_eq
  have hi_r : i.rev.1 < r := i.rev.2
  have hi_card : i.rev.1 < Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact hi_r
  simp only [List.getElem?_ofFn, hi_card, hi_r, ↓reduceDIte, Option.some.injEq] at hget
  have hidx : (⟨i.rev.1, hi_card⟩ : Fin (Fintype.card (Fin r))) =
      Fin.cast (Fintype.card_fin r).symm i.rev := rfl
  rw [← hidx, hget, Fin.rev_rev]

/-- Diagonalization of a reduced self-adjoint operator `W† ∘ T ∘ W` when `W` is an isometric
embedding into the range of the orthogonal projection `P` onto an `r`-dimensional orthonormal
`T`-eigenfamily `w_q`. -/
private lemma exists_orthonormalBasis_reduced_op {r : ℕ} (hr : 0 < r) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P T : H →L[ℝ] H} {W : EuclideanSpace ℝ (Fin r) →L[ℝ] H}
    {w_q : Fin r → H} {μ_q : Fin r → ℝ}
    (hW_iso : W.adjoint.comp W = 1) (hPW : P.comp W = W)
    (hw_ortho : Orthonormal ℝ w_q)
    (hJW_proj : ((euclideanEmbedCLM w_q).comp (euclideanEmbedCLM w_q).adjoint).comp P = P)
    (hTw : ∀ i : Fin r, T (w_q i) = μ_q i • w_q i)
    (hpos : ∀ i : Fin r, 0 < μ_q i) :
    IsUnit (W.adjoint.comp (T.comp W)) ∧
    ∃ e_q : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)),
      ∀ i : Fin r, (W.adjoint.comp (T.comp W)) (e_q i) = μ_q i • e_q i := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let Er := EuclideanSpace ℝ (Fin r)
  let JW : Er →L[ℝ] H := euclideanEmbedCLM w_q
  have hJW_iso : JW.adjoint.comp JW = 1 := adjoint_comp_euclideanEmbedCLM hw_ortho
  let Q : Er →L[ℝ] Er := W.adjoint.comp JW
  let Q' : Er →L[ℝ] Er := JW.adjoint.comp W
  have hJW_Q' : JW.comp Q' = W := by
    ext1 x
    have h1 := congrArg (fun L : H →L[ℝ] H ↦ L (W x)) hJW_proj
    have h2 := congrArg (fun L : Er →L[ℝ] H ↦ L x) hPW
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
    rw [h2] at h1
    exact h1
  have hQ_Q' : Q.comp Q' = 1 := by
    dsimp only [Q]; rw [ContinuousLinearMap.comp_assoc, hJW_Q', hW_iso]
  have hQ'_inv : Q'.comp Q = 1 := by
    have hinj : Function.Injective Q' := fun x y hxy ↦ by
      have h1 := congrArg Q hxy
      simpa [← ContinuousLinearMap.comp_apply Q Q', hQ_Q'] using h1
    have hsurj : Function.Surjective Q' := LinearMap.injective_iff_surjective.mp hinj
    ext1 x
    obtain ⟨z, rfl⟩ := hsurj x
    calc (Q'.comp Q) (Q' z) = Q' ((Q.comp Q') z) := rfl
      _ = Q' z := by rw [hQ_Q', one_apply_eq_self]
  have hWQ : W.comp Q = JW := by
    ext1 x
    have h1 := congrArg (fun L : Er →L[ℝ] H ↦ L (Q x)) hJW_Q'
    have h2 := congrArg (fun L : Er →L[ℝ] Er ↦ JW (L x)) hQ'_inv
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2 ⊢
    rw [← h1, h2]
  have hQ_iso : Q.adjoint.comp Q = 1 := by
    calc Q.adjoint.comp Q
        = (JW.adjoint.comp W).comp Q := by
            dsimp only [Q]
            rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      _ = JW.adjoint.comp (W.comp Q) := ContinuousLinearMap.comp_assoc _ _ _
      _ = JW.adjoint.comp JW := by rw [hWQ]
      _ = 1 := hJW_iso
  let e_std : OrthonormalBasis (Fin r) ℝ Er := EuclideanSpace.basisFun (Fin r) ℝ
  have hQ_on : Orthonormal ℝ (fun i ↦ Q (e_std i)) := by
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · have hsq : ‖Q (e_std i)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have h1 : ⟪Q (e_std i), Q (e_std i)⟫_ℝ = ⟪e_std i, (Q.adjoint.comp Q) (e_std i)⟫_ℝ := by
          rw [ContinuousLinearMap.comp_apply]
          exact (Q.adjoint_inner_right (e_std i) (Q (e_std i))).symm
        rw [h1, hQ_iso, one_apply_eq_self, real_inner_self_eq_norm_sq, e_std.orthonormal.1 i,
          one_pow]
      nlinarith [norm_nonneg (Q (e_std i))]
    · change ⟪Q (e_std i), Q (e_std j)⟫_ℝ = 0
      rw [← Q.adjoint_inner_right, ← ContinuousLinearMap.comp_apply Q.adjoint Q, hQ_iso,
        one_apply_eq_self]
      exact e_std.orthonormal.2 hij
  let e_bas : Module.Basis (Fin r) ℝ Er :=
    basisOfOrthonormalOfCardEqFinrank hQ_on (by rw [finrank_euclideanSpace, Fintype.card_fin])
  have he_bas_coe (i : Fin r) : e_bas i = Q (e_std i) := by
    exact congrFun (coe_basisOfOrthonormalOfCardEqFinrank hQ_on _) i
  let e_q : OrthonormalBasis (Fin r) ℝ Er :=
    e_bas.toOrthonormalBasis (by rwa [show (e_bas : Fin r → Er) = fun i ↦ Q (e_std i) from
      funext he_bas_coe])
  have hWe_q (i : Fin r) : W (e_q i) = w_q i := by
    have he : e_q i = Q (e_std i) := by
      rw [Module.Basis.coe_toOrthonormalBasis]; exact he_bas_coe i
    rw [he, ← ContinuousLinearMap.comp_apply W Q, hWQ]
    have hbi : e_std i = EuclideanSpace.single i 1 := by
      change EuclideanSpace.basisFun (Fin r) ℝ i = EuclideanSpace.single i 1
      simp [EuclideanSpace.basisFun_apply]
    rw [hbi, euclideanEmbedCLM_single]
  let R_red : Er →L[ℝ] Er := W.adjoint.comp (T.comp W)
  have hRe_q (i : Fin r) : R_red (e_q i) = μ_q i • e_q i := by
    dsimp only [R_red]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hWe_q i, hTw i, map_smul,
      ← hWe_q i, ← ContinuousLinearMap.comp_apply W.adjoint W, hW_iso, one_apply_eq_self]
  have hunit_R : IsUnit R_red := by
    let R_inv : Er →L[ℝ] Er :=
      ∑ i : Fin r, (μ_q i)⁻¹ • (innerSL ℝ (e_q i)).smulRight (e_q i)
    have hRinv_ei (i : Fin r) : R_inv (e_q i) = (μ_q i)⁻¹ • e_q i := by
      dsimp only [R_inv]
      rw [sum_apply, Finset.sum_eq_single i]
      · simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq, e_q.orthonormal.1 i, one_pow, one_smul]
      · intro j _ hji
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          e_q.orthonormal.2 hji, zero_smul, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    refine isUnit_iff_exists.mpr ⟨R_inv, ?_, ?_⟩
    · apply ContinuousLinearMap.coe_inj.mp
      refine e_q.toBasis.ext fun i ↦ ?_
      simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, mul_apply_eq_comp,
        one_apply_eq_self]
      rw [hRinv_ei i, map_smul, hRe_q i, smul_smul, inv_mul_cancel₀ (hpos i).ne', one_smul]
    · apply ContinuousLinearMap.coe_inj.mp
      refine e_q.toBasis.ext fun i ↦ ?_
      simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, mul_apply_eq_comp,
        one_apply_eq_self]
      rw [hRe_q i, map_smul, hRinv_ei i, smul_smul, mul_inv_cancel₀ (hpos i).ne', one_smul]
  exact ⟨hunit_R, e_q, hRe_q⟩

end EuclideanMatrixHelpers

section ClusterReduction

variable {V BEdge : Type*} [Fintype BEdge]

/-- Factored helper: at the base potential `q₀`, the cluster projection `P q₀` fixes the reference
frame `J₀` built from any `L²`-orthonormal weak `lam`-eigenbasis `ψ` of the isolated cluster. -/
private lemma clusterProjection_comp_refFrame_eq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2)
    {a r : ℕ} {lam : ℝ}
    (hgap_lo : a = 0 ∨ G.schrodingerEigval D α q₀ (a - 1) < lam)
    (hgap_hi : lam < G.schrodingerEigval D α q₀ (a + r))
    {ψ : Fin r → G.FormDomain D}
    (hψ_eig : ∀ (i : Fin r) (w : G.FormDomain D),
      G.schrodingerForm D α q₀ (ψ i) w =
        lam * ⟪FormDomain.toL2 (ψ i), FormDomain.toL2 w⟫_ℝ)
    {P₀ : G.GraphL2 →L[ℝ] G.GraphL2}
    (hself_P₀ : IsSelfAdjoint P₀)
    (hP₀_bn : ∀ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
      (∀ n, FormDomain.toL2 (eigvec n) = basis n) →
      (∀ n w, G.schrodingerForm D α q₀ (eigvec n) w =
        G.schrodingerEigval D α q₀ n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ) →
      ∀ n, P₀ (basis n) = if a ≤ n ∧ n < a + r then basis n else 0) :
    P₀.comp (euclideanEmbedCLM (fun i ↦ FormDomain.toL2 (ψ i))) =
      euclideanEmbedCLM (fun i ↦ FormDomain.toL2 (ψ i)) := by
  obtain ⟨basis₀, eigvec₀, hmono₀, -, hJ₀_b, heig₀⟩ := G.exists_schrodinger_eigenbasis D α q₀
  have hP₀_b := hP₀_bn basis₀ eigvec₀ hJ₀_b heig₀
  have hsymm_P₀ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself_P₀
  have hPq₀_ψ (i : Fin r) : P₀ (FormDomain.toL2 (ψ i)) = FormDomain.toL2 (ψ i) := by
    apply basis₀.repr.injective
    ext n
    have hcoord_out (hn : ¬ (a ≤ n ∧ n < a + r)) :
        basis₀.repr (FormDomain.toL2 (ψ i)) n = 0 := by
      have hne_eig : G.schrodingerEigval D α q₀ n ≠ lam := by
        rcases lt_or_ge n a with hlt | hge
        · have ha0 : a ≠ 0 := by omega
          exact ((hmono₀ (by omega : n ≤ a - 1)).trans_lt (hgap_lo.resolve_left ha0)).ne
        · exact (hgap_hi.trans_le (hmono₀ (not_lt.mp fun hlt' ↦ hn ⟨hge, hlt'⟩))).ne'
      have h1 := hψ_eig i (eigvec₀ n)
      have h2 := heig₀ n (ψ i)
      rw [G.schrodingerForm_symm, real_inner_comm] at h2
      rw [hJ₀_b n] at h1 h2
      have heq : (G.schrodingerEigval D α q₀ n - lam) *
          ⟪FormDomain.toL2 (ψ i), basis₀ n⟫_ℝ = 0 := by linarith
      rw [HilbertBasis.repr_apply_apply, real_inner_comm]
      exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne_eig)
    have hsym_n : ⟪basis₀ n, P₀ (FormDomain.toL2 (ψ i))⟫_ℝ =
        ⟪P₀ (basis₀ n), FormDomain.toL2 (ψ i)⟫_ℝ :=
      (hsymm_P₀ (basis₀ n) (FormDomain.toL2 (ψ i))).symm
    rw [HilbertBasis.repr_apply_apply, hsym_n, hP₀_b n]
    split_ifs with hin
    · rw [HilbertBasis.repr_apply_apply]
    · rw [inner_zero_left, hcoord_out hin]
  refine euclideanCLM_ext_single fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, euclideanEmbedCLM_single, hPq₀_ψ i]

/-- Factored helper: for any potential `q` with a self-adjoint cluster projection `P_q` onto the
`[a, a + r)` eigenmodes and an isometric frame `W_q` into `range P_q`, the reduced shifted
resolvent `W_q† ∘ R_c(q) ∘ W_q` is self-adjoint, invertible, and diagonalized in an orthonormal
basis with eigenvalues `(λ_{a+i}(q) + c)⁻¹`. -/
private lemma reduced_shiftedResolvent_diag [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) {c : ℝ} {q : G.GraphL2}
    {a r : ℕ} (hr : 0 < r)
    (hc_lt : G.schrodingerShift D α q < c)
    {P_q : G.GraphL2 →L[ℝ] G.GraphL2}
    {W_q : EuclideanSpace ℝ (Fin r) →L[ℝ] G.GraphL2}
    (hself_P : IsSelfAdjoint P_q)
    (hP_bn : ∀ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
      (∀ n, FormDomain.toL2 (eigvec n) = basis n) →
      (∀ n w, G.schrodingerForm D α q (eigvec n) w =
        G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ) →
      ∀ n, P_q (basis n) = if a ≤ n ∧ n < a + r then basis n else 0)
    (hW_iso : W_q.adjoint.comp W_q = 1) (hPW : P_q.comp W_q = W_q) :
    let R_red := W_q.adjoint.comp ((G.shiftedResolvent D α c q).comp W_q)
    IsSelfAdjoint R_red ∧ IsUnit R_red ∧
      ∃ e_q : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)),
        ∀ i : Fin r,
          R_red (e_q i) = (G.schrodingerEigval D α q (a + i.1) + c)⁻¹ • e_q i := by
  have hself_T : IsSelfAdjoint (G.shiftedResolvent D α c q) := by
    rw [G.shiftedResolvent_eq_schrodingerResolvent D α q hc_lt.le]
    exact G.isSelfAdjoint_schrodingerResolvent D α q hc_lt.le
  obtain ⟨basis_q, eigvec_q, -, -, hJ_q, heig_q⟩ := G.exists_schrodinger_eigenbasis D α q
  have hP_q := hP_bn basis_q eigvec_q hJ_q heig_q
  let w_q : Fin r → G.GraphL2 := fun i ↦ basis_q (a + i.1)
  have hw_ortho : Orthonormal ℝ w_q := by
    refine ⟨fun i ↦ basis_q.orthonormal.1 (a + i.1), fun {i j} hij ↦ ?_⟩
    exact basis_q.orthonormal.2 fun heq ↦ hij (Fin.ext (Nat.add_left_cancel heq))
  let JW : EuclideanSpace ℝ (Fin r) →L[ℝ] G.GraphL2 := euclideanEmbedCLM w_q
  have hJW_proj : (JW.comp JW.adjoint).comp P_q = P_q := by
    ext1 v
    apply basis_q.repr.injective
    ext n
    have hrepr_Pq (m : ℕ) : basis_q.repr (P_q v) m =
        if a ≤ m ∧ m < a + r then basis_q.repr v m else 0 := by
      have hsymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself_P
      have hsym_m : ⟪basis_q m, P_q v⟫_ℝ = ⟪P_q (basis_q m), v⟫_ℝ :=
        (hsymm (basis_q m) v).symm
      rw [HilbertBasis.repr_apply_apply, hsym_m, hP_q m]
      split_ifs
      · rw [HilbertBasis.repr_apply_apply]
      · simp
    have hJWa_coord (u : G.GraphL2) (i : Fin r) : (JW.adjoint u) i = ⟪w_q i, u⟫_ℝ := by
      have h1 := EuclideanSpace.inner_single_left i (1 : ℝ) (JW.adjoint u)
      rw [map_one, one_mul, ContinuousLinearMap.adjoint_inner_right,
        euclideanEmbedCLM_single] at h1
      exact h1.symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      euclideanEmbedCLM_apply w_q, map_sum, lp.coeFn_sum, Finset.sum_apply]
    have hterm (i : Fin r) :
        (basis_q.repr ((JW.adjoint (P_q v)) i • w_q i)) n =
          if a + i.1 = n then basis_q.repr v n else 0 := by
      rw [hJWa_coord, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change ⟪basis_q (a + i.1), P_q v⟫_ℝ * basis_q.repr (basis_q (a + i.1)) n = _
      rw [← HilbertBasis.repr_apply_apply, hrepr_Pq (a + i.1), HilbertBasis.repr_self]
      have hin : a ≤ a + i.1 ∧ a + i.1 < a + r := ⟨Nat.le_add_right a i.1, by omega⟩
      rw [ite_eq_left hin]
      by_cases heq : a + i.1 = n
      · subst heq; simp
      · simp [heq]
    simp_rw [hterm]
    by_cases hin : a ≤ n ∧ n < a + r
    · obtain ⟨han, hnr⟩ := hin
      let i₀ : Fin r := ⟨n - a, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · have hi₀ : a + i₀.1 = n := by dsimp [i₀]; omega
        simp [hi₀, han, hnr, hrepr_Pq n]
      · intro j _ hj
        have hne : a + j.1 ≠ n := fun h ↦ hj (Fin.ext (by dsimp [i₀]; omega))
        simp [hne]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    · rw [hrepr_Pq n, ite_eq_right hin, Finset.sum_eq_zero]
      intro j _
      have hne : a + j.1 ≠ n := fun h ↦ hin ⟨by omega, by omega⟩
      simp [hne]
  have hTw (i : Fin r) : G.shiftedResolvent D α c q (w_q i) =
      (G.schrodingerEigval D α q (a + i.1) + c)⁻¹ • w_q i := by
    dsimp only [w_q]
    rw [← hJ_q (a + i.1)]
    exact G.shiftedResolvent_apply_eigvec D α q hc_lt.le (heig_q (a + i.1))
  have hpos_μ (i : Fin r) : 0 < (G.schrodingerEigval D α q (a + i.1) + c)⁻¹ :=
    inv_pos.mpr (G.schrodingerEigval_add_shift_pos D α q hc_lt.le (a + i.1))
  exact ⟨isSelfAdjoint_adjoint_comp_sandwich W_q hself_T,
    exists_orthonormalBasis_reduced_op hr hW_iso hPW hw_ortho hJW_proj hTw hpos_μ⟩

/-- Factored helper: spectral identification of the inverted reduced operator
`A_op = Ring.inverse R_red - c • 1` as an `r × r` symmetric matrix with characteristic polynomial
`∏ i, (X - C (λ_{a+i}(q)))` and reversed sorted eigenvalues `λ_{a+i}(q)`. -/
private lemma clusterMatrix_spectral_of_reduced_diag [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) {c : ℝ} {q : G.GraphL2}
    {a r : ℕ} (hc_lt : G.schrodingerShift D α q < c)
    {R_red : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hself_R : IsSelfAdjoint R_red) (hunit_R : IsUnit R_red)
    {e_q : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))}
    (hRe_q : ∀ i : Fin r,
      R_red (e_q i) = (G.schrodingerEigval D α q (a + i.1) + c)⁻¹ • e_q i) :
    let A_q := toEuclideanMatrixCLM r (Ring.inverse R_red - c • 1)
    A_q.IsSymm ∧ ∃ hAq : A_q.IsHermitian,
      A_q.charpoly = ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1))) ∧
      ∀ i : Fin r,
        hAq.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i.rev) =
          G.schrodingerEigval D α q (a + i.1) := by
  let Er := EuclideanSpace ℝ (Fin r)
  let A_op : Er →L[ℝ] Er := Ring.inverse R_red - c • 1
  have hself_Aop : IsSelfAdjoint A_op := by
    rw [IsSelfAdjoint]
    dsimp only [A_op]
    rw [star_sub, ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.ringInverse_adjoint,
      hself_R.adjoint_eq, star_smul, star_trivial, star_one]
  have hAq_herm : (toEuclideanMatrixCLM r A_op).IsHermitian :=
    isHermitian_toEuclideanCLM_symm hself_Aop
  have hAq_symm : (toEuclideanMatrixCLM r A_op).IsSymm := by
    simpa [Matrix.IsSymm, Matrix.IsHermitian] using hAq_herm
  have hAop_eq (i : Fin r) : A_op (e_q i) = G.schrodingerEigval D α q (a + i.1) • e_q i := by
    obtain ⟨u, hu⟩ := hunit_R
    have hinv_u : Ring.inverse R_red = ((u⁻¹ : (Er →L[ℝ] Er)ˣ) : Er →L[ℝ] Er) := by
      rw [← hu, Ring.inverse_unit]
    have hpos := G.schrodingerEigval_add_shift_pos D α q hc_lt.le (a + i.1)
    have hinv_ei : Ring.inverse R_red (e_q i) =
        (G.schrodingerEigval D α q (a + i.1) + c) • e_q i := by
      rw [hinv_u]
      have hmul : (((u⁻¹ : (Er →L[ℝ] Er)ˣ) : Er →L[ℝ] Er) * (u : Er →L[ℝ] Er)) (e_q i) =
          e_q i := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self]
      rw [mul_apply_eq_comp, hu, hRe_q i, map_smul] at hmul
      calc (((u⁻¹ : (Er →L[ℝ] Er)ˣ) : Er →L[ℝ] Er)) (e_q i)
        _ = (G.schrodingerEigval D α q (a + i.1) + c) •
              ((G.schrodingerEigval D α q (a + i.1) + c)⁻¹ •
                (((u⁻¹ : (Er →L[ℝ] Er)ˣ) : Er →L[ℝ] Er)) (e_q i)) := by
              rw [smul_inv_smul₀ hpos.ne']
        _ = (G.schrodingerEigval D α q (a + i.1) + c) • e_q i := by rw [hmul]
    dsimp only [A_op]
    rw [sub_apply, hinv_ei, smul_apply, one_apply_eq_self, ← sub_smul, add_sub_cancel_right]
  have hchar : (toEuclideanMatrixCLM r A_op).charpoly =
      ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1))) :=
    charpoly_toEuclideanCLM_symm_of_orthonormal_eigenbasis hAop_eq
  have hmono_d : Monotone (fun i : Fin r ↦ G.schrodingerEigval D α q (a + i.1)) :=
    fun i j hij ↦ G.monotone_schrodingerEigval D α q (Nat.add_le_add_left hij a)
  exact ⟨hAq_symm, hAq_herm, hchar, eigenvalues₀_rev_eq_of_charpoly_eq hAq_herm hmono_d hchar⟩

/-- Factored helper: exact entrywise first-order interaction matrix formula
`M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ` for the derivative of the cluster matrix. -/
private lemma clusterMatrixDeriv_entry_eq [Finite V]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) {c : ℝ} {q₀ : G.GraphL2}
    {r : ℕ} {lam : ℝ} (hc₀_le : G.schrodingerShift D α q₀ ≤ c)
    {ψ : Fin r → G.FormDomain D}
    (hψ_eig : ∀ (i : Fin r) (w : G.FormDomain D),
      G.schrodingerForm D α q₀ (ψ i) w =
        lam * ⟪FormDomain.toL2 (ψ i), FormDomain.toL2 w⟫_ℝ)
    (hμ₀_ne : (lam + c)⁻¹ ≠ 0)
    {W₀ : EuclideanSpace ℝ (Fin r) →L[ℝ] G.GraphL2}
    (hW₀ : W₀ = euclideanEmbedCLM (fun i ↦ FormDomain.toL2 (ψ i)))
    (h : G.GraphL2) (i j : Fin r) :
    let Er := EuclideanSpace ℝ (Fin r)
    let μ₀ : ℝ := (lam + c)⁻¹
    let M : G.GraphL2 →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
      (toEuclideanMatrixCLM r).comp
        (((-ContinuousLinearMap.mulLeftRight ℝ (Er →L[ℝ] Er) (μ₀⁻¹ • 1) (μ₀⁻¹ • 1)).comp
          ((ContinuousLinearMap.compL ℝ Er G.GraphL2 Er W₀.adjoint).comp
            ((ContinuousLinearMap.compL ℝ Er G.GraphL2 G.GraphL2).flip W₀ |>.comp
              (G.shiftedResolventDeriv D α c q₀)))) - 0)
    M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ := by
  let Er := EuclideanSpace ℝ (Fin r)
  let μ₀ : ℝ := (lam + c)⁻¹
  let J₀ : Er →L[ℝ] G.GraphL2 := euclideanEmbedCLM (fun i ↦ FormDomain.toL2 (ψ i))
  dsimp only
  rw [ContinuousLinearMap.comp_apply, sub_zero, ContinuousLinearMap.comp_apply,
    toEuclideanMatrixCLM_apply, euclideanCLM_symm_entry]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, hW₀]
  rw [inner_neg_right, real_inner_smul_right, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, real_inner_smul_right,
    J₀.adjoint_inner_right, euclideanEmbedCLM_single _ i,
    euclideanEmbedCLM_single _ j, real_inner_comm, G.inner_shiftedResolventDeriv_apply]
  have hSi := G.shiftedSolutionMap_apply_eigvec D α q₀ hc₀_le (hψ_eig i)
  have hSj := G.shiftedSolutionMap_apply_eigvec D α q₀ hc₀_le (hψ_eig j)
  rw [hSj, hSi, FormDomain.mulToL2_smul_left, FormDomain.mulToL2_symm (ψ j) ((lam + c)⁻¹ • ψ i),
    FormDomain.mulToL2_smul_left, smul_smul, real_inner_smul_right,
    FormDomain.mulToL2_symm (ψ i) (ψ j)]
  have hlamc : lam + c ≠ 0 := fun h ↦ by simp [h] at hμ₀_ne
  simp only [inv_inv, mul_neg, neg_neg]
  calc (lam + c) * ((lam + c) * ((lam + c)⁻¹ * (lam + c)⁻¹ *
        ⟪h, FormDomain.mulToL2 (ψ j) (ψ i)⟫_ℝ))
      = ((lam + c) * (lam + c)⁻¹) * ((lam + c) * (lam + c)⁻¹) *
          ⟪h, FormDomain.mulToL2 (ψ j) (ψ i)⟫_ℝ := by ring
    _ = ⟪h, FormDomain.mulToL2 (ψ j) (ψ i)⟫_ℝ := by
        rw [mul_inv_cancel₀ hlamc, one_mul, one_mul]

/-- **Real-analytic Kato--Sz.-Nagy cluster frame and matrix reduction**: given an isolated
multiplicity-`r` eigenvalue cluster `[a, a + r)` (`0 < r`) of common value `lam` at `q₀` with
$L^2$-orthonormal weak `lam`-eigenbasis `ψ : Fin r → G.FormDomain D`, produces on an open
neighborhood `U` of `q₀` both the real-analytic isometric frame
`W : G.GraphL2 → (EuclideanSpace ℝ (Fin r) →L[ℝ] G.GraphL2)` into the cluster spectral subspace
`range (P q)` and the real-analytic `r × r` symmetric cluster matrix
`A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ` with `A q₀ = lam • 1` and
`D A(q₀)[h]_{ij} = ⟪h, ψ_i · ψ_j⟫_ℝ`. -/
theorem exists_analyticOnNhd_clusterFrameAndMatrix [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2)
    {a r : ℕ} (hr : 0 < r) {lam : ℝ}
    (hcluster : ∀ i : Fin r, G.schrodingerEigval D α q₀ (a + i.1) = lam)
    (hgap_lo : a = 0 ∨ G.schrodingerEigval D α q₀ (a - 1) < lam)
    (hgap_hi : lam < G.schrodingerEigval D α q₀ (a + r))
    {ψ : Fin r → G.FormDomain D}
    (hψ_ortho : Orthonormal ℝ (fun i ↦ FormDomain.toL2 (ψ i)))
    (hψ_eig : ∀ (i : Fin r) (w : G.FormDomain D),
      G.schrodingerForm D α q₀ (ψ i) w =
        lam * ⟪FormDomain.toL2 (ψ i), FormDomain.toL2 w⟫_ℝ) :
    ∃ (U : Set G.GraphL2) (P : G.GraphL2 → (G.GraphL2 →L[ℝ] G.GraphL2))
      (W : G.GraphL2 → (EuclideanSpace ℝ (Fin r) →L[ℝ] G.GraphL2))
      (A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ)
      (M : G.GraphL2 →L[ℝ] Matrix (Fin r) (Fin r) ℝ),
      IsOpen U ∧ q₀ ∈ U ∧ AnalyticOnNhd ℝ W U ∧ AnalyticOnNhd ℝ A U ∧
      (∀ i : Fin r, W q₀ (EuclideanSpace.single i 1) = FormDomain.toL2 (ψ i)) ∧
      A q₀ = lam • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      HasStrictFDerivAt A M q₀ ∧
      (∀ (h : G.GraphL2) (i j : Fin r), M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ) ∧
      ∀ q ∈ U,
        G.schrodingerShift D α q < G.schrodingerShift D α q₀ + 1 ∧
        (a = 0 ∨ G.schrodingerEigval D α q (a - 1) < G.schrodingerEigval D α q a) ∧
        G.schrodingerEigval D α q (a + r - 1) < G.schrodingerEigval D α q (a + r) ∧
        (W q).adjoint.comp (W q) = 1 ∧
        (P q).comp (W q) = W q ∧
        IsSelfAdjoint (P q) ∧
        (∀ (basis : HilbertBasis ℕ ℝ G.GraphL2) (eigvec : ℕ → G.FormDomain D),
          (∀ n, FormDomain.toL2 (eigvec n) = basis n) →
          (∀ n w, G.schrodingerForm D α q (eigvec n) w =
            G.schrodingerEigval D α q n * ⟪FormDomain.toL2 (eigvec n), FormDomain.toL2 w⟫_ℝ) →
          ∀ n, P q (basis n) = if a ≤ n ∧ n < a + r then basis n else 0) ∧
        (A q).IsSymm ∧
        ∃ hAq : (A q).IsHermitian,
          (A q).charpoly = ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1))) ∧
          ∀ i : Fin r,
            hAq.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i.rev) =
              G.schrodingerEigval D α q (a + i.1) := by
  let c := G.schrodingerShift D α q₀ + 1
  obtain ⟨U₀, P, hU₀_open, hq₀_U₀, hP_ana, hU₀_prop⟩ :=
    G.exists_analyticOnNhd_clusterProjection D α q₀ hr hcluster hgap_lo hgap_hi
  let Er := EuclideanSpace ℝ (Fin r)
  let J₀ : Er →L[ℝ] G.GraphL2 := euclideanEmbedCLM (fun i ↦ FormDomain.toL2 (ψ i))
  have hJ₀_iso : J₀.adjoint.comp J₀ = 1 := adjoint_comp_euclideanEmbedCLM hψ_ortho
  have hPq₀_J₀ : (P q₀).comp J₀ = J₀ :=
    clusterProjection_comp_refFrame_eq G D α q₀ hgap_lo hgap_hi hψ_eig
      (hU₀_prop q₀ hq₀_U₀).2.2.2.1 (hU₀_prop q₀ hq₀_U₀).2.2.2.2.2.2
  obtain ⟨U, W, hU_open, hq₀_U, hU_sub, hW_ana, hW_q₀, hUW_prop⟩ :=
    exists_analyticOnNhd_katoFrame hU₀_open hq₀_U₀ hP_ana hJ₀_iso hPq₀_J₀
      (fun q hq ↦ (hU₀_prop q hq).2.2.2.1) (fun q hq ↦ (hU₀_prop q hq).2.2.2.2.1)
  let T : G.GraphL2 → (G.GraphL2 →L[ℝ] G.GraphL2) := G.shiftedResolvent D α c
  let R_red : G.GraphL2 → (Er →L[ℝ] Er) := fun q ↦ (W q).adjoint.comp ((T q).comp (W q))
  have hc₀_lt : G.schrodingerShift D α q₀ < c := (hU₀_prop q₀ hq₀_U₀).1
  let μ₀ : ℝ := (lam + c)⁻¹
  have hμ₀_pos : 0 < μ₀ := by
    have hlam_a : G.schrodingerEigval D α q₀ a = lam := by simpa using hcluster ⟨0, hr⟩
    dsimp [μ₀]; rw [← hlam_a]
    exact inv_pos.mpr (G.schrodingerEigval_add_shift_pos D α q₀ hc₀_lt.le a)
  have hT_J₀ : (T q₀).comp J₀ = μ₀ • J₀ := by
    refine euclideanCLM_ext_single fun i ↦ ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply]
    dsimp only [J₀, T, μ₀]
    rw [euclideanEmbedCLM_single]
    exact G.shiftedResolvent_apply_eigvec D α q₀ hc₀_lt.le (hψ_eig i)
  have hR_red_q₀ : R_red q₀ = μ₀ • 1 := by
    dsimp only [R_red]; rw [hW_q₀, hT_J₀, ContinuousLinearMap.comp_smul, hJ₀_iso]
  have hR_red_ana : AnalyticOnNhd ℝ R_red U := fun q hq ↦
    analyticAt_clm_comp (analyticAt_adjoint_comp (hW_ana q hq))
      (analyticAt_clm_comp
        (G.analyticAt_shiftedResolvent D α q (hU₀_prop q (hU_sub hq)).1.le) (hW_ana q hq))
  have hcluster_diag (q : G.GraphL2) (hq : q ∈ U) :=
    reduced_shiftedResolvent_diag G D α hr (hU₀_prop q (hU_sub hq)).1
      (hU₀_prop q (hU_sub hq)).2.2.2.1 (hU₀_prop q (hU_sub hq)).2.2.2.2.2.2
      (hUW_prop q hq).1 (hUW_prop q hq).2
  let A_op : G.GraphL2 → (Er →L[ℝ] Er) := fun q ↦ Ring.inverse (R_red q) - c • 1
  let toMat := toEuclideanMatrixCLM r
  let A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ := fun q ↦ toMat (A_op q)
  have hA_op_ana : AnalyticOnNhd ℝ A_op U := fun q hq ↦
    (analyticAt_ringInverse_endo (hR_red_ana q hq) (hcluster_diag q hq).2.1).sub analyticAt_const
  have hA_ana : AnalyticOnNhd ℝ A U := fun q hq ↦ (toMat.analyticAt _).comp (hA_op_ana q hq)
  let u_μ₀ : (Er →L[ℝ] Er)ˣ :=
    { val := μ₀ • 1
      inv := μ₀⁻¹ • 1
      val_inv := by rw [smul_mul_smul_comm, mul_inv_cancel₀ hμ₀_pos.ne', one_mul, one_smul]
      inv_val := by rw [smul_mul_smul_comm, inv_mul_cancel₀ hμ₀_pos.ne', one_mul, one_smul] }
  have hA_q₀ : A q₀ = lam • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hinv_μ₀ : Ring.inverse (μ₀ • (1 : Er →L[ℝ] Er)) = μ₀⁻¹ • (1 : Er →L[ℝ] Er) :=
      Ring.inverse_unit u_μ₀
    have hA_op_q₀ : A_op q₀ = lam • 1 := by
      dsimp only [A_op]; rw [hR_red_q₀, hinv_μ₀]
      dsimp only [μ₀]; rw [inv_inv, ← sub_smul, add_sub_cancel_right]
    dsimp only [A, toMat]
    rw [hA_op_q₀, map_smul, toEuclideanMatrixCLM_apply]
    simp
  have hself_Tq₀ : IsSelfAdjoint (T q₀) := by
    dsimp only [T]
    rw [G.shiftedResolvent_eq_schrodingerResolvent D α q₀ hc₀_lt.le]
    exact G.isSelfAdjoint_schrodingerResolvent D α q₀ hc₀_lt.le
  have heig_Wq₀ : (T q₀).comp (W q₀) = μ₀ • W q₀ := by rw [hW_q₀, hT_J₀]
  have hiso_ev : (fun q ↦ (W q).adjoint.comp (W q)) =ᶠ[𝓝 q₀] fun _ ↦ 1 := by
    filter_upwards [hU_open.mem_nhds hq₀_U] with q hq
    exact (hUW_prop q hq).1
  have hR_red_deriv :=
    hasStrictFDerivAt_isometric_sandwich
      (G.hasStrictFDerivAt_shiftedResolvent D α q₀ hc₀_lt.le)
      (hW_ana q₀ hq₀_U).hasStrictFDerivAt hself_Tq₀ heig_Wq₀ hiso_ev
  have hinv_R_deriv : HasStrictFDerivAt (Ring.inverse : (Er →L[ℝ] Er) → (Er →L[ℝ] Er))
      (-ContinuousLinearMap.mulLeftRight ℝ (Er →L[ℝ] Er) (μ₀⁻¹ • 1) (μ₀⁻¹ • 1)) (R_red q₀) := by
    have hu : (u_μ₀ : Er →L[ℝ] Er) = R_red q₀ := hR_red_q₀.symm
    rw [← hu]
    exact hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (R := Er →L[ℝ] Er) u_μ₀
  have hA_op_deriv := (hinv_R_deriv.comp q₀ hR_red_deriv).sub (hasStrictFDerivAt_const (c • 1) q₀)
  let M : G.GraphL2 →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    toMat.comp (((-ContinuousLinearMap.mulLeftRight ℝ (Er →L[ℝ] Er) (μ₀⁻¹ • 1) (μ₀⁻¹ • 1)).comp
      ((ContinuousLinearMap.compL ℝ Er G.GraphL2 Er (W q₀).adjoint).comp
        ((ContinuousLinearMap.compL ℝ Er G.GraphL2 G.GraphL2).flip (W q₀) |>.comp
          (G.shiftedResolventDeriv D α c q₀)))) - 0)
  have hA_deriv : HasStrictFDerivAt A M q₀ := toMat.hasStrictFDerivAt.comp q₀ hA_op_deriv
  have hM_entry (h : G.GraphL2) (i j : Fin r) :
      M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ :=
    clusterMatrixDeriv_entry_eq G D α hc₀_lt.le hψ_eig hμ₀_pos.ne' hW_q₀ h i j
  have hWq₀_single (i : Fin r) : W q₀ (EuclideanSpace.single i 1) = FormDomain.toL2 (ψ i) := by
    rw [hW_q₀]; exact euclideanEmbedCLM_single _ i
  refine ⟨U, P, W, A, M, hU_open, hq₀_U, hW_ana, hA_ana, hWq₀_single, hA_q₀, hA_deriv, hM_entry,
    fun q hq ↦ ?_⟩
  obtain ⟨hc_lt, hlo_q, hhi_q, hself_P, -, -, hP_bn⟩ := hU₀_prop q (hU_sub hq)
  obtain ⟨hself_R, hunit_R, e_q, hRe_q⟩ := hcluster_diag q hq
  obtain ⟨hAq_symm, hAq_herm, hchar, heig_rev⟩ :=
    clusterMatrix_spectral_of_reduced_diag G D α hc_lt hself_R hunit_R hRe_q
  exact ⟨hc_lt, hlo_q, hhi_q, (hUW_prop q hq).1, (hUW_prop q hq).2, hself_P, hP_bn, hAq_symm,
    hAq_herm, hchar, heig_rev⟩

/-- **Real-analytic multiplicity-`r` cluster matrix reduction**: if `q₀` has an isolated eigenvalue
cluster `[a, a + r)` (`0 < r`) of common value `lam` and `ψ : Fin r → G.FormDomain D` is any
real $L^2$-orthonormal weak `lam`-eigenbasis of the cluster at `q₀`, then on an open neighborhood
`U` of `q₀` there exists a real-analytic symmetric matrix family
`A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ` such that:
- `A q₀ = lam • 1`,
- `HasStrictFDerivAt A M q₀` where `M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ`,
- for every `q ∈ U`, `(A q).IsSymm`, `(A q).IsHermitian`, the cluster remains separated from
  `a - 1` and `a + r`,
  `(A q).charpoly = ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1)))`,
  and the decreasingly sorted eigenvalues of `A q` match `λ_{a+i}(q)` in reverse order. -/
theorem exists_analyticOnNhd_clusterMatrix [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) (α : V → ℝ) (q₀ : G.GraphL2)
    {a r : ℕ} (hr : 0 < r) {lam : ℝ}
    (hcluster : ∀ i : Fin r, G.schrodingerEigval D α q₀ (a + i.1) = lam)
    (hgap_lo : a = 0 ∨ G.schrodingerEigval D α q₀ (a - 1) < lam)
    (hgap_hi : lam < G.schrodingerEigval D α q₀ (a + r))
    {ψ : Fin r → G.FormDomain D}
    (hψ_ortho : Orthonormal ℝ (fun i ↦ FormDomain.toL2 (ψ i)))
    (hψ_eig : ∀ (i : Fin r) (w : G.FormDomain D),
      G.schrodingerForm D α q₀ (ψ i) w =
        lam * ⟪FormDomain.toL2 (ψ i), FormDomain.toL2 w⟫_ℝ) :
    ∃ (U : Set G.GraphL2) (A : G.GraphL2 → Matrix (Fin r) (Fin r) ℝ)
      (M : G.GraphL2 →L[ℝ] Matrix (Fin r) (Fin r) ℝ),
      IsOpen U ∧ q₀ ∈ U ∧ AnalyticOnNhd ℝ A U ∧
      A q₀ = lam • (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      HasStrictFDerivAt A M q₀ ∧
      (∀ (h : G.GraphL2) (i j : Fin r), M h i j = ⟪h, FormDomain.mulToL2 (ψ i) (ψ j)⟫_ℝ) ∧
      ∀ q ∈ U,
        (a = 0 ∨ G.schrodingerEigval D α q (a - 1) < G.schrodingerEigval D α q a) ∧
        G.schrodingerEigval D α q (a + r - 1) < G.schrodingerEigval D α q (a + r) ∧
        (A q).IsSymm ∧
        ∃ hAq : (A q).IsHermitian,
          (A q).charpoly = ∏ i : Fin r, (X - C (G.schrodingerEigval D α q (a + i.1))) ∧
          ∀ i : Fin r,
            hAq.eigenvalues₀ (Fin.cast (Fintype.card_fin r).symm i.rev) =
              G.schrodingerEigval D α q (a + i.1) := by
  obtain ⟨U, _, _, A, M, hU_open, hq₀_U, _, hA_ana, _, hA_q₀, hA_deriv, hM_entry, hU_prop⟩ :=
    G.exists_analyticOnNhd_clusterFrameAndMatrix D α q₀ hr hcluster hgap_lo hgap_hi hψ_ortho hψ_eig
  refine ⟨U, A, M, hU_open, hq₀_U, hA_ana, hA_q₀, hA_deriv, hM_entry, fun q hq ↦ ?_⟩
  obtain ⟨_, hlo, hhi, _, _, _, _, hsymm, hherm⟩ := hU_prop q hq
  exact ⟨hlo, hhi, hsymm, hherm⟩

end ClusterReduction

end MetricGraph
