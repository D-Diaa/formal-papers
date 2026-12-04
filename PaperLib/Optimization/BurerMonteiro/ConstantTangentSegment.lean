module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.BurerMonteiro.GlobalOptimality
public import PaperLib.Optimization.Conic.SymmetricConeVolumes

import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Embedded Submanifolds and Constant-Tangent Segments for Burer–Monteiro Factorizations

Smooth embedded submanifold structure of regular Burer–Monteiro search spaces and existence of
constant-tangent segments on the fixed-rank semidefinite locus above the Barvinok–Pataki threshold
`p * (p + 1) / 2 > |κ|`.

## Main declarations

- `Optimization.frobeniusMatrixTopology`,
  `Optimization.bmManifold_isEmbeddedSubmanifold_of_card_le`,
  `Optimization.submanifoldTangentSubspace_bmManifold_eq`,
  `Optimization.bmManifold_isEmbeddedSubmanifold`,
  `Optimization.bmManifold_isEmbeddedSubmanifold_of_nonempty`.
- `Optimization.exists_fullColRank_factor_of_posSemidef`,
  `Optimization.sdpRankTangent`,
  `Optimization.exists_constant_tangent_segment_of_triangle_gt`.
-/

@[expose] public section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius

namespace Optimization

/-- Frobenius-norm topology on finite real matrices (definitionally equal to the entrywise
product topology). -/
@[instance_reducible]
noncomputable def frobeniusMatrixTopology (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)).toUniformSpace
    |>.toTopologicalSpace

/-- Local Frobenius-norm topological space instance on finite real matrices. -/
noncomputable local instance (priority := 2000) instTopologicalSpaceMatrixFrobenius
    (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  frobeniusMatrixTopology m n

/-! ### 1. Smooth Embedded Submanifold Bridge -/

section EmbeddedSubmanifoldBridge

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

private noncomputable def matEntryCLM (i : ι) (r : τ) : Matrix ι τ ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Y ↦ Y i r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun Y ↦ by change ‖Y i r‖ ≤ 1 * ‖Y‖; rw [one_mul]; exact norm_apply_le_frobenius_norm Y i r)

/-- Norm bound `‖sdpLinearMap A (Y₁ * Y₂ᵀ)‖ ≤ (∑ k, ‖A k‖) * ‖Y₁‖ * ‖Y₂‖` in Frobenius norm. -/
theorem norm_sdpLinearMap_mul_transpose_le (A : κ → Matrix ι ι ℝ) (Y₁ Y₂ : Matrix ι τ ℝ) :
    ‖sdpLinearMap A (Y₁ * Y₂ᵀ)‖ ≤ (∑ k : κ, ‖A k‖) * ‖Y₁‖ * ‖Y₂‖ := by
  have hsum_nn : 0 ≤ ∑ k : κ, ‖A k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hsum_nn (norm_nonneg Y₁))
    (norm_nonneg Y₂))).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, sdpLinearMap_apply]
  have htr : |(A k * (Y₁ * Y₂ᵀ)).trace| ≤ ‖A k‖ * ‖Y₁ * Y₂ᵀ‖ := by
    rw [show (A k * (Y₁ * Y₂ᵀ)).trace = ⟪(A k)ᵀ, Y₁ * Y₂ᵀ⟫_ℝ by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [frobenius_norm_transpose])
  have hmul : ‖Y₁ * Y₂ᵀ‖ ≤ ‖Y₁‖ * ‖Y₂‖ :=
    (Matrix.frobenius_norm_mul Y₁ Y₂ᵀ).trans_eq (by rw [frobenius_norm_transpose])
  have hAk : ‖A k‖ ≤ ∑ j : κ, ‖A j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (A j)) (Finset.mem_univ k)
  exact htr.trans ((mul_le_mul hAk hmul (norm_nonneg _) hsum_nn).trans_eq (mul_assoc _ _ _).symm)

private lemma contDiff_bmQuadMap (A : κ → Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (fun Y : Matrix ι τ ℝ ↦ sdpLinearMap A (Y * Yᵀ)) := by
  refine contDiff_pi.mpr fun k ↦ ?_
  have hfn : (fun Y : Matrix ι τ ℝ ↦ sdpLinearMap A (Y * Yᵀ) k) =
      fun Y ↦ ∑ i : ι, ∑ j : ι, A k i j * ∑ r : τ, matEntryCLM j r Y * matEntryCLM i r Y := by
    ext Y; simp only [sdpLinearMap_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      transpose_apply]; rfl
  rw [hfn]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul (ContDiff.sum fun r _ ↦
      (matEntryCLM j r).contDiff.mul (matEntryCLM i r).contDiff)

private noncomputable def bmQuadFDeriv (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    Matrix ι τ ℝ →L[ℝ] (κ → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun V ↦ sdpLinearMap A (V * Yᵀ + Y * Vᵀ)
      map_add' := fun V₁ V₂ ↦ by
        rw [Matrix.add_mul, transpose_add, Matrix.mul_add, add_add_add_comm, sdpLinearMap_add]
      map_smul' := fun c V ↦ by
        change sdpLinearMap A ((c • V) * Yᵀ + Y * (c • V)ᵀ) = c • sdpLinearMap A (V * Yᵀ + Y * Vᵀ)
        rw [Matrix.smul_mul, transpose_smul, Matrix.mul_smul, ← smul_add, sdpLinearMap_smul] }
    (2 * (∑ k : κ, ‖A k‖) * ‖Y‖) fun V ↦ by
      change ‖sdpLinearMap A (V * Yᵀ + Y * Vᵀ)‖ ≤ (2 * ∑ k : κ, ‖A k‖) * ‖Y‖ * ‖V‖
      rw [sdpLinearMap_add]
      linarith [norm_sdpLinearMap_mul_transpose_le A V Y, norm_sdpLinearMap_mul_transpose_le A Y V,
        norm_add_le (sdpLinearMap A (V * Yᵀ)) (sdpLinearMap A (Y * Vᵀ))]

private lemma hasFDerivAt_bmQuadMap (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    HasFDerivAt (fun Z : Matrix ι τ ℝ ↦ sdpLinearMap A (Z * Zᵀ)) (bmQuadFDeriv A Y) Y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun H : Matrix ι τ ℝ ↦ sdpLinearMap A ((Y + H) * (Y + H)ᵀ) -
        sdpLinearMap A (Y * Yᵀ) - bmQuadFDeriv A Y H) = fun H ↦ sdpLinearMap A (H * Hᵀ) := by
    ext H : 1
    have hexp : (Y + H) * (Y + H)ᵀ = Y * Yᵀ + (H * Yᵀ + Y * Hᵀ) + H * Hᵀ := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    change sdpLinearMap A ((Y + H) * (Y + H)ᵀ) - sdpLinearMap A (Y * Yᵀ) -
      sdpLinearMap A (H * Yᵀ + Y * Hᵀ) = sdpLinearMap A (H * Hᵀ)
    rw [hexp, sdpLinearMap_add, sdpLinearMap_add]; abel
  rw [hrem]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let K : ℝ := (∑ k : κ, ‖A k‖) + 1
  have hK_pos : 0 < K := by
    dsimp [K]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k)]
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix ι τ ℝ) (div_pos hε hK_pos)] with H hH
  rw [mem_ball_zero_iff] at hH
  have hleK : (∑ k : κ, ‖A k‖) ≤ K := by dsimp [K]; linarith
  have h1 : (∑ k : κ, ‖A k‖) * ‖H‖ ≤ K * (ε / K) :=
    (mul_le_mul_of_nonneg_right hleK (norm_nonneg H)).trans
      (mul_le_mul_of_nonneg_left hH.le hK_pos.le)
  rw [mul_div_cancel₀ _ hK_pos.ne'] at h1
  exact (norm_sdpLinearMap_mul_transpose_le A H H).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg H))

private lemma isRegularValue_bmQuadMap {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    {b : κ → ℝ} (hreg : IsRegularBMManifold A b τ) :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix ι τ ℝ) 𝓘(ℝ, κ → ℝ)
      (fun Y : Matrix ι τ ℝ ↦ sdpLinearMap A (Y * Yᵀ)) b := by
  classical
  rw [TauCeti.isRegularValue_iff]
  intro Y hY
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_bmQuadMap A Y).fderiv]
  intro u
  have hG_pd := (isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp (hreg Y hY)
  have hG_unit : IsUnit (bmGramMatrix A Y).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  let w_u : κ → ℝ := (bmGramMatrix A Y)⁻¹ *ᵥ u
  refine ⟨(1 / 2 : ℝ) • bmNormalMap A Y w_u, ?_⟩
  change sdpLinearMap A (((1 / 2 : ℝ) • bmNormalMap A Y w_u) * Yᵀ +
    Y * ((1 / 2 : ℝ) • bmNormalMap A Y w_u)ᵀ) = u
  have ht : (((1 / 2 : ℝ) • bmNormalMap A Y w_u) * Yᵀ)ᵀ =
      Y * ((1 / 2 : ℝ) • bmNormalMap A Y w_u)ᵀ := by rw [transpose_mul, transpose_transpose]
  rw [← ht, sdpLinearMap_add, sdpLinearMap_transpose hA, ← two_smul ℝ,
    Matrix.smul_mul, sdpLinearMap_smul, bmNormalMap_apply, Matrix.mul_assoc,
    ← (bmGramMatrix_quad_and_mulVec hA Y w_u).2, mulVec_mulVec, mul_nonsing_inv _ hG_unit,
    one_mulVec, smul_smul]
  norm_num

/-- **Smooth embedded submanifold structure of regular Burer–Monteiro search spaces**: when every
$A_k$ is symmetric, `IsRegularBMManifold A b τ` holds, and $|\kappa| \le |\iota| \cdot |\tau|$,
`bmManifold A b τ` is a $C^\infty$ embedded submanifold of `Matrix ι τ ℝ` of dimension
$|\iota| \cdot |\tau| - |\kappa|$. -/
theorem bmManifold_isEmbeddedSubmanifold_of_card_le {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    (hA : ∀ k, (A k).IsSymm) (hreg : IsRegularBMManifold A b τ)
    (hdim : Fintype.card κ ≤ Fintype.card ι * Fintype.card τ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix ι τ ℝ) ⊤
      (Fintype.card ι * Fintype.card τ - Fintype.card κ) (bmManifold A b τ) := by
  let f : Matrix ι τ ℝ → (κ → ℝ) := fun Y ↦ sdpLinearMap A (Y * Yᵀ)
  have hf : ContMDiff 𝓘(ℝ, Matrix ι τ ℝ) 𝓘(ℝ, κ → ℝ) ⊤ f :=
    (contDiff_bmQuadMap A).contMDiff
  have hc : (𝓘(ℝ, κ → ℝ)).IsInteriorPoint b := BoundarylessManifold.isInteriorPoint
  have hfin_E : Module.finrank ℝ (Matrix ι τ ℝ) = Fintype.card ι * Fintype.card τ := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  have hfin_F : Module.finrank ℝ (κ → ℝ) = Fintype.card κ := Module.finrank_pi ℝ
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (hr := le_top) hf hc
    (isRegularValue_bmQuadMap hA hreg) (by rw [hfin_E, hfin_F]; exact hdim)
  rwa [hfin_E, hfin_F] at hsub

omit [Fintype κ] in
/-- At every feasible point $Y \in \mathrm{bmManifold}\;A\;b\;\tau$ of a regular Burer–Monteiro
manifold with symmetric $A_k$, the intrinsic submanifold tangent subspace
`Manifold.submanifoldTangentSubspace` coincides with `bmLinearizedTangent A Y`. -/
theorem submanifoldTangentSubspace_bmManifold_eq [Finite κ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    (hA : ∀ k, (A k).IsSymm) (hreg : IsRegularBMManifold A b τ)
    {Y : Matrix ι τ ℝ} (hY : Y ∈ bmManifold A b τ) :
    Submodule.map (NormedSpace.fromTangentSpace Y).toLinearMap
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix ι τ ℝ) (bmManifold A b τ) Y) =
      bmLinearizedTangent A Y := by
  cases nonempty_fintype κ
  let f : Matrix ι τ ℝ → (κ → ℝ) := fun Z ↦ sdpLinearMap A (Z * Zᵀ)
  have hf : ContMDiff 𝓘(ℝ, Matrix ι τ ℝ) 𝓘(ℝ, κ → ℝ) ⊤ f :=
    (contDiff_bmQuadMap A).contMDiff
  have hc : (𝓘(ℝ, κ → ℝ)).IsInteriorPoint b := BoundarylessManifold.isInteriorPoint
  have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue (hr := le_top) hf hc
    (isRegularValue_bmQuadMap hA hreg) hY
  have hdf : fderiv ℝ f Y = bmQuadFDeriv A Y := (hasFDerivAt_bmQuadMap A Y).fderiv
  change Submodule.map (NormedSpace.fromTangentSpace Y).toLinearMap
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix ι τ ℝ) (f ⁻¹' {b}) Y) = _
  rw [hker]
  ext V
  rw [Submodule.mem_map]
  refine ⟨fun ⟨v, hv, hvV⟩ ↦ ?_, fun hV ↦ ⟨(NormedSpace.fromTangentSpace Y).symm V, ?_, by simp⟩⟩
  · subst hvV
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv, hdf] at hv
    have hbV : bmQuadFDeriv A Y (NormedSpace.fromTangentSpace Y v) = 0 := by
      simpa using congr_arg (NormedSpace.fromTangentSpace (f Y)) hv
    exact mem_bmLinearizedTangent_iff.mpr hbV
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_eq_fderiv, hdf]
    have hbV : bmQuadFDeriv A Y V = 0 := mem_bmLinearizedTangent_iff.mp hV
    simp [hbV]

/-- **Smooth embedded submanifold theorem on `Matrix (Fin n) (Fin p) ℝ`**: for $m \le n p$,
symmetric $A_k$, and `IsRegularBMManifold A b (Fin p)`, `bmManifold A b (Fin p)` is a $C^\infty$
embedded submanifold of `Matrix (Fin n) (Fin p) ℝ` of dimension $n p - m$. -/
theorem bmManifold_isEmbeddedSubmanifold {n m p : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ k, (A k).IsSymm) (hreg : IsRegularBMManifold A b (Fin p)) (hm : m ≤ n * p) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin p) ℝ) ⊤ (n * p - m)
      (bmManifold A b (Fin p)) := by
  simpa only [Fintype.card_fin] using
    bmManifold_isEmbeddedSubmanifold_of_card_le hA hreg (by simpa using hm)

/-- Nonempty regular Burer–Monteiro manifolds on `Matrix (Fin n) (Fin p) ℝ` automatically satisfy
$m \le n p$ and form $C^\infty$ embedded submanifolds of dimension $n p - m$. -/
theorem bmManifold_isEmbeddedSubmanifold_of_nonempty {n m p : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ k, (A k).IsSymm) (hreg : IsRegularBMManifold A b (Fin p))
    (hne : (bmManifold A b (Fin p)).Nonempty) :
    m ≤ n * p ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin n) (Fin p) ℝ) ⊤ (n * p - m)
        (bmManifold A b (Fin p)) := by
  obtain ⟨Y₀, hY₀⟩ := hne
  have hdim := finrank_bmLinearizedTangent_add_card hA (hreg Y₀ hY₀)
  simp only [Fintype.card_fin] at hdim
  have hm : m ≤ n * p := by omega
  exact ⟨hm, bmManifold_isEmbeddedSubmanifold hA hreg hm⟩

end EmbeddedSubmanifoldBridge

/-! ### 2. Spectral Factorization and Constant-Tangent-Space Segment Theorem -/

section ConstantTangentSegment

/-- Spectral full-column-rank Gram factorization of a positive semidefinite real matrix `X` of rank
`r`: `X = U * Uᵀ` with `L * U = 1`, `(Uᵀ * U).PosDef`, and
`range U.mulVecLin = range X.mulVecLin`. -/
theorem exists_fullColRank_factor_of_posSemidef {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {r : ℕ} (hr : X.rank = r) :
    ∃ (U : Matrix ι (Fin r) ℝ) (L : Matrix (Fin r) ι ℝ),
      U * Uᵀ = X ∧ L * U = 1 ∧ (Uᵀ * U).PosDef ∧
      LinearMap.range U.mulVecLin = LinearMap.range X.mulVecLin := by
  classical
  have hH : X.IsHermitian := hX.isHermitian
  let V : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hVT_V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hH.eigenvectorUnitary.prop
  have hV_VT : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hH.eigenvectorUnitary.prop
  let ev : ι → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal ev * Vᵀ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using hH.spectral_theorem
  have hev_nn : ∀ i : ι, 0 ≤ ev i := fun i ↦ hX.eigenvalues_nonneg i
  let P := {i : ι // 0 < ev i}
  have hcard_P : Fintype.card P = r := by
    have hunitV : IsUnit V.det := by
      have hd := congr_arg Matrix.det hV_VT
      rw [det_mul, det_transpose, det_one] at hd
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ zero_ne_one (by rw [h0, mul_zero] at hd; exact hd)
    have hunitVT : IsUnit Vᵀ.det := by rw [det_transpose]; exact hunitV
    rw [← hr, hspec, rank_mul_eq_left_of_isUnit_det Vᵀ _ hunitVT,
      rank_mul_eq_right_of_isUnit_det V _ hunitV, rank_diagonal]
    exact Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.ne'⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_ne (hev_nn i) hi.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eP : Fin r ≃ P := (Fintype.equivFinOfCardEq hcard_P).symm
  let U : Matrix ι (Fin r) ℝ := Matrix.of fun i q ↦ V i (eP q).1 * Real.sqrt (ev (eP q).1)
  have hU_UT : U * Uᵀ = X := by
    have hVd : V * diagonal ev = Matrix.of fun i x ↦ V i x * ev x := by ext i x; simp [mul_diagonal]
    rw [hspec, hVd]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply]
    have hsumP : (∑ q : Fin r,
          V i (eP q).1 * Real.sqrt (ev (eP q).1) * (V j (eP q).1 * Real.sqrt (ev (eP q).1))) =
        ∑ p : P, V i p.1 * ev p.1 * V j p.1 := by
      rw [← eP.sum_comp (fun p : P ↦ V i p.1 * ev p.1 * V j p.1)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      calc V i (eP q).1 * Real.sqrt (ev (eP q).1) * (V j (eP q).1 * Real.sqrt (ev (eP q).1))
          = V i (eP q).1 * (Real.sqrt (ev (eP q).1) * Real.sqrt (ev (eP q).1)) *
              V j (eP q).1 := by ring
        _ = V i (eP q).1 * ev (eP q).1 * V j (eP q).1 := by rw [Real.mul_self_sqrt (hev_nn _)]
    rw [hsumP, ← Finset.sum_subtype {x : ι | 0 < ev x} (fun _ ↦ by simp)
      (fun x ↦ V i x * ev x * V j x)]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ev x)]
    have hz : (∑ x ∈ Finset.univ with ¬ 0 < ev x, V i x * ev x * V j x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        simp [le_antisymm hx (hev_nn x)]
    rw [hz, add_zero]
  have hUT_U : Uᵀ * U = diagonal (fun q : Fin r ↦ ev (eP q).1) := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply, diagonal_apply]
    have hsum : (∑ i : ι, V i (eP q₁).1 * Real.sqrt (ev (eP q₁).1) *
          (V i (eP q₂).1 * Real.sqrt (ev (eP q₂).1))) =
        Real.sqrt (ev (eP q₁).1) * Real.sqrt (ev (eP q₂).1) * (Vᵀ * V) (eP q₁).1 (eP q₂).1 := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, congr_fun (congr_fun hVT_V (eP q₁).1) (eP q₂).1, Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp [Real.mul_self_sqrt (hev_nn _)]
    · have hne : (eP q₁).1 ≠ (eP q₂).1 := fun hval ↦ hq (eP.injective (Subtype.ext hval))
      simp [hq, hne]
  let L : Matrix (Fin r) ι ℝ := diagonal (fun q : Fin r ↦ (ev (eP q).1)⁻¹) * Uᵀ
  have hLU : L * U = 1 := by
    dsimp [L]
    rw [Matrix.mul_assoc, hUT_U, diagonal_mul_diagonal]
    ext q₁ q₂
    by_cases hq : q₁ = q₂
    · subst hq; simp [inv_mul_cancel₀ (eP q₁).2.ne']
    · simp [hq]
  have hpd : (Uᵀ * U).PosDef := by rw [hUT_U]; exact PosDef.diagonal fun q ↦ (eP q).2
  have hUT_LT : Uᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLU, transpose_one]
  have hrange : LinearMap.range U.mulVecLin = LinearMap.range X.mulVecLin := by
    rw [← hU_UT]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨Lᵀ *ᵥ w, ?_⟩
      change (U * Uᵀ) *ᵥ (Lᵀ *ᵥ w) = U *ᵥ w
      rw [mulVec_mulVec, Matrix.mul_assoc U Uᵀ Lᵀ, hUT_LT, Matrix.mul_one]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Uᵀ *ᵥ x, ?_⟩
      change U *ᵥ (Uᵀ *ᵥ x) = (U * Uᵀ) *ᵥ x
      rw [mulVec_mulVec]
  exact ⟨U, L, hU_UT, hLU, hpd, hrange⟩

/-- Fixed-rank semidefinite tangent subspace
$T_M^{\mathrm{SDP}} = \{X \in \mathbb{S}^\iota : \mathcal{A}(X) = 0 \text{ and }
\forall v \in \ker M,\; v^\top X v = 0\}$. -/
def sdpRankTangent {ι κ : Type*} [Fintype ι] (A : κ → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) :
    Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {X : Matrix ι ι ℝ |
    X.IsSymm ∧ sdpLinearMap A X = 0 ∧ ∀ v : ι → ℝ, M *ᵥ v = 0 → v ⬝ᵥ (X *ᵥ v) = 0}
  add_mem' {X₁ X₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, by rw [sdpLinearMap_add, h₁.2.1, h₂.2.1, add_zero],
      fun v hv ↦ by rw [add_mulVec, dotProduct_add, h₁.2.2 v hv, h₂.2.2 v hv, add_zero]⟩
  zero_mem' := ⟨isSymm_zero, sdpLinearMap_zero A, fun v _ ↦ by simp⟩
  smul_mem' c {X} hX :=
    ⟨hX.1.smul c, by rw [sdpLinearMap_smul, hX.2.1, smul_zero],
      fun v hv ↦ by rw [smul_mulVec, dotProduct_smul, hX.2.2 v hv, smul_zero]⟩

theorem coe_sdpRankTangent {ι κ : Type*} [Fintype ι] (A : κ → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) :
    (sdpRankTangent A M : Set (Matrix ι ι ℝ)) =
      {X : Matrix ι ι ℝ |
        X.IsSymm ∧ sdpLinearMap A X = 0 ∧ ∀ v : ι → ℝ, M *ᵥ v = 0 → v ⬝ᵥ (X *ᵥ v) = 0} :=
  rfl

@[simp, grind =]
theorem mem_sdpRankTangent_iff {ι κ : Type*} [Fintype ι] {A : κ → Matrix ι ι ℝ}
    {M X : Matrix ι ι ℝ} :
    X ∈ sdpRankTangent A M ↔
      X.IsSymm ∧ sdpLinearMap A X = 0 ∧ ∀ v : ι → ℝ, M *ᵥ v = 0 → v ⬝ᵥ (X *ᵥ v) = 0 :=
  Iff.rfl

private lemma ker_mulVec_eq_of_isSymm_range_eq {ι : Type*} [Fintype ι] {N₁ N₂ : Matrix ι ι ℝ}
    (h₁ : N₁.IsSymm) (h₂ : N₂.IsSymm)
    (hrange : LinearMap.range N₁.mulVecLin = LinearMap.range N₂.mulVecLin) (v : ι → ℝ) :
    N₁ *ᵥ v = 0 ↔ N₂ *ᵥ v = 0 := by
  have aux : ∀ {A B : Matrix ι ι ℝ}, A.IsSymm → B.IsSymm →
      LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin → B *ᵥ v = 0 → A *ᵥ v = 0 := by
    intro A B hAs hBs hle hBv
    let u := A *ᵥ v
    obtain ⟨y, hy⟩ : A *ᵥ u ∈ LinearMap.range B.mulVecLin := hle ⟨u, rfl⟩
    have hy' : B *ᵥ y = A *ᵥ u := hy
    have hsq : u ⬝ᵥ u = 0 := by
      calc u ⬝ᵥ u = u ⬝ᵥ (A *ᵥ v) := rfl
        _ = (u ᵥ* A) ⬝ᵥ v := dotProduct_mulVec u A v
        _ = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
        _ = (A *ᵥ u) ⬝ᵥ v := by rw [hAs.eq]
        _ = (B *ᵥ y) ⬝ᵥ v := by rw [← hy']
        _ = (Bᵀ *ᵥ y) ⬝ᵥ v := by rw [hBs.eq]
        _ = (y ᵥ* B) ⬝ᵥ v := by rw [mulVec_transpose]
        _ = y ⬝ᵥ (B *ᵥ v) := (dotProduct_mulVec y B v).symm
        _ = 0 := by rw [hBv, dotProduct_zero]
    ext i
    have hsum : ∑ j : ι, u j * u j = 0 := hsq
    have hi0 : u i * u i = 0 := le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)).trans_eq hsum)
      (mul_self_nonneg (u i))
    exact mul_self_eq_zero.mp hi0
  exact ⟨aux h₂ h₁ hrange.ge, aux h₁ h₂ hrange.le⟩

/-- Quadratic-form Cauchy–Schwarz bound `|x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * (x ⬝ᵥ x)` in Frobenius norm. -/
theorem abs_dotProduct_mulVec_le_frobenius_norm {α : Type*} [Fintype α] (E : Matrix α α ℝ)
    (x : α → ℝ) : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * (x ⬝ᵥ x) := by
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hin : x ⬝ᵥ (E *ᵥ x) = ⟪E, vecMulVec x x⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, mul_left_comm]
  have hvn : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
    have hsq : ‖vecMulVec x x‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [vecMulVec_apply, dotProduct]
      calc (∑ i : α, ∑ j : α, x i * x j * (x i * x j))
          = ∑ i : α, ∑ j : α, (x i * x i) * (x j * x j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ i : α, x i * x i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    nlinarith [norm_nonneg (vecMulVec x x), hx_nn]
  rw [hin]
  exact (abs_real_inner_le_norm E (vecMulVec x x)).trans_eq (by rw [hvn])

private lemma one_add_smul_posDef_of_norm_lt {p : ℕ} {Δ : Matrix (Fin p) (Fin p) ℝ} {t : ℝ}
    (hΔ : Δ.IsSymm) (ht : |t| * ‖Δ‖ < 1) : (1 + t • Δ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_one.add (hΔ.smul t))) fun x hx ↦ ?_
  simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hx_pos : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hcs : |t * (x ⬝ᵥ (Δ *ᵥ x))| ≤ (|t| * ‖Δ‖) * (x ⬝ᵥ x) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_frobenius_norm Δ x) (abs_nonneg t)
  linarith [(abs_le.mp hcs).1, mul_lt_mul_of_pos_right ht hx_pos]

/-- **Constant-tangent-space segment theorem**: if $|\kappa| < p(p + 1) / 2$ and
$M \in \mathrm{sdpFeasible}\;A\;b$ has $\mathrm{rank}(M) = p$, there exist a nonzero symmetric
matrix $H$ with `sdpLinearMap A H = 0` and $\varepsilon > 0$ such that for every
$t \in [-\varepsilon, \varepsilon]$, $M + t H$ remains in `sdpFeasible A b` with rank $p$, constant
column space `range (M + t • H).mulVecLin = range M.mulVecLin`, and constant fixed-rank tangent
subspace `sdpRankTangent A (M + t • H) = sdpRankTangent A M`. -/
theorem exists_constant_tangent_segment_of_triangle_gt {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {p : ℕ} (hm : Fintype.card κ < p * (p + 1) / 2)
    {M : Matrix ι ι ℝ} (hM : M ∈ sdpFeasible A b) (hrank : M.rank = p) :
    ∃ (H : Matrix ι ι ℝ) (ε : ℝ),
      0 < ε ∧ H ≠ 0 ∧ H.IsSymm ∧ sdpLinearMap A H = 0 ∧
      ∀ t ∈ Set.Icc (-ε) ε,
        M + t • H ∈ sdpFeasible A b ∧
        (M + t • H).rank = p ∧
        LinearMap.range (M + t • H).mulVecLin = LinearMap.range M.mulVecLin ∧
        sdpRankTangent A (M + t • H) = sdpRankTangent A M := by
  classical
  obtain ⟨U, L, hU_UT, hLU, _, hU_range⟩ := exists_fullColRank_factor_of_posSemidef hM.1 hrank
  let Ψ : (UpperTriIdx p → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun v := sdpLinearMap A (U * svecInv v * Uᵀ)
      map_add' v₁ v₂ := by rw [svecInv_add, Matrix.mul_add, Matrix.add_mul, sdpLinearMap_add]
      map_smul' c v := by
        have hsv : svecInv (c • v) = c • svecInv v :=
          (SymmFrobenius.toMatrix.comp
            (SymmFrobenius.svecLinearEquiv p).symm.toLinearMap).map_smul c v
        simp [hsv, Matrix.mul_smul, Matrix.smul_mul, sdpLinearMap_smul] }
  have hnot_inj : ¬ Function.Injective Ψ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, card_upperTriIdx] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  let Δ : Matrix (Fin p) (Fin p) ℝ := svecInv v
  have hΔ_symm : Δ.IsSymm := isSymm_svecInv v
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hv_ne <| by
    have hs := congr_arg Matrix.svec h0
    rwa [svec_zero, show Δ.svec = v from
      (SymmFrobenius.svecLinearEquiv p).apply_symm_apply v] at hs
  let H : Matrix ι ι ℝ := U * Δ * Uᵀ
  have hH_symm : H.IsSymm := by
    change Hᵀ = H
    dsimp [H]
    rw [transpose_mul, transpose_mul, transpose_transpose, hΔ_symm.eq, Matrix.mul_assoc]
  have hH_ne : H ≠ 0 := fun h0 ↦ hΔ_ne <| by
    have h1 : L * H * Lᵀ = 0 := by rw [h0]; simp
    have h2 : L * H * Lᵀ = Δ := by
      dsimp [H]
      calc L * (U * Δ * Uᵀ) * Lᵀ
          = (L * U) * Δ * (L * U)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Δ := by rw [hLU, transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact h2.symm.trans h1
  let ε : ℝ := 1 / (2 * (‖Δ‖ + 1))
  have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith [norm_nonneg Δ])
  have hH_ker : sdpLinearMap A H = 0 := hv_ker
  refine ⟨H, ε, hε_pos, hH_ne, hH_symm, hH_ker, fun t ht ↦ ?_⟩
  have habs_t : |t| ≤ ε := abs_le.mpr ht
  have ht_norm : |t| * ‖Δ‖ < 1 := by
    have h1 : |t| * ‖Δ‖ ≤ ε * ‖Δ‖ := mul_le_mul_of_nonneg_right habs_t (norm_nonneg Δ)
    have h2 : ε * ‖Δ‖ < 1 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_one (by linarith [norm_nonneg Δ])]
      linarith [norm_nonneg Δ]
    exact h1.trans_lt h2
  have hpd_t : (1 + t • Δ).PosDef := one_add_smul_posDef_of_norm_lt hΔ_symm ht_norm
  have hfac_t : M + t • H = U * (1 + t • Δ) * Uᵀ := by
    dsimp [H]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_UT, Matrix.mul_smul, Matrix.smul_mul]
  have hpsd_t : (M + t • H).PosSemidef := by
    rw [hfac_t]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hpd_t.posSemidef.mul_mul_conjTranspose_same U
  have hfeas_t : M + t • H ∈ sdpFeasible A b := by
    refine ⟨hpsd_t, ?_⟩
    rw [sdpLinearMap_add, sdpLinearMap_smul, hM.2, hH_ker, smul_zero, add_zero]
  have hunit_t : IsUnit (1 + t • Δ).det := isUnit_iff_ne_zero.mpr hpd_t.det_pos.ne'
  have hrange_t : LinearMap.range (M + t • H).mulVecLin = LinearMap.range M.mulVecLin := by
    rw [← hU_range, hfac_t]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨(1 + t • Δ) *ᵥ (Uᵀ *ᵥ x), ?_⟩
      change U *ᵥ ((1 + t • Δ) *ᵥ (Uᵀ *ᵥ x)) = (U * (1 + t • Δ) * Uᵀ) *ᵥ x
      rw [mulVec_mulVec, mulVec_mulVec]
    · rintro _ ⟨w, rfl⟩
      refine ⟨Lᵀ *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w), ?_⟩
      have hUT_L : Uᵀ * Lᵀ = 1 := by rw [← transpose_mul, hLU, transpose_one]
      change (U * (1 + t • Δ) * Uᵀ) *ᵥ (Lᵀ *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w)) = U *ᵥ w
      calc (U * (1 + t • Δ) * Uᵀ) *ᵥ (Lᵀ *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w))
          = ((U * (1 + t • Δ) * Uᵀ) * Lᵀ) *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w) := by rw [mulVec_mulVec]
        _ = (U * (1 + t • Δ) * (Uᵀ * Lᵀ)) *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w) := by
              simp only [Matrix.mul_assoc]
        _ = (U * (1 + t • Δ)) *ᵥ ((1 + t • Δ)⁻¹ *ᵥ w) := by rw [hUT_L, Matrix.mul_one]
        _ = (U * ((1 + t • Δ) * (1 + t • Δ)⁻¹)) *ᵥ w := by
              rw [mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ w := by rw [mul_nonsing_inv _ hunit_t, Matrix.mul_one]
  have hrank_t : (M + t • H).rank = p := by
    change Module.finrank ℝ (LinearMap.range (M + t • H).mulVecLin) = p
    rw [hrange_t]
    exact hrank
  have hM_symm : M.IsSymm := isHermitian_iff_isSymm.mp hM.1.isHermitian
  have hMt_symm : (M + t • H).IsSymm := hM_symm.add (hH_symm.smul t)
  have htan_t : sdpRankTangent A (M + t • H) = sdpRankTangent A M := by
    ext X
    simp only [mem_sdpRankTangent_iff, ker_mulVec_eq_of_isSymm_range_eq hMt_symm hM_symm hrange_t]
  exact ⟨hfeas_t, hrank_t, hrange_t, htan_t⟩

end ConstantTangentSegment

/-! ### 3. Minimal-Rank Unique SDP Optimality and Dual-Slack Second-Order Criticality -/

section MinimalRankAndDualSlack

/-- Perturbing a positive semidefinite feasible matrix $X_0 = U U^\top$ along a nonzero symmetric
factor direction $\Delta \in \mathbb{S}^r \setminus \{0\}$ with $\mathcal{A}(U \Delta U^\top) = 0$
produces a feasible matrix $X_1 \in \mathrm{sdpFeasible}\;A\;b$ of rank strictly smaller than
$r$. -/
theorem exists_lower_rank_feasible_of_symm_ker {ι κ : Type*} [Fintype ι]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {X₀ : Matrix ι ι ℝ} (hX₀ : X₀ ∈ sdpFeasible A b)
    {r : ℕ} {U : Matrix ι (Fin r) ℝ} (hU_UT : U * Uᵀ = X₀)
    {Δ : Matrix (Fin r) (Fin r) ℝ} (hΔ_symm : Δ.IsSymm) (hΔ_ne : Δ ≠ 0)
    (hker : sdpLinearMap A (U * Δ * Uᵀ) = 0) :
    ∃ X₁ ∈ sdpFeasible A b, X₁.rank < r := by
  classical
  have hr_pos : 0 < r := by
    by_contra hr0
    have : IsEmpty (Fin r) := by simp [Nat.eq_zero_of_not_pos hr0]
    exact hΔ_ne (Subsingleton.elim _ _)
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hHΔ : Δ.IsHermitian := isHermitian_iff_isSymm.mpr hΔ_symm
  have hex_ev_ne : ∃ q : Fin r, hHΔ.eigenvalues q ≠ 0 := by
    by_contra hall0; push Not at hall0; apply hΔ_ne
    have hspec := hHΔ.spectral_theorem
    have hdiag0 : diagonal (RCLike.ofReal ∘ hHΔ.eigenvalues) = (0 : Matrix (Fin r) (Fin r) ℝ) := by
      ext q₁ q₂; simp [diagonal_apply, hall0]
    rw [hdiag0] at hspec; simpa using hspec
  obtain ⟨q₀, hq₀_ne⟩ := hex_ev_ne
  let s : ℝ := if 0 < hHΔ.eigenvalues q₀ then 1 else -1
  let ev' : Fin r → ℝ := fun q ↦ s * hHΔ.eigenvalues q
  have hq₀_pos : 0 < ev' q₀ := by
    dsimp [ev', s]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h) hq₀_ne]
  let μ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty ev'
  have hμ_pos : 0 < μ_max := hq₀_pos.trans_le (Finset.le_sup' ev' (Finset.mem_univ q₀))
  obtain ⟨q_max, _, hq_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ev'
  let V' : Matrix (Fin r) (Fin r) ℝ := ↑hHΔ.eigenvectorUnitary
  have hV'_VT : V' * V'ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hHΔ.eigenvectorUnitary.prop
  let d : Fin r → ℝ := fun q ↦ 1 - μ_max⁻¹ * ev' q
  have hd_nn : ∀ q, 0 ≤ d q := fun q ↦ by
    dsimp [d]
    have hm := mul_le_mul_of_nonneg_left (Finset.le_sup' ev' (Finset.mem_univ q))
      (inv_nonneg.mpr hμ_pos.le)
    rw [inv_mul_cancel₀ hμ_pos.ne'] at hm; linarith
  have hd_qmax : d q_max = 0 := by
    dsimp [d]; rw [← hq_max_eq, inv_mul_cancel₀ hμ_pos.ne', sub_self]
  have hspec_sub : (1 : Matrix (Fin r) (Fin r) ℝ) - (μ_max⁻¹ * s) • Δ = V' * diagonal d * V'ᵀ := by
    have hs : Δ = V' * diagonal hHΔ.eigenvalues * V'ᵀ := by
      simpa only [V', Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.mul_assoc] using hHΔ.spectral_theorem
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) = V' * diagonal (fun _ ↦ (1 : ℝ)) * V'ᵀ := by
      rw [diagonal_one, Matrix.mul_one, hV'_VT]
    have hsm : (μ_max⁻¹ * s) • (V' * diagonal hHΔ.eigenvalues * V'ᵀ) =
        V' * diagonal (fun q ↦ μ_max⁻¹ * ev' q) * V'ᵀ := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, diagonal_apply, smul_eq_mul, ev',
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    conv_lhs => rw [h1, hs, hsm]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  let X₁ : Matrix ι ι ℝ := U * (1 - (μ_max⁻¹ * s) • Δ) * Uᵀ
  have hX₁_psd : X₁.PosSemidef := by
    have hinner : ((1 : Matrix (Fin r) (Fin r) ℝ) - (μ_max⁻¹ * s) • Δ).PosSemidef := by
      rw [hspec_sub]
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (PosSemidef.diagonal hd_nn).mul_mul_conjTranspose_same V'
    simpa only [X₁, conjTranspose_eq_transpose_of_trivial] using hinner.mul_mul_conjTranspose_same U
  have hX₁_feas : X₁ ∈ sdpFeasible A b := by
    refine ⟨hX₁_psd, ?_⟩
    have hsplit : X₁ = X₀ - (μ_max⁻¹ * s) • (U * Δ * Uᵀ) := by
      dsimp [X₁]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_UT, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit, sdpLinearMap_sub, sdpLinearMap_smul, hX₀.2, hker, smul_zero, sub_zero]
  have hX₁_rk : X₁.rank < r := by
    have hle1 : X₁.rank ≤ (diagonal d).rank := by
      calc X₁.rank ≤ ((1 : Matrix (Fin r) (Fin r) ℝ) - (μ_max⁻¹ * s) • Δ).rank :=
            (rank_mul_le_left _ Uᵀ).trans (rank_mul_le_right U _)
        _ ≤ (diagonal d).rank := by
            rw [hspec_sub]; exact (rank_mul_le_left _ V'ᵀ).trans (rank_mul_le_right V' _)
    rw [rank_diagonal] at hle1
    have hssub : Finset.univ.filter (fun q ↦ d q ≠ 0) ⊂ Finset.univ :=
      ⟨Finset.filter_subset _ _, fun hsub ↦ by
        simpa [hd_qmax] using hsub (Finset.mem_univ q_max)⟩
    have hcard_lt := Finset.card_lt_card hssub
    rw [Finset.card_univ, Fintype.card_fin] at hcard_lt
    exact hle1.trans_lt (by simpa only [Fintype.card_subtype] using hcard_lt)
  exact ⟨X₁, hX₁_feas, hX₁_rk⟩

/-- **Minimal-rank unique SDP optimality certificate**: if $X_0 \in \mathrm{sdpFeasible}\;A\;b$
attains minimum rank among all feasible matrices and $C = \mathcal{A}^*(g_1) + C_1$ for symmetric
$C$ with $C_1 X_0 = 0$, $C_1 \succeq 0$, and $\mathrm{rank}(C_1) + \mathrm{rank}(X_0) = |\iota|$,
then $X_0$ is the unique global minimizer of `sdpObj C` on `sdpFeasible A b`. -/
theorem isUniqueMinOn_sdpObj_of_minimal_rank_slack {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C X₀ : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hX₀ : X₀ ∈ sdpFeasible A b)
    (hmin : ∀ X ∈ sdpFeasible A b, X₀.rank ≤ X.rank)
    {g₁ : κ → ℝ} {C₁ : Matrix ι ι ℝ} (hC_eq : C = sdpAdjoint A g₁ + C₁)
    (hC₁X₀ : C₁ * X₀ = 0) (hC₁_psd : C₁.PosSemidef)
    (hrank : C₁.rank + X₀.rank = Fintype.card ι) :
    IsMinOn (sdpObj C) (sdpFeasible A b) X₀ ∧
      ∀ X ∈ sdpFeasible A b, sdpObj C X ≤ sdpObj C X₀ → X = X₀ := by
  classical
  have hobj_diff : ∀ X ∈ sdpFeasible A b, sdpObj C X - sdpObj C X₀ = (C₁ * X).trace :=
    fun X hX ↦ by
      rw [sdpObj_of_isSymm hC X, sdpObj_of_isSymm hC X₀, hC_eq, Matrix.add_mul, Matrix.add_mul,
        trace_add, trace_add, trace_sdpAdjoint_mul, trace_sdpAdjoint_mul, hX.2, hX₀.2, hC₁X₀,
        trace_zero, add_zero, add_sub_cancel_left]
  refine ⟨fun X hX ↦ ?_, fun X hX hle ↦ ?_⟩
  · change sdpObj C X₀ ≤ sdpObj C X
    linarith [hobj_diff X hX, hC₁_psd.trace_mul_nonneg hX.1]
  · have htr0 : (C₁ * X).trace = 0 :=
      le_antisymm (by linarith [hobj_diff X hX]) (hC₁_psd.trace_mul_nonneg hX.1)
    have hC₁X : C₁ * X = 0 := (hC₁_psd.trace_mul_eq_zero_iff hX.1).mp htr0
    have hrange_le_ker : LinearMap.range X₀.mulVecLin ≤ LinearMap.ker C₁.mulVecLin := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hC₁X₀, zero_mulVec]
    have hfin_ker : Module.finrank ℝ (LinearMap.ker C₁.mulVecLin) = X₀.rank := by
      have hadd := C₁.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_pi] at hadd
      have hC₁_rk : C₁.rank = Module.finrank ℝ (LinearMap.range C₁.mulVecLin) := rfl
      omega
    have hker_eq : LinearMap.range X₀.mulVecLin = LinearMap.ker C₁.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hrange_le_ker hfin_ker.symm
    have hX_le_X₀ : LinearMap.range X.mulVecLin ≤ LinearMap.range X₀.mulVecLin := by
      rw [hker_eq]
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hC₁X, zero_mulVec]
    obtain ⟨U, L, hU_UT, hLU, _, hU_range⟩ := exists_fullColRank_factor_of_posSemidef hX₀.1 rfl
    have hUL_X : (U * L) * X = X := by
      ext i j
      have hj : X *ᵥ Pi.single j 1 ∈ LinearMap.range U.mulVecLin := by
        rw [hU_range]; exact hX_le_X₀ ⟨Pi.single j 1, rfl⟩
      obtain ⟨w, hw⟩ := hj
      have hw' : U *ᵥ w = X *ᵥ Pi.single j 1 := hw
      have h1 : ((U * L) * X) *ᵥ Pi.single j 1 = X *ᵥ Pi.single j 1 := by
        rw [← mulVec_mulVec, ← hw', mulVec_mulVec, Matrix.mul_assoc U L U, hLU, Matrix.mul_one]
      simpa [mulVec_single_one] using congr_fun h1 i
    have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.1.isHermitian
    have hX_fac : X = U * (L * X * Lᵀ) * Uᵀ := by
      calc X = (U * L) * X := hUL_X.symm
        _ = (U * L) * ((U * L) * X)ᵀ := by conv_rhs => rw [hUL_X, hX_symm.eq]
        _ = U * (L * X * Lᵀ) * Uᵀ := by
            rw [transpose_mul, transpose_mul, hX_symm.eq]; simp only [Matrix.mul_assoc]
    by_contra hne
    let Δ : Matrix (Fin X₀.rank) (Fin X₀.rank) ℝ := L * X * Lᵀ - 1
    have hΔ_symm : Δ.IsSymm := by
      dsimp [Δ]
      refine (Matrix.IsSymm.sub ?_ isSymm_one)
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX_symm.eq,
        Matrix.mul_assoc]
    have hUDU : U * Δ * Uᵀ = X - X₀ := by
      dsimp [Δ]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hX_fac, hU_UT]
    have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hne <| sub_eq_zero.mp <| by
      rw [← hUDU, h0, Matrix.mul_zero, Matrix.zero_mul]
    have hker_Δ : sdpLinearMap A (U * Δ * Uᵀ) = 0 := by
      rw [hUDU, sdpLinearMap_sub, hX.2, hX₀.2, sub_self]
    obtain ⟨X₁, hX₁_feas, hX₁_lt⟩ :=
      exists_lower_rank_feasible_of_symm_ker hX₀ hU_UT hΔ_symm hΔ_ne hker_Δ
    exact not_lt_of_ge (hmin X₁ hX₁_feas) hX₁_lt

/-- **Dual-slack characterization of second-order criticality**: at any regular feasible point
$V \in \mathrm{bmManifold}\;A\;b\;\tau$ with symmetric $A_k, C$, `IsSecondOrderCritical A b C V`
holds if and only if there exist $g_2 \in \mathbb{R}^\kappa$ and symmetric $C_2$ such that
$C = \mathcal{A}^*(g_2) + C_2$, $C_2 V = 0$, and $\mathrm{tr}(C_2 W W^\top) \ge 0$ for all
$W \in \mathrm{bmLinearizedTangent}\;A\;V$. -/
theorem isSecondOrderCritical_iff_exists_dualSlack {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ} {V : Matrix ι τ ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) (hV : V ∈ bmManifold A b τ)
    (hreg : IsRegularBMPoint A V) :
    IsSecondOrderCritical A b C V ↔
      ∃ (g₂ : κ → ℝ) (C₂ : Matrix ι ι ℝ),
        C₂.IsSymm ∧
        C = sdpAdjoint A g₂ + C₂ ∧
        C₂ * V = 0 ∧
        ∀ W ∈ bmLinearizedTangent A V, 0 ≤ (C₂ * (W * Wᵀ)).trace := by
  classical
  rw [isSecondOrderCritical_iff_bmDualSlack_quad_nonneg hA hC hreg]
  refine ⟨fun ⟨_, hSV, hquad⟩ ↦ ?_, fun ⟨g₂, C₂, _, hC_eq, hC₂V, hquad⟩ ↦ ⟨hV, ?_⟩⟩
  · refine ⟨bmMultipliers A C V, bmDualSlack A C V, isSymm_bmDualSlack hA hC V, ?_, hSV,
      fun W hW ↦ ?_⟩
    · rw [bmDualSlack_def]; abel
    · rw [← Matrix.mul_assoc, ← trace_mul_comm Wᵀ]
      exact hquad W hW
  · have hG_pd : (bmGramMatrix A V).PosDef :=
      (isRegularBMPoint_iff_posDef_bmGramMatrix A V).mp hreg
    have hG_unit : IsUnit (bmGramMatrix A V).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
    have hCV : C * (V * Vᵀ) = sdpAdjoint A g₂ * (V * Vᵀ) := by
      rw [hC_eq, Matrix.add_mul, ← Matrix.mul_assoc C₂ V Vᵀ, hC₂V, Matrix.zero_mul, add_zero]
    have hmu_eq : bmMultipliers A C V = g₂ := by
      rw [bmMultipliers_def, hCV, ← (bmGramMatrix_quad_and_mulVec hA V g₂).2, mulVec_mulVec,
        nonsing_inv_mul _ hG_unit, one_mulVec]
    have hS_eq : bmDualSlack A C V = C₂ := by
      rw [bmDualSlack_def, hmu_eq, hC_eq, add_sub_cancel_left]
    rw [hS_eq]
    refine ⟨hC₂V, fun W hW ↦ ?_⟩
    rw [trace_mul_comm Wᵀ, Matrix.mul_assoc]
    exact hquad W hW

end MinimalRankAndDualSlack

end Optimization

