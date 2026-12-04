module

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonlocalOperator.Defs
public import Mathlib.Topology.ContinuousMap.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Universal Approximation Theorem for Nonlocal Neural Operators

This module proves the Lanthaler–Li–Stuart (2025) universal approximation theorem for
single-hidden-layer averaging-kernel Nonlocal Neural Operators (NNOs), together with a
multivariate vector-valued Cybenko approximation theorem for feedforward chains and concrete
non-vacuity and channel-dimension sharpness witnesses. All results are proved under standard
Lean axioms.

## Main results

- `PaperLib.NeuralNetwork.exists_annChain_sigmoid_approx_compact`: compact-set universal
  approximation for vector-valued maps `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)` by
  `Real.sigmoid`-activated feedforward chains `ANNChain d p`.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator.exists_singleHidden_approx_compact`: universal
  operator approximation theorem showing that every continuous operator
  `Ψ : C(closure Ωu, ℝ^{du₂}) → C(closure Ωv, ℝ^{dv₂})` on bounded regular domains `Ωu, Ωv`
  can be uniformly approximated on any compact set `K ⊆ C(closure Ωu, ℝ^{du₂})` to arbitrary
  accuracy `ε > 0` by a single-hidden-layer averaging-kernel Nonlocal Neural Operator.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator.exists_singleHidden_approx_open`: specialization
  to open bounded domains `Ωu, Ωv` with uniform `< ε` error on `Ωv`.
- `PaperLib.NeuralNetwork.NonlocalNeuralOperator.evalContinuousSingleHidden_zeroChannel_eq`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.not_exists_zeroChannel_approx`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.exists_singleHidden_approx_nonzero`,
  `PaperLib.NeuralNetwork.NonlocalNeuralOperator.not_exists_zeroChannel_approx_id`:
  zero-channel input-independence obstruction, non-vacuity, and channel-dimension sharpness
  results.

## References

- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993,
  `doi:10.1007/978-3-662-02888-9`.
- T. Chen and H. Chen, *Universal approximation to nonlinear operators by neural networks with
  arbitrary activation functions and its application to dynamical systems*, IEEE Transactions on
  Neural Networks 6 (1995), 911–917, `doi:10.1109/72.392253`.
- S. Lanthaler, Z. Li, and A. M. Stuart, *Nonlocality and Nonlinearity Implies Universality in
  Operator Learning*, Constructive Approximation 62 (2025), 261–303,
  `doi:10.1007/s00365-025-09718-3`.

## Tags

neural operator, universal approximation, Cybenko theorem, operator learning
-/

public section

open Filter MeasureTheory Metric Set Topology
open NeuralNetwork
open scoped BigOperators

namespace PaperLib.NeuralNetwork

/-! ### Multivariate Vector-Valued Cybenko Approximation -/

section VectorCybenko

private noncomputable def stackSingleHidden {d p : ℕ} (N : Fin p → ℕ)
    (W₁ : (j : Fin p) → Matrix (Fin (N j)) (Fin d) ℝ)
    (b₁ : (j : Fin p) → Fin (N j) → ℝ)
    (w₂ : (j : Fin p) → Fin (N j) → ℝ)
    (b₂ : Fin p → ℝ) : ANNChain d p :=
  let L₁ : AffineLayer d (∑ j : Fin p, N j) :=
    ⟨Matrix.of fun idx c ↦ W₁ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 c,
     fun idx ↦ b₁ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2⟩
  let L₂ : AffineLayer (∑ j : Fin p, N j) p :=
    ⟨Matrix.of fun j idx ↦
       if h : (finSigmaFinEquiv.symm idx).1 = j then
         w₂ j ((finSigmaFinEquiv.symm idx).2.cast (congrArg N h))
       else 0,
      b₂⟩
  ANNChain.cons L₁ (ANNChain.single L₂)

private lemma realize_stackSingleHidden {d p : ℕ} (N : Fin p → ℕ)
    (W₁ : (j : Fin p) → Matrix (Fin (N j)) (Fin d) ℝ)
    (b₁ : (j : Fin p) → Fin (N j) → ℝ)
    (w₂ : (j : Fin p) → Fin (N j) → ℝ)
    (b₂ : Fin p → ℝ) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin p) :
    (stackSingleHidden N W₁ b₁ w₂ b₂).realize a x.ofLp j =
      (ANN.singleHiddenLayer (W₁ j) (b₁ j) (w₂ j) (b₂ j)).realizeEuclidScalar a rfl rfl x := by
  rw [ANN.realizeEuclidScalar_singleHiddenLayer]
  simp only [stackSingleHidden, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, multidimAct_apply]
  refine congrArg (· + b₂ j) ?_
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine (Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  · simp [hj']
  · have hq : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, k⟩) = ⟨j, k⟩ :=
      finSigmaFinEquiv.symm_apply_apply ⟨j, k⟩
    congr 1
    · split_ifs with h_eq
      · congr 1
        apply Fin.ext
        simpa [Fin.val_cast] using congrArg (fun z : Σ i, Fin (N i) ↦ (z.2 : ℕ)) hq
      · exact absurd (congrArg Sigma.fst hq) h_eq
    · exact congrArg
        (fun z : Σ i, Fin (N i) ↦ a (∑ i, W₁ z.1 z.2 i * x.ofLp i + b₁ z.1 z.2)) hq

private lemma norm_euclid_le_sum_abs {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ≤ ∑ j : Fin p, |v j| := by
  have hsum_nn : 0 ≤ ∑ j : Fin p, |v j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (v j)
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin p, |v j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin p, ‖v j‖ ^ 2 = ∑ j : Fin p, |v j| * |v j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq]
      _ ≤ ∑ j : Fin p, (∑ l : Fin p, |v l|) * |v j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun l _ ↦ abs_nonneg (v l)) (Finset.mem_univ j))
          (abs_nonneg (v j))
      _ = (∑ j : Fin p, |v j|) ^ 2 := by rw [← Finset.mul_sum, sq]
  exact le_of_sq_le_sq hsq hsum_nn

/-- **Multivariate Vector Cybenko Universal Approximation Theorem**: on any compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous function
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)` can be uniformly approximated within
any `ε > 0` by a `Real.sigmoid`-activated feedforward chain `ANNChain d p`. -/
theorem exists_annChain_sigmoid_approx_compact {d p : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ c : ANNChain d p, ∀ x ∈ K,
      ‖(WithLp.toLp 2 (c.realize Real.sigmoid x.ofLp) : EuclideanSpace ℝ (Fin p)) - f x‖ < ε := by
  have hcoord : ∀ j : Fin p,
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x ∈ K,
          |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid rfl rfl x -
            f x j| < ε / ((p : ℝ) + 1) := fun j ↦
    exists_singleHiddenLayer_sigmoid_approx_compact hK
      ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).comp_continuousOn hf) (by positivity)
  choose N W₁ b₁ w₂ b₂ hspec using hcoord
  refine ⟨stackSingleHidden N W₁ b₁ w₂ b₂, fun x hx ↦ ?_⟩
  refine (norm_euclid_le_sum_abs _).trans_lt ?_
  have hsum_le :
      (∑ j : Fin p,
        |(WithLp.toLp 2 ((stackSingleHidden N W₁ b₁ w₂ b₂).realize Real.sigmoid x.ofLp) :
          EuclideanSpace ℝ (Fin p)) j - f x j|) ≤
        ∑ _j : Fin p, ε / ((p : ℝ) + 1) :=
    Finset.sum_le_sum fun j _ ↦ by
      change |(stackSingleHidden N W₁ b₁ w₂ b₂).realize Real.sigmoid x.ofLp j - f x j| ≤ _
      rw [realize_stackSingleHidden]
      exact (hspec j x hx).le
  refine hsum_le.trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end VectorCybenko

/-! ### Universal Approximation for Nonlocal Neural Operators -/

namespace NonlocalNeuralOperator

section UATHelpers

private lemma exists_continuous_extension_euclid {m p : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : IsCompact S)
    (f : S → EuclideanSpace ℝ (Fin p)) (hf : Continuous f) :
    ∃ F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p),
      Continuous F ∧ ∀ x : S, F x.1 = f x := by
  have hcoord : ∀ j : Fin p, ∃ g : C(EuclideanSpace ℝ (Fin m), ℝ),
      g.restrict S = ⟨fun x ↦ f x j, (PiLp.continuous_apply 2 _ j).comp hf⟩ := fun j ↦
    ContinuousMap.exists_restrict_eq hS.isClosed
      ⟨fun x ↦ f x j, (PiLp.continuous_apply 2 _ j).comp hf⟩
  choose g hg using hcoord
  refine ⟨fun x ↦ WithLp.toLp 2 fun j ↦ g j x,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ (g j).continuous), fun x ↦ ?_⟩
  ext j
  exact DFunLike.congr_fun (hg j) x

private noncomputable def clampedLogit (M t : ℝ) : ℝ :=
  let c := max (Real.sigmoid (-M)) (min (Real.sigmoid M) t)
  Real.log (c / (1 - c))

private lemma continuous_clampedLogit {M : ℝ} (hM : 0 < M) :
    Continuous (clampedLogit M) := by
  let c : ℝ → ℝ := fun t ↦ max (Real.sigmoid (-M)) (min (Real.sigmoid M) t)
  have hc_cont : Continuous c := by fun_prop
  have hsig_lt : Real.sigmoid (-M) < Real.sigmoid M := Real.sigmoid_lt_iff.mpr (by linarith)
  have hden_ne : ∀ t : ℝ, 1 - c t ≠ 0 := fun t ↦ by
    have hle : c t ≤ Real.sigmoid M := max_le hsig_lt.le (min_le_left _ _)
    linarith [Real.sigmoid_lt_one M]
  have hpos_ratio : ∀ t : ℝ, c t / (1 - c t) ≠ 0 := fun t ↦ by
    have hlo : 0 < c t := lt_of_lt_of_le (Real.sigmoid_pos (-M)) (le_max_left _ _)
    have hhi : c t < 1 := lt_of_le_of_lt (max_le hsig_lt.le (min_le_left _ _))
      (Real.sigmoid_lt_one M)
    exact div_ne_zero hlo.ne' (sub_ne_zero.mpr hhi.ne')
  exact Real.continuousOn_log.comp_continuous
    (hc_cont.div (continuous_const.sub hc_cont) hden_ne) hpos_ratio

private lemma clampedLogit_sigmoid {M s : ℝ} (hs : s ∈ Set.Icc (-M) M) :
    clampedLogit M (Real.sigmoid s) = s := by
  have hlo : Real.sigmoid (-M) ≤ Real.sigmoid s := Real.sigmoid_le hs.1
  have hhi : Real.sigmoid s ≤ Real.sigmoid M := Real.sigmoid_le hs.2
  have hc : max (Real.sigmoid (-M)) (min (Real.sigmoid M) (Real.sigmoid s)) = Real.sigmoid s := by
    rw [min_eq_right hhi, max_eq_right hlo]
  dsimp [clampedLogit]
  rw [hc, Real.sigmoid_def]
  have hratio : (1 + Real.exp (-s))⁻¹ / (1 - (1 + Real.exp (-s))⁻¹) = Real.exp s := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hratio, Real.log_exp]

private lemma exists_uniform_modulus_on_compact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {Ψ : X → Y} (hΨ : Continuous Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u ∈ K, ∀ v : X, dist v u < r → dist (Ψ v) (Ψ u) < ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · have hloc : ∀ u : X, ∃ δ > 0, ∀ v : X, dist v u < δ → dist (Ψ v) (Ψ u) < ε / 2 := fun u ↦
      Metric.continuousAt_iff.mp hΨ.continuousAt (ε / 2) (half_pos hε)
    choose δ hδ_pos hδ_spec using hloc
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun u ↦ ball u (δ u / 2))
      (fun _ ↦ isOpen_ball) (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_ball_self (half_pos (hδ_pos u))⟩)
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      obtain ⟨u₀, hu₀⟩ := hK_ne
      have hmem := hF_cov hu₀
      simp [hF_empty] at hmem
    refine ⟨F.inf' hF_ne (fun u ↦ δ u / 2),
      (Finset.lt_inf'_iff hF_ne).mpr fun u _ ↦ half_pos (hδ_pos u), fun u hu v hvu ↦ ?_⟩
    obtain ⟨u₀, hu₀_mem, hu_ball⟩ := mem_iUnion₂.mp (hF_cov hu)
    have hr_le : F.inf' hF_ne (fun w ↦ δ w / 2) ≤ δ u₀ / 2 := Finset.inf'_le _ hu₀_mem
    have hvu₀ : dist v u₀ < δ u₀ := by
      have huu₀ : dist u u₀ < δ u₀ / 2 := mem_ball.mp hu_ball
      linarith [dist_triangle v u u₀]
    have huu₀' : dist u u₀ < δ u₀ := (mem_ball.mp hu_ball).trans (half_lt_self (hδ_pos u₀))
    calc
      dist (Ψ v) (Ψ u) ≤ dist (Ψ v) (Ψ u₀) + dist (Ψ u) (Ψ u₀) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hδ_spec u₀ v hvu₀) (hδ_spec u₀ u huu₀')
      _ = ε := add_halves ε

private lemma exists_equicontinuous_radius {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {K : Set C(X, Y)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u ∈ K, ∀ x₁ x₂ : X, dist x₁ x₂ < δ → dist (u x₁) (u x₂) < η := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun u ↦ ball u (η / 3))
      (fun _ ↦ isOpen_ball) (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_ball_self (by positivity)⟩)
    have hF_ne : F.Nonempty := by
      by_contra hF_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
      obtain ⟨u₀, hu₀⟩ := hK_ne
      have hmem := hF_cov hu₀
      simp [hF_empty] at hmem
    have huc : ∀ u : C(X, Y), ∃ δ > 0, ∀ x₁ x₂ : X, dist x₁ x₂ < δ → dist (u x₁) (u x₂) < η / 3 :=
      fun u ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous u.continuous) (η / 3) (by positivity)
    choose δ hδ_pos hδ_spec using huc
    refine ⟨F.inf' hF_ne δ, (Finset.lt_inf'_iff hF_ne).mpr fun u _ ↦ hδ_pos u,
      fun u hu x₁ x₂ hx ↦ ?_⟩
    obtain ⟨u₀, hu₀_mem, hu_ball⟩ := mem_iUnion₂.mp (hF_cov hu)
    have hx_lt : dist x₁ x₂ < δ u₀ := hx.trans_le (Finset.inf'_le _ hu₀_mem)
    have h1 : dist (u x₁) (u₀ x₁) < η / 3 := (ContinuousMap.dist_apply_le_dist x₁).trans_lt hu_ball
    have h2 : dist (u₀ x₁) (u₀ x₂) < η / 3 := hδ_spec u₀ x₁ x₂ hx_lt
    have h3 : dist (u₀ x₂) (u x₂) < η / 3 :=
      dist_comm (u x₂) (u₀ x₂) ▸ (ContinuousMap.dist_apply_le_dist x₂).trans_lt hu_ball
    linarith [dist_triangle4 (u x₁) (u₀ x₁) (u₀ x₂) (u x₂)]

private lemma exists_pou_on_closure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bound : Bornology.IsBounded Ω) (hΩ_reg : closure Ω ⊆ closure (interior Ω))
    (hΩ_ne : Ω.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : ℕ) (centers : Fin J → EuclideanSpace ℝ (Fin d))
      (φ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ j, centers j ∈ closure Ω) ∧
      (∀ j, Continuous (φ j)) ∧
      (∀ j x, 0 ≤ φ j x) ∧
      (∀ j x, φ j x ≠ 0 → dist x (centers j) < δ) ∧
      (∀ x ∈ closure Ω, ∑ j : Fin J, φ j x = 1) ∧
      (∀ j, 0 < ∫ x in Ω, φ j x ∂volume) := by
  classical
  have hcomp : IsCompact (closure Ω) := hΩ_bound.isCompact_closure
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hcomp
  obtain ⟨S, hS_cov⟩ := hcomp.elim_finite_subcover (fun c : closure Ω ↦ ball c.1 δ)
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
  let J := S.card
  let centers : Fin J → EuclideanSpace ℝ (Fin d) := fun j ↦ (S.equivFin.symm j).1.1
  have hcenters : ∀ j, centers j ∈ closure Ω := fun j ↦ (S.equivFin.symm j).1.2
  let ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦ max 0 (δ - dist x (centers j))
  have hψ_nn : ∀ j x, 0 ≤ ψ j x := fun _ _ ↦ le_max_left _ _
  have hψ_cont : ∀ j, Continuous (ψ j) := fun j ↦ by fun_prop
  have hψ_pos_sum : ∀ x ∈ closure Ω, 0 < ∑ j : Fin J, ψ j x := fun x hx ↦ by
    obtain ⟨c, hc_mem, hx_ball⟩ := mem_iUnion₂.mp (hS_cov hx)
    let j₀ : Fin J := S.equivFin ⟨c, hc_mem⟩
    have hj₀_eq : centers j₀ = c.1 :=
      congrArg (fun z : {x : closure Ω // x ∈ S} ↦ z.1.1) (S.equivFin.symm_apply_apply ⟨c, hc_mem⟩)
    have hj₀_pos : 0 < ψ j₀ x := lt_max_of_lt_right (sub_pos.mpr (hj₀_eq ▸ mem_ball.mp hx_ball))
    exact Finset.sum_pos' (fun j _ ↦ hψ_nn j x) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
  have hcl_ne : (closure Ω).Nonempty := ⟨hΩ_ne.some, subset_closure hΩ_ne.some_mem⟩
  have hsum_cont : Continuous (fun x ↦ ∑ j : Fin J, ψ j x) := by fun_prop
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hcomp.exists_isMinOn hcl_ne hsum_cont.continuousOn
  let mψ : ℝ := ∑ j : Fin J, ψ j xmin
  have hmψ_pos : 0 < mψ := hψ_pos_sum xmin hxmin_mem
  let φ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ ψ j x / max (∑ l : Fin J, ψ l x) mψ
  have hφ_cont : ∀ j, Continuous (φ j) := fun j ↦
    (hψ_cont j).div (hsum_cont.max continuous_const)
      fun x ↦ (lt_of_lt_of_le hmψ_pos (le_max_right _ _)).ne'
  have hφ_nn : ∀ j x, 0 ≤ φ j x := fun j x ↦
    div_nonneg (hψ_nn j x) (le_trans hmψ_pos.le (le_max_right _ _))
  refine ⟨J, centers, φ, hcenters, hφ_cont, hφ_nn, fun j x hx ↦ ?_, fun x hx ↦ ?_, fun j ↦ ?_⟩
  · by_contra hdist
    push Not at hdist
    have hzero : ψ j x = 0 := max_eq_left (sub_nonpos.mpr hdist)
    exact hx (by simp [φ, hzero])
  · have hmax_eq : max (∑ l : Fin J, ψ l x) mψ = ∑ l : Fin J, ψ l x :=
      max_eq_left (hxmin_min hx)
    simp only [φ, hmax_eq, ← Finset.sum_div]
    exact div_self (hψ_pos_sum x hx).ne'
  · have hint_eq : ∀ x ∈ closure Ω, ∑ l : Fin J, ψ l x ≤ (J : ℝ) * δ := fun x _ ↦
      (Finset.sum_le_sum fun l _ ↦
        max_le hδ.le (sub_le_self δ dist_nonneg)).trans_eq (by simp [J])
    let Mden : ℝ := max ((J : ℝ) * δ) mψ
    have hMden_pos : 0 < Mden := lt_of_lt_of_le hmψ_pos (le_max_right _ _)
    let B : Set (EuclideanSpace ℝ (Fin d)) := interior Ω ∩ ball (centers j) (δ / 2)
    have hB_open : IsOpen B := isOpen_interior.inter isOpen_ball
    have hB_sub : B ⊆ Ω := inter_subset_left.trans interior_subset
    have hB_ne : B.Nonempty :=
      Metric.mem_closure_iff.mp (hΩ_reg (hcenters j)) (δ / 2) (half_pos hδ) |>
        fun ⟨z, hz_int, hz_dist⟩ ↦ ⟨z, hz_int, mem_ball_comm.mp hz_dist⟩
    have hB_vol_pos : 0 < volume B := hB_open.measure_pos volume hB_ne
    have hB_vol_lt : volume B < ⊤ := (measure_mono hB_sub).trans_lt hΩ_bound.measure_lt_top
    have hB_meas_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_vol_pos.ne' hB_vol_lt.ne
    let clow : ℝ := (δ / 2) / Mden
    have hclow_pos : 0 < clow := div_pos (half_pos hδ) hMden_pos
    have hlow_on_B : ∀ x ∈ B, clow ≤ φ j x := fun x hx ↦ by
      have hx_cl : x ∈ closure Ω := subset_closure (hB_sub hx)
      have hψ_ge : δ / 2 ≤ ψ j x := by
        have hdist : dist x (centers j) < δ / 2 := mem_ball.mp hx.2
        exact le_trans (by linarith) (le_max_right 0 (δ - dist x (centers j)))
      have hden_le : max (∑ l : Fin J, ψ l x) mψ ≤ Mden :=
        max_le ((hint_eq x hx_cl).trans (le_max_left _ _)) (le_max_right _ _)
      exact div_le_div₀ (hψ_nn j x) hψ_ge
        (lt_of_lt_of_le hmψ_pos (le_max_right _ _)) hden_le
    have hint_φ_Ω : IntegrableOn (φ j) Ω volume := by
      obtain ⟨Mφ, hMφ⟩ := hcomp.exists_bound_of_continuousOn (hφ_cont j).continuousOn
      have hint_cl : IntegrableOn (φ j) (closure Ω) volume :=
        (integrableOn_const (C := Mφ) (hs := hΩ_bound.isCompact_closure.measure_lt_top.ne)).mono'
          (hφ_cont j).aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem measurableSet_closure fun x hx ↦ hMφ x hx)
      exact hint_cl.mono_set subset_closure
    have hint_φ_B : IntegrableOn (φ j) B volume := hint_φ_Ω.mono_set hB_sub
    have hint_const_B : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ clow) B volume :=
      integrableOn_const (C := clow) (hs := hB_vol_lt.ne)
    have hmono1 : (∫ _ in B, clow ∂volume) ≤ ∫ x in B, φ j x ∂volume :=
      integral_mono_ae hint_const_B hint_φ_B
        (ae_restrict_of_forall_mem hB_open.measurableSet hlow_on_B)
    have hmono2 : (∫ x in B, φ j x ∂volume) ≤ ∫ x in Ω, φ j x ∂volume :=
      setIntegral_mono_set hint_φ_Ω (Eventually.of_forall fun x ↦ hφ_nn j x)
        (Eventually.of_forall fun _ hx ↦ hB_sub hx)
    have hconst_val : (∫ _ in B, clow ∂volume) = clow * (volume B).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
    linarith [mul_pos hclow_pos hB_meas_pos]

private lemma approx_by_pou {du₁ du₂ J : ℕ} {Ωu : Set (EuclideanSpace ℝ (Fin du₁))}
    [CompactSpace (closure Ωu)] {centers : Fin J → EuclideanSpace ℝ (Fin du₁)}
    {φ : Fin J → EuclideanSpace ℝ (Fin du₁) → ℝ} {δ η : ℝ}
    (hcenters : ∀ j, centers j ∈ closure Ωu)
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ_nn : ∀ j x, 0 ≤ φ j x)
    (hφ_supp : ∀ j x, φ j x ≠ 0 → dist x (centers j) < δ)
    (hφ_sum : ∀ x ∈ closure Ωu, ∑ j : Fin J, φ j x = 1)
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)))
    (hu_equi : ∀ x₁ x₂ : closure Ωu, dist x₁ x₂ < δ → dist (u x₁) (u x₂) < η)
    (a : Fin J → EuclideanSpace ℝ (Fin du₂))
    (ha : ∀ j, ‖a j - u ⟨centers j, hcenters j⟩‖ ≤ η) (hη : 0 ≤ η) :
    dist (⟨fun x : closure Ωu ↦ ∑ j : Fin J, φ j x.1 • a j, by fun_prop⟩ :
      C(closure Ωu, EuclideanSpace ℝ (Fin du₂))) u ≤ 2 * η := by
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  rw [dist_eq_norm, ContinuousMap.coe_mk]
  have hu_eq : u x = ∑ j : Fin J, φ j x.1 • u x := by
    rw [← Finset.sum_smul, hφ_sum x.1 x.2, one_smul]
  have hsub_eq : (∑ j : Fin J, φ j x.1 • a j) - u x = ∑ j : Fin J, φ j x.1 • (a j - u x) := by
    conv_lhs => rw [hu_eq]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub (φ j x.1) (a j) (u x)).symm
  rw [hsub_eq]
  refine (norm_sum_le Finset.univ fun j ↦ φ j x.1 • (a j - u x)).trans ?_
  have hterm : ∀ j : Fin J, ‖φ j x.1 • (a j - u x)‖ ≤ φ j x.1 * (2 * η) := fun j ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hφ_nn j x.1)]
    rcases eq_or_ne (φ j x.1) 0 with hzero | hne
    · simp [hzero]
    · have hdist_x : dist x ⟨centers j, hcenters j⟩ < δ := hφ_supp j x.1 hne
      have hdist_u : ‖u ⟨centers j, hcenters j⟩ - u x‖ < η := by
        rw [← dist_eq_norm, dist_comm]
        exact hu_equi x ⟨centers j, hcenters j⟩ hdist_x
      have hnorm_le : ‖a j - u x‖ ≤ 2 * η := by
        have htri : ‖a j - u x‖ ≤ ‖a j - u ⟨centers j, hcenters j⟩‖ +
            ‖u ⟨centers j, hcenters j⟩ - u x‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (a j - u ⟨centers j, hcenters j⟩) (u ⟨centers j, hcenters j⟩ - u x)
        linarith [ha j]
      exact mul_le_mul_of_nonneg_left hnorm_le (hφ_nn j x.1)
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
  rw [← Finset.sum_mul, hφ_sum x.1 x.2, one_mul]

private lemma encoder_integral_bound {du₁ du₂ : ℕ}
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu : Bornology.IsBounded Ωu)
    (hΩu_meas : MeasurableSet Ωu) (hV_pos : 0 < (volume Ωu).toReal)
    (φ : EuclideanSpace ℝ (Fin du₁) → ℝ) (hφ_cont : Continuous φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hw_pos : 0 < ∫ x in Ωu, φ x ∂volume)
    (c₀ : closure Ωu) (δ η δ_lift : ℝ)
    (hφ_supp : ∀ x, φ x ≠ 0 → dist x c₀.1 < δ)
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)))
    (hu_equi : ∀ x₁ x₂ : closure Ωu, dist x₁ x₂ < δ → dist (u x₁) (u x₂) < η)
    (i : Fin du₂) (liftCoord : EuclideanSpace ℝ (Fin du₁) → ℝ)
    (hlift_int : IntegrableOn liftCoord Ωu volume)
    (hlift_approx : ∀ x ∈ Ωu,
      |liftCoord x - ((volume Ωu).toReal / (∫ z in Ωu, φ z ∂volume)) * φ x *
        (zeroExtend u x i)| ≤ δ_lift) :
    |((volume Ωu).toReal)⁻¹ * (∫ x in Ωu, liftCoord x ∂volume) - u c₀ i| ≤ η + δ_lift := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu.isCompact_closure
  set V : ℝ := (volume Ωu).toReal
  set w : ℝ := ∫ x in Ωu, φ x ∂volume
  let g : EuclideanSpace ℝ (Fin du₁) → ℝ := fun x ↦ (V / w) * φ x * zeroExtend u x i
  have hg_int : IntegrableOn g Ωu volume := by
    obtain ⟨Mφ, hMφ⟩ := hΩu.isCompact_closure.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hg_meas : AEStronglyMeasurable g volume := by
      have hcoord_meas : AEStronglyMeasurable (fun x ↦ zeroExtend u x i) volume :=
        (continuous_apply i).comp_aestronglyMeasurable
          ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (aestronglyMeasurable_zeroExtend u))
      exact (continuous_const.mul hφ_cont).aestronglyMeasurable.mul hcoord_meas
    have hg_bound : ∀ x ∈ closure Ωu, ‖g x‖ ≤ |(V / w)| * Mφ * ‖u‖ := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hφ_le : |φ x| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ x hx
      have hu_le : |zeroExtend u x i| ≤ ‖u‖ :=
        (PiLp.norm_apply_le (zeroExtend u x) i).trans (norm_zeroExtend_le u x)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hφ_le (abs_nonneg _)) hu_le
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) hφ_le))
    have hg_cl : IntegrableOn g (closure Ωu) volume :=
      (integrableOn_const (C := |(V / w)| * Mφ * ‖u‖)
        (hs := hΩu.isCompact_closure.measure_lt_top.ne)).mono' hg_meas.restrict
        (ae_restrict_of_forall_mem measurableSet_closure hg_bound)
    exact hg_cl.mono_set subset_closure
  have hdiff_lift : |V⁻¹ * (∫ x in Ωu, liftCoord x ∂volume) - V⁻¹ * (∫ x in Ωu, g x ∂volume)| ≤
      δ_lift := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hV_pos), ← integral_sub hlift_int hg_int]
    have hle : ‖∫ x in Ωu, (liftCoord x - g x) ∂volume‖ ≤ δ_lift * V :=
      norm_setIntegral_le_of_norm_le_const hΩu.measure_lt_top fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact hlift_approx x hx
    rw [Real.norm_eq_abs] at hle
    calc
      V⁻¹ * |∫ x in Ωu, (liftCoord x - g x) ∂volume| ≤ V⁻¹ * (δ_lift * V) :=
        mul_le_mul_of_nonneg_left hle (inv_pos.mpr hV_pos).le
      _ = δ_lift := by field_simp [hV_pos.ne']
  have hprod_int : IntegrableOn (fun x ↦ φ x * zeroExtend u x i) Ωu volume := by
    have heq : (fun x ↦ φ x * zeroExtend u x i) = fun x ↦ (w / V) * g x := by
      ext x
      dsimp [g]
      field_simp [hV_pos.ne', hw_pos.ne']
    rw [heq]
    exact hg_int.const_mul (w / V)
  have hφ_int : IntegrableOn φ Ωu volume := by
    obtain ⟨Mφ, hMφ⟩ := hΩu.isCompact_closure.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hφ_cl : IntegrableOn φ (closure Ωu) volume :=
      (integrableOn_const (C := Mφ) (hs := hΩu.isCompact_closure.measure_lt_top.ne)).mono'
        hφ_cont.aestronglyMeasurable.restrict
        (ae_restrict_of_forall_mem measurableSet_closure fun x hx ↦ hMφ x hx)
    exact hφ_cl.mono_set subset_closure
  have hg_rewrite : V⁻¹ * (∫ x in Ωu, g x ∂volume) =
      w⁻¹ * (∫ x in Ωu, φ x * zeroExtend u x i ∂volume) := by
    have heq : g = fun x ↦ (V / w) * (φ x * zeroExtend u x i) := by
      ext x; dsimp [g]; ring
    rw [heq, integral_const_mul]
    field_simp [hV_pos.ne', hw_pos.ne']
  have hconst_rewrite : u c₀ i = w⁻¹ * (∫ x in Ωu, φ x * u c₀ i ∂volume) := by
    rw [integral_mul_const]
    change u c₀ i = w⁻¹ * (w * u c₀ i)
    field_simp [hw_pos.ne']
  have hdiff_exact : |V⁻¹ * (∫ x in Ωu, g x ∂volume) - u c₀ i| ≤ η := by
    rw [hg_rewrite, hconst_rewrite, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hw_pos),
      ← integral_sub hprod_int (hφ_int.mul_const (u c₀ i))]
    have hpt : ∀ x ∈ Ωu, ‖φ x * zeroExtend u x i - φ x * u c₀ i‖ ≤ η * φ x := fun x hx ↦ by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hφ_nn x)]
      rcases eq_or_ne (φ x) 0 with hzero | hne
      · simp [hzero]
      · have hx_cl : x ∈ closure Ωu := subset_closure hx
        have hzu : zeroExtend u x = u ⟨x, hx_cl⟩ := zeroExtend_of_mem_closure u hx_cl
        have hdist_x : dist (⟨x, hx_cl⟩ : closure Ωu) c₀ < δ := hφ_supp x hne
        have hdist_u : ‖u ⟨x, hx_cl⟩ - u c₀‖ < η := by
          rw [← dist_eq_norm]
          exact hu_equi ⟨x, hx_cl⟩ c₀ hdist_x
        have hcoord_le : |zeroExtend u x i - u c₀ i| ≤ η := by
          rw [hzu]
          exact (PiLp.norm_apply_le (u ⟨x, hx_cl⟩ - u c₀) i).trans hdist_u.le
        rw [mul_comm η (φ x)]
        exact mul_le_mul_of_nonneg_left hcoord_le (hφ_nn x)
    have hint_le : ‖∫ x in Ωu, (φ x * zeroExtend u x i - φ x * u c₀ i) ∂volume‖ ≤
        ∫ x in Ωu, η * φ x ∂volume :=
      norm_integral_le_of_norm_le (hφ_int.const_mul η) (ae_restrict_of_forall_mem hΩu_meas hpt)
    have hrhs : ∫ x in Ωu, η * φ x ∂volume = η * w := by
      simpa only [w] using integral_const_mul η φ
    rw [Real.norm_eq_abs] at hint_le
    calc
      w⁻¹ * |∫ x in Ωu, (φ x * zeroExtend u x i - φ x * u c₀ i) ∂volume| ≤ w⁻¹ * (η * w) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq hrhs) (inv_pos.mpr hw_pos).le
      _ = η := by field_simp [hw_pos.ne']
  exact (abs_sub_le _ (V⁻¹ * ∫ x in Ωu, g x ∂volume) _).trans (by linarith)

private noncomputable def liftRaw {du₁ du₂ dc : ℕ} (lifting : ANNChain (du₂ + du₁) dc)
    (u : EuclideanSpace ℝ (Fin du₁) → EuclideanSpace ℝ (Fin du₂))
    (x : EuclideanSpace ℝ (Fin du₁)) : EuclideanSpace ℝ (Fin dc) :=
  WithLp.toLp 2 (lifting.realize Real.sigmoid (joinEuclid (u x) x).ofLp)

private lemma integrableOn_liftRaw {du₁ du₂ dc : ℕ} (lifting : ANNChain (du₂ + du₁) dc)
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu : Bornology.IsBounded Ωu)
    (u : C(closure Ωu, EuclideanSpace ℝ (Fin du₂))) :
    IntegrableOn (liftRaw lifting (zeroExtend u)) Ωu volume := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu.isCompact_closure
  obtain ⟨Mx, hMx⟩ := hΩu.isCompact_closure.isBounded.subset_closedBall 0
  let G : EuclideanSpace ℝ (Fin du₂) × EuclideanSpace ℝ (Fin du₁) →
      EuclideanSpace ℝ (Fin dc) :=
    fun p ↦ WithLp.toLp 2 (lifting.realize Real.sigmoid (joinEuclid p.1 p.2).ofLp)
  have hG_cont : Continuous G :=
    (PiLp.continuous_toLp 2 _).comp ((lifting.continuous_realize continuous_sigmoid).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_joinEuclid))
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin du₂)) ‖u‖ ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin du₁)) Mx) :=
    (isCompact_closedBall 0 ‖u‖).prod (isCompact_closedBall 0 Mx)
  obtain ⟨MG, hMG⟩ := hK.exists_bound_of_continuousOn hG_cont.continuousOn
  have hbound : ∀ x ∈ closure Ωu, ‖liftRaw lifting (zeroExtend u) x‖ ≤ MG := fun x hx_cl ↦ by
    have hu_ball : zeroExtend u x ∈ closedBall (0 : EuclideanSpace ℝ (Fin du₂)) ‖u‖ := by
      rw [mem_closedBall, dist_zero_right]
      exact norm_zeroExtend_le u x
    exact hMG (zeroExtend u x, x) ⟨hu_ball, hMx hx_cl⟩
  have hint_cl : IntegrableOn (liftRaw lifting (zeroExtend u)) (closure Ωu) volume :=
    (integrableOn_const (C := MG) (hs := hΩu.isCompact_closure.measure_lt_top.ne)).mono'
      (hG_cont.comp_aestronglyMeasurable
        ((aestronglyMeasurable_zeroExtend u).prodMk
          measurable_id.aemeasurable.aestronglyMeasurable)).restrict
      (ae_restrict_of_forall_mem measurableSet_closure hbound)
  exact hint_cl.mono_set subset_closure

private noncomputable def pouDecodeVec (M : ℝ) (J du₂ : ℕ)
    (q : EuclideanSpace ℝ (Fin (J * du₂))) (j : Fin J) : EuclideanSpace ℝ (Fin du₂) :=
  WithLp.toLp 2 (fun i ↦ clampedLogit M (q (finProdFinEquiv (j, i))))

private lemma continuous_pouDecodeVec {M : ℝ} (hM : 0 < M) (J du₂ : ℕ) (j : Fin J) :
    Continuous (pouDecodeVec M J du₂ · j) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_clampedLogit hM).comp
    ((PiLp.continuous_apply 2 (fun _ : Fin (J * du₂) ↦ ℝ) (finProdFinEquiv (j, i))))

private noncomputable def pouDecodeFun {du₁ : ℕ} (M : ℝ) (J du₂ : ℕ)
    (Ωu : Set (EuclideanSpace ℝ (Fin du₁)))
    (φ : Fin J → EuclideanSpace ℝ (Fin du₁) → ℝ) (hφ_cont : ∀ j, Continuous (φ j))
    (q : EuclideanSpace ℝ (Fin (J * du₂))) : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)) where
  toFun x := ∑ j : Fin J, φ j x.1 • pouDecodeVec M J du₂ q j
  continuous_toFun := by fun_prop

private lemma continuous_pouDecodeFun {du₁ : ℕ} {M : ℝ} (hM : 0 < M) (J du₂ : ℕ)
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} [CompactSpace (closure Ωu)]
    (φ : Fin J → EuclideanSpace ℝ (Fin du₁) → ℝ) (hφ_cont : ∀ j, Continuous (φ j))
    (hφ_nn : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x ∈ closure Ωu, ∑ j : Fin J, φ j x = 1) :
    Continuous (pouDecodeFun M J du₂ Ωu φ hφ_cont) := by
  classical
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine continuous_iff_continuousAt.mpr fun q₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨1, zero_lt_one, fun q _ ↦ ?_⟩
    have heq : pouDecodeFun M 0 du₂ Ωu φ hφ_cont q = pouDecodeFun M 0 du₂ Ωu φ hφ_cont q₀ := by
      ext x i
      simp [pouDecodeFun]
    rw [heq, dist_self]
    exact hε
  · rw [Metric.continuous_iff]
    intro q₀ ε hε
    have hloc : ∀ j : Fin J, ∃ δ > 0, ∀ q, dist q q₀ < δ →
        dist (pouDecodeVec M J du₂ q j) (pouDecodeVec M J du₂ q₀ j) < ε / 2 := fun j ↦
      Metric.continuousAt_iff.mp (continuous_pouDecodeVec hM J du₂ j).continuousAt (ε / 2)
        (half_pos hε)
    choose δ hδ_pos hδ_spec using hloc
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δ,
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j, fun q hq ↦ ?_⟩
    have hdist_le : dist (pouDecodeFun M J du₂ Ωu φ hφ_cont q)
        (pouDecodeFun M J du₂ Ωu φ hφ_cont q₀) ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (half_pos hε).le]
      intro x
      rw [dist_eq_norm]
      change ‖∑ j : Fin J, φ j x.1 • pouDecodeVec M J du₂ q j -
          ∑ j : Fin J, φ j x.1 • pouDecodeVec M J du₂ q₀ j‖ ≤ ε / 2
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin J,
          ‖φ j x.1 • pouDecodeVec M J du₂ q j - φ j x.1 • pouDecodeVec M J du₂ q₀ j‖ ≤
            φ j x.1 * (ε / 2) := fun j ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hφ_nn j x.1), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left
          (hδ_spec j q (hq.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))).le (hφ_nn j x.1)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_)
      rw [← Finset.sum_mul, hφ_sum x.1 x.2, one_mul]
    linarith

end UATHelpers

/-- **Universal Approximation Theorem for Nonlocal Neural Operators (Lanthaler–Li–Stuart 2025)**:
for bounded measurable regular domains `Ωu, Ωv` with `Ωu` nonempty, every continuous operator
`Ψ : C(closure Ωu, ℝ^{du₂}) → C(closure Ωv, ℝ^{dv₂})` can be uniformly approximated on any compact
subset `K ⊆ C(closure Ωu, ℝ^{du₂})` to arbitrary accuracy `ε > 0` by a single-hidden-layer
averaging-kernel `Real.sigmoid` Nonlocal Neural Operator. -/
theorem exists_singleHidden_approx_compact {du₁ du₂ dv₁ dv₂ : ℕ}
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu_bound : Bornology.IsBounded Ωu)
    (hΩu_reg : closure Ωu ⊆ closure (interior Ωu)) (hΩu_meas : MeasurableSet Ωu)
    (hΩu_ne : Ωu.Nonempty)
    {Ωv : Set (EuclideanSpace ℝ (Fin dv₁))} (hΩv_bound : Bornology.IsBounded Ωv)
    {Ψ : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)) →
      C(closure Ωv, EuclideanSpace ℝ (Fin dv₂))}
    (hΨ : Continuous Ψ) {K : Set C(closure Ωu, EuclideanSpace ℝ (Fin du₂))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (dc : ℕ) (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
      (projection : ANNChain (dc + dv₁) dv₂),
      ∀ u ∈ K, ∀ y : closure Ωv,
        ‖evalContinuousSingleHidden lifting scale projection Ωu Ωv u y - Ψ u y‖ < ε := by
  have : CompactSpace (closure Ωu) := isCompact_iff_compactSpace.mp hΩu_bound.isCompact_closure
  have : CompactSpace (closure Ωv) := isCompact_iff_compactSpace.mp hΩv_bound.isCompact_closure
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, ANNChain.single ⟨0, 0⟩, 1, ANNChain.single ⟨0, 0⟩, fun _ hu ↦ False.elim hu⟩
  · have hV_pos : 0 < (volume Ωu).toReal := by
      obtain ⟨x₀, hx₀⟩ := hΩu_ne
      obtain ⟨z, hz, _⟩ := Metric.mem_closure_iff.mp (hΩu_reg (subset_closure hx₀)) 1 zero_lt_one
      have hvol_pos : 0 < volume Ωu :=
        (isOpen_interior.measure_pos volume ⟨z, hz⟩).trans_le (measure_mono interior_subset)
      exact ENNReal.toReal_pos hvol_pos.ne' hΩu_bound.measure_lt_top.ne
    obtain ⟨r, hr, hΨ_mod⟩ := exists_uniform_modulus_on_compact hK hΨ (half_pos hε)
    set η : ℝ := r / 3
    set η' : ℝ := r / (6 * ((du₂ : ℝ) + 1))
    set δ_lift : ℝ := min 1 (r / (6 * ((du₂ : ℝ) + 1)))
    have hη_pos : 0 < η := by positivity
    have hη'_pos : 0 < η' := by positivity
    have hδ_lift_pos : 0 < δ_lift := by positivity
    obtain ⟨δ, hδ, hK_equi⟩ := exists_equicontinuous_radius hK hη'_pos
    obtain ⟨J, centers, φ, hcenters, hφ_cont, hφ_nn, hφ_supp, hφ_sum, hw_pos⟩ :=
      exists_pou_on_closure hΩu_bound hΩu_reg hΩu_ne hδ
    let dc := J * du₂
    let V : ℝ := (volume Ωu).toReal
    let scale : ℝ := V⁻¹
    obtain ⟨Ru, hRu⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨Mx, hMx⟩ := hΩu_bound.isCompact_closure.isBounded.subset_closedBall 0
    have hRu_nn : 0 ≤ Ru := by
      obtain ⟨u₀, hu₀⟩ := hK_ne
      exact dist_nonneg.trans (mem_closedBall.mp (hRu hu₀))
    let K_lift : Set (EuclideanSpace ℝ (Fin (du₂ + du₁))) := closedBall 0 (Ru + Mx)
    have hK_lift : IsCompact K_lift := isCompact_closedBall 0 (Ru + Mx)
    let g_lift : EuclideanSpace ℝ (Fin (du₂ + du₁)) → EuclideanSpace ℝ (Fin dc) :=
      fun p ↦ WithLp.toLp 2 fun k ↦
        let ji := finProdFinEquiv.symm k
        (V / (∫ z in Ωu, φ ji.1 z ∂volume)) * φ ji.1 (sndEuclid p) * fstEuclid p ji.2
    have hg_lift_cont : Continuous g_lift := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
      let ji := finProdFinEquiv.symm k
      exact ((continuous_const.mul ((hφ_cont ji.1).comp continuous_sndEuclid)).mul
        ((PiLp.continuous_apply 2 _ ji.2).comp continuous_fstEuclid))
    obtain ⟨lifting, hlifting⟩ :=
      exists_annChain_sigmoid_approx_compact hK_lift hg_lift_cont.continuousOn hδ_lift_pos
    let M : ℝ := Ru + η' + δ_lift + 1
    have hM_pos : 0 < M := by positivity
    let decode := pouDecodeFun M J du₂ Ωu φ hφ_cont
    have hdecode_cont : Continuous decode :=
      continuous_pouDecodeFun hM_pos J du₂ φ hφ_cont hφ_nn hφ_sum
    let K_proj : Set (EuclideanSpace ℝ (Fin (dc + dv₁))) :=
      (fun p : EuclideanSpace ℝ (Fin dc) × closure Ωv ↦ joinEuclid p.1 p.2.1) ''
        (closedBall (0 : EuclideanSpace ℝ (Fin dc)) (Real.sqrt dc + 1) ×ˢ univ)
    have hK_proj_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin dc)) (Real.sqrt dc + 1) ×ˢ
        (univ : Set (closure Ωv))) :=
      (isCompact_closedBall 0 (Real.sqrt dc + 1)).prod isCompact_univ
    have hK_proj : IsCompact K_proj :=
      hK_proj_comp.image (continuous_joinEuclid.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)))
    have hmem_v : ∀ z : K_proj, sndEuclid z.1 ∈ closure Ωv := fun z ↦ by
      obtain ⟨⟨q, y⟩, _, hq⟩ := z.2
      rw [← hq, sndEuclid_joinEuclid]
      exact y.2
    let f_proj_sub : K_proj → EuclideanSpace ℝ (Fin dv₂) :=
      fun z ↦ (Ψ (decode (fstEuclid z.1))) ⟨sndEuclid z.1, hmem_v z⟩
    have hf_proj_cont : Continuous f_proj_sub := by
      have h1 : Continuous (fun z : K_proj ↦ Ψ (decode (fstEuclid z.1))) :=
        hΨ.comp (hdecode_cont.comp (continuous_fstEuclid.comp continuous_subtype_val))
      have h2 : Continuous (fun z : K_proj ↦ (⟨sndEuclid z.1, hmem_v z⟩ : closure Ωv)) :=
        (continuous_sndEuclid.comp continuous_subtype_val).subtype_mk hmem_v
      exact continuous_eval.comp (h1.prodMk h2)
    obtain ⟨F_proj, hF_proj_cont, hF_proj_eq⟩ :=
      exists_continuous_extension_euclid hK_proj f_proj_sub hf_proj_cont
    obtain ⟨projection, hprojection⟩ :=
      exists_annChain_sigmoid_approx_compact hK_proj hF_proj_cont.continuousOn
        (show 0 < ε / 3 from by positivity)
    refine ⟨dc, lifting, scale, projection, fun u hu y ↦ ?_⟩
    let h_u : EuclideanSpace ℝ (Fin dc) := WithLp.toLp 2 (multidimAct Real.sigmoid
      (scale • ∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume).ofLp)
    have hh_norm : h_u ∈ closedBall (0 : EuclideanSpace ℝ (Fin dc)) (Real.sqrt dc + 1) := by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖h_u‖ ^ 2 ≤ (Real.sqrt dc + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin dc, ‖h_u.ofLp k‖ ^ 2 ≤ 1 := fun k ↦ by
          have hk_val : h_u.ofLp k = Real.sigmoid
              ((scale • ∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume).ofLp k) := rfl
          rw [hk_val, Real.norm_eq_abs, abs_of_pos (Real.sigmoid_pos _)]
          nlinarith [Real.sigmoid_pos
            ((scale • ∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume).ofLp k),
            Real.sigmoid_lt_one
              ((scale • ∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume).ofLp k)]
        calc
          ∑ k : Fin dc, ‖h_u.ofLp k‖ ^ 2 ≤ ∑ _k : Fin dc, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
          _ = (dc : ℝ) := by simp
          _ = (Real.sqrt dc) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg dc)).symm
          _ ≤ (Real.sqrt dc + 1) ^ 2 := by
            nlinarith [Real.sqrt_nonneg dc]
      exact le_of_sq_le_sq hsq (by positivity)
    have hu_norm : ‖u‖ ≤ Ru := by
      simpa only [mem_closedBall, dist_zero_right] using hRu hu
    have hdecode_dist : dist (decode h_u) u ≤ 2 * η := by
      refine approx_by_pou hcenters hφ_cont hφ_nn hφ_supp hφ_sum u
        (fun x₁ x₂ hx ↦ (hK_equi u hu x₁ x₂ hx).trans_le (by
          dsimp [η']; rw [div_le_div_iff_of_pos_left hr (by positivity) (by positivity)]
          linarith [show (0 : ℝ) ≤ du₂ from Nat.cast_nonneg du₂]))
        (pouDecodeVec M J du₂ h_u) (fun j ↦ ?_) hη_pos.le
      refine (norm_euclid_le_sum_abs _).trans ?_
      have hint_raw : IntegrableOn (liftRaw lifting (zeroExtend u)) Ωu volume :=
        integrableOn_liftRaw lifting hΩu_bound u
      have hcoord_le : ∀ i : Fin du₂,
          |(pouDecodeVec M J du₂ h_u j) i - u ⟨centers j, hcenters j⟩ i| ≤ η' + δ_lift :=
        fun i ↦ by
          let k : Fin dc := finProdFinEquiv (j, i)
          let liftCoord : EuclideanSpace ℝ (Fin du₁) → ℝ :=
            fun x ↦ liftRaw lifting (zeroExtend u) x k
          have hlift_int : IntegrableOn liftCoord Ωu volume :=
            (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hint_raw
          have hcomm : (∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume) k =
              ∫ x in Ωu, liftCoord x ∂volume :=
            ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hint_raw).symm
          have happrox : ∀ x ∈ Ωu,
              |liftCoord x - (V / (∫ z in Ωu, φ j z ∂volume)) * φ j x * (zeroExtend u x i)| ≤
                δ_lift := fun x hx ↦ by
            have hx_cl : x ∈ closure Ωu := subset_closure hx
            have hx_ball : ‖x‖ ≤ Mx := by
              simpa only [mem_closedBall, dist_zero_right] using hMx hx_cl
            have hzu : ‖zeroExtend u x‖ ≤ Ru := (norm_zeroExtend_le u x).trans hu_norm
            have hp_mem : joinEuclid (zeroExtend u x) x ∈ K_lift := by
              rw [mem_closedBall, dist_zero_right]
              exact (norm_joinEuclid_le _ _).trans (add_le_add hzu hx_ball)
            have hnorm_lt := hlifting (joinEuclid (zeroExtend u x) x) hp_mem
            have hk_sub : liftCoord x - (V / (∫ z in Ωu, φ j z ∂volume)) * φ j x *
                (zeroExtend u x i) =
                ((WithLp.toLp 2 (lifting.realize Real.sigmoid
                  (joinEuclid (zeroExtend u x) x).ofLp) : EuclideanSpace ℝ (Fin dc)) -
                  g_lift (joinEuclid (zeroExtend u x) x)) k := by
              change liftRaw lifting (zeroExtend u) x k - _ = _
              dsimp [liftRaw, g_lift, k]
              simp only [Equiv.symm_apply_apply, sndEuclid_joinEuclid, fstEuclid_joinEuclid]
            rw [hk_sub]
            exact (PiLp.norm_apply_le _ k).trans hnorm_lt.le
          have hbound_k := encoder_integral_bound hΩu_bound hΩu_meas hV_pos (φ j) (hφ_cont j)
            (hφ_nn j) (hw_pos j) ⟨centers j, hcenters j⟩ δ η' δ_lift
            (fun x hx ↦ hφ_supp j x hx) u (hK_equi u hu) i liftCoord hlift_int happrox
          let s_k : ℝ := V⁻¹ * (∫ x in Ωu, liftCoord x ∂volume)
          have huc_le : |u ⟨centers j, hcenters j⟩ i| ≤ Ru :=
            (PiLp.norm_apply_le _ i).trans ((ContinuousMap.norm_coe_le_norm u _).trans hu_norm)
          have hs_mem : s_k ∈ Icc (-M) M := by
            have hs_abs : |s_k| ≤ Ru + η' + δ_lift := by
              have htri : |s_k| ≤ |s_k - u ⟨centers j, hcenters j⟩ i| +
                  |u ⟨centers j, hcenters j⟩ i| := by
                simpa [sub_add_cancel] using abs_add_le (s_k - u ⟨centers j, hcenters j⟩ i)
                  (u ⟨centers j, hcenters j⟩ i)
              linarith [hbound_k, huc_le]
            exact abs_le.mp (hs_abs.trans (by linarith))
          have hdec_eq : (pouDecodeVec M J du₂ h_u j) i = s_k := by
            change clampedLogit M (h_u k) = s_k
            have hhk : h_u k = Real.sigmoid s_k := by
              change Real.sigmoid
                  (scale * (∫ x in Ωu, liftRaw lifting (zeroExtend u) x ∂volume) k) =
                Real.sigmoid s_k
              rw [hcomm]
            rw [hhk, clampedLogit_sigmoid hs_mem]
          simpa only [hdec_eq] using hbound_k
      calc
        ∑ i : Fin du₂, |(pouDecodeVec M J du₂ h_u j) i - u ⟨centers j, hcenters j⟩ i|
          ≤ ∑ _i : Fin du₂, (η' + δ_lift) := Finset.sum_le_sum fun i _ ↦ hcoord_le i
        _ = (du₂ : ℝ) * (η' + δ_lift) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (du₂ : ℝ) * (r / (6 * ((du₂ : ℝ) + 1)) + r / (6 * ((du₂ : ℝ) + 1))) := by
          gcongr; exact min_le_right _ _
        _ ≤ r / 3 := by
          have h1 : (du₂ : ℝ) * (r / (6 * ((du₂ : ℝ) + 1)) + r / (6 * ((du₂ : ℝ) + 1))) =
              ((du₂ : ℝ) / ((du₂ : ℝ) + 1)) * (r / 3) := by
            have hnz : ((du₂ : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hnz]
            ring
          rw [h1]
          refine mul_le_of_le_one_left (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
    have hdecode_lt : dist (decode h_u) u < r := hdecode_dist.trans_lt (by dsimp [η]; linarith)
    have hΨ_err : dist (Ψ (decode h_u)) (Ψ u) < ε / 2 := hΨ_mod u hu (decode h_u) hdecode_lt
    have hop_pt :
        dist (evalContinuousSingleHidden lifting scale projection Ωu Ωv u y)
          (Ψ (decode h_u) y) ≤ ε / 3 := by
      rw [dist_eq_norm, evalContinuousSingleHidden_apply, realize_singleHidden_apply]
      have hlifting_eq : (fun x ↦ (singleHidden lifting scale projection).evalLifting
          (zeroExtend u) x) = liftRaw lifting (zeroExtend u) :=
        funext fun x ↦ by simp only [evalLifting_def, singleHidden_def, liftRaw]
      rw [hlifting_eq]
      change ‖(WithLp.toLp 2 (projection.realize Real.sigmoid (joinEuclid h_u y.1).ofLp) :
          EuclideanSpace ℝ (Fin dv₂)) - Ψ (decode h_u) y‖ ≤ ε / 3
      have hy_mem : joinEuclid h_u y.1 ∈ K_proj := ⟨(h_u, y), ⟨hh_norm, mem_univ y⟩, rfl⟩
      have hf_eq : F_proj (joinEuclid h_u y.1) = Ψ (decode h_u) y := by
        rw [hF_proj_eq ⟨joinEuclid h_u y.1, hy_mem⟩]
        dsimp [f_proj_sub]
        simp only [fstEuclid_joinEuclid]
        congr 1
        ext j
        exact congrArg (fun z ↦ z j) (sndEuclid_joinEuclid h_u y.1)
      rw [← hf_eq]
      exact (hprojection (joinEuclid h_u y.1) hy_mem).le
    have hΨ_pt : dist (Ψ (decode h_u) y) (Ψ u y) < ε / 2 :=
      (ContinuousMap.dist_apply_le_dist y).trans_lt hΨ_err
    rw [← dist_eq_norm]
    exact (dist_triangle _ (Ψ (decode h_u) y) _).trans_lt (by linarith)

/-- Specialization of `exists_singleHidden_approx_compact` to open bounded domains `Ωu, Ωv`. -/
theorem exists_singleHidden_approx_open {du₁ du₂ dv₁ dv₂ : ℕ}
    {Ωu : Set (EuclideanSpace ℝ (Fin du₁))} (hΩu_open : IsOpen Ωu)
    (hΩu_bound : Bornology.IsBounded Ωu) (hΩu_ne : Ωu.Nonempty)
    {Ωv : Set (EuclideanSpace ℝ (Fin dv₁))} (_hΩv_open : IsOpen Ωv)
    (hΩv_bound : Bornology.IsBounded Ωv)
    {Ψ : C(closure Ωu, EuclideanSpace ℝ (Fin du₂)) →
      C(closure Ωv, EuclideanSpace ℝ (Fin dv₂))}
    (hΨ : Continuous Ψ) {K : Set C(closure Ωu, EuclideanSpace ℝ (Fin du₂))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (dc : ℕ) (lifting : ANNChain (du₂ + du₁) dc) (scale : ℝ)
      (projection : ANNChain (dc + dv₁) dv₂),
      (∀ u ∈ K, ∀ y : closure Ωv,
        ‖evalContinuousSingleHidden lifting scale projection Ωu Ωv u y - Ψ u y‖ < ε) ∧
      (∀ u ∈ K, ∀ (y : EuclideanSpace ℝ (Fin dv₁)) (hy : y ∈ Ωv),
        ‖(singleHidden lifting scale projection).realize Ωu Ωv (zeroExtend u) y -
          Ψ u ⟨y, subset_closure hy⟩‖ < ε) := by
  have hΩu_reg : closure Ωu ⊆ closure (interior Ωu) := by rw [hΩu_open.interior_eq]
  obtain ⟨dc, lifting, scale, projection, happrox⟩ :=
    exists_singleHidden_approx_compact hΩu_bound hΩu_reg hΩu_open.measurableSet hΩu_ne hΩv_bound
      hΨ hK hε
  refine ⟨dc, lifting, scale, projection, happrox, fun u hu y hy ↦ ?_⟩
  simpa only [evalContinuousSingleHidden_apply] using happrox u hu ⟨y, subset_closure hy⟩

/-- Non-vacuity witness: there exists a positive-channel single-hidden-layer averaging-kernel
Nonlocal Neural Operator approximating the identity operator on `C(closure (ball 0 1), ℝ)` within
`1 / 4` on the two-point compact set `{0, 1}`. -/
theorem exists_singleHidden_approx_nonzero :
    ∃ (dc : ℕ) (lifting : ANNChain (1 + 1) dc) (scale : ℝ)
      (projection : ANNChain (dc + 1) 1),
      0 < dc ∧
        ∀ u ∈ insert
            (ContinuousMap.const (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
              (0 : EuclideanSpace ℝ (Fin 1)))
            (Set.singleton
              (ContinuousMap.const (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
                (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))))),
          ∀ y : closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
            ‖evalContinuousSingleHidden lifting scale projection
                (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
                (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u y - u y‖ < 1 / 4 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
  let c₀ : C(closure Ω, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ 0
  let c₁ : C(closure Ω, EuclideanSpace ℝ (Fin 1)) :=
    ContinuousMap.const _ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let K : Set C(closure Ω, EuclideanSpace ℝ (Fin 1)) := insert c₀ {c₁}
  have hK : IsCompact K := isCompact_singleton.insert c₀
  obtain ⟨dc, lifting, scale, projection, happrox, _⟩ :=
    exists_singleHidden_approx_open isOpen_ball isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩
      isOpen_ball isBounded_ball (Ψ := id) continuous_id hK (by norm_num : (0 : ℝ) < 1 / 4)
  have hdc_pos : 0 < dc := by
    by_contra hdc0
    have hdc : dc = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hdc0)
    subst hdc
    have hy₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure Ω :=
      subset_closure (mem_ball_self zero_lt_one)
    have h0 := happrox c₀ (mem_insert _ _) ⟨0, hy₀⟩
    have h1 := happrox c₁ (mem_insert_of_mem _ (mem_singleton _)) ⟨0, hy₀⟩
    have heq_op : evalContinuousSingleHidden lifting scale projection Ω Ω c₀ ⟨0, hy₀⟩ =
        evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩ := by
      simp only [evalContinuousSingleHidden_apply]
      exact congrArg (fun f ↦ f 0)
        (zero_channel_independent_of_input (singleHidden lifting scale projection) Ω Ω
          (zeroExtend c₀) (zeroExtend c₁))
    have hnorm_pt : ‖c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩‖ = 1 := by
      have hc₀_val : c₀ ⟨0, hy₀⟩ = 0 := rfl
      have hc₁_val : c₁ ⟨0, hy₀⟩ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := rfl
      rw [hc₀_val, hc₁_val, sub_zero, EuclideanSpace.norm_eq]
      simp
    have htri : ‖c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩‖ ≤
        ‖c₁ ⟨0, hy₀⟩ - evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩‖ +
        ‖evalContinuousSingleHidden lifting scale projection Ω Ω c₀ ⟨0, hy₀⟩ -
          c₀ ⟨0, hy₀⟩‖ := by
      rw [heq_op]
      simpa [sub_add_sub_cancel] using
        norm_add_le
          (c₁ ⟨0, hy₀⟩ - evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩)
          (evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩)
    rw [norm_sub_rev] at h1
    dsimp only [id_eq] at h0 h1
    linarith
  exact ⟨dc, lifting, scale, projection, hdc_pos, happrox⟩

/-- Sharpness witness for `dc > 0`: no zero-channel (`dc = 0`) single-hidden-layer Nonlocal
Neural Operator can approximate the identity operator within `1 / 4` on `{0, 1}`. -/
theorem not_exists_zeroChannel_approx_id :
    ¬ ∃ (lifting : ANNChain (1 + 1) 0) (scale : ℝ) (projection : ANNChain (0 + 1) 1),
        ∀ u ∈ insert
            (ContinuousMap.const (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
              (0 : EuclideanSpace ℝ (Fin 1)))
            (Set.singleton
              (ContinuousMap.const (closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
                (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))))),
          ∀ y : closure (ball (0 : EuclideanSpace ℝ (Fin 1)) 1),
            ‖evalContinuousSingleHidden lifting scale projection
                (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
                (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) u y - u y‖ < 1 / 4 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
  let c₀ : C(closure Ω, EuclideanSpace ℝ (Fin 1)) := ContinuousMap.const _ 0
  let c₁ : C(closure Ω, EuclideanSpace ℝ (Fin 1)) :=
    ContinuousMap.const _ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
  rintro ⟨lifting, scale, projection, happrox⟩
  have hy₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure Ω :=
    subset_closure (mem_ball_self zero_lt_one)
  have h0 := happrox c₀ (mem_insert _ _) ⟨0, hy₀⟩
  have h1 := happrox c₁ (mem_insert_of_mem _ (mem_singleton _)) ⟨0, hy₀⟩
  have heq_op : evalContinuousSingleHidden lifting scale projection Ω Ω c₀ ⟨0, hy₀⟩ =
      evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩ := by
    simp only [evalContinuousSingleHidden_apply]
    exact congrArg (fun f ↦ f 0)
      (zero_channel_independent_of_input (singleHidden lifting scale projection) Ω Ω
        (zeroExtend c₀) (zeroExtend c₁))
  have hnorm_pt : ‖c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩‖ = 1 := by
    have hc₀_val : c₀ ⟨0, hy₀⟩ = 0 := rfl
    have hc₁_val : c₁ ⟨0, hy₀⟩ = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := rfl
    rw [hc₀_val, hc₁_val, sub_zero, EuclideanSpace.norm_eq]
    simp
  have htri : ‖c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩‖ ≤
      ‖c₁ ⟨0, hy₀⟩ - evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩‖ +
      ‖evalContinuousSingleHidden lifting scale projection Ω Ω c₀ ⟨0, hy₀⟩ -
        c₀ ⟨0, hy₀⟩‖ := by
    rw [heq_op]
    simpa [sub_add_sub_cancel] using
      norm_add_le
        (c₁ ⟨0, hy₀⟩ - evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩)
        (evalContinuousSingleHidden lifting scale projection Ω Ω c₁ ⟨0, hy₀⟩ - c₀ ⟨0, hy₀⟩)
  rw [norm_sub_rev] at h1
  linarith

end NonlocalNeuralOperator

end PaperLib.NeuralNetwork

