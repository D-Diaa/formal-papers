module

public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Birkhoff

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Transfer Operator, Birkhoff Contraction, and Poisson Equation

Standard-Lean-axiom spectral-gap machinery for the projective Markov chain $X_n = x \cdot M_{0,n}$
of a uniformly bounded critical positive-matrix random walk:

1. Transfer operator $P f(x) = \int_E f(x \cdot M(y))\,\mathrm{d}\nu(y)$ and its iterates
   $P^n f(x) = \int_{E^{\mathbb{N}}} f(X_n(x, e))\,\mathrm{d}\mathbb{P}_\nu(e)$, together with the
   semigroup identities $P^{n+1} = P \circ P^n = P^n \circ P$ and $P^{m+n} = P^m \circ P^n$.
2. Uniform geometric convergence of $P^n f$ to a constant for bounded $d_{\mathrm{H}}$-Lipschitz
   functions $f$ on $\Delta_{p-1}$, driven by Birkhoff's projective contraction on
   $\mathcal{S}^+(\delta^{-1})$.
3. Identification of the drift limit as $0$ under criticality (H4), and existence of the bounded,
   $d_{\mathrm{H}}$-Lipschitz Neumann-series solution $\theta = \sum_{n=0}^\infty P^n g$ to
   Poisson's equation $\theta - P\theta = g$.

## Main results

- `PaperLib.ProbabilityTheory.exists_limit_posMatrixOpIter`: uniform geometric convergence of
  $P^n f$ on $\Delta_{p-1}$ for bounded $d_{\mathrm{H}}$-Lipschitz functions.
- `PaperLib.ProbabilityTheory.posMatrixPoisson_eq_drift_add_op`: Poisson equation
  $\theta(x) = g(x) + (P \theta)(x)$ for all $x \in \Delta_{p-1}$ under (H1), (H3), and (H4).

## References

- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*, Ann. Inst. Henri Poincaré Probab. Stat. **52**
  (2016), 503–574, `doi:10.1214/15-aihp668`.
- C. Pham, *Conditioned limit theorems for products of positive random matrices*, ALEA Lat. Am. J.
  Probab. Math. Stat. **15** (2018), 67–100, `doi:10.30757/alea.v15-04`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York (1981),
  `doi:10.1007/0-387-32792-4`.

## Tags

positive matrices, transfer operator, Birkhoff contraction, Poisson equation
-/

public section

open Matrix Convexity MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

section Helpers

variable {p : ℕ} {E : Type*} [MeasurableSpace E]

/-- Helper: product a.e. property from componentwise a.e. properties on probability spaces. -/
theorem ae_prod_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ρ : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {P : α → Prop} {Q : β → Prop} (hP : ∀ᵐ a ∂μ, P a) (hQ : ∀ᵐ b ∂ρ, Q b) :
    ∀ᵐ q ∂(μ.prod ρ), P q.1 ∧ Q q.2 := by
  have h1 : ∀ᵐ q ∂(μ.prod ρ), P q.1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rwa [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : ∀ᵐ q ∂(μ.prod ρ), Q q.2 := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rwa [Measure.map_snd_prod, measure_univ, one_smul]
  exact h1.and h2

/-- Under (H3), every coordinate of a finite i.i.d. prefix lies in $\mathcal{S}^+(\delta^{-1})$
almost surely. -/
theorem ae_infinitePi_fin_bounded {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) (n : ℕ) :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)),
      ∀ i : Fin n, IsBoundedPositiveMatrix δ⁻¹ (mat (u i)) := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  rw [ae_all_iff]
  intro i
  have hmap : (Measure.infinitePi (fun _ : Fin n ↦ ν)).map (fun u : Fin n → E ↦ u i) = ν :=
    Measure.infinitePi_map_eval _ i
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (by rwa [hmap])

/-- Explicit coordinate characterization of the standard simplex range in $\mathbb{R}^p$. -/
theorem range_stdSimplex_weights_eq (p : ℕ) :
    Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) =
      {x : Fin p → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun i ↦ t.nonneg i, by simp⟩
  · rintro ⟨hnn, hsum⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm x, ?_, ?_⟩, by ext i; rfl⟩
    · intro i; exact hnn i
    · simpa [Finsupp.sum_fintype] using hsum

/-- Compactness of the standard simplex image in $\mathbb{R}^p$. -/
theorem isCompact_range_stdSimplex (p : ℕ) :
    IsCompact (Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) := by
  rw [range_stdSimplex_weights_eq]
  have hclosed : IsClosed {x : Fin p → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
    have h1 : IsClosed {x : Fin p → ℝ | ∀ i, 0 ≤ x i} := by
      have hEq : {x : Fin p → ℝ | ∀ i, 0 ≤ x i} =
          ⋂ i : Fin p, {x : Fin p → ℝ | 0 ≤ x i} := by
        ext x; simp
      rw [hEq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin p → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  refine (isCompact_univ_pi fun _ : Fin p ↦
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun x ⟨hnn, hsum⟩ i _ ↦ ⟨hnn i, ?_⟩
  calc x i ≤ ∑ j : Fin p, x j :=
        Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
    _ = 1 := hsum

/-- Measurability of the standard simplex image in $\mathbb{R}^p$. -/
theorem measurableSet_range_stdSimplex (p : ℕ) :
    MeasurableSet (Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :=
  (isCompact_range_stdSimplex p).isClosed.measurableSet

/-- Finite-range Bochner integral of a sum of integrable functions. -/
theorem integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (n : ℕ) (hf : ∀ k < n, Integrable (f k) μ) :
    ∫ a, (∑ k ∈ Finset.range n, f k a) ∂μ =
      ∑ k ∈ Finset.range n, ∫ a, f k a ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : ∀ k < n, Integrable (f k) μ := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hsum_int : Integrable (fun a ↦ ∑ k ∈ Finset.range n, f k a) μ := by
      clear ih hf
      revert hlt
      induction n with
      | zero => intro _; simp
      | succ m ihm =>
        intro hlt
        have hlt' : ∀ k < m, Integrable (f k) μ := fun k hk ↦ hlt k (Nat.lt_succ_of_lt hk)
        have hEq : (fun a ↦ ∑ k ∈ Finset.range (m + 1), f k a) =
            fun a ↦ (∑ k ∈ Finset.range m, f k a) + f m a := by
          ext a; exact Finset.sum_range_succ _ m
        rw [hEq]
        exact (ihm hlt').add (hlt m (Nat.lt_succ_self m))
    have hEq : (fun a ↦ ∑ k ∈ Finset.range (n + 1), f k a) =
        fun a ↦ (∑ k ∈ Finset.range n, f k a) + f n a := by
      ext a; exact Finset.sum_range_succ _ n
    rw [hEq, integral_add hsum_int (hf n (Nat.lt_succ_self n)), ih hlt, Finset.sum_range_succ]

end Helpers

section TransferOperator

variable {p : ℕ} {E : Type*} [MeasurableSpace E]

/-- One-step transfer operator $(P f)(x) = \int_E f(x \cdot M(y))\,\mathrm{d}\nu(y)$ on
$\mathbb{R}^p$. -/
noncomputable def posMatrixOp (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) : ℝ :=
  ∫ y, f (projActRight x (mat y)) ∂ν

/-- $n$-step iterated transfer operator
$(P^n f)(x) = \int_{E^{\mathbb{N}}} f(X_n(x, e))\,\mathrm{d}\mathbb{P}_\nu(e)$. -/
noncomputable def posMatrixOpIter (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) : ℝ :=
  ∫ e, f (posMatrixProjChain mat x n e) ∂(iidSeqMeasure ν)

theorem posMatrixOp_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :
    posMatrixOp ν mat f x = ∫ y, f (projActRight x (mat y)) ∂ν := by rfl

theorem posMatrixOpIter_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (n : ℕ) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :
    posMatrixOpIter ν mat n f x =
      ∫ e, f (posMatrixProjChain mat x n e) ∂(iidSeqMeasure ν) := by
  rfl

@[fun_prop]
theorem measurable_posMatrixOp {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (posMatrixOp ν mat f) := by
  have hjoint : Measurable (fun q : (Fin p → ℝ) × E ↦ f (projActRight q.1 (mat q.2))) :=
    hf.comp (measurable_projActRight.comp (measurable_fst.prodMk (hmat.comp measurable_snd)))
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

@[fun_prop]
theorem measurable_posMatrixOpIter {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    (n : ℕ) {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (posMatrixOpIter ν mat n f) := by
  have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun k ↦ mat (e k)) 0 n) :=
    (measurable_matProdRange (p := p) 0 n).comp
      (Measurable.of_eval fun k ↦ hmat.comp (measurable_pi_apply k))
  have hjoint : Measurable
      (fun q : (Fin p → ℝ) × (ℕ → E) ↦ f (posMatrixProjChain mat q.1 n q.2)) := by
    simp_rw [posMatrixProjChain_def]
    exact hf.comp (measurable_projActRight.comp (measurable_fst.prodMk (hprod.comp measurable_snd)))
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

theorem posMatrixOpIter_zero {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (f : (Fin p → ℝ) → ℝ) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    posMatrixOpIter ν mat 0 f x = f x := by
  simp [posMatrixOpIter_def, posMatrixProjChain_def, matProdRange_self, projActRight_def,
    vecL1Norm_eq_one_of_mem_stdSimplex hx]

theorem posMatrixOpIter_eq_integral_fin {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    (n : ℕ) {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) (x : Fin p → ℝ) :
    posMatrixOpIter ν mat n f x =
      ∫ u, f (projActRight x (matProdFin mat u))
        ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
  rw [← iidSeqMeasure_map_prefix ν n]
  have hm_in : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (i : ℕ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hm_out : Measurable (fun u : Fin n → E ↦ f (projActRight x (matProdFin mat u))) :=
    hf.comp (measurable_projActRight.comp (measurable_const.prodMk (measurable_matProdFin hmat n)))
  rw [integral_map hm_in.aemeasurable hm_out.aestronglyMeasurable]
  simp_rw [matProdFin_eq_matProdRange, posMatrixOpIter_def, posMatrixProjChain_def]

theorem integrable_posMatrixOpIter_integrand [NeZero p] {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) (n : ℕ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Integrable (fun e ↦ f (posMatrixProjChain mat x n e)) (iidSeqMeasure ν) := by
  have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun k ↦ mat (e k)) 0 n) :=
    (measurable_matProdRange (p := p) 0 n).comp
      (Measurable.of_eval fun k ↦ hmat.comp (measurable_pi_apply k))
  have hm : Measurable (fun e : ℕ → E ↦ f (posMatrixProjChain mat x n e)) := by
    simp_rw [posMatrixProjChain_def]
    exact hf.comp (measurable_projActRight.comp (measurable_const.prodMk hprod))
  refine Integrable.mono' (integrable_const (max C 0)) hm.aestronglyMeasurable ?_
  filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
  rw [Real.norm_eq_abs, posMatrixProjChain_def]
  have hAllow := matProdRange_isAllowableMatrix (M := fun k ↦ mat (e k)) (a := 0) (b := n)
    fun k _ _ ↦ (he k).isAllowableMatrix
  exact (hfb _ (projActRight_mem_stdSimplex hx hAllow)).trans (le_max_left _ _)

theorem abs_posMatrixOpIter_le [NeZero p] {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) (n : ℕ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixOpIter ν mat n f x| ≤ C := by
  have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
    (fun e ↦ f (posMatrixProjChain mat x n e))
  have h2 : ∫ e, ‖f (posMatrixProjChain mat x n e)‖ ∂(iidSeqMeasure ν) ≤
      ∫ _e, C ∂(iidSeqMeasure ν) := by
    refine integral_mono_ae (integrable_posMatrixOpIter_integrand hmat hH3 n hf hfb hx).norm
      (integrable_const C) ?_
    filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
    rw [Real.norm_eq_abs, posMatrixProjChain_def]
    exact hfb _ (projActRight_mem_stdSimplex hx
      (matProdRange_isAllowableMatrix fun k _ _ ↦ (he k).isAllowableMatrix))
  rw [posMatrixOpIter_def, ← Real.norm_eq_abs]
  simpa using h1.trans h2

theorem posMatrixOpIter_succ_left [NeZero p] {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (n : ℕ) {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    posMatrixOpIter ν mat (n + 1) f x = posMatrixOp ν mat (posMatrixOpIter ν mat n f) x := by
  let μn : Measure (Fin n → E) := Measure.infinitePi (fun _ : Fin n ↦ ν)
  let F : E × (Fin n → E) → ℝ :=
    fun q ↦ f (projActRight (projActRight x (mat q.1)) (matProdFin mat q.2))
  have hF_meas : Measurable F :=
    hf.comp (measurable_projActRight.comp
      ((measurable_projActRight.comp (measurable_const.prodMk (hmat.comp measurable_fst))).prodMk
        ((measurable_matProdFin hmat n).comp measurable_snd)))
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hae_prod := ae_prod_of_ae hae (ae_infinitePi_fin_bounded hH3 n)
  have hF_int : Integrable F (ν.prod μn) := by
    refine Integrable.mono' (integrable_const (max C 0)) hF_meas.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with q ⟨h1, h2⟩
    rw [Real.norm_eq_abs]
    have hx1 := projActRight_mem_stdSimplex hx h1.isAllowableMatrix
    have hx2 := projActRight_mem_stdSimplex hx1
      (matProdFin_isAllowableMatrix fun i ↦ (h2 i).isAllowableMatrix)
    exact (hfb _ hx2).trans (le_max_left _ _)
  have hcongr :
      (fun e : ℕ → E ↦ f (posMatrixProjChain mat x (n + 1) e)) =ᵐ[iidSeqMeasure ν]
      fun e ↦ F (e 0, fun i : Fin n ↦ e ((i : ℕ) + 1)) := by
    filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
    have h0 : IsAllowableMatrix (mat (e 0)) := (he 0).isAllowableMatrix
    dsimp only [F]
    rw [posMatrixProjChain_def, matProdRange_succ_left, ← projActRight_mul hx h0,
      matProdFin_eq_matProdRange mat n (fun k ↦ e (k + 1))]
  have hm_pair : Measurable (fun e : ℕ → E ↦ (e 0, fun i : Fin n ↦ e ((i : ℕ) + 1))) :=
    (measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply ((i : ℕ) + 1))
  rw [posMatrixOpIter_def, integral_congr_ae hcongr,
    ← integral_map hm_pair.aemeasurable hF_meas.aestronglyMeasurable,
    iidSeqMeasure_map_head_shiftPrefix ν n, integral_prod F hF_int]
  simp_rw [posMatrixOp_def, posMatrixOpIter_eq_integral_fin hmat n hf]
  rfl

theorem posMatrixOpIter_add [NeZero p] {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (m n : ℕ) {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    posMatrixOpIter ν mat (m + n) f x =
      posMatrixOpIter ν mat m (posMatrixOpIter ν mat n f) x := by
  induction m generalizing x with
  | zero => simp [posMatrixOpIter_zero _ hx]
  | succ m ih =>
    rw [Nat.succ_add, posMatrixOpIter_succ_left hmat hH3 (m + n) hf hfb hx]
    have hbd_n :
        ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        |posMatrixOpIter ν mat n f z| ≤ C := fun z hz ↦
      abs_posMatrixOpIter_le hmat hH3 n hf hfb hz
    rw [posMatrixOpIter_succ_left hmat hH3 m (measurable_posMatrixOpIter hmat n hf) hbd_n hx]
    obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    exact ih (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)

end TransferOperator

section ContractionAndPoisson

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]

private theorem hilbertProjDist_projChain_le_of_pos
    {B : ℝ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (n : ℕ) (hM : ∀ k < n, IsBoundedPositiveMatrix B (M k)) {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) :
    (∀ i, 0 < projActRight x (matProdRange M 0 n) i) ∧
    (∀ i, 0 < projActRight y (matProdRange M 0 n) i) ∧
    hilbertProjDist (projActRight x (matProdRange M 0 n))
      (projActRight y (matProdRange M 0 n)) ≤
        ((B - 1) / (B + 1)) ^ n * hilbertProjDist x y := by
  induction n with
  | zero =>
    simp only [matProdRange_self, projActRight_def, Matrix.vecMul_one,
      vecL1Norm_eq_one_of_mem_stdSimplex hx, vecL1Norm_eq_one_of_mem_stdSimplex hy, inv_one,
      one_smul, pow_zero, one_mul]
    exact ⟨hx_pos, hy_pos, le_rfl⟩
  | succ n ih =>
    have hlt : ∀ k < n, IsBoundedPositiveMatrix B (M k) :=
      fun k hk ↦ hM k (Nat.lt_succ_of_lt hk)
    obtain ⟨hx_n, hy_n, hdist_n⟩ := ih hlt
    have hMn : IsBoundedPositiveMatrix B (M n) := hM n (Nat.lt_succ_self n)
    have hAllow_pre : IsAllowableMatrix (matProdRange M 0 n) :=
      matProdRange_isAllowableMatrix fun k _ hk ↦ (hlt k hk).isAllowableMatrix
    have hx_mem := projActRight_mem_stdSimplex hx hAllow_pre
    have hy_mem := projActRight_mem_stdSimplex hy hAllow_pre
    rw [matProdRange_succ_right _ (Nat.zero_le n),
      ← projActRight_mul hx hAllow_pre, ← projActRight_mul hy hAllow_pre]
    refine ⟨projActRight_pos_of_mem_stdSimplex hMn hx_mem,
      projActRight_pos_of_mem_stdSimplex hMn hy_mem, ?_⟩
    obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hMn
    have hq_nn : 0 ≤ (B - 1) / (B + 1) := div_nonneg (by linarith) (by linarith)
    calc hilbertProjDist (projActRight (projActRight x (matProdRange M 0 n)) (M n))
            (projActRight (projActRight y (matProdRange M 0 n)) (M n))
        ≤ ((B - 1) / (B + 1)) *
            hilbertProjDist (projActRight x (matProdRange M 0 n))
              (projActRight y (matProdRange M 0 n)) :=
          hilbertProjDist_projActRight_le hMn hx_n hy_n
      _ ≤ ((B - 1) / (B + 1)) * (((B - 1) / (B + 1)) ^ n * hilbertProjDist x y) :=
          mul_le_mul_of_nonneg_left hdist_n hq_nn
      _ = ((B - 1) / (B + 1)) ^ (n + 1) * hilbertProjDist x y := by rw [pow_succ']; ring

private theorem hilbertProjDist_projChain_le {B : ℝ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ k < n, IsBoundedPositiveMatrix B (M k)) {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    (∀ i, 0 < projActRight x (matProdRange M 0 n) i) ∧
    (∀ i, 0 < projActRight y (matProdRange M 0 n) i) ∧
    hilbertProjDist (projActRight x (matProdRange M 0 n))
      (projActRight y (matProdRange M 0 n)) ≤
        (2 * Real.log B) * ((B - 1) / (B + 1)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hM0 : IsBoundedPositiveMatrix B (M 0) := hM 0 (by omega)
  have htail : ∀ k < m, IsBoundedPositiveMatrix B (M (k + 1)) :=
    fun k hk ↦ hM (k + 1) (by omega)
  have hx1 := projActRight_mem_stdSimplex hx hM0.isAllowableMatrix
  have hy1 := projActRight_mem_stdSimplex hy hM0.isAllowableMatrix
  have hx1_pos := projActRight_pos_of_mem_stdSimplex hM0 hx
  have hy1_pos := projActRight_pos_of_mem_stdSimplex hM0 hy
  obtain ⟨hx_m, hy_m, hdist_m⟩ :=
    hilbertProjDist_projChain_le_of_pos m htail hx1 hy1 hx1_pos hy1_pos
  rw [matProdRange_succ_left M m,
    ← projActRight_mul hx hM0.isAllowableMatrix,
    ← projActRight_mul hy hM0.isAllowableMatrix, Nat.add_sub_cancel]
  obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hM0
  have hq_nn : 0 ≤ (B - 1) / (B + 1) := div_nonneg (by linarith) (by linarith)
  refine ⟨hx_m, hy_m, ?_⟩
  calc hilbertProjDist
          (projActRight (projActRight x (M 0)) (matProdRange (fun k ↦ M (k + 1)) 0 m))
          (projActRight (projActRight y (M 0)) (matProdRange (fun k ↦ M (k + 1)) 0 m))
      ≤ ((B - 1) / (B + 1)) ^ m * hilbertProjDist (projActRight x (M 0)) (projActRight y (M 0)) :=
        hdist_m
    _ ≤ ((B - 1) / (B + 1)) ^ m * (2 * Real.log B) :=
        mul_le_mul_of_nonneg_left (hilbertProjDist_projActRight_le_two_log hM0 hx hy)
          (pow_nonneg hq_nn m)
    _ = (2 * Real.log B) * ((B - 1) / (B + 1)) ^ m := mul_comm _ _

theorem abs_posMatrixOpIter_sub_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C L : ℝ} (hL : 0 ≤ L)
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    (hflip : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → |f x - f y| ≤ L * hilbertProjDist x y)
    {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    |posMatrixOpIter ν mat n f x - posMatrixOpIter ν mat n f y| ≤
      L * (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1) := by
  have hix := integrable_posMatrixOpIter_integrand hmat hH3 n hf hfb hx
  have hiy := integrable_posMatrixOpIter_integrand hmat hH3 n hf hfb hy
  rw [posMatrixOpIter_def, posMatrixOpIter_def, ← integral_sub hix hiy]
  have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
    (fun e ↦ f (posMatrixProjChain mat x n e) - f (posMatrixProjChain mat y n e))
  have h2 : ∫ e, ‖f (posMatrixProjChain mat x n e) - f (posMatrixProjChain mat y n e)‖
      ∂(iidSeqMeasure ν) ≤
      ∫ _e, L * (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1)
        ∂(iidSeqMeasure ν) := by
    refine integral_mono_ae (hix.sub hiy).norm (integrable_const _) ?_
    filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
    have hAllow := matProdRange_isAllowableMatrix (M := fun k ↦ mat (e k)) (a := 0) (b := n)
      fun k _ _ ↦ (he k).isAllowableMatrix
    obtain ⟨hxp, hyp, hdist⟩ := hilbertProjDist_projChain_le hn (fun k _ ↦ he k) hx hy
    rw [Real.norm_eq_abs, posMatrixProjChain_def, posMatrixProjChain_def]
    calc |f (projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n)) -
            f (projActRight y (matProdRange (fun k ↦ mat (e k)) 0 n))|
        ≤ L * hilbertProjDist (projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n))
            (projActRight y (matProdRange (fun k ↦ mat (e k)) 0 n)) :=
          hflip _ (projActRight_mem_stdSimplex hx hAllow) _
            (projActRight_mem_stdSimplex hy hAllow) hxp hyp
      _ ≤ L * ((2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hdist hL
      _ = L * (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1) := by ring
  rw [← Real.norm_eq_abs]
  simpa using h1.trans h2

theorem abs_posMatrixOpIter_sub_le_of_pos {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C L : ℝ} (hL : 0 ≤ L)
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    (hflip : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → |f x - f y| ≤ L * hilbertProjDist x y)
    {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) (n : ℕ) :
    |posMatrixOpIter ν mat n f x - posMatrixOpIter ν mat n f y| ≤
      L * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ n * hilbertProjDist x y := by
  have hix := integrable_posMatrixOpIter_integrand hmat hH3 n hf hfb hx
  have hiy := integrable_posMatrixOpIter_integrand hmat hH3 n hf hfb hy
  rw [posMatrixOpIter_def, posMatrixOpIter_def, ← integral_sub hix hiy]
  have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
    (fun e ↦ f (posMatrixProjChain mat x n e) - f (posMatrixProjChain mat y n e))
  have h2 : ∫ e, ‖f (posMatrixProjChain mat x n e) - f (posMatrixProjChain mat y n e)‖
      ∂(iidSeqMeasure ν) ≤
      ∫ _e, L * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ n * hilbertProjDist x y
        ∂(iidSeqMeasure ν) := by
    refine integral_mono_ae (hix.sub hiy).norm (integrable_const _) ?_
    filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
    have hAllow := matProdRange_isAllowableMatrix (M := fun k ↦ mat (e k)) (a := 0) (b := n)
      fun k _ _ ↦ (he k).isAllowableMatrix
    obtain ⟨hxp, hyp, hdist⟩ :=
      hilbertProjDist_projChain_le_of_pos n (fun k _ ↦ he k) hx hy hx_pos hy_pos
    rw [Real.norm_eq_abs, posMatrixProjChain_def, posMatrixProjChain_def]
    calc |f (projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n)) -
            f (projActRight y (matProdRange (fun k ↦ mat (e k)) 0 n))|
        ≤ L * hilbertProjDist (projActRight x (matProdRange (fun k ↦ mat (e k)) 0 n))
            (projActRight y (matProdRange (fun k ↦ mat (e k)) 0 n)) :=
          hflip _ (projActRight_mem_stdSimplex hx hAllow) _
            (projActRight_mem_stdSimplex hy hAllow) hxp hyp
      _ ≤ L * (((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ n * hilbertProjDist x y) :=
          mul_le_mul_of_nonneg_left hdist hL
      _ = L * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ n * hilbertProjDist x y := by ring
  rw [← Real.norm_eq_abs]
  simpa using h1.trans h2

omit [NeZero p] in
private theorem birkhoffRatio_bounds {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) :
    1 ≤ δ⁻¹ ∧ 0 ≤ (δ⁻¹ - 1) / (δ⁻¹ + 1) ∧ (δ⁻¹ - 1) / (δ⁻¹ + 1) < 1 := by
  obtain ⟨hδ, hδ1, _⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  exact ⟨hB1, div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Uniform geometric convergence of $P^n f$ on $\Delta_{p-1}$ to a constant limit for every
bounded measurable $d_{\mathrm{H}}$-Lipschitz observable $f$. -/
theorem exists_limit_posMatrixOpIter {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {f : (Fin p → ℝ) → ℝ} (hf : Measurable f) {C L : ℝ} (hL : 0 ≤ L)
    (hfb : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      |f z| ≤ C)
    (hflip : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      (∀ i, 0 < x i) → (∀ i, 0 < y i) → |f x - f y| ≤ L * hilbertProjDist x y) :
    ∃ c : ℝ,
      ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ n : ℕ, 1 ≤ n →
        |posMatrixOpIter ν mat n f x - c| ≤
          L * (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1) := by
  obtain ⟨hB1, hq_nn, hq_lt⟩ := birkhoffRatio_bounds hH3
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  set K := L * (2 * Real.log δ⁻¹)
  have hK_nn : 0 ≤ K := mul_nonneg hL (mul_nonneg (by norm_num) (Real.log_nonneg hB1))
  have hdiff : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ m n : ℕ, 1 ≤ n →
        |posMatrixOpIter ν mat (m + n) f x - posMatrixOpIter ν mat n f y| ≤
          K * q ^ (n - 1) := by
    intro x hx y hy m n hn
    rw [posMatrixOpIter_add hmat hH3 m n hf hfb hx]
    have hbd_n :
        ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        |posMatrixOpIter ν mat n f z| ≤ C := fun z hz ↦
      abs_posMatrixOpIter_le hmat hH3 n hf hfb hz
    have hix := integrable_posMatrixOpIter_integrand hmat hH3 m
      (measurable_posMatrixOpIter hmat n hf) hbd_n hx
    have hconst : posMatrixOpIter ν mat n f y =
        ∫ _e, posMatrixOpIter ν mat n f y ∂(iidSeqMeasure ν) := by simp
    rw [posMatrixOpIter_def, hconst, ← integral_sub hix (integrable_const _)]
    have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
      (fun e ↦ posMatrixOpIter ν mat n f (posMatrixProjChain mat x m e) -
        posMatrixOpIter ν mat n f y)
    have h2 : ∫ e, ‖posMatrixOpIter ν mat n f (posMatrixProjChain mat x m e) -
        posMatrixOpIter ν mat n f y‖ ∂(iidSeqMeasure ν) ≤
        ∫ _e, K * q ^ (n - 1) ∂(iidSeqMeasure ν) := by
      refine integral_mono_ae (hix.sub (integrable_const _)).norm (integrable_const _) ?_
      filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
      rw [Real.norm_eq_abs, posMatrixProjChain_def]
      exact abs_posMatrixOpIter_sub_le hmat hH3 hf hL hfb hflip
        (projActRight_mem_stdSimplex hx
          (matProdRange_isAllowableMatrix fun k _ _ ↦ (he k).isAllowableMatrix)) hy hn
    rw [← Real.norm_eq_abs]; simpa using h1.trans h2
  let x₀ : Fin p → ℝ := (StdSimplex.single (0 : Fin p) : StdSimplex ℝ (Fin p)).weights
  have hx₀ :
      x₀ ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) :=
    ⟨StdSimplex.single 0, rfl⟩
  have hCauchy : CauchySeq (fun n : ℕ ↦ posMatrixOpIter ν mat n f x₀) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ K * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul K
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) ε hε
    refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h3 : K * q ^ N < ε := by
      have hlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (pow_nonneg hq_nn N))] at hlt
      exact hlt
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hmn
      rw [abs_sub_comm]
      have h1 := hdiff x₀ hx₀ x₀ hx₀ d m (by omega)
      have h2 : q ^ (m - 1) ≤ q ^ N := pow_le_pow_of_le_one hq_nn hq_lt.le (by omega)
      exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)) h3
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
      have h1 := hdiff x₀ hx₀ x₀ hx₀ d n (by omega)
      have h2 : q ^ (n - 1) ≤ q ^ N := pow_le_pow_of_le_one hq_nn hq_lt.le (by omega)
      exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)) h3
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨c, fun y hy n hn ↦ ?_⟩
  have hshift : Tendsto (fun m : ℕ ↦ |posMatrixOpIter ν mat (m + n) f x₀ -
      posMatrixOpIter ν mat n f y|) atTop (𝓝 |c - posMatrixOpIter ν mat n f y|) :=
    ((hc.comp (tendsto_add_atTop_nat n)).sub_const _).abs
  rw [abs_sub_comm]
  exact le_of_tendsto hshift (Eventually.of_forall fun m ↦ hdiff x₀ hx₀ y hy m n hn)

/-- One-step cocycle drift $g(x) = \int_E \rho(x, M(y))\,\mathrm{d}\nu(y)$. -/
noncomputable def posMatrixDrift (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) : ℝ :=
  ∫ y, posMatrixCocycle x (mat y) ∂ν

omit [NeZero p] in
theorem posMatrixDrift_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    posMatrixDrift ν mat x = ∫ y, posMatrixCocycle x (mat y) ∂ν := by rfl

omit [NeZero p] in
@[fun_prop]
theorem measurable_posMatrixDrift {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) :
    Measurable (posMatrixDrift ν mat) := by
  have hjoint : Measurable (fun q : (Fin p → ℝ) × E ↦ posMatrixCocycle q.1 (mat q.2)) :=
    measurable_posMatrixCocycle.comp (measurable_fst.prodMk (hmat.comp measurable_snd))
  exact hjoint.stronglyMeasurable.integral_prod_right.measurable

theorem abs_posMatrixDrift_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixDrift ν mat x| ≤
      Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hint := integrable_posMatrixCocycle hmat hH1 hH3 hx
  have hint_sc := integrable_abs_log_matScaleNorm hmat hH1
  have h1 := norm_integral_le_integral_norm (μ := ν) (fun y ↦ posMatrixCocycle x (mat y))
  have h2 : ∫ y, ‖posMatrixCocycle x (mat y)‖ ∂ν ≤
      ∫ y, (Real.log δ⁻¹ + |Real.log (matScaleNorm (mat y))|) ∂ν := by
    refine integral_mono_ae hint.norm ((integrable_const _).add hint_sc) ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs]
    have hle := abs_posMatrixCocycle_le_log_add_log_matScaleNorm hy hx
    rwa [abs_of_nonneg (Real.log_nonneg (one_le_matScaleNorm hy.isAllowableMatrix))]
  rw [posMatrixDrift_def, ← Real.norm_eq_abs]
  calc ‖∫ y, posMatrixCocycle x (mat y) ∂ν‖
      ≤ ∫ y, (Real.log δ⁻¹ + |Real.log (matScaleNorm (mat y))|) ∂ν := h1.trans h2
    _ = Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν := by
        rw [integral_add (integrable_const _) hint_sc, integral_const]; simp

theorem abs_posMatrixDrift_sub_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) :
    |posMatrixDrift ν mat x - posMatrixDrift ν mat y| ≤ 1 * hilbertProjDist x y := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hix := integrable_posMatrixCocycle hmat hH1 hH3 hx
  have hiy := integrable_posMatrixCocycle hmat hH1 hH3 hy
  rw [posMatrixDrift_def, posMatrixDrift_def, ← integral_sub hix hiy, one_mul]
  have h1 := norm_integral_le_integral_norm (μ := ν)
    (fun e ↦ posMatrixCocycle x (mat e) - posMatrixCocycle y (mat e))
  have h2 : ∫ e, ‖posMatrixCocycle x (mat e) - posMatrixCocycle y (mat e)‖ ∂ν ≤
      ∫ _e, hilbertProjDist x y ∂ν := by
    refine integral_mono_ae (hix.sub hiy).norm (integrable_const _) ?_
    filter_upwards [hae] with e he
    rw [Real.norm_eq_abs]
    exact abs_posMatrixCocycle_sub_le_hilbertProjDist he.isAllowableMatrix hx hy hx_pos hy_pos
  rw [← Real.norm_eq_abs]
  simpa using h1.trans h2

private theorem integral_cocycle_projChain_eq {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (k : ℕ) :
    ∫ e, posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k)) ∂(iidSeqMeasure ν) =
      posMatrixOpIter ν mat k (posMatrixDrift ν mat) x := by
  let μk : Measure (Fin k → E) := Measure.infinitePi (fun _ : Fin k ↦ ν)
  let F : (Fin k → E) × E → ℝ :=
    fun q ↦ posMatrixCocycle (projActRight x (matProdFin mat q.1)) (mat q.2)
  have hF_meas : Measurable F :=
    measurable_posMatrixCocycle.comp
      ((measurable_projActRight.comp
        (measurable_const.prodMk ((measurable_matProdFin hmat k).comp measurable_fst))).prodMk
        (hmat.comp measurable_snd))
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hae_prod := ae_prod_of_ae (ae_infinitePi_fin_bounded hH3 k) hae
  have hdom : Integrable (fun q : (Fin k → E) × E ↦
      Real.log δ⁻¹ + |Real.log (matScaleNorm (mat q.2))|) (μk.prod ν) :=
    (integrable_const _).add ((integrable_abs_log_matScaleNorm hmat hH1).comp_snd μk)
  have hF_int : Integrable F (μk.prod ν) := by
    refine Integrable.mono' hdom hF_meas.aestronglyMeasurable ?_
    filter_upwards [hae_prod] with q ⟨h1, h2⟩
    rw [Real.norm_eq_abs]
    have hx1 := projActRight_mem_stdSimplex hx
      (matProdFin_isAllowableMatrix fun i ↦ (h1 i).isAllowableMatrix)
    have hle := abs_posMatrixCocycle_le_log_add_log_matScaleNorm h2 hx1
    rwa [abs_of_nonneg (Real.log_nonneg (one_le_matScaleNorm h2.isAllowableMatrix))]
  have hcongr :
      (fun e : ℕ → E ↦ posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k))) =
      fun e ↦ F (fun i : Fin k ↦ e (i : ℕ), e k) := by
    ext e; dsimp only [F]; rw [posMatrixProjChain_def, matProdFin_eq_matProdRange]
  have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin k) ↦ e (i : ℕ)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hm_pair : Measurable (fun e : ℕ → E ↦ (fun i : Fin k ↦ e (i : ℕ), e k)) :=
    hm_pre.prodMk (measurable_pi_apply k)
  rw [hcongr, ← integral_map hm_pair.aemeasurable hF_meas.aestronglyMeasurable,
    iidSeqMeasure_map_prefix_snoc ν k, integral_prod F hF_int,
    posMatrixOpIter_eq_integral_fin hmat k (measurable_posMatrixDrift hmat)]
  rfl

/-- Under (H1), (H3), and (H4), the iterated drift $P^n g$ decays geometrically to $0$ uniformly
on $\Delta_{p-1}$. -/
theorem abs_posMatrixOpIter_drift_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    |posMatrixOpIter ν mat n (posMatrixDrift ν mat) x| ≤
      (2 * Real.log δ⁻¹) * ((δ⁻¹ - 1) / (δ⁻¹ + 1)) ^ (n - 1) := by
  obtain ⟨hδ, hδ1, _⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  obtain ⟨hH4_int, hH4_tend⟩ := isCriticalPosMatrixLaw_iff.1 hH4
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨γ, hγ⟩ := exists_limit_posMatrixOpIter hmat hH3 (measurable_posMatrixDrift hmat)
    zero_le_one (fun z hz ↦ abs_posMatrixDrift_le hmat hH1 hH3 hz)
    (fun a ha b hb hap hbp ↦ abs_posMatrixDrift_sub_le hmat hH1 hH3 ha hb hap hbp)
  suffices hγ0 : γ = 0 by simpa [hγ0] using hγ x hx n hn
  have hsum_eq : ∀ n : ℕ, ∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν) =
      ∑ k ∈ Finset.range n, posMatrixOpIter ν mat k (posMatrixDrift ν mat) x := by
    intro n
    have hcongr : (fun e ↦ posMatrixWalk mat x 0 n e) =ᵐ[iidSeqMeasure ν]
        fun e ↦ ∑ k ∈ Finset.range n,
          posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k)) := by
      filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
      exact posMatrixWalk_zero_eq_sum_cocycle hx e fun k _ ↦ (he k).isAllowableMatrix
    rw [integral_congr_ae hcongr]
    have hint_k : ∀ k < n,
        Integrable (fun e ↦ posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k)))
          (iidSeqMeasure ν) := by
      intro k _
      have hprod : Measurable (fun e : ℕ → E ↦ matProdRange (fun j ↦ mat (e j)) 0 k) :=
        (measurable_matProdRange (p := p) 0 k).comp
          (Measurable.of_eval fun j ↦ hmat.comp (measurable_pi_apply j))
      have hm : Measurable (fun e : ℕ → E ↦
          posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k))) := by
        simp_rw [posMatrixProjChain_def]
        exact measurable_posMatrixCocycle.comp
          ((measurable_projActRight.comp (measurable_const.prodMk hprod)).prodMk
            (hmat.comp (measurable_pi_apply k)))
      have hdom : Integrable (fun e : ℕ → E ↦
          Real.log δ⁻¹ + |Real.log (matScaleNorm (mat (e k)))|) (iidSeqMeasure ν) := by
        have h1 : Integrable (fun e : ℕ → E ↦ |Real.log (matScaleNorm (mat (e k)))|)
            (iidSeqMeasure ν) := by
          have hm_sc : Measurable (fun y : E ↦ |Real.log (matScaleNorm (mat y))|) :=
            continuous_abs.measurable.comp
              (Real.measurable_log.comp (measurable_matScaleNorm.comp hmat))
          have hmap : (iidSeqMeasure ν).map (fun e : ℕ → E ↦ e k) = ν := by
            rw [iidSeqMeasure_def]; exact Measure.infinitePi_map_eval _ k
          exact (integrable_map_measure hm_sc.aestronglyMeasurable
            (measurable_pi_apply k).aemeasurable).1
            (by rw [hmap]; exact integrable_abs_log_matScaleNorm hmat hH1)
        exact (integrable_const _).add h1
      refine Integrable.mono' hdom hm.aestronglyMeasurable ?_
      filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
      rw [Real.norm_eq_abs, posMatrixProjChain_def]
      have hAllow := matProdRange_isAllowableMatrix (M := fun j ↦ mat (e j)) (a := 0) (b := k)
        fun j _ _ ↦ (he j).isAllowableMatrix
      have hxk := projActRight_mem_stdSimplex hx hAllow
      have hle := abs_posMatrixCocycle_le_log_add_log_matScaleNorm (he k) hxk
      rwa [abs_of_nonneg (Real.log_nonneg (one_le_matScaleNorm (he k).isAllowableMatrix))]
    rw [integral_sum_range n hint_k]
    exact Finset.sum_congr rfl fun k _ ↦ integral_cocycle_projChain_eq hmat hH1 hH3 hx k
  have htend_γ : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν))
      atTop (𝓝 γ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C0 := |posMatrixDrift ν mat x - γ| + (2 * Real.log δ⁻¹) * (1 - q)⁻¹
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C0) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hinv) ε hε
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    rw [Real.dist_eq, hsum_eq n]
    have hrew : (n : ℝ)⁻¹ *
        (∑ k ∈ Finset.range n, posMatrixOpIter ν mat k (posMatrixDrift ν mat) x) - γ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (posMatrixOpIter ν mat k (posMatrixDrift ν mat) x - γ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      field_simp [hn_pos.ne']
    rw [hrew, abs_mul, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hsum_bd :
        |∑ k ∈ Finset.range n,
          (posMatrixOpIter ν mat k (posMatrixDrift ν mat) x - γ)| ≤ C0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Finset.sum_range_succ']
      calc |∑ k ∈ Finset.range m,
              (posMatrixOpIter ν mat (k + 1) (posMatrixDrift ν mat) x - γ) +
              (posMatrixOpIter ν mat 0 (posMatrixDrift ν mat) x - γ)|
          ≤ |∑ k ∈ Finset.range m,
              (posMatrixOpIter ν mat (k + 1) (posMatrixDrift ν mat) x - γ)| +
              |posMatrixOpIter ν mat 0 (posMatrixDrift ν mat) x - γ| := abs_add_le _ _
        _ ≤ (∑ k ∈ Finset.range m,
              |posMatrixOpIter ν mat (k + 1) (posMatrixDrift ν mat) x - γ|) +
              |posMatrixDrift ν mat x - γ| := by
            rw [posMatrixOpIter_zero _ hx]
            exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
        _ ≤ (∑ k ∈ Finset.range m, (2 * Real.log δ⁻¹) * q ^ k) +
              |posMatrixDrift ν mat x - γ| := by
            refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) le_rfl
            simpa using hγ x hx (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        _ ≤ (2 * Real.log δ⁻¹) * (1 - q)⁻¹ + |posMatrixDrift ν mat x - γ| := by
            refine add_le_add ?_ le_rfl
            rw [← Finset.mul_sum]
            have hgeom : ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
              rw [geom_sum_eq hq_lt.ne]
              have h1q : 0 < 1 - q := by linarith
              rw [show (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) by
                field_simp [h1q.ne', (sub_ne_zero.2 hq_lt.ne)]; ring]
              rw [div_le_iff₀ h1q, inv_mul_cancel₀ h1q.ne']
              linarith [pow_nonneg hq_nn m]
            exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by norm_num) (Real.log_nonneg hB1))
        _ = C0 := add_comm _ _
    have hlt := hN n hnN
    rw [Real.dist_eq, sub_zero] at hlt
    have hC0_nn : 0 ≤ C0 :=
      add_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hB1)) (inv_nonneg.2 (by linarith)))
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hn_pos.le) hC0_nn)] at hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.2 hn_pos.le)) hlt
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν) -
        (n : ℝ)⁻¹ * ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))
          ∂(iidSeqMeasure ν)) atTop (𝓝 0) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne p))
    have hlogpB : 0 ≤ Real.log ((p : ℝ) * δ⁻¹) :=
      Real.log_nonneg (by nlinarith)
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log ((p : ℝ) * δ⁻¹))
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) ?_
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hint_w := integrable_posMatrixWalk_zero_of_H1_H3 hmat hH1 hH3 hx n
      have hint_m := hH4_int n
      rw [← mul_sub, ← integral_sub hint_w hint_m, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn_pos.le)
      have h1 := norm_integral_le_integral_norm (μ := iidSeqMeasure ν)
        (fun e ↦ posMatrixWalk mat x 0 n e -
          Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)))
      have h2 : ∫ e, ‖posMatrixWalk mat x 0 n e -
          Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))‖ ∂(iidSeqMeasure ν) ≤
          ∫ _e, Real.log ((p : ℝ) * δ⁻¹) ∂(iidSeqMeasure ν) := by
        refine integral_mono_ae (hint_w.sub hint_m).norm (integrable_const _) ?_
        filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
        rw [Real.norm_eq_abs, posMatrixWalk_def, zero_add]
        have hbounds := log_vecL1Norm_sub_log_matL1Norm_bounds hn (fun k _ ↦ he k) hx
        exact abs_le.2 ⟨by linarith [hbounds.1], by linarith [hbounds.2, hlogpB]⟩
      rw [← Real.norm_eq_abs]
      simpa using h1.trans h2
    · simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
          (Real.log ((p : ℝ) * δ⁻¹))
  have htend_0 : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ e, posMatrixWalk mat x 0 n e ∂(iidSeqMeasure ν))
      atTop (𝓝 0) := by
    have := hdiff_zero.add hH4_tend
    simpa only [sub_add_cancel, zero_add] using this
  exact tendsto_nhds_unique htend_γ htend_0

/-- Neumann-series solution $\theta(x) = \sum_{n=0}^\infty (P^n g)(x)$ to Poisson's equation
$\theta - P\theta = g$ on $\Delta_{p-1}$, extended by $0$ outside $\Delta_{p-1}$. -/
noncomputable def posMatrixPoisson (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ) :
    (Fin p → ℝ) → ℝ :=
  Set.indicator (Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    fun x ↦ ∑' n : ℕ, posMatrixOpIter ν mat n (posMatrixDrift ν mat) x

omit [NeZero p] in
theorem posMatrixPoisson_eq_tsum {ν : Measure E} {mat : E → Matrix (Fin p) (Fin p) ℝ}
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    posMatrixPoisson ν mat x =
      ∑' n : ℕ, posMatrixOpIter ν mat n (posMatrixDrift ν mat) x := by
  unfold posMatrixPoisson
  exact Set.indicator_of_mem hx _

theorem summable_posMatrixOpIter_drift {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Summable (fun n : ℕ ↦ posMatrixOpIter ν mat n (posMatrixDrift ν mat) x) := by
  obtain ⟨_, hq_nn, hq_lt⟩ := birkhoffRatio_bounds hH3
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left
    (2 * Real.log δ⁻¹)) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  simpa using abs_posMatrixOpIter_drift_le hmat hH1 hH3 hH4 hx (Nat.succ_le_succ (Nat.zero_le n))

theorem abs_posMatrixPoisson_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixPoisson ν mat x| ≤
      (Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν) +
        (2 * Real.log δ⁻¹) * (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹ := by
  obtain ⟨_, hq_nn, hq_lt⟩ := birkhoffRatio_bounds hH3
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  rw [posMatrixPoisson_eq_tsum hx]
  have hsum := summable_posMatrixOpIter_drift hmat hH1 hH3 hH4 hx
  rw [hsum.tsum_eq_zero_add, posMatrixOpIter_zero _ hx]
  have htail_sum : Summable (fun n : ℕ ↦ (2 * Real.log δ⁻¹) * q ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have htail_norm :
      Summable (fun n : ℕ ↦ ‖posMatrixOpIter ν mat (n + 1) (posMatrixDrift ν mat) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        simpa using abs_posMatrixOpIter_drift_le hmat hH1 hH3 hH4 hx
          (Nat.succ_le_succ (Nat.zero_le n)))
      htail_sum
  have htail_le : |∑' n : ℕ, posMatrixOpIter ν mat (n + 1) (posMatrixDrift ν mat) x| ≤
      (2 * Real.log δ⁻¹) * (1 - q)⁻¹ := by
    calc |∑' n : ℕ, posMatrixOpIter ν mat (n + 1) (posMatrixDrift ν mat) x|
        ≤ ∑' n : ℕ, ‖posMatrixOpIter ν mat (n + 1) (posMatrixDrift ν mat) x‖ := by
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' n : ℕ, (2 * Real.log δ⁻¹) * q ^ n :=
          htail_norm.tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs]
            simpa using abs_posMatrixOpIter_drift_le hmat hH1 hH3 hH4 hx
              (Nat.succ_le_succ (Nat.zero_le n))) htail_sum
      _ = (2 * Real.log δ⁻¹) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]
  exact (abs_add_le _ _).trans (add_le_add (abs_posMatrixDrift_le hmat hH1 hH3 hx) htail_le)

theorem abs_posMatrixPoisson_sub_le {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat)
    {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) :
    |posMatrixPoisson ν mat x - posMatrixPoisson ν mat y| ≤
      (1 - (δ⁻¹ - 1) / (δ⁻¹ + 1))⁻¹ * hilbertProjDist x y := by
  obtain ⟨_, hq_nn, hq_lt⟩ := birkhoffRatio_bounds hH3
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  rw [posMatrixPoisson_eq_tsum hx, posMatrixPoisson_eq_tsum hy,
    ← (summable_posMatrixOpIter_drift hmat hH1 hH3 hH4 hx).tsum_sub
      (summable_posMatrixOpIter_drift hmat hH1 hH3 hH4 hy)]
  have hdom : Summable (fun n : ℕ ↦ q ^ n * hilbertProjDist x y) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_right _
  have hnorm : Summable (fun n : ℕ ↦
      ‖posMatrixOpIter ν mat n (posMatrixDrift ν mat) x -
        posMatrixOpIter ν mat n (posMatrixDrift ν mat) y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        simpa using abs_posMatrixOpIter_sub_le_of_pos hmat hH3 (measurable_posMatrixDrift hmat)
          zero_le_one (fun z hz ↦ abs_posMatrixDrift_le hmat hH1 hH3 hz)
          (fun a ha b hb hap hbp ↦ abs_posMatrixDrift_sub_le hmat hH1 hH3 ha hb hap hbp)
          hx hy hx_pos hy_pos n)
      hdom
  calc |∑' n : ℕ, (posMatrixOpIter ν mat n (posMatrixDrift ν mat) x -
          posMatrixOpIter ν mat n (posMatrixDrift ν mat) y)|
      ≤ ∑' n : ℕ, ‖posMatrixOpIter ν mat n (posMatrixDrift ν mat) x -
          posMatrixOpIter ν mat n (posMatrixDrift ν mat) y‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, q ^ n * hilbertProjDist x y :=
        hnorm.tsum_le_tsum (fun n ↦ by
          rw [Real.norm_eq_abs]
          simpa using abs_posMatrixOpIter_sub_le_of_pos hmat hH3 (measurable_posMatrixDrift hmat)
            zero_le_one (fun z hz ↦ abs_posMatrixDrift_le hmat hH1 hH3 hz)
            (fun a ha b hb hap hbp ↦ abs_posMatrixDrift_sub_le hmat hH1 hH3 ha hb hap hbp)
            hx hy hx_pos hy_pos n) hdom
    _ = (1 - q)⁻¹ * hilbertProjDist x y := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hq_nn hq_lt]

theorem measurable_posMatrixPoisson {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    Measurable (posMatrixPoisson ν mat) := by
  let S := Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))
  have hmeas_simp : MeasurableSet S := measurableSet_range_stdSimplex p
  refine measurable_of_tendsto_metrizable
    (f := fun N ↦ Set.indicator S fun x ↦
      ∑ n ∈ Finset.range N, posMatrixOpIter ν mat n (posMatrixDrift ν mat) x)
    (fun N ↦ (Finset.measurable_sum _ fun n _ ↦
      measurable_posMatrixOpIter hmat n (measurable_posMatrixDrift hmat)).indicator hmeas_simp)
    (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp_rw [Set.indicator_of_mem hx, posMatrixPoisson_eq_tsum hx]
    exact (summable_posMatrixOpIter_drift hmat hH1 hH3 hH4 hx).hasSum.tendsto_sum_nat
  · simp_rw [Set.indicator_of_notMem hx]
    have h2 : posMatrixPoisson ν mat x = 0 := by
      unfold posMatrixPoisson; exact Set.indicator_of_notMem hx _
    rw [h2]
    exact tendsto_const_nhds

/-- **Poisson Equation**: $\theta(x) = g(x) + (P\theta)(x)$ for all $x \in \Delta_{p-1}$ under
(H1), (H3), and (H4). -/
theorem posMatrixPoisson_eq_drift_add_op {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    (hH4 : IsCriticalPosMatrixLaw ν mat)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    posMatrixPoisson ν mat x =
      posMatrixDrift ν mat x + posMatrixOp ν mat (posMatrixPoisson ν mat) x := by
  obtain ⟨hδ, hδ1, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hB1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  set q := (δ⁻¹ - 1) / (δ⁻¹ + 1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq_lt : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  set Cg := Real.log δ⁻¹ + ∫ y, |Real.log (matScaleNorm (mat y))| ∂ν
  let u : ℕ → E → ℝ := fun n y ↦
    posMatrixOpIter ν mat n (posMatrixDrift ν mat) (projActRight x (mat y))
  let bound : ℕ → ℝ := fun n ↦ if n = 0 then Cg else (2 * Real.log δ⁻¹) * q ^ (n - 1)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    have : (fun n : ℕ ↦ bound (n + 1)) = fun n : ℕ ↦ (2 * Real.log δ⁻¹) * q ^ n := by
      ext n; simp [bound]
    rw [this]
    exact (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have hu_int : ∀ n, Integrable (u n) ν := by
    intro n
    have hm : Measurable (u n) :=
      (measurable_posMatrixOpIter hmat n (measurable_posMatrixDrift hmat)).comp
        (measurable_projActRight.comp (measurable_const.prodMk hmat))
    refine Integrable.mono' (integrable_const Cg) hm.aestronglyMeasurable ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_eq_abs]
    exact abs_posMatrixOpIter_le hmat hH3 n (measurable_posMatrixDrift hmat)
      (fun z hz ↦ abs_posMatrixDrift_le hmat hH1 hH3 hz)
      (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
  have hbound_ae : ∀ n, ∀ᵐ y ∂ν, ‖u n y‖ ≤ bound n := by
    intro n
    filter_upwards [hae] with y hy
    have hxy := projActRight_mem_stdSimplex hx hy.isAllowableMatrix
    rw [Real.norm_eq_abs]
    rcases n with _ | n
    · simp only [bound, ite_true, u, posMatrixOpIter_zero _ hxy]
      exact abs_posMatrixDrift_le hmat hH1 hH3 hxy
    · simp only [bound, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, u]
      simpa using abs_posMatrixOpIter_drift_le hmat hH1 hH3 hH4 hxy
        (Nat.succ_le_succ (Nat.zero_le n))
  have hhasSum_ae : ∀ᵐ y ∂ν, HasSum (fun n ↦ u n y) (∑' n, u n y) := by
    filter_upwards [hae] with y hy
    exact (summable_posMatrixOpIter_drift hmat hH1 hH3 hH4
      (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)).hasSum
  have hhasSum : HasSum (fun n ↦ ∫ y, u n y ∂ν) (∫ y, ∑' n, u n y ∂ν) :=
    hasSum_integral_of_dominated_convergence (fun n _ ↦ bound n)
      (fun n ↦ (hu_int n).aestronglyMeasurable)
      (fun n ↦ hbound_ae n)
      (Eventually.of_forall fun _ ↦ hbound_sum)
      (integrable_const _)
      hhasSum_ae
  have htsum_eq : posMatrixOp ν mat (posMatrixPoisson ν mat) x = ∫ y, ∑' n, u n y ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    exact posMatrixPoisson_eq_tsum (projActRight_mem_stdSimplex hx hy.isAllowableMatrix)
  have hstep : ∀ n, ∫ y, u n y ∂ν =
      posMatrixOpIter ν mat (n + 1) (posMatrixDrift ν mat) x :=
    fun n ↦ (posMatrixOpIter_succ_left hmat hH3 n (measurable_posMatrixDrift hmat)
      (fun z hz ↦ abs_posMatrixDrift_le hmat hH1 hH3 hz) hx).symm
  rw [htsum_eq, ← hhasSum.tsum_eq, posMatrixPoisson_eq_tsum hx,
    (summable_posMatrixOpIter_drift hmat hH1 hH3 hH4 hx).tsum_eq_zero_add,
    posMatrixOpIter_zero _ hx]
  simp_rw [hstep]

end ContractionAndPoisson

end PaperLib.ProbabilityTheory
