module

public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.Cwikel
public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.SobolevKernel
public import PaperLib.Analysis.OperatorIdeal.BirmanSolomyakSobolev.TailBound
public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Perturbation
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Function.Lp.Subtype
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Weak Schatten Compactness, Operator Multipliers, and Localized Cube Fourier Bases

Foundational operator-ideal, Fourier-multiplier, and spatial-localization building blocks for
Birman–Solomyak weak-Schatten spectral asymptotics on $L^2(\mathbb{R}^d; H)$:

1. **Compactness and completeness properties of $\mathcal{S}_{p,\infty}$ and
   $\mathcal{S}_{p,\infty}^0$**: every weak Schatten operator ($p > 0$) is compact, finite-rank
   operators belong to $\mathcal{S}_{p,\infty}^0$, and $\mathcal{S}_{p,\infty}^0$ is closed under
   weak-Schatten quasi-norm convergence.
2. **Spatial indicator projections**: algebra, disjointness, and union decomposition identities for
   `MeasureTheory.Lp.indicatorMulCLM`.
3. **Operator-valued $L^2$ Fourier multipliers**: `MeasureTheory.Lp.operatorFourierMultiplierCLM`
   for $M \in L^\infty(E; H_1 \toL[\mathbb{C}] H_2)$, with Plancherel norm bound, composition,
   adjoint, finite-dimensional matrix-entry expansion, and oscillatory-integral kernel formula on
   integrable-Fourier inputs.
4. **Elementary Cwikel weak-Schatten bounds** ($2s < d$): explicit $\mathcal{S}_{d/s,\infty}$
   bounds for $\mathbf{1}_S \circ \langle D \rangle^{-s}$ and $\mathbf{1}_S \circ T_m$, yielding
   small-volume collar bounds with factor $(\mathrm{vol}\;S)^{s/d}$.
5. **Open Euclidean cubes and periodic Fourier bases**: scaled $L^2$ linear isometric equivalence
   $L^2(Q^\circ_{c,L}) \simeq L^2((\mathbb{R}/\mathbb{Z})^d)$ and the orthonormal periodic Fourier
   basis $L^{-d/2} e^{2\pi i \langle k, (x - c)/L\rangle}$ on $L^2(Q^\circ_{c,L})$.

## Main declarations

- `ContinuousLinearMap.MemWeakSchatten.isCompactOperator`: every $T \in \mathcal{S}_{p,\infty}$
  ($p > 0$) into a Hilbert space is compact.
- `ContinuousLinearMap.MemWeakSchattenZero.of_finiteDimensional_left`,
  `ContinuousLinearMap.MemWeakSchattenZero.of_finiteDimensional_right`,
  `ContinuousLinearMap.MemWeakSchattenZero.of_rank_le`,
  `ContinuousLinearMap.MemWeakSchattenZero.of_tendsto_weakSchattenENorm`: finite-rank membership
  and weak-Schatten quasi-norm closure of $\mathcal{S}_{p,\infty}^0$.
- `MeasureTheory.Lp.operatorFourierMultiplierCLM`,
  `MeasureTheory.Lp.norm_operatorFourierMultiplierCLM_le`,
  `MeasureTheory.Lp.operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM`,
  `MeasureTheory.Lp.coeFn_mulLp_operatorFourierMultiplierCLM_mulLp_of_integrable`:
  operator-valued $L^2$ Fourier multipliers, finite-dimensional reduction, and oscillatory-integral
  representation.
- `MeasureTheory.Lp.weakSchattenENorm_indicatorMulCLM_comp_besselMultiplierCLM_le`,
  `MeasureTheory.Lp.weakSchattenENorm_indicatorMulCLM_comp_fourierMultiplierCLM_le`:
  explicit weak-Schatten Cwikel bounds with $(\mathrm{vol}\;S)^{s/d}$ scaling ($0 < s < d/2$).
- `MeasureTheory.openEuclideanCube`, `MeasureTheory.euclideanCubeTorusEquiv`,
  `MeasureTheory.cubeFourierBasis`: open cubes $(c_i - L/2, c_i + L/2)^d$, scaled torus isometry,
  and orthonormal cube Fourier basis.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ENNReal FourierTransform
  InnerProduct InnerProductSpace NNReal Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### Section 1: Compactness and Finite-Rank Properties of Weak Schatten Classes -/

namespace ContinuousLinearMap

section WeakSchattenCompact

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Any operator of finite rank `T.rank ≤ N` belongs to $\mathcal{S}_{p,\infty}^0$ for every
$p > 0$. -/
theorem MemWeakSchattenZero.of_rank_le (T : E →L[𝕜] F) {N : ℕ} (hN : T.rank ≤ N)
    {p : ℝ} (hp : 0 < p) : T.MemWeakSchattenZero p := by
  rw [memWeakSchattenZero_iff_tendsto_zero hp]
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hrank : T.rank ≤ (n : Cardinal) := hN.trans (by exact_mod_cast hn)
  simp [T.singularValue_eq_zero_of_rank_le hrank]

/-- Any operator of finite rank belongs to $\mathcal{S}_{p,\infty}$ for every $p > 0$. -/
theorem MemWeakSchatten.of_rank_le (T : E →L[𝕜] F) {N : ℕ} (hN : T.rank ≤ N)
    {p : ℝ} (hp : 0 < p) : T.MemWeakSchatten p :=
  (MemWeakSchattenZero.of_rank_le T hN hp).memWeakSchatten

/-- Singular values vanish past the rank of a finite-rank operator, so any operator whose domain
is finite-dimensional belongs to $\mathcal{S}_{p,\infty}^0$ for every $p > 0$. -/
theorem MemWeakSchattenZero.of_finiteDimensional_left [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] F) {p : ℝ} (hp : 0 < p) : T.MemWeakSchattenZero p := by
  have hlift := (LinearMap.lift_rank_comp_le_right ((1 : E →L[𝕜] E) : E →ₗ[𝕜] E)
    (T : E →ₗ[𝕜] F)).trans (Cardinal.lift_le.mpr
      ((LinearMap.rank_le_domain ((1 : E →L[𝕜] E) : E →ₗ[𝕜] E)).trans_eq
        (Module.finrank_eq_rank 𝕜 E).symm))
  rw [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hlift
  have hcomp : T ∘L (1 : E →L[𝕜] E) = T := comp_id T
  exact hcomp ▸ MemWeakSchattenZero.of_rank_le (T ∘L (1 : E →L[𝕜] E)) hlift hp

/-- Any operator whose codomain is finite-dimensional belongs to $\mathcal{S}_{p,\infty}^0$ for
every $p > 0$. -/
theorem MemWeakSchattenZero.of_finiteDimensional_right [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) {p : ℝ} (hp : 0 < p) : T.MemWeakSchattenZero p := by
  have hrank : T.rank ≤ (Module.finrank 𝕜 F : Cardinal) :=
    (LinearMap.rank_le_range (T : E →ₗ[𝕜] F)).trans (Module.finrank_eq_rank 𝕜 F).symm.le
  exact MemWeakSchattenZero.of_rank_le T hrank hp

/-- If $S_i \to T$ in $\mathcal{S}_{p,\infty}$ quasi-norm (`weakSchattenENorm (T - S_i) p → 0`)
and eventually $S_i \in \mathcal{S}_{p,\infty}^0$, then $T \in \mathcal{S}_{p,\infty}^0$. -/
theorem MemWeakSchattenZero.of_tendsto_weakSchattenENorm {ι : Type*} {l : Filter ι}
    [l.NeBot] {T : E →L[𝕜] F} {S : ι → E →L[𝕜] F} {p : ℝ} (hp : 0 < p)
    (hS : ∀ᶠ i in l, (S i).MemWeakSchattenZero p)
    (htend : Tendsto (fun i ↦ (T - S i).weakSchattenENorm p) l (𝓝 0)) :
    T.MemWeakSchattenZero p := by
  rw [memWeakSchattenZero_iff, and_iff_right hp, ← nonpos_iff_eq_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨i, hi0, hi_lt⟩ := (hS.and (htend.eventually (Iio_mem_nhds hε))).exists
  have hadd := limsupWeakSchattenENorm_add_of_memWeakSchattenZero (T - S i) hi0
  rw [sub_add_cancel] at hadd
  exact hadd.le.trans ((limsupWeakSchattenENorm_le_weakSchattenENorm _ _).trans hi_lt.le)

end WeakSchattenCompact

section WeakSchattenCompactComplete

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every operator in the weak Schatten class $\mathcal{S}_{p,\infty}$ ($p > 0$) into a Hilbert
space is compact: its singular values satisfy $s_n(T) \le \|T\|_{p,\infty} (n+1)^{-1/p} \to 0$. -/
theorem MemWeakSchatten.isCompactOperator {T : E →L[𝕜] F} {p : ℝ} (hp : 0 < p)
    (hT : T.MemWeakSchatten p) : IsCompactOperator T := by
  refine isCompactOperator_of_tendsto_singularValue ?_
  have hbound : ∀ n : ℕ, (T.singularValue n : ℝ) ≤
      T.weakSchattenNorm p * ((n : ℝ) + 1) ^ (-(1 / p)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ((n : ℝ) + 1) ^ (1 / p) * (T.singularValue n : ℝ) ≤ T.weakSchattenNorm p := by
      have henn : ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / p) * (T.singularValue n : ℝ)) ≤
          T.weakSchattenENorm p := by
        rw [weakSchattenENorm_of_pos hp, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_pos hn_pos,
          show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        exact le_iSup (fun m : ℕ ↦
          (((m + 1 : ℕ) : ℝ≥0∞)) ^ (1 / p) * (T.singularValue m : ℝ≥0∞)) n
      rw [weakSchattenNorm_def]
      exact (ENNReal.ofReal_le_iff_le_toReal hT.weakSchattenENorm_ne_top).mp henn
    calc (T.singularValue n : ℝ)
        = ((n : ℝ) + 1) ^ (-(1 / p)) * (((n : ℝ) + 1) ^ (1 / p) * (T.singularValue n : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ ((n : ℝ) + 1) ^ (-(1 / p)) * T.weakSchattenNorm p :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = T.weakSchattenNorm p * ((n : ℝ) + 1) ^ (-(1 / p)) := mul_comm _ _
  have htend : Tendsto (fun n : ℕ ↦ T.weakSchattenNorm p * ((n : ℝ) + 1) ^ (-(1 / p)))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = T.weakSchattenNorm p * 0 by ring]
    exact Tendsto.const_mul _ ((tendsto_rpow_neg_atTop (one_div_pos.mpr hp)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact NNReal.tendsto_coe.mp (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _) hbound htend)

end WeakSchattenCompactComplete

end ContinuousLinearMap

/-! ### Section 2: Spatial Indicator Projections on $L^2$ -/

namespace MeasureTheory.Lp

section IndicatorMulAlgebra

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Composition of two spatial indicator projections is the indicator projection of the
intersection. -/
theorem indicatorMulCLM_comp_indicatorMulCLM {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ ∘L indicatorMulCLM S₂ h₂ =
      indicatorMulCLM (S₁ ∩ S₂) (h₁.inter h₂) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM h₁ (indicatorMulCLM S₂ h₂ u),
    coeFn_indicatorMulCLM h₂ u,
    coeFn_indicatorMulCLM (h₁.inter h₂) u] with x hx₁ hx₂ hx₁₂
  rw [comp_apply, hx₁, hx₁₂]
  by_cases hxS₁ : x ∈ S₁ <;> by_cases hxS₂ : x ∈ S₂ <;> simp [hxS₁, hxS₂, hx₂]

/-- Indicator projections on a.e.-disjoint measurable sets compose to $0$. -/
theorem indicatorMulCLM_comp_of_ae_disjoint {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (hdisj : μ (S₁ ∩ S₂) = 0) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ ∘L indicatorMulCLM S₂ h₂ = 0 := by
  rw [indicatorMulCLM_comp_indicatorMulCLM h₁ h₂,
    indicatorMulCLM_of_measure_eq_zero (h₁.inter h₂) hdisj]

/-- Indicator projections on disjoint measurable sets compose to $0$. -/
theorem indicatorMulCLM_comp_of_disjoint {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (hdisj : Disjoint S₁ S₂) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ ∘L indicatorMulCLM S₂ h₂ = 0 :=
  indicatorMulCLM_comp_of_ae_disjoint h₁ h₂ (by simp [hdisj.inter_eq])

/-- If $S_1 \subseteq S_2$, then $\mathbf{1}_{S_1} \circ \mathbf{1}_{S_2} = \mathbf{1}_{S_1}$. -/
theorem indicatorMulCLM_comp_of_subset_left {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (hsub : S₁ ⊆ S₂) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ ∘L indicatorMulCLM S₂ h₂ = indicatorMulCLM S₁ h₁ := by
  rw [indicatorMulCLM_comp_indicatorMulCLM h₁ h₂]
  congr 1
  exact inter_eq_left.mpr hsub

/-- If $S_2 \subseteq S_1$, then $\mathbf{1}_{S_1} \circ \mathbf{1}_{S_2} = \mathbf{1}_{S_2}$. -/
theorem indicatorMulCLM_comp_of_subset_right {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (hsub : S₂ ⊆ S₁) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ ∘L indicatorMulCLM S₂ h₂ = indicatorMulCLM S₂ h₂ := by
  rw [indicatorMulCLM_comp_indicatorMulCLM h₁ h₂]
  congr 1
  exact inter_eq_right.mpr hsub

/-- Indicator projection of an a.e.-equal measurable set. -/
theorem indicatorMulCLM_congr_ae {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (hae : S₁ =ᵐ[μ] S₂) :
    indicatorMulCLM (μ := μ) (F := F) S₁ h₁ = indicatorMulCLM S₂ h₂ := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM h₁ u, coeFn_indicatorMulCLM h₂ u, hae] with x hx₁ hx₂ hS
  rw [hx₁, hx₂]
  by_cases hx : x ∈ S₁
  · have hx' : x ∈ S₂ := hS.mp hx
    simp [hx, hx']
  · have hx' : x ∉ S₂ := fun h ↦ hx (hS.mpr h)
    simp [hx, hx']

/-- Indicator projection of a disjoint union is the sum of the indicator projections. -/
theorem indicatorMulCLM_union_of_ae_disjoint {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (hdisj : μ (S₁ ∩ S₂) = 0) :
    indicatorMulCLM (μ := μ) (F := F) (S₁ ∪ S₂) (h₁.union h₂) =
      indicatorMulCLM S₁ h₁ + indicatorMulCLM S₂ h₂ := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM (h₁.union h₂) u, coeFn_indicatorMulCLM h₁ u,
    coeFn_indicatorMulCLM h₂ u, Lp.coeFn_add (indicatorMulCLM S₁ h₁ u) (indicatorMulCLM S₂ h₂ u),
    measure_eq_zero_iff_ae_notMem.mp hdisj] with x hxU hx₁ hx₂ hadd hnot
  rw [hxU, add_apply, hadd, Pi.add_apply, hx₁, hx₂]
  by_cases hS₁ : x ∈ S₁
  · have hS₂ : x ∉ S₂ := fun hS₂ ↦ hnot ⟨hS₁, hS₂⟩
    simp [hS₁, hS₂]
  · by_cases hS₂ : x ∈ S₂ <;> simp [hS₁, hS₂]

/-- Indicator projection of a set difference $S_1 \setminus S_2$ when $S_2 \subseteq S_1$. -/
theorem indicatorMulCLM_diff {S₁ S₂ : Set α} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (hsub : S₂ ⊆ S₁) :
    indicatorMulCLM (μ := μ) (F := F) (S₁ \ S₂) (h₁.diff h₂) =
      indicatorMulCLM S₁ h₁ - indicatorMulCLM S₂ h₂ := by
  have hunion : (S₁ \ S₂) ∪ S₂ = S₁ := Set.sdiff_union_of_subset hsub
  have hdisj : μ ((S₁ \ S₂) ∩ S₂) = 0 := by simp
  have h := indicatorMulCLM_union_of_ae_disjoint (F := F) (h₁.diff h₂) h₂ hdisj
  have heq : indicatorMulCLM (μ := μ) (F := F) ((S₁ \ S₂) ∪ S₂) ((h₁.diff h₂).union h₂) =
      indicatorMulCLM S₁ h₁ := by
    congr 1
  rw [heq] at h
  exact eq_sub_of_add_eq h.symm

/-- Finite pairwise a.e.-disjoint union decomposition of `indicatorMulCLM` (indexed by `I.attach`
to avoid dependent `dite` casts). -/
theorem indicatorMulCLM_biUnion {ι : Type*} (I : Finset ι) {S : ι → Set α}
    (hS : ∀ i ∈ I, MeasurableSet (S i))
    (hdisj : (I : Set ι).Pairwise fun i j ↦ μ (S i ∩ S j) = 0) :
    indicatorMulCLM (μ := μ) (F := F) (⋃ i ∈ I, S i) (Finset.measurableSet_biUnion I hS) =
      ∑ i ∈ I.attach, indicatorMulCLM (S i.1) (hS i.1 i.2) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hSa : MeasurableSet (S a) := hS a (Finset.mem_insert_self a s)
    have hSs : ∀ i ∈ s, MeasurableSet (S i) := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    have hdisj_s : (s : Set ι).Pairwise fun i j ↦ μ (S i ∩ S j) = 0 :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj_a : μ (S a ∩ ⋃ i ∈ s, S i) = 0 := by
      rw [inter_iUnion₂]
      exact measure_biUnion_null_iff s.countable_toSet |>.mpr fun i hi ↦
        hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have h := indicatorMulCLM_union_of_ae_disjoint (F := F) hSa
      (Finset.measurableSet_biUnion s hSs) hdisj_a
    have heq : indicatorMulCLM (μ := μ) (F := F) (⋃ i ∈ insert a s, S i)
        (Finset.measurableSet_biUnion (insert a s) hS) =
        indicatorMulCLM (S a ∪ ⋃ i ∈ s, S i) (hSa.union (Finset.measurableSet_biUnion s hSs)) := by
      congr 1; exact Finset.set_biUnion_insert a s S
    rw [heq, h, ih hSs hdisj_s, Finset.attach_insert, Finset.sum_insert (by simp [ha])]
    congr 1; symm
    exact Finset.sum_image (f := fun j : {x // x ∈ insert a s} ↦ indicatorMulCLM (S j.1)
      (hS j.1 j.2)) (g := fun x : {x // x ∈ s} ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
      fun x _ y _ hxy ↦ Subtype.ext (congrArg (Subtype.val : {z // z ∈ insert a s} → ι) hxy)

end IndicatorMulAlgebra

/-! ### Section 3: Operator-Valued $L^2$ Fourier Multipliers -/

section OperatorFourierMultiplier

variable {E H₁ H₂ H₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- Continuous complex-linear maps commute with the $L^2$ Fourier transform. -/
theorem fourier_compLpL (L : H₁ →L[ℂ] H₂) (u : Lp H₁ 2 (volume : Measure E)) :
    (𝓕 (L.compLpL 2 volume u) : Lp H₂ 2 (volume : Measure E)) =
      L.compLpL 2 volume (𝓕 u : Lp H₁ 2 (volume : Measure E)) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
    (isClosed_eq
      ((fourierCLM ℂ (Lp H₂ 2 (volume : Measure E))).continuous.comp
        (L.compLpL 2 volume).continuous)
      ((L.compLpL 2 volume).continuous.comp
        (fourierCLM ℂ (Lp H₁ 2 (volume : Measure E))).continuous))
    fun φ ↦ ?_
  change (𝓕 (L.compLpL 2 volume (φ.toLp 2)) : Lp H₂ 2 (volume : Measure E)) =
    L.compLpL 2 volume (𝓕 (φ.toLp 2) : Lp H₁ 2 (volume : Measure E))
  have hLφ : L.compLpL 2 volume (φ.toLp 2) = (φ.postcompCLM L).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLpL (φ.toLp 2), (φ.postcompCLM L).coeFn_toLp 2, φ.coeFn_toLp 2]
      with x hx₁ hx₂ hx₃
    rw [hx₁, hx₂, hx₃, SchwartzMap.postcompCLM_apply]
  have hLFφ : L.compLpL 2 volume ((𝓕 φ).toLp 2) = ((𝓕 φ).postcompCLM L).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLpL ((𝓕 φ).toLp 2), ((𝓕 φ).postcompCLM L).coeFn_toLp 2,
      (𝓕 φ).coeFn_toLp 2] with x hx₁ hx₂ hx₃
    rw [hx₁, hx₂, hx₃, SchwartzMap.postcompCLM_apply]
  have hpost_fourier : 𝓕 (φ.postcompCLM L) = (𝓕 φ).postcompCLM L := by
    ext ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe,
      Real.fourier_eq, Real.fourier_eq]
    have hint : Integrable (fun x : E ↦ Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ x) volume := by
      have hcont : Continuous fun x : E ↦ (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) :=
        Continuous.subtype_val
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
      exact (φ.integrable.smul_of_top_right
        (memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun x ↦ by simp))).congr
        (.of_forall fun x ↦ by simp [Circle.smul_def])
    rw [← L.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [SchwartzMap.postcompCLM_apply, Circle.smul_def]
  rw [hLφ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hLFφ, hpost_fourier]

/-- The **operator-valued $L^2$ Fourier multiplier** on $L^2(E, H_1) \to L^2(E, H_2)$ with symbol
$M \in L^\infty(E; H_1 \toL[\mathbb{C}] H_2)$, defined by $u \mapsto \mathcal{F}^{-1}(M(\cdot)
(\mathcal{F} u)(\cdot))$. -/
def operatorFourierMultiplierCLM (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    Lp H₁ 2 (volume : Measure E) →L[ℂ] Lp H₂ 2 (volume : Measure E) :=
  fourierInvCLM ℂ (Lp H₂ 2 (volume : Measure E)) ∘L
    (ContinuousLinearMap.id ℂ (H₁ →L[ℂ] H₂)).holderL volume ∞ 2 2 M ∘L
      fourierCLM ℂ (Lp H₁ 2 (volume : Measure E))

/-- Action of `operatorFourierMultiplierCLM` on the Fourier side. -/
theorem fourier_operatorFourierMultiplierCLM (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E))
    (u : Lp H₁ 2 (volume : Measure E)) :
    (𝓕 (operatorFourierMultiplierCLM M u) : Lp H₂ 2 (volume : Measure E)) =
      (ContinuousLinearMap.id ℂ (H₁ →L[ℂ] H₂)).holderL volume ∞ 2 2 M
        (𝓕 u : Lp H₁ 2 (volume : Measure E)) := by
  rw [operatorFourierMultiplierCLM, comp_apply, comp_apply, fourierCLM_apply, fourierInvCLM_apply,
    fourier_fourierInv_eq]

/-- Pointwise a.e. action of `operatorFourierMultiplierCLM` on the Fourier side:
$\mathcal{F}(T_M u)(\eta) = M(\eta) (\mathcal{F} u(\eta))$. -/
theorem coeFn_fourier_operatorFourierMultiplierCLM (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E))
    (u : Lp H₁ 2 (volume : Measure E)) :
    ((𝓕 (operatorFourierMultiplierCLM M u) : Lp H₂ 2 (volume : Measure E)) : E → H₂) =ᵐ[volume]
      fun η ↦ (M η) ((𝓕 u : Lp H₁ 2 (volume : Measure E)) η) := by
  rw [fourier_operatorFourierMultiplierCLM]
  filter_upwards [(ContinuousLinearMap.id ℂ (H₁ →L[ℂ] H₂)).coeFn_holder (r := 2) M
      (𝓕 u : Lp H₁ 2 (volume : Measure E))] with η hη
  simpa using hη

/-- Characterization of `operatorFourierMultiplierCLM` by its action on the Fourier side. -/
theorem eq_operatorFourierMultiplierCLM_iff (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E))
    {T : Lp H₁ 2 (volume : Measure E) →L[ℂ] Lp H₂ 2 (volume : Measure E)} :
    T = operatorFourierMultiplierCLM M ↔
      ∀ u, ((𝓕 (T u) : Lp H₂ 2 (volume : Measure E)) : E → H₂) =ᵐ[volume]
        fun η ↦ (M η) ((𝓕 u : Lp H₁ 2 (volume : Measure E)) η) := by
  refine ⟨fun h u ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact coeFn_fourier_operatorFourierMultiplierCLM M u
  · ext1 u
    exact (fourierTransformₗᵢ E H₂).injective (Lp.ext
      ((h u).trans (coeFn_fourier_operatorFourierMultiplierCLM M u).symm))

/-- Plancherel norm bound for `operatorFourierMultiplierCLM` applied to a vector. -/
theorem norm_operatorFourierMultiplierCLM_apply_le (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E))
    (u : Lp H₁ 2 (volume : Measure E)) :
    ‖operatorFourierMultiplierCLM M u‖ ≤ ‖M‖ * ‖u‖ := by
  rw [← norm_fourier_eq (operatorFourierMultiplierCLM M u), fourier_operatorFourierMultiplierCLM,
    holderL_apply_apply]
  have hle := (ContinuousLinearMap.id ℂ (H₁ →L[ℂ] H₂)).norm_holder_apply_apply_le
    (μ := (volume : Measure E)) (r := 2) M (𝓕 u : Lp H₁ 2 (volume : Measure E))
  rw [norm_fourier_eq] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right norm_id_le (norm_nonneg M)).trans_eq (one_mul ‖M‖))
    (norm_nonneg u))

/-- **Plancherel operator-norm bound**: $\|T_M\|_{L^2 \to L^2} \le \|M\|_{L^\infty}$. -/
theorem norm_operatorFourierMultiplierCLM_le (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    ‖operatorFourierMultiplierCLM M‖ ≤ ‖M‖ :=
  opNorm_le_bound _ (norm_nonneg M) (norm_operatorFourierMultiplierCLM_apply_le M)

@[simp]
theorem operatorFourierMultiplierCLM_zero :
    operatorFourierMultiplierCLM (0 : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) = 0 := by
  simp [operatorFourierMultiplierCLM]

theorem operatorFourierMultiplierCLM_add (M₁ M₂ : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    operatorFourierMultiplierCLM (M₁ + M₂) =
      operatorFourierMultiplierCLM M₁ + operatorFourierMultiplierCLM M₂ := by
  rw [operatorFourierMultiplierCLM, operatorFourierMultiplierCLM, operatorFourierMultiplierCLM,
    map_add, add_comp, comp_add]

theorem operatorFourierMultiplierCLM_smul (c : ℂ)
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    operatorFourierMultiplierCLM (c • M) = c • operatorFourierMultiplierCLM M := by
  rw [operatorFourierMultiplierCLM, operatorFourierMultiplierCLM, map_smul, smul_comp, comp_smul]

theorem operatorFourierMultiplierCLM_sub (M₁ M₂ : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    operatorFourierMultiplierCLM (M₁ - M₂) =
      operatorFourierMultiplierCLM M₁ - operatorFourierMultiplierCLM M₂ := by
  rw [operatorFourierMultiplierCLM, operatorFourierMultiplierCLM, operatorFourierMultiplierCLM,
    map_sub, sub_comp, comp_sub]

theorem operatorFourierMultiplierCLM_sum {ι : Type*} (I : Finset ι)
    (M : ι → Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    operatorFourierMultiplierCLM (∑ i ∈ I, M i) =
      ∑ i ∈ I, operatorFourierMultiplierCLM (M i) := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, operatorFourierMultiplierCLM_add, ih]

/-- Scalar symbols embed into operator symbols via `toSpanSingleton`. -/
theorem operatorFourierMultiplierCLM_smul_const (m : Lp ℂ ∞ (volume : Measure E))
    (A : H₁ →L[ℂ] H₂) :
    operatorFourierMultiplierCLM ((ContinuousLinearMap.toSpanSingleton ℂ A).compLp m) =
      A.compLpL 2 volume ∘L fourierMultiplierCLM H₁ m := by
  refine ((eq_operatorFourierMultiplierCLM_iff _).mpr fun u ↦ ?_).symm
  rw [comp_apply, fourier_compLpL A (fourierMultiplierCLM H₁ m u), fourier_fourierMultiplierCLM]
  filter_upwards [A.coeFn_compLpL (m • (𝓕 u : Lp H₁ 2 (volume : Measure E)) :
      Lp H₁ 2 (volume : Measure E)),
    coeFn_lpSMul (r := 2) m (𝓕 u : Lp H₁ 2 (volume : Measure E)),
    (ContinuousLinearMap.toSpanSingleton ℂ A).coeFn_compLp m] with η h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply', h₃, toSpanSingleton_apply, map_smul, smul_apply]

/-- Adjoint of an operator-valued $L^2$ Fourier multiplier: $(T_M)^\dagger = T_{M^\dagger}$. -/
theorem adjoint_operatorFourierMultiplierCLM (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    (operatorFourierMultiplierCLM M)† =
      operatorFourierMultiplierCLM (ContinuousLinearMap.adjointRealCLM.compLp M) := by
  refine ((eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
  rw [← inner_fourier_eq, ← inner_fourier_eq u, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_operatorFourierMultiplierCLM
      (ContinuousLinearMap.adjointRealCLM.compLp M) u,
    coeFn_fourier_operatorFourierMultiplierCLM M v,
    ContinuousLinearMap.adjointRealCLM.coeFn_compLp M] with η h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousLinearMap.adjointRealCLM_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Composition of two operator-valued $L^2$ Fourier multipliers is the multiplier of the
pointwise composition symbol. -/
theorem operatorFourierMultiplierCLM_comp (M₂ : Lp (H₂ →L[ℂ] H₃) ∞ (volume : Measure E))
    (M₁ : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    operatorFourierMultiplierCLM M₂ ∘L operatorFourierMultiplierCLM M₁ =
      operatorFourierMultiplierCLM
        ((ContinuousLinearMap.compL ℂ H₁ H₂ H₃).holderL volume ∞ ∞ ∞ M₂ M₁) := by
  refine (eq_operatorFourierMultiplierCLM_iff _).mpr fun u ↦ ?_
  rw [comp_apply]
  filter_upwards [coeFn_fourier_operatorFourierMultiplierCLM M₂ (operatorFourierMultiplierCLM M₁ u),
    coeFn_fourier_operatorFourierMultiplierCLM M₁ u,
    (ContinuousLinearMap.compL ℂ H₁ H₂ H₃).coeFn_holder (r := ∞) M₂ M₁] with η h₂ h₁ hcomp
  rw [h₂, h₁, holderL_apply_apply, hcomp, compL_apply, comp_apply]

/-- Post-composition by a constant operator $B : H_2 \toL[\mathbb{C}] H_3$ commutes into the
operator symbol. -/
theorem compLpL_comp_operatorFourierMultiplierCLM (B : H₂ →L[ℂ] H₃)
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    B.compLpL 2 volume ∘L operatorFourierMultiplierCLM M =
      operatorFourierMultiplierCLM ((ContinuousLinearMap.compL ℂ H₁ H₂ H₃ B).compLp M) := by
  refine (eq_operatorFourierMultiplierCLM_iff _).mpr fun u ↦ ?_
  rw [comp_apply, fourier_compLpL B (operatorFourierMultiplierCLM M u)]
  filter_upwards [B.coeFn_compLpL (𝓕 (operatorFourierMultiplierCLM M u) :
      Lp H₂ 2 (volume : Measure E)),
    coeFn_fourier_operatorFourierMultiplierCLM M u,
    (ContinuousLinearMap.compL ℂ H₁ H₂ H₃ B).coeFn_compLp M] with η hB hM hBM
  rw [hB, hM, hBM, compL_apply, comp_apply]

/-- Pre-composition by a constant operator $A : H_3 \toL[\mathbb{C}] H_1$ commutes into the
operator symbol. -/
theorem operatorFourierMultiplierCLM_comp_compLpL (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E))
    (A : H₃ →L[ℂ] H₁) :
    operatorFourierMultiplierCLM M ∘L A.compLpL 2 volume =
      operatorFourierMultiplierCLM (((ContinuousLinearMap.compL ℂ H₃ H₁ H₂).flip A).compLp M) := by
  refine (eq_operatorFourierMultiplierCLM_iff _).mpr fun u ↦ ?_
  rw [comp_apply]
  filter_upwards [coeFn_fourier_operatorFourierMultiplierCLM M (A.compLpL 2 volume u),
    fourier_compLpL A u ▸ A.coeFn_compLpL (𝓕 u : Lp H₃ 2 (volume : Measure E)),
    ((ContinuousLinearMap.compL ℂ H₃ H₁ H₂).flip A).coeFn_compLp M] with η hM hA hMA
  rw [hM, hMA]
  have hA' : ((𝓕 (A.compLpL 2 volume u) : Lp H₁ 2 (volume : Measure E)) : E → H₁) η =
      A (((𝓕 u : Lp H₃ 2 (volume : Measure E)) : E → H₃) η) := hA
  rw [hA', flip_apply, compL_apply, comp_apply]

/-- **Matrix-entry decomposition of an operator-valued $L^2$ Fourier multiplier**: when $H_1$ and
$H_2$ are finite-dimensional complex Hilbert spaces with orthonormal bases $\{e_i\}$ and $\{f_j\}$,
$$T_M = \sum_{i, j} (|f_j\rangle \circ T_{\langle f_j, M(\cdot) e_i\rangle} \circ \langle e_i|),$$
reducing any ideal or singular-value estimate for $T_M$ to finitely many scalar multipliers. -/
theorem operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (M : Lp (H₁ →L[ℂ] H₂) ∞ (volume : Measure E)) :
    let b₁ := stdOrthonormalBasis ℂ H₁
    let b₂ := stdOrthonormalBasis ℂ H₂
    operatorFourierMultiplierCLM M =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        ((ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
          fourierMultiplierCLM ℂ
            (((innerSL ℂ (b₂ j)).comp
              ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M) ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) := by
  intro b₁ b₂
  refine ((eq_operatorFourierMultiplierCLM_iff M).mpr fun u ↦ ?_).symm
  let termOp (i : Fin (Module.finrank ℂ H₁)) (j : Fin (Module.finrank ℂ H₂)) :
      Lp H₁ 2 (volume : Measure E) →L[ℂ] Lp H₂ 2 (volume : Measure E) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L
      fourierMultiplierCLM ℂ
        (((innerSL ℂ (b₂ j)).comp ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M) ∘L
      (innerSL ℂ (b₁ i)).compLpL 2 volume
  have hterm : ∀ (i : Fin (Module.finrank ℂ H₁)) (j : Fin (Module.finrank ℂ H₂)),
      ((𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E)) : E → H₂) =ᵐ[volume]
        fun η ↦ ⟪b₂ j, (M η) (b₁ i)⟫_ℂ •
          ⟪b₁ i, ((𝓕 u : Lp H₁ 2 (volume : Measure E)) : E → H₁) η⟫_ℂ • b₂ j := fun i j ↦ by
    set m_ij := (((innerSL ℂ (b₂ j)).comp
      ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).compLp M)
    set v_i := (innerSL ℂ (b₁ i)).compLpL 2 volume u
    have h_eq : termOp i j u =
        (ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).compLpL 2 volume
          (fourierMultiplierCLM ℂ m_ij v_i) := rfl
    have hf1 : (𝓕 ((ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).compLpL 2 volume
        (fourierMultiplierCLM ℂ m_ij v_i)) : Lp H₂ 2 (volume : Measure E)) =
        (ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).compLpL 2 volume
          (m_ij • (𝓕 v_i : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) := by
      rw [fourier_compLpL, fourier_fourierMultiplierCLM]
    have hf2 : (𝓕 v_i : Lp ℂ 2 (volume : Measure E)) =
        (innerSL ℂ (b₁ i)).compLpL 2 volume (𝓕 u : Lp H₁ 2 (volume : Measure E)) :=
      fourier_compLpL (innerSL ℂ (b₁ i)) u
    rw [h_eq, hf1, hf2]
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (b₂ j)).coeFn_compLpL
        (m_ij • ((innerSL ℂ (b₁ i)).compLpL 2 volume (𝓕 u : Lp H₁ 2 (volume : Measure E))) :
          Lp ℂ 2 (volume : Measure E)),
      coeFn_lpSMul (r := 2) m_ij
        ((innerSL ℂ (b₁ i)).compLpL 2 volume (𝓕 u : Lp H₁ 2 (volume : Measure E))),
      (((innerSL ℂ (b₂ j)).comp
        ((ContinuousLinearMap.apply ℂ H₂) (b₁ i))).coeFn_compLp M),
      (innerSL ℂ (b₁ i)).coeFn_compLpL (𝓕 u : Lp H₁ 2 (volume : Measure E))]
      with η hspan hsmul hmij hvi
    rw [hspan, hsmul, Pi.smul_apply', hmij, hvi]
    simp [toSpanSingleton_apply, smul_smul, mul_comm]
  let F₂ := fourierCLM ℂ (Lp H₂ 2 (volume : Measure E))
  have hmap : (𝓕 ((∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
      termOp i j) u) : Lp H₂ 2 (volume : Measure E)) =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        (𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E)) := by
    change F₂ ((∑ i, ∑ j, termOp i j) u) = ∑ i, ∑ j, F₂ (termOp i j u)
    rw [sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_apply, map_sum]
  change ((𝓕 ((∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
      termOp i j) u) : Lp H₂ 2 (volume : Measure E)) : E → H₂) =ᵐ[volume] _
  rw [hmap]
  have hae_all : ∀ᵐ η ∂(volume : Measure E),
      ∀ (i : Fin (Module.finrank ℂ H₁)) (j : Fin (Module.finrank ℂ H₂)),
        ((𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E)) : E → H₂) η =
          ⟪b₂ j, (M η) (b₁ i)⟫_ℂ •
            ⟪b₁ i, ((𝓕 u : Lp H₁ 2 (volume : Measure E)) : E → H₁) η⟫_ℂ • b₂ j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hterm i j
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin (Module.finrank ℂ H₁) ↦
      ∑ j : Fin (Module.finrank ℂ H₂), (𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E))),
    eventually_all.mpr fun i : Fin (Module.finrank ℂ H₁) ↦
      Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin (Module.finrank ℂ H₂) ↦
        (𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E))),
    hae_all] with η hsum₁ hsum₂ hall
  rw [hsum₁]
  have hsum_eq : (∑ i : Fin (Module.finrank ℂ H₁),
      ((∑ j : Fin (Module.finrank ℂ H₂),
        (𝓕 (termOp i j u) : Lp H₂ 2 (volume : Measure E)) : Lp H₂ 2 (volume : Measure E)) :
          E → H₂) η) =
      ∑ i : Fin (Module.finrank ℂ H₁), ∑ j : Fin (Module.finrank ℂ H₂),
        ⟪b₂ j, (M η) (b₁ i)⟫_ℂ •
          ⟪b₁ i, ((𝓕 u : Lp H₁ 2 (volume : Measure E)) : E → H₁) η⟫_ℂ • b₂ j :=
    Finset.sum_congr rfl fun i _ ↦ (hsum₂ i).trans (Finset.sum_congr rfl fun j _ ↦ hall i j)
  rw [hsum_eq]
  have hrepr₁ := b₁.sum_repr' (((𝓕 u : Lp H₁ 2 (volume : Measure E)) : E → H₁) η)
  conv_rhs => rw [← hrepr₁, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr₂ := b₂.sum_repr' ((M η) (b₁ i))
  conv_rhs => rw [map_smul, ← hrepr₂, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

omit [CompleteSpace H₁] in
/-- **Oscillatory-integral representation of $\mathcal{B} \circ T_{X(2\pi \cdot)} \circ \mathcal{A}$
on integrable-Fourier inputs** (`main.tex` `\eqref{eq:inthomo}`): if $\mathcal{A} u \in L^1(E) \cap
L^2(E)$ and $\eta \mapsto X(2\pi \eta) \mathcal{F}(\mathcal{A} u)(\eta)$ is integrable on $E$, then
for a.e. $x \in E$,
$$(\mathcal{B} \circ T_{X(2\pi \cdot)} \circ \mathcal{A}) u(x) =
  (2\pi)^{-d} \int_E \mathcal{B}(x) \left(e^{i\langle x, \xi\rangle}
    X(\xi) \int_E e^{-i\langle y, \xi\rangle} \mathcal{A}(y) u(y)\,dy\right) d\xi.$$ -/
theorem coeFn_mulLp_operatorFourierMultiplierCLM_mulLp_of_integrable
    {M₁ M₂ : Type*} [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    (A : BoundedContinuousFunction E (H₁ →L[ℂ] M₁))
    (B : BoundedContinuousFunction E (M₂ →L[ℂ] H₂))
    {X : E → M₁ →L[ℂ] M₂} (hX : MemLp (fun η : E ↦ X ((2 * Real.pi) • η)) ∞ (volume : Measure E))
    (u : Lp H₁ 2 (volume : Measure E))
    (hAu_int : Integrable (BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A u)
      (volume : Measure E))
    (hXFAu_int : Integrable
      (fun η : E ↦ X ((2 * Real.pi) • η)
        (𝓕 (BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A u : E → M₁) η))
      (volume : Measure E)) :
    (((BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top B ∘L
        operatorFourierMultiplierCLM (hX.toLp (fun η : E ↦ X ((2 * Real.pi) • η))) ∘L
        BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A) u :
          Lp H₂ 2 (volume : Measure E)) : E → H₂) =ᵐ[volume]
      fun x ↦ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ •
        ∫ ξ : E, B x (Complex.exp (Complex.I * ↑⟪x, ξ⟫_ℝ) •
          X ξ (∫ y : E, Complex.exp (-Complex.I * ↑⟪y, ξ⟫_ℝ) • (A y (u y)))) := by
  set Au : Lp M₁ 2 (volume : Measure E) :=
    BoundedContinuousFunction.mulLp volume 2 ENNReal.ofNat_ne_top A u
  set M_lp : Lp (M₁ →L[ℂ] M₂) ∞ (volume : Measure E) :=
    hX.toLp (fun η : E ↦ X ((2 * Real.pi) • η))
  set w_lp : Lp M₂ 2 (volume : Measure E) := operatorFourierMultiplierCLM M_lp Au
  set g : E → M₂ := fun η ↦ X ((2 * Real.pi) • η) (𝓕 (Au : E → M₁) η)
  have hFAu_ae : ((𝓕 Au : Lp M₁ 2 (volume : Measure E)) : E → M₁) =ᵐ[volume]
      𝓕 (Au : E → M₁) := by
    have hmem2 : MemLp (Au : E → M₁) 2 volume := Lp.memLp Au
    have htoLp : hmem2.toLp (Au : E → M₁) = Au := Lp.ext hmem2.coeFn_toLp
    simpa [htoLp] using hAu_int.coeFn_fourier_toLp hmem2
  have hFw_ae : ((𝓕 w_lp : Lp M₂ 2 (volume : Measure E)) : E → M₂) =ᵐ[volume] g := by
    filter_upwards [coeFn_fourier_operatorFourierMultiplierCLM M_lp Au, hX.coeFn_toLp, hFAu_ae]
      with η hFw hM hF
    rw [hFw, hM, hF]
  have hg_mem1 : MemLp g 1 volume := memLp_one_iff_integrable.mpr hXFAu_int
  set v1 : Lp M₂ 1 (volume : Measure E) := hg_mem1.toLp g
  have hdist_eq : 𝓕 (w_lp : 𝓢'(E, M₂)) = (v1 : 𝓢'(E, M₂)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hFw_ae, hg_mem1.coeFn_toLp] with η h1 h2
    rw [h1, h2]
  have hw_ae : (w_lp : E → M₂) =ᵐ[volume] 𝓕⁻ g :=
    (Lp.ae_eq_fourierInv_of_fourier_eq hdist_eq).trans <| .of_forall fun x ↦ by
      rw [Real.fourierInv_eq, Real.fourierInv_eq]
      exact integral_congr_ae (hg_mem1.coeFn_toLp.mono fun η hη ↦ by simp [v1, hη])
  have hFAu_int : ∀ ξ : E,
      𝓕 (Au : E → M₁) ((2 * Real.pi)⁻¹ • ξ) =
        ∫ y : E, Complex.exp (-Complex.I * ↑⟪y, ξ⟫_ℝ) • (A y (u y)) := fun ξ ↦ by
    rw [Real.fourier_eq]
    refine integral_congr_ae
      (BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top A u |>.mono fun y hy ↦ ?_)
    have hy' : (Au : E → M₁) y = A y (u y) := hy
    dsimp only
    rw [hy', Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
    congr 2
    push_cast
    field_simp [Real.two_pi_pos.ne']
  filter_upwards [BoundedContinuousFunction.coeFn_mulLp ENNReal.ofNat_ne_top B w_lp, hw_ae]
    with x hBx hwx
  simp only [comp_apply]
  rw [hBx, hwx, Real.fourierInv_eq]
  have h_int_g : Integrable (fun η : E ↦ Real.fourierChar ⟪η, x⟫_ℝ • g η) volume := by
    have hcont : Continuous fun η : E ↦ (Real.fourierChar ⟪η, x⟫_ℝ : ℂ) :=
      Continuous.subtype_val
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    exact (hXFAu_int.smul_of_top_right
      (memLp_top_of_bound hcont.aestronglyMeasurable 1 (.of_forall fun η ↦ by simp))).congr
      (.of_forall fun η ↦ by simp [Circle.smul_def])
  have hB_comm : B x (∫ η : E, Real.fourierChar ⟪η, x⟫_ℝ • g η) =
      ∫ η : E, B x (Real.fourierChar ⟪η, x⟫_ℝ • g η) :=
    ((B x).integral_comp_comm h_int_g).symm
  rw [hB_comm]
  let F_int : E → H₂ := fun z : E ↦
    B x (Complex.exp (Complex.I * ↑⟪x, z⟫_ℝ) •
      X z (∫ y : E, Complex.exp (-Complex.I * ↑⟪y, z⟫_ℝ) • (A y (u y))))
  have hcongr : (∫ η : E, B x (Real.fourierChar ⟪η, x⟫_ℝ • g η)) =
      ∫ ξ : E, F_int ((2 * Real.pi) • ξ) := by
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    have hsmul_inv : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η) = η :=
      inv_smul_smul₀ Real.two_pi_pos.ne' η
    dsimp only [F_int, g]
    rw [← hFAu_int ((2 * Real.pi) • η), hsmul_inv]
    simp only [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, real_inner_comm x η]
    congr 3
    push_cast
    ring
  rw [hcongr, Measure.integral_comp_smul_of_nonneg (volume : Measure E) F_int
    (2 * Real.pi) (hR := Real.two_pi_pos.le)]

end OperatorFourierMultiplier

/-! ### Section 4: Elementary Cwikel Weak-Schatten Bounds ($0 < s < d / 2$) -/

section BesselWeakSchatten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Elementary Cwikel weak-Schatten bound for homogeneous-decay symbols** ($0 < s < d / 2$,
$p = d / s > 2$):
$$\|\mathbf{1}_S \circ T_m\|_{d / s, \infty} \le
  M\, C_{E, s}\, (\mathrm{vol}\;S)^{s / d}.$$ -/
theorem weakSchattenENorm_indicatorMulCLM_comp_fourierMultiplierCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → ‖m ξ‖ ≤ M * ‖ξ‖ ^ (-s)) :
    (indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).weakSchattenENorm
        ((Module.finrank ℝ E : ℝ) / s) ≤
      ENNReal.ofReal (M * cwikelConstant E s *
        (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ))) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hp_pos : 0 < (Module.finrank ℝ E : ℝ) / s := div_pos hd_pos hs0
  have hp_inv : 1 / ((Module.finrank ℝ E : ℝ) / s) = s / (Module.finrank ℝ E : ℝ) :=
    one_div_div _ _
  rw [ContinuousLinearMap.weakSchattenENorm_of_pos hp_pos, iSup_le_iff]
  intro n
  have hcw := mul_singularValue_indicatorMulCLM_comp_fourierMultiplierCLM_le
    hs0 hsd hS hS_fin hM hm n
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hconv : (((n + 1 : ℕ) : ℝ≥0∞)) ^ (1 / ((Module.finrank ℝ E : ℝ) / s)) *
      ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ≥0∞) =
      ENNReal.ofReal (((n : ℝ) + 1) ^ (s / (Module.finrank ℝ E : ℝ)) *
        ((indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ m).singularValue n : ℝ)) := by
    rw [hp_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_rpow_of_pos hn_pos,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hcw

/-- Adjoint form: $\|T_m \circ \mathbf{1}_S\|_{d / s, \infty} \le M\, C_{E, s}\,
(\mathrm{vol}\;S)^{s / d}$ for $0 < s < d / 2$. -/
theorem weakSchattenENorm_fourierMultiplierCLM_comp_indicatorMulCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤)
    {m : Lp ℂ ∞ (volume : Measure E)} {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 → ‖m ξ‖ ≤ M * ‖ξ‖ ^ (-s)) :
    (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS).weakSchattenENorm
        ((Module.finrank ℝ E : ℝ) / s) ≤
      ENNReal.ofReal (M * cwikelConstant E s *
        (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ))) := by
  have hadj : (fourierMultiplierCLM ℂ m ∘L indicatorMulCLM (F := ℂ) S hS)† =
      indicatorMulCLM (F := ℂ) S hS ∘L fourierMultiplierCLM ℂ (star m) := by
    rw [adjoint_comp, adjoint_indicatorMulCLM hS, adjoint_fourierMultiplierCLM]
  rw [← ContinuousLinearMap.weakSchattenENorm_adjoint, hadj]
  refine weakSchattenENorm_indicatorMulCLM_comp_fourierMultiplierCLM_le hs0 hsd hS hS_fin hM ?_
  filter_upwards [Lp.coeFn_star m, hm] with ξ hstar hξ hne
  rw [hstar, Pi.star_apply, norm_star]
  exact hξ hne

/-- **Elementary Cwikel weak-Schatten bound for Bessel multipliers**:
$\|\mathbf{1}_S \circ \langle D \rangle^{-s}\|_{d / s, \infty} \le C_{E, s}
(\mathrm{vol}\;S)^{s / d}$ for $0 < s < d / 2$. -/
theorem weakSchattenENorm_indicatorMulCLM_comp_besselMultiplierCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤) :
    (indicatorMulCLM (F := ℂ) S hS ∘L besselMultiplierCLM ℂ s).weakSchattenENorm
        ((Module.finrank ℝ E : ℝ) / s) ≤
      ENNReal.ofReal (cwikelConstant E s *
        (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ))) := by
  rw [besselMultiplierCLM_def]
  simpa only [one_mul] using
    weakSchattenENorm_indicatorMulCLM_comp_fourierMultiplierCLM_le hs0 hsd hS hS_fin zero_le_one
      (m := besselSymbol E s) (M := 1)
      ((coeFn_besselSymbol_of_nonneg (E := E) hs0.le).mono fun ξ hξ hne0 ↦ by
        have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne0
        have hrp : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (-s / 2) := Real.rpow_nonneg (by positivity) _
        rw [hξ, Complex.norm_real, Real.norm_of_nonneg hrp, one_mul]
        calc (1 + ‖ξ‖ ^ 2) ^ (-s / 2)
            ≤ (‖ξ‖ ^ 2) ^ (-s / 2) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hpos)
              (le_add_of_nonneg_left zero_le_one) (by linarith)
          _ = ‖ξ‖ ^ (-s) := by
              rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hpos.le]; congr 1; ring)

/-- Adjoint Bessel bound: $\|\langle D \rangle^{-s} \circ \mathbf{1}_S\|_{d / s, \infty} \le
C_{E, s} (\mathrm{vol}\;S)^{s / d}$ for $0 < s < d / 2$. -/
theorem weakSchattenENorm_besselMultiplierCLM_comp_indicatorMulCLM_le
    [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ) / 2)
    {S : Set E} (hS : MeasurableSet S) (hS_fin : volume S ≠ ⊤) :
    (besselMultiplierCLM ℂ s ∘L indicatorMulCLM (F := ℂ) S hS).weakSchattenENorm
        ((Module.finrank ℝ E : ℝ) / s) ≤
      ENNReal.ofReal (cwikelConstant E s *
        (volume.real S) ^ (s / (Module.finrank ℝ E : ℝ))) := by
  have hadj : (besselMultiplierCLM ℂ s ∘L indicatorMulCLM (F := ℂ) S hS)† =
      indicatorMulCLM (F := ℂ) S hS ∘L besselMultiplierCLM ℂ s := by
    rw [adjoint_comp, adjoint_indicatorMulCLM hS, besselMultiplierCLM_def,
      adjoint_fourierMultiplierCLM]
    congr 2
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_star (besselSymbol E s),
      coeFn_besselSymbol_of_nonneg (E := E) hs0.le] with ξ hstar hξ
    rw [hstar, Pi.star_apply, hξ, RCLike.star_def, Complex.conj_ofReal]
  rw [← ContinuousLinearMap.weakSchattenENorm_adjoint, hadj]
  exact weakSchattenENorm_indicatorMulCLM_comp_besselMultiplierCLM_le hs0 hsd hS hS_fin

end BesselWeakSchatten

end MeasureTheory.Lp

/-! ### Section 5: Open Euclidean Cubes and Orthonormal Periodic Fourier Bases -/

namespace MeasureTheory

section OpenEuclideanCube

/-- The open coordinate cube
$Q^\circ_{c, L} = \{x \in \mathbb{R}^d \mid \forall i,\, |x_i - c_i| < L / 2\}$
centered at $c \in \mathbb{R}^d$ with side length $L$. -/
def openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, |x i - c i| < L / 2}

theorem openEuclideanCube_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    openEuclideanCube c L = {x | ∀ i : Fin d, |x i - c i| < L / 2} := by
  rw [openEuclideanCube]

@[simp, grind =]
theorem mem_openEuclideanCube {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    x ∈ openEuclideanCube c L ↔ ∀ i : Fin d, |x i - c i| < L / 2 := by
  rw [openEuclideanCube_def]
  rfl

theorem isOpen_openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    IsOpen (openEuclideanCube c L) := by
  rw [show openEuclideanCube c L = ⋂ i : Fin d, {x | |x i - c i| < L / 2} by
    ext x; simp [openEuclideanCube]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).sub continuous_const).abs continuous_const

theorem measurableSet_openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    MeasurableSet (openEuclideanCube c L) :=
  (isOpen_openEuclideanCube c L).measurableSet

theorem openEuclideanCube_subset_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    openEuclideanCube c L ⊆ euclideanCube c L :=
  fun _ hx ↦ mem_euclideanCube.mpr fun i ↦ (mem_openEuclideanCube.mp hx i).le

theorem isBounded_openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Bornology.IsBounded (openEuclideanCube c L) :=
  (isCompact_euclideanCube c L).isBounded.subset (openEuclideanCube_subset_euclideanCube c L)

theorem volume_openEuclideanCube_lt_top {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    volume (openEuclideanCube c L) < ⊤ :=
  (measure_mono (openEuclideanCube_subset_euclideanCube c L)).trans_lt
    (volume_euclideanCube_lt_top c L)

theorem openEuclideanCube_ae_eq_euclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    openEuclideanCube c L =ᵐ[volume] euclideanCube c L := by
  have hpre_open : openEuclideanCube c L = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Ioo (c i - L / 2) (c i + L / 2)) := by
    ext x; simp only [mem_openEuclideanCube, mem_preimage, mem_univ_pi, Set.mem_Ioo, abs_lt]
    exact ⟨fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
      fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩
  have hpre_closed : euclideanCube c L = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Icc (c i - L / 2) (c i + L / 2)) := by
    ext x; simp only [mem_euclideanCube, mem_preimage, mem_univ_pi, Set.mem_Icc, abs_le]
    exact ⟨fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩,
      fun h i ↦ ⟨by linarith [(h i).1], by linarith [(h i).2]⟩⟩
  have hpi : (Set.univ.pi fun i : Fin d ↦ Set.Ioo (c i - L / 2) (c i + L / 2)) =ᵐ[volume]
      (Set.univ.pi fun i : Fin d ↦ Set.Icc (c i - L / 2) (c i + L / 2)) := by
    simpa [volume_pi] using
      Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
        (f := fun i ↦ c i - L / 2) (g := fun i ↦ c i + L / 2)
  rw [hpre_open, hpre_closed]
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq hpi

theorem volume_openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 ≤ L) :
    volume (openEuclideanCube c L) = ENNReal.ofReal (L ^ d) := by
  rw [measure_congr (openEuclideanCube_ae_eq_euclideanCube c L), volume_euclideanCube c hL]

theorem volume_real_openEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 ≤ L) :
    volume.real (openEuclideanCube c L) = L ^ d := by
  rw [measureReal_def, volume_openEuclideanCube c hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

theorem openEuclideanCube_mono {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L₁ L₂ : ℝ}
    (h : L₁ ≤ L₂) : openEuclideanCube c L₁ ⊆ openEuclideanCube c L₂ :=
  fun _ hx ↦ mem_openEuclideanCube.mpr fun i ↦
    (mem_openEuclideanCube.mp hx i).trans_le (by linarith)

/-- Scaled coordinate projection from the open cube $Q^\circ_{c, L}$ to the unit torus
$(\mathbb{R}/\mathbb{Z})^d$: $x \mapsto ((x_i - c_i) / L \bmod 1)_i$. -/
def euclideanCubeToTorus {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (x : openEuclideanCube c L) : UnitAddTorus (Fin d) :=
  fun i ↦ (((x.1 i - c i) / L : ℝ) : UnitAddCircle)

theorem euclideanCubeToTorus_apply {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (x : openEuclideanCube c L) (i : Fin d) :
    euclideanCubeToTorus c L x i = (((x.1 i - c i) / L : ℝ) : UnitAddCircle) := by
  rw [euclideanCubeToTorus]

/-- Inverse map from $(\mathbb{R}/\mathbb{Z})^d$ to $Q^\circ_{c, L}$ on the interior of the
fundamental domain $(-1/2, 1/2]^d$ (sending the measure-zero boundary point $1/2 \bmod 1$ to the
center $c_i$ so every output lies strictly inside $Q^\circ_{c, L}$). -/
private def torusToEuclideanCube {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (z : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    let t : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i)).1
    if |t| < 1 / 2 then c i + L * t else c i

private theorem torusToEuclideanCube_mem {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) (z : UnitAddTorus (Fin d)) :
    torusToEuclideanCube c L z ∈ openEuclideanCube c L := by
  rw [mem_openEuclideanCube]
  intro i
  simp only [torusToEuclideanCube, PiLp.toLp_apply]
  split_ifs with ht
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hL]
    nlinarith
  · simp [hL]

private def torusToEuclideanCubeSub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (z : UnitAddTorus (Fin d)) : openEuclideanCube c L :=
  ⟨torusToEuclideanCube c L z, torusToEuclideanCube_mem c hL z⟩

private theorem measurable_euclideanCubeToTorus {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    Measurable (euclideanCubeToTorus c L) :=
  Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp
    ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_subtype_val).sub
      continuous_const).div_const L).measurable

private theorem measurable_torusToEuclideanCubeSub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) : Measurable (torusToEuclideanCubeSub c hL) := by
  refine Measurable.subtype_mk <|
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp <|
      Measurable.of_eval fun i ↦ ?_
  have hm_t : Measurable fun z : UnitAddTorus (Fin d) ↦
      (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i)).1 :=
    measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2 : ℝ)).measurable.comp (measurable_pi_apply i))
  have hm_set : MeasurableSet {z : UnitAddTorus (Fin d) |
      |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i)).1| < 1 / 2} :=
    measurableSet_lt (continuous_abs.measurable.comp hm_t) measurable_const
  exact Measurable.ite hm_set (measurable_const.add (hm_t.const_mul L)) measurable_const

private theorem map_euclideanCubeToTorus {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) :
    Measure.map (euclideanCubeToTorus c L)
        (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (L ^ d) • (volume : Measure (UnitAddTorus (Fin d))) := by
  ext s hs
  rw [Measure.map_apply (measurable_euclideanCubeToTorus c L) hs, smul_apply, smul_eq_mul,
    ← MeasureTheory.lintegral_indicator_one hs]
  have hlin_tor : (∫⁻ z : UnitAddTorus (Fin d), s.indicator 1 z ∂volume) =
      ∫⁻ y : Fin d → ℝ in {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        s.indicator 1 (fun i ↦ (y i : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.lintegral_preimage (fun z ↦ s.indicator 1 z) (fun _ : Fin d ↦ (-1 / 2 : ℝ))
  rw [hlin_tor]
  have hsub_meas := measurableSet_openEuclideanCube c L
  have hcomap : (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d)))
      (euclideanCubeToTorus c L ⁻¹' s) =
      volume (((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d)) ''
        (euclideanCubeToTorus c L ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hsub_meas).comap_apply volume _
  rw [hcomap]
  set S_euc : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ openEuclideanCube c L | (fun i : Fin d ↦ (((x i - c i) / L : ℝ) : UnitAddCircle)) ∈ s}
  have h_img_eq : (((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d)) ''
      (euclideanCubeToTorus c L ⁻¹' s)) = S_euc := by
    ext x; constructor
    · rintro ⟨⟨y, hyQ⟩, hys, rfl⟩; exact ⟨hyQ, hys⟩
    · rintro ⟨hxQ, hxs⟩; exact ⟨⟨x, hxQ⟩, hxs, rfl⟩
  rw [h_img_eq]
  set Ioo_pi : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  set Ioc_pi : Set (Fin d → ℝ) :=
    {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  have hIoo_ae_Ioc : Ioo_pi =ᵐ[volume] Ioc_pi := by
    have h1 := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (f := fun _ ↦ (-1 / 2 : ℝ)) (g := fun _ ↦ (1 / 2 : ℝ))
    have h2 := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (f := fun _ ↦ (-1 / 2 : ℝ)) (g := fun _ ↦ (1 / 2 : ℝ))
    have heq : (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) = Ioc_pi := by
      ext y; simp only [mem_univ_pi, Ioc_pi]; exact forall_congr' fun _ ↦ by norm_num
    simpa only [volume_pi, Ioo_pi, heq] using h1.trans h2.symm
  have hmeas_mod : MeasurableSet {y : Fin d → ℝ | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s} :=
    (Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)) hs
  have hvol_φ : volume S_euc = ENNReal.ofReal (L ^ d) *
      volume {y ∈ Ioo_pi | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s} := by
    set T_set : Set (EuclideanSpace ℝ (Fin d)) :=
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' {y ∈ Ioo_pi | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s}
    have hSeuc_pre : S_euc = (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (-c)) ⁻¹' (L • T_set) := by
      ext x; constructor
      · rintro ⟨hxQ, hxs⟩
        refine ⟨L⁻¹ • (x - c), ⟨fun i _ ↦ ?_, ?_⟩, by simp [smul_inv_smul₀ hL.ne', sub_eq_add_neg]⟩
        · have hi := abs_lt.mp (mem_openEuclideanCube.mp hxQ i)
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Set.mem_Ioo]
          exact ⟨by rw [inv_mul_eq_div, lt_div_iff₀ hL]; linarith,
            by rw [inv_mul_eq_div, div_lt_iff₀ hL]; linarith⟩
        · convert hxs using 2 with i; simp [inv_mul_eq_div]
      · rintro ⟨u, ⟨huIoo, hus⟩, hux⟩
        have hxc : x - c = L • u := by simpa [sub_eq_add_neg] using hux.symm
        have hx_coord : ∀ i : Fin d, x i - c i = L * u i := fun i ↦ by
          simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun v ↦ v i) hxc
        refine ⟨mem_openEuclideanCube.mpr fun i ↦ ?_, ?_⟩
        · rw [hx_coord i, abs_mul, abs_of_pos hL]
          have hi : u i ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := huIoo i (mem_univ i)
          have hu_abs : |u i| < 1 / 2 := abs_lt.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          nlinarith
        · convert hus using 2 with i; rw [hx_coord i, mul_div_cancel_left₀ _ hL.ne']
    rw [hSeuc_pre, measure_preimage_add_right, Measure.addHaar_smul volume L T_set,
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hL.le d)]
    congr 1
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter hmeas_mod).nullMeasurableSet
  rw [hvol_φ]; congr 1
  calc volume {y ∈ Ioo_pi | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s}
      = volume (Ioo_pi ∩ {y : Fin d → ℝ | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s}) := rfl
    _ = volume (Ioc_pi ∩ {y : Fin d → ℝ | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s}) :=
        measure_congr (hIoo_ae_Ioc.inter EventuallyEqSet.rfl)
    _ = volume ({y : Fin d → ℝ | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s} ∩ Ioc_pi) := by
        rw [inter_comm]
    _ = (volume.restrict Ioc_pi) {y : Fin d → ℝ | (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s} :=
        (Measure.restrict_apply hmeas_mod).symm
    _ = ∫⁻ y in Ioc_pi, ({z : Fin d → ℝ | (fun i : Fin d ↦ (z i : UnitAddCircle)) ∈ s}).indicator
          1 y := (lintegral_indicator_one hmeas_mod).symm
    _ = ∫⁻ y in Ioc_pi, s.indicator 1 (fun i : Fin d ↦ (y i : UnitAddCircle)) :=
        lintegral_congr fun y ↦ by
          by_cases hy : (fun i : Fin d ↦ (y i : UnitAddCircle)) ∈ s <;> simp [hy]

private theorem torusToEuclideanCubeSub_comp_ae {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) :
    torusToEuclideanCubeSub c hL ∘ euclideanCubeToTorus c L =ᵐ[
      volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))] id := by
  refine .of_forall fun x ↦ Subtype.ext (by
    ext i
    simp only [Function.comp_apply, id_eq, torusToEuclideanCubeSub, torusToEuclideanCube,
      PiLp.toLp_apply]
    set y : ℝ := (x.1 i - c i) / L
    have hy_abs : |y| < 1 / 2 := by
      have hx := mem_openEuclideanCube.mp x.2 i
      rw [abs_div, abs_of_pos hL, div_lt_iff₀ hL]; linarith
    have hy_Ioc : y ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
      rw [abs_lt] at hy_abs; exact ⟨by linarith [hy_abs.1], by linarith [hy_abs.2]⟩
    have heq_t : (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)
        (euclideanCubeToTorus c L x i)).1 = y :=
      congrArg Subtype.val
        ((AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)).apply_symm_apply ⟨y, hy_Ioc⟩)
    have hcond : |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)
        (euclideanCubeToTorus c L x i)).1| < 1 / 2 := by rwa [heq_t]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, heq_t]
    dsimp [y]; rw [mul_div_cancel₀ _ hL.ne', add_sub_cancel])

private theorem euclideanCubeToTorus_comp_ae {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) :
    euclideanCubeToTorus c L ∘ torusToEuclideanCubeSub c hL =ᵐ[volume] id := by
  have hall : ∀ i : Fin d, ∀ᵐ z : UnitAddTorus (Fin d) ∂volume,
      |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) (z i)).1| < 1 / 2 := fun i ↦ by
    have hmp : MeasurePreserving (fun z : UnitAddTorus (Fin d) ↦ z i) volume volume := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle,
        AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      exact measurePreserving_eval (fun _ : Fin d ↦ AddCircle.haarAddCircle) i
    have h1d : ∀ᵐ w : UnitAddCircle ∂volume,
        |(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) w).1| < 1 / 2 := by
      have hsub : {w : UnitAddCircle |
          ¬|(AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) w).1| < 1 / 2} ⊆
          {((1 / 2 : ℝ) : UnitAddCircle)} := fun w hw ↦ by
        have hmem := (Set.mem_Ioc).mp (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) w).2
        have heq : (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ) w).1 = 1 / 2 := by
          rcases le_abs.mp (not_lt.mp hw) with hw1 | hw2 <;> linarith [hmem.1, hmem.2]
        have h12 : (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)).symm
            ⟨1 / 2, by norm_num⟩ = ((1 / 2 : ℝ) : UnitAddCircle) := rfl
        rw [mem_singleton_iff, ← h12,
          ← (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)).symm_apply_apply w]
        exact congrArg _ (Subtype.ext heq)
      have hsing : (volume : Measure UnitAddCircle) {((1 / 2 : ℝ) : UnitAddCircle)} = 0 := by
        have hmk := AddCircle.measurePreserving_mk (1 : ℝ) (0 : ℝ)
        have hpre : (QuotientAddGroup.mk ⁻¹' {((1 / 2 : ℝ) : UnitAddCircle)}) ∩
            Set.Ioc (0 : ℝ) (0 + 1) = {(1 / 2 : ℝ)} := by
          ext t; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Set.mem_Ioc]
          constructor
          · rintro ⟨heq, ht0, ht1⟩
            obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
              (QuotientAddGroup.eq_iff_sub_mem.mp heq)
            simp only [zsmul_eq_mul, mul_one] at hk
            have hk1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
            have hk2 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
            have hk_lt1 : k < 1 := Int.cast_lt.mp hk1
            have hk_gt : -1 < k := Int.cast_lt.mp hk2
            have hk0 : k = 0 := by omega
            subst hk0; linarith
          · rintro rfl; exact ⟨rfl, by norm_num, by norm_num⟩
        rw [← hmk.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
          Measure.restrict_apply' measurableSet_Ioc, hpre, Real.volume_singleton]
      exact ae_iff.mpr (measure_mono_null hsub hsing)
    exact hmp.quasiMeasurePreserving.ae h1d
  filter_upwards [eventually_all.mpr hall] with z hz
  ext i
  simp only [Function.comp_apply, id_eq, euclideanCubeToTorus, torusToEuclideanCubeSub,
    torusToEuclideanCube, PiLp.toLp_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd (hz i) hnot,
    add_sub_cancel_left, mul_div_cancel_left₀ _ hL.ne']
  exact (AddCircle.equivIoc (1 : ℝ) (-1 / 2 : ℝ)).symm_apply_apply (z i)

private theorem map_torusToEuclideanCubeSub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) :
    Measure.map (torusToEuclideanCubeSub c hL) (volume : Measure (UnitAddTorus (Fin d))) =
      ENNReal.ofReal ((L ^ d)⁻¹) •
        (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) := by
  have hLd_pos : 0 < L ^ d := pow_pos hL d
  have hvol_eq : (volume : Measure (UnitAddTorus (Fin d))) =
      ENNReal.ofReal ((L ^ d)⁻¹) •
        Measure.map (euclideanCubeToTorus c L)
          (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) := by
    rw [map_euclideanCubeToTorus c hL, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hLd_pos.le),
      inv_mul_cancel₀ hLd_pos.ne', ENNReal.ofReal_one, one_smul]
  rw [hvol_eq, Measure.map_smul _ (measurable_torusToEuclideanCubeSub c hL).aemeasurable,
    Measure.map_map (measurable_torusToEuclideanCubeSub c hL) (measurable_euclideanCubeToTorus c L),
    Measure.map_congr (torusToEuclideanCubeSub_comp_ae c hL), Measure.map_id]

/-- **Scaled $L^2$ linear isometric equivalence between the open cube $Q^\circ_{c, L}$ and the unit
torus $(\mathbb{R}/\mathbb{Z})^d$**: sends $f \in L^2((\mathbb{R}/\mathbb{Z})^d)$ to
$x \mapsto L^{-d/2} f(((x - c) / L) \bmod 1)$ in $L^2(Q^\circ_{c, L})$. -/
def euclideanCubeTorusEquiv {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))) :=
  let μsub := volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
  let μtor := (volume : Measure (UnitAddTorus (Fin d)))
  let P : Lp ℂ 2 μtor →L[ℂ] Lp ℂ 2 μsub :=
    Lp.compOfMapLeSmul ℂ (measurable_euclideanCubeToTorus c L) ENNReal.ofReal_ne_top
      (map_euclideanCubeToTorus c hL).le
  let Q : Lp ℂ 2 μsub →L[ℂ] Lp ℂ 2 μtor :=
    Lp.compOfMapLeSmul ℂ (measurable_torusToEuclideanCubeSub c hL) ENNReal.ofReal_ne_top
      (map_torusToEuclideanCubeSub c hL).le
  have hQP : ∀ f : Lp ℂ 2 μtor, Q (P f) = f := fun f ↦ by
    refine Lp.ext ?_
    have hqmpQ := QuasiMeasurePreserving.of_map_le_smul
      (measurable_torusToEuclideanCubeSub c hL) (map_torusToEuclideanCubeSub c hL).le
    have hPf_ae : (P f : openEuclideanCube c L → ℂ) =ᵐ[μsub] f ∘ euclideanCubeToTorus c L :=
      Lp.coeFn_compOfMapLeSmul _ _ _ f
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        (measurable_torusToEuclideanCubeSub c hL) ENNReal.ofReal_ne_top
        (map_torusToEuclideanCubeSub c hL).le (P f),
      hqmpQ.ae_eq_comp hPf_ae,
      euclideanCubeToTorus_comp_ae c hL] with z h1 h2 hid
    have h1' : (Q (P f) : UnitAddTorus (Fin d) → ℂ) z =
        ((P f : openEuclideanCube c L → ℂ) ∘ torusToEuclideanCubeSub c hL) z := h1
    rw [h1', h2]
    exact congrArg (f : UnitAddTorus (Fin d) → ℂ) hid
  have hPQ : ∀ g : Lp ℂ 2 μsub, P (Q g) = g := fun g ↦ by
    refine Lp.ext ?_
    have hqmpP := QuasiMeasurePreserving.of_map_le_smul
      (measurable_euclideanCubeToTorus c L) (map_euclideanCubeToTorus c hL).le
    have hQg_ae : (Q g : UnitAddTorus (Fin d) → ℂ) =ᵐ[μtor] g ∘ torusToEuclideanCubeSub c hL :=
      Lp.coeFn_compOfMapLeSmul _ _ _ g
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        (measurable_euclideanCubeToTorus c L) ENNReal.ofReal_ne_top
        (map_euclideanCubeToTorus c hL).le (Q g),
      hqmpP.ae_eq_comp hQg_ae,
      torusToEuclideanCubeSub_comp_ae c hL] with x h1 h2 hid
    have h1' : (P (Q g) : openEuclideanCube c L → ℂ) x =
        ((Q g : UnitAddTorus (Fin d) → ℂ) ∘ euclideanCubeToTorus c L) x := h1
    rw [h1', h2]
    exact congrArg (g : openEuclideanCube c L → ℂ) hid
  let e_lin : Lp ℂ 2 μtor ≃ₗ[ℂ] Lp ℂ 2 μsub :=
    { toFun := P
      invFun := Q
      map_add' := P.map_add
      map_smul' := P.map_smul
      left_inv := hQP
      right_inv := hPQ }
  let r : ℂ := ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hL _).ne'
  { e_lin.trans (LinearEquiv.smulOfNeZero ℂ _ r hr_ne) with
    norm_map' f := by
      have hae : (P f : openEuclideanCube c L → ℂ) =ᵐ[μsub] f ∘ euclideanCubeToTorus c L :=
        Lp.coeFn_compOfMapLeSmul _ _ _ f
      have haesm : AEStronglyMeasurable (f : UnitAddTorus (Fin d) → ℂ)
          (Measure.map (euclideanCubeToTorus c L) μsub) := by
        rw [map_euclideanCubeToTorus c hL]
        exact (Lp.aestronglyMeasurable f).mono_ac Measure.smul_absolutelyContinuous
      have hc_ne : ENNReal.ofReal (L ^ d) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (pow_pos hL d)).ne'
      have heLp : eLpNorm (P f : openEuclideanCube c L → ℂ) 2 μsub =
          ENNReal.ofReal (L ^ ((d : ℝ) / 2)) * eLpNorm (f : UnitAddTorus (Fin d) → ℂ) 2 μtor := by
        rw [eLpNorm_congr_ae hae,
          ← eLpNorm_map_measure haesm (measurable_euclideanCubeToTorus c L).aemeasurable,
          map_euclideanCubeToTorus c hL, eLpNorm_smul_measure_of_ne_zero hc_ne,
          smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
          ENNReal.ofReal_rpow_of_pos (pow_pos hL d), ← Real.rpow_natCast L d,
          ← Real.rpow_mul hL.le]
        congr 2
      have hnormP : ‖P f‖ = L ^ ((d : ℝ) / 2) * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, heLp, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hL.le _)]
      have happly : (e_lin.trans (LinearEquiv.smulOfNeZero ℂ _ r hr_ne)) f = r • P f := rfl
      rw [happly, norm_smul, show ‖r‖ = L ^ (-(d : ℝ) / 2) from by
        simp [r, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)], hnormP, ← mul_assoc,
        ← Real.rpow_add hL, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul] }

/-- Pointwise a.e. action of `euclideanCubeTorusEquiv`. -/
theorem coeFn_euclideanCubeTorusEquiv {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (euclideanCubeTorusEquiv c hL f : openEuclideanCube c L → ℂ) =ᵐ[
      volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))]
      fun x ↦ ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * f (euclideanCubeToTorus c L x) := by
  have hdef : euclideanCubeTorusEquiv c hL f =
      ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        Lp.compOfMapLeSmul ℂ (measurable_euclideanCubeToTorus c L) ENNReal.ofReal_ne_top
          (map_euclideanCubeToTorus c hL).le f := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_smul (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ))
      (Lp.compOfMapLeSmul ℂ (measurable_euclideanCubeToTorus c L) ENNReal.ofReal_ne_top
        (map_euclideanCubeToTorus c hL).le f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_euclideanCubeToTorus c L) ENNReal.ofReal_ne_top
      (map_euclideanCubeToTorus c hL).le f] with x hsmul hcomp
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hcomp, Function.comp_apply]

/-- Normalized periodic exponential mode on $\mathbb{R}^d$ associated with the cube $Q^\circ_{c, L}$
and integer frequency $k \in \mathbb{Z}^d$:
$$e_{c, L, k}(x) = L^{-d/2} \exp\Bigl(\frac{2\pi i}{L} \sum_{j=1}^d k_j (x_j - c_j)\Bigr).$$ -/
def cubeFourierFun {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I / L * ∑ j : Fin d, (k j : ℂ) * ((x j - c j : ℝ) : ℂ))

theorem cubeFourierFun_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (L : ℝ) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cubeFourierFun c L k x = ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp
        (2 * Real.pi * Complex.I / L * ∑ j : Fin d, (k j : ℂ) * ((x j - c j : ℝ) : ℂ)) := by
  rw [cubeFourierFun]

/-- **Orthonormal periodic Fourier basis of $L^2(Q^\circ_{c, L})$** indexed by $k \in \mathbb{Z}^d$,
transported from `UnitAddTorus.mFourierBasis` via `euclideanCubeTorusEquiv`. -/
def cubeFourierBasis {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    HilbertBasis (Fin d → ℤ) ℂ
      (Lp ℂ 2 (volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d)))) :=
  (UnitAddTorus.mFourierBasis (d := Fin d)).mapₗᵢ <|
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm)).trans
      (euclideanCubeTorusEquiv c hL)

/-- Pointwise a.e. formula for `cubeFourierBasis` on $Q^\circ_{c, L}$. -/
theorem coeFn_cubeFourierBasis {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) :
    (cubeFourierBasis c hL k : openEuclideanCube c L → ℂ) =ᵐ[
      volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))]
      fun x ↦ cubeFourierFun c L k x.1 := by
  set v₀ := TauCeti.castLpₗᵢ (𝕜 := ℂ)
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)).symm
    (UnitAddTorus.mFourierBasis k)
  have hmap : cubeFourierBasis c hL k = euclideanCubeTorusEquiv c hL v₀ := by
    simp [cubeFourierBasis, v₀]
  have hv₀_ae : (v₀ : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] UnitAddTorus.mFourier k := by
    have hcast : ∀ z : UnitAddTorus (Fin d),
        (v₀ : UnitAddTorus (Fin d) → ℂ) z = (UnitAddTorus.mFourierBasis k : _ → ℂ) z :=
      TauCeti.coeFn_castLpₗᵢ _ _
    have hm : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle),
        (UnitAddTorus.mFourierBasis k : _ → ℂ) z = UnitAddTorus.mFourier k z := by
      rw [UnitAddTorus.coe_mFourierBasis]
      exact UnitAddTorus.coeFn_mFourierLp 2 k
    rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] at hm
    exact hm.mono fun z hz ↦ (hcast z).trans hz
  rw [hmap]
  have hqmp := QuasiMeasurePreserving.of_map_le_smul
    (measurable_euclideanCubeToTorus c L) (map_euclideanCubeToTorus c hL).le
  filter_upwards [coeFn_euclideanCubeTorusEquiv c hL v₀, hqmp.ae_eq_comp hv₀_ae] with x hx hmf
  have hmf' : (v₀ : UnitAddTorus (Fin d) → ℂ) (euclideanCubeToTorus c L x) =
      UnitAddTorus.mFourier k (euclideanCubeToTorus c L x) := hmf
  rw [hx, hmf']
  have hchar : UnitAddTorus.mFourier k (euclideanCubeToTorus c L x) =
      Complex.exp (2 * Real.pi * Complex.I / L *
        ∑ j : Fin d, (k j : ℂ) * ((x.1 j - c j : ℝ) : ℂ)) := by
    have hproj : euclideanCubeToTorus c L x =
        fun j : Fin d ↦ (((x.1 j - c j) / L : ℝ) : UnitAddCircle) := rfl
    rw [hproj, TauCeti.UnitAddTorus.mFourier_coe_apply]
    refine congrArg Complex.exp ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_div]
    ring
  rw [hchar, cubeFourierFun]

/-- Extension of `cubeFourierBasis c hL k` by zero to $L^2(\mathbb{R}^d)$, forming an orthonormal
family supported in $Q^\circ_{c, L}$. -/
def cubeFourierLp {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) (k : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.extendByZeroComapₗᵢ ℂ volume (measurableSet_openEuclideanCube c L) (cubeFourierBasis c hL k)

theorem cubeFourierLp_def {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) :
    cubeFourierLp c hL k =
      Lp.extendByZeroComapₗᵢ ℂ volume (measurableSet_openEuclideanCube c L)
        (cubeFourierBasis c hL k) := by
  rw [cubeFourierLp]

/-- Pointwise a.e. formula for `cubeFourierLp` on $\mathbb{R}^d$: equals `cubeFourierFun` on
$Q^\circ_{c, L}$ and $0$ outside. -/
theorem coeFn_cubeFourierLp {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) :
    (cubeFourierLp c hL k : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (openEuclideanCube c L).indicator (cubeFourierFun c L k) := by
  rw [cubeFourierLp]
  have hmeas := measurableSet_openEuclideanCube c L
  have hext := Lp.coeFn_extendByZeroComapₗᵢ (𝕜 := ℂ) hmeas (cubeFourierBasis c hL k)
  have hsub : ∀ᵐ x ∂volume, x ∈ openEuclideanCube c L →
      Function.extend ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
        (⇑(cubeFourierBasis c hL k)) 0 x = cubeFourierFun c L k x := by
    rw [← ae_restrict_iff' hmeas, ae_restrict_iff_subtype hmeas]
    filter_upwards [coeFn_cubeFourierBasis c hL k] with x hx
    rw [Subtype.coe_injective.extend_apply _ _ x, hx]
  filter_upwards [hext, hsub] with x hx1 hx2
  rw [hx1]
  by_cases hxQ : x ∈ openEuclideanCube c L
  · rw [Set.indicator_of_mem hxQ, hx2 hxQ]
  · have hnot : ¬∃ z : openEuclideanCube c L, (z : EuclideanSpace ℝ (Fin d)) = x :=
      fun ⟨z, hz⟩ ↦ hxQ (hz ▸ z.2)
    rw [Set.indicator_of_notMem hxQ, Function.extend_apply' _ _ _ hnot, Pi.zero_apply]

/-- Orthonormality of `cubeFourierLp c hL` in $L^2(\mathbb{R}^d)$. -/
theorem orthonormal_cubeFourierLp {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    Orthonormal ℂ (cubeFourierLp c hL) :=
  (cubeFourierBasis c hL).orthonormal.comp_linearIsometry
    (Lp.extendByZeroComapₗᵢ ℂ volume (measurableSet_openEuclideanCube c L))

/-- `indicatorMulCLM` on $Q^\circ_{c, L}$ fixes every mode `cubeFourierLp c hL k`. -/
@[simp]
theorem indicatorMulCLM_cubeFourierLp {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (k : Fin d → ℤ) :
    Lp.indicatorMulCLM (openEuclideanCube c L) (measurableSet_openEuclideanCube c L)
        (cubeFourierLp c hL k) =
      cubeFourierLp c hL k := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_indicatorMulCLM (measurableSet_openEuclideanCube c L)
      (cubeFourierLp c hL k),
    coeFn_cubeFourierLp c hL k] with x hx1 hx2
  rw [hx1]
  by_cases hxQ : x ∈ openEuclideanCube c L <;> simp [hxQ, hx2]

end OpenEuclideanCube

end MeasureTheory

end
