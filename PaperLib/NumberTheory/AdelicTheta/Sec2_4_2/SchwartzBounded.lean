module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-!
# Bounded Subsets in Finest Locally Convex, Inductive Tensor, and $S$-Local Schwartz Spaces

This module establishes the locally convex boundedness and uniform rapid-decay infrastructure
underlying the adelic theta and $S$-local Schwartz--Bruhat analysis:

1. **Finest locally convex topology**: every von Neumann bounded subset of a real or complex vector
   space endowed with `TauCeti.finestLocallyConvexTopology` is contained in a finite-dimensional
   subspace (`exists_fg_subset_of_isVonNBounded_finestLocallyConvex_real`,
   `exists_fg_subset_of_isVonNBounded_finestLocallyConvex`).
2. **Uniform Schwartz decay**: every von Neumann bounded subset of $\mathcal{S}(E, \mathbb{C})$
   admits uniform polynomial decay bounds, specializing on the mixed space of a number field $K$ to
   uniform product decay over all infinite places
   (`exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz`,
   `exists_uniform_place_decay_of_isVonNBounded_schwartz`).
3. **Inductive tensor product topology and bounded-set factorization**: on
   $E \otimes_{\mathbb{C}} V$ with its canonical final locally convex topology
   `inductiveTensorTopology E V` (for a Hausdorff locally convex space $E$ and a complex vector
   space $V$), every von Neumann bounded subset factors into finite sums over a fixed finite
   family in $V$ with coefficients in a single von Neumann bounded subset of $E$, and hence lies
   in the absolutely convex hull of a bounded pure-tensor set
   (`exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor`,
   `exists_subset_absConvexHull_of_isVonNBounded_inductiveTensor`), while tensor products of
   continuous and linear maps remain continuous (`continuous_tensorProduct_map`).
4. **$S$-local Schwartz--Bruhat space**: for a number field $K$ and a finite set $S$ of finite
   places, every von Neumann bounded subset of `SSchwartz K S` is uniformly supported in a single
   compact subset of $\prod_{v \in S} K_v$ and satisfies uniform rapid decay across all infinite
   places (`exists_isCompact_and_uniform_decay_of_isVonNBounded_sSchwartz`), and `SSchwartz K S`
   contains a nonzero element (`exists_nonzero_sSchwartz`).

## Main declarations

- `NumberField.AdelicTheta.exists_fg_subset_of_isVonNBounded_finestLocallyConvex_real`
- `NumberField.AdelicTheta.exists_fg_subset_of_isVonNBounded_finestLocallyConvex`
- `NumberField.AdelicTheta.exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz`
- `NumberField.AdelicTheta.exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz_real`
- `NumberField.AdelicTheta.exists_uniform_place_decay_of_isVonNBounded_schwartz`
- `NumberField.AdelicTheta.inductiveTensorTopology`
- `NumberField.AdelicTheta.continuous_tensorProduct_map`
- `NumberField.AdelicTheta.exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor`
- `NumberField.AdelicTheta.exists_subset_absConvexHull_of_isVonNBounded_inductiveTensor`
- `NumberField.AdelicTheta.SSchwartz`, `NumberField.AdelicTheta.sSchwartzTopology`,
  `NumberField.AdelicTheta.evalSSchwartz`
- `NumberField.AdelicTheta.exists_isCompact_and_uniform_decay_of_isVonNBounded_sSchwartz`
- `NumberField.AdelicTheta.exists_nonzero_sSchwartz`
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder ContDiff NNReal NumberField Pointwise SchwartzMap TensorProduct WithZero

namespace NumberField.AdelicTheta

/-! ### 1. Bounded subsets in the finest locally convex topology -/

section FinestLocallyConvex

/-- Every von Neumann bounded subset of a real vector space equipped with
`TauCeti.finestLocallyConvexTopology` is contained in a finite-dimensional $\mathbb{R}$-subspace. -/
theorem exists_fg_subset_of_isVonNBounded_finestLocallyConvex_real {E : Type*} [AddCommGroup E]
    [Module ℝ E] {B : Set E}
    (hB : @Bornology.IsVonNBounded ℝ E _ _ _ (TauCeti.finestLocallyConvexTopology E) B) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ B ⊆ (W : Set E) := by
  classical
  by_cases hfin : FiniteDimensional ℝ (Submodule.span ℝ B)
  · exact ⟨Submodule.span ℝ B, hfin, Submodule.subset_span⟩
  exfalso
  have hstep : ∀ (n : ℕ) (f : Fin n → E), ∃ y ∈ B, y ∉ Submodule.span ℝ (Set.range f) := by
    intro n f
    by_contra! hall
    have hle : Submodule.span ℝ B ≤ Submodule.span ℝ (Set.range f) := Submodule.span_le.mpr hall
    have hspan_fin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    exact hfin (Submodule.finiteDimensional_of_le hle)
  let seq : ∀ n : ℕ, Fin n → E :=
    Nat.rec Fin.elim0 fun n f ↦ Fin.snoc f (hstep n f).choose
  let x : ℕ → E := fun n ↦ (hstep n (seq n)).choose
  have hseq_eq : ∀ (n : ℕ) (i : Fin n), seq n i = x i.1 := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      refine Fin.lastCases ?_ fun j ↦ ?_
      · change Fin.snoc (α := fun _ ↦ E) (seq n) (hstep n (seq n)).choose (Fin.last n) = x n
        rw [Fin.snoc_last]
      · change Fin.snoc (α := fun _ ↦ E) (seq n) _ j.castSucc = x j.1
        rw [Fin.snoc_castSucc, ih j]
  have hx_mem : ∀ n : ℕ, x n ∈ B := fun n ↦ (hstep n (seq n)).choose_spec.1
  have hx_notMem : ∀ n : ℕ, x n ∉ Submodule.span ℝ (Set.range fun i : Fin n ↦ x i.1) := by
    intro n
    have hfun : (fun i : Fin n ↦ x i.1) = seq n := funext fun i ↦ (hseq_eq n i).symm
    rw [hfun]
    exact (hstep n (seq n)).choose_spec.2
  have hx_indep : LinearIndependent ℝ x := by
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra! hne
    let t : Finset ℕ := s.filter fun i ↦ g i ≠ 0
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨i, hi, hgi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    let m : ℕ := t.max' ht_ne
    have hm_mem : m ∈ t := Finset.max'_mem t ht_ne
    have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum_t : ∑ i ∈ t, g i • x i = 0 := by
      have : ∑ i ∈ t, g i • x i = ∑ i ∈ s, g i • x i := by
        refine Finset.sum_subset (Finset.filter_subset _ s) fun i his hit ↦ ?_
        have hgi0 : g i = 0 := by
          by_contra hgi
          exact hit (Finset.mem_filter.mpr ⟨his, hgi⟩)
        simp [hgi0]
      rw [this, hsum]
    have hsplit : g m • x m + ∑ i ∈ t.erase m, g i • x i = 0 := by
      rwa [Finset.add_sum_erase t (fun i ↦ g i • x i) hm_mem]
    have hxm_eq : x m = ∑ i ∈ t.erase m, (-(g m)⁻¹ * g i) • x i := by
      have h1 : g m • x m = - ∑ i ∈ t.erase m, g i • x i := eq_neg_of_add_eq_zero_left hsplit
      calc x m = (g m)⁻¹ • (g m • x m) := by rw [inv_smul_smul₀ hgm]
        _ = (g m)⁻¹ • (- ∑ i ∈ t.erase m, g i • x i) := by rw [h1]
        _ = ∑ i ∈ t.erase m, (-(g m)⁻¹ * g i) • x i := by
            rw [smul_neg, ← neg_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul]
    apply hx_notMem m
    rw [hxm_eq]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hi_t : i ∈ t := Finset.mem_of_mem_erase hi
    have hi_lt : i < m := lt_of_le_of_ne (Finset.le_max' t i hi_t) (Finset.ne_of_mem_erase hi)
    exact ⟨⟨i, hi_lt⟩, rfl⟩
  let bW := Module.Basis.span hx_indep
  let φ₀ : Submodule.span ℝ (Set.range x) →ₗ[ℝ] ℝ := bW.constr ℝ fun n ↦ (n : ℝ) + 1
  obtain ⟨φ, hφ⟩ := φ₀.exists_extend
  have hφ_x : ∀ n : ℕ, φ (x n) = (n : ℝ) + 1 := fun n ↦ by
    have h1 : φ ((Submodule.span ℝ (Set.range x)).subtype (bW n)) = φ₀ (bW n) :=
      LinearMap.congr_fun hφ (bW n)
    rw [show φ₀ (bW n) = (n : ℝ) + 1 from bW.constr_basis ℝ _ n] at h1
    simpa [bW, Module.Basis.span_apply] using h1
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  let φCLM : E →L[ℝ] ℝ := ⟨φ, TauCeti.FinestLocallyConvexTopology.continuous φ⟩
  have himg : Bornology.IsVonNBounded ℝ (φCLM '' B) := hB.image φCLM
  obtain ⟨r, hr_pos, hr⟩ := (himg (Metric.ball_mem_nhds (0 : ℝ) one_pos)).exists_pos
  let c : ℝ := max r 1
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hrc : r ≤ ‖c‖ := by
    rw [Real.norm_of_nonneg hc_pos.le]
    exact le_max_left r 1
  obtain ⟨n, hn⟩ := exists_nat_ge c
  have hmem : φCLM (x n) ∈ c • Metric.ball (0 : ℝ) 1 :=
    hr c hrc (Set.mem_image_of_mem φCLM (hx_mem n))
  rcases Set.mem_smul_set.mp hmem with ⟨u, hu, hcu⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hval : c * u = (n : ℝ) + 1 := by
    simpa [φCLM, smul_eq_mul, hφ_x n] using hcu
  have hbound : (n : ℝ) + 1 < c := by
    calc (n : ℝ) + 1 = ‖(n : ℝ) + 1‖ := (Real.norm_of_nonneg (by positivity)).symm
      _ = ‖c * u‖ := by rw [hval]
      _ = c * ‖u‖ := by rw [norm_mul, Real.norm_of_nonneg hc_pos.le]
      _ < c * 1 := mul_lt_mul_of_pos_left hu hc_pos
      _ = c := mul_one c
  linarith

/-- Every von Neumann bounded subset of a complex vector space equipped with
`TauCeti.finestLocallyConvexTopology` is contained in a finite-dimensional $\mathbb{C}$-subspace. -/
theorem exists_fg_subset_of_isVonNBounded_finestLocallyConvex {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] {B : Set E}
    (hB : @Bornology.IsVonNBounded ℂ E _ _ _ (TauCeti.finestLocallyConvexTopology E) B) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ B ⊆ (W : Set E) := by
  classical
  have hB_real : @Bornology.IsVonNBounded ℝ E _ _ _ (TauCeti.finestLocallyConvexTopology E) B :=
    @Bornology.IsVonNBounded.restrict_scalars ℝ ℂ E _ _ _ _
      (TauCeti.finestLocallyConvexTopology E) _ _ _ B hB
  obtain ⟨W₀, hW₀_fin, hBW₀⟩ := exists_fg_subset_of_isVonNBounded_finestLocallyConvex_real hB_real
  have _ : FiniteDimensional ℝ W₀ := hW₀_fin
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := W₀)
  let t : Finset E := s.image Subtype.val
  refine ⟨Submodule.span ℂ (t : Set E), FiniteDimensional.span_of_finite ℂ t.finite_toSet, ?_⟩
  intro x hx
  have hx_top : (⟨x, hBW₀ hx⟩ : W₀) ∈ (⊤ : Submodule ℝ W₀) := Submodule.mem_top
  rw [← hs] at hx_top
  have hx_span : x ∈ Submodule.span ℝ (t : Set E) := by
    have hmap := Submodule.apply_mem_span_image_of_mem_span W₀.subtype hx_top
    simpa [t] using hmap
  have hle : Submodule.span ℝ (t : Set E) ≤ (Submodule.span ℂ (t : Set E)).restrictScalars ℝ :=
    Submodule.span_le.mpr fun y hy ↦ Submodule.subset_span hy
  exact hle hx_span

end FinestLocallyConvex

/-! ### 2. Uniform decay on von Neumann bounded subsets of Schwartz spaces -/

section SchwartzUniformDecay

/-- Every von Neumann bounded subset $B \subseteq \mathcal{S}(E, \mathbb{C})$ over $\mathbb{C}$
satisfies a uniform polynomial decay bound $(1 + \|x\|)^k \|f(x)\| \le C$ for every
$k \in \mathbb{N}$. -/
theorem exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set 𝓢(E, ℂ)} (hB : Bornology.IsVonNBounded ℂ B) (k : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ x : E, (1 + ‖x‖) ^ k * ‖f x‖ ≤ C := by
  obtain ⟨r, hr_pos, hr⟩ :=
    (schwartz_withSeminorms ℂ E ℂ).isVonNBounded_iff_finset_seminorm_bounded.mp hB
      (Finset.Iic (k, 0))
  refine ⟨(2 : ℝ) ^ k * r, by positivity, fun f hf x ↦ ?_⟩
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h1
  have hsup : ((Finset.Iic (k, 0)).sup fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ r :=
    (hr f hf).le
  exact h1.trans (mul_le_mul_of_nonneg_left hsup (by positivity))

/-- Real-scalar variant of `exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz`. -/
theorem exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set 𝓢(E, ℂ)} (hB : Bornology.IsVonNBounded ℝ B)
    (k : ℕ) : ∃ C > 0, ∀ f ∈ B, ∀ x : E, (1 + ‖x‖) ^ k * ‖f x‖ ≤ C :=
  exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz
    (Bornology.isVonNBounded_rclike_iff_real.mpr hB) k

section MixedSpaceDecay

attribute [local instance 10] Classical.propDecidable

/-- Every von Neumann bounded subset $B \subseteq \mathcal{S}(\mathrm{mixedSpace}\, K, \mathbb{C})$
satisfies uniform product decay across all infinite places of $K$: for every $m \in \mathbb{N}$
there exists $C > 0$ such that
$\|f(x)\| \le C \prod_{w \mid \infty} (1 + \|x\|_w)^{-m}$ for all $f \in B$ and all $x$. -/
theorem exists_uniform_place_decay_of_isVonNBounded_schwartz {K : Type*} [Field K] [NumberField K]
    {B : Set 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ)} (hB : Bornology.IsVonNBounded ℂ B)
    (m : ℕ) :
    ∃ C > 0, ∀ f ∈ B, ∀ x : NumberField.mixedEmbedding.mixedSpace K,
      ‖f x‖ ≤ C * ∏ w : NumberField.InfinitePlace K,
        (1 + NumberField.mixedEmbedding.normAtPlace w x) ^ (-(m : ℤ)) := by
  let d : ℕ := Fintype.card (NumberField.InfinitePlace K)
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_uniform_pow_mul_norm_le_of_isVonNBounded_schwartz hB (m * d)
  refine ⟨C, hC_pos, fun f hf x ↦ ?_⟩
  let P : ℝ := ∏ w : NumberField.InfinitePlace K,
    (1 + NumberField.mixedEmbedding.normAtPlace w x) ^ m
  have hP_pos : 0 < P := Finset.prod_pos fun w _ ↦ by
    have hnn : 0 ≤ NumberField.mixedEmbedding.normAtPlace w x :=
      NumberField.mixedEmbedding.normAtPlace_nonneg w x
    positivity
  have hP_inv : (∏ w : NumberField.InfinitePlace K,
      (1 + NumberField.mixedEmbedding.normAtPlace w x) ^ (-(m : ℤ))) = P⁻¹ := by
    simp_rw [zpow_neg, zpow_natCast, Finset.prod_inv_distrib, P]
  have hP_le : P ≤ (1 + ‖x‖) ^ (m * d) := by
    calc P = ∏ w : NumberField.InfinitePlace K,
          (1 + NumberField.mixedEmbedding.normAtPlace w x) ^ m := rfl
      _ ≤ ∏ _w : NumberField.InfinitePlace K, (1 + ‖x‖) ^ m := by
          refine Finset.prod_le_prod₀ (fun w _ ↦ ?_) (fun w _ ↦ ?_)
          · have hnn := NumberField.mixedEmbedding.normAtPlace_nonneg w x
            positivity
          · have hle : NumberField.mixedEmbedding.normAtPlace w x ≤ ‖x‖ := by
              rw [NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace x]
              exact Finset.le_sup' (fun w ↦ NumberField.mixedEmbedding.normAtPlace w x)
                (Finset.mem_univ w)
            have hnn := NumberField.mixedEmbedding.normAtPlace_nonneg w x
            gcongr
      _ = ((1 + ‖x‖) ^ m) ^ d := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = (1 + ‖x‖) ^ (m * d) := by rw [← pow_mul]
  rw [hP_inv, ← div_eq_mul_inv, le_div_iff₀ hP_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_right hP_le (norm_nonneg _)).trans (hC f hf x)

end MixedSpaceDecay

end SchwartzUniformDecay

/-! ### 3. Inductive tensor product topology and bounded-set factorization -/

section InductiveTensor

section InductiveTensorDef

variable (E V : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [AddCommGroup V] [Module ℂ V]

/-- The canonical inductive (final locally convex) tensor topology on $E \otimes_{\mathbb{C}} V$,
defined as the finest locally convex vector topology making every slice map
$x \mapsto x \otimes_{\mathbb{C}} v$ ($v \in V$) continuous. -/
@[instance_reducible]
noncomputable def inductiveTensorTopology : TopologicalSpace (E ⊗[ℂ] V) :=
  TauCeti.finalLocallyConvexTopology
    (fun v : V ↦ ((TensorProduct.mk ℂ E V).flip v).restrictScalars ℝ)

/-- Definitional unfolding of `inductiveTensorTopology`. -/
theorem inductiveTensorTopology_def :
    inductiveTensorTopology E V =
      TauCeti.finalLocallyConvexTopology
        (fun v : V ↦ ((TensorProduct.mk ℂ E V).flip v).restrictScalars ℝ) := rfl

/-- `E ⊗[ℂ] V` with `inductiveTensorTopology E V` is a topological additive group. -/
theorem inductiveTensorTopology_isTopologicalAddGroup :
    @IsTopologicalAddGroup (E ⊗[ℂ] V) (inductiveTensorTopology E V) _ := by
  unfold inductiveTensorTopology
  infer_instance

/-- Scalar multiplication by $\mathbb{R}$ is continuous for `inductiveTensorTopology E V`. -/
theorem inductiveTensorTopology_continuousSMul_real :
    @ContinuousSMul ℝ (E ⊗[ℂ] V) _ _ (inductiveTensorTopology E V) := by
  unfold inductiveTensorTopology
  infer_instance

/-- `inductiveTensorTopology E V` is locally convex over $\mathbb{R}$. -/
theorem inductiveTensorTopology_locallyConvexSpace_real :
    @LocallyConvexSpace ℝ (E ⊗[ℂ] V) _ _ _ _ (inductiveTensorTopology E V) := by
  unfold inductiveTensorTopology
  infer_instance

/-- `inductiveTensorTopology E V` is locally convex over $\mathbb{C}$. -/
theorem inductiveTensorTopology_locallyConvexSpace :
    @LocallyConvexSpace ℂ (E ⊗[ℂ] V) _ _ _ _ (inductiveTensorTopology E V) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace
    (fun v : V ↦ (TensorProduct.mk ℂ E V).flip v)

/-- Scalar multiplication by $\mathbb{C}$ is jointly continuous for `inductiveTensorTopology E V`
whenever `ContinuousSMul ℂ E` holds. -/
theorem inductiveTensorTopology_continuousSMul [ContinuousSMul ℂ E] :
    @ContinuousSMul ℂ (E ⊗[ℂ] V) _ _ (inductiveTensorTopology E V) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (fun v : V ↦ (TensorProduct.mk ℂ E V).flip v)

/-- Every slice map $x \mapsto x \otimes_{\mathbb{C}} v$ is continuous into
`inductiveTensorTopology E V`. -/
theorem inductiveTensorTopology_continuous_tmul_left (v : V) :
    @Continuous E (E ⊗[ℂ] V) inferInstance (inductiveTensorTopology E V) (fun x ↦ x ⊗ₜ[ℂ] v) :=
  TauCeti.FinalLocallyConvexTopology.continuous
    (fun w : V ↦ ((TensorProduct.mk ℂ E V).flip w).restrictScalars ℝ) v

/-- Universal continuity criterion for $\mathbb{C}$-linear maps out of `inductiveTensorTopology E V`
into a locally convex space $G$. -/
theorem inductiveTensorTopology_continuous_iff {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (g : E ⊗[ℂ] V →ₗ[ℂ] G) :
    @Continuous (E ⊗[ℂ] V) G (inductiveTensorTopology E V) inferInstance g ↔
      ∀ v : V, Continuous (fun x : E ↦ g (x ⊗ₜ[ℂ] v)) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun w : V ↦ ((TensorProduct.mk ℂ E V).flip w).restrictScalars ℝ) g

/-- Universal continuity criterion for $\mathbb{C}$-seminorms on `inductiveTensorTopology E V`. -/
theorem inductiveTensorTopology_continuous_seminorm_iff [IsTopologicalAddGroup E]
    (q : Seminorm ℂ (E ⊗[ℂ] V)) :
    @Continuous (E ⊗[ℂ] V) ℝ (inductiveTensorTopology E V) inferInstance q ↔
      ∀ v : V, Continuous (q.comp ((TensorProduct.mk ℂ E V).flip v)) :=
  TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
    (fun w : V ↦ (TensorProduct.mk ℂ E V).flip w) q

end InductiveTensorDef

/-- Functorial continuity of `TensorProduct.map` for `inductiveTensorTopology`: for any continuous
$\mathbb{C}$-linear map $T_E \colon E \to E'$ and any $\mathbb{C}$-linear map $T_V \colon V \to V'$,
$T_E \otimes T_V$ is continuous from `inductiveTensorTopology E V` to
`inductiveTensorTopology E' V'`. -/
theorem continuous_tensorProduct_map {E E' V V' : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
    [AddCommGroup E'] [Module ℂ E'] [Module ℝ E'] [IsScalarTower ℝ ℂ E'] [TopologicalSpace E']
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (T_E : E →L[ℂ] E') (T_V : V →ₗ[ℂ] V') :
    @Continuous (E ⊗[ℂ] V) (E' ⊗[ℂ] V') (inductiveTensorTopology E V)
      (inductiveTensorTopology E' V') (TensorProduct.map T_E.toLinearMap T_V) := by
  let _ : TopologicalSpace (E' ⊗[ℂ] V') := inductiveTensorTopology E' V'
  have _ : IsTopologicalAddGroup (E' ⊗[ℂ] V') := inductiveTensorTopology_isTopologicalAddGroup E' V'
  have _ : ContinuousSMul ℝ (E' ⊗[ℂ] V') := inductiveTensorTopology_continuousSMul_real E' V'
  have _ : LocallyConvexSpace ℝ (E' ⊗[ℂ] V') :=
    inductiveTensorTopology_locallyConvexSpace_real E' V'
  rw [inductiveTensorTopology_continuous_iff E V]
  intro v
  have hcomp : (fun x : E ↦ TensorProduct.map T_E.toLinearMap T_V (x ⊗ₜ[ℂ] v)) =
      (fun y : E' ↦ y ⊗ₜ[ℂ] (T_V v)) ∘ T_E := by
    ext x
    simp
  rw [hcomp]
  exact (inductiveTensorTopology_continuous_tmul_left E' V' (T_V v)).comp T_E.continuous

/-- **Bounded-Set Factorization Theorem for `inductiveTensorTopology`**: if $E$ is a Hausdorff
locally convex space over $\mathbb{C}$ and $B \subseteq E \otimes_{\mathbb{C}} V$ is von Neumann
bounded for `inductiveTensorTopology E V`, then there exist $n \in \mathbb{N}$, vectors
$v_0, \dots, v_{n-1} \in V$, and a von Neumann bounded subset $B_E \subseteq E$ such that every
$z \in B$ decomposes as $z = \sum_{i < n} f_i \otimes_{\mathbb{C}} v_i$ with $f_i \in B_E$. -/
theorem exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor {E V : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [AddCommGroup V] [Module ℂ V] {B : Set (E ⊗[ℂ] V)}
    (hB : @Bornology.IsVonNBounded ℂ (E ⊗[ℂ] V) _ _ _ (inductiveTensorTopology E V) B) :
    ∃ (n : ℕ) (v : Fin n → V) (B_E : Set E),
      Bornology.IsVonNBounded ℂ B_E ∧
      ∀ z ∈ B, ∃ f : Fin n → E, (∀ i, f i ∈ B_E) ∧ z = ∑ i : Fin n, (f i) ⊗ₜ[ℂ] (v i) := by
  classical
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have _ : LocallyConvexSpace ℂ E := LocallyConvexSpace.of_real
  have _ : PolynormableSpace ℂ E := LocallyConvexSpace.toPolynormableSpace
  let ι := Module.Basis.ofVectorSpaceIndex ℂ V
  let b : Module.Basis ι ℂ V := Module.Basis.ofVectorSpace ℂ V
  let coord (i : ι) : E ⊗[ℂ] V →ₗ[ℂ] E :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun (x : E) (v : V) ↦ (b.repr v i) • x)
      (fun x₁ x₂ v ↦ smul_add _ x₁ x₂)
      (fun c x v ↦ smul_comm _ c x)
      (fun x v₁ v₂ ↦ by rw [map_add, Finsupp.add_apply, add_smul])
      (fun c x v ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul]))
  have hcoord_tmul : ∀ (i : ι) (x : E) (v : V), coord i (x ⊗ₜ[ℂ] v) = (b.repr v i) • x :=
    fun _ _ _ ↦ rfl
  have hcoord_cont : ∀ i : ι,
      @Continuous (E ⊗[ℂ] V) E (inductiveTensorTopology E V) inferInstance (coord i) := fun i ↦ by
    rw [inductiveTensorTopology_continuous_iff E V]
    intro v
    simpa [hcoord_tmul] using continuous_const_smul (b.repr v i)
  have hdecomp_fin : ∀ z : E ⊗[ℂ] V,
      ∃ s : Finset ι, (∀ i ∉ s, coord i z = 0) ∧ z = ∑ i ∈ s, (coord i z) ⊗ₜ[ℂ] (b i) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x v =>
      refine ⟨(b.repr v).support, fun i hi ↦ ?_, ?_⟩
      · rw [hcoord_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
      · have hv_eq : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (b.linearCombination_repr v).symm
        calc x ⊗ₜ[ℂ] v = x ⊗ₜ[ℂ] (∑ i ∈ (b.repr v).support, (b.repr v i) • b i) := by
              rw [← hv_eq]
          _ = ∑ i ∈ (b.repr v).support, x ⊗ₜ[ℂ] ((b.repr v i) • b i) :=
              TensorProduct.tmul_sum x (b.repr v).support (fun i ↦ (b.repr v i) • b i)
          _ = ∑ i ∈ (b.repr v).support, ((b.repr v i) • x) ⊗ₜ[ℂ] (b i) := by
              refine Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul _ x (b i)).symm
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁_zero, hz₁⟩
      rcases ih₂ with ⟨s₂, hs₂_zero, hz₂⟩
      refine ⟨s₁ ∪ s₂, fun i hi ↦ ?_, ?_⟩
      · rw [Finset.mem_union, not_or] at hi
        rw [map_add, hs₁_zero i hi.1, hs₂_zero i hi.2, add_zero]
      · have h1 : ∑ i ∈ s₁ ∪ s₂, (coord i z₁) ⊗ₜ[ℂ] (b i) = z₁ := by
          rw [← Finset.sum_subset Finset.subset_union_left, ← hz₁]
          intro i _ hi1
          rw [hs₁_zero i hi1, TensorProduct.zero_tmul]
        have h2 : ∑ i ∈ s₁ ∪ s₂, (coord i z₂) ⊗ₜ[ℂ] (b i) = z₂ := by
          rw [← Finset.sum_subset Finset.subset_union_right, ← hz₂]
          intro i _ hi2
          rw [hs₂_zero i hi2, TensorProduct.zero_tmul]
        calc z₁ + z₂ = (∑ i ∈ s₁ ∪ s₂, (coord i z₁) ⊗ₜ[ℂ] (b i)) +
              (∑ i ∈ s₁ ∪ s₂, (coord i z₂) ⊗ₜ[ℂ] (b i)) := by rw [h1, h2]
          _ = ∑ i ∈ s₁ ∪ s₂, (coord i (z₁ + z₂)) ⊗ₜ[ℂ] (b i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_add, TensorProduct.add_tmul]
  have hfin_supp : ∀ z : E ⊗[ℂ] V, {i : ι | coord i z ≠ 0}.Finite := fun z ↦ by
    obtain ⟨s, hs, _⟩ := hdecomp_fin z
    exact s.finite_toSet.subset fun i hi ↦ by_contra fun his ↦ hi (hs i his)
  let S_B : Set ι := {i : ι | ∃ z ∈ B, coord i z ≠ 0}
  have hSB_fin : S_B.Finite := by
    by_contra hSB_inf
    have hinf : S_B.Infinite := hSB_inf
    let emb : ℕ ↪ S_B := Set.Infinite.natEmbedding S_B hinf
    let idx : ℕ → ι := fun n ↦ (emb n).1
    have hidx_inj : Injective idx := Subtype.val_injective.comp emb.injective
    have hex_z : ∀ n : ℕ, ∃ z ∈ B, coord (idx n) z ≠ 0 := fun n ↦ (emb n).2
    choose z hzB hz_ne using hex_z
    have hex_q : ∀ n : ℕ, ∃ q : Seminorm ℂ E, Continuous q ∧ q (coord (idx n) (z n)) ≠ 0 := by
      intro n
      obtain ⟨⟨q, hq_cont⟩, hq_ne⟩ :=
        (PolynormableSpace.withSeminorms ℂ E).separating_of_T1 (coord (idx n) (z n)) (hz_ne n)
      exact ⟨q, hq_cont, hq_ne⟩
    choose q hq_cont hq_ne using hex_q
    let p : ℕ → Seminorm ℂ E := fun n ↦
      (((n : ℝ) + 1) / q n (coord (idx n) (z n))).toNNReal • q n
    have hp_cont : ∀ n : ℕ, Continuous (p n) := fun n ↦ by
      change Continuous fun x : E ↦
        ((((n : ℝ) + 1) / q n (coord (idx n) (z n))).toNNReal : ℝ) * q n x
      exact continuous_const.mul (hq_cont n)
    have hp_val : ∀ n : ℕ, p n (coord (idx n) (z n)) = (n : ℝ) + 1 := fun n ↦ by
      have hpos : 0 < q n (coord (idx n) (z n)) :=
        lt_of_le_of_ne (apply_nonneg (q n) _) (hq_ne n).symm
      change ((((n : ℝ) + 1) / q n (coord (idx n) (z n))).toNNReal : ℝ) *
        q n (coord (idx n) (z n)) = (n : ℝ) + 1
      rw [Real.coe_toNNReal _ (by positivity), div_mul_cancel₀ _ hpos.ne']
    have hsumm : ∀ w : E ⊗[ℂ] V, Summable fun n : ℕ ↦ p n (coord (idx n) w) := fun w ↦ by
      have hfin_pre : (idx ⁻¹' {i : ι | coord i w ≠ 0}).Finite :=
        (hfin_supp w).preimage hidx_inj.injOn
      refine summable_of_ne_finset_zero (s := hfin_pre.toFinset) fun n hn ↦ ?_
      have hnot : coord (idx n) w = 0 := by
        by_contra hne
        exact hn (hfin_pre.mem_toFinset.mpr hne)
      rw [hnot, map_zero]
    let Qfun : E ⊗[ℂ] V → ℝ := fun w ↦ ∑' n : ℕ, p n (coord (idx n) w)
    have hQ0 : Qfun 0 = 0 := by
      simp [Qfun]
    have hQadd : ∀ w₁ w₂ : E ⊗[ℂ] V, Qfun (w₁ + w₂) ≤ Qfun w₁ + Qfun w₂ := fun w₁ w₂ ↦ by
      dsimp only [Qfun]
      rw [← (hsumm w₁).tsum_add (hsumm w₂)]
      exact (hsumm (w₁ + w₂)).tsum_le_tsum
        (fun n ↦ by rw [map_add]; exact map_add_le_add (p n) _ _)
        ((hsumm w₁).add (hsumm w₂))
    have hQsmul : ∀ (a : ℂ) (w : E ⊗[ℂ] V), Qfun (a • w) ≤ ‖a‖ * Qfun w := fun a w ↦ by
      dsimp only [Qfun]
      rw [← tsum_mul_left]
      exact le_of_eq (tsum_congr fun n ↦ by rw [map_smul, map_smul_eq_mul])
    let Q : Seminorm ℂ (E ⊗[ℂ] V) := Seminorm.ofSMulLE Qfun hQ0 hQadd hQsmul
    have hQ_cont : @Continuous (E ⊗[ℂ] V) ℝ (inductiveTensorTopology E V) inferInstance Q := by
      rw [inductiveTensorTopology_continuous_seminorm_iff E V Q]
      intro v
      let T : Set ℕ := idx ⁻¹' ((b.repr v).support : Set ι)
      have hT_fin : T.Finite := (b.repr v).support.finite_toSet.preimage hidx_inj.injOn
      let Fv : Finset ℕ := hT_fin.toFinset
      have hQ_eq : (Q.comp ((TensorProduct.mk ℂ E V).flip v) : E → ℝ) =
          fun x ↦ ∑ n ∈ Fv, ‖b.repr v (idx n)‖ * p n x := by
        ext x
        change ∑' n : ℕ, p n (coord (idx n) (x ⊗ₜ[ℂ] v)) =
          ∑ n ∈ Fv, ‖b.repr v (idx n)‖ * p n x
        rw [tsum_eq_sum (s := Fv)]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hcoord_tmul, map_smul_eq_mul]
        · intro n hn
          have hnot : idx n ∉ (b.repr v).support := by
            simpa [Fv, T] using hn
          rw [hcoord_tmul, Finsupp.notMem_support_iff.mp hnot, zero_smul, map_zero]
      rw [hQ_eq]
      exact continuous_finsetSum Fv fun n _ ↦ continuous_const.mul (hp_cont n)
    let _ : TopologicalSpace (E ⊗[ℂ] V) := inductiveTensorTopology E V
    have hQ_ball : Q.ball 0 1 ∈ 𝓝 (0 : E ⊗[ℂ] V) := Seminorm.ball_mem_nhds hQ_cont one_pos
    obtain ⟨r, hr_pos, hr⟩ := (hB hQ_ball).exists_pos
    let c : ℝ := max r 1
    have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_right r 1)
    have hrc : r ≤ ‖(c : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact le_max_left r 1
    obtain ⟨n, hn⟩ := exists_nat_ge c
    have hmem : z n ∈ (c : ℂ) • Q.ball 0 1 := hr (c : ℂ) hrc (hzB n)
    rcases Set.mem_smul_set.mp hmem with ⟨u, hu, hcu⟩
    rw [Seminorm.mem_ball_zero] at hu
    have hQ_le : Q (z n) ≤ c := by
      rw [← hcu, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left hu.le hc_pos.le).trans_eq (mul_one c)
    have hQ_ge : (n : ℝ) + 1 ≤ Q (z n) := by
      rw [← hp_val n]
      exact (hsumm (z n)).le_tsum n fun k _ ↦ apply_nonneg (p k) _
    linarith
  let F : Finset ι := hSB_fin.toFinset
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let v : Fin F.card → V := fun k ↦ b (eF k).1
  let B_E : Set E := ⋃ i ∈ F, coord i '' B
  refine ⟨F.card, v, B_E, ?_, ?_⟩
  · let _ : TopologicalSpace (E ⊗[ℂ] V) := inductiveTensorTopology E V
    refine (Bornology.isVonNBounded_biUnion F.finite_toSet).mpr fun i _ ↦ ?_
    let ciCLM : E ⊗[ℂ] V →L[ℂ] E := ⟨coord i, hcoord_cont i⟩
    exact hB.image ciCLM
  · intro z hz
    refine ⟨fun k ↦ coord (eF k).1 z, fun k ↦ ?_, ?_⟩
    · exact Set.mem_biUnion (eF k).2 (Set.mem_image_of_mem (coord (eF k).1) hz)
    · obtain ⟨s, hs_zero, hz_sum⟩ := hdecomp_fin z
      have hF_zero : ∀ i ∉ F, coord i z = 0 := fun i hi ↦ by
        by_contra hne
        exact hi (hSB_fin.mem_toFinset.mpr ⟨z, hz, hne⟩)
      have hzF : z = ∑ i ∈ F, (coord i z) ⊗ₜ[ℂ] (b i) := by
        have h1 : ∑ i ∈ s ∪ F, (coord i z) ⊗ₜ[ℂ] (b i) = z := by
          rw [← Finset.sum_subset Finset.subset_union_left, ← hz_sum]
          intro i _ his
          rw [hs_zero i his, TensorProduct.zero_tmul]
        have h2 : ∑ i ∈ s ∪ F, (coord i z) ⊗ₜ[ℂ] (b i) = ∑ i ∈ F, (coord i z) ⊗ₜ[ℂ] (b i) := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          intro i _ hiF
          rw [hF_zero i hiF, TensorProduct.zero_tmul]
        exact h1.symm.trans h2
      conv_lhs => rw [hzF]
      rw [← Finset.sum_coe_sort F (fun i ↦ (coord i z) ⊗ₜ[ℂ] (b i))]
      exact (Equiv.sum_comp eF fun x : F ↦ (coord x.1 z) ⊗ₜ[ℂ] (b x.1)).symm

/-- Corollary of `exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor`: every von Neumann
bounded subset $B \subseteq E \otimes_{\mathbb{C}} V$ for `inductiveTensorTopology E V` is
contained in the absolutely convex hull of $B_E' \otimes_{\mathbb{C}} \mathrm{range}(v)$ for some
finite family $v : \mathrm{Fin}\, n \to V$ and a von Neumann bounded subset $B_E' \subseteq E$. -/
theorem exists_subset_absConvexHull_of_isVonNBounded_inductiveTensor {E V : Type*}
    [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [AddCommGroup V] [Module ℂ V] {B : Set (E ⊗[ℂ] V)}
    (hB : @Bornology.IsVonNBounded ℂ (E ⊗[ℂ] V) _ _ _ (inductiveTensorTopology E V) B) :
    ∃ (n : ℕ) (v : Fin n → V) (B_E' : Set E),
      Bornology.IsVonNBounded ℂ B_E' ∧
      B ⊆ absConvexHull ℂ (Set.image2 (· ⊗ₜ[ℂ] ·) B_E' (Set.range v)) := by
  obtain ⟨n, v, B_E, hBE, hdecomp⟩ :=
    exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor hB
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, fun _ ↦ 0, {0}, Bornology.isVonNBounded_singleton 0, fun z hz ↦ ?_⟩
    obtain ⟨f, _, rfl⟩ := hdecomp z hz
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine subset_absConvexHull ?_
    exact ⟨0, Set.mem_singleton 0, 0, ⟨0, rfl⟩, by simp⟩
  · let B_E' : Set E := (n : ℂ) • B_E
    have hBE' : Bornology.IsVonNBounded ℂ B_E' := by
      have himg : B_E' = ((n : ℂ) • ContinuousLinearMap.id ℂ E) '' B_E := by
        ext x
        simp [B_E', Set.mem_smul_set]
      rw [himg]
      exact hBE.image ((n : ℂ) • ContinuousLinearMap.id ℂ E)
    refine ⟨n, v, B_E', hBE', fun z hz ↦ ?_⟩
    obtain ⟨f, hf, rfl⟩ := hdecomp z hz
    have hconv : Convex ℝ (absConvexHull ℂ (Set.image2 (· ⊗ₜ[ℂ] ·) B_E' (Set.range v))) :=
      (convex_absConvexHull (𝕜 := ℂ)).lift ℝ
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsum_eq : ∑ i : Fin n, (f i) ⊗ₜ[ℂ] (v i) =
        ∑ i : Fin n, ((n : ℝ)⁻¹ : ℝ) • (((n : ℂ) • f i) ⊗ₜ[ℂ] (v i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul']
      congr 1
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      have hmul : (RCLike.ofReal (K := ℂ) (n : ℝ)⁻¹) * (n : ℂ) = 1 := by
        rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')]
      rw [hmul, one_smul]
    rw [hsum_eq]
    refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ (fun i _ ↦ ?_)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_ne]
    · refine subset_absConvexHull ?_
      exact ⟨(n : ℂ) • f i, Set.smul_mem_smul_set (hf i), v i, Set.mem_range_self i, rfl⟩

end InductiveTensor

/-! ### 4. The $S$-local Schwartz--Bruhat space `SSchwartz K S` -/

section SSchwartzSpace

attribute [local instance 10] Classical.propDecidable

/-- The $S$-local Schwartz--Bruhat space of a number field $K$ for a finite set $S$ of finite
places, defined as the algebraic tensor product
$\mathcal{S}(\mathrm{mixedSpace}\, K, \mathbb{C}) \otimes_{\mathbb{C}}
C_c^\infty(\prod_{v \in S} K_v)$. -/
abbrev SSchwartz (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :=
  𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ) ⊗[ℂ]
    TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K)

/-- The canonical inductive tensor product topology on `SSchwartz K S`. -/
@[instance_reducible]
noncomputable def sSchwartzTopology (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    TopologicalSpace (SSchwartz K S) :=
  inductiveTensorTopology 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ)
    (TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K))

/-- Definitional unfolding of `sSchwartzTopology`. -/
theorem sSchwartzTopology_def (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    sSchwartzTopology K S =
      inductiveTensorTopology 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ)
        (TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K)) := rfl

/-- Evaluation of an $S$-local Schwartz--Bruhat element as a function on
$\mathrm{mixedSpace}\, K \times \prod_{v \in S} K_v$. -/
noncomputable def evalSSchwartz (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    SSchwartz K S →ₗ[ℂ]
      (NumberField.mixedEmbedding.mixedSpace K × (∀ v : S, v.1.adicCompletion K) → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (f : 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ))
      (φ : TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K))
      (p : NumberField.mixedEmbedding.mixedSpace K × (∀ v : S, v.1.adicCompletion K)) ↦
      f p.1 * φ.1 p.2)
    (fun f₁ f₂ φ ↦ by ext p; simp [add_mul])
    (fun c f φ ↦ by ext p; simp [mul_assoc])
    (fun f φ₁ φ₂ ↦ by ext p; simp [mul_add])
    (fun c f φ ↦ by ext p; simp [mul_left_comm]))

/-- Evaluation of a pure tensor in `SSchwartz K S` multiplies the archimedean and finite-place
factors. -/
@[simp]
theorem evalSSchwartz_tmul (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ))
    (φ : TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K))
    (x_inf : NumberField.mixedEmbedding.mixedSpace K)
    (x_fin : ∀ v : S, v.1.adicCompletion K) :
    evalSSchwartz K S (f ⊗ₜ[ℂ] φ) (x_inf, x_fin) = f x_inf * φ.1 x_fin := rfl

/-- **Uniform compact support and rapid decay on bounded subsets of `SSchwartz K S`**:
every von Neumann bounded subset $B$ of `SSchwartz K S` (with `sSchwartzTopology K S`) has a
single compact set $C \subseteq \prod_{v \in S} K_v$ outside which every element of $B$ vanishes,
and for every $m \in \mathbb{N}$ admits a uniform constant $M > 0$ controlling the product decay
over all infinite places of $K$. -/
theorem exists_isCompact_and_uniform_decay_of_isVonNBounded_sSchwartz {K : Type*} [Field K]
    [NumberField K] {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {B : Set (SSchwartz K S)}
    (hB : @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) B) :
    ∃ C : Set (∀ v : S, v.1.adicCompletion K),
      IsCompact C ∧
      (∀ f ∈ B, ∀ (x_inf : NumberField.mixedEmbedding.mixedSpace K)
        (x_fin : ∀ v : S, v.1.adicCompletion K),
        x_fin ∉ C → evalSSchwartz K S f (x_inf, x_fin) = 0) ∧
      ∀ m : ℕ, ∃ M > 0, ∀ f ∈ B, ∀ (x_inf : NumberField.mixedEmbedding.mixedSpace K)
        (x_fin : ∀ v : S, v.1.adicCompletion K),
        ‖evalSSchwartz K S f (x_inf, x_fin)‖ ≤
          M * ∏ w : NumberField.InfinitePlace K,
            (1 + NumberField.mixedEmbedding.normAtPlace w x_inf) ^ (-(m : ℤ)) := by
  obtain ⟨n, φ, B_E, hBE, hdecomp⟩ :=
    exists_finset_isVonNBounded_of_isVonNBounded_inductiveTensor hB
  let C : Set (∀ v : S, v.1.adicCompletion K) := ⋃ i : Fin n, tsupport (φ i).1
  have hC_comp : IsCompact C := isCompact_iUnion fun i ↦ (φ i).2.2
  have hC_zero : ∀ f ∈ B, ∀ (x_inf : NumberField.mixedEmbedding.mixedSpace K)
      (x_fin : ∀ v : S, v.1.adicCompletion K),
      x_fin ∉ C → evalSSchwartz K S f (x_inf, x_fin) = 0 := by
    intro f hf x_inf x_fin hxC
    obtain ⟨g, _, rfl⟩ := hdecomp f hf
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [evalSSchwartz_tmul]
    have hnot : x_fin ∉ tsupport (φ i).1 := fun hmem ↦ hxC (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hφ_bdd : ∀ i : Fin n, ∃ L : ℝ, 0 ≤ L ∧ ∀ x_fin, ‖(φ i).1 x_fin‖ ≤ L := fun i ↦ by
    obtain ⟨L, hL⟩ := (φ i).2.2.exists_bound_of_continuous (φ i).2.1.continuous
    exact ⟨max L 0, le_max_right L 0, fun x_fin ↦ (hL x_fin).trans (le_max_left L 0)⟩
  choose L hL_nn hL using hφ_bdd
  refine ⟨C, hC_comp, hC_zero, fun m ↦ ?_⟩
  obtain ⟨M_E, hME_pos, hME⟩ := exists_uniform_place_decay_of_isVonNBounded_schwartz hBE m
  let M : ℝ := (∑ i : Fin n, M_E * L i) + 1
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, M_E * L i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg hME_pos.le (hL_nn i)
    linarith
  refine ⟨M, hM_pos, fun f hf x_inf x_fin ↦ ?_⟩
  obtain ⟨g, hg, rfl⟩ := hdecomp f hf
  rw [map_sum, Finset.sum_apply]
  let P : ℝ := ∏ w : NumberField.InfinitePlace K,
    (1 + NumberField.mixedEmbedding.normAtPlace w x_inf) ^ (-(m : ℤ))
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun w _ ↦ by
    have hnn := NumberField.mixedEmbedding.normAtPlace_nonneg w x_inf
    exact zpow_nonneg (by positivity) _
  calc ‖∑ i : Fin n, evalSSchwartz K S (g i ⊗ₜ[ℂ] φ i) (x_inf, x_fin)‖
      ≤ ∑ i : Fin n, ‖evalSSchwartz K S (g i ⊗ₜ[ℂ] φ i) (x_inf, x_fin)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖g i x_inf‖ * ‖(φ i).1 x_fin‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [evalSSchwartz_tmul, norm_mul]
    _ ≤ ∑ i : Fin n, (M_E * P) * L i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (hME (g i) (hg i) x_inf) (hL i x_fin) (norm_nonneg _)
          (mul_nonneg hME_pos.le hP_nn)
    _ = (∑ i : Fin n, M_E * L i) * P := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ M * P := mul_le_mul_of_nonneg_right (by linarith) hP_nn

private lemma isCompact_adicCompletionIntegers (K : Type*) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  let Kv := v.adicCompletion K
  let O := Valued.integer Kv
  have hcarrier : (v.adicCompletionIntegers K : Set Kv) = (O : Set Kv) := rfl
  rw [hcarrier, isCompact_iff_compactSpace]
  have hcomp : CompleteSpace O := by
    have hcl : IsClosed (O : Set Kv) := Valued.isClosed_valuationSubring Kv
    exact hcl.completeSpace_coe
  let eRing : v.adicCompletionIntegers K ≃+* O :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hdvr : IsDiscreteValuationRing O :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eRing
  have hfin_res : Finite (IsLocalRing.ResidueField O) := by
    let φ : 𝓞 K →+* O :=
      eRing.toRingHom.comp (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    let ψ : 𝓞 K →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp φ
    have hker : v.asIdeal ≤ RingHom.ker ψ := by
      intro r hr
      rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      change Valued.v ((algebraMap (𝓞 K) K r : K) : v.adicCompletion K) < 1
      rw [v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem r).mpr hr
    have hsurj : Surjective ψ := by
      intro y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      have hball_eq : {z : Kv | Valued.v (z - x.1) < 1} = Metric.ball x.1 1 := by
        ext z
        simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm,
          Valued.toNormedField.norm_lt_one_iff]
      have hopen : IsOpen {z : Kv | Valued.v (z - x.1) < 1} := hball_eq ▸ Metric.isOpen_ball
      have hmem : x.1 ∈ {z : Kv | Valued.v (z - x.1) < 1} := by simp
      obtain ⟨a, ha⟩ := (v.denseRange_algebraMap (K := K)).exists_mem_open hopen ⟨x.1, hmem⟩
      have ha_le : v.valuation K a ≤ 1 := by
        have hv1 : Valued.v (algebraMap K Kv a) ≤ 1 := by
          have hadd := Valuation.map_add Valued.v (algebraMap K Kv a - x.1) x.1
          rw [sub_add_cancel] at hadd
          exact hadd.trans (max_le (le_of_lt ha) x.2)
        change Valued.v (a : v.adicCompletion K) ≤ 1 at hv1
        rwa [v.valuedAdicCompletion_eq_valuation' a] at hv1
      obtain ⟨r, d, hrd⟩ := v.exists_primeCompl_mul_eq_of_integer a ha_le
      have hd1 : v.intValuation d.1 = 1 :=
        (v.intValuation_eq_one_iff_mem_primeCompl d.1).mpr d.2
      have hrd_le : v.intValuation r ≤ v.intValuation d.1 := by
        rw [hd1]
        exact v.intValuation_le_one r
      obtain ⟨t, ht⟩ := v.exists_intValuation_mul_sub_lt hrd_le 1
      have hsub_a : v.valuation K (a - algebraMap (𝓞 K) K t) < 1 := by
        have hmul : (a - algebraMap (𝓞 K) K t) * algebraMap (𝓞 K) K d.1 =
            algebraMap (𝓞 K) K (r - t * d.1) := by
          rw [sub_mul, hrd, map_sub, map_mul]
        have hval := congr_arg (v.valuation K) hmul
        rw [map_mul, v.valuation_of_algebraMap, hd1, mul_one, v.valuation_of_algebraMap] at hval
        exact hval.trans_lt ht
      refine ⟨t, ?_⟩
      change IsLocalRing.residue O (φ t) = IsLocalRing.residue O x
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      have hcoe : ((φ t - x : O) : Kv) =
          (algebraMap K Kv (algebraMap (𝓞 K) K t - a)) + (algebraMap K Kv a - x.1) := by
        change (algebraMap (𝓞 K) K t : Kv) - x.1 = _
        rw [map_sub, IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
        simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
        abel
      rw [hcoe]
      have h1 : Valued.v (algebraMap K Kv (algebraMap (𝓞 K) K t - a)) < 1 := by
        rw [← Valuation.map_neg, ← map_neg, neg_sub]
        change Valued.v ((a - algebraMap (𝓞 K) K t : K) : v.adicCompletion K) < 1
        rwa [v.valuedAdicCompletion_eq_valuation']
      exact (Valuation.map_add Valued.v _ _).trans_lt (max_lt h1 ha)
    have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    exact Finite.of_surjective (Ideal.Quotient.lift v.asIdeal ψ fun a ha ↦ hker ha)
      (fun y ↦ let ⟨a, ha⟩ := hsurj y; ⟨Ideal.Quotient.mk v.asIdeal a, ha⟩)
  open Valued.integer in
  exact (compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := Kv) (Γ₀ := ℤᵐ⁰)).mpr ⟨hcomp, hdvr, hfin_res⟩

/-- Non-vacuity check: for every number field $K$ and finite set $S$ of finite places,
`SSchwartz K S` contains a nonzero element whose singleton is von Neumann bounded for
`sSchwartzTopology K S`. -/
theorem exists_nonzero_sSchwartz (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ f : SSchwartz K S,
      f ≠ 0 ∧ @Bornology.IsVonNBounded ℂ (SSchwartz K S) _ _ _ (sSchwartzTopology K S) {f} := by
  let b : ContDiffBump (0 : NumberField.mixedEmbedding.mixedSpace K) :=
    ⟨1, 2, one_pos, one_lt_two⟩
  have hcomp_b : HasCompactSupport (fun x : NumberField.mixedEmbedding.mixedSpace K ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsmooth_b : ContDiff ℝ ∞ (fun x : NumberField.mixedEmbedding.mixedSpace K ↦ (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let f₀ : 𝓢(NumberField.mixedEmbedding.mixedSpace K, ℂ) :=
    hcomp_b.toSchwartzMap hsmooth_b
  let U : Set (∀ v : S, v.1.adicCompletion K) :=
    Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K))
  have hU_comp : IsCompact U :=
    isCompact_univ_pi fun v ↦ isCompact_adicCompletionIntegers K v.1
  have hU_open : IsOpen U :=
    isOpen_set_pi Set.finite_univ fun v _ ↦ Valued.isOpen_valuationSubring (v.1.adicCompletion K)
  let φ₀ : TauCeti.localSchwartz (∀ v : S, v.1.adicCompletion K) :=
    ⟨U.indicator fun _ ↦ (1 : ℂ),
      TauCeti.localSchwartz_indicator_isCompact_isOpen hU_comp hU_open (1 : ℂ)⟩
  refine ⟨f₀ ⊗ₜ[ℂ] φ₀, ?_, ?_⟩
  · intro h0
    have hev := congr_fun (congr_arg (evalSSchwartz K S) h0) (0, 0)
    have h0U : (0 : ∀ v : S, v.1.adicCompletion K) ∈ U := fun v _ ↦
      (v.1.adicCompletionIntegers K).zero_mem
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [f₀, φ₀, h0U, hb0] at hev
  · let _ : TopologicalSpace (SSchwartz K S) := sSchwartzTopology K S
    have _ : ContinuousSMul ℂ (SSchwartz K S) :=
      inductiveTensorTopology_continuousSMul _ _
    exact Bornology.isVonNBounded_singleton (f₀ ⊗ₜ[ℂ] φ₀)

end SSchwartzSpace

end NumberField.AdelicTheta
