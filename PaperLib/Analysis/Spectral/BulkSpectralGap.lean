module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Banach
public import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.Normed.Lp.MapCLM
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Coordinate Projections, Weyl's Criterion, and Finite-Range Operators on
  $\ell^2(\Gamma; \mathcal{H})$

Foundational operator-theoretic and geometric tools for bounded operators on vector-valued
sequence spaces $\ell^2(\Gamma; \mathcal{H}) := \mathrm{lp}\;(\lambda \_ : \Gamma \mapsto
\mathcal{H})\;2$:

1. **Weyl's criterion** for bounded self-adjoint operators `T : E →L[ℂ] E` on a complex Hilbert
   space: `PaperLib.IsSelfAdjoint.spectrum_eq_approximatePointSpectrum` identifies `spectrum ℂ T`
   with `T.approximatePointSpectrum`, and `PaperLib.IsSelfAdjoint.mem_spectrum_real_iff_forall_pos`
   characterizes real spectral points via unit approximate eigenvectors.
2. **Coordinate indicator projections, subspace restrictions, and compressions**:
   `PaperLib.lp.indicatorCLM`, `PaperLib.lp.subspaceIncl`, `PaperLib.lp.subspaceRestr`,
   `PaperLib.lp.compressCLM`, and the local $\ell^2$-mass functionals `PaperLib.lp.patchNormSq` and
   `PaperLib.lp.patchNorm`, together with their algebraic, isometric, adjoint, monotonicity,
   disjoint-additivity, and covering-sum laws.
3. **Finite hopping range and Schur kernel operators**: `PaperLib.lp.HasHoppingRange`, the
   off-diagonal support vanishing theorem
   `PaperLib.lp.indicatorCLM_comp_comp_indicatorCLM_compl_eq_zero`, finite-ball cardinality bounds
   for uniformly discrete sets `Γ : Set (Fin d → ℝ)`, and the Schur-bounded finite-range operator
   constructor `PaperLib.lp.finiteRangeKernelCLM` with its coordinate, norm, hopping-range, and
   self-adjointness theorems.

## Main declarations

* `PaperLib.IsSelfAdjoint.spectrum_eq_approximatePointSpectrum`,
  `PaperLib.IsSelfAdjoint.mem_spectrum_real_iff_forall_pos`: Weyl's criterion for bounded
  self-adjoint operators on complex Hilbert spaces.
* `PaperLib.lp.indicatorCLM`, `PaperLib.lp.indicatorCLM_apply`, `PaperLib.lp.indicatorCLM_univ`,
  `PaperLib.lp.indicatorCLM_empty`, `PaperLib.lp.indicatorCLM_idem`,
  `PaperLib.lp.isSelfAdjoint_indicatorCLM`, `PaperLib.lp.norm_indicatorCLM_le`,
  `PaperLib.lp.indicatorCLM_comp_of_subset`: orthogonal coordinate projections onto subsets of `Γ`.
* `PaperLib.lp.subspaceIncl`, `PaperLib.lp.subspaceRestr`, `PaperLib.lp.subspaceIncl_apply`,
  `PaperLib.lp.subspaceRestr_apply`, `PaperLib.lp.norm_subspaceIncl`,
  `PaperLib.lp.norm_subspaceRestr_le`, `PaperLib.lp.subspaceRestr_comp_subspaceIncl`,
  `PaperLib.lp.subspaceIncl_comp_subspaceRestr`, `PaperLib.lp.adjoint_subspaceIncl`: isometric
  zero-extension and coordinate restriction between `ℓ²(S; ℋ)` and `ℓ²(Γ; ℋ)`.
* `PaperLib.lp.compressCLM`, `PaperLib.lp.compressCLM_def`, `PaperLib.lp.compressCLM_apply`,
  `PaperLib.lp.isSelfAdjoint_compressCLM`,
  `PaperLib.lp.norm_subspaceIncl_comp_compressCLM_comp_subspaceRestr`: subspace compressions on
  `ℓ²(S; ℋ)`.
* `PaperLib.lp.patchNormSq`, `PaperLib.lp.patchNorm`, `PaperLib.lp.patchNorm_sq_eq_patchNormSq`,
  `PaperLib.lp.patchNormSq_nonneg`, `PaperLib.lp.patchNormSq_le_norm_sq`,
  `PaperLib.lp.patchNormSq_mono`, `PaperLib.lp.patchNormSq_union_of_disjoint`,
  `PaperLib.lp.tsum_patchNormSq_le_of_pairwise_disjoint`,
  `PaperLib.lp.norm_sq_le_tsum_patchNormSq_of_iUnion_eq`: local $\ell^2$-mass bounds on coordinate
  patches.
* `PaperLib.lp.HasHoppingRange`, `PaperLib.lp.indicatorCLM_comp_comp_indicatorCLM_compl_eq_zero`,
  `PaperLib.lp.finite_closedBall_of_pairwise_le_norm`, `PaperLib.lp.card_toFinset_closedBall_le`,
  `PaperLib.lp.finiteRangeKernelCLM`, `PaperLib.lp.finiteRangeKernelCLM_single`,
  `PaperLib.lp.norm_finiteRangeKernelCLM_le`, `PaperLib.lp.hasHoppingRange_finiteRangeKernelCLM`,
  `PaperLib.lp.isSelfAdjoint_finiteRangeKernelCLM`: finite hopping range and Schur kernel
  operators.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace lp

namespace PaperLib

/-! ### 1. Weyl's Criterion for Bounded Self-Adjoint Operators -/

namespace IsSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The complex spectrum of a bounded self-adjoint operator on a complex Hilbert space has empty
interior in `ℂ`, since it is contained in `ℝ`. -/
theorem interior_spectrum_eq_empty {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    interior (spectrum ℂ T) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hzim : z.im = 0 := hT.im_eq_zero_of_mem_spectrum (interior_subset hz)
  let w : ℂ := ⟨z.re, ε / 2⟩
  have hsub : w - z = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [w]
    · simp [w, hzim]
  have hw_ball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hwim : w.im = 0 := hT.im_eq_zero_of_mem_spectrum (hball hw_ball)
  change ε / 2 = 0 at hwim
  linarith [half_pos hε]

/-- **Weyl's criterion (spectral equality)**: for a bounded self-adjoint operator `T` on a complex
Hilbert space, the spectrum `spectrum ℂ T` coincides with `T.approximatePointSpectrum`. -/
theorem spectrum_eq_approximatePointSpectrum {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    spectrum ℂ T = T.approximatePointSpectrum := by
  refine le_antisymm ?_ T.approximatePointSpectrum_subset_spectrum
  have hfront : frontier (spectrum ℂ T) = spectrum ℂ T := by
    rw [frontier_eq_closure_inter_closure, (spectrum.isClosed T).closure_eq,
      closure_compl, interior_spectrum_eq_empty hT, Set.compl_empty, Set.inter_univ]
  rw [← hfront]
  exact T.frontier_spectrum_subset_approximatePointSpectrum

/-- **Weyl's criterion (real spectral points)**: for a bounded self-adjoint operator `T` on a
complex Hilbert space and `μ : ℝ`, `(μ : ℂ) ∈ spectrum ℂ T` if and only if for every `δ > 0`
there exists a unit vector `ψ` with `‖T ψ - (μ : ℂ) • ψ‖ < δ`. -/
theorem mem_spectrum_real_iff_forall_pos {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (μ : ℝ) :
    (μ : ℂ) ∈ spectrum ℂ T ↔
      ∀ δ : ℝ, 0 < δ → ∃ ψ : E, ‖ψ‖ = 1 ∧ ‖T ψ - (μ : ℂ) • ψ‖ < δ := by
  rw [spectrum_eq_approximatePointSpectrum hT, T.mem_approximatePointSpectrum_iff_forall_pos]

end IsSelfAdjoint

/-! ### 2. Coordinate Projections, Subspace Restrictions, and Compressions on `ℓ²(Γ; ℋ)` -/

namespace lp

section NormedHelper

variable {Γ ℋ : Type*} [NormedAddCommGroup ℋ]

lemma summable_norm_sq (ψ : lp (fun _ : Γ ↦ ℋ) 2) :
    Summable fun x : Γ ↦ ‖ψ x‖ ^ 2 := by
  have hs := ψ.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hs.congr fun x ↦ by simp

lemma tsum_norm_sq (ψ : lp (fun _ : Γ ↦ ℋ) 2) :
    ∑' x : Γ, ‖ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h.symm

/-- Squared $\ell^2$-mass of `ψ` on a coordinate subset `S : Set Γ`. -/
def patchNormSq (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) : ℝ :=
  ∑' x : S, ‖ψ x.1‖ ^ 2

/-- Definitional unfolding of `lp.patchNormSq`. -/
theorem patchNormSq_def (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    patchNormSq ψ S = ∑' x : S, ‖ψ x.1‖ ^ 2 := by
  rfl

/-- `lp.patchNormSq ψ S` is nonnegative. -/
theorem patchNormSq_nonneg (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    0 ≤ patchNormSq ψ S :=
  tsum_nonneg fun _ ↦ sq_nonneg _

/-- Finite additivity of `lp.patchNormSq` on disjoint subsets. -/
theorem patchNormSq_union_of_disjoint (ψ : lp (fun _ : Γ ↦ ℋ) 2) {S T : Set Γ}
    (hST : Disjoint S T) :
    patchNormSq ψ (S ∪ T) = patchNormSq ψ S + patchNormSq ψ T := by
  classical
  rw [patchNormSq_def, patchNormSq_def, patchNormSq_def]
  let e : ↥(S ∪ T) ≃ S ⊕ T := Equiv.Set.union hST
  have hunion : (∑' z : S ⊕ T, ‖ψ (e.symm z).1‖ ^ 2) =
      ∑' x : ↥(S ∪ T), ‖ψ x.1‖ ^ 2 :=
    e.symm.tsum_eq fun x : ↥(S ∪ T) ↦ ‖ψ x.1‖ ^ 2
  rw [← hunion]
  have h1 : Summable fun x : S ↦ ‖ψ (e.symm (Sum.inl x)).1‖ ^ 2 :=
    (summable_norm_sq ψ).subtype _
  have h2 : Summable fun y : T ↦ ‖ψ (e.symm (Sum.inr y)).1‖ ^ 2 :=
    (summable_norm_sq ψ).subtype _
  rw [Summable.tsum_sum h1 h2]
  rfl

private theorem sum_patchNormSq_eq_biUnion {ι : Type*} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    (S : ι → Set Γ) (hS : Pairwise (Function.onFun Disjoint S)) (t : Finset ι) :
    ∑ i ∈ t, patchNormSq ψ (S i) = patchNormSq ψ (⋃ i ∈ t, S i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [patchNormSq_def]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, ih, Finset.set_biUnion_insert]
    have hdisj : Disjoint (S i) (⋃ j ∈ t, S j) :=
      Set.disjoint_iUnion₂_right.2 fun j hj ↦ hS (ne_of_mem_of_not_mem hj hi).symm
    exact (patchNormSq_union_of_disjoint ψ hdisj).symm

/-- Covering lower bound for `‖ψ‖ ^ 2` by a summable family of `lp.patchNormSq` values. -/
theorem norm_sq_le_tsum_patchNormSq_of_iUnion_eq {ι : Type*} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    (S : ι → Set Γ) (hS : (⋃ i, S i) = Set.univ)
    (hsumm : Summable fun i ↦ patchNormSq ψ (S i)) :
    ‖ψ‖ ^ 2 ≤ ∑' i, patchNormSq ψ (S i) := by
  classical
  rw [← tsum_norm_sq ψ]
  refine Real.tsum_le_of_sum_le (fun x ↦ sq_nonneg _) fun F ↦ ?_
  choose idx hidx using fun x : Γ ↦ Set.mem_iUnion.1 (hS.symm ▸ Set.mem_univ x)
  let I : Finset ι := F.image idx
  have hfib : ∑ x ∈ F, ‖ψ x‖ ^ 2 = ∑ i ∈ I, ∑ x ∈ F with idx x = i, ‖ψ x‖ ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem idx hx) _).symm
  rw [hfib]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (hsumm.sum_le_tsum I fun _ _ ↦ patchNormSq_nonneg ψ _)
  let Fi : Finset Γ := F.filter fun x ↦ idx x = i
  have hFi_mem : ∀ x ∈ Fi, x ∈ S i := fun x hx ↦
    (Finset.mem_filter.1 hx).2 ▸ hidx x
  have hsub : ∑ x ∈ Fi, ‖ψ x‖ ^ 2 =
      ∑ y ∈ Fi.subtype (· ∈ S i), ‖ψ y.1‖ ^ 2 := by
    rw [Finset.sum_subtype_eq_sum_filter (s := Fi) (p := (· ∈ S i)) fun x : Γ ↦ ‖ψ x‖ ^ 2]
    refine (Finset.sum_congr (Finset.filter_true_of_mem hFi_mem) fun x _ ↦ ?_).symm
    rfl
  rw [hsub, patchNormSq_def]
  exact ((summable_norm_sq ψ).subtype (· ∈ S i)).sum_le_tsum _ fun _ _ ↦ sq_nonneg _

/-- Finite covering lower bound for `‖ψ‖ ^ 2` by a finite sum of `lp.patchNormSq` values. -/
theorem norm_sq_le_sum_patchNormSq_of_iUnion_eq {ι : Type*} [Fintype ι]
    (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : ι → Set Γ) (hS : (⋃ i, S i) = Set.univ) :
    ‖ψ‖ ^ 2 ≤ ∑ i, patchNormSq ψ (S i) := by
  have hts : (∑' i : ι, patchNormSq ψ (S i)) = ∑ i : ι, patchNormSq ψ (S i) := tsum_fintype _
  rw [← hts]
  exact norm_sq_le_tsum_patchNormSq_of_iUnion_eq ψ S hS Summable.of_finite

end NormedHelper

section CoordinateProjections

variable {Γ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Orthogonal coordinate projection `1_S` on `lp (fun _ : Γ ↦ ℋ) 2`, acting as the identity on
coordinates in `S` and zero outside `S`. -/
def indicatorCLM (S : Set Γ) :
    lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2 := by
  classical
  exact lp.mapCLM 2 (fun x : Γ ↦ if x ∈ S then ContinuousLinearMap.id ℂ ℋ else 0) zero_le_one
    fun x ↦ by
      split_ifs
      · exact ContinuousLinearMap.norm_id_le
      · simp

/-- Coordinate evaluation of `lp.indicatorCLM S ψ` at `x : Γ`. -/
@[simp]
theorem indicatorCLM_apply (S : Set Γ) [DecidablePred (· ∈ S)]
    (ψ : lp (fun _ : Γ ↦ ℋ) 2) (x : Γ) :
    indicatorCLM S ψ x = if x ∈ S then ψ x else 0 := by
  classical
  by_cases hx : x ∈ S
  · simp [indicatorCLM, hx]
  · simp [indicatorCLM, hx]

/-- Coordinate evaluation of `lp.indicatorCLM S ψ` at `x ∈ S`. -/
theorem indicatorCLM_apply_of_mem {S : Set Γ} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    {x : Γ} (hx : x ∈ S) :
    indicatorCLM S ψ x = ψ x := by
  classical
  simp [hx]

/-- Coordinate evaluation of `lp.indicatorCLM S ψ` at `x ∉ S`. -/
theorem indicatorCLM_apply_of_notMem {S : Set Γ} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    {x : Γ} (hx : x ∉ S) :
    indicatorCLM S ψ x = 0 := by
  classical
  simp [hx]

/-- Coordinate projection onto `Set.univ` is the identity operator. -/
@[simp]
theorem indicatorCLM_univ :
    indicatorCLM (ℋ := ℋ) (Set.univ : Set Γ) = ContinuousLinearMap.id ℂ _ := by
  ext ψ x
  simp

/-- Coordinate projection onto `∅` is the zero operator. -/
@[simp]
theorem indicatorCLM_empty :
    indicatorCLM (ℋ := ℋ) (∅ : Set Γ) = 0 := by
  ext ψ x
  simp

/-- Coordinate projection `lp.indicatorCLM S` is idempotent. -/
@[simp]
theorem indicatorCLM_idem (S : Set Γ) :
    indicatorCLM (ℋ := ℋ) S ∘L indicatorCLM S = indicatorCLM S := by
  classical
  ext ψ x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Operator norm of `lp.indicatorCLM S` is at most `1`. -/
@[simp]
theorem norm_indicatorCLM_le (S : Set Γ) :
    ‖indicatorCLM (ℋ := ℋ) S‖ ≤ 1 := by
  classical
  exact lp.norm_mapCLM_le 2 _ zero_le_one _

/-- Left composition of nested coordinate projections simplifies to the smaller set. -/
@[simp]
theorem indicatorCLM_comp_of_subset {A B : Set Γ} (hAB : A ⊆ B) :
    indicatorCLM (ℋ := ℋ) A ∘L indicatorCLM B = indicatorCLM A := by
  classical
  ext ψ x
  by_cases hxA : x ∈ A
  · simp [hxA, hAB hxA]
  · simp [hxA]

/-- Right composition of nested coordinate projections simplifies to the smaller set. -/
@[simp]
theorem indicatorCLM_comp_of_subset_right {A B : Set Γ} (hAB : A ⊆ B) :
    indicatorCLM (ℋ := ℋ) B ∘L indicatorCLM A = indicatorCLM A := by
  classical
  ext ψ x
  by_cases hxA : x ∈ A
  · simp [hxA, hAB hxA]
  · simp [hxA]

/-- Isometric extension-by-zero inclusion `lp (fun _ : S ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2`. -/
def subspaceIncl (S : Set Γ) :
    lp (fun _ : S ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2 := by
  classical
  let f : lp (fun _ : S ↦ ℋ) 2 → Γ → ℋ := fun u x ↦ if h : x ∈ S then u ⟨x, h⟩ else 0
  have hsum_eq : ∀ (u : lp (fun _ : S ↦ ℋ) 2) (t : Finset Γ),
      ∑ x ∈ t, ‖f u x‖ ^ 2 = ∑ x ∈ t.subtype (· ∈ S), ‖u x‖ ^ 2 := by
    intro u t
    rw [← Finset.sum_filter_of_ne (p := (· ∈ S))
      (fun x _ hne ↦ by
        by_contra hx
        exact hne (by simp [f, hx]))]
    refine (Finset.sum_subtype_eq_sum_filter (s := t) (p := (· ∈ S))
      fun x : Γ ↦ ‖f u x‖ ^ 2).symm.trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [f, x.2]
  have hmem : ∀ u : lp (fun _ : S ↦ ℋ) 2, Memℓp (f u) 2 := by
    intro u
    refine memℓp_gen' (C := ‖u‖ ^ 2) fun t ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [hsum_eq u t]
    exact ((summable_norm_sq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq u)
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨f u, hmem u⟩
      map_add' := fun u v ↦ by
        ext x
        change f (u + v) x = f u x + f v x
        dsimp only [f]
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun c u ↦ by
        ext x
        change f (c • u) x = c • f u x
        dsimp only [f]
        split_ifs
        · rfl
        · exact (smul_zero c).symm }
    1 fun u ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun t ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      change ∑ x ∈ t, ‖f u x‖ ^ 2 ≤ ‖u‖ ^ 2
      rw [hsum_eq u t]
      exact ((summable_norm_sq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq u)

/-- Coordinate evaluation of `lp.subspaceIncl S u` at `x : Γ`. -/
@[simp]
theorem subspaceIncl_apply (S : Set Γ) [DecidablePred (· ∈ S)]
    (u : lp (fun _ : S ↦ ℋ) 2) (x : Γ) :
    subspaceIncl S u x = if h : x ∈ S then u ⟨x, h⟩ else 0 := by
  classical
  by_cases hx : x ∈ S
  · simp [subspaceIncl, hx]
  · simp [subspaceIncl, hx]

/-- Coordinate evaluation of `lp.subspaceIncl S u` at `x ∈ S`. -/
theorem subspaceIncl_apply_of_mem {S : Set Γ} (u : lp (fun _ : S ↦ ℋ) 2)
    {x : Γ} (hx : x ∈ S) :
    subspaceIncl S u x = u ⟨x, hx⟩ := by
  classical
  simp [hx]

/-- Coordinate evaluation of `lp.subspaceIncl S u` at `x ∉ S`. -/
theorem subspaceIncl_apply_of_notMem {S : Set Γ} (u : lp (fun _ : S ↦ ℋ) 2)
    {x : Γ} (hx : x ∉ S) :
    subspaceIncl S u x = 0 := by
  classical
  simp [hx]

/-- `lp.subspaceIncl S` preserves the `ℓ²` norm. -/
@[simp]
theorem norm_subspaceIncl (S : Set Γ) (u : lp (fun _ : S ↦ ℋ) 2) :
    ‖subspaceIncl S u‖ = ‖u‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg u) fun t ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum_eq : ∑ x ∈ t, ‖subspaceIncl S u x‖ ^ 2 =
        ∑ x ∈ t.subtype (· ∈ S), ‖u x‖ ^ 2 := by
      rw [← Finset.sum_filter_of_ne (p := (· ∈ S))
        (fun x _ hne ↦ by
          by_contra hx
          exact hne (by simp [hx]))]
      refine (Finset.sum_subtype_eq_sum_filter (s := t) (p := (· ∈ S))
        fun x : Γ ↦ ‖subspaceIncl S u x‖ ^ 2).symm.trans ?_
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [x.2]
    rw [hsum_eq]
    exact ((summable_norm_sq u).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq u)
  · refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    let t : Finset Γ := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hsum : ∑ x ∈ s, ‖u x‖ ^ 2 = ∑ y ∈ t, ‖subspaceIncl S u y‖ ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hsum]
    exact ((summable_norm_sq (subspaceIncl S u)).sum_le_tsum _
      fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq (subspaceIncl S u))

/-- Coordinate restriction `lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : S ↦ ℋ) 2`. -/
def subspaceRestr (S : Set Γ) :
    lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : S ↦ ℋ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x : S ↦ ψ x.1, by
        refine memℓp_gen' (C := ‖ψ‖ ^ 2) fun s ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        have hsum : ∑ x ∈ s, ‖ψ x.1‖ ^ 2 =
            ∑ y ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖ψ y‖ ^ 2 := by
          rw [Finset.sum_map]
          rfl
        rw [hsum]
        exact ((summable_norm_sq ψ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq ψ)⟩
      map_add' := fun ψ φ ↦ by ext x; rfl
      map_smul' := fun c ψ ↦ by ext x; rfl }
    1 fun ψ ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      change ∑ x ∈ s, ‖ψ x.1‖ ^ 2 ≤ ‖ψ‖ ^ 2
      have hsum : ∑ x ∈ s, ‖ψ x.1‖ ^ 2 =
          ∑ y ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖ψ y‖ ^ 2 := by
        rw [Finset.sum_map]
        rfl
      rw [hsum]
      exact ((summable_norm_sq ψ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq ψ)

/-- Coordinate evaluation of `lp.subspaceRestr S ψ` at `x : S`. -/
@[simp]
theorem subspaceRestr_apply (S : Set Γ) (ψ : lp (fun _ : Γ ↦ ℋ) 2) (x : S) :
    subspaceRestr S ψ x = ψ x.1 := by
  rfl

/-- Operator norm of `lp.subspaceRestr S` is at most `1`. -/
@[simp]
theorem norm_subspaceRestr_le (S : Set Γ) :
    ‖subspaceRestr (ℋ := ℋ) S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg ψ) fun s ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, subspaceRestr_apply]
    have hsum : ∑ x ∈ s, ‖ψ x.1‖ ^ 2 =
        ∑ y ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ‖ψ y‖ ^ 2 := by
      rw [Finset.sum_map]
      rfl
    rw [hsum]
    exact ((summable_norm_sq ψ).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq (tsum_norm_sq ψ)

/-- Restriction after inclusion on `S` is the identity on `lp (fun _ : S ↦ ℋ) 2`. -/
@[simp]
theorem subspaceRestr_comp_subspaceIncl (S : Set Γ) :
    subspaceRestr (ℋ := ℋ) S ∘L subspaceIncl S = ContinuousLinearMap.id ℂ _ := by
  classical
  ext u x
  simp

/-- Vector-level left-inverse identity `subspaceRestr S (subspaceIncl S u) = u`. -/
@[simp]
theorem subspaceRestr_subspaceIncl (S : Set Γ) (u : lp (fun _ : S ↦ ℋ) 2) :
    subspaceRestr S (subspaceIncl S u) = u := by
  classical
  ext x
  simp

/-- Inclusion after restriction on `S` is the coordinate indicator projection `lp.indicatorCLM S`.
-/
@[simp]
theorem subspaceIncl_comp_subspaceRestr (S : Set Γ) :
    subspaceIncl (ℋ := ℋ) S ∘L subspaceRestr S = indicatorCLM S := by
  classical
  ext ψ x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

/-- Compression of an operator `H` on `lp (fun _ : Γ ↦ ℋ) 2` to `lp (fun _ : S ↦ ℋ) 2`. -/
def compressCLM (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    lp (fun _ : S ↦ ℋ) 2 →L[ℂ] lp (fun _ : S ↦ ℋ) 2 :=
  subspaceRestr S ∘L H ∘L subspaceIncl S

/-- Definitional unfolding of `lp.compressCLM`. -/
theorem compressCLM_def (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    compressCLM H S = subspaceRestr S ∘L H ∘L subspaceIncl S := by
  rfl

/-- Application formula for `lp.compressCLM`. -/
@[simp]
theorem compressCLM_apply (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2)
    (S : Set Γ) (u : lp (fun _ : S ↦ ℋ) 2) :
    compressCLM H S u = subspaceRestr S (H (subspaceIncl S u)) := by
  rfl

/-- Embedding a compressed operator back into `lp (fun _ : Γ ↦ ℋ) 2` preserves its operator norm.
-/
theorem norm_subspaceIncl_comp_compressCLM_comp_subspaceRestr
    (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    ‖subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S‖ = ‖compressCLM H S‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (compressCLM H S)) fun ψ ↦ ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, norm_subspaceIncl]
    calc ‖compressCLM H S (subspaceRestr S ψ)‖
        ≤ ‖compressCLM H S‖ * ‖subspaceRestr S ψ‖ := (compressCLM H S).le_opNorm _
      _ ≤ ‖compressCLM H S‖ * (‖subspaceRestr (ℋ := ℋ) S‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left ((subspaceRestr S).le_opNorm ψ) (norm_nonneg (compressCLM H S))
      _ ≤ ‖compressCLM H S‖ * (1 * ‖ψ‖) := by
          gcongr
          exact norm_subspaceRestr_le S
      _ = ‖compressCLM H S‖ * ‖ψ‖ := by rw [one_mul]
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S)) fun u ↦ ?_
    have hcomp : (subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S) (subspaceIncl S u) =
        subspaceIncl S (compressCLM H S u) := by
      simp
    calc ‖compressCLM H S u‖
        = ‖subspaceIncl S (compressCLM H S u)‖ := (norm_subspaceIncl S _).symm
      _ = ‖(subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S) (subspaceIncl S u)‖ := by
          rw [hcomp]
      _ ≤ ‖subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S‖ * ‖subspaceIncl S u‖ :=
          (subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S).le_opNorm _
      _ = ‖subspaceIncl S ∘L compressCLM H S ∘L subspaceRestr S‖ * ‖u‖ := by
          rw [norm_subspaceIncl]

/-- Local $\ell^2$-norm of `ψ` on a coordinate subset `S : Set Γ`. -/
def patchNorm (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) : ℝ :=
  ‖indicatorCLM S ψ‖

/-- Definitional unfolding of `lp.patchNorm`. -/
theorem patchNorm_def (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    patchNorm ψ S = ‖indicatorCLM S ψ‖ := by
  rfl

/-- The square of `lp.patchNorm ψ S` equals `lp.patchNormSq ψ S`. -/
theorem patchNorm_sq_eq_patchNormSq (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    patchNorm ψ S ^ 2 = patchNormSq ψ S := by
  rw [patchNorm_def, ← subspaceIncl_comp_subspaceRestr, ContinuousLinearMap.coe_comp,
    Function.comp_apply, norm_subspaceIncl, ← tsum_norm_sq]
  rfl

/-- `lp.patchNormSq ψ S` is bounded above by `‖ψ‖ ^ 2`. -/
theorem patchNormSq_le_norm_sq (ψ : lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    patchNormSq ψ S ≤ ‖ψ‖ ^ 2 := by
  rw [← patchNorm_sq_eq_patchNormSq, patchNorm_def]
  have hle : ‖indicatorCLM S ψ‖ ≤ ‖ψ‖ := by
    calc ‖indicatorCLM S ψ‖ ≤ ‖indicatorCLM (ℋ := ℋ) S‖ * ‖ψ‖ := (indicatorCLM S).le_opNorm ψ
      _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (norm_indicatorCLM_le S) (norm_nonneg ψ)
      _ = ‖ψ‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Monotonicity of `lp.patchNormSq` under set inclusion. -/
theorem patchNormSq_mono (ψ : lp (fun _ : Γ ↦ ℋ) 2) {S T : Set Γ} (hST : S ⊆ T) :
    patchNormSq ψ S ≤ patchNormSq ψ T := by
  rw [← patchNorm_sq_eq_patchNormSq, ← patchNorm_sq_eq_patchNormSq, patchNorm_def, patchNorm_def]
  have hid : indicatorCLM S ψ = indicatorCLM S (indicatorCLM T ψ) := by
    rw [← ContinuousLinearMap.comp_apply, indicatorCLM_comp_of_subset hST]
  rw [hid]
  have hle : ‖indicatorCLM S (indicatorCLM T ψ)‖ ≤ ‖indicatorCLM T ψ‖ := by
    calc ‖indicatorCLM S (indicatorCLM T ψ)‖
        ≤ ‖indicatorCLM (ℋ := ℋ) S‖ * ‖indicatorCLM T ψ‖ :=
          (indicatorCLM (ℋ := ℋ) S).le_opNorm (indicatorCLM T ψ)
      _ ≤ 1 * ‖indicatorCLM T ψ‖ :=
          mul_le_mul_of_nonneg_right (norm_indicatorCLM_le S) (norm_nonneg _)
      _ = ‖indicatorCLM T ψ‖ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Summability of `i ↦ lp.patchNormSq ψ (S i)` for any pairwise disjoint family of subsets. -/
theorem summable_patchNormSq_of_pairwise_disjoint {ι : Type*} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    (S : ι → Set Γ) (hS : Pairwise (Function.onFun Disjoint S)) :
    Summable fun i ↦ patchNormSq ψ (S i) := by
  refine summable_of_sum_le (c := ‖ψ‖ ^ 2) (fun i ↦ patchNormSq_nonneg ψ (S i)) fun t ↦ ?_
  rw [sum_patchNormSq_eq_biUnion ψ S hS t]
  exact patchNormSq_le_norm_sq ψ _

/-- Bessel-type upper bound for `lp.patchNormSq` over a pairwise disjoint family of subsets. -/
theorem tsum_patchNormSq_le_of_pairwise_disjoint {ι : Type*} (ψ : lp (fun _ : Γ ↦ ℋ) 2)
    (S : ι → Set Γ) (hS : Pairwise (Function.onFun Disjoint S)) :
    (∑' i, patchNormSq ψ (S i)) ≤ ‖ψ‖ ^ 2 := by
  refine Real.tsum_le_of_sum_le (fun i ↦ patchNormSq_nonneg ψ (S i)) fun t ↦ ?_
  rw [sum_patchNormSq_eq_biUnion ψ S hS t]
  exact patchNormSq_le_norm_sq ψ _

end CoordinateProjections

section HilbertAdjoint

variable {Γ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Coordinate projection `lp.indicatorCLM S` is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_indicatorCLM (S : Set Γ) :
    IsSelfAdjoint (indicatorCLM (ℋ := ℋ) S) := by
  classical
  rw [indicatorCLM, lp.isSelfAdjoint_mapCLM_iff]
  intro x
  split_ifs
  · exact IsSelfAdjoint.one _
  · exact IsSelfAdjoint.zero _

/-- The Hilbert-space adjoint of `lp.subspaceIncl S` is `lp.subspaceRestr S`. -/
@[simp]
theorem adjoint_subspaceIncl (S : Set Γ) :
    ContinuousLinearMap.adjoint (subspaceIncl (ℋ := ℋ) S) = subspaceRestr S := by
  classical
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro ψ u
  rw [← inner_conj_symm (subspaceRestr S ψ) u, ← inner_conj_symm ψ (subspaceIncl S u)]
  congr 1
  symm
  have hsum : Summable fun x : Γ ↦ ⟪subspaceIncl S u x, ψ x⟫_ℂ :=
    lp.summable_inner (subspaceIncl S u) ψ
  have hsum_sum : Summable fun z : S ⊕ (Sᶜ : Set Γ) ↦
      ⟪subspaceIncl S u (Equiv.Set.sumCompl S z), ψ (Equiv.Set.sumCompl S z)⟫_ℂ :=
    (Equiv.Set.sumCompl S).summable_iff.2 hsum
  have h1 : ⟪subspaceIncl S u, ψ⟫_ℂ =
      ∑' z : S ⊕ (Sᶜ : Set Γ),
        ⟪subspaceIncl S u (Equiv.Set.sumCompl S z), ψ (Equiv.Set.sumCompl S z)⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact ((Equiv.Set.sumCompl S).tsum_eq fun x : Γ ↦ ⟪subspaceIncl S u x, ψ x⟫_ℂ).symm
  have h2 : (∑' z : S ⊕ (Sᶜ : Set Γ),
      ⟪subspaceIncl S u (Equiv.Set.sumCompl S z), ψ (Equiv.Set.sumCompl S z)⟫_ℂ) =
      (∑' x : S, ⟪subspaceIncl S u x.1, ψ x.1⟫_ℂ) +
        ∑' y : (Sᶜ : Set Γ), ⟪subspaceIncl S u y.1, ψ y.1⟫_ℂ :=
    Summable.tsum_sum (hsum_sum.comp_injective Sum.inl_injective)
      (hsum_sum.comp_injective Sum.inr_injective)
  have hcompl : (∑' y : (Sᶜ : Set Γ), ⟪subspaceIncl S u y.1, ψ y.1⟫_ℂ) = 0 := by
    have hzero : ∀ y : (Sᶜ : Set Γ), ⟪subspaceIncl S u y.1, ψ y.1⟫_ℂ = 0 := fun y ↦ by
      have hy : (y : Γ) ∉ S := y.2
      rw [subspaceIncl_apply_of_notMem u hy, inner_zero_left]
    simp_rw [hzero]
    exact tsum_zero
  have hin : (∑' x : S, ⟪subspaceIncl S u x.1, ψ x.1⟫_ℂ) = ⟪u, subspaceRestr S ψ⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [subspaceIncl_apply_of_mem u x.2, subspaceRestr_apply]
  rw [h1, h2, hcompl, add_zero, hin]

/-- `lp.compressCLM H S` agrees with `ContinuousLinearMap.compression H (lp.subspaceIncl S)`. -/
theorem compressCLM_eq_compression
    (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (S : Set Γ) :
    compressCLM H S = H.compression (subspaceIncl S) := by
  rw [compressCLM_def, ContinuousLinearMap.compression_def, adjoint_subspaceIncl]

/-- Compression preserves self-adjointness. -/
theorem isSelfAdjoint_compressCLM
    {H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2}
    (hH : IsSelfAdjoint H) (S : Set Γ) :
    IsSelfAdjoint (compressCLM H S) := by
  rw [compressCLM_def, ← adjoint_subspaceIncl]
  exact hH.adjoint_conj (subspaceIncl S)

end HilbertAdjoint

/-! ### 3. Finite Hopping Range and Schur Kernel Operators on `ℓ²(Γ; ℋ)` -/

section UniformlyDiscreteBalls

private lemma nat_floor_eq_imp_abs_sub_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have ha1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha
  have ha2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hb1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
  have hb2 : b < (⌊b⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one b
  rw [← h] at hb1 hb2
  rw [abs_lt]
  constructor <;> linarith

/-- Every closed supremum-norm ball in a uniformly discrete subset `Γ : Set (Fin d → ℝ)` is
finite. -/
theorem finite_closedBall_of_pairwise_le_norm {d : ℕ} {Γ : Set (Fin d → ℝ)}
    {ρ : ℝ} (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (z : Fin d → ℝ) (m : ℝ) :
    {x : Γ | ‖(x : Fin d → ℝ) - z‖ ≤ m}.Finite := by
  rcases lt_or_ge m 0 with hm | hm
  · have hemp : {x : Γ | ‖(x : Fin d → ℝ) - z‖ ≤ m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hm.trans_le (norm_nonneg _)
    rw [hemp]
    exact Set.finite_empty
  · let M₀ : ℕ := ⌊2 * m / ρ⌋₊ + 1
    let φ : {x : Γ | ‖(x : Fin d → ℝ) - z‖ ≤ m} → (Fin d → Fin M₀) := fun x i ↦
      ⟨⌊((x.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊, by
        have hxi : |(x.1 : Fin d → ℝ) i - z i| ≤ m := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((x.1 : Fin d → ℝ) - z) i).trans x.2
        have hnum_le : ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ ≤ 2 * m / ρ := by
          rw [div_le_div_iff_of_pos_right hρ]
          linarith [(abs_le.1 hxi).2]
        exact Nat.lt_succ_of_le (Nat.floor_mono hnum_le)⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      have hneΓ : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      have hsep : ρ ≤ ‖(x.1 : Fin d → ℝ) - (y.1 : Fin d → ℝ)‖ :=
        hΓ x.1.2 y.1.2 (Subtype.coe_ne_coe.2 hneΓ)
      have hlt : ‖(x.1 : Fin d → ℝ) - (y.1 : Fin d → ℝ)‖ < ρ := by
        rw [pi_norm_lt_iff hρ]
        intro i
        have hxi : |(x.1 : Fin d → ℝ) i - z i| ≤ m := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((x.1 : Fin d → ℝ) - z) i).trans x.2
        have hyi : |(y.1 : Fin d → ℝ) i - z i| ≤ m := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((y.1 : Fin d → ℝ) - z) i).trans y.2
        have ha : 0 ≤ ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ :=
          div_nonneg (by linarith [(abs_le.1 hxi).1]) hρ.le
        have hb : 0 ≤ ((y.1 : Fin d → ℝ) i - (z i - m)) / ρ :=
          div_nonneg (by linarith [(abs_le.1 hyi).1]) hρ.le
        have hfl : ⌊((x.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊ =
            ⌊((y.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊ :=
          congrArg Fin.val (congrFun hxy i)
        have habs := nat_floor_eq_imp_abs_sub_lt_one ha hb hfl
        have hsub : ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ -
            ((y.1 : Fin d → ℝ) i - (z i - m)) / ρ =
            ((x.1 : Fin d → ℝ) i - (y.1 : Fin d → ℝ) i) / ρ := by
          ring
        rw [hsub, abs_div, abs_of_pos hρ, div_lt_one hρ] at habs
        simpa [Real.norm_eq_abs] using habs
      exact hlt.not_ge hsep
    exact Finite.of_injective φ hφ_inj

/-- Explicit cardinality bound `#(Γ ∩ \overline{B_m}(z)) ≤ (2 m / ρ + 1) ^ d` for a uniformly
discrete subset `Γ : Set (Fin d → ℝ)`. -/
theorem card_toFinset_closedBall_le {d : ℕ} {Γ : Set (Fin d → ℝ)}
    {ρ : ℝ} (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (z : Fin d → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ((finite_closedBall_of_pairwise_le_norm hρ hΓ z m).toFinset.card : ℝ) ≤
      (2 * m / ρ + 1) ^ d := by
  let hfin := finite_closedBall_of_pairwise_le_norm hρ hΓ z m
  let : Fintype {x : Γ | ‖(x : Fin d → ℝ) - z‖ ≤ m} := hfin.fintype
  let M₀ : ℕ := ⌊2 * m / ρ⌋₊ + 1
  let φ : {x : Γ | ‖(x : Fin d → ℝ) - z‖ ≤ m} → (Fin d → Fin M₀) := fun x i ↦
    ⟨⌊((x.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊, by
      have hxi : |(x.1 : Fin d → ℝ) i - z i| ≤ m := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((x.1 : Fin d → ℝ) - z) i).trans x.2
      have hnum_le : ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ ≤ 2 * m / ρ := by
        rw [div_le_div_iff_of_pos_right hρ]
        linarith [(abs_le.1 hxi).2]
      exact Nat.lt_succ_of_le (Nat.floor_mono hnum_le)⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    have hneΓ : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hsep : ρ ≤ ‖(x.1 : Fin d → ℝ) - (y.1 : Fin d → ℝ)‖ :=
      hΓ x.1.2 y.1.2 (Subtype.coe_ne_coe.2 hneΓ)
    have hlt : ‖(x.1 : Fin d → ℝ) - (y.1 : Fin d → ℝ)‖ < ρ := by
      rw [pi_norm_lt_iff hρ]
      intro i
      have hxi : |(x.1 : Fin d → ℝ) i - z i| ≤ m := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((x.1 : Fin d → ℝ) - z) i).trans x.2
      have hyi : |(y.1 : Fin d → ℝ) i - z i| ≤ m := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm ((y.1 : Fin d → ℝ) - z) i).trans y.2
      have ha : 0 ≤ ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ :=
        div_nonneg (by linarith [(abs_le.1 hxi).1]) hρ.le
      have hb : 0 ≤ ((y.1 : Fin d → ℝ) i - (z i - m)) / ρ :=
        div_nonneg (by linarith [(abs_le.1 hyi).1]) hρ.le
      have hfl : ⌊((x.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊ =
          ⌊((y.1 : Fin d → ℝ) i - (z i - m)) / ρ⌋₊ :=
        congrArg Fin.val (congrFun hxy i)
      have habs := nat_floor_eq_imp_abs_sub_lt_one ha hb hfl
      have hsub : ((x.1 : Fin d → ℝ) i - (z i - m)) / ρ -
          ((y.1 : Fin d → ℝ) i - (z i - m)) / ρ =
          ((x.1 : Fin d → ℝ) i - (y.1 : Fin d → ℝ) i) / ρ := by
        ring
      rw [hsub, abs_div, abs_of_pos hρ, div_lt_one hρ] at habs
      simpa [Real.norm_eq_abs] using habs
    exact hlt.not_ge hsep
  have hcard : hfin.toFinset.card ≤ M₀ ^ d := by
    rw [Set.Finite.card_toFinset hfin]
    simpa [M₀] using Fintype.card_le_of_injective φ hφ_inj
  have hcast : (hfin.toFinset.card : ℝ) ≤ (M₀ : ℝ) ^ d := by
    exact_mod_cast hcard
  have hM₀_le : (M₀ : ℝ) ≤ 2 * m / ρ + 1 := by
    have hfl : (⌊2 * m / ρ⌋₊ : ℝ) ≤ 2 * m / ρ :=
      Nat.floor_le (div_nonneg (mul_nonneg zero_le_two hm) hρ.le)
    have hM₀_eq : (M₀ : ℝ) = (⌊2 * m / ρ⌋₊ : ℝ) + 1 := by
      dsimp only [M₀]
      rw [Nat.cast_add, Nat.cast_one]
    linarith
  exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le d)

/-- Finite subset of `Γ` consisting of all sites within supremum distance `m` of `x`. -/
def ballFinset {d : ℕ} {Γ : Set (Fin d → ℝ)}
    {ρ : ℝ} (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (x : Γ) (m : ℝ) : Finset Γ :=
  (finite_closedBall_of_pairwise_le_norm hρ hΓ (x : Fin d → ℝ) m).toFinset

lemma mem_ballFinset {d : ℕ} {Γ : Set (Fin d → ℝ)}
    {ρ : ℝ} (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (x y : Γ) (m : ℝ) :
    y ∈ ballFinset hρ hΓ x m ↔ ‖(y : Fin d → ℝ) - (x : Fin d → ℝ)‖ ≤ m := by
  simp [ballFinset]

end UniformlyDiscreteBalls

section FiniteRangeAndSchur

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Predicate asserting that `H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2` has hopping
range at most `m ≥ 0` under the supremum norm on `Fin d → ℝ`. -/
def HasHoppingRange {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ →
    ∀ v : ℋ, (lp.evalCLM ℂ (fun _ : Γ ↦ ℋ) 2 x) (H (lp.single 2 y v)) = 0

/-- Definitional unfolding of `lp.HasHoppingRange`. -/
theorem hasHoppingRange_def {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2) (m : ℝ) :
    HasHoppingRange H m = (0 ≤ m ∧ ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ →
      ∀ v : ℋ, (lp.evalCLM ℂ (fun _ : Γ ↦ ℋ) 2 x) (H (lp.single 2 y v)) = 0) := by
  rfl

/-- Characterization of `lp.HasHoppingRange` in terms of coordinate evaluation on singletons. -/
@[grind =]
theorem hasHoppingRange_iff {d : ℕ} {Γ : Set (Fin d → ℝ)} [DecidableEq Γ]
    {H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2} {m : ℝ} :
    HasHoppingRange H m ↔ 0 ≤ m ∧ ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ →
      ∀ v : ℋ, H (lp.single 2 y v) x = 0 := by
  rw [hasHoppingRange_def]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦ forall_congr' fun v ↦ ?_
  rw [lp.evalCLM_apply]
  refine iff_of_eq (congrArg (· = 0) (congrArg (fun s ↦ H s x) ?_))
  ext z
  by_cases hz : z = y <;> simp [hz]

/-- **Off-diagonal support vanishing**: if `H` has hopping range `m` and every point of `A` lies at
supremum distance strictly greater than `m` from every point outside `B`, then
`1_A ∘ H ∘ 1_{Bᶜ} = 0`. -/
theorem indicatorCLM_comp_comp_indicatorCLM_compl_eq_zero
    {d : ℕ} {Γ : Set (Fin d → ℝ)}
    {H : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2} {m : ℝ}
    (hH : HasHoppingRange H m) {A B : Set Γ}
    (hsep : ∀ x ∈ A, ∀ y ∉ B, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖) :
    indicatorCLM A ∘L H ∘L indicatorCLM Bᶜ = 0 := by
  classical
  let T : lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2 :=
    indicatorCLM A ∘L H ∘L indicatorCLM Bᶜ
  have hsingle : ∀ (y : Γ) (v : ℋ), T (lp.single 2 y v) = 0 := by
    intro y v
    ext x
    simp only [T, ContinuousLinearMap.coe_comp, Function.comp_apply, lp.coeFn_zero,
      Pi.zero_apply]
    by_cases hx : x ∈ A
    · rw [indicatorCLM_apply_of_mem _ hx]
      by_cases hy : y ∈ B
      · have hyc : y ∉ Bᶜ := Set.notMem_compl_iff.2 hy
        have hind : indicatorCLM Bᶜ (lp.single 2 y v) = 0 := by
          ext z
          by_cases hzy : z = y
          · subst hzy; simp [hyc]
          · simp [Pi.single_eq_of_ne hzy]
        rw [hind, map_zero, lp.coeFn_zero, Pi.zero_apply]
      · have hyc : y ∈ Bᶜ := hy
        have hind : indicatorCLM Bᶜ (lp.single 2 y v) = lp.single 2 y v := by
          ext z
          by_cases hzy : z = y
          · subst hzy; simp [hyc]
          · simp [Pi.single_eq_of_ne hzy]
        rw [hind]
        exact (hasHoppingRange_iff.1 hH).2 x y (hsep x hx y hy) v
    · rw [indicatorCLM_apply_of_notMem _ hx]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hsum : HasSum (fun y : Γ ↦ lp.single 2 y (ψ y)) ψ :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ψ
  have hsumT : HasSum (fun y : Γ ↦ T (lp.single 2 y (ψ y))) (T ψ) :=
    hsum.map T.toLinearMap T.continuous
  have hzero : (fun y : Γ ↦ T (lp.single 2 y (ψ y))) = 0 := by
    funext y
    exact hsingle y (ψ y)
  rw [hzero] at hsumT
  exact hsumT.unique hasSum_zero

lemma kernel_eq_zero_of_notMem_ballFinset {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    {x y : Γ} (hy : y ∉ ballFinset hρ hΓ x m) :
    K x y = 0 := by
  rw [mem_ballFinset, not_le, norm_sub_rev] at hy
  exact hK_range x y hy

lemma kernel_eq_zero_of_notMem_ballFinset_left {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    {x y : Γ} (hx : x ∉ ballFinset hρ hΓ y m) :
    K x y = 0 := by
  rw [mem_ballFinset, not_le] at hx
  exact hK_range x y hx

theorem kernel_schur_estimate {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    (ψ : lp (fun _ : Γ ↦ ℋ) 2) :
    Memℓp (fun x : Γ ↦ ∑' y : Γ, K x y (ψ y)) 2 ∧
      (∀ t : Finset Γ,
        ∑ x ∈ t, ‖∑' y : Γ, K x y (ψ y)‖ ^ 2 ≤
          (((2 * m / ρ + 1) ^ d * max M 0) * ‖ψ‖) ^ 2) := by
  classical
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hKM₀ : ∀ x y : Γ, ‖K x y‖ ≤ M₀ := fun x y ↦ (hK_bound x y).trans (le_max_left M 0)
  let B : ℝ := (2 * m / ρ + 1) ^ d * M₀
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (by positivity) d) hM₀
  have hrow_sum (x : Γ) : ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ ≤ B := by
    calc ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖
        ≤ ∑ _y ∈ ballFinset hρ hΓ x m, M₀ := Finset.sum_le_sum fun y _ ↦ hKM₀ x y
      _ = ((ballFinset hρ hΓ x m).card : ℝ) * M₀ := by simp
      _ ≤ (2 * m / ρ + 1) ^ d * M₀ :=
          mul_le_mul_of_nonneg_right (card_toFinset_closedBall_le hρ hΓ x.1 hm) hM₀
  have hcol_sum (y : Γ) (t : Finset Γ) : ∑ x ∈ t, ‖K x y‖ ≤ B := by
    have hsub : ∑ x ∈ t, ‖K x y‖ = ∑ x ∈ t ∩ ballFinset hρ hΓ y m, ‖K x y‖ := by
      rw [← Finset.sum_filter_of_ne (p := (· ∈ ballFinset hρ hΓ y m))
        (fun x _ hne ↦ by
          by_contra hx
          have h0 := kernel_eq_zero_of_notMem_ballFinset_left K hρ hΓ hK_range hx
          simp [h0] at hne),
        Finset.filter_mem_eq_inter]
    rw [hsub]
    calc ∑ x ∈ t ∩ ballFinset hρ hΓ y m, ‖K x y‖
        ≤ ∑ _x ∈ t ∩ ballFinset hρ hΓ y m, M₀ := Finset.sum_le_sum fun x _ ↦ hKM₀ x y
      _ = ((t ∩ ballFinset hρ hΓ y m).card : ℝ) * M₀ := by simp
      _ ≤ ((ballFinset hρ hΓ y m).card : ℝ) * M₀ := by
          gcongr
          exact Finset.inter_subset_right
      _ ≤ (2 * m / ρ + 1) ^ d * M₀ :=
          mul_le_mul_of_nonneg_right (card_toFinset_closedBall_le hρ hΓ y.1 hm) hM₀
  have hrow_sq (x : Γ) :
      ‖∑' y : Γ, K x y (ψ y)‖ ^ 2 ≤
        B * ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ ^ 2 := by
    have htsum : ∑' y : Γ, K x y (ψ y) = ∑ y ∈ ballFinset hρ hΓ x m, K x y (ψ y) := by
      refine tsum_eq_sum fun y hy ↦ ?_
      rw [kernel_eq_zero_of_notMem_ballFinset K hρ hΓ hK_range hy, zero_apply]
    rw [htsum]
    have htri : ‖∑ y ∈ ballFinset hρ hΓ x m, K x y (ψ y)‖ ≤
        ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      exact (K x y).le_opNorm (ψ y)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (ballFinset hρ hΓ x m)
      (fun y ↦ Real.sqrt ‖K x y‖) (fun y ↦ Real.sqrt ‖K x y‖ * ‖ψ y‖)
    have h1 : (∑ y ∈ ballFinset hρ hΓ x m, Real.sqrt ‖K x y‖ * (Real.sqrt ‖K x y‖ * ‖ψ y‖)) =
        ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h2 : (∑ y ∈ ballFinset hρ hΓ x m, Real.sqrt ‖K x y‖ ^ 2) =
        ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ :=
      Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (norm_nonneg _)
    have h3 : (∑ y ∈ ballFinset hρ hΓ x m, (Real.sqrt ‖K x y‖ * ‖ψ y‖) ^ 2) =
        ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [h1, h2, h3] at hcs
    have hsq : (∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖) ^ 2 ≤
        B * ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right (hrow_sum x)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)))
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hbound : ∀ t : Finset Γ,
      ∑ x ∈ t, ‖∑' y : Γ, K x y (ψ y)‖ ^ 2 ≤ (B * ‖ψ‖) ^ 2 := by
    intro t
    let F : Finset Γ := t.biUnion (fun x ↦ ballFinset hρ hΓ x m)
    have hsub : ∀ x ∈ t, ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ ^ 2 ≤
        ∑ y ∈ F, ‖K x y‖ * ‖ψ y‖ ^ 2 := by
      intro x hx
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_biUnion_of_mem (fun x ↦ ballFinset hρ hΓ x m) hx)
        fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)
    calc ∑ x ∈ t, ‖∑' y : Γ, K x y (ψ y)‖ ^ 2
        ≤ ∑ x ∈ t, B * ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖ * ‖ψ y‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ hrow_sq x
      _ ≤ ∑ x ∈ t, B * ∑ y ∈ F, ‖K x y‖ * ‖ψ y‖ ^ 2 :=
          Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hsub x hx) hB
      _ = B * ∑ x ∈ t, ∑ y ∈ F, ‖K x y‖ * ‖ψ y‖ ^ 2 := (Finset.mul_sum ..).symm
      _ = B * ∑ y ∈ F, ∑ x ∈ t, ‖K x y‖ * ‖ψ y‖ ^ 2 := by rw [Finset.sum_comm]
      _ = B * ∑ y ∈ F, (∑ x ∈ t, ‖K x y‖) * ‖ψ y‖ ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).symm
      _ ≤ B * ∑ y ∈ F, B * ‖ψ y‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) hB
          exact mul_le_mul_of_nonneg_right (hcol_sum y t) (sq_nonneg _)
      _ = B * (B * ∑ y ∈ F, ‖ψ y‖ ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ B * (B * ‖ψ‖ ^ 2) := by
          gcongr
          exact ((summable_norm_sq ψ).sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans_eq
            (tsum_norm_sq ψ)
      _ = (B * ‖ψ‖) ^ 2 := by ring
  refine ⟨memℓp_gen' (C := (B * ‖ψ‖) ^ 2) fun t ↦ ?_, hbound⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbound t

lemma finiteRangeKernelCLM_summable {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    (ψ : lp (fun _ : Γ ↦ ℋ) 2) (x : Γ) :
    Summable fun y : Γ ↦ K x y (ψ y) := by
  refine summable_of_ne_finset_zero (s := ballFinset hρ hΓ x m) fun y hy ↦ ?_
  rw [kernel_eq_zero_of_notMem_ballFinset K hρ hΓ hK_range hy, zero_apply]

/-- Bounded finite-range operator on `lp (fun _ : Γ ↦ ℋ) 2` associated to a uniformly bounded
finite-range operator kernel `K : Γ → Γ → (ℋ →L[ℂ] ℋ)` on a uniformly discrete set `Γ`,
constructed via Schur's test. -/
def finiteRangeKernelCLM {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0) :
    lp (fun _ : Γ ↦ ℋ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℋ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun x ↦ ∑' y : Γ, K x y (ψ y),
          (kernel_schur_estimate K hρ hΓ hm hK_bound hK_range ψ).1⟩
      map_add' := fun ψ φ ↦ by
        ext x
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
        exact (finiteRangeKernelCLM_summable K hρ hΓ hK_range ψ x).tsum_add
          (finiteRangeKernelCLM_summable K hρ hΓ hK_range φ x)
      map_smul' := fun c ψ ↦ by
        ext x
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact (finiteRangeKernelCLM_summable K hρ hΓ hK_range ψ x).tsum_const_smul c }
    ((2 * m / ρ + 1) ^ d * max M 0) fun ψ ↦ by
      have hB : 0 ≤ (2 * m / ρ + 1) ^ d * max M 0 :=
        mul_nonneg (pow_nonneg (by positivity) d) (le_max_right M 0)
      refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hB (norm_nonneg ψ)) fun t ↦ ?_
      change ∑ x ∈ t, ‖∑' y : Γ, K x y (ψ y)‖ ^ (2 : ℝ≥0∞).toReal ≤
        (((2 * m / ρ + 1) ^ d * max M 0) * ‖ψ‖) ^ (2 : ℝ≥0∞).toReal
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (kernel_schur_estimate K hρ hΓ hm hK_bound hK_range ψ).2 t

/-- Coordinate evaluation of `lp.finiteRangeKernelCLM`. -/
theorem finiteRangeKernelCLM_apply {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    (ψ : lp (fun _ : Γ ↦ ℋ) 2) (x : Γ) :
    finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range ψ x = ∑' y : Γ, K x y (ψ y) := by
  rfl

/-- Action of `lp.finiteRangeKernelCLM` on single-site vectors `lp.single 2 y v`. -/
@[simp]
theorem finiteRangeKernelCLM_single {d : ℕ} {Γ : Set (Fin d → ℝ)} [DecidableEq Γ]
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    (x y : Γ) (v : ℋ) :
    finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range (lp.single 2 y v) x = K x y v := by
  rw [finiteRangeKernelCLM_apply, tsum_eq_sum (s := {y}) fun z hz ↦ by
    rw [lp.single_apply_ne (E := fun _ : Γ ↦ ℋ) 2 y v (Finset.mem_singleton.not.1 hz), map_zero]]
  simp

/-- Schur operator-norm bound for `lp.finiteRangeKernelCLM`. -/
theorem norm_finiteRangeKernelCLM_le {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0) :
    ‖finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range‖ ≤ (2 * m / ρ + 1) ^ d * max M 0 := by
  have hB : 0 ≤ (2 * m / ρ + 1) ^ d * max M 0 :=
    mul_nonneg (pow_nonneg (by positivity) d) (le_max_right M 0)
  exact LinearMap.mkContinuous_norm_le _ hB _

/-- Schur operator-norm bound for `lp.finiteRangeKernelCLM` when `0 ≤ M`. -/
theorem norm_finiteRangeKernelCLM_le_of_nonneg {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0) :
    ‖finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range‖ ≤ (2 * m / ρ + 1) ^ d * M := by
  simpa [max_eq_left hM] using norm_finiteRangeKernelCLM_le K hρ hΓ hm hK_bound hK_range

/-- `lp.finiteRangeKernelCLM` has hopping range `m`. -/
theorem hasHoppingRange_finiteRangeKernelCLM {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0) :
    HasHoppingRange (finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range) m := by
  classical
  refine (hasHoppingRange_iff).2 ⟨hm, fun x y hxy v ↦ ?_⟩
  rw [finiteRangeKernelCLM_single K hρ hΓ hm hK_bound hK_range x y v,
    hK_range x y hxy, zero_apply]

/-- A Hermitian finite-range kernel `K` (`(K x y)† = K y x`) induces a self-adjoint operator
`lp.finiteRangeKernelCLM`. -/
theorem isSelfAdjoint_finiteRangeKernelCLM [CompleteSpace ℋ] {d : ℕ} {Γ : Set (Fin d → ℝ)}
    (K : Γ → Γ → (ℋ →L[ℂ] ℋ)) {ρ m M : ℝ}
    (hρ : 0 < ρ) (hΓ : Γ.Pairwise fun x y ↦ ρ ≤ ‖x - y‖)
    (hm : 0 ≤ m) (hK_bound : ∀ x y : Γ, ‖K x y‖ ≤ M)
    (hK_range : ∀ x y : Γ, m < ‖(x : Fin d → ℝ) - (y : Fin d → ℝ)‖ → K x y = 0)
    (hK_adj : ∀ x y : Γ, ContinuousLinearMap.adjoint (K x y) = K y x) :
    IsSelfAdjoint (finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range) := by
  classical
  let T := finiteRangeKernelCLM K hρ hΓ hm hK_bound hK_range
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ
  have hrow_u (x : Γ) : Summable fun y : Γ ↦ K x y (u y) :=
    finiteRangeKernelCLM_summable K hρ hΓ hK_range u x
  have hrow_v (y : Γ) : Summable fun x : Γ ↦ K y x (v x) :=
    finiteRangeKernelCLM_summable K hρ hΓ hK_range v y
  have hleft : ⟪T u, v⟫_ℂ = ∑' x : Γ, ∑' y : Γ, ⟪K x y (u y), v x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [finiteRangeKernelCLM_apply]
    exact ContinuousLinearMap.map_tsum ((innerSL ℂ).flip (v x)) (hrow_u x)
  have hright : ⟪u, T v⟫_ℂ = ∑' y : Γ, ∑' x : Γ, ⟪u y, K y x (v x)⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun y ↦ ?_
    rw [finiteRangeKernelCLM_apply]
    exact ContinuousLinearMap.map_tsum (innerSL ℂ (u y)) (hrow_v y)
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hKM₀ : ∀ x y : Γ, ‖K x y‖ ≤ M₀ := fun x y ↦ (hK_bound x y).trans (le_max_left M 0)
  let B : ℝ := (2 * m / ρ + 1) ^ d * M₀
  have hsum_prod_u : Summable fun p : Γ × Γ ↦ ‖K p.1 p.2‖ * ‖u p.2‖ ^ 2 := by
    have hs : Summable fun q : Γ × Γ ↦ ‖K q.2 q.1‖ * ‖u q.1‖ ^ 2 := by
      rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)]
      refine ⟨fun y ↦ summable_of_ne_finset_zero (s := ballFinset hρ hΓ y m) fun x hx ↦ ?_, ?_⟩
      · have h0 := kernel_eq_zero_of_notMem_ballFinset_left K hρ hΓ hK_range hx
        simp [h0]
      · refine Summable.of_nonneg_of_le
          (fun y ↦ tsum_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
          (fun y ↦ ?_) ((summable_norm_sq u).mul_left B)
        have hts : (∑' x : Γ, ‖K x y‖ * ‖u y‖ ^ 2) =
            (∑ x ∈ ballFinset hρ hΓ y m, ‖K x y‖) * ‖u y‖ ^ 2 := by
          rw [tsum_mul_right]
          congr 1
          refine tsum_eq_sum fun x hx ↦ ?_
          have h0 := kernel_eq_zero_of_notMem_ballFinset_left K hρ hΓ hK_range hx
          simp [h0]
        rw [hts]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        calc ∑ x ∈ ballFinset hρ hΓ y m, ‖K x y‖
            ≤ ∑ _x ∈ ballFinset hρ hΓ y m, M₀ := Finset.sum_le_sum fun x _ ↦ hKM₀ x y
          _ = ((ballFinset hρ hΓ y m).card : ℝ) * M₀ := by simp
          _ ≤ B := mul_le_mul_of_nonneg_right (card_toFinset_closedBall_le hρ hΓ y.1 hm) hM₀
    exact (Equiv.prodComm Γ Γ).summable_iff.1 hs
  have hsum_prod_v : Summable fun p : Γ × Γ ↦ ‖K p.1 p.2‖ * ‖v p.1‖ ^ 2 := by
    rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _)]
    refine ⟨fun x ↦ summable_of_ne_finset_zero (s := ballFinset hρ hΓ x m) fun y hy ↦ ?_, ?_⟩
    · have h0 := kernel_eq_zero_of_notMem_ballFinset K hρ hΓ hK_range hy
      simp [h0]
    · refine Summable.of_nonneg_of_le
        (fun x ↦ tsum_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (fun x ↦ ?_) ((summable_norm_sq v).mul_left B)
      have hts : (∑' y : Γ, ‖K x y‖ * ‖v x‖ ^ 2) =
          (∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖) * ‖v x‖ ^ 2 := by
        rw [tsum_mul_right]
        congr 1
        refine tsum_eq_sum fun y hy ↦ ?_
        have h0 := kernel_eq_zero_of_notMem_ballFinset K hρ hΓ hK_range hy
        simp [h0]
      rw [hts]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc ∑ y ∈ ballFinset hρ hΓ x m, ‖K x y‖
          ≤ ∑ _y ∈ ballFinset hρ hΓ x m, M₀ := Finset.sum_le_sum fun y _ ↦ hKM₀ x y
        _ = ((ballFinset hρ hΓ x m).card : ℝ) * M₀ := by simp
        _ ≤ B := mul_le_mul_of_nonneg_right (card_toFinset_closedBall_le hρ hΓ x.1 hm) hM₀
  have hsum_inner : Summable fun p : Γ × Γ ↦ ⟪K p.1 p.2 (u p.2), v p.1⟫_ℂ := by
    refine Summable.of_norm_bounded ((hsum_prod_u.add hsum_prod_v).mul_left (1 / 2 : ℝ))
      fun ⟨x, y⟩ ↦ ?_
    have h1 : ‖⟪K x y (u y), v x⟫_ℂ‖ ≤ ‖K x y‖ * (‖u y‖ * ‖v x‖) := by
      calc ‖⟪K x y (u y), v x⟫_ℂ‖
          ≤ ‖K x y (u y)‖ * ‖v x‖ := norm_inner_le_norm _ _
        _ ≤ (‖K x y‖ * ‖u y‖) * ‖v x‖ :=
            mul_le_mul_of_nonneg_right ((K x y).le_opNorm _) (norm_nonneg _)
        _ = ‖K x y‖ * (‖u y‖ * ‖v x‖) := mul_assoc _ _ _
    have h2 : ‖u y‖ * ‖v x‖ ≤ (1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖v x‖ ^ 2) := by
      have hsq : 0 ≤ (‖u y‖ - ‖v x‖) ^ 2 := sq_nonneg _
      linarith
    calc ‖⟪K x y (u y), v x⟫_ℂ‖
        ≤ ‖K x y‖ * ((1 / 2 : ℝ) * (‖u y‖ ^ 2 + ‖v x‖ ^ 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (1 / 2 : ℝ) * (‖K x y‖ * ‖u y‖ ^ 2 + ‖K x y‖ * ‖v x‖ ^ 2) := by ring
  have hcomm : (∑' x : Γ, ∑' y : Γ, ⟪K x y (u y), v x⟫_ℂ) =
      ∑' y : Γ, ∑' x : Γ, ⟪K x y (u y), v x⟫_ℂ :=
    (Summable.tsum_comm (f := fun x y ↦ ⟪K x y (u y), v x⟫_ℂ) hsum_inner).symm
  refine hleft.trans (hcomm.trans ?_)
  rw [hright]
  refine tsum_congr fun y ↦ tsum_congr fun x ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, hK_adj x y]

end FiniteRangeAndSchur

end lp

end PaperLib
