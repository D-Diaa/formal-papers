module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace

/-!
# Minimal Associated Sequence Space and Complemented Dilation of Schauder Frames

This module develops the Casazza–Han–Larson minimal associated Banach sequence space
$\mathcal{U}(f)$ (`PaperLib.NormedSpace.ConvergentSeriesSpace`) of a nonvanishing sequence
`f : ℕ → E` in a normed or Banach space `E`, together with its BK/AK structure, canonical
monotone `SchauderBasis`, bounded synthesis and analysis operators for a Schauder frame
`(f, fDual)`, topological direct-sum complement
$\mathcal{U}(f) = \Gamma(E) \oplus \ker \widetilde{\Theta}$, dilation recovery of `f` from the
canonical unit vectors, and complemented embedding of any infinite-dimensional Banach space
admitting a Schauder frame into a Banach space with a `SchauderBasis`.

## Main definitions

* `PaperLib.NormedSpace.MemConvergentSeriesSeq`: predicate that `∑ i, γ i • f i` converges.
* `PaperLib.NormedSpace.convergentSeriesSubmodule`: linear subspace of convergent-series scalar
  sequences.
* `PaperLib.NormedSpace.ConvergentSeriesSpace`: minimal associated Banach sequence space
  $\mathcal{U}(f)$ under the supremum partial-sum norm.
* `PaperLib.NormedSpace.convergentSeriesToSeqLM`: canonical linear injection into `ℕ → 𝕜`.
* `PaperLib.NormedSpace.convergentSeriesUnitVec`: canonical unit vectors in $\mathcal{U}(f)$.
* `PaperLib.NormedSpace.convergentSeriesSchauderBasis`: monotone Schauder basis of
  $\mathcal{U}(f)$.
* `PaperLib.NormedSpace.seriesSynthesisCLM`: bounded synthesis operator
  $\widetilde{\Theta} : \mathcal{U}(f) \to E$.
* `PaperLib.NormedSpace.seriesAnalysisCLM`: bounded analysis operator
  $\Gamma : E \to \mathcal{U}(f)$.
* `PaperLib.NormedSpace.seriesAnalysisRangeEquiv`: continuous linear equivalence
  $E \simeq_L \Gamma(E)$.
* `PaperLib.NormedSpace.seriesRangeProjCLM`: continuous projection
  $V : \mathcal{U}(f) \to \Gamma(E)$.
* `PaperLib.NormedSpace.dupLpTwoVec`, `PaperLib.NormedSpace.dupLpTwoDual`: duplicated
  $\ell^2(\mathbb{N})$ frame witness with nontrivial synthesis kernel.

## Main results

* `PaperLib.NormedSpace.norm_coord_le`: explicit coordinate bound in $\mathcal{U}(f)$.
* `PaperLib.NormedSpace.isBKSpace_convergentSeriesSpace`,
  `PaperLib.NormedSpace.instCompleteSpaceConvergentSeriesSpace`,
  `PaperLib.NormedSpace.isAKSpace_convergentSeriesSpace`: completeness, BK-space, and AK-space
  structure of $\mathcal{U}(f)$.
* `PaperLib.NormedSpace.opNorm_convergentSeriesSchauderBasis_proj_eq`,
  `PaperLib.NormedSpace.monotone_norm_convergentSeriesSchauderBasis_proj`: monotonicity and unit
  operator norms of the canonical basis projections on $\mathcal{U}(f)$.
* `PaperLib.NormedSpace.opNorm_seriesSynthesisCLM_le`,
  `PaperLib.NormedSpace.opNorm_seriesSynthesisCLM_eq`,
  `PaperLib.NormedSpace.norm_le_norm_seriesAnalysisCLM`,
  `PaperLib.NormedSpace.norm_seriesAnalysisCLM_le`: frame and synthesis norm bounds.
* `PaperLib.NormedSpace.seriesSynthesisCLM_comp_seriesAnalysisCLM`,
  `PaperLib.NormedSpace.isCompl_range_seriesAnalysisCLM_ker_seriesSynthesisCLM`: left inverse
  and topological direct-sum complement
  $\mathcal{U}(f) = \Gamma(E) \oplus \ker \widetilde{\Theta}$.
* `PaperLib.NormedSpace.seriesAnalysisRangeEquiv_symm_seriesRangeProjCLM_unitVec`: dilation
  recovery formula $\Gamma^{-1}(V(e_k)) = f_k$.
* `PaperLib.NormedSpace.IsSchauderFrame.exists_ne_zero_subseq`,
  `PaperLib.NormedSpace.IsSchauderFrame.exists_complemented_schauderBasis`: Casazza–Han–Larson
  complemented basis dilation for infinite-dimensional Banach spaces with a Schauder frame.
* `PaperLib.NormedSpace.not_memConvergentSeriesSeq_constOneSeq`,
  `PaperLib.NormedSpace.isSchauderFrame_dupLpTwo`,
  `PaperLib.NormedSpace.ker_seriesSynthesisCLM_dupLpTwo_ne_bot`: non-membership benchmark and
  nontrivial synthesis kernel witness.

## References

* Peter G. Casazza, Deguang Han, and David R. Larson, *Frames for Banach spaces*, Contemporary
  Mathematics 247 (1999), 149–182, `doi:10.1090/conm/247/03801`.
* Karlheinz Gröchenig, *Describing functions: Atomic decompositions versus frames*, Monatshefte
  für Mathematik 112 (1991), no. 1, 1–42, `doi:10.1007/bf01321715`.
* Ole Christensen, *Frames and Bases*, Birkhäuser, 2008, `doi:10.1007/978-0-8176-4678-3`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-! ### Section 1: Convergent series scalar sequences -/

section ConvergentSeriesSeq

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Scalar sequence `γ : ℕ → 𝕜` whose vector-valued series `∑ i, γ i • f i` converges
conditionally in `E` along initial partial sums `Finset.range n`. -/
def MemConvergentSeriesSeq (f : ℕ → E) (γ : ℕ → 𝕜) : Prop :=
  ∃ s : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, γ i • f i) atTop (𝓝 s)

variable {𝕜}

lemma memConvergentSeriesSeq_def (f : ℕ → E) (γ : ℕ → 𝕜) :
    MemConvergentSeriesSeq 𝕜 f γ ↔
      ∃ s : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, γ i • f i) atTop (𝓝 s) := Iff.rfl

lemma memConvergentSeriesSeq_iff {f : ℕ → E} {γ : ℕ → 𝕜} :
    MemConvergentSeriesSeq 𝕜 f γ ↔
      ∃ s : E, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, γ i • f i) atTop (𝓝 s) := Iff.rfl

/-- The zero scalar sequence gives a convergent series with sum `0`. -/
theorem MemConvergentSeriesSeq.zero (f : ℕ → E) : MemConvergentSeriesSeq 𝕜 f 0 := ⟨0, by simp⟩

/-- Convergent series scalar sequences are closed under pointwise addition. -/
theorem MemConvergentSeriesSeq.add {f : ℕ → E} {γ₁ γ₂ : ℕ → 𝕜}
    (h₁ : MemConvergentSeriesSeq 𝕜 f γ₁) (h₂ : MemConvergentSeriesSeq 𝕜 f γ₂) :
    MemConvergentSeriesSeq 𝕜 f (γ₁ + γ₂) := by
  obtain ⟨s₁, hs₁⟩ := h₁; obtain ⟨s₂, hs₂⟩ := h₂
  refine ⟨s₁ + s₂, (hs₁.add hs₂).congr fun _ ↦ ?_⟩
  simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Convergent series scalar sequences are closed under negation. -/
theorem MemConvergentSeriesSeq.neg {f : ℕ → E} {γ : ℕ → 𝕜}
    (h : MemConvergentSeriesSeq 𝕜 f γ) : MemConvergentSeriesSeq 𝕜 f (-γ) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨-s, hs.neg.congr fun _ ↦ by simp [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]⟩

/-- Convergent series scalar sequences are closed under subtraction. -/
theorem MemConvergentSeriesSeq.sub {f : ℕ → E} {γ₁ γ₂ : ℕ → 𝕜}
    (h₁ : MemConvergentSeriesSeq 𝕜 f γ₁) (h₂ : MemConvergentSeriesSeq 𝕜 f γ₂) :
    MemConvergentSeriesSeq 𝕜 f (γ₁ - γ₂) := sub_eq_add_neg γ₁ γ₂ ▸ h₁.add h₂.neg

/-- Convergent series scalar sequences are closed under scalar multiplication. -/
theorem MemConvergentSeriesSeq.smul {f : ℕ → E} (c : 𝕜) {γ : ℕ → 𝕜}
    (h : MemConvergentSeriesSeq 𝕜 f γ) : MemConvergentSeriesSeq 𝕜 f (c • γ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨c • s, (hs.const_smul c).congr fun n ↦ ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (γ i) (f i)).symm

/-- Exact partial-sum evaluation for the `k`-th unit sequence `SequenceSpace.unitSeq k`. -/
theorem sum_range_unitSeq_smul (f : ℕ → E) (k n : ℕ) :
    ∑ i ∈ Finset.range n, (SequenceSpace.unitSeq k : ℕ → 𝕜) i • f i =
      if k < n then f k else 0 := by
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [SequenceSpace.unitSeq_ne hik]
    · intro hk; exact (hk (Finset.mem_range.mpr hkn)).elim
  · rw [ite_eq_right hkn]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [SequenceSpace.unitSeq_ne fun h : i = k ↦ hkn (h ▸ Finset.mem_range.mp hi)]

/-- The partial sums of `SequenceSpace.unitSeq k` against `f` converge to `f k`. -/
theorem tendsto_sum_unitSeq_smul (f : ℕ → E) (k : ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (SequenceSpace.unitSeq k : ℕ → 𝕜) i • f i)
      atTop (𝓝 (f k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [sum_range_unitSeq_smul, ite_eq_left hn]

/-- Every standard unit coordinate sequence belongs to `MemConvergentSeriesSeq 𝕜 f`. -/
theorem MemConvergentSeriesSeq.unitSeq (f : ℕ → E) (k : ℕ) :
    MemConvergentSeriesSeq 𝕜 f (SequenceSpace.unitSeq k) := ⟨f k, tendsto_sum_unitSeq_smul f k⟩

/-- The partial-sum norms of any sequence in `MemConvergentSeriesSeq 𝕜 f` are bounded above. -/
theorem MemConvergentSeriesSeq.bddAbove_partialSum_norm {f : ℕ → E} {γ : ℕ → 𝕜}
    (hγ : MemConvergentSeriesSeq 𝕜 f γ) :
    BddAbove (Set.range fun n ↦ ‖∑ i ∈ Finset.range n, γ i • f i‖) := by
  obtain ⟨s, hs⟩ := hγ
  exact (Metric.isBounded_range_of_tendsto _ hs.norm).bddAbove

/-- Individual terms `γ n • f n` tend to `0` for any sequence in `MemConvergentSeriesSeq 𝕜 f`. -/
theorem MemConvergentSeriesSeq.tendsto_smul_zero {f : ℕ → E} {γ : ℕ → 𝕜}
    (hγ : MemConvergentSeriesSeq 𝕜 f γ) :
    Tendsto (fun n ↦ γ n • f n) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := hγ
  simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using
    (hs.comp (tendsto_add_atTop_nat 1)).sub hs

variable (𝕜) in
/-- Linear subspace `{γ : ℕ → 𝕜 | MemConvergentSeriesSeq 𝕜 f γ}` of scalar sequences whose
partial sums against `f` converge in `E`. -/
def convergentSeriesSubmodule (f : ℕ → E) : Submodule 𝕜 (ℕ → 𝕜) where
  carrier := {γ | MemConvergentSeriesSeq 𝕜 f γ}
  zero_mem' := MemConvergentSeriesSeq.zero f
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

@[simp, grind =]
lemma mem_convergentSeriesSubmodule_iff {f : ℕ → E} {γ : ℕ → 𝕜} :
    γ ∈ convergentSeriesSubmodule 𝕜 f ↔ MemConvergentSeriesSeq 𝕜 f γ := Iff.rfl

end ConvergentSeriesSeq

/-! ### Section 2: Minimal Banach sequence space `ConvergentSeriesSpace` -/

section ConvergentSeriesSpace

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- The Casazza–Han–Larson minimal associated Banach sequence space $\mathcal{U}(f)$ of a
nonvanishing sequence `f : ℕ → E`, consisting of scalar sequences `γ` for which `∑ i, γ i • f i`
converges in `E`, endowed with the partial-sum supremum norm
`‖γ‖ = ⨆ n, ‖∑ i ∈ Finset.range n, γ.1 i • f i‖`. -/
@[expose]
def ConvergentSeriesSpace (f : ℕ → E) (_hf : ∀ i, f i ≠ 0) : Type _ :=
  convergentSeriesSubmodule 𝕜 f

section AlgebraAndNorm

variable {𝕜} {f : ℕ → E} {hf : ∀ i, f i ≠ 0}

/-- Additive group structure on `ConvergentSeriesSpace 𝕜 f hf` inherited from
`convergentSeriesSubmodule 𝕜 f`. -/
instance instAddCommGroupConvergentSeriesSpace : AddCommGroup (ConvergentSeriesSpace 𝕜 f hf) :=
  inferInstanceAs (AddCommGroup (convergentSeriesSubmodule 𝕜 f))

/-- `Module 𝕜` structure on `ConvergentSeriesSpace 𝕜 f hf` inherited from
`convergentSeriesSubmodule 𝕜 f`. -/
instance instModuleConvergentSeriesSpace : Module 𝕜 (ConvergentSeriesSpace 𝕜 f hf) :=
  inferInstanceAs (Module 𝕜 (convergentSeriesSubmodule 𝕜 f))

@[ext]
theorem ConvergentSeriesSpace.ext {γ₁ γ₂ : ConvergentSeriesSpace 𝕜 f hf}
    (h : ∀ k, γ₁.1 k = γ₂.1 k) : γ₁ = γ₂ := Subtype.ext (funext h)

@[simp] lemma ConvergentSeriesSpace.coe_zero : (0 : ConvergentSeriesSpace 𝕜 f hf).1 = 0 := by rfl

@[simp] lemma ConvergentSeriesSpace.coe_add (γ₁ γ₂ : ConvergentSeriesSpace 𝕜 f hf) :
    (γ₁ + γ₂).1 = γ₁.1 + γ₂.1 := by rfl

@[simp] lemma ConvergentSeriesSpace.coe_neg (γ : ConvergentSeriesSpace 𝕜 f hf) :
    (-γ).1 = -γ.1 := by rfl

@[simp] lemma ConvergentSeriesSpace.coe_sub (γ₁ γ₂ : ConvergentSeriesSpace 𝕜 f hf) :
    (γ₁ - γ₂).1 = γ₁.1 - γ₂.1 := by rfl

@[simp] lemma ConvergentSeriesSpace.coe_smul (c : 𝕜) (γ : ConvergentSeriesSpace 𝕜 f hf) :
    (c • γ).1 = c • γ.1 := by rfl

lemma ConvergentSeriesSpace.coe_sum {ι : Type*} (s : Finset ι)
    (g : ι → ConvergentSeriesSpace 𝕜 f hf) :
    (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 := (convergentSeriesSubmodule 𝕜 f).coe_sum g s

variable (𝕜 f hf) in
/-- Canonical linear injection `ConvergentSeriesSpace 𝕜 f hf →ₗ[𝕜] (ℕ → 𝕜)`. -/
def convergentSeriesToSeqLM : ConvergentSeriesSpace 𝕜 f hf →ₗ[𝕜] (ℕ → 𝕜) :=
  (convergentSeriesSubmodule 𝕜 f).subtype

lemma convergentSeriesToSeqLM_def :
    convergentSeriesToSeqLM 𝕜 f hf = (convergentSeriesSubmodule 𝕜 f).subtype := by rfl

@[simp, grind =]
lemma convergentSeriesToSeqLM_apply (γ : ConvergentSeriesSpace 𝕜 f hf) :
    convergentSeriesToSeqLM 𝕜 f hf γ = γ.1 := by rfl

/-- Partial-sum supremum norm `‖γ‖ = ⨆ n : ℕ, ‖∑ i ∈ Finset.range n, γ.1 i • f i‖` on
`ConvergentSeriesSpace 𝕜 f hf`. -/
noncomputable instance instNormConvergentSeriesSpace : Norm (ConvergentSeriesSpace 𝕜 f hf) where
  norm γ := ⨆ n : ℕ, ‖∑ i ∈ Finset.range n, γ.1 i • f i‖

/-- Definitional unfolding of the norm on `ConvergentSeriesSpace 𝕜 f hf`. -/
theorem norm_convergentSeriesSpace_def (γ : ConvergentSeriesSpace 𝕜 f hf) :
    ‖γ‖ = ⨆ n : ℕ, ‖∑ i ∈ Finset.range n, γ.1 i • f i‖ := by rfl

/-- Every partial sum `∑ i ∈ Finset.range n, γ.1 i • f i` has norm at most `‖γ‖`. -/
theorem norm_sum_range_le_norm (γ : ConvergentSeriesSpace 𝕜 f hf) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, γ.1 i • f i‖ ≤ ‖γ‖ :=
  le_ciSup γ.2.bddAbove_partialSum_norm n

/-- The supremum norm over all `n : ℕ` coincides with the supremum over nonempty partial sums
`n + 1` ($\sup_{1 \le k < \infty} \|\sum_{i=1}^k \gamma_i f_i\|$). -/
theorem norm_convergentSeriesSpace_eq_iSup_succ (γ : ConvergentSeriesSpace 𝕜 f hf) :
    ‖γ‖ = ⨆ n : ℕ, ‖∑ i ∈ Finset.range (n + 1), γ.1 i • f i‖ := by
  have hbdd := γ.2.bddAbove_partialSum_norm
  have hbdd_succ : BddAbove (Set.range fun n ↦ ‖∑ i ∈ Finset.range (n + 1), γ.1 i • f i‖) := by
    obtain ⟨C, hC⟩ := hbdd; exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨n + 1, rfl⟩⟩
  refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ le_ciSup hbdd (n + 1))
  cases n with
  | zero =>
    simpa using Real.iSup_nonneg fun m : ℕ ↦ norm_nonneg (∑ i ∈ Finset.range (m + 1), γ.1 i • f i)
  | succ m => exact le_ciSup hbdd_succ m

/-- Coordinate-vector norm bound `‖γ.1 k‖ * ‖f k‖ ≤ 2 * ‖γ‖` in `ConvergentSeriesSpace`. -/
theorem norm_coord_mul_norm_le (γ : ConvergentSeriesSpace 𝕜 f hf) (k : ℕ) :
    ‖γ.1 k‖ * ‖f k‖ ≤ 2 * ‖γ‖ := by
  have hdiff : γ.1 k • f k =
      (∑ i ∈ Finset.range (k + 1), γ.1 i • f i) - ∑ i ∈ Finset.range k, γ.1 i • f i := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  calc ‖γ.1 k‖ * ‖f k‖
      = ‖γ.1 k • f k‖ := (norm_smul (γ.1 k) (f k)).symm
    _ ≤ ‖∑ i ∈ Finset.range (k + 1), γ.1 i • f i‖ + ‖∑ i ∈ Finset.range k, γ.1 i • f i‖ := by
        rw [hdiff]; exact norm_sub_le _ _
    _ ≤ ‖γ‖ + ‖γ‖ := add_le_add (norm_sum_range_le_norm γ (k + 1)) (norm_sum_range_le_norm γ k)
    _ = 2 * ‖γ‖ := (two_mul ‖γ‖).symm

/-- Explicit coordinate bound `‖γ.1 k‖ ≤ (2 / ‖f k‖) * ‖γ‖` in `ConvergentSeriesSpace`. -/
theorem norm_coord_le (γ : ConvergentSeriesSpace 𝕜 f hf) (k : ℕ) :
    ‖γ.1 k‖ ≤ (2 / ‖f k‖) * ‖γ‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (hf k))]
  exact norm_coord_mul_norm_le γ k

/-- `NormedAddCommGroup` structure on `ConvergentSeriesSpace 𝕜 f hf`. -/
noncomputable instance instNormedAddCommGroupConvergentSeriesSpace :
    NormedAddCommGroup (ConvergentSeriesSpace 𝕜 f hf) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by simp [norm_convergentSeriesSpace_def]
      neg' := fun γ ↦ by
        simp only [norm_convergentSeriesSpace_def, ConvergentSeriesSpace.coe_neg, Pi.neg_apply,
          neg_smul, Finset.sum_neg_distrib, norm_neg]
      add_le' := fun γ₁ γ₂ ↦ ciSup_le fun n ↦ by
        have hsum : (∑ i ∈ Finset.range n, (γ₁ + γ₂).1 i • f i) =
            (∑ i ∈ Finset.range n, γ₁.1 i • f i) + ∑ i ∈ Finset.range n, γ₂.1 i • f i := by
          simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [hsum]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_sum_range_le_norm γ₁ n) (norm_sum_range_le_norm γ₂ n))
      eq_zero_of_map_eq_zero' := fun γ h0 ↦ by
        ext k
        exact norm_le_zero_iff.mp (by simpa [h0] using norm_coord_le γ k) }

/-- `NormedSpace 𝕜` structure on `ConvergentSeriesSpace 𝕜 f hf`. -/
noncomputable instance instNormedSpaceConvergentSeriesSpace :
    NormedSpace 𝕜 (ConvergentSeriesSpace 𝕜 f hf) where
  norm_smul_le c γ := ciSup_le fun n ↦ by
    have hsum : (∑ i ∈ Finset.range n, (c • γ).1 i • f i) =
        c • ∑ i ∈ Finset.range n, γ.1 i • f i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul c (γ.1 i) (f i)
    rw [hsum, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sum_range_le_norm γ n) (norm_nonneg c)

/-- An upper bound `C` on all partial-sum norms bounds `‖γ‖`. -/
theorem norm_convergentSeriesSpace_le {γ : ConvergentSeriesSpace 𝕜 f hf} {C : ℝ}
    (hC : ∀ n, ‖∑ i ∈ Finset.range n, γ.1 i • f i‖ ≤ C) : ‖γ‖ ≤ C := ciSup_le hC

variable (𝕜 f hf) in
/-- `ConvergentSeriesSpace 𝕜 f hf` is a BK-space under `convergentSeriesToSeqLM 𝕜 f hf`. -/
theorem isBKSpace_convergentSeriesSpace :
    SequenceSpace.IsBKSpace (convergentSeriesToSeqLM 𝕜 f hf) where
  injective _ _ h := Subtype.ext h
  continuous_coord k := by
    let Lk : ConvergentSeriesSpace 𝕜 f hf →ₗ[𝕜] 𝕜 :=
      (LinearMap.proj k).comp (convergentSeriesToSeqLM 𝕜 f hf)
    exact (Lk.mkContinuous (2 / ‖f k‖) fun γ ↦ norm_coord_le γ k).continuous

end AlgebraAndNorm

section Completeness

variable {𝕜} {f : ℕ → E} {hf : ∀ i, f i ≠ 0}

private lemma tendsto_sum_range_smul {u : ℕ → ℕ → 𝕜} {γ : ℕ → 𝕜}
    (hγ : ∀ k, Tendsto (fun m ↦ u m k) atTop (𝓝 (γ k))) (n : ℕ) :
    Tendsto (fun m ↦ ∑ i ∈ Finset.range n, u m i • f i) atTop
      (𝓝 (∑ i ∈ Finset.range n, γ i • f i)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((hγ k).smul_const (f k))

variable [CompleteSpace 𝕜] [CompleteSpace E]

/-- When both `E` and `𝕜` are complete, `ConvergentSeriesSpace 𝕜 f hf` is a Banach space. -/
instance instCompleteSpaceConvergentSeriesSpace :
    CompleteSpace (ConvergentSeriesSpace 𝕜 f hf) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hBK := isBKSpace_convergentSeriesSpace 𝕜 f hf
  have hcoord_cauchy (k : ℕ) : CauchySeq fun m ↦ (u m).1 k := by
    simpa only [Function.comp_def, SequenceSpace.IsBKSpace.coordCLM_apply,
      convergentSeriesToSeqLM_apply] using (hBK.coordCLM k).uniformContinuous.comp_cauchySeq hu
  choose γ hγ using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hunif : ∀ (m₀ : ℕ) {r : ℝ}, (∀ m ≥ m₀, dist (u m) (u m₀) < r) →
      ∀ n : ℕ, ‖(∑ i ∈ Finset.range n, γ i • f i) -
        ∑ i ∈ Finset.range n, (u m₀).1 i • f i‖ ≤ r := by
    intro m₀ r hmr n
    refine le_of_tendsto ((tendsto_sum_range_smul hγ n).sub tendsto_const_nhds).norm ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hsub : (∑ i ∈ Finset.range n, (u m).1 i • f i) -
        (∑ i ∈ Finset.range n, (u m₀).1 i • f i) =
        ∑ i ∈ Finset.range n, (u m - u m₀).1 i • f i := by
      simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hsub]
    exact (norm_sum_range_le_norm (u m - u m₀) n).trans
      (by simpa [dist_eq_norm] using (hmr m hm).le)
  have hγ_mem : MemConvergentSeriesSeq 𝕜 f γ := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
    have hγM := hunif M (fun m hm ↦ hM m hm M le_rfl)
    obtain ⟨sM, hsM⟩ := (u M).2
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsM.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    have hd1 : dist (∑ i ∈ Finset.range n₁, γ i • f i)
        (∑ i ∈ Finset.range n₁, (u M).1 i • f i) ≤ ε / 3 := by
      simpa [dist_eq_norm] using hγM n₁
    have hd2 : dist (∑ i ∈ Finset.range n₂, (u M).1 i • f i)
        (∑ i ∈ Finset.range n₂, γ i • f i) ≤ ε / 3 := by
      rw [dist_comm]; simpa [dist_eq_norm] using hγM n₂
    linarith [dist_triangle4 (∑ i ∈ Finset.range n₁, γ i • f i)
      (∑ i ∈ Finset.range n₁, (u M).1 i • f i)
      (∑ i ∈ Finset.range n₂, (u M).1 i • f i)
      (∑ i ∈ Finset.range n₂, γ i • f i), hN n₁ hn₁ n₂ hn₂]
  let γ₀ : ConvergentSeriesSpace 𝕜 f hf := ⟨γ, mem_convergentSeriesSubmodule_iff.mpr hγ_mem⟩
  refine ⟨γ₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨M, fun m₀ hm₀ ↦ ?_⟩
  have hle : ‖γ₀ - u m₀‖ ≤ ε / 2 := norm_convergentSeriesSpace_le fun n ↦ by
    have hsub : (∑ i ∈ Finset.range n, (γ₀ - u m₀).1 i • f i) =
        (∑ i ∈ Finset.range n, γ i • f i) - ∑ i ∈ Finset.range n, (u m₀).1 i • f i := by
      rw [ConvergentSeriesSpace.coe_sub]
      simp [γ₀, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hsub]
    exact hunif m₀ (fun m hm ↦ hM m (hm₀.trans hm) m₀ hm₀) n
  rw [dist_comm, dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end Completeness

section UnitVecAndAK

variable (f : ℕ → E) (hf : ∀ i, f i ≠ 0)

/-- The `k`-th canonical unit coordinate vector `e⁽ᵏ⁾` in `ConvergentSeriesSpace 𝕜 f hf`. -/
def convergentSeriesUnitVec (k : ℕ) : ConvergentSeriesSpace 𝕜 f hf :=
  ⟨SequenceSpace.unitSeq k,
    mem_convergentSeriesSubmodule_iff.mpr (MemConvergentSeriesSeq.unitSeq f k)⟩

variable {𝕜 f hf}

lemma convergentSeriesUnitVec_def (k : ℕ) :
    convergentSeriesUnitVec 𝕜 f hf k =
      ⟨SequenceSpace.unitSeq k,
        mem_convergentSeriesSubmodule_iff.mpr (MemConvergentSeriesSeq.unitSeq f k)⟩ := by rfl

@[simp, grind =]
lemma coe_convergentSeriesUnitVec (k : ℕ) :
    (convergentSeriesUnitVec 𝕜 f hf k).1 = SequenceSpace.unitSeq k := by rfl

/-- The sequence image of `convergentSeriesUnitVec 𝕜 f hf k` is `SequenceSpace.unitSeq k`. -/
theorem convergentSeriesToSeqLM_unitVec (k : ℕ) :
    convergentSeriesToSeqLM 𝕜 f hf (convergentSeriesUnitVec 𝕜 f hf k) = SequenceSpace.unitSeq k :=
  by rfl

/-- The norm of the `k`-th canonical unit vector in `ConvergentSeriesSpace` equals `‖f k‖`. -/
@[simp, grind =]
theorem norm_convergentSeriesUnitVec (k : ℕ) :
    ‖convergentSeriesUnitVec 𝕜 f hf k‖ = ‖f k‖ := by
  refine le_antisymm (norm_convergentSeriesSpace_le fun n ↦ ?_) ?_
  · rw [coe_convergentSeriesUnitVec, sum_range_unitSeq_smul]; split_ifs <;> simp
  · have h := norm_sum_range_le_norm (convergentSeriesUnitVec 𝕜 f hf k) (k + 1)
    rwa [coe_convergentSeriesUnitVec, sum_range_unitSeq_smul, ite_eq_left (Nat.lt_succ_self k)] at h

private lemma coe_sum_range_unitVec (γ : ConvergentSeriesSpace 𝕜 f hf) (N i : ℕ) :
    (∑ k ∈ Finset.range N, γ.1 k • convergentSeriesUnitVec 𝕜 f hf k).1 i =
      if i < N then γ.1 i else 0 := by
  rw [ConvergentSeriesSpace.coe_sum, Finset.sum_apply]
  by_cases hi : i < N
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [SequenceSpace.unitSeq_ne hki.symm]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp [SequenceSpace.unitSeq_ne fun h : i = k ↦ hi (h ▸ Finset.mem_range.mp hk)]

private lemma sum_range_section_smul (γ : ConvergentSeriesSpace 𝕜 f hf) (N n : ℕ) :
    ∑ i ∈ Finset.range n,
        (∑ k ∈ Finset.range N, γ.1 k • convergentSeriesUnitVec 𝕜 f hf k).1 i • f i =
      ∑ i ∈ Finset.range (min n N), γ.1 i • f i := by
  simp_rw [coe_sum_range_unitVec]
  by_cases hnN : n ≤ N
  · rw [min_eq_left hnN]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left ((Finset.mem_range.mp hi).trans_le hnN)]
  · have hNn : N ≤ n := Nat.le_of_not_ge hnN
    rw [min_eq_right hNn, ← Finset.sum_subset (Finset.range_mono hNn)]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left (Finset.mem_range.mp hi)]
    · intro i _ hiN
      have hnot : ¬ i < N := by simpa [Finset.mem_range] using hiN
      simp [hnot]

variable (𝕜 f hf) in
/-- `ConvergentSeriesSpace 𝕜 f hf` has the AK-property (*Abschnittskonvergenz*). -/
theorem isAKSpace_convergentSeriesSpace :
    SequenceSpace.IsAKSpace (convergentSeriesToSeqLM 𝕜 f hf) where
  isBKSpace := isBKSpace_convergentSeriesSpace 𝕜 f hf
  unitSeq_mem_range k := ⟨convergentSeriesUnitVec 𝕜 f hf k, rfl⟩
  tendsto_section γ e he := by
    have heb : ∀ k, e k = convergentSeriesUnitVec 𝕜 f hf k := fun k ↦ Subtype.ext (he k)
    simp_rw [convergentSeriesToSeqLM_apply, heb]
    obtain ⟨s, hs⟩ := γ.2
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq (ε / 2) (by positivity)
    refine ⟨M, fun N hN ↦ ?_⟩
    have hle : ‖(∑ k ∈ Finset.range N, γ.1 k • convergentSeriesUnitVec 𝕜 f hf k) - γ‖ ≤ ε / 2 :=
      norm_convergentSeriesSpace_le fun n ↦ by
        have hsub : (∑ i ∈ Finset.range n,
            ((∑ k ∈ Finset.range N, γ.1 k • convergentSeriesUnitVec 𝕜 f hf k) - γ).1 i • f i) =
            (∑ i ∈ Finset.range (min n N), γ.1 i • f i) - ∑ i ∈ Finset.range n, γ.1 i • f i := by
          rw [← sum_range_section_smul γ N n, ConvergentSeriesSpace.coe_sub]
          simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        rw [hsub]
        by_cases hnN : n ≤ N
        · rw [min_eq_left hnN, sub_self, norm_zero]; positivity
        · have hNn : N ≤ n := Nat.le_of_not_ge hnN
          rw [min_eq_right hNn, ← dist_eq_norm]
          exact (hM N hN n (hN.trans hNn)).le
    rw [dist_eq_norm]
    exact hle.trans_lt (half_lt_self hε)

variable (𝕜 f hf) in
/-- Canonical monotone `SchauderBasis` of `ConvergentSeriesSpace 𝕜 f hf` formed by its unit
coordinate vectors. -/
noncomputable def convergentSeriesSchauderBasis :
    SchauderBasis 𝕜 (ConvergentSeriesSpace 𝕜 f hf) :=
  (isAKSpace_convergentSeriesSpace 𝕜 f hf).toSchauderBasis

@[simp, grind =]
theorem convergentSeriesSchauderBasis_apply (k : ℕ) :
    convergentSeriesSchauderBasis 𝕜 f hf k = convergentSeriesUnitVec 𝕜 f hf k :=
  (isBKSpace_convergentSeriesSpace 𝕜 f hf).injective <| by simp [convergentSeriesSchauderBasis]

@[simp, grind =]
theorem convergentSeriesSchauderBasis_coord_apply (k : ℕ) (γ : ConvergentSeriesSpace 𝕜 f hf) :
    (convergentSeriesSchauderBasis 𝕜 f hf).coord k γ = γ.1 k := by
  simp [convergentSeriesSchauderBasis]

lemma convergentSeriesSchauderBasis_proj_apply (N : ℕ) (γ : ConvergentSeriesSpace 𝕜 f hf) :
    (convergentSeriesSchauderBasis 𝕜 f hf).proj N γ =
      ∑ k ∈ Finset.range N, γ.1 k • convergentSeriesUnitVec 𝕜 f hf k := by
  simp [SchauderBasis.proj_apply]

/-- Every initial basis projection on `ConvergentSeriesSpace 𝕜 f hf` is contractive. -/
theorem norm_convergentSeriesSchauderBasis_proj_apply_le (N : ℕ)
    (γ : ConvergentSeriesSpace 𝕜 f hf) :
    ‖(convergentSeriesSchauderBasis 𝕜 f hf).proj N γ‖ ≤ ‖γ‖ := by
  rw [convergentSeriesSchauderBasis_proj_apply]
  exact norm_convergentSeriesSpace_le fun n ↦ by
    rw [sum_range_section_smul]; exact norm_sum_range_le_norm γ (min n N)

/-- Every initial basis projection operator on `ConvergentSeriesSpace 𝕜 f hf` has norm `≤ 1`. -/
theorem opNorm_convergentSeriesSchauderBasis_proj_le (N : ℕ) :
    ‖(convergentSeriesSchauderBasis 𝕜 f hf).proj N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun γ ↦ by
    simpa only [one_mul] using norm_convergentSeriesSchauderBasis_proj_apply_le N γ

/-- Every positive-index basis projection on `ConvergentSeriesSpace 𝕜 f hf` has norm `1`. -/
theorem opNorm_convergentSeriesSchauderBasis_proj_eq {N : ℕ} (hN : 1 ≤ N) :
    ‖(convergentSeriesSchauderBasis 𝕜 f hf).proj N‖ = 1 := by
  refine le_antisymm (opNorm_convergentSeriesSchauderBasis_proj_le N) ?_
  have hv_pos : 0 < ‖convergentSeriesUnitVec 𝕜 f hf 0‖ := by
    rw [norm_convergentSeriesUnitVec]
    exact norm_pos_iff.mpr (hf 0)
  have hproj :
      (convergentSeriesSchauderBasis 𝕜 f hf).proj N (convergentSeriesUnitVec 𝕜 f hf 0) =
        convergentSeriesUnitVec 𝕜 f hf 0 := by
    rw [convergentSeriesSchauderBasis_proj_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [SequenceSpace.unitSeq_ne hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr hN) h0
  have hle := ((convergentSeriesSchauderBasis 𝕜 f hf).proj N).le_opNorm
    (convergentSeriesUnitVec 𝕜 f hf 0)
  rw [hproj] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hv_pos

/-- The initial partial-sum norms of `convergentSeriesSchauderBasis` are monotone in `N`. -/
theorem monotone_norm_convergentSeriesSchauderBasis_proj (γ : ConvergentSeriesSpace 𝕜 f hf) :
    Monotone fun N ↦ ‖(convergentSeriesSchauderBasis 𝕜 f hf).proj N γ‖ := by
  intro N M hNM
  have h := norm_convergentSeriesSchauderBasis_proj_apply_le N
    ((convergentSeriesSchauderBasis 𝕜 f hf).proj M γ)
  simpa only [(convergentSeriesSchauderBasis 𝕜 f hf).proj_comp, min_eq_left hNM] using h

end UnitVecAndAK

end ConvergentSeriesSpace

/-! ### Section 3: Synthesis, analysis, direct-sum complement, and dilation recovery -/

section Synthesis

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (f : ℕ → E) (hf_ne : ∀ i, f i ≠ 0)

private noncomputable def seriesSynthesisLM : ConvergentSeriesSpace 𝕜 f hf_ne →ₗ[𝕜] E where
  toFun γ := γ.2.choose
  map_add' γ₁ γ₂ := tendsto_nhds_unique (γ₁ + γ₂).2.choose_spec <|
    (γ₁.2.choose_spec.add γ₂.2.choose_spec).congr fun _ ↦ by
      simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c γ := by
    rw [RingHom.id_apply]
    refine tendsto_nhds_unique (c • γ).2.choose_spec <|
      (γ.2.choose_spec.const_smul c).congr fun n ↦ ?_
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (γ.1 i) (f i)).symm

/-- Bounded linear synthesis operator $\widetilde{\Theta} : \mathcal{U}(f) \to E$ sending each
`γ ∈ ConvergentSeriesSpace 𝕜 f hf_ne` to the limit of `∑ i ∈ Finset.range n, γ.1 i • f i`. -/
noncomputable def seriesSynthesisCLM : ConvergentSeriesSpace 𝕜 f hf_ne →L[𝕜] E :=
  (seriesSynthesisLM 𝕜 f hf_ne).mkContinuous 1 fun γ ↦ by
    rw [one_mul]
    exact le_of_tendsto γ.2.choose_spec.norm
      (Eventually.of_forall fun n ↦ norm_sum_range_le_norm γ n)

variable {𝕜 f hf_ne}

/-- For every `γ`, the partial sums `∑ i ∈ Finset.range n, γ.1 i • f i` converge to
`seriesSynthesisCLM 𝕜 f hf_ne γ`. -/
theorem tendsto_sum_seriesSynthesisCLM (γ : ConvergentSeriesSpace 𝕜 f hf_ne) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, γ.1 i • f i) atTop
      (𝓝 (seriesSynthesisCLM 𝕜 f hf_ne γ)) := γ.2.choose_spec

/-- Characterization of `seriesSynthesisCLM` by partial-sum convergence. -/
theorem seriesSynthesisCLM_eq_of_tendsto {γ : ConvergentSeriesSpace 𝕜 f hf_ne} {s : E}
    (hs : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, γ.1 i • f i) atTop (𝓝 s)) :
    seriesSynthesisCLM 𝕜 f hf_ne γ = s :=
  tendsto_nhds_unique (tendsto_sum_seriesSynthesisCLM γ) hs

/-- The synthesis operator `seriesSynthesisCLM` is contractive (`‖seriesSynthesisCLM‖ ≤ 1`). -/
theorem opNorm_seriesSynthesisCLM_le : ‖seriesSynthesisCLM 𝕜 f hf_ne‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluating `seriesSynthesisCLM` on the `k`-th canonical unit vector recovers `f k`. -/
@[simp, grind =]
theorem seriesSynthesisCLM_unitVec (k : ℕ) :
    seriesSynthesisCLM 𝕜 f hf_ne (convergentSeriesUnitVec 𝕜 f hf_ne k) = f k :=
  seriesSynthesisCLM_eq_of_tendsto (tendsto_sum_unitSeq_smul f k)

/-- The synthesis operator `seriesSynthesisCLM` has operator norm `1`. -/
theorem opNorm_seriesSynthesisCLM_eq : ‖seriesSynthesisCLM 𝕜 f hf_ne‖ = 1 := by
  refine le_antisymm opNorm_seriesSynthesisCLM_le ?_
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hf_ne 0)
  have hle := (seriesSynthesisCLM 𝕜 f hf_ne).le_opNorm (convergentSeriesUnitVec 𝕜 f hf_ne 0)
  rw [seriesSynthesisCLM_unitVec, norm_convergentSeriesUnitVec] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hf0

end Synthesis

section Analysis

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}

private def seriesAnalysisLM (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    E →ₗ[𝕜] ConvergentSeriesSpace 𝕜 f hf_ne where
  toFun x := ⟨fun k ↦ fDual k x,
    mem_convergentSeriesSubmodule_iff.mpr ⟨x, isSchauderFrame_iff.mp hframe x⟩⟩
  map_add' x y := by ext k; exact (fDual k).map_add x y
  map_smul' c x := by ext k; exact (fDual k).map_smul c x

/-- Bounded linear analysis operator $\Gamma : E \to \mathcal{U}(f)$ sending `x : E` to its frame
coefficient sequence `(fDual k x)_{k ∈ ℕ}`. -/
noncomputable def seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    E →L[𝕜] ConvergentSeriesSpace 𝕜 f hf_ne :=
  (seriesAnalysisLM hframe hf_ne).mkContinuous (schauderFrameConst 𝕜 f fDual) fun x ↦
    norm_convergentSeriesSpace_le fun n ↦ by
      change ‖∑ i ∈ Finset.range n, fDual i x • f i‖ ≤ schauderFrameConst 𝕜 f fDual * ‖x‖
      simpa only [schauderFramePartialSum_apply] using
        norm_schauderFramePartialSum_apply_le hframe.bddAbove_opNorm_partialSum n x

@[simp, grind =]
theorem convergentSeriesToSeqLM_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (x : E) (k : ℕ) :
    (seriesAnalysisCLM hframe hf_ne x).1 k = fDual k x := by rfl

/-- Lower frame bound `‖x‖ ≤ ‖seriesAnalysisCLM hframe hf_ne x‖` on `ConvergentSeriesSpace`. -/
theorem norm_le_norm_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (x : E) :
    ‖x‖ ≤ ‖seriesAnalysisCLM hframe hf_ne x‖ :=
  le_of_tendsto (isSchauderFrame_iff.mp hframe x).norm
    (Eventually.of_forall fun n ↦ norm_sum_range_le_norm (seriesAnalysisCLM hframe hf_ne x) n)

/-- Upper frame bound `‖seriesAnalysisCLM hframe hf_ne x‖ ≤ schauderFrameConst 𝕜 f fDual * ‖x‖`. -/
theorem norm_seriesAnalysisCLM_le (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (x : E) :
    ‖seriesAnalysisCLM hframe hf_ne x‖ ≤ schauderFrameConst 𝕜 f fDual * ‖x‖ :=
  norm_convergentSeriesSpace_le fun n ↦ by
    simpa only [convergentSeriesToSeqLM_seriesAnalysisCLM, schauderFramePartialSum_apply] using
      norm_schauderFramePartialSum_apply_le hframe.bddAbove_opNorm_partialSum n x

/-- Pointwise reconstruction identity `seriesSynthesisCLM (seriesAnalysisCLM x) = x`. -/
@[simp, grind =]
theorem seriesSynthesisCLM_seriesAnalysisCLM_apply (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (x : E) :
    seriesSynthesisCLM 𝕜 f hf_ne (seriesAnalysisCLM hframe hf_ne x) = x :=
  seriesSynthesisCLM_eq_of_tendsto (isSchauderFrame_iff.mp hframe x)

/-- Operator reconstruction identity `seriesSynthesisCLM ∘L seriesAnalysisCLM = id`. -/
@[simp]
theorem seriesSynthesisCLM_comp_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    (seriesSynthesisCLM 𝕜 f hf_ne).comp (seriesAnalysisCLM hframe hf_ne) =
      ContinuousLinearMap.id 𝕜 E := by
  ext x; exact seriesSynthesisCLM_seriesAnalysisCLM_apply hframe hf_ne x

/-- When `(f, fDual)` is a Schauder frame, `seriesSynthesisCLM 𝕜 f hf_ne` is surjective. -/
theorem surjective_seriesSynthesisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    Function.Surjective (seriesSynthesisCLM 𝕜 f hf_ne) := fun x ↦
  ⟨seriesAnalysisCLM hframe hf_ne x, seriesSynthesisCLM_seriesAnalysisCLM_apply hframe hf_ne x⟩

/-- The analysis operator `seriesAnalysisCLM` is injective. -/
theorem injective_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    Function.Injective (seriesAnalysisCLM hframe hf_ne) :=
  Function.LeftInverse.injective (seriesSynthesisCLM_seriesAnalysisCLM_apply hframe hf_ne)

/-- `seriesAnalysisCLM` is anti-Lipschitz with constant `1`. -/
theorem antilipschitzWith_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    AntilipschitzWith 1 (seriesAnalysisCLM hframe hf_ne) :=
  AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] using
      norm_le_norm_seriesAnalysisCLM hframe hf_ne (x - y)

/-- `seriesAnalysisCLM` is a closed topological embedding into `ConvergentSeriesSpace`. -/
theorem isClosedEmbedding_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    Topology.IsClosedEmbedding (seriesAnalysisCLM hframe hf_ne) :=
  (antilipschitzWith_seriesAnalysisCLM hframe hf_ne).isClosedEmbedding
    (seriesAnalysisCLM hframe hf_ne).uniformContinuous

/-- The range of `seriesAnalysisCLM` is a closed subspace of `ConvergentSeriesSpace`. -/
theorem isClosed_range_seriesAnalysisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    IsClosed (LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap :
      Set (ConvergentSeriesSpace 𝕜 f hf_ne)) :=
  (isClosedEmbedding_seriesAnalysisCLM hframe hf_ne).isClosed_range

/-- Direct-sum decomposition $\mathcal{U}(f) = \Gamma(E) \oplus \ker \widetilde{\Theta}$ of
`ConvergentSeriesSpace` into the range of `seriesAnalysisCLM` and the kernel of
`seriesSynthesisCLM`. -/
theorem isCompl_range_seriesAnalysisCLM_ker_seriesSynthesisCLM
    (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    IsCompl (LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap)
      (LinearMap.ker (seriesSynthesisCLM 𝕜 f hf_ne).toLinearMap) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro γ ⟨⟨x, rfl⟩, hker⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
    have hx : x = 0 := by
      simpa only [ContinuousLinearMap.coe_coe, seriesSynthesisCLM_seriesAnalysisCLM_apply] using
        hker
    simp [hx]
  · rw [eq_top_iff]
    intro γ _
    have hmem₁ : seriesAnalysisCLM hframe hf_ne (seriesSynthesisCLM 𝕜 f hf_ne γ) ∈
        LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap :=
      ⟨seriesSynthesisCLM 𝕜 f hf_ne γ, rfl⟩
    have hmem₂ : γ - seriesAnalysisCLM hframe hf_ne (seriesSynthesisCLM 𝕜 f hf_ne γ) ∈
        LinearMap.ker (seriesSynthesisCLM 𝕜 f hf_ne).toLinearMap := by
      simp [LinearMap.mem_ker, map_sub]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hmem₁ hmem₂

end Analysis

section RangeEquivAndDilation

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}

/-- Continuous linear isomorphism $\Gamma : E \xrightarrow{\sim} \Gamma(E)$ onto the closed range
of `seriesAnalysisCLM`. -/
noncomputable def seriesAnalysisRangeEquiv (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    E ≃L[𝕜] LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap :=
  (seriesAnalysisCLM hframe hf_ne).equivRange (injective_seriesAnalysisCLM hframe hf_ne)
    (isClosed_range_seriesAnalysisCLM hframe hf_ne)

lemma seriesAnalysisRangeEquiv_def (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    seriesAnalysisRangeEquiv hframe hf_ne =
      (seriesAnalysisCLM hframe hf_ne).equivRange (injective_seriesAnalysisCLM hframe hf_ne)
        (isClosed_range_seriesAnalysisCLM hframe hf_ne) := by rfl

@[simp, grind =]
theorem coe_seriesAnalysisRangeEquiv_apply (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (x : E) :
    (seriesAnalysisRangeEquiv hframe hf_ne x : ConvergentSeriesSpace 𝕜 f hf_ne) =
      seriesAnalysisCLM hframe hf_ne x := by rfl

/-- The inverse of `seriesAnalysisRangeEquiv` agrees with restricting `seriesSynthesisCLM` to
`LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap`. -/
theorem seriesAnalysisRangeEquiv_symm_eq_seriesSynthesisCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (γ : LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap) :
    (seriesAnalysisRangeEquiv hframe hf_ne).symm γ = seriesSynthesisCLM 𝕜 f hf_ne γ.1 := by
  obtain ⟨x, hx⟩ := γ.2
  have hγ : γ = seriesAnalysisRangeEquiv hframe hf_ne x := Subtype.ext hx.symm
  rw [hγ, ContinuousLinearEquiv.symm_apply_apply, coe_seriesAnalysisRangeEquiv_apply,
    seriesSynthesisCLM_seriesAnalysisCLM_apply]

/-- Bounded linear projection $V : \mathcal{U}(f) \to \Gamma(E)$ onto the range of
`seriesAnalysisCLM` along `LinearMap.ker (seriesSynthesisCLM 𝕜 f hf_ne).toLinearMap`, given by
$V(\gamma) = \Gamma(\widetilde{\Theta}(\gamma))$. -/
noncomputable def seriesRangeProjCLM (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) :
    ConvergentSeriesSpace 𝕜 f hf_ne →L[𝕜]
      LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap :=
  (seriesAnalysisRangeEquiv hframe hf_ne).toContinuousLinearMap.comp (seriesSynthesisCLM 𝕜 f hf_ne)

lemma seriesRangeProjCLM_def (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    seriesRangeProjCLM hframe hf_ne =
      (seriesAnalysisRangeEquiv hframe hf_ne).toContinuousLinearMap.comp
        (seriesSynthesisCLM 𝕜 f hf_ne) := by rfl

lemma seriesRangeProjCLM_apply (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0)
    (γ : ConvergentSeriesSpace 𝕜 f hf_ne) :
    seriesRangeProjCLM hframe hf_ne γ =
      seriesAnalysisRangeEquiv hframe hf_ne (seriesSynthesisCLM 𝕜 f hf_ne γ) := by rfl

/-- `seriesRangeProjCLM` fixes every element of
`LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap`. -/
@[simp, grind =]
theorem seriesRangeProjCLM_coe (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0)
    (γ : LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap) :
    seriesRangeProjCLM hframe hf_ne γ.1 = γ := by
  obtain ⟨x, hx⟩ := γ.2
  apply Subtype.ext
  simp only [seriesRangeProjCLM_apply, coe_seriesAnalysisRangeEquiv_apply, ← hx,
    ContinuousLinearMap.coe_coe, seriesSynthesisCLM_seriesAnalysisCLM_apply]

/-- Coerced fixed-point form of `seriesRangeProjCLM` on elements of
`LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap`. -/
theorem coe_seriesRangeProjCLM_of_mem_range (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) {γ : ConvergentSeriesSpace 𝕜 f hf_ne}
    (hγ : γ ∈ LinearMap.range (seriesAnalysisCLM hframe hf_ne).toLinearMap) :
    (seriesRangeProjCLM hframe hf_ne γ : ConvergentSeriesSpace 𝕜 f hf_ne) = γ :=
  congrArg Subtype.val (seriesRangeProjCLM_coe hframe hf_ne ⟨γ, hγ⟩)

/-- The kernel of `seriesRangeProjCLM` equals
`LinearMap.ker (seriesSynthesisCLM 𝕜 f hf_ne).toLinearMap`. -/
@[simp]
theorem ker_seriesRangeProjCLM (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) :
    LinearMap.ker (seriesRangeProjCLM hframe hf_ne).toLinearMap =
      LinearMap.ker (seriesSynthesisCLM 𝕜 f hf_ne).toLinearMap := by
  ext γ; simp [LinearMap.mem_ker, seriesRangeProjCLM_apply]

/-- Projecting the `k`-th canonical unit vector in `ConvergentSeriesSpace` gives $\Gamma(f_k)$. -/
@[simp, grind =]
theorem seriesRangeProjCLM_unitVec (hframe : IsSchauderFrame 𝕜 f fDual)
    (hf_ne : ∀ i, f i ≠ 0) (k : ℕ) :
    seriesRangeProjCLM hframe hf_ne (convergentSeriesUnitVec 𝕜 f hf_ne k) =
      seriesAnalysisRangeEquiv hframe hf_ne (f k) := by
  rw [seriesRangeProjCLM_apply, seriesSynthesisCLM_unitVec]

/-- Dilation recovery formula $\Gamma^{-1}(V(e_k)) = f_k$: every Schauder frame vector is the
compressed image of the `k`-th canonical basis vector of `ConvergentSeriesSpace`. -/
theorem seriesAnalysisRangeEquiv_symm_seriesRangeProjCLM_unitVec
    (hframe : IsSchauderFrame 𝕜 f fDual) (hf_ne : ∀ i, f i ≠ 0) (k : ℕ) :
    (seriesAnalysisRangeEquiv hframe hf_ne).symm
        (seriesRangeProjCLM hframe hf_ne (convergentSeriesUnitVec 𝕜 f hf_ne k)) = f k := by simp

end RangeEquivAndDilation

/-! ### Section 4: Complemented basis dilation -/

section ApproximationAndDilation

section ComplementedBasis

universe u v

variable {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- On an infinite-dimensional normed space `E`, deleting all indices where `f k = 0` from a
Schauder frame `(f, fDual)` produces a Schauder frame `(g, gDual)` with `∀ j, g j ≠ 0`. -/
theorem IsSchauderFrame.exists_ne_zero_subseq {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}
    (hframe : IsSchauderFrame 𝕜 f fDual) (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (g : ℕ → E) (gDual : ℕ → StrongDual 𝕜 E),
      (∀ j, g j ≠ 0) ∧ IsSchauderFrame 𝕜 g gDual := by
  classical
  let S : Set ℕ := {k : ℕ | f k ≠ 0}
  have hS : S.Infinite := by
    intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hvan : ∀ n ≥ M + 1, f n = 0 := fun n hn ↦ by
      by_contra hne
      have hmem : n ∈ S := hne
      exact Nat.not_succ_le_self M (hn.trans (hM hmem))
    exact hinf (hframe.finiteDimensional_and_finrank_le_of_vec_eq_zero hvan).1
  have hS' : (Set.ofPred (· ∈ S)).Infinite := by simpa [Set.ofPred] using hS
  let g : ℕ → E := fun j ↦ f (Nat.nth (· ∈ S) j)
  let gDual : ℕ → StrongDual 𝕜 E := fun j ↦ fDual (Nat.nth (· ∈ S) j)
  have hg_ne : ∀ j, g j ≠ 0 := fun j ↦ Nat.nth_mem_of_infinite hS' j
  refine ⟨g, gDual, hg_ne, isSchauderFrame_iff.mpr fun x ↦ ?_⟩
  have hsum_eq : ∀ m : ℕ, ∑ j ∈ Finset.range m, gDual j x • g j =
      ∑ k ∈ Finset.range (Nat.nth (· ∈ S) m), fDual k x • f k := fun m ↦ by
    have hinj := (Nat.nth_strictMono hS').injective
    have himg : ∑ j ∈ Finset.range m, gDual j x • g j =
        ∑ k ∈ (Finset.range m).image (Nat.nth (· ∈ S)), fDual k x • f k :=
      (Finset.sum_image (f := fun k ↦ fDual k x • f k) fun _ _ _ _ h ↦ hinj h).symm
    rw [himg]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr ((Nat.nth_lt_nth hS').mpr (Finset.mem_range.mp hj))
    · by_cases hkS : k ∈ S
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨Nat.count (· ∈ S) k, Finset.mem_range.mpr ?_,
          Nat.nth_count hkS⟩
        rw [← Nat.nth_lt_nth hS', Nat.nth_count hkS]; exact Finset.mem_range.mp hk
      · have hfk : f k = 0 := not_not.mp (by simpa [S] using hkS)
        simp [hfk]
  simp_rw [hsum_eq]
  exact (isSchauderFrame_iff.mp hframe x).comp (Nat.nth_strictMono hS').tendsto_atTop

/-- **Casazza–Han–Larson complemented basis dilation**: every infinite-dimensional Banach space
`E` over a complete nontrivially normed field `𝕜` admitting a Schauder frame embeds as a
complemented subspace of a Banach space `U` admitting a `SchauderBasis`. -/
theorem IsSchauderFrame.exists_complemented_schauderBasis [CompleteSpace 𝕜] [CompleteSpace E]
    {f : ℕ → E} {fDual : ℕ → StrongDual 𝕜 E}
    (hframe : IsSchauderFrame 𝕜 f fDual) (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (U : Type u) (_ : NormedAddCommGroup U) (_ : NormedSpace 𝕜 U) (_ : CompleteSpace U)
      (_ : SchauderBasis 𝕜 U) (i : E →L[𝕜] U) (p : U →L[𝕜] E), Function.LeftInverse p i := by
  obtain ⟨g, gDual, hg_ne, hg_frame⟩ := IsSchauderFrame.exists_ne_zero_subseq hframe hinf
  exact ⟨ConvergentSeriesSpace 𝕜 g hg_ne, inferInstance, inferInstance, inferInstance,
    convergentSeriesSchauderBasis 𝕜 g hg_ne, seriesAnalysisCLM hg_frame hg_ne,
    seriesSynthesisCLM 𝕜 g hg_ne, seriesSynthesisCLM_seriesAnalysisCLM_apply hg_frame hg_ne⟩

end ComplementedBasis

end ApproximationAndDilation

/-! ### Section 5: Non-vacuity and redundancy witnesses -/

section Witnesses

/-- Negative benchmark: for any nonzero vector `v : E`, the constant sequence `constOneSeq` does
not belong to `MemConvergentSeriesSeq 𝕜 (fun _ ↦ v)`. -/
theorem not_memConvergentSeriesSeq_constOneSeq (𝕜 : Type*) {E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {v : E} (hv : v ≠ 0) :
    ¬ MemConvergentSeriesSeq 𝕜 (fun _ : ℕ ↦ v) SequenceSpace.constOneSeq := by
  intro hmem
  have ht := hmem.tendsto_smul_zero
  simp only [SequenceSpace.constOneSeq_apply, one_smul] at ht
  exact hv (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Duplicated coordinate frame sequence on `lp (fun _ : ℕ ↦ 𝕜) 2` repeating `e₀` at indices `0`
and `1` and shifting subsequent unit vectors. -/
noncomputable def dupLpTwoVec (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ℕ → lp (fun _ : ℕ ↦ 𝕜) 2
  | 0 => lp.single 2 0 1
  | n + 1 => lp.single 2 n 1

/-- Value of `dupLpTwoVec 𝕜` at index `0`. -/
@[simp]
theorem dupLpTwoVec_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    dupLpTwoVec 𝕜 0 = lp.single 2 0 1 := by rfl

/-- Value of `dupLpTwoVec 𝕜` at successor index `n + 1`. -/
@[simp]
theorem dupLpTwoVec_succ (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ) :
    dupLpTwoVec 𝕜 (n + 1) = lp.single 2 n 1 := by rfl

/-- Dual sequence paired with `dupLpTwoVec 𝕜`, placing `0` at index `0` and coordinate evaluations
from index `1` onward. -/
noncomputable def dupLpTwoDual (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  | 0 => 0
  | n + 1 => lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n

/-- Value of `dupLpTwoDual 𝕜` at index `0`. -/
@[simp]
theorem dupLpTwoDual_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    dupLpTwoDual 𝕜 0 = 0 := by rfl

/-- Value of `dupLpTwoDual 𝕜` at successor index `n + 1`. -/
@[simp]
theorem dupLpTwoDual_succ (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ) :
    dupLpTwoDual 𝕜 (n + 1) = lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n := by rfl

/-- Every vector in `dupLpTwoVec 𝕜` is nonzero. -/
theorem dupLpTwoVec_ne_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜] (i : ℕ) :
    dupLpTwoVec 𝕜 i ≠ 0 := by
  cases i <;> simp [← norm_pos_iff, lp.norm_single]

/-- `(dupLpTwoVec 𝕜, dupLpTwoDual 𝕜)` is a redundant Schauder frame on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem isSchauderFrame_dupLpTwo (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    IsSchauderFrame 𝕜 (dupLpTwoVec 𝕜) (dupLpTwoDual 𝕜) := by
  rw [isSchauderFrame_iff]
  intro x
  have hshift : Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), dupLpTwoDual 𝕜 k x • dupLpTwoVec 𝕜 k)
      atTop (𝓝 x) := by
    refine (isSchauderFrame_iff.mp (isSchauderFrame_lp_two 𝕜) x).congr fun n ↦ ?_
    rw [Finset.sum_range_succ', dupLpTwoDual_zero, zero_apply, zero_smul, add_zero]
    simp only [dupLpTwoDual_succ, dupLpTwoVec_succ]
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Intended-domain redundancy witness: for the non-basis Schauder frame `(dupLpTwoVec 𝕜,
dupLpTwoDual 𝕜)` on the infinite-dimensional Banach space `lp (fun _ : ℕ ↦ 𝕜) 2`, the synthesis
kernel `LinearMap.ker (seriesSynthesisCLM ...).toLinearMap` is genuinely nontrivial (`≠ ⊥`). -/
theorem ker_seriesSynthesisCLM_dupLpTwo_ne_bot (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    LinearMap.ker (seriesSynthesisCLM 𝕜 (dupLpTwoVec 𝕜) (dupLpTwoVec_ne_zero 𝕜)).toLinearMap ≠
      ⊥ := by
  let hf := dupLpTwoVec_ne_zero 𝕜
  let w : ConvergentSeriesSpace 𝕜 (dupLpTwoVec 𝕜) hf :=
    convergentSeriesUnitVec 𝕜 (dupLpTwoVec 𝕜) hf 0 -
      convergentSeriesUnitVec 𝕜 (dupLpTwoVec 𝕜) hf 1
  have hw_ne : w ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun γ : ConvergentSeriesSpace 𝕜 (dupLpTwoVec 𝕜) hf ↦ γ.1 0) h0
    simp [w] at hcoord
  have hw_ker : w ∈ LinearMap.ker (seriesSynthesisCLM 𝕜 (dupLpTwoVec 𝕜) hf).toLinearMap := by
    simp [w, LinearMap.mem_ker, map_sub]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hw_ker
  exact hw_ne hw_ker

end Witnesses

end PaperLib.NormedSpace
