module

public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.SpectralMeasure
public import PaperLib.Topology.LocallyCompactGroupLie.Plancherel.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Encodable

/-!
# Pointwise Fiber Operators on the Central Spectrum

For each Type $\mathrm{I}_d$ summand ($d : \mathrm{Option}\,\mathbb{N}$), this module constructs the
standard Hilbert space model `FiberSpace d := ℓ²(DimIdx d, ℂ)`, its universe-lifted copy
`LiftedFiber.{v} d`, the bounded-matrix-to-operator extension `matrixOp`, and the measurable
pointwise fiber operator field `fiberOp μ D P d T hT ω : FiberSpace d →L[ℂ] FiberSpace d`
for operators `T ∈ opStarAlg μ D P`.

We establish:
- closedness, Borel measurability, and full `specMeasure`-measure of the boundedness locus
  `boundSet`;
- pointwise linearity, unit, involution, and `specMeasure`-a.e. multiplicativity of `fiberOp`;
- simultaneous strong-convergence subsequence extraction (`exists_subseq_fiberOp_tendsto_ae`)
  via `lintegral_tsum` / Borel–Cantelli.
-/

@[expose] public section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

namespace TopologicalGroup

namespace Plancherel

universe u v

/-! ### Standard Fiber Hilbert Space Model -/

section FiberSpaceModel

/-- Standard Hilbert space model $\ell^2(\mathrm{DimIdx}\,d, \mathbb{C})$ for the Type
$\mathrm{I}_d$ fiber. -/
abbrev FiberSpace (d : Option ℕ) : Type :=
  lp (fun _ : DimIdx d ↦ ℂ) 2

/-- Standard Hilbert basis of `FiberSpace d`. -/
noncomputable def fiberBasis (d : Option ℕ) : HilbertBasis (DimIdx d) ℂ (FiberSpace d) :=
  default

/-- Standard basis vector $e_i \in \mathrm{FiberSpace}\,d$ supported at $i : \mathrm{DimIdx}\,d$. -/
noncomputable def fiberVec (d : Option ℕ) (i : DimIdx d) : FiberSpace d :=
  lp.single 2 i (1 : ℂ)

@[simp]
lemma fiberBasis_apply (d : Option ℕ) (i : DimIdx d) :
    fiberBasis d i = fiberVec d i := by
  change (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FiberSpace d))) i = fiberVec d i
  rw [← (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FiberSpace d))).repr_symm_single i]
  rfl

@[simp]
lemma inner_fiberVec_left (d : Option ℕ) (i : DimIdx d) (v : FiberSpace d) :
    ⟪fiberVec d i, v⟫_ℂ = v i := by
  rw [fiberVec, lp.inner_single_left]
  simp

@[simp]
lemma inner_fiberVec_right (d : Option ℕ) (i : DimIdx d) (v : FiberSpace d) :
    ⟪v, fiberVec d i⟫_ℂ = star (v i) := by
  rw [← inner_conj_symm, inner_fiberVec_left]
  rfl

lemma inner_fiberVec_fiberVec (d : Option ℕ) (i j : DimIdx d) :
    ⟪fiberVec d i, fiberVec d j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_fiberVec_left, fiberVec, lp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h]

@[simp]
lemma norm_fiberVec (d : Option ℕ) (i : DimIdx d) : ‖fiberVec d i‖ = 1 := by
  rw [fiberVec, lp.norm_single (by norm_num), norm_one]

lemma fiberOp_ext_apply_fiberVec (d : Option ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {A B : FiberSpace d →L[ℂ] F}
    (h : ∀ j : DimIdx d, A (fiberVec d j) = B (fiberVec d j)) : A = B := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := nat_lit 2)) fun j ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ ?_
  have hs : lp.singleContinuousLinearMap ℂ (fun _ : DimIdx d ↦ ℂ) 2 j c = c • fiberVec d j := by
    ext k
    simp only [lp.singleContinuousLinearMap_apply, fiberVec, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply, smul_eq_mul]
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  simp only [ContinuousLinearMap.comp_apply, hs, map_smul, h j]

lemma fiberOp_ext_entries (d : Option ℕ) {A B : FiberSpace d →L[ℂ] FiberSpace d}
    (h : ∀ i j : DimIdx d,
      ⟪fiberVec d i, A (fiberVec d j)⟫_ℂ = ⟪fiberVec d i, B (fiberVec d j)⟫_ℂ) : A = B := by
  refine fiberOp_ext_apply_fiberVec d fun j ↦ ?_
  ext i
  simpa only [inner_fiberVec_left] using h i j

lemma fiberOp_eq_star_iff_entries (d : Option ℕ) (A B : FiberSpace d →L[ℂ] FiberSpace d) :
    A = star B ↔
      ∀ i j : DimIdx d,
        ⟪fiberVec d i, A (fiberVec d j)⟫_ℂ = star (⟪fiberVec d j, B (fiberVec d i)⟫_ℂ) := by
  constructor
  · rintro rfl i j
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm]
    rfl
  · intro h
    refine fiberOp_ext_entries d fun i j ↦ ?_
    rw [h i j, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm]
    exact star_star _

lemma hasSum_norm_sq_fiberSpace (d : Option ℕ) (v : FiberSpace d) :
    HasSum (fun i : DimIdx d ↦ ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  simpa using lp.hasSum_norm h2 v

lemma tsum_norm_sq_fiberSpace (d : Option ℕ) (v : FiberSpace d) :
    ∑' i : DimIdx d, ‖v i‖ ^ 2 = ‖v‖ ^ 2 :=
  (hasSum_norm_sq_fiberSpace d v).tsum_eq

/-- Rank-one matrix unit $|e_i\rangle\langle e_j|$ on `FiberSpace d`. -/
noncomputable def rankOneOp (d : Option ℕ) (i j : DimIdx d) :
    FiberSpace d →L[ℂ] FiberSpace d :=
  (innerSL ℂ (fiberVec d j)).smulRight (fiberVec d i)

@[simp]
lemma rankOneOp_apply (d : Option ℕ) (i j : DimIdx d) (v : FiberSpace d) :
    rankOneOp d i j v = v j • fiberVec d i := by
  simp [rankOneOp]

lemma inner_rankOneOp (d : Option ℕ) (i j k l : DimIdx d) :
    ⟪fiberVec d k, rankOneOp d i j (fiberVec d l)⟫_ℂ = if k = i ∧ l = j then 1 else 0 := by
  rw [rankOneOp_apply, inner_smul_right, inner_fiberVec_fiberVec, fiberVec, lp.single_apply]
  by_cases hlj : l = j <;> by_cases hki : k = i
  · subst hlj; subst hki; simp
  · subst hlj; simp [hki]
  · subst hki; simp [hlj, Ne.symm hlj]
  · simp [hlj, Ne.symm hlj, hki]

/-- **Schur's lemma on `FiberSpace d`**: any bounded operator commuting with all rank-one matrix
units `rankOneOp d i j` is a scalar multiple of the identity. -/
lemma eq_smul_id_of_comm_rankOneOp (d : Option ℕ) {T : FiberSpace d →L[ℂ] FiberSpace d}
    (hcomm : ∀ i j : DimIdx d, T.comp (rankOneOp d i j) = (rankOneOp d i j).comp T) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ (FiberSpace d) := by
  let c : ℂ := ⟪fiberVec d (dimIdxZero d), T (fiberVec d (dimIdxZero d))⟫_ℂ
  refine ⟨c, fiberOp_ext_apply_fiberVec d fun j ↦ ?_⟩
  have h1 := congrArg (fun S : FiberSpace d →L[ℂ] FiberSpace d ↦ S (fiberVec d (dimIdxZero d)))
    (hcomm j (dimIdxZero d))
  simp only [ContinuousLinearMap.comp_apply, rankOneOp_apply] at h1
  have h00 : (fiberVec d (dimIdxZero d)) (dimIdxZero d) = 1 := by
    rw [fiberVec, lp.single_apply, Pi.single_eq_same]
  rw [h00, one_smul] at h1
  simpa only [c, inner_fiberVec_left, smul_apply, ContinuousLinearMap.id_apply] using h1

/-- Canonical injection `DimIdx d ↪ ℕ`. -/
def dimIdxNat : (d : Option ℕ) → DimIdx d ↪ ℕ
  | some _ => ⟨Fin.val, Fin.val_injective⟩
  | none => Function.Embedding.refl ℕ

/-- Finite exhaustion `{i : DimIdx d | dimIdxNat d i < n}` of `DimIdx d`. -/
def dimIdxFinset : (d : Option ℕ) → ℕ → Finset (DimIdx d)
  | some k, n => (Finset.univ : Finset (Fin (k + 1))).filter fun i ↦ i.val < n
  | none, n => Finset.range n

lemma mem_dimIdxFinset : ∀ (d : Option ℕ) (n : ℕ) (i : DimIdx d),
    i ∈ dimIdxFinset d n ↔ dimIdxNat d i < n
  | none, n, i => Finset.mem_range (m := i) (n := n)
  | some k, n, i => by
    let j : Fin (k + 1) := i
    exact (Finset.mem_filter (s := (Finset.univ : Finset (Fin (k + 1)))) (a := j)
      (p := fun r ↦ r.val < n)).trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ j, h⟩⟩

/-- Universe-lifted copy of `FiberSpace d` in `Type v`. -/
abbrev LiftedFiber (d : Option ℕ) : Type v :=
  PiLp 2 (fun _ : PUnit.{v + 1} ↦ FiberSpace d)

/-- Isometric equivalence lifting `FiberSpace d` to `LiftedFiber.{v} d`. -/
noncomputable def liftEquiv (d : Option ℕ) : FiberSpace d ≃ₗᵢ[ℂ] LiftedFiber.{v} d where
  toFun x := WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ x)
  invFun y := y PUnit.unit
  left_inv _ := rfl
  right_inv y := by
    ext ⟨⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ x)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
lemma liftEquiv_apply (d : Option ℕ) (x : FiberSpace d) (u : PUnit.{v + 1}) :
    liftEquiv.{v} d x u = x := rfl

@[simp]
lemma liftEquiv_symm_apply (d : Option ℕ) (y : LiftedFiber.{v} d) :
    (liftEquiv.{v} d).symm y = y PUnit.unit := rfl

/-- Standard Hilbert basis of `LiftedFiber.{v} d` transferred from `fiberBasis d`. -/
noncomputable def liftedFiberBasis (d : Option ℕ) :
    HilbertBasis (DimIdx d) ℂ (LiftedFiber.{v} d) :=
  HilbertBasis.ofRepr (liftEquiv.{v} d).symm

@[simp]
lemma liftedFiberBasis_apply (d : Option ℕ) (i : DimIdx d) :
    liftedFiberBasis.{v} d i = liftEquiv.{v} d (fiberVec d i) := by
  dsimp only [liftedFiberBasis]
  rw [← (HilbertBasis.ofRepr (liftEquiv.{v} d).symm).repr_symm_single i]
  rfl

end FiberSpaceModel

/-! ### Bounded Matrix Construction on `FiberSpace d` -/

section MatrixOpSection

/-- Operator-norm bound $C$ for an infinite matrix $M : \mathrm{DimIdx}\,d \to \mathrm{DimIdx}\,d
\to \mathbb{C}$ tested on all finite principal submatrices. -/
def IsMatrixBounded (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) : Prop :=
  ∀ (s : Finset (DimIdx d)) (c : DimIdx d → ℂ),
    ∑ i ∈ s, ‖∑ j ∈ s, M i j * c j‖ ^ 2 ≤ C ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2

/-- Decode a rational pair `(a, b)` into the Gaussian rational `a + b * I : ℂ`. -/
def ratPairToComplex (p : ℚ × ℚ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

lemma isMatrixBounded_iff_rat (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) :
    IsMatrixBounded d M C ↔
      ∀ (s : Finset (DimIdx d)) (q : DimIdx d →₀ ℚ × ℚ),
        ∑ i ∈ s, ‖∑ j ∈ s, M i j * ratPairToComplex (q j)‖ ^ 2 ≤
          C ^ 2 * ∑ j ∈ s, ‖ratPairToComplex (q j)‖ ^ 2 := by
  constructor
  · intro h s q
    exact h s (fun j ↦ ratPairToComplex (q j))
  · intro hrat s c
    have happrox : ∀ (j : DimIdx d) (n : ℕ),
        ∃ p : ℚ × ℚ, ‖ratPairToComplex p - c j‖ < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro j n
      have hpos : (0 : ℝ) < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
      obtain ⟨r₁, hr₁l, hr₁u⟩ := exists_rat_btwn (sub_lt_self (c j).re hpos)
      obtain ⟨r₂, hr₂l, hr₂u⟩ := exists_rat_btwn (sub_lt_self (c j).im hpos)
      refine ⟨(r₁, r₂), ?_⟩
      have hre : |(r₁ : ℝ) - (c j).re| < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        rw [abs_lt]; constructor <;> linarith
      have him : |(r₂ : ℝ) - (c j).im| < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        rw [abs_lt]; constructor <;> linarith
      have hdiff : ratPairToComplex (r₁, r₂) - c j =
          (((r₁ : ℝ) - (c j).re : ℝ) : ℂ) + (((r₂ : ℝ) - (c j).im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [ratPairToComplex]
      rw [hdiff]
      calc ‖(((r₁ : ℝ) - (c j).re : ℝ) : ℂ) + (((r₂ : ℝ) - (c j).im : ℝ) : ℂ) * Complex.I‖
          ≤ ‖(((r₁ : ℝ) - (c j).re : ℝ) : ℂ)‖ +
              ‖(((r₂ : ℝ) - (c j).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(r₁ : ℝ) - (c j).re| + |(r₂ : ℝ) - (c j).im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ < (1 : ℝ) / (2 * ((n : ℝ) + 1)) + (1 : ℝ) / (2 * ((n : ℝ) + 1)) := add_lt_add hre him
        _ = (1 : ℝ) / ((n : ℝ) + 1) := by field_simp; ring
    choose p hp using happrox
    let q : ℕ → (DimIdx d →₀ ℚ × ℚ) := fun n ↦ Finsupp.onFinset s
      (fun j ↦ if j ∈ s then p j n else (0, 0))
      (fun j hj ↦ by by_contra hjs; simp [hjs] at hj)
    have hq_tendsto : ∀ j ∈ s,
        Tendsto (fun n ↦ ratPairToComplex (q n j)) atTop (𝓝 (c j)) := by
      intro j hj
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have hqn : q n j = p j n := by simp [q, hj]
      rw [hqn, dist_eq_norm]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
        gcongr
      exact (hp j n).trans_le (hle.trans hN.le)
    have hlhs : Tendsto (fun n ↦ ∑ i ∈ s, ‖∑ j ∈ s, M i j * ratPairToComplex (q n j)‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖∑ j ∈ s, M i j * c j‖ ^ 2)) := by
      refine tendsto_finsetSum s fun i _ ↦ ?_
      refine ((tendsto_finsetSum s fun j hj ↦ ?_).norm).pow 2
      exact tendsto_const_nhds.mul (hq_tendsto j hj)
    have hrhs : Tendsto (fun n ↦ C ^ 2 * ∑ j ∈ s, ‖ratPairToComplex (q n j)‖ ^ 2)
        atTop (𝓝 (C ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum s fun j hj ↦ ?_)
      exact (hq_tendsto j hj).norm.pow 2
    exact le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun n ↦ hrat s (q n))

/-- Canonical dense embedding of finitely supported vectors `DimIdx d →₀ ℂ` into `FiberSpace d`. -/
noncomputable def finsuppToFiber (d : Option ℕ) : (DimIdx d →₀ ℂ) →ₗ[ℂ] FiberSpace d :=
  Finsupp.linearCombination ℂ (fiberVec d)

lemma finsuppToFiber_apply (d : Option ℕ) (c : DimIdx d →₀ ℂ) (i : DimIdx d) :
    finsuppToFiber d c i = c i := by
  classical
  change (c.sum fun j a ↦ a • fiberVec d j) i = c i
  rw [Finsupp.sum, ← inner_fiberVec_left d i, inner_sum]
  simp only [inner_smul_right, inner_fiberVec_fiberVec, mul_ite, mul_one, mul_zero]
  by_cases hi : i ∈ c.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hni; exact (hni hi).elim
  · have hci : c i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [hci]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hji]

lemma norm_sq_finsuppToFiber (d : Option ℕ) (c : DimIdx d →₀ ℂ) :
    ‖finsuppToFiber d c‖ ^ 2 = ∑ j ∈ c.support, ‖c j‖ ^ 2 := by
  rw [← tsum_norm_sq_fiberSpace d (finsuppToFiber d c)]
  simp_rw [finsuppToFiber_apply d c]
  rw [tsum_eq_sum]
  intro j hj
  rw [Finsupp.notMem_support_iff.mp hj, norm_zero, zero_pow two_ne_zero]

lemma denseRange_finsuppToFiber (d : Option ℕ) : DenseRange (finsuppToFiber d) := by
  intro v
  have hsum : HasSum (fun i : DimIdx d ↦ lp.single 2 i (v i)) v :=
    lp.hasSum_single (ENNReal.ofNat_ne_top (n := nat_lit 2)) v
  refine mem_closure_of_tendsto hsum (.of_forall fun s ↦ ?_)
  refine ⟨∑ i ∈ s, Finsupp.single i (v i), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext k
  rw [finsuppToFiber_apply, Finsupp.single_apply, lp.single_apply, Pi.single_apply]
  by_cases hik : k = i
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Pointwise matrix-vector product of `M` against a finitely supported vector `c`. -/
def matVecApply (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (c : DimIdx d →₀ ℂ) :
    DimIdx d → ℂ :=
  fun i ↦ ∑ j ∈ c.support, M i j * c j

lemma memℓp_matVecApply (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ)
    (hM : IsMatrixBounded d M C) (c : DimIdx d →₀ ℂ) :
    Memℓp (matVecApply d M c) 2 := by
  refine memℓp_gen' (C := C ^ 2 * ‖finsuppToFiber d c‖ ^ 2) fun s ↦ ?_
  have hpow : ∀ i : DimIdx d, ‖matVecApply d M c i‖ ^ (2 : ℝ≥0∞).toReal =
      ‖matVecApply d M c i‖ ^ 2 := fun i ↦ by norm_num
  simp_rw [hpow]
  let t : Finset (DimIdx d) := s ∪ c.support
  have hinner : ∀ i : DimIdx d, matVecApply d M c i = ∑ j ∈ t, M i j * c j := fun i ↦ by
    unfold matVecApply
    refine Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
  have hnorm_t : ∑ j ∈ t, ‖c j‖ ^ 2 = ‖finsuppToFiber d c‖ ^ 2 := by
    rw [norm_sq_finsuppToFiber]
    refine (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hj, norm_zero, zero_pow two_ne_zero]
  calc ∑ i ∈ s, ‖matVecApply d M c i‖ ^ 2
      ≤ ∑ i ∈ t, ‖matVecApply d M c i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ i ∈ t, ‖∑ j ∈ t, M i j * c j‖ ^ 2 := by simp_rw [hinner]
    _ ≤ C ^ 2 * ∑ j ∈ t, ‖c j‖ ^ 2 := hM t c
    _ = C ^ 2 * ‖finsuppToFiber d c‖ ^ 2 := by rw [hnorm_t]

/-- Linear map on finitely supported vectors induced by a bounded matrix `M`. -/
noncomputable def matFinsuppLinear (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ)
    (hM : IsMatrixBounded d M C) : (DimIdx d →₀ ℂ) →ₗ[ℂ] FiberSpace d where
  toFun c := ⟨matVecApply d M c, memℓp_matVecApply d M C hM c⟩
  map_add' c₁ c₂ := by
    ext i
    change ∑ j ∈ (c₁ + c₂).support, M i j * (c₁ + c₂) j =
      (∑ j ∈ c₁.support, M i j * c₁ j) + (∑ j ∈ c₂.support, M i j * c₂ j)
    let t := c₁.support ∪ c₂.support
    have h12 : ∑ j ∈ (c₁ + c₂).support, M i j * (c₁ + c₂) j =
        ∑ j ∈ t, M i j * (c₁ j + c₂ j) := by
      refine Finset.sum_subset Finsupp.support_add fun j _ hj ↦ ?_
      have h0 : (c₁ + c₂) j = 0 := Finsupp.notMem_support_iff.mp hj
      simp only [Finsupp.coe_add, Pi.add_apply] at h0 ⊢
      rw [h0, mul_zero]
    have h1 : ∑ j ∈ c₁.support, M i j * c₁ j = ∑ j ∈ t, M i j * c₁ j :=
      Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    have h2 : ∑ j ∈ c₂.support, M i j * c₂ j = ∑ j ∈ t, M i j * c₂ j :=
      Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    rw [h12, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
  map_smul' a c := by
    ext i
    change ∑ j ∈ (a • c).support, M i j * (a • c) j = a * ∑ j ∈ c.support, M i j * c j
    have hsub : (a • c).support ⊆ c.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun j _ hj ↦ by
      have h0 : (a • c) j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [h0, mul_zero]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

lemma norm_matFinsuppLinear_le (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hM : IsMatrixBounded d M C) (c : DimIdx d →₀ ℂ) :
    ‖matFinsuppLinear d M C hM c‖ ≤ C * ‖finsuppToFiber d c‖ := by
  have hsq : ‖matFinsuppLinear d M C hM c‖ ^ 2 ≤ (C * ‖finsuppToFiber d c‖) ^ 2 := by
    rw [mul_pow]
    refine le_of_tendsto (hasSum_norm_sq_fiberSpace d (matFinsuppLinear d M C hM c))
      (.of_forall fun s ↦ ?_)
    let t := s ∪ c.support
    have hinner : ∀ i : DimIdx d, matVecApply d M c i = ∑ j ∈ t, M i j * c j := fun i ↦ by
      unfold matVecApply
      refine Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hj, mul_zero]
    have hnorm_t : ∑ j ∈ t, ‖c j‖ ^ 2 = ‖finsuppToFiber d c‖ ^ 2 := by
      rw [norm_sq_finsuppToFiber]
      refine (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.mp hj, norm_zero, zero_pow two_ne_zero]
    calc ∑ i ∈ s, ‖matVecApply d M c i‖ ^ 2
        ≤ ∑ i ∈ t, ‖matVecApply d M c i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ i ∈ t, ‖∑ j ∈ t, M i j * c j‖ ^ 2 := by simp_rw [hinner]
      _ ≤ C ^ 2 * ∑ j ∈ t, ‖c j‖ ^ 2 := hM t c
      _ = C ^ 2 * ‖finsuppToFiber d c‖ ^ 2 := by rw [hnorm_t]
  exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg _))

/-- Bounded operator on `FiberSpace d` associated to an infinite matrix `M` satisfying
`IsMatrixBounded d M C`. -/
noncomputable def matrixOp (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hM : IsMatrixBounded d M C) : FiberSpace d →L[ℂ] FiberSpace d :=
  (matFinsuppLinear d M C hM).extendOfNorm (finsuppToFiber d)

lemma norm_matrixOp_le (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hM : IsMatrixBounded d M C) : ‖matrixOp d M C hC hM‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_finsuppToFiber d) hC
    (norm_matFinsuppLinear_le d M C hC hM)

lemma matrixOp_entry (d : Option ℕ) (M : DimIdx d → DimIdx d → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hM : IsMatrixBounded d M C) (i j : DimIdx d) :
    ⟪fiberVec d i, matrixOp d M C hC hM (fiberVec d j)⟫_ℂ = M i j := by
  have heq_vec : finsuppToFiber d (Finsupp.single j (1 : ℂ)) = fiberVec d j := by
    ext k
    rw [finsuppToFiber_apply, Finsupp.single_apply, fiberVec, lp.single_apply, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [← heq_vec, matrixOp,
    LinearMap.extendOfNorm_eq (denseRange_finsuppToFiber d)
      ⟨C, norm_matFinsuppLinear_le d M C hC hM⟩,
    inner_fiberVec_left]
  change matVecApply d M (Finsupp.single j (1 : ℂ)) i = M i j
  simp [matVecApply]

end MatrixOpSection

/-! ### Pointwise Fiber Operators on `CenterSpec` -/

section FiberOpConstruction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant]
  (D : TypeIDecomp (leftRegularVNA μ))
  (P : PlancherelFrame μ D)

lemma tendsto_dimIdxFinset (d : Option ℕ) :
    Tendsto (dimIdxFinset d) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let N : ℕ := (s.image (dimIdxNat d)).sup id + 1
  refine ⟨N, fun n hn i hi ↦ ?_⟩
  rw [mem_dimIdxFinset]
  have hle : dimIdxNat d i ≤ (s.image (dimIdxNat d)).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem (dimIdxNat d) hi)
  omega

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
lemma p0_zeta (d : Option ℕ) : D.p d (dimIdxZero d) (P.ζ d) = P.ζ d := by
  have hmul : D.p d (dimIdxZero d) * cornerProj μ D d = cornerProj μ D d := by
    change D.p d (dimIdxZero d) * (D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)) =
      D.p d (dimIdxZero d) * rightProj μ D d (dimIdxZero d)
    rw [← mul_assoc, (D.p_proj d (dimIdxZero d)).isIdempotentElem.eq]
  calc D.p d (dimIdxZero d) (P.ζ d)
      = D.p d (dimIdxZero d) (cornerProj μ D d (P.ζ d)) := by rw [P.ζ_corner d]
    _ = (D.p d (dimIdxZero d) * cornerProj μ D d) (P.ζ d) := rfl
    _ = cornerProj μ D d (P.ζ d) := by rw [hmul]
    _ = P.ζ d := P.ζ_corner d

lemma p0_centerAlg_zeta (d : Option ℕ) (a : centerAlg μ D P d) :
    D.p d (dimIdxZero d) ((a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)) =
      (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) := by
  have hcomm := (leftRegularVNA μ).mul_comm_of_mem_center
    (centerAlg_subset_center μ D P d a.2) (D.p_mem d (dimIdxZero d))
  calc D.p d (dimIdxZero d) ((a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d))
      = (D.p d (dimIdxZero d) * (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (P.ζ d) := rfl
    _ = ((a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * D.p d (dimIdxZero d)) (P.ζ d) := by rw [← hcomm]
    _ = (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (D.p d (dimIdxZero d) (P.ζ d)) := rfl
    _ = (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) := by rw [p0_zeta μ D P d]

/-- Pointwise matrix entries of `T ∈ opStarAlg μ D P` at `ω : CenterSpec μ D P d`. -/
noncomputable def fiberMatrix (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) (ω : CenterSpec μ D P d) (i j : DimIdx d) : ℂ :=
  ω ⟨D.matrixCoord d i j T, matrixCoord_mem_centerAlg μ D P d i j hT⟩

/-- Closed locus in `CenterSpec μ D P d` where `fiberMatrix μ D P d T hT ω` is bounded by
`‖T‖`. -/
def boundSet (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) : Set (CenterSpec μ D P d) :=
  {ω | IsMatrixBounded d (fiberMatrix μ D P d T hT ω) ‖T‖}

lemma isClosed_boundSet (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) : IsClosed (boundSet μ D P d T hT) := by
  have heq : boundSet μ D P d T hT =
      ⋂ (s : Finset (DimIdx d)), ⋂ (c : DimIdx d → ℂ),
        {ω : CenterSpec μ D P d |
          ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 ≤
            ‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2} := by
    ext ω
    simp [boundSet, IsMatrixBounded]
  rw [heq]
  refine isClosed_iInter fun s ↦ isClosed_iInter fun c ↦ ?_
  refine isClosed_le ?_ continuous_const
  refine continuous_finsetSum s fun i _ ↦ ?_
  refine ((continuous_finsetSum s fun j _ ↦ ?_).norm).pow 2
  exact (CenterSpec.continuous_apply μ D P _).mul continuous_const

lemma measurableSet_boundSet (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) : MeasurableSet (boundSet μ D P d T hT) :=
  (isClosed_boundSet μ D P d T hT).measurableSet

private lemma ae_boundSet_finset (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) (s : Finset (DimIdx d)) (c : DimIdx d → ℂ) :
    ∀ᵐ ω ∂(specMeasure μ D P d),
      ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 ≤
        ‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2 := by
  let ψ : C(CenterSpec μ D P d, ℝ) :=
    ⟨fun ω ↦ ‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2 -
        ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2,
      continuous_const.sub (continuous_finsetSum s fun i _ ↦
        ((continuous_finsetSum s fun j _ ↦
          (CenterSpec.continuous_apply μ D P _).mul continuous_const).norm).pow 2)⟩
  have hnonneg : ∀ a : centerAlg μ D P d,
      0 ≤ ∫ ω, ‖ω a‖ ^ 2 * ψ ω ∂(specMeasure μ D P d) := by
    intro a
    let x : Lp ℂ 2 μ := (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)
    have hx_p0 : D.p d (dimIdxZero d) x = x := p0_centerAlg_zeta μ D P d a
    let v : Lp ℂ 2 μ := ∑ j ∈ s, c j • D.u d j x
    have hv_norm_sq : ‖v‖ ^ 2 = (∑ j ∈ s, ‖c j‖ ^ 2) * ‖x‖ ^ 2 := by
      have hre : ((‖v‖ ^ 2 : ℝ) : ℂ) = (((∑ j ∈ s, ‖c j‖ ^ 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.ofReal_pow]
        rw [← hvv, sum_inner]
        have hterm : ∀ j ∈ s, ⟪c j • D.u d j x, v⟫_ℂ = ((‖c j‖ ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
          intro j hj
          rw [inner_sum, Finset.sum_eq_single j]
          · rw [inner_smul_left, inner_smul_right]
            have hux : ⟪D.u d j x, D.u d j x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), D.norm_u_apply d j x, hx_p0]
              simp [Complex.ofReal_pow]
            have hcc : starRingEnd ℂ (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hux, ← mul_assoc, hcc, Complex.ofReal_mul]
          · intro k _ hkj
            rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint]
            change starRingEnd ℂ (c j) * (c k * ⟪x, (star (D.u d j) * D.u d k) x⟫_ℂ) = 0
            simp [D.star_u_mul_u d j k, Ne.symm hkj]
          · intro hnj; exact (hnj hj).elim
        rw [Finset.sum_congr rfl hterm]
        push_cast
        rw [← Finset.sum_mul]
      exact_mod_cast hre
    let b : DimIdx d → centerAlg μ D P d := fun i ↦
      (∑ j ∈ s, c j • ⟨D.matrixCoord d i j T, matrixCoord_mem_centerAlg μ D P d i j hT⟩) * a
    have hb_apply : ∀ i : DimIdx d,
        (b i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) = star (D.u d i) (T v) := fun i ↦ by
      have hb_val : (b i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
          (∑ j ∈ s, c j • D.matrixCoord d i j T) * (a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
        simp [b]
      have h1 : (b i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) =
          ∑ j ∈ s, c j • D.matrixCoord d i j T x := by
        rw [hb_val]
        change (∑ j ∈ s, c j • D.matrixCoord d i j T) x = _
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      have h0 := congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ S x) (D.matrixCoord_mul_p0 d i j T)
      change D.matrixCoord d i j T (D.p d (dimIdxZero d) x) = star (D.u d i) (T (D.u d j x)) at h0
      rwa [hx_p0] at h0
    have hb_eval : ∀ (i : DimIdx d) (ω : CenterSpec μ D P d),
        ‖ω (b i)‖ ^ 2 = ‖ω a‖ ^ 2 * ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 := by
      intro i ω
      have hmul : ω (b i) =
          (∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j) * ω a := by
        have hsum_eval : ω (∑ j ∈ s, c j •
            (⟨D.matrixCoord d i j T, matrixCoord_mem_centerAlg μ D P d i j hT⟩ :
              centerAlg μ D P d)) =
            ∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j := by
          change CenterSpec.toChar μ D P ω (∑ j ∈ s, _) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
          rfl
        rw [CenterSpec.apply_mul μ D P ω _ a, hsum_eval]
      rw [hmul, norm_mul, mul_pow, mul_comm]
    have hcont1 : Continuous (fun ω : CenterSpec μ D P d ↦
        ‖ω a‖ ^ 2 * (‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2)) :=
      (((CenterSpec.continuous_apply μ D P a).norm).pow 2).mul continuous_const
    have hcont2 : Continuous (fun ω : CenterSpec μ D P d ↦
        ‖ω a‖ ^ 2 * ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2) :=
      (((CenterSpec.continuous_apply μ D P a).norm).pow 2).mul
        (continuous_finsetSum s fun i _ ↦
          ((continuous_finsetSum s fun j _ ↦
            (CenterSpec.continuous_apply μ D P _).mul continuous_const).norm).pow 2)
    have hsub_eq : (fun ω : CenterSpec μ D P d ↦ ‖ω a‖ ^ 2 * ψ ω) =
        fun ω ↦ ‖ω a‖ ^ 2 * (‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2) -
          ‖ω a‖ ^ 2 * ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 := by
      ext ω
      exact mul_sub _ _ _
    rw [hsub_eq, integral_sub
      (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hint1 : ∫ ω, ‖ω a‖ ^ 2 * (‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2) ∂(specMeasure μ D P d) =
        ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [integral_mul_const, integral_norm_sq_eq_norm_apply_sq μ D P d a, hv_norm_sq]
      ring
    have hint2 : ∫ ω, ‖ω a‖ ^ 2 *
        ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 ∂(specMeasure μ D P d) =
        ∑ i ∈ s, ‖D.p d i (T v)‖ ^ 2 := by
      have hfn : (fun ω : CenterSpec μ D P d ↦
          ‖ω a‖ ^ 2 * ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2) =
          fun ω ↦ ∑ i ∈ s, ‖ω (b i)‖ ^ 2 := by
        ext ω
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (hb_eval i ω).symm
      have hint_b (i : DimIdx d) :
          Integrable (fun ω : CenterSpec μ D P d ↦ ‖ω (b i)‖ ^ 2) (specMeasure μ D P d) :=
        (((CenterSpec.continuous_apply μ D P (b i)).norm).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hfn, integral_finsetSum s (fun i _ ↦ hint_b i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_norm_sq_eq_norm_apply_sq μ D P d (b i), hb_apply i,
        D.norm_star_u_apply d i (T v)]
    have hle : ∑ i ∈ s, ‖D.p d i (T v)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖v‖ ^ 2 := by
      have hhas := (hasSum_projSup_of_orth (fun i ↦ D.p_proj d i) (D.p_orth d) (T v)).2
      rw [D.p_sup d] at hhas
      calc ∑ i ∈ s, ‖D.p d i (T v)‖ ^ 2
          ≤ ∑' i : DimIdx d, ‖D.p d i (T v)‖ ^ 2 :=
            hhas.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
        _ = ‖D.z d (T v)‖ ^ 2 := hhas.tsum_eq
        _ ≤ ‖T v‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (D.z d (T v)), norm_nonneg (T v)])
              (norm_proj_apply_le (D.z_proj d) (T v))
        _ ≤ (‖T‖ * ‖v‖) ^ 2 :=
            sq_le_sq' (by nlinarith [norm_nonneg T, norm_nonneg v, norm_nonneg (T v)])
              (T.le_opNorm v)
        _ = ‖T‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
    rw [hint1, hint2]
    linarith
  filter_upwards [ae_nonneg_of_forall_integral_norm_sq_mul_nonneg μ D P d ψ hnonneg] with ω hω
  change 0 ≤ ‖T‖ ^ 2 * ∑ j ∈ s, ‖c j‖ ^ 2 -
    ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * c j‖ ^ 2 at hω
  linarith

/-- Every operator `T ∈ opStarAlg μ D P` has a `‖T‖`-bounded pointwise matrix almost everywhere
with respect to `specMeasure μ D P d`. -/
lemma ae_mem_boundSet (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) :
    ∀ᵐ ω ∂(specMeasure μ D P d), ω ∈ boundSet μ D P d T hT := by
  have hrat : ∀ᵐ ω ∂(specMeasure μ D P d),
      ∀ (s : Finset (DimIdx d)) (q : DimIdx d →₀ ℚ × ℚ),
        ∑ i ∈ s, ‖∑ j ∈ s, fiberMatrix μ D P d T hT ω i j * ratPairToComplex (q j)‖ ^ 2 ≤
          ‖T‖ ^ 2 * ∑ j ∈ s, ‖ratPairToComplex (q j)‖ ^ 2 := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro q
    exact ae_boundSet_finset μ D P d T hT s (fun j ↦ ratPairToComplex (q j))
  filter_upwards [hrat] with ω hω
  exact (isMatrixBounded_iff_rat d (fiberMatrix μ D P d T hT ω) ‖T‖).mpr hω

/-- Pointwise fiber operator on `FiberSpace d` associated to `T ∈ opStarAlg μ D P` at
`ω : CenterSpec μ D P d` (set to `0` off the full-measure closed set `boundSet`). -/
noncomputable def fiberOp (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) (ω : CenterSpec μ D P d) :
    FiberSpace d →L[ℂ] FiberSpace d :=
  @dite _ (ω ∈ boundSet μ D P d T hT) (Classical.propDecidable _)
    (fun h ↦ matrixOp d (fiberMatrix μ D P d T hT ω) ‖T‖ (norm_nonneg T) h)
    (fun _ ↦ 0)

lemma norm_fiberOp_le (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) (ω : CenterSpec μ D P d) :
    ‖fiberOp μ D P d T hT ω‖ ≤ ‖T‖ := by
  unfold fiberOp
  split_ifs with h
  · exact norm_matrixOp_le d _ ‖T‖ (norm_nonneg T) h
  · rw [norm_zero]; exact norm_nonneg T

lemma fiberOp_entry_of_mem (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) {ω : CenterSpec μ D P d}
    (hω : ω ∈ boundSet μ D P d T hT) (i j : DimIdx d) :
    ⟪fiberVec d i, fiberOp μ D P d T hT ω (fiberVec d j)⟫_ℂ =
      fiberMatrix μ D P d T hT ω i j := by
  simp only [fiberOp, dite_eq_left_of_eq_true (eq_true hω)]
  exact matrixOp_entry d _ ‖T‖ (norm_nonneg T) hω i j

lemma measurable_fiberOp_entry (d : Option ℕ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : T ∈ opStarAlg μ D P) (i j : DimIdx d) :
    Measurable (fun ω : CenterSpec μ D P d ↦
      ⟪fiberVec d i, fiberOp μ D P d T hT ω (fiberVec d j)⟫_ℂ) := by
  have heq : (fun ω : CenterSpec μ D P d ↦
      ⟪fiberVec d i, fiberOp μ D P d T hT ω (fiberVec d j)⟫_ℂ) =
      Set.indicator (boundSet μ D P d T hT) (fun ω ↦ fiberMatrix μ D P d T hT ω i j) := by
    ext ω
    by_cases hω : ω ∈ boundSet μ D P d T hT
    · rw [Set.indicator_of_mem hω, fiberOp_entry_of_mem μ D P d T hT hω i j]
    · rw [Set.indicator_of_notMem hω]
      simp only [fiberOp, dite_eq_right_of_eq_false (eq_false hω), zero_apply, inner_zero_right]
  rw [heq]
  exact (CenterSpec.measurable_apply μ D P _).indicator (measurableSet_boundSet μ D P d T hT)

lemma fiberOp_zero (d : Option ℕ) (ω : CenterSpec μ D P d) :
    fiberOp μ D P d 0 (opStarAlg μ D P).zero_mem ω = 0 := by
  have hnorm : ‖fiberOp μ D P d 0 (opStarAlg μ D P).zero_mem ω‖ ≤ 0 := by
    simpa only [norm_zero] using norm_fiberOp_le μ D P d 0 (opStarAlg μ D P).zero_mem ω
  exact norm_le_zero_iff.mp hnorm

lemma fiberOp_one_of_mem (d : Option ℕ) {ω : CenterSpec μ D P d}
    (hω : ω ∈ boundSet μ D P d 1 (opStarAlg μ D P).one_mem)
    (hz : ω ⟨D.z d, z_mem_centerAlg μ D P d⟩ = 1) :
    fiberOp μ D P d 1 (opStarAlg μ D P).one_mem ω =
      ContinuousLinearMap.id ℂ (FiberSpace d) := by
  refine fiberOp_ext_entries d fun i j ↦ ?_
  rw [fiberOp_entry_of_mem μ D P d 1 _ hω i j, ContinuousLinearMap.id_apply,
    inner_fiberVec_fiberVec]
  have hm : D.matrixCoord d i j (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = if i = j then D.z d else 0 := by
    simpa only [one_mul] using D.matrixCoord_of_mem_center d i j (leftRegularVNA μ).center.one_mem
  have hsub : (⟨D.matrixCoord d i j 1,
      matrixCoord_mem_centerAlg μ D P d i j (opStarAlg μ D P).one_mem⟩ : centerAlg μ D P d) =
      if i = j then ⟨D.z d, z_mem_centerAlg μ D P d⟩ else 0 := by
    apply Subtype.ext
    split_ifs with hij
    · simpa [hij] using hm
    · simpa [hij] using hm
  unfold fiberMatrix
  rw [hsub]
  split_ifs with hij
  · exact hz
  · exact CenterSpec.apply_zero μ D P ω

lemma fiberOp_add_of_mem (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P)
    {ω : CenterSpec μ D P d}
    (hω₁ : ω ∈ boundSet μ D P d T₁ hT₁) (hω₂ : ω ∈ boundSet μ D P d T₂ hT₂)
    (hω12 : ω ∈ boundSet μ D P d (T₁ + T₂) ((opStarAlg μ D P).add_mem hT₁ hT₂)) :
    fiberOp μ D P d (T₁ + T₂) ((opStarAlg μ D P).add_mem hT₁ hT₂) ω =
      fiberOp μ D P d T₁ hT₁ ω + fiberOp μ D P d T₂ hT₂ ω := by
  refine fiberOp_ext_entries d fun i j ↦ ?_
  rw [add_apply, inner_add_right,
    fiberOp_entry_of_mem μ D P d _ _ hω12,
    fiberOp_entry_of_mem μ D P d _ _ hω₁,
    fiberOp_entry_of_mem μ D P d _ _ hω₂]
  have hsub : (⟨D.matrixCoord d i j (T₁ + T₂),
      matrixCoord_mem_centerAlg μ D P d i j ((opStarAlg μ D P).add_mem hT₁ hT₂)⟩ :
        centerAlg μ D P d) =
      ⟨D.matrixCoord d i j T₁, matrixCoord_mem_centerAlg μ D P d i j hT₁⟩ +
      ⟨D.matrixCoord d i j T₂, matrixCoord_mem_centerAlg μ D P d i j hT₂⟩ :=
    Subtype.ext (D.matrixCoord_add d i j T₁ T₂)
  unfold fiberMatrix
  rw [hsub, CenterSpec.apply_add]

lemma fiberOp_sub_of_mem (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P)
    {ω : CenterSpec μ D P d}
    (hω₁ : ω ∈ boundSet μ D P d T₁ hT₁) (hω₂ : ω ∈ boundSet μ D P d T₂ hT₂)
    (hω12 : ω ∈ boundSet μ D P d (T₁ - T₂) ((opStarAlg μ D P).sub_mem hT₁ hT₂)) :
    fiberOp μ D P d (T₁ - T₂) ((opStarAlg μ D P).sub_mem hT₁ hT₂) ω =
      fiberOp μ D P d T₁ hT₁ ω - fiberOp μ D P d T₂ hT₂ ω := by
  refine fiberOp_ext_entries d fun i j ↦ ?_
  rw [sub_apply, inner_sub_right,
    fiberOp_entry_of_mem μ D P d _ _ hω12,
    fiberOp_entry_of_mem μ D P d _ _ hω₁,
    fiberOp_entry_of_mem μ D P d _ _ hω₂]
  have hsub : (⟨D.matrixCoord d i j (T₁ - T₂),
      matrixCoord_mem_centerAlg μ D P d i j ((opStarAlg μ D P).sub_mem hT₁ hT₂)⟩ :
        centerAlg μ D P d) =
      ⟨D.matrixCoord d i j T₁, matrixCoord_mem_centerAlg μ D P d i j hT₁⟩ -
      ⟨D.matrixCoord d i j T₂, matrixCoord_mem_centerAlg μ D P d i j hT₂⟩ :=
    Subtype.ext (D.matrixCoord_sub d i j T₁ T₂)
  unfold fiberMatrix
  rw [hsub, CenterSpec.apply_sub]

lemma fiberOp_smul_of_mem (d : Option ℕ) (c : ℂ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ opStarAlg μ D P) {ω : CenterSpec μ D P d}
    (hω : ω ∈ boundSet μ D P d T hT)
    (hωc : ω ∈ boundSet μ D P d (c • T) ((opStarAlg μ D P).smul_mem hT c)) :
    fiberOp μ D P d (c • T) ((opStarAlg μ D P).smul_mem hT c) ω =
      c • fiberOp μ D P d T hT ω := by
  refine fiberOp_ext_entries d fun i j ↦ ?_
  rw [smul_apply, inner_smul_right,
    fiberOp_entry_of_mem μ D P d _ _ hωc,
    fiberOp_entry_of_mem μ D P d _ _ hω]
  have hsub : (⟨D.matrixCoord d i j (c • T),
      matrixCoord_mem_centerAlg μ D P d i j ((opStarAlg μ D P).smul_mem hT c)⟩ :
        centerAlg μ D P d) =
      c • ⟨D.matrixCoord d i j T, matrixCoord_mem_centerAlg μ D P d i j hT⟩ :=
    Subtype.ext (D.matrixCoord_smul d i j c T)
  unfold fiberMatrix
  rw [hsub, CenterSpec.apply_smul]

lemma fiberOp_star_of_mem (d : Option ℕ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ opStarAlg μ D P) {ω : CenterSpec μ D P d}
    (hω : ω ∈ boundSet μ D P d T hT)
    (hωs : ω ∈ boundSet μ D P d (star T) (star_mem hT)) :
    fiberOp μ D P d (star T) (star_mem hT) ω =
      star (fiberOp μ D P d T hT ω) := by
  rw [fiberOp_eq_star_iff_entries]
  intro i j
  rw [fiberOp_entry_of_mem μ D P d _ _ hωs, fiberOp_entry_of_mem μ D P d _ _ hω]
  have hsub : (⟨D.matrixCoord d i j (star T),
      matrixCoord_mem_centerAlg μ D P d i j (star_mem hT)⟩ :
        centerAlg μ D P d) =
      star ⟨D.matrixCoord d j i T, matrixCoord_mem_centerAlg μ D P d j i hT⟩ :=
    Subtype.ext (D.matrixCoord_star d i j T)
  unfold fiberMatrix
  rw [hsub, CenterSpec.apply_star]

/-- Auxiliary `lintegral` norm-square identity for elements of `centerAlg μ D P d`. -/
lemma lintegral_ofReal_norm_sq_eq (d : Option ℕ) (a : centerAlg μ D P d) :
    ∫⁻ ω, ENNReal.ofReal (‖ω a‖ ^ 2) ∂(specMeasure μ D P d) =
      ENNReal.ofReal (‖(a : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2) := by
  have hcont : Continuous (fun ω : CenterSpec μ D P d ↦ ‖ω a‖ ^ 2) :=
    ((CenterSpec.continuous_apply μ D P a).norm).pow 2
  rw [← integral_norm_sq_eq_norm_apply_sq μ D P d a,
    ofReal_integral_eq_lintegral_ofReal
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (.of_forall fun _ ↦ sq_nonneg _)]

/-- Product compatibility: `fiberOp` is multiplicative almost everywhere on `CenterSpec`. -/
lemma ae_fiberOp_mul (d : Option ℕ) {T₁ T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₁ : T₁ ∈ opStarAlg μ D P) (hT₂ : T₂ ∈ opStarAlg μ D P) :
    ∀ᵐ ω ∂(specMeasure μ D P d),
      fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω =
        fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω := by
  have hentry : ∀ i j : DimIdx d, ∀ᵐ ω ∂(specMeasure μ D P d),
      ⟪fiberVec d i,
        fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i,
        (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ := by
    intro i j
    let m₁ : DimIdx d → centerAlg μ D P d := fun k ↦
      ⟨D.matrixCoord d i k T₁, matrixCoord_mem_centerAlg μ D P d i k hT₁⟩
    let m₂ : DimIdx d → centerAlg μ D P d := fun k ↦
      ⟨D.matrixCoord d k j T₂, matrixCoord_mem_centerAlg μ D P d k j hT₂⟩
    let m₁₂ : centerAlg μ D P d :=
      ⟨D.matrixCoord d i j (T₁ * T₂),
        matrixCoord_mem_centerAlg μ D P d i j ((opStarAlg μ D P).mul_mem hT₁ hT₂)⟩
    let partSum : ℕ → centerAlg μ D P d := fun n ↦ ∑ k ∈ dimIdxFinset d n, m₁ k * m₂ k
    have hhas := D.hasSum_matrixCoord_mul_of_mem_range_p0 d i j
      (opStarAlg_le_leftRegularVNA μ D P hT₁) (opStarAlg_le_leftRegularVNA μ D P hT₂)
      (p0_zeta μ D P d)
    have hconv_vec : Tendsto (fun n ↦ (partSum n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d))
        atTop (𝓝 ((m₁₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d))) := by
      have heq : (fun n ↦ (partSum n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)) =
          fun n ↦ ∑ k ∈ dimIdxFinset d n,
            (D.matrixCoord d i k T₁ * D.matrixCoord d k j T₂) (P.ζ d) := by
        funext n
        have hcoe : (partSum n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
            ∑ k ∈ dimIdxFinset d n, D.matrixCoord d i k T₁ * D.matrixCoord d k j T₂ := by
          simp [partSum, m₁, m₂]
        rw [hcoe]
        simp only [FunLike.coe_sum, Finset.sum_apply]
      rw [heq]
      exact hhas.comp (tendsto_dimIdxFinset d)
    have hnorm0 : Tendsto (fun n ↦ ‖((partSum n - m₁₂ : centerAlg μ D P d) :
        Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ ((partSum n - m₁₂ : centerAlg μ D P d) :
          Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)) atTop (𝓝 0) := by
        have hfun : (fun n ↦ ((partSum n - m₁₂ : centerAlg μ D P d) :
            Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)) =
            fun n ↦ (partSum n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) -
              (m₁₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d) :=
          funext fun n ↦ by simp [sub_apply]
        rw [hfun]
        have h0 := hconv_vec.sub
          (tendsto_const_nhds (x := (m₁₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)))
        simpa only [sub_self] using h0
      simpa only [norm_zero, zero_pow two_ne_zero] using (hsub.norm).pow 2
    have hex : ∀ r : ℕ, ∃ n : ℕ, r ≤ n ∧
        ‖((partSum n - m₁₂ : centerAlg μ D P d) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2 <
          (1 / 2 : ℝ) ^ r := by
      intro r
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm0) ((1 / 2 : ℝ) ^ r) hpos
      refine ⟨max N r, le_max_right N r, ?_⟩
      have h1 := hN (max N r) (le_max_left N r)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1
    choose ψ hψ_ge hψ using hex
    have hψ_top : Tendsto ψ atTop atTop :=
      tendsto_atTop_mono hψ_ge tendsto_id
    let gErr : ℕ → CenterSpec μ D P d → ℝ≥0∞ :=
      fun r ω ↦ ENNReal.ofReal (‖ω (partSum (ψ r) - m₁₂)‖ ^ 2)
    have hgErr_meas : ∀ r, Measurable (gErr r) := fun r ↦
      (ENNReal.continuous_ofReal.comp
        (((CenterSpec.continuous_apply μ D P (partSum (ψ r) - m₁₂)).norm).pow 2)).measurable
    have hfin_int : ∫⁻ ω, ∑' r : ℕ, gErr r ω ∂(specMeasure μ D P d) ≠ ⊤ := by
      rw [lintegral_tsum (f := gErr) (fun r ↦ (hgErr_meas r).aemeasurable)]
      refine ne_of_lt <| calc
        ∑' r : ℕ, ∫⁻ ω, gErr r ω ∂(specMeasure μ D P d)
          = ∑' r : ℕ, ENNReal.ofReal (‖((partSum (ψ r) - m₁₂ : centerAlg μ D P d) :
              Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (P.ζ d)‖ ^ 2) := by
            congr 1; ext r; exact lintegral_ofReal_norm_sq_eq μ D P d _
        _ ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
            tsum_le_tsum fun r ↦ ENNReal.ofReal_le_ofReal (hψ r).le
        _ = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ r) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_two)]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ ω ∂(specMeasure μ D P d), ∑' r : ℕ, gErr r ω < ⊤ :=
      ae_lt_top (Measurable.tsum hgErr_meas) hfin_int
    filter_upwards [ae_mem_boundSet μ D P d T₁ hT₁, ae_mem_boundSet μ D P d T₂ hT₂,
      ae_mem_boundSet μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂),
      hae_fin] with ω hω₁ hω₂ hω12 hfin
    have hparseval : HasSum (fun k : DimIdx d ↦
        fiberMatrix μ D P d T₁ hT₁ ω i k * fiberMatrix μ D P d T₂ hT₂ ω k j)
        ⟪fiberVec d i, (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ := by
      have hp := (fiberBasis d).hasSum_inner_mul_inner
        (star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i))
        (fiberOp μ D P d T₂ hT₂ ω (fiberVec d j))
      have hterm : ∀ k : DimIdx d,
          ⟪star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i), fiberBasis d k⟫_ℂ *
            ⟪fiberBasis d k, fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ =
          fiberMatrix μ D P d T₁ hT₁ ω i k * fiberMatrix μ D P d T₂ hT₂ ω k j := fun k ↦ by
        rw [fiberBasis_apply, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left,
          fiberOp_entry_of_mem μ D P d T₁ hT₁ hω₁ i k,
          fiberOp_entry_of_mem μ D P d T₂ hT₂ hω₂ k j]
      have hlim : ⟪star (fiberOp μ D P d T₁ hT₁ ω) (fiberVec d i),
          fiberOp μ D P d T₂ hT₂ ω (fiberVec d j)⟫_ℂ =
          ⟪fiberVec d i,
            (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        rfl
      simpa only [hterm, hlim] using hp
    have hpart_eval : ∀ n : ℕ, ω (partSum n) =
        ∑ k ∈ dimIdxFinset d n,
          fiberMatrix μ D P d T₁ hT₁ ω i k * fiberMatrix μ D P d T₂ hT₂ ω k j := fun n ↦ by
      change CenterSpec.toChar μ D P ω (∑ k ∈ dimIdxFinset d n, m₁ k * m₂ k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]
      rfl
    have htend1 : Tendsto (fun r ↦ ω (partSum (ψ r))) atTop
        (𝓝 ⟪fiberVec d i,
          (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ) := by
      have hmono_lim : Tendsto (fun n ↦ ω (partSum n)) atTop
          (𝓝 ⟪fiberVec d i,
            (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ) := by
        simp_rw [hpart_eval]
        exact hparseval.comp (tendsto_dimIdxFinset d)
      exact hmono_lim.comp hψ_top
    have hsum_real : Summable (fun r : ℕ ↦ ‖ω (partSum (ψ r) - m₁₂)‖ ^ 2) := by
      have hs := ENNReal.summable_toReal hfin.ne
      simpa only [gErr, ENNReal.toReal_ofReal (sq_nonneg _)] using hs
    have hdiff0 : Tendsto (fun r ↦ ω (partSum (ψ r)) - ω m₁₂) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq0 := hsum_real.tendsto_atTop_zero
      have hsqrt := hsq0.sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
        CenterSpec.apply_sub μ D P ω] using hsqrt
    have htend2 : Tendsto (fun r ↦ ω (partSum (ψ r))) atTop (𝓝 (ω m₁₂)) := by
      simpa only [zero_add, sub_add_cancel] using hdiff0.add (tendsto_const_nhds (x := ω m₁₂))
    have hlim_eq := tendsto_nhds_unique htend2 htend1
    rw [fiberOp_entry_of_mem μ D P d (T₁ * T₂) _ hω12 i j]
    exact hlim_eq
  have hall : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ i j : DimIdx d,
      ⟪fiberVec d i,
        fiberOp μ D P d (T₁ * T₂) ((opStarAlg μ D P).mul_mem hT₁ hT₂) ω (fiberVec d j)⟫_ℂ =
      ⟪fiberVec d i,
        (fiberOp μ D P d T₁ hT₁ ω * fiberOp μ D P d T₂ hT₂ ω) (fiberVec d j)⟫_ℂ := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hentry i j
  filter_upwards [hall] with ω hω
  exact fiberOp_ext_entries d hω

/-- **Simultaneous strong-convergence subsequence extraction**: if a sequence `S m ∈ opStarAlg`
converges strongly to `target ∈ leftRegularVNA μ` on the columns `D.u d j (P.ζ d)` and the
matrix coordinates of `target` lie in `centerAlg μ D P d`, then along a single strictly increasing
subsequence `φ`, `fiberOp (S (φ k)) ω` converges strongly on every basis vector `fiberVec d j` to
`targetOp ω` for `specMeasure`-almost every `ω`. -/
lemma exists_subseq_fiberOp_tendsto_ae (d : Option ℕ)
    (S : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hS : ∀ m, S m ∈ opStarAlg μ D P)
    (target : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (htarget : target ∈ leftRegularVNA μ)
    (htarget_alg : ∀ i j : DimIdx d, D.matrixCoord d i j target ∈ centerAlg μ D P d)
    (targetOp : CenterSpec μ D P d → (FiberSpace d →L[ℂ] FiberSpace d))
    (htargetOp_ae : ∀ᵐ ω ∂(specMeasure μ D P d), ∀ i j : DimIdx d,
      ⟪fiberVec d i, targetOp ω (fiberVec d j)⟫_ℂ =
        ω ⟨D.matrixCoord d i j target, htarget_alg i j⟩)
    (hconv : ∀ j : DimIdx d,
      Tendsto (fun m ↦ S m (D.u d j (P.ζ d))) atTop (𝓝 (target (D.u d j (P.ζ d))))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂(specMeasure μ D P d), ∀ j : DimIdx d,
        Tendsto (fun k ↦ fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j))
          atTop (𝓝 (targetOp ω (fiberVec d j))) := by
  have hex_step : ∀ (k b : ℕ), ∃ m : ℕ, b < m ∧
      ∀ j ∈ dimIdxFinset d (k + 1),
        ‖(S m - target) (D.u d j (P.ζ d))‖ ^ 2 < (1 / 2 : ℝ) ^ k := by
    intro k b
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hN : ∀ j : DimIdx d, ∃ N : ℕ, ∀ m ≥ N,
        ‖(S m - target) (D.u d j (P.ζ d))‖ ^ 2 < (1 / 2 : ℝ) ^ k := by
      intro j
      have hsub : Tendsto (fun m ↦ ‖(S m - target) (D.u d j (P.ζ d))‖ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m ↦ (S m - target) (D.u d j (P.ζ d))) atTop (𝓝 0) := by
          have h0' := (hconv j).sub (tendsto_const_nhds (x := target (D.u d j (P.ζ d))))
          simpa only [sub_self, sub_apply] using h0'
        simpa only [norm_zero, zero_pow two_ne_zero] using (h0.norm).pow 2
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsub) ((1 / 2 : ℝ) ^ k) hpos
      refine ⟨N, fun m hm ↦ ?_⟩
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      exact h1
    choose N hN using hN
    let M : ℕ := max (b + 1) ((dimIdxFinset d (k + 1)).sup N)
    refine ⟨M, by omega, fun j hj ↦ hN j M ?_⟩
    exact le_trans (Finset.le_sup hj) (le_max_right _ _)
  choose nextIdx hnext_gt hnext_bd using hex_step
  let φ : ℕ → ℕ := Nat.rec (nextIdx 0 0) (fun k prev ↦ nextIdx (k + 1) prev)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
  have hφ_bd : ∀ (k : ℕ) (j : DimIdx d), dimIdxNat d j ≤ k →
      ‖(S (φ k) - target) (D.u d j (P.ζ d))‖ ^ 2 < (1 / 2 : ℝ) ^ k := by
    intro k j hjk
    have hj_mem : j ∈ dimIdxFinset d (k + 1) := by
      rw [mem_dimIdxFinset]; omega
    cases k with
    | zero => exact hnext_bd 0 0 j hj_mem
    | succ k' => exact hnext_bd (k' + 1) (φ k') j hj_mem
  refine ⟨φ, hφ_strict, ?_⟩
  have hae_j : ∀ j : DimIdx d, ∀ᵐ ω ∂(specMeasure μ D P d),
      Tendsto (fun k ↦ fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j))
        atTop (𝓝 (targetOp ω (fiberVec d j))) := by
    intro j
    let diffAlg : ℕ → DimIdx d → centerAlg μ D P d := fun k i ↦
      ⟨D.matrixCoord d i j (S (φ k)), matrixCoord_mem_centerAlg μ D P d i j (hS (φ k))⟩ -
      ⟨D.matrixCoord d i j target, htarget_alg i j⟩
    let termErr : ℕ → DimIdx d → CenterSpec μ D P d → ℝ≥0∞ :=
      fun k i ω ↦ ENNReal.ofReal (‖ω (diffAlg k i)‖ ^ 2)
    have htermErr_meas : ∀ k i, Measurable (termErr k i) := fun k i ↦
      (ENNReal.continuous_ofReal.comp
        (((CenterSpec.continuous_apply μ D P (diffAlg k i)).norm).pow 2)).measurable
    let err : ℕ → CenterSpec μ D P d → ℝ≥0∞ := fun k ω ↦
      if dimIdxNat d j ≤ k then ∑' i : DimIdx d, termErr k i ω else 0
    have herr_meas : ∀ k, Measurable (err k) := fun k ↦ by
      unfold err
      split_ifs
      · exact Measurable.tsum fun i ↦ htermErr_meas k i
      · exact measurable_const
    have hcol_int : ∀ k, dimIdxNat d j ≤ k →
        ∫⁻ ω, err k ω ∂(specMeasure μ D P d) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k hk
      simp only [err, hk, ↓reduceIte]
      rw [lintegral_tsum (f := termErr k) (fun i ↦ (htermErr_meas k i).aemeasurable)]
      have hterm_int : ∀ i : DimIdx d,
          ∫⁻ ω, termErr k i ω ∂(specMeasure μ D P d) =
            ENNReal.ofReal (‖D.matrixCoord d i j (S (φ k) - target) (P.ζ d)‖ ^ 2) := fun i ↦ by
        rw [lintegral_ofReal_norm_sq_eq μ D P d (diffAlg k i)]
        congr 2
        have hsub : (diffAlg k i : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
            D.matrixCoord d i j (S (φ k) - target) :=
          (D.matrixCoord_sub d i j (S (φ k)) target).symm
        rw [hsub]
      simp_rw [hterm_int]
      have hhas := D.hasSum_norm_sq_matrixCoord_of_mem_range_p0 d j
        ((leftRegularVNA μ).sub_mem (opStarAlg_le_leftRegularVNA μ D P (hS (φ k))) htarget)
        (p0_zeta μ D P d)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq]
      exact ENNReal.ofReal_le_ofReal (hφ_bd k j hk).le
    have htot_fin : ∫⁻ ω, ∑' k : ℕ, err k ω ∂(specMeasure μ D P d) ≠ ⊤ := by
      rw [lintegral_tsum (f := err) (fun k ↦ (herr_meas k).aemeasurable)]
      refine ne_of_lt <| calc
        ∑' k : ℕ, ∫⁻ ω, err k ω ∂(specMeasure μ D P d)
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            refine tsum_le_tsum fun k ↦ ?_
            by_cases hk : dimIdxNat d j ≤ k
            · exact hcol_int k hk
            · simp only [err, hk, ↓reduceIte, lintegral_zero, zero_le]
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ ω ∂(specMeasure μ D P d), ∑' k : ℕ, err k ω < ⊤ :=
      ae_lt_top (Measurable.tsum herr_meas) htot_fin
    have hae_bd : ∀ᵐ ω ∂(specMeasure μ D P d),
        ∀ k : ℕ, ω ∈ boundSet μ D P d (S (φ k)) (hS (φ k)) := by
      rw [ae_all_iff]
      intro k
      exact ae_mem_boundSet μ D P d (S (φ k)) (hS (φ k))
    filter_upwards [hae_fin, hae_bd, htargetOp_ae] with ω hfin hbd htop
    have hsum_real : Summable (fun k : ℕ ↦ (err k ω).toReal) :=
      ENNReal.summable_toReal hfin.ne
    have herr_zero : Tendsto (fun k ↦ (err k ω).toReal) atTop (𝓝 0) :=
      hsum_real.tendsto_atTop_zero
    have herr_eq : ∀ᶠ k in atTop,
        (err k ω).toReal =
          ‖fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) -
            targetOp ω (fiberVec d j)‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop (dimIdxNat d j)] with k hk
      simp only [err, hk, ↓reduceIte, termErr]
      have hcoord : ∀ i : DimIdx d,
          ‖ω (diffAlg k i)‖ ^ 2 =
            ‖(fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) -
              targetOp ω (fiberVec d j)) i‖ ^ 2 := fun i ↦ by
        have hv : (fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) -
            targetOp ω (fiberVec d j)) i = ω (diffAlg k i) := by
          rw [← inner_fiberVec_left d i, inner_sub_right,
            fiberOp_entry_of_mem μ D P d (S (φ k)) (hS (φ k)) (hbd k) i j,
            htop i j]
          exact (CenterSpec.apply_sub μ D P ω _ _).symm
        rw [hv]
      simp_rw [hcoord]
      have hhas := hasSum_norm_sq_fiberSpace d
        (fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) - targetOp ω (fiberVec d j))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable,
        hhas.tsum_eq, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hnorm_sq0 : Tendsto (fun k ↦
        ‖fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) -
          targetOp ω (fiberVec d j)‖ ^ 2) atTop (𝓝 0) :=
      herr_zero.congr' herr_eq
    have hnorm0 : Tendsto (fun k ↦
        ‖fiberOp μ D P d (S (φ k)) (hS (φ k)) ω (fiberVec d j) -
          targetOp ω (fiberVec d j)‖) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm_sq0.sqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  rw [ae_all_iff]
  exact hae_j

end FiberOpConstruction

end Plancherel

end TopologicalGroup
