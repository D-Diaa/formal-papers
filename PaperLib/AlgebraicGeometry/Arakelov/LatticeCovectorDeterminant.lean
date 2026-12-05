module

public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.BoxPointCount
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.GramDistortion
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.LogCardCovolume
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.MinimaDuality
public import PaperLib.AlgebraicGeometry.Arakelov.CovectorVolume.NormDistortion

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Successive Minima, Gram-Determinant Distortion, and Log-Cardinality vs. $L^2$-Covolume Bounds

In Gillet and Soulé's arithmetic Hilbert–Samuel formula for ample Hermitian line bundles on regular
projective arithmetic varieties, passing from archimedean $L^2$ inner products on global sections to
discrete bounded-section counts unifies four geometry-of-numbers mechanisms on Euclidean lattices:
1. **Covector–Minima–Hadamard Duality & Hermite–Minkowski Defect**: relating `covectorSpanLattice b`
   to `covectorBasis b`, comparing covolume and $\sqrt{\det G(b)}$ with successive minima and
   defect, and proving Hermite–Minkowski reduction and covector minima transference.
2. **Basis-Lattice Enumeration & Gram-Determinant Covolume Bounds**: attaching `basisNormWeight b`,
   `basisLatticeNorm b`, and `basisSmallCoordFinset b R`, proving two-sided $L^2$ norm distortion
   and bounding `log #(basisSmallCoordFinset b R)` via `-(1 / 2) * log (det G(b)) + |ι| * log R`.
3. **Babai Triangular Covolume Density & Graded Lattice Hilbert–Samuel Limits**: unifying Babai
   box/ball asymptotics with `weightedArithChi` (`tendsto_basisSmallCoordFinset_of_poly_defect`).
4. **Concrete Producers, Hexagonal $A_2$ & Sheared Separation, and Sharpness**: combining
   $\mathbb{Z}^n$, $\mathrm{diag}(1/2, 2)\mathbb{Z}^2$, hexagonal $A_2$ ($7$ vs. $9$), integer
   shears, `polyShearBasis`, pre-asymptotic collapse, `mixedDiagBasis`, and exponential shift.

## Main declarations

- `covectorSpanLattice`, `hermiteDefectBound`, `dual_covectorSpanLattice`,
  `covectorSpanLattice_minima_covolume_defect_bounds`, `exists_zbasis_orthogonalityDefect_le`,
  `covectorSpanLattice_transference_bounds`.
- `basisNormWeight`, `basisLatticeNorm`, `basisSmallCoordFinset`, `mem_basisSmallCoordFinset_iff`,
  `basisLatticeNorm_two_sided_l2_bounds`, `basisSmallCoordFinset_log_card_bounds`.
- `triangularDiagWeight`, `triangularBoxFinset_log_card_sub_tendsto_weightedArithChi`,
  `tendsto_weightedDistortedLogCard_iff_weightedArithChi`,
  `tendsto_basisSmallCoordFinset_of_poly_defect`.
- `hexagonalBasis_unit_ball_vs_box_separation`, `planarProducers_four_way_separation`,
  `polyShearBasis`, `tendsto_polyShearBasis_hilbertSamuel`, `sharpness_preasymptotic_collapse`,
  `sharpness_mixed_curvature_basis_truncation`, `sharpness_exponential_distortion_shift`.
-/

@[expose] public section

open Module Submodule MeasureTheory
open scoped BigOperators RealInnerProductSpace Topology Matrix

namespace AlgebraicGeometry.Arakelov

/-! ### 1. Covector–Minima–Hadamard Duality and Hermite–Minkowski Defect Control -/

section CovectorSpanNoFintype
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Full $\mathbb{Z}$-lattice $\bigoplus_{i \in \iota} \mathbb{Z} b_i \subseteq E$ spanned over
$\mathbb{Z}$ by an $\mathbb{R}$-basis $b$ of a real inner product space $E$. -/
noncomputable def covectorSpanLattice (b : Module.Basis ι ℝ E) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range b)

/-- Definitional unfolding of `covectorSpanLattice` as `Submodule.span ℤ (Set.range b)`. -/
theorem covectorSpanLattice_def (b : Module.Basis ι ℝ E) :
    covectorSpanLattice b = Submodule.span ℤ (Set.range b) := rfl

private lemma basis_mem_covectorSpanLattice_aux (b : Module.Basis ι ℝ E) (i : ι) :
    b i ∈ covectorSpanLattice b := Submodule.subset_span (Set.mem_range_self i)

/-- Double duality `(covectorSpanLattice b)^∨^∨ = covectorSpanLattice b` for finite $\iota$. -/
theorem dual_dual_covectorSpanLattice [Finite ι] (b : Module.Basis ι ℝ E) :
    ZLattice.dual (ZLattice.dual (covectorSpanLattice b)) = covectorSpanLattice b := by
  classical
  cases nonempty_fintype ι
  rw [covectorSpanLattice_def, CovectorVolume.dual_span_eq_span_covectorBasis,
    CovectorVolume.dual_span_eq_span_covectorBasis, CovectorVolume.covectorBasis_covectorBasis]
end CovectorSpanNoFintype

section CovectorSpanFintype
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private lemma sum_int_smul_mem_covectorSpanLattice_aux (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    (∑ i, (c i : ℝ) • b i) ∈ covectorSpanLattice b := by
  refine Submodule.sum_mem (covectorSpanLattice b) fun i _ ↦ ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem (covectorSpanLattice b) (c i) (basis_mem_covectorSpanLattice_aux b i)

/-- Coordinate characterization of membership in `covectorSpanLattice b` via $\mathbb{Z}^\iota$. -/
theorem mem_covectorSpanLattice_iff_exists_int (b : Module.Basis ι ℝ E) (x : E) :
    x ∈ covectorSpanLattice b ↔ ∃ c : ι → ℤ, x = ∑ i, (c i : ℝ) • b i := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ sum_int_smul_mem_covectorSpanLattice_aux b c⟩
  have hrepr := (b.mem_span_iff_repr_mem ℤ x).mp hx
  refine ⟨fun i ↦ Classical.choose (hrepr i), ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((Classical.choose (hrepr i) : ℤ) : ℝ) = b.repr x i := Classical.choose_spec (hrepr i)
  rw [hi]

/-- The $\mathbb{Z}$-span lattice of any orthonormal basis of $E$ is unimodular. -/
theorem covectorSpanLattice_orthonormal_isUnimodular (o : OrthonormalBasis ι ℝ E) :
    ZLattice.IsUnimodular (covectorSpanLattice o.toBasis) := by
  rw [covectorSpanLattice_def, OrthonormalBasis.coe_toBasis]
  exact ZLattice.isUnimodular_span_orthonormalBasis o

/-- The dual lattice of `covectorSpanLattice b` is `covectorSpanLattice` of `covectorBasis b`. -/
theorem dual_covectorSpanLattice [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    ZLattice.dual (covectorSpanLattice b) =
      covectorSpanLattice (CovectorVolume.covectorBasis b) :=
  CovectorVolume.dual_span_eq_span_covectorBasis b
end CovectorSpanFintype

/-- Dimensional Hermite–Minkowski orthogonality-defect upper constant
$2 \, (\dim_{\mathbb{R}} E)! / \mathrm{vol}(B_E)$. -/
noncomputable def hermiteDefectBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  2 * ((Module.finrank ℝ E).factorial : ℝ) / CovectorVolume.unitBallVolume E

section CovectorSpanCovolumeAndMinima
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Definitional unfolding of `hermiteDefectBound`. -/
theorem hermiteDefectBound_def :
    hermiteDefectBound E =
      2 * ((Module.finrank ℝ E).factorial : ℝ) / CovectorVolume.unitBallVolume E := rfl

/-- On a zero-dimensional inner product space, `hermiteDefectBound E = 2`. -/
@[scoped simp] theorem hermiteDefectBound_subsingleton [Subsingleton E] :
    hermiteDefectBound E = 2 := by
  rw [hermiteDefectBound_def, Module.finrank_zero_of_subsingleton,
    CovectorVolume.unitBallVolume_subsingleton]
  norm_num

/-- Strict positivity of `hermiteDefectBound E` in every finite dimension. -/
theorem hermiteDefectBound_pos : 0 < hermiteDefectBound E :=
  div_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    CovectorVolume.unitBallVolume_pos

/-- Covolume identity $\mathrm{covol}(\mathrm{covectorSpanLattice}\,b) = \sqrt{\det G(b)}$. -/
theorem covolume_covectorSpanLattice_eq_sqrt_det_gram [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (covectorSpanLattice b) = Real.sqrt (Matrix.gram ℝ b).det :=
  CovectorVolume.covolume_span_eq_sqrt_det_gram b

/-- Lattice determinant identity $\det(\mathrm{covectorSpanLattice}\,b) = \det G(b)$. -/
theorem det_covectorSpanLattice_eq_det_gram [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) :
    ZLattice.det (covectorSpanLattice b) = (Matrix.gram ℝ b).det :=
  CovectorVolume.det_span_eq_det_gram b

/-- Hadamard factorization `covolume (covectorSpanLattice b) = basisNormProd b /
orthogonalityDefect b`. -/
theorem covolume_covectorSpanLattice_eq_div_orthogonalityDefect [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    ZLattice.covolume (covectorSpanLattice b) =
      CovectorVolume.basisNormProd b / CovectorVolume.orthogonalityDefect b := by
  have hcov_ne : ZLattice.covolume (covectorSpanLattice b) ≠ 0 := by
    rw [covolume_covectorSpanLattice_eq_sqrt_det_gram]
    exact (CovectorVolume.sqrt_det_gram_pos b).ne'
  have hp_ne : CovectorVolume.basisNormProd b ≠ 0 := (CovectorVolume.basisNormProd_pos b).ne'
  rw [CovectorVolume.orthogonalityDefect_eq_basisNormProd_div_covolume, ← covectorSpanLattice_def]
  field_simp [hcov_ne, hp_ne]

/-- **Joint Covolume–Minima–Defect Sandwich.** -/
theorem covectorSpanLattice_minima_covolume_defect_bounds [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    (CovectorVolume.unitBallVolume E / 2 ^ Module.finrank ℝ E) *
          CovectorVolume.minimaProd (covectorSpanLattice b) ≤
        CovectorVolume.basisNormProd b / CovectorVolume.orthogonalityDefect b ∧
      CovectorVolume.basisNormProd b / CovectorVolume.orthogonalityDefect b ≤
        ((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1) *
          CovectorVolume.minimaProd (covectorSpanLattice b) ∧
      1 ≤ CovectorVolume.orthogonalityDefect b *
        CovectorVolume.orthogonalityDefect (CovectorVolume.covectorBasis b) := by
  rw [← covolume_covectorSpanLattice_eq_div_orthogonalityDefect, covectorSpanLattice_def]
  obtain ⟨hlo, hhi⟩ := CovectorVolume.covolume_two_sided_bounds_minimaProd
    (Submodule.span ℤ (Set.range b))
  exact ⟨hlo, hhi, CovectorVolume.one_le_orthogonalityDefect_mul_covectorBasis b⟩

/-- Logarithmic comparison between $\frac{1}{2}\log \det G(b)$ and logarithmic successive minima. -/
theorem log_det_gram_covectorSpanLattice_minima_bounds [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    (∑ i, Real.log (CovectorVolume.euclideanMinima (covectorSpanLattice b) i)) +
          Real.log (CovectorVolume.unitBallVolume E / 2 ^ Module.finrank ℝ E) ≤
        (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det ∧
      (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det ≤
        (∑ i, Real.log (CovectorVolume.euclideanMinima (covectorSpanLattice b) i)) +
          Real.log (((Module.finrank ℝ E).factorial : ℝ) / 2 ^ (Module.finrank ℝ E - 1)) := by
  have hhalf : (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det =
      Real.log (ZLattice.covolume (covectorSpanLattice b)) := by
    rw [covolume_covectorSpanLattice_eq_sqrt_det_gram,
      Real.log_sqrt (CovectorVolume.det_gram_pos b).le]
    ring
  rw [hhalf, covectorSpanLattice_def]
  exact CovectorVolume.log_covolume_two_sided_bounds_sum_log_euclideanMinima
    (Submodule.span ℤ (Set.range b))

/-- **Hermite–Minkowski Reduced Basis Orthogonality Defect Theorem.** -/
theorem exists_zbasis_orthogonalityDefect_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L,
      1 ≤ CovectorVolume.orthogonalityDefect (b.ofZLatticeBasis ℝ L) ∧
        CovectorVolume.orthogonalityDefect (b.ofZLatticeBasis ℝ L) ≤
          2 * ((Module.finrank ℝ E).factorial : ℝ) / CovectorVolume.unitBallVolume E := by
  obtain ⟨b, _, hb⟩ := CovectorVolume.minima_exists_basis_prod_norm_le_covolume L
  refine ⟨b, CovectorVolume.one_le_orthogonalityDefect (b.ofZLatticeBasis ℝ L), ?_⟩
  have hprod : CovectorVolume.basisNormProd (b.ofZLatticeBasis ℝ L) = ∏ i, ‖(b i : E)‖ := by
    rw [CovectorVolume.basisNormProd_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [b.ofZLatticeBasis_apply ℝ L i]
  rw [CovectorVolume.orthogonalityDefect_eq_basisNormProd_div_covolume,
    b.ofZLatticeBasis_span ℝ L, hprod, div_le_iff₀ (ZLattice.covolume_pos L MeasureTheory.volume)]
  exact hb

/-- Real-basis form of Hermite–Minkowski defect reduction via `covectorSpanLattice` and
`hermiteDefectBound E`. -/
theorem exists_rbasis_covectorSpanLattice_orthogonalityDefect_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      covectorSpanLattice B = L ∧ 1 ≤ CovectorVolume.orthogonalityDefect B ∧
        CovectorVolume.orthogonalityDefect B ≤ hermiteDefectBound E := by
  obtain ⟨b, h1, h2⟩ := exists_zbasis_orthogonalityDefect_le L
  refine ⟨b.ofZLatticeBasis ℝ L, ?_, h1, ?_⟩
  · rw [covectorSpanLattice_def, b.ofZLatticeBasis_span ℝ L]
  · rwa [hermiteDefectBound_def]

/-- Universal lower bound `1 ≤ hermiteDefectBound E` in every finite dimension. -/
theorem one_le_hermiteDefectBound : 1 ≤ hermiteDefectBound E := by
  obtain ⟨_, h1, h2⟩ := exists_zbasis_orthogonalityDefect_le
    (Submodule.span ℤ (Set.range (stdOrthonormalBasis ℝ E)))
  rw [hermiteDefectBound_def]
  exact h1.trans h2

/-- **Covector Basis Transference Theorem.** -/
theorem covectorSpanLattice_transference_bounds (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) :
    1 ≤ CovectorVolume.euclideanMinima (covectorSpanLattice b) i *
          CovectorVolume.euclideanMinima (covectorSpanLattice (CovectorVolume.covectorBasis b))
            (CovectorVolume.transferenceDualIdx i) ∧
      CovectorVolume.euclideanMinima (covectorSpanLattice b) i *
          CovectorVolume.euclideanMinima (covectorSpanLattice (CovectorVolume.covectorBasis b))
            (CovectorVolume.transferenceDualIdx i) ≤
        (2 ^ Module.finrank ℝ E / CovectorVolume.unitBallVolume E) ^ 2 := by
  rw [← dual_covectorSpanLattice b, covectorSpanLattice_def]
  exact CovectorVolume.transference_two_sided_bounds (Submodule.span ℤ (Set.range b)) i

/-- Two-sided product transference bounds on `covectorSpanLattice b` and its covector dual. -/
theorem covectorSpanLattice_minimaProd_mul_covectorBasis_bounds [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    1 ≤ CovectorVolume.minimaProd (covectorSpanLattice b) *
          CovectorVolume.minimaProd (covectorSpanLattice (CovectorVolume.covectorBasis b)) ∧
      CovectorVolume.minimaProd (covectorSpanLattice b) *
          CovectorVolume.minimaProd (covectorSpanLattice (CovectorVolume.covectorBasis b)) ≤
        (2 ^ Module.finrank ℝ E / CovectorVolume.unitBallVolume E) ^ 2 := by
  rw [← dual_covectorSpanLattice b, covectorSpanLattice_def]
  exact ⟨CovectorVolume.one_le_minimaProd_mul_dual (Submodule.span ℤ (Set.range b)),
    CovectorVolume.minimaProd_mul_dual_le_two_pow_div_unitBallVolume_sq
      (Submodule.span ℤ (Set.range b))⟩
end CovectorSpanCovolumeAndMinima

/-! ### 2. Basis-Lattice Small-Vector Enumeration and Log-Cardinality vs. Gram-Determinant Bounds -/

section BasisNormWeightsNoFintype
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive coordinate norm weights $w_b(i) := \lVert b_i \rVert$ of an $\mathbb{R}$-basis $b$. -/
noncomputable def basisNormWeight (b : Module.Basis ι ℝ E) : ι → ℝ := fun i ↦ ‖b i‖

/-- Coordinatewise evaluation `basisNormWeight b i = ‖b i‖`. -/
@[scoped simp] theorem basisNormWeight_apply (b : Module.Basis ι ℝ E) (i : ι) :
    basisNormWeight b i = ‖b i‖ := rfl

/-- Every coordinate weight `basisNormWeight b i` is strictly positive. -/
theorem basisNormWeight_pos (b : Module.Basis ι ℝ E) (i : ι) : 0 < basisNormWeight b i :=
  CovectorVolume.norm_basis_pos b i
end BasisNormWeightsNoFintype

private lemma one_le_sqrt_card_aux (α : Type*) [Fintype α] [Nonempty α] :
    1 ≤ Real.sqrt (Fintype.card α : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1

section BasisLatticeNormsAndDistortion
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- An orthonormal basis has unit `basisNormWeight` at every coordinate. -/
@[scoped simp] theorem basisNormWeight_orthonormalBasis (o : OrthonormalBasis ι ℝ E) :
    basisNormWeight o.toBasis = fun _ ↦ 1 := by
  ext i
  rw [basisNormWeight_apply, OrthonormalBasis.coe_toBasis, o.norm_eq_one]

/-- `weightedCovolume (basisNormWeight b)` coincides with `basisNormProd b`. -/
theorem weightedCovolume_basisNormWeight (b : Module.Basis ι ℝ E) :
    CovectorVolume.weightedCovolume (basisNormWeight b) = CovectorVolume.basisNormProd b := by
  rw [CovectorVolume.weightedCovolume_def, CovectorVolume.basisNormProd_def]
  rfl

/-- Exact agreement `covolLog w = weightedArithChi w` between `NormDistortion` and
`LogCardCovolume`. -/
theorem covolLog_eq_weightedArithChi (w : ι → ℝ) :
    CovectorVolume.covolLog w = CovectorVolume.weightedArithChi w := by
  rw [CovectorVolume.covolLog_def, CovectorVolume.weightedArithChi_def]

/-- Induced Euclidean norm $\lVert \sum_i c_i b_i \rVert$ on $c \in \iota \to \mathbb{Z}$. -/
noncomputable def basisLatticeNorm (b : Module.Basis ι ℝ E) (c : ι → ℤ) : ℝ :=
  ‖∑ i, (c i : ℝ) • b i‖

/-- Definitional unfolding of `basisLatticeNorm`. -/
theorem basisLatticeNorm_def (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    basisLatticeNorm b c = ‖∑ i, (c i : ℝ) • b i‖ := rfl

/-- `basisLatticeNorm b` vanishes at the zero coordinate vector. -/
@[scoped simp] theorem basisLatticeNorm_zero (b : Module.Basis ι ℝ E) : basisLatticeNorm b 0 = 0 :=
  by simp [basisLatticeNorm_def]

/-- Symmetry of `basisLatticeNorm b` under coordinate negation. -/
@[scoped simp] theorem basisLatticeNorm_neg (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    basisLatticeNorm b (-c) = basisLatticeNorm b c := by
  rw [basisLatticeNorm_def, basisLatticeNorm_def]
  have hsum : (∑ i, (((-c) i : ℤ) : ℝ) • b i) = -∑ i, (c i : ℝ) • b i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [neg_smul]
  rw [hsum, norm_neg]

/-- Nonnegativity of `basisLatticeNorm b c`. -/
theorem basisLatticeNorm_nonneg (b : Module.Basis ι ℝ E) (c : ι → ℤ) : 0 ≤ basisLatticeNorm b c :=
  norm_nonneg _

/-- Positive definiteness `basisLatticeNorm b c = 0 ↔ c = 0`. -/
theorem basisLatticeNorm_eq_zero_iff (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    basisLatticeNorm b c = 0 ↔ c = 0 := by
  rw [basisLatticeNorm_def, norm_eq_zero]
  exact ⟨fun h0 ↦ funext fun i ↦ Int.cast_eq_zero.mp
    (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ (c j : ℝ)) h0 i),
    fun hc ↦ by simp [hc]⟩

/-- On an orthonormal basis $o$, `basisLatticeNorm o.toBasis` equals `l2LatticeNorm` of its unit
weights. -/
theorem basisLatticeNorm_orthonormalBasis (o : OrthonormalBasis ι ℝ E) (c : ι → ℤ) :
    basisLatticeNorm o.toBasis c = CovectorVolume.l2LatticeNorm (basisNormWeight o.toBasis) c := by
  have hsq : basisLatticeNorm o.toBasis c ^ 2 = ∑ i, ((c i : ℝ) * 1) ^ 2 := by
    classical
    rw [basisLatticeNorm_def, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [OrthonormalBasis.coe_toBasis, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, o.norm_eq_one]
      ring
    · exact fun j _ hji ↦ by
        rw [OrthonormalBasis.coe_toBasis, real_inner_smul_left, real_inner_smul_right,
          o.orthonormal.2 hji.symm, mul_zero, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [CovectorVolume.l2LatticeNorm_def, basisNormWeight_orthonormalBasis, ← hsq,
    Real.sqrt_sq (basisLatticeNorm_nonneg o.toBasis c)]

/-- Cauchy–Schwarz upper distortion bound
`basisLatticeNorm b c ≤ √|ι| * l2LatticeNorm (basisNormWeight b) c`. -/
theorem basisLatticeNorm_le_sqrt_card_mul_l2LatticeNorm (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    basisLatticeNorm b c ≤
      Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.l2LatticeNorm (basisNormWeight b) c := by
  refine ((norm_sum_le Finset.univ fun i ↦ (c i : ℝ) • b i).trans ?_).trans
    (CovectorVolume.l1LatticeNorm_le_sqrt_card_mul_l2LatticeNorm (basisNormWeight b) c)
  rw [CovectorVolume.l1LatticeNorm_def]
  exact Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, basisNormWeight_apply]

/-- Finite set of integer coordinate vectors $c \in \iota \to \mathbb{Z}$ satisfying
$\lVert \sum_i c_i b_i \rVert \le R$, built via `CovectorVolume.distortedBallFinset`. -/
noncomputable def basisSmallCoordFinset [DecidableEq ι] (b : Module.Basis ι ℝ E) (R : ℝ) :
    Finset (ι → ℤ) :=
  CovectorVolume.distortedBallFinset (basisNormWeight b) (basisLatticeNorm b)
    (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ R

/-- Definitional unfolding of `basisSmallCoordFinset`. -/
theorem basisSmallCoordFinset_def [DecidableEq ι] (b : Module.Basis ι ℝ E) (R : ℝ) :
    basisSmallCoordFinset b R =
      CovectorVolume.distortedBallFinset (basisNormWeight b) (basisLatticeNorm b)
        (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ R := rfl

section WithDecidableEq
variable [DecidableEq ι]

private lemma abs_coord_le_norm_covectorBasis_mul_aux (b : Module.Basis ι ℝ E)
    (c : ι → ℤ) (i : ι) :
    |(c i : ℝ)| ≤ ‖CovectorVolume.covectorBasis b i‖ * basisLatticeNorm b c := by
  have hinner : ⟪CovectorVolume.covectorBasis b i, ∑ j, (c j : ℝ) • b j⟫ = (c i : ℝ) := by
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, CovectorVolume.inner_covectorBasis_self, mul_one]
    · exact fun j _ hji ↦ by
        rw [real_inner_smul_right, CovectorVolume.inner_covectorBasis_of_ne b hji.symm, mul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [← hinner, basisLatticeNorm_def]
  exact abs_real_inner_le_norm _ _

/-- Lower Euclidean-vs-coordinate norm distortion bound:
`(√|ι| * orthogonalityDefect b)⁻¹ * l2LatticeNorm (basisNormWeight b) c ≤ basisLatticeNorm b c`. -/
theorem inv_sqrt_card_mul_defect_mul_l2_le_basisLatticeNorm (b : Module.Basis ι ℝ E)
    (c : ι → ℤ) :
    (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ *
        CovectorVolume.l2LatticeNorm (basisNormWeight b) c ≤
      basisLatticeNorm b c := by
  have hinf : CovectorVolume.infLatticeNorm (basisNormWeight b) c ≤
      CovectorVolume.orthogonalityDefect b * basisLatticeNorm b c := by
    rw [CovectorVolume.infLatticeNorm_le_iff
      (mul_nonneg (CovectorVolume.orthogonalityDefect_pos b).le (basisLatticeNorm_nonneg b c))]
    intro i
    rw [basisNormWeight_apply]
    calc |(c i : ℝ)| * ‖b i‖
        ≤ (‖CovectorVolume.covectorBasis b i‖ * basisLatticeNorm b c) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right (abs_coord_le_norm_covectorBasis_mul_aux b c i)
            (norm_nonneg (b i))
      _ = (‖b i‖ * ‖CovectorVolume.covectorBasis b i‖) * basisLatticeNorm b c := by ring
      _ ≤ CovectorVolume.orthogonalityDefect b * basisLatticeNorm b c :=
          mul_le_mul_of_nonneg_right
            (CovectorVolume.norm_mul_norm_covectorBasis_le_orthogonalityDefect b i)
            (basisLatticeNorm_nonneg b c)
  by_cases hne : Nonempty ι
  · have hpos : 0 < Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b :=
      mul_pos (lt_of_lt_of_le zero_lt_one (one_le_sqrt_card_aux ι))
        (CovectorVolume.orthogonalityDefect_pos b)
    rw [inv_mul_le_iff₀ hpos]
    calc CovectorVolume.l2LatticeNorm (basisNormWeight b) c
        ≤ Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.infLatticeNorm (basisNormWeight b) c :=
          CovectorVolume.l2LatticeNorm_le_sqrt_card_mul_infLatticeNorm (basisNormWeight_pos b) c
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) *
            (CovectorVolume.orthogonalityDefect b * basisLatticeNorm b c) :=
          mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg _)
      _ = (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b) *
            basisLatticeNorm b c := by ring
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, inv_zero, zero_mul]
    exact basisLatticeNorm_nonneg b c

/-- **Sharp Two-Sided Euclidean-vs-Coordinate Norm Distortion Theorem.** -/
theorem basisLatticeNorm_two_sided_l2_bounds (b : Module.Basis ι ℝ E) (c : ι → ℤ) :
    (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ *
          CovectorVolume.l2LatticeNorm (basisNormWeight b) c ≤
        basisLatticeNorm b c ∧
      basisLatticeNorm b c ≤
        Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.l2LatticeNorm (basisNormWeight b) c :=
  ⟨inv_sqrt_card_mul_defect_mul_l2_le_basisLatticeNorm b c,
    basisLatticeNorm_le_sqrt_card_mul_l2LatticeNorm b c⟩

/-- Exact norm-ball membership `c ∈ basisSmallCoordFinset b R ↔ ‖∑ i, (c i : ℝ) • b i‖ ≤ R`. -/
theorem mem_basisSmallCoordFinset_iff (b : Module.Basis ι ℝ E) (R : ℝ) (c : ι → ℤ) :
    c ∈ basisSmallCoordFinset b R ↔ ‖∑ i, (c i : ℝ) • b i‖ ≤ R := by
  by_cases hne : Nonempty ι
  · have hc₁ : 0 < (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ :=
      inv_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one (one_le_sqrt_card_aux ι))
        (CovectorVolume.orthogonalityDefect_pos b))
    rw [basisSmallCoordFinset_def,
      CovectorVolume.distortedBallFinset_mem_iff (basisNormWeight_pos b) hc₁
        (inv_sqrt_card_mul_defect_mul_l2_le_basisLatticeNorm b) R c,
      basisLatticeNorm_def]
  · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
    rw [basisSmallCoordFinset_def, CovectorVolume.distortedBallFinset_def,
      @Finset.mem_filter _ _ (Classical.decPred _), CovectorVolume.infBallFinset_mem_pi_iff,
      basisLatticeNorm_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ IsEmpty.elim hempty i, h⟩⟩

/-- Exact Gram-determinant and orthogonality-defect decomposition of `covolLog (basisNormWeight b)`:
`covolLog (basisNormWeight b) = -(1 / 2) * log (det G(b)) - log (orthogonalityDefect b)`. -/
theorem covolLog_basisNormWeight_eq_neg_half_log_det_sub_log_defect (b : Module.Basis ι ℝ E) :
    CovectorVolume.covolLog (basisNormWeight b) =
      -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det -
        Real.log (CovectorVolume.orthogonalityDefect b) := by
  have hsum : (∑ i, Real.log (basisNormWeight b i)) =
      Real.log (CovectorVolume.basisNormProd b) := by
    rw [CovectorVolume.basisNormProd_def, ← Real.log_prod fun i _ ↦ (basisNormWeight_pos b i).ne']
    rfl
  have hprod_eq : CovectorVolume.basisNormProd b =
      CovectorVolume.orthogonalityDefect b * Real.sqrt (Matrix.gram ℝ b).det := by
    rw [CovectorVolume.orthogonalityDefect_def,
      div_mul_cancel₀ _ (CovectorVolume.sqrt_det_gram_pos b).ne']
  rw [CovectorVolume.covolLog_def, hsum, hprod_eq,
    Real.log_mul (CovectorVolume.orthogonalityDefect_pos b).ne'
      (CovectorVolume.sqrt_det_gram_pos b).ne',
    Real.log_sqrt (CovectorVolume.det_gram_pos b).le]
  ring

/-- Exact Gram-determinant decomposition of `weightedArithChi (basisNormWeight b)`. -/
theorem weightedArithChi_basisNormWeight_eq_neg_half_log_det_sub_log_defect
    (b : Module.Basis ι ℝ E) :
    CovectorVolume.weightedArithChi (basisNormWeight b) =
      -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det -
        Real.log (CovectorVolume.orthogonalityDefect b) := by
  rw [← covolLog_eq_weightedArithChi]
  exact covolLog_basisNormWeight_eq_neg_half_log_det_sub_log_defect b

/-- **Quantitative Log-Cardinality vs. Gram-Determinant Covolume Comparison Theorem.** -/
theorem basisSmallCoordFinset_log_card_bounds [Nonempty ι] (b : Module.Basis ι ℝ E) {R : ℝ}
    (hR : ∀ i, ‖b i‖ * (Fintype.card ι : ℝ) ≤ R) :
    -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det + (Fintype.card ι : ℝ) * Real.log R -
          Real.log (CovectorVolume.orthogonalityDefect b) -
          (Fintype.card ι : ℝ) * Real.log (Fintype.card ι : ℝ) ≤
        Real.log ((basisSmallCoordFinset b R).card : ℝ) ∧
      Real.log ((basisSmallCoordFinset b R).card : ℝ) ≤
        -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det + (Fintype.card ι : ℝ) * Real.log R +
          ((Fintype.card ι : ℝ) - 1) * Real.log (CovectorVolume.orthogonalityDefect b) +
          (Fintype.card ι : ℝ) * Real.log (3 * (Fintype.card ι : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) := one_le_sqrt_card_aux ι
  have hc₂ : 0 < Real.sqrt (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hdef_ge1 := CovectorVolume.one_le_orthogonalityDefect b
  have hdef_pos : 0 < CovectorVolume.orthogonalityDefect b := lt_of_lt_of_le zero_lt_one hdef_ge1
  have hc₁ : 0 < (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ :=
    inv_pos.mpr (mul_pos hc₂ hdef_pos)
  have hc₁₂ : (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b)⁻¹ ≤
      Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ) :=
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hsqrt_ge1 hdef_ge1)).trans
      (one_le_mul_of_one_le_of_one_le hsqrt_ge1 hsqrt_ge1)
  have hw : ∀ i, 0 < basisNormWeight b i ∧
      basisNormWeight b i ≤
        R / (Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ)) := fun i ↦ by
    refine ⟨basisNormWeight_pos b i, ?_⟩
    rw [Real.mul_self_sqrt hcard_pos.le, le_div_iff₀ hcard_pos, basisNormWeight_apply]
    exact hR i
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hR_pos : 0 < R :=
    lt_of_lt_of_le (mul_pos (CovectorVolume.norm_basis_pos b i₀) hcard_pos) (hR i₀)
  obtain ⟨hlo, hhi⟩ := CovectorVolume.distortedBallFinset_log_card_bounds hc₁ hc₂ hc₁₂ hw
    (basisLatticeNorm_two_sided_l2_bounds b)
  rw [← basisSmallCoordFinset_def, covolLog_basisNormWeight_eq_neg_half_log_det_sub_log_defect]
    at hlo hhi
  refine ⟨?_, ?_⟩
  · rw [Real.mul_self_sqrt hcard_pos.le, Real.log_div hR_pos.ne' hcard_pos.ne'] at hlo
    linarith
  · rw [div_inv_eq_mul] at hhi
    have hsqrt_le : Real.sqrt (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) := by
      nlinarith [hsqrt_ge1, Real.mul_self_sqrt hcard_pos.le]
    have hprod_le : 3 * R * (Real.sqrt (Fintype.card ι : ℝ) *
        CovectorVolume.orthogonalityDefect b) ≤
        (R * (3 * (Fintype.card ι : ℝ))) * CovectorVolume.orthogonalityDefect b :=
      (by ring : 3 * R * (Real.sqrt (Fintype.card ι : ℝ) * CovectorVolume.orthogonalityDefect b) =
        (3 * R * Real.sqrt (Fintype.card ι : ℝ)) * CovectorVolume.orthogonalityDefect b).trans_le
        (mul_le_mul_of_nonneg_right (by nlinarith) hdef_pos.le)
    have hlog_up : Real.log (3 * R * (Real.sqrt (Fintype.card ι : ℝ) *
        CovectorVolume.orthogonalityDefect b)) ≤
        Real.log R + Real.log (3 * (Fintype.card ι : ℝ)) +
          Real.log (CovectorVolume.orthogonalityDefect b) :=
      (Real.log_le_log (by positivity) hprod_le).trans_eq <| by
        rw [Real.log_mul (by positivity) hdef_pos.ne', Real.log_mul hR_pos.ne' (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlog_up hcard_pos.le]

/-- Symmetric absolute-deviation bound on `Real.log ((basisSmallCoordFinset b R).card : ℝ)`. -/
theorem basisSmallCoordFinset_log_card_sub_abs_le [Nonempty ι] (b : Module.Basis ι ℝ E) {R : ℝ}
    (hR : ∀ i, ‖b i‖ * (Fintype.card ι : ℝ) ≤ R) :
    |Real.log ((basisSmallCoordFinset b R).card : ℝ) -
        (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ b).det + (Fintype.card ι : ℝ) * Real.log R)| ≤
      (Fintype.card ι : ℝ) * Real.log (CovectorVolume.orthogonalityDefect b) +
        (Fintype.card ι : ℝ) * Real.log (3 * (Fintype.card ι : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := basisSmallCoordFinset_log_card_bounds b hR
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one hcard_ge1
  have hlog_def_nn := Real.log_nonneg (CovectorVolume.one_le_orthogonalityDefect b)
  have hdef_mul : Real.log (CovectorVolume.orthogonalityDefect b) ≤
      (Fintype.card ι : ℝ) * Real.log (CovectorVolume.orthogonalityDefect b) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard_ge1 hlog_def_nn
  have hcard_log3 := mul_le_mul_of_nonneg_left
    (Real.log_le_log hcard_pos (by linarith : (Fintype.card ι : ℝ) ≤ 3 * (Fintype.card ι : ℝ)))
    hcard_pos.le
  rw [sub_mul, one_mul] at hhi
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩
end WithDecidableEq
end BasisLatticeNormsAndDistortion

/-! ### 3. Babai Triangular Covolume Density and Graded Lattice Hilbert–Samuel Limits -/

section BabaiCovolumeAndWeightedBridge

/-- Positive diagonal Gram–Schmidt weight vector $d_B(i) := (B.\mathrm{diag}\,i : \mathbb{R})$. -/
def triangularDiagWeight {n : ℕ} (B : CovectorVolume.TriangularGramBasis n) : Fin n → ℝ :=
  fun i ↦ (B.diag i : ℝ)

/-- Coordinatewise evaluation of `triangularDiagWeight`. -/
@[scoped simp] theorem triangularDiagWeight_apply {n : ℕ}
    (B : CovectorVolume.TriangularGramBasis n) (i : Fin n) :
    triangularDiagWeight B i = (B.diag i : ℝ) := rfl

/-- On `triangularStandardGramBasis n`, `triangularDiagWeight` is identically $1$. -/
@[scoped simp] theorem triangularDiagWeight_standard (n : ℕ) :
    triangularDiagWeight (CovectorVolume.triangularStandardGramBasis n) = fun _ ↦ 1 := rfl

/-- Strict positivity of every coordinate of `triangularDiagWeight B`. -/
theorem triangularDiagWeight_pos {n : ℕ} (B : CovectorVolume.TriangularGramBasis n) (i : Fin n) :
    0 < triangularDiagWeight B i := (B.diag i).2

/-- `weightedCovolume (triangularDiagWeight B)` coincides with `triangularCovolume B.toMatrix`. -/
theorem weightedCovolume_triangularDiagWeight {n : ℕ} (B : CovectorVolume.TriangularGramBasis n) :
    CovectorVolume.weightedCovolume (triangularDiagWeight B) =
      CovectorVolume.triangularCovolume B.toMatrix := by
  rw [CovectorVolume.weightedCovolume_def, CovectorVolume.triangularCovolume_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [triangularDiagWeight_apply, CovectorVolume.TriangularGramBasis.diag_toMatrix]

/-- `weightedArithChi (triangularDiagWeight B)` equals $-\log \det(B.\mathrm{toMatrix})$. -/
theorem weightedArithChi_triangularDiagWeight {n : ℕ} (B : CovectorVolume.TriangularGramBasis n) :
    CovectorVolume.weightedArithChi (triangularDiagWeight B) = -Real.log B.toMatrix.det := by
  rw [CovectorVolume.weightedArithChi_eq_neg_log_weightedCovolume (triangularDiagWeight_pos B),
    weightedCovolume_triangularDiagWeight,
    CovectorVolume.triangularCovolume_eq_det B.isUpperTriangular_toMatrix]

/-- Asymptotic Babai box density via `Real.exp (weightedArithChi (triangularDiagWeight B))`. -/
theorem triangularBoxFinset_tendsto_exp_weightedArithChi {n : ℕ}
    (B : CovectorVolume.TriangularGramBasis n) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ ((CovectorVolume.triangularBoxFinset B.toMatrix ρ).card : ℝ) / (2 * ρ) ^ n)
      Filter.atTop
      (nhds (Real.exp (CovectorVolume.weightedArithChi (triangularDiagWeight B)))) := by
  have hdet_pos : 0 < B.toMatrix.det := by
    rw [← CovectorVolume.triangularCovolume_eq_det B.isUpperTriangular_toMatrix]
    exact CovectorVolume.triangularCovolume_pos B.diag_pos_toMatrix
  rw [weightedArithChi_triangularDiagWeight, Real.exp_neg, Real.exp_log hdet_pos, ← one_div]
  exact CovectorVolume.triangularBoxFinset_tendsto_card_div_pow_det
    B.isUpperTriangular_toMatrix B.diag_pos_toMatrix

/-- Logarithmic Babai box asymptotic converging to `weightedArithChi (triangularDiagWeight B)`. -/
theorem triangularBoxFinset_log_card_sub_tendsto_weightedArithChi {n : ℕ}
    (B : CovectorVolume.TriangularGramBasis n) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ Real.log ((CovectorVolume.triangularBoxFinset B.toMatrix ρ).card : ℝ) -
        (n : ℝ) * Real.log (2 * ρ))
      Filter.atTop (nhds (CovectorVolume.weightedArithChi (triangularDiagWeight B))) := by
  have hlog := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp
    (triangularBoxFinset_tendsto_exp_weightedArithChi B)
  rw [Real.log_exp] at hlog
  refine hlog.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hcard_pos : 0 < ((CovectorVolume.triangularBoxFinset B.toMatrix ρ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,
      CovectorVolume.triangularZero_mem_boxFinset B.isUpperTriangular_toMatrix
        B.diag_pos_toMatrix hρ.le⟩
  rw [Real.log_div hcard_pos.ne' (pow_pos (mul_pos zero_lt_two hρ) n).ne', Real.log_pow]

/-- Eventual Euclidean ball density $\varepsilon$-sandwich for `TriangularGramBasis` ($n \ge 1$). -/
theorem triangularBallFinset_eventually_exp_weightedArithChi_sandwich {n : ℕ} (hn : 1 ≤ n)
    (B : CovectorVolume.TriangularGramBasis n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in Filter.atTop,
      (2 / Real.sqrt n) ^ n *
          Real.exp (CovectorVolume.weightedArithChi (triangularDiagWeight B)) - ε ≤
        ((CovectorVolume.triangularBallFinset B.toMatrix ρ).card : ℝ) / ρ ^ n ∧
      ((CovectorVolume.triangularBallFinset B.toMatrix ρ).card : ℝ) / ρ ^ n ≤
        (2 : ℝ) ^ n *
          Real.exp (CovectorVolume.weightedArithChi (triangularDiagWeight B)) + ε := by
  have hcov_pos := CovectorVolume.triangularCovolume_pos B.diag_pos_toMatrix
  have hexp : Real.exp (CovectorVolume.weightedArithChi (triangularDiagWeight B)) =
      (CovectorVolume.triangularCovolume B.toMatrix)⁻¹ := by
    rw [CovectorVolume.weightedArithChi_eq_neg_log_weightedCovolume (triangularDiagWeight_pos B),
      weightedCovolume_triangularDiagWeight, Real.exp_neg, Real.exp_log hcov_pos]
  rw [hexp, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact CovectorVolume.triangularBallFinset_eventually_density_sandwich hn
    B.isUpperTriangular_toMatrix B.diag_pos_toMatrix hε

/-- On diagonal Gram–Schmidt matrices, logarithmic Babai box count equals `weightedLogCard d ρ`. -/
theorem triangularBoxFinset_log_card_diagonal_eq_weightedLogCard {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.log ((CovectorVolume.triangularBoxFinset (Matrix.diagonal d) ρ).card : ℝ) =
      CovectorVolume.weightedLogCard d ρ := by
  rw [CovectorVolume.triangularBoxFinset_card_diagonal hd hρ, CovectorVolume.weightedLogCard_def,
    CovectorVolume.weightedBoxCard_def]

/-- Exact equality `Real.log ((infBallFinset w R).card : ℝ) = weightedLogCard w R`. -/
theorem log_card_infBallFinset_eq_weightedLogCard {ι : Type*} [Fintype ι] (w : ι → ℝ) (R : ℝ) :
    Real.log ((CovectorVolume.infBallFinset w R).card : ℝ) =
      CovectorVolume.weightedLogCard w R := by
  have hfin : CovectorVolume.infBallFinset w R = CovectorVolume.weightedSmallVectors w R := by
    ext c
    rw [CovectorVolume.infBallFinset_mem_pi_iff, CovectorVolume.weightedSmallVectors_mem_Icc_iff]
  rw [hfin, CovectorVolume.weightedSmallVectors_card, CovectorVolume.weightedLogCard_def]

private lemma tendsto_log_add_one_div_atTop_aux :
    Filter.Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / (k : ℝ)) Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun k : ℕ ↦ 2 * Real.sqrt (2 / (k : ℝ))) Filter.atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2)
    rw [Real.sqrt_zero] at hsqrt
    simpa only [Function.comp_def, mul_zero] using hsqrt.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    ((Filter.eventually_ge_atTop 1).mono fun k _ ↦
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (Nat.cast_nonneg k))
    ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlog_sq : 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) = Real.log ((k : ℝ) + 1) := by
    rw [← Nat.cast_two, ← Real.log_pow, Real.sq_sqrt hk1_pos.le]
  have h1 : Real.log ((k : ℝ) + 1) ≤ 2 * Real.sqrt (2 * (k : ℝ)) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk1_pos)
    have h2 := Real.sqrt_le_sqrt (show (k : ℝ) + 1 ≤ 2 * (k : ℝ) by
      linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
    linarith
  refine (div_le_div_of_nonneg_right h1 hk_pos.le).trans_eq ?_
  have hfrac : (2 : ℝ) / (k : ℝ) = (2 * (k : ℝ)) / (k : ℝ) ^ 2 := by field_simp
  rw [hfrac, Real.sqrt_div (by positivity : 0 ≤ 2 * (k : ℝ)), Real.sqrt_sq hk_pos.le, mul_div_assoc]

private lemma tendsto_poly_rank_mul_log_div_aux {d C q : ℕ} {r : ℕ → ℕ} {A : ℝ} (hA : 1 ≤ A)
    {u : ℕ → ℝ} (hcard : ∀ᶠ k in Filter.atTop, r k ≤ C * (k + 1) ^ d)
    (hu : ∀ᶠ k in Filter.atTop, 1 ≤ u k ∧ u k ≤ A * ((k : ℝ) + 1) ^ q) :
    Filter.Tendsto (fun k ↦ (r k : ℝ) * Real.log (u k) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
  let K : ℝ := ((C * 2 ^ d : ℕ) : ℝ)
  have hup : Filter.Tendsto
      (fun k : ℕ ↦ K * (Real.log A / (k : ℝ) + (q : ℝ) * (Real.log ((k : ℝ) + 1) / (k : ℝ))))
      Filter.atTop (nhds 0) := by
    have hsum := (tendsto_const_div_atTop_nhds_zero_nat (Real.log A)).add
      (tendsto_log_add_one_div_atTop_aux.const_mul (q : ℝ))
    simpa only [mul_zero, add_zero] using hsum.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hu.mono fun _ hku ↦
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hku.1)) (by positivity))
    (((Filter.eventually_ge_atTop 1).and (hu.and hcard)).mono fun k ⟨hk1, hku, hkC⟩ ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hr_le : r k ≤ (C * 2 ^ d) * k ^ d :=
    (hkC.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : k + 1 ≤ 2 * k) d))).trans_eq
      (by ring)
  have hr_real : (r k : ℝ) ≤ K * (k : ℝ) ^ d := by
    simpa only [K, Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hr_le
  have hpref : (r k : ℝ) / (k : ℝ) ^ (d + 1) ≤ K / (k : ℝ) := by
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hk_pos d)).mpr hr_real) hk_pos.le
  have hlog_le : Real.log (u k) ≤ Real.log A + (q : ℝ) * Real.log ((k : ℝ) + 1) :=
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hku.1) hku.2).trans_eq <| by
      rw [Real.log_mul (lt_of_lt_of_le zero_lt_one hA).ne' (by positivity), Real.log_pow]
  refine (by ring : (r k : ℝ) * Real.log (u k) / (k : ℝ) ^ (d + 1) =
    ((r k : ℝ) / (k : ℝ) ^ (d + 1)) * Real.log (u k)).trans_le ?_
  exact (mul_le_mul hpref hlog_le (Real.log_nonneg hku.1) (by positivity)).trans_eq (by ring)

/-- **Weighted Coordinate Hilbert–Samuel Equivalence.** -/
theorem tendsto_weightedDistortedLogCard_iff_weightedArithChi (d p C : ℕ) (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    (w : (k : ℕ) → ι k → ℝ) (N : (k : ℕ) → (ι k → ℤ) → ℝ)
    (M : ℕ → ℝ) (V : ℝ)
    (hM : ∀ᶠ k in Filter.atTop, 1 ≤ M k ∧ M k ≤ ((k : ℝ) + 1) ^ p)
    (hcard : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) ≤ C * (k + 1) ^ d)
    (hw : ∀ᶠ k in Filter.atTop,
      ∀ i, 0 < w k i ∧ w k i ≤ 1 / (M k * Real.sqrt (Fintype.card (ι k) : ℝ)))
    (hN : ∀ᶠ k in Filter.atTop,
      ∀ c, (M k)⁻¹ * CovectorVolume.l2LatticeNorm (w k) c ≤ N k c ∧
        N k c ≤ M k * CovectorVolume.l2LatticeNorm (w k) c) :
    Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          Real.log ((CovectorVolume.distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) /
          (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) ↔
      Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          CovectorVolume.weightedArithChi (w k) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) := by
  refine ⟨fun hlog ↦ ?_, fun hchi ↦
    CovectorVolume.tendsto_logCard_of_poly_distortion d p C ι w N M V hM hcard hw hN
      (by simpa only [CovectorVolume.weightedArithChi_def] using hchi)⟩
  have herr₂ : Filter.Tendsto
      (fun k ↦ (Fintype.card (ι k) : ℝ) *
        Real.log (M k * Real.sqrt (Fintype.card (ι k) : ℝ)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0) := by
    refine tendsto_poly_rank_mul_log_div_aux (q := p + d) (A := ((C + 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 1 C) hcard ((hM.and hcard).mono fun k ⟨hkM, hkC⟩ ↦ ?_)
    have hc1 : (1 : ℝ) ≤ (Fintype.card (ι k) : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι k)
    have hs := one_le_sqrt_card_aux (ι k)
    have hsqrt_le : Real.sqrt (Fintype.card (ι k) : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ d :=
      ((Real.sqrt_le_sqrt (by nlinarith [hc1])).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg (Fintype.card (ι k))))).trans
          (by exact_mod_cast hkC.trans (Nat.mul_le_mul_right ((k + 1) ^ d) (Nat.le_succ C)))
    refine ⟨one_le_mul_of_one_le_of_one_le hkM.1 hs,
      (mul_le_mul hkM.2 hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_⟩
    rw [pow_add]
    ring
  have herr₁ := tendsto_poly_rank_mul_log_div_aux (q := p) (A := 3) (u := fun k ↦ 3 * M k)
    (by norm_num) hcard (hM.mono fun _ hkM ↦ ⟨by linarith [hkM.1], by linarith [hkM.2]⟩)
  have hg := hlog.sub (herr₁.const_mul ((d + 1).factorial : ℝ))
  have hh := hlog.add (herr₂.const_mul ((d + 1).factorial : ℝ))
  rw [mul_zero, sub_zero] at hg
  rw [mul_zero, add_zero] at hh
  have hbds_ev : ∀ᶠ k in Filter.atTop,
      Real.log ((CovectorVolume.distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) -
          (Fintype.card (ι k) : ℝ) * Real.log (3 * M k) ≤
        CovectorVolume.weightedArithChi (w k) ∧
      CovectorVolume.weightedArithChi (w k) ≤
        Real.log ((CovectorVolume.distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) +
          (Fintype.card (ι k) : ℝ) * Real.log (M k * Real.sqrt (Fintype.card (ι k) : ℝ)) := by
    refine (hM.and (hw.and hN)).mono fun k ⟨hkM, hwk, hNk⟩ ↦ ?_
    have hMk_pos : 0 < M k := lt_of_lt_of_le zero_lt_one hkM.1
    have hc₁₂ : (M k)⁻¹ ≤ M k * Real.sqrt (Fintype.card (ι k) : ℝ) :=
      (inv_le_one_of_one_le₀ hkM.1).trans
        (one_le_mul_of_one_le_of_one_le hkM.1 (one_le_sqrt_card_aux (ι k)))
    obtain ⟨hlo, hhi⟩ := CovectorVolume.distortedBallFinset_log_card_bounds
      (inv_pos.mpr hMk_pos) hMk_pos hc₁₂ hwk hNk
    rw [covolLog_eq_weightedArithChi, one_div, Real.log_inv] at hlo
    rw [covolLog_eq_weightedArithChi, mul_one, div_inv_eq_mul] at hhi
    exact ⟨by linarith, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh
    (hbds_ev.mono fun k hk ↦ ?_) (hbds_ev.mono fun k hk ↦ ?_)
  · refine (by ring : ((d + 1).factorial : ℝ) *
      Real.log ((CovectorVolume.distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) /
      (k : ℝ) ^ (d + 1) - ((d + 1).factorial : ℝ) *
      ((Fintype.card (ι k) : ℝ) * Real.log (3 * M k) / (k : ℝ) ^ (d + 1)) =
      ((d + 1).factorial : ℝ) *
        (Real.log ((CovectorVolume.distortedBallFinset (w k) (N k) (M k)⁻¹ 1).card : ℝ) -
          (Fintype.card (ι k) : ℝ) * Real.log (3 * M k)) / (k : ℝ) ^ (d + 1)).trans_le ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk.1 (Nat.cast_nonneg ((d + 1).factorial))) (by positivity)
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk.2 (Nat.cast_nonneg ((d + 1).factorial)))
      (by positivity)).trans_eq (by ring)

/-- Equivalence between normalized `weightedArithChi (w k)` and `weightedLogCard (w k) 1` under
polynomial rank `Fintype.card (ι k) ≤ C * (k + 1) ^ d`. -/
theorem tendsto_weightedArithChi_iff_weightedLogCard_of_poly_rank (d C : ℕ) (ι : ℕ → Type*)
    [∀ k, Fintype (ι k)] (w : (k : ℕ) → ι k → ℝ) (V : ℝ)
    (hcard : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) ≤ C * (k + 1) ^ d)
    (hw : ∀ᶠ k in Filter.atTop, ∀ i, 0 < w k i ∧ w k i ≤ 1) :
    Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          CovectorVolume.weightedArithChi (w k) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) ↔
      Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          CovectorVolume.weightedLogCard (w k) 1 / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) := by
  let scale : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ)
  have hw_le1 : ∀ᶠ k in Filter.atTop, (∀ i : ι k, 0 < w k i ∧ w k i ≤ 1) ∧ 0 < scale k :=
    ((Filter.eventually_ge_atTop 1).and hw).mono fun k ⟨hk1, hwk⟩ ↦
      ⟨hwk, div_pos (pow_pos (Nat.cast_pos.mpr hk1) (d + 1))
        (Nat.cast_pos.mpr (Nat.factorial_pos (d + 1)))⟩
  have hrew (f : ℕ → ℝ) : (fun k ↦ ((d + 1).factorial : ℝ) * f k / (k : ℝ) ^ (d + 1)) =
      fun k ↦ f k / scale k := funext fun _ ↦ by
    dsimp only [scale]
    rw [div_div_eq_mul_div, mul_comm]
  have hrank_zero : Filter.Tendsto (fun k ↦ (Fintype.card (ι k) : ℝ) / scale k)
      Filter.atTop (nhds 0) := by
    rw [← hrew fun k ↦ (Fintype.card (ι k) : ℝ)]
    have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hloge := tendsto_poly_rank_mul_log_div_aux (q := 0) (A := Real.exp 1) he1 hcard
      (Filter.Eventually.of_forall fun _ ↦ ⟨he1, by simp only [pow_zero, mul_one, le_rfl]⟩)
    have hfac := hloge.const_mul ((d + 1).factorial : ℝ)
    rw [Real.log_exp, mul_zero] at hfac
    exact hfac.congr fun _ ↦ by ring
  have hiff := CovectorVolume.weightedArithChi_tendsto_iff_weightedLogCard_tendsto (L := V)
    hw_le1 hrank_zero
  rw [hrew fun k ↦ CovectorVolume.weightedArithChi (w k),
    hrew fun k ↦ CovectorVolume.weightedLogCard (w k) 1]
  exact hiff.symm
end BabaiCovolumeAndWeightedBridge

section GradedBasisHilbertSamuel

/-- Subexponential orthogonality-defect Hilbert–Samuel limit for a graded tower of inner product
spaces $E_k$ and bases $b_k$. -/
theorem tendsto_basisSmallCoordFinset_of_subexp_defect (d : ℕ)
    (E : ℕ → Type*) (ι : ℕ → Type*)
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    (b : (k : ℕ) → Module.Basis (ι k) ℝ (E k)) (V : ℝ)
    (hsmall : ∀ᶠ k in Filter.atTop, ∀ i, ‖b k i‖ * (Fintype.card (ι k) : ℝ) ≤ 1)
    (hdef_zero : Filter.Tendsto
      (fun k ↦ Real.log (CovectorVolume.orthogonalityDefect (b k)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0))
    (herr_lo : Filter.Tendsto
      (fun k ↦ (Fintype.card (ι k) : ℝ) *
        Real.log (Fintype.card (ι k) : ℝ) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0))
    (herr_hi : Filter.Tendsto
      (fun k ↦ (Fintype.card (ι k) : ℝ) * Real.log (3 * (Real.sqrt (Fintype.card (ι k) : ℝ) *
        CovectorVolume.orthogonalityDefect (b k))) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds 0))
    (hgram : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) *
        (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (b k)).det) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V)) :
    Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          CovectorVolume.weightedArithChi (basisNormWeight (b k)) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) ∧
      Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          Real.log ((basisSmallCoordFinset (b k) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) := by
  have hchi : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) *
        CovectorVolume.weightedArithChi (basisNormWeight (b k)) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V) := by
    have hsub := hgram.sub (hdef_zero.const_mul ((d + 1).factorial : ℝ))
    rw [mul_zero, sub_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [weightedArithChi_basisNormWeight_eq_neg_half_log_det_sub_log_defect]
    ring
  refine ⟨hchi, CovectorVolume.tendsto_logCard_of_subexp_distortion d ι
    (fun k ↦ basisNormWeight (b k)) (fun k ↦ basisLatticeNorm (b k))
    (fun k ↦ (Real.sqrt (Fintype.card (ι k) : ℝ) * CovectorVolume.orthogonalityDefect (b k))⁻¹)
    (fun k ↦ Real.sqrt (Fintype.card (ι k) : ℝ)) V ?_ ?_
    (Filter.Eventually.of_forall fun k ↦ basisLatticeNorm_two_sided_l2_bounds (b k))
    (herr_lo.congr fun k ↦ by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)])
    (herr_hi.congr fun k ↦ by rw [div_inv_eq_mul])
    (by simpa only [CovectorVolume.weightedArithChi_def] using hchi)⟩
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    have hs := one_le_sqrt_card_aux (ι k)
    have hd1 := CovectorVolume.one_le_orthogonalityDefect (b k)
    exact ⟨inv_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hs) (lt_of_lt_of_le zero_lt_one hd1)),
      lt_of_lt_of_le zero_lt_one hs,
      (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hs hd1)).trans
        (one_le_mul_of_one_le_of_one_le hs hs)⟩
  · refine hsmall.mono fun k hsk i ↦ ⟨basisNormWeight_pos (b k) i, ?_⟩
    have hc_pos : (0 : ℝ) < (Fintype.card (ι k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Real.mul_self_sqrt hc_pos.le, le_div_iff₀ hc_pos, basisNormWeight_apply]
    exact hsk i

/-- **Master Graded Basis-Lattice Hilbert–Samuel Theorem.** -/
theorem tendsto_basisSmallCoordFinset_of_poly_defect (d p C : ℕ)
    (E : ℕ → Type*) (ι : ℕ → Type*)
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] [∀ k, Nonempty (ι k)]
    (b : (k : ℕ) → Module.Basis (ι k) ℝ (E k)) (V : ℝ)
    (hcard : ∀ᶠ k in Filter.atTop, Fintype.card (ι k) ≤ C * (k + 1) ^ d)
    (hdef : ∀ᶠ k in Filter.atTop, CovectorVolume.orthogonalityDefect (b k) ≤ ((k : ℝ) + 1) ^ p)
    (hsmall : ∀ᶠ k in Filter.atTop, ∀ i, ‖b k i‖ * (Fintype.card (ι k) : ℝ) ≤ 1)
    (hgram : Filter.Tendsto
      (fun k ↦ ((d + 1).factorial : ℝ) *
        (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (b k)).det) / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds V)) :
    Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          CovectorVolume.weightedArithChi (basisNormWeight (b k)) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) ∧
      Filter.Tendsto
        (fun k ↦ ((d + 1).factorial : ℝ) *
          Real.log ((basisSmallCoordFinset (b k) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds V) := by
  refine tendsto_basisSmallCoordFinset_of_subexp_defect d E ι b V hsmall ?_ ?_ ?_ hgram
  · have h1 := tendsto_poly_rank_mul_log_div_aux (d := d) (C := 1) (q := p) (r := fun _ ↦ 1)
      (A := 1) le_rfl (Filter.Eventually.of_forall fun k ↦ by
        simpa only [one_mul] using Nat.one_le_pow d (k + 1) (Nat.succ_pos k))
      (hdef.mono fun k hk ↦ ⟨CovectorVolume.one_le_orthogonalityDefect (b k), by rwa [one_mul]⟩)
    simpa only [Nat.cast_one, one_mul] using h1
  · refine tendsto_poly_rank_mul_log_div_aux (q := d) (A := ((C + 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.le_add_left 1 C) hcard (hcard.mono fun k hkC ↦ ?_)
    have hc1 : (1 : ℝ) ≤ (Fintype.card (ι k) : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι k)
    exact ⟨hc1, by exact_mod_cast hkC.trans (Nat.mul_le_mul_right ((k + 1) ^ d) (Nat.le_succ C))⟩
  · refine tendsto_poly_rank_mul_log_div_aux (q := d + p) (A := ((3 * (C + 1) : ℕ) : ℝ))
      (by exact_mod_cast (show 1 ≤ 3 * (C + 1) by omega)) hcard
      ((hcard.and hdef).mono fun k ⟨hkC, hkd⟩ ↦ ?_)
    have hc1 : (1 : ℝ) ≤ (Fintype.card (ι k) : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι k)
    have hs := one_le_sqrt_card_aux (ι k)
    have hd1 := CovectorVolume.one_le_orthogonalityDefect (b k)
    have hsqrt_le : Real.sqrt (Fintype.card (ι k) : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ d :=
      ((Real.sqrt_le_sqrt (by nlinarith [hc1])).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg (Fintype.card (ι k))))).trans
        (by exact_mod_cast hkC.trans (Nat.mul_le_mul_right ((k + 1) ^ d) (Nat.le_succ C)))
    refine ⟨by nlinarith, ?_⟩
    have hmul := mul_le_mul hsqrt_le hkd (CovectorVolume.orthogonalityDefect_pos (b k)).le
      (by positivity)
    refine (mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 3)).trans_eq ?_
    push_cast
    rw [pow_add]
    ring
end GradedBasisHilbertSamuel

/-! ### 4. Concrete Producers, Hexagonal $A_2$ & Sheared Separation, and Sharpness Witnesses -/

section ConcreteProducersAndSeparation
/-- `covectorSpanLattice (stdBasis n)` coincides with `stdLattice n`. -/
@[scoped simp] theorem covectorSpanLattice_stdBasis (n : ℕ) :
    covectorSpanLattice (CovectorVolume.stdBasis n) = CovectorVolume.stdLattice n := rfl

/-- `covectorSpanLattice (diagBasis w hw)` coincides with `diagLattice w hw`. -/
@[scoped simp] theorem covectorSpanLattice_diagBasis {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    covectorSpanLattice (CovectorVolume.diagBasis w hw) = CovectorVolume.diagLattice w hw := rfl

/-- `covectorSpanLattice hexagonalBasis` coincides with `hexagonalLattice`. -/
@[scoped simp] theorem covectorSpanLattice_hexagonalBasis :
    covectorSpanLattice CovectorVolume.hexagonalBasis = CovectorVolume.hexagonalLattice := rfl

/-- `covectorSpanLattice (shearBasis t)` coincides with `shearLattice t`. -/
@[scoped simp] theorem covectorSpanLattice_shearBasis (t : ℝ) :
    covectorSpanLattice (CovectorVolume.shearBasis t) = CovectorVolume.shearLattice t := rfl

/-- Agreement between `covectorSpanLattice (stdBasis n)` and `minimaStandardLattice n`. -/
theorem covectorSpanLattice_stdBasis_eq_minimaStandardLattice (n : ℕ) :
    covectorSpanLattice (CovectorVolume.stdBasis n) = CovectorVolume.minimaStandardLattice n := rfl

/-- Every integer shear `shearBasis (m : ℝ)` ($m \in \mathbb{Z}$) spans `stdLattice 2 = ℤ²`. -/
theorem covectorSpanLattice_shearBasis_int (m : ℤ) :
    covectorSpanLattice (CovectorVolume.shearBasis (m : ℝ)) = CovectorVolume.stdLattice 2 := by
  have hs0 : CovectorVolume.shearBasis (m : ℝ) 0 = CovectorVolume.stdBasis 2 0 := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [CovectorVolume.shearBasis_zero, CovectorVolume.stdBasis_def]
    · simp [CovectorVolume.shearBasis_zero, CovectorVolume.stdBasis_def]
  have hs1 : CovectorVolume.shearBasis (m : ℝ) 1 =
      m • CovectorVolume.stdBasis 2 0 + CovectorVolume.stdBasis 2 1 := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp [CovectorVolume.shearBasis_one, CovectorVolume.stdBasis_def, zsmul_eq_mul]
    · simp [CovectorVolume.shearBasis_one, CovectorVolume.stdBasis_def]
  apply le_antisymm
  · rw [covectorSpanLattice_def, Submodule.span_le, Set.range_subset_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, hs0, ← covectorSpanLattice_stdBasis]
      exact basis_mem_covectorSpanLattice_aux (CovectorVolume.stdBasis 2) 0
    · rw [SetLike.mem_coe, hs1, ← covectorSpanLattice_stdBasis]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ m (basis_mem_covectorSpanLattice_aux (CovectorVolume.stdBasis 2) 0))
        (basis_mem_covectorSpanLattice_aux (CovectorVolume.stdBasis 2) 1)
  · rw [← covectorSpanLattice_stdBasis, covectorSpanLattice_def, Submodule.span_le,
      Set.range_subset_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, ← hs0]
      exact basis_mem_covectorSpanLattice_aux (CovectorVolume.shearBasis (m : ℝ)) 0
    · have he1 : CovectorVolume.stdBasis 2 1 =
          CovectorVolume.shearBasis (m : ℝ) 1 - m • CovectorVolume.shearBasis (m : ℝ) 0 := by
        rw [hs1, hs0, add_sub_cancel_left]
      rw [SetLike.mem_coe, he1]
      exact Submodule.sub_mem _
        (basis_mem_covectorSpanLattice_aux (CovectorVolume.shearBasis (m : ℝ)) 1)
        (Submodule.smul_mem _ m
          (basis_mem_covectorSpanLattice_aux (CovectorVolume.shearBasis (m : ℝ)) 0))

/-- Exact Eisenstein quadratic-form bridge on `hexagonalBasis`. -/
theorem basisLatticeNorm_sq_hexagonalBasis (z : Fin 2 → ℤ) :
    basisLatticeNorm CovectorVolume.hexagonalBasis z ^ 2 =
      CovectorVolume.triangularSqNorm CovectorVolume.triangularHexagonalMatrix z := by
  rw [basisLatticeNorm_def, Fin.sum_univ_two, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [← Matrix.gram_apply, ← Matrix.gram_apply, ← Matrix.gram_apply, ← Matrix.gram_apply,
    CovectorVolume.gram_hexagonalBasis_zero_zero, CovectorVolume.gram_hexagonalBasis_zero_one,
    CovectorVolume.gram_hexagonalBasis_one_zero, CovectorVolume.gram_hexagonalBasis_one_one,
    CovectorVolume.triangularSqNorm_hexagonalMatrix]
  ring

/-- Exact equality `basisSmallCoordFinset hexagonalBasis 1 =
triangularBallFinset triangularHexagonalMatrix 1`. -/
theorem basisSmallCoordFinset_hexagonalBasis_one :
    basisSmallCoordFinset CovectorVolume.hexagonalBasis 1 =
      CovectorVolume.triangularBallFinset CovectorVolume.triangularHexagonalMatrix 1 := by
  have hU : CovectorVolume.triangularHexagonalMatrix.IsUpperTriangular :=
    CovectorVolume.triangularShearedMatrix_isUpperTriangular (1 / 2) (Real.sqrt 3 / 2)
  have hdiag : ∀ i : Fin 2, 0 < CovectorVolume.triangularHexagonalMatrix i i :=
    CovectorVolume.triangularShearedMatrix_diag_pos (1 / 2) (by positivity)
  ext z
  rw [mem_basisSmallCoordFinset_iff, ← basisLatticeNorm_def,
    CovectorVolume.triangularBallFinset_mem_iff hU hdiag zero_le_one,
    ← basisLatticeNorm_sq_hexagonalBasis]
  exact ⟨fun h ↦ by simpa only [one_pow] using pow_le_pow_left₀ (basisLatticeNorm_nonneg _ z) h 2,
    fun h ↦ (sq_le_sq₀ (basisLatticeNorm_nonneg _ z) zero_le_one).mp h⟩

/-- Hexagonal $A_2$ unit-ball vs. coordinate-box separation (`7` vs. `9`). -/
theorem hexagonalBasis_unit_ball_vs_box_separation :
    (basisSmallCoordFinset CovectorVolume.hexagonalBasis 1).card = 7 ∧
      CovectorVolume.weightedBoxCard (basisNormWeight CovectorVolume.hexagonalBasis) 1 = 9 ∧
      ZLattice.covolume (covectorSpanLattice CovectorVolume.hexagonalBasis) = Real.sqrt 3 / 2 ∧
      CovectorVolume.orthogonalityDefect CovectorVolume.hexagonalBasis = 2 / Real.sqrt 3 := by
  refine ⟨?_, ?_, ?_, CovectorVolume.orthogonalityDefect_hexagonalBasis⟩
  · rw [basisSmallCoordFinset_hexagonalBasis_one]
    exact CovectorVolume.triangularHexagonalMatrix_unit_ball_eq_box_and_card.2
  · rw [CovectorVolume.weightedBoxCard_def, Fin.prod_univ_two, basisNormWeight_apply,
      basisNormWeight_apply, CovectorVolume.norm_hexagonalBasis_zero,
      CovectorVolume.norm_hexagonalBasis_one]
    have h1 : (1 : ℝ) / 1 = (1 : ℕ) := by norm_num
    rw [h1, Nat.floor_natCast]
    norm_num
  · rw [covectorSpanLattice_hexagonalBasis, CovectorVolume.covolume_hexagonalLattice]

/-- **Four-Way Planar Lattice Producer & Defect Separation.** -/
theorem planarProducers_four_way_separation :
    (ZLattice.covolume (CovectorVolume.minimaDiagLattice CovectorVolume.minimaSkewedPlanarWeights) =
        1 ∧
      ZLattice.covolume (covectorSpanLattice (CovectorVolume.stdBasis 2)) = 1 ∧
      (∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ZLattice.comap ℝ (CovectorVolume.minimaDiagLattice CovectorVolume.minimaSkewedPlanarWeights)
          e.toLinearEquiv.toLinearMap ≠ covectorSpanLattice (CovectorVolume.stdBasis 2))) ∧
    ((basisSmallCoordFinset CovectorVolume.hexagonalBasis 1).card = 7 ∧
      (∀ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ZLattice.comap ℝ (covectorSpanLattice CovectorVolume.hexagonalBasis)
          e.toLinearEquiv.toLinearMap ≠ covectorSpanLattice (CovectorVolume.stdBasis 2))) ∧
    (∀ M : ℝ, ∃ m : ℤ,
      covectorSpanLattice (CovectorVolume.shearBasis (m : ℝ)) =
          covectorSpanLattice (CovectorVolume.stdBasis 2) ∧
        M < CovectorVolume.orthogonalityDefect (CovectorVolume.shearBasis (m : ℝ))) := by
  obtain ⟨hcov_skew, hcov_std, _, hnoniso_skew⟩ :=
    CovectorVolume.minimaSkewedPlanarLattice_separation
  rw [← covectorSpanLattice_stdBasis_eq_minimaStandardLattice 2] at hcov_std hnoniso_skew
  refine ⟨⟨hcov_skew, hcov_std, hnoniso_skew⟩,
    ⟨hexagonalBasis_unit_ball_vs_box_separation.1, fun e ↦ ?_⟩, fun M ↦ ?_⟩
  · rw [covectorSpanLattice_hexagonalBasis, covectorSpanLattice_stdBasis]
    exact CovectorVolume.stdLattice_ne_comap_hexagonalLattice e
  · refine ⟨Int.ceil (max M 0) + 1, ?_, ?_⟩
    · rw [covectorSpanLattice_shearBasis_int, covectorSpanLattice_stdBasis]
    · rw [CovectorVolume.orthogonalityDefect_shearBasis]
      have hceil : max M 0 ≤ (Int.ceil (max M 0) : ℝ) := Int.le_ceil _
      have hm_gt : M < ((Int.ceil (max M 0) + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left M 0]
      have hm_pos : 0 < ((Int.ceil (max M 0) + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right M 0]
      refine hm_gt.trans ?_
      conv_lhs => rw [← Real.sqrt_sq hm_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
end ConcreteProducersAndSeparation

section PolynomiallyShearedTowerAndSharpness

/-- Non-orthogonal polynomially sheared Euclidean basis tower
$b_{\mathrm{shear}}(\beta, k) := e^{-\beta k} \cdot \mathrm{shearBasis}(k)$ on $\mathbb{R}^2$. -/
noncomputable def polyShearBasis (β : ℝ) (k : ℕ) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (CovectorVolume.shearBasis (k : ℝ)).unitsSMul
    fun _ ↦ Units.mk0 (Real.exp (-β * (k : ℝ))) (Real.exp_pos _).ne'

private lemma polyShearBasis_apply (β : ℝ) (k : ℕ) (i : Fin 2) :
    polyShearBasis β k i = Real.exp (-β * (k : ℝ)) • CovectorVolume.shearBasis (k : ℝ) i := by
  change ((CovectorVolume.shearBasis (k : ℝ)).unitsSMul _) i = _
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]

/-- Exact Gram determinant $\det G(b_{\mathrm{shear}}(\beta, k)) = e^{-4 \beta k}$. -/
theorem det_gram_polyShearBasis (β : ℝ) (k : ℕ) :
    (Matrix.gram ℝ (polyShearBasis β k)).det = Real.exp (-4 * β * (k : ℝ)) := by
  have hgram : Matrix.gram ℝ (polyShearBasis β k) =
      (Real.exp (-β * (k : ℝ)) ^ 2) • Matrix.gram ℝ (CovectorVolume.shearBasis (k : ℝ)) := by
    ext i j
    rw [Matrix.gram_apply, polyShearBasis_apply, polyShearBasis_apply, real_inner_smul_left,
      real_inner_smul_right, Matrix.smul_apply, smul_eq_mul, ← Matrix.gram_apply]
    ring
  rw [hgram, Matrix.det_smul, Fintype.card_fin, CovectorVolume.det_gram_shearBasis, mul_one,
    ← pow_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Exact Hadamard defect $\mathrm{defect}(b_{\mathrm{shear}}(\beta, k)) = \sqrt{1 + k^2}$. -/
theorem orthogonalityDefect_polyShearBasis (β : ℝ) (k : ℕ) :
    CovectorVolume.orthogonalityDefect (polyShearBasis β k) = Real.sqrt (1 + (k : ℝ) ^ 2) := by
  have hprod : CovectorVolume.basisNormProd (polyShearBasis β k) =
      Real.exp (-2 * β * (k : ℝ)) * Real.sqrt (1 + (k : ℝ) ^ 2) := by
    rw [CovectorVolume.basisNormProd_def, Fin.prod_univ_two, polyShearBasis_apply,
      polyShearBasis_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), CovectorVolume.norm_shearBasis_zero,
      CovectorVolume.norm_shearBasis_one, mul_one]
    refine (by ring : Real.exp (-β * (k : ℝ)) *
      (Real.exp (-β * (k : ℝ)) * Real.sqrt (1 + (k : ℝ) ^ 2)) =
      (Real.exp (-β * (k : ℝ)) * Real.exp (-β * (k : ℝ))) *
        Real.sqrt (1 + (k : ℝ) ^ 2)).trans ?_
    rw [← Real.exp_add]
    congr 2
    ring
  have hsq : Real.exp (-4 * β * (k : ℝ)) = (Real.exp (-2 * β * (k : ℝ))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [CovectorVolume.orthogonalityDefect_def, hprod, det_gram_polyShearBasis, hsq,
    Real.sqrt_sq (Real.exp_pos _).le, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- Concrete non-orthogonal Hilbert–Samuel convergence on `polyShearBasis β k` ($\beta > 0$). -/
theorem tendsto_polyShearBasis_hilbertSamuel {β : ℝ} (hβ : 0 < β) :
    Filter.Tendsto
        (fun k : ℕ ↦ CovectorVolume.weightedArithChi (basisNormWeight (polyShearBasis β k)) /
          (k : ℝ))
        Filter.atTop (nhds (2 * β)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ Real.log ((basisSmallCoordFinset (polyShearBasis β k) 1).card : ℝ) / (k : ℝ))
        Filter.atTop (nhds (2 * β)) := by
  have hsqrt_le (k : ℕ) : Real.sqrt (1 + (k : ℝ) ^ 2) ≤ (k : ℝ) + 1 :=
    (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k] :
      1 + (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hdef : ∀ᶠ k : ℕ in Filter.atTop,
      CovectorVolume.orthogonalityDefect (polyShearBasis β k) ≤ ((k : ℝ) + 1) ^ 1 :=
    Filter.Eventually.of_forall fun k ↦ by
      rw [orthogonalityDefect_polyShearBasis, pow_one]
      exact hsqrt_le k
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ i : Fin 2, ‖polyShearBasis β k i‖ * (Fintype.card (Fin 2) : ℝ) ≤ 1 := by
    refine (Filter.eventually_ge_atTop (Nat.ceil (16 / β ^ 2) + 1)).mono fun k hk ↦ ?_
    have hk_ge : 16 / β ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hk)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _).trans hk
    have hhalf : β * (k : ℝ) / 2 ≤ Real.exp (β * (k : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (β * (k : ℝ) / 2)]
    have hsq_exp : (β * (k : ℝ) / 2) ^ 2 ≤ Real.exp (β * (k : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) hhalf 2).trans_eq ?_
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hmul := mul_le_mul_of_nonneg_right hk_ge (sq_nonneg β)
    rw [div_mul_cancel₀ 16 (pow_ne_zero 2 hβ.ne')] at hmul
    have hquad : 2 * ((k : ℝ) + 1) ≤ Real.exp (β * (k : ℝ)) :=
      (by nlinarith : 2 * ((k : ℝ) + 1) ≤ (β * (k : ℝ) / 2) ^ 2).trans hsq_exp
    have hsk := hsqrt_le k
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [Fintype.card_fin, Nat.cast_ofNat, polyShearBasis_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), neg_mul, Real.exp_neg, CovectorVolume.norm_shearBasis_zero,
        mul_one, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [Fintype.card_fin, Nat.cast_ofNat, polyShearBasis_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), neg_mul, Real.exp_neg, CovectorVolume.norm_shearBasis_one,
        mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      nlinarith
  have hgram : Filter.Tendsto
      (fun k : ℕ ↦ ((0 + 1).factorial : ℝ) *
        (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (polyShearBasis β k)).det) / (k : ℝ) ^ (0 + 1))
      Filter.atTop (nhds (2 * β)) := by
    refine tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    rw [det_gram_polyShearBasis, Real.log_exp, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      one_mul, pow_one]
    field_simp [hk_ne]
    ring
  obtain ⟨h1, h2⟩ := tendsto_basisSmallCoordFinset_of_poly_defect 0 1 2
    (fun _ ↦ EuclideanSpace ℝ (Fin 2)) (fun _ ↦ Fin 2) (polyShearBasis β) (2 * β)
    (Filter.Eventually.of_forall fun _ ↦ by simp) hdef hsmall hgram
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1 h2
  exact ⟨h1, h2⟩

/-- Pre-asymptotic collapse of `basisSmallCoordFinset b R` to `{0}` below $\lambda_0(L_b)$. -/
theorem basisSmallCoordFinset_eq_singleton_zero_of_lt_minima {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (hE : 0 < Module.finrank ℝ E) (b : Module.Basis ι ℝ E) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R < CovectorVolume.euclideanMinima (covectorSpanLattice b) ⟨0, hE⟩) :
    basisSmallCoordFinset b R = {0} := by
  ext c
  rw [Finset.mem_singleton, mem_basisSmallCoordFinset_iff]
  refine ⟨fun hc ↦ ?_, fun h0 ↦ by simpa [h0] using hR⟩
  by_contra hc_ne
  have hv_ne : (∑ i, (c i : ℝ) • b i) ≠ 0 := fun hv0 ↦
    hc_ne ((basisLatticeNorm_eq_zero_iff b c).mp (by rw [basisLatticeNorm_def, hv0, norm_zero]))
  have hv_mem : (∑ i, (c i : ℝ) • b i) ∈ Submodule.span ℤ (Set.range b) := by
    rw [← covectorSpanLattice_def]
    exact sum_int_smul_mem_covectorSpanLattice_aux b c
  have hmin_le : CovectorVolume.euclideanMinima (Submodule.span ℤ (Set.range b)) ⟨0, hE⟩ ≤ R :=
    (CovectorVolume.euclideanMinima_zero_le_iff (Submodule.span ℤ (Set.range b)) hE hR).mpr
      ⟨∑ i, (c i : ℝ) • b i, hv_mem, hv_ne, hc⟩
  rw [← covectorSpanLattice_def] at hmin_le
  linarith

/-- Sharpness 1 (Pre-Asymptotic Sublattice Collapse). -/
theorem sharpness_preasymptotic_collapse :
    (∀ {R : ℝ}, 0 ≤ R → R < 1 →
      (basisSmallCoordFinset (CovectorVolume.stdBasis 2) R).card = 1) ∧
    (let U₃ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 3)
     (CovectorVolume.triangularBoxFinset U₃ 2).card = 1 ∧
       ((CovectorVolume.triangularBoxFinset U₃ 2).card : ℝ) <
         (2 * (2 : ℝ)) ^ 2 / CovectorVolume.triangularCovolume U₃) := by
  refine ⟨fun {R} hR hR1 ↦ ?_, ?_⟩
  · have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [CovectorVolume.minima_finrank_euclideanSpace_fin 2]
      exact zero_lt_two
    have hmin1 : CovectorVolume.euclideanMinima
        (covectorSpanLattice (CovectorVolume.stdBasis 2)) ⟨0, hdim⟩ = 1 := by
      rw [covectorSpanLattice_stdBasis_eq_minimaStandardLattice,
        CovectorVolume.euclideanMinima_minimaStandardLattice]
    rw [basisSmallCoordFinset_eq_singleton_zero_of_lt_minima hdim (CovectorVolume.stdBasis 2) hR
      (hR1.trans_eq hmin1.symm), Finset.card_singleton]
  · obtain ⟨hc, _, hgap, _⟩ := CovectorVolume.triangularSharpness_sublattice_collapse_and_volume_gap
    exact ⟨hc, hgap⟩

/-- Mixed-curvature Euclidean basis family $b_{\mathrm{mix}}(k) = \mathrm{diag}(e^{-2k}, e^k)$. -/
noncomputable def mixedDiagBasis (k : ℕ) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  CovectorVolume.diagBasis (CovectorVolume.mixedWeights k) (CovectorVolume.mixedWeights_pos k)

/-- Sharpness 2 (Mixed-Curvature Basis Truncation). -/
theorem sharpness_mixed_curvature_basis_truncation :
    (∀ k : ℕ, CovectorVolume.orthogonalityDefect (mixedDiagBasis k) = 1) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ (-(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ (mixedDiagBasis k)).det) / (k : ℝ))
        Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ Real.log ((basisSmallCoordFinset (mixedDiagBasis k) 1).card : ℝ) / (k : ℝ))
        Filter.atTop (nhds (2 : ℝ)) ∧
      (2 : ℝ) ≠ 1 := by
  obtain ⟨hlog_lim, hchi_lim, hne⟩ := CovectorVolume.mixedWeights_asymptotic_slope_separation
  refine ⟨fun k ↦ CovectorVolume.orthogonalityDefect_diagBasis _ _, ?_, ?_, hne⟩
  · refine hchi_lim.congr fun k ↦ ?_
    have hchi_eq := weightedArithChi_basisNormWeight_eq_neg_half_log_det_sub_log_defect
      (mixedDiagBasis k)
    have hbw : basisNormWeight (mixedDiagBasis k) = CovectorVolume.mixedWeights k :=
      funext fun i ↦ CovectorVolume.norm_diagBasis _ _ i
    have hdef1 : CovectorVolume.orthogonalityDefect (mixedDiagBasis k) = 1 :=
      CovectorVolume.orthogonalityDefect_diagBasis _ _
    rw [hbw, hdef1, Real.log_one, sub_zero] at hchi_eq
    rw [hchi_eq]
  · refine hlog_lim.congr' ((Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only
    have hgram : Matrix.gram ℝ (mixedDiagBasis k) =
        Matrix.diagonal fun i ↦ (CovectorVolume.mixedWeights k i) ^ 2 :=
      CovectorVolume.gram_diagBasis _ _
    have hfin_eq : basisSmallCoordFinset (mixedDiagBasis k) 1 =
        CovectorVolume.weightedSmallVectors (CovectorVolume.mixedWeights k) 1 := by
      ext c
      rw [mem_basisSmallCoordFinset_iff,
        CovectorVolume.weightedSmallVectors_mem_iff (CovectorVolume.mixedWeights_pos k) zero_le_one]
      have hnorm_sq : ‖∑ i : Fin 2, (c i : ℝ) • mixedDiagBasis k i‖ ^ 2 =
          ∑ i : Fin 2, ((c i : ℝ) * CovectorVolume.mixedWeights k i) ^ 2 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, ← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, inner_add_right]
        simp only [real_inner_smul_left, real_inner_smul_right]
        rw [← Matrix.gram_apply, ← Matrix.gram_apply, ← Matrix.gram_apply, ← Matrix.gram_apply,
          hgram, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
        ring
      refine ⟨fun hc i ↦ ?_, fun hc ↦ ?_⟩
      · have hsq1 : ‖∑ j : Fin 2, (c j : ℝ) • mixedDiagBasis k j‖ ^ 2 ≤ 1 ^ 2 := by
          nlinarith [norm_nonneg (∑ j : Fin 2, (c j : ℝ) • mixedDiagBasis k j)]
        have hi_sq : (|(c i : ℝ)| * CovectorVolume.mixedWeights k i) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, sq_abs, ← mul_pow]
          exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((c j : ℝ) *
            CovectorVolume.mixedWeights k j)) (Finset.mem_univ i)).trans (hnorm_sq ▸ hsq1)
        exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _)
          (CovectorVolume.mixedWeights_pos k i).le) zero_le_one).mp hi_sq
      · have hc_mem := (CovectorVolume.weightedSmallVectors_mem_iff
          (CovectorVolume.mixedWeights_pos k) zero_le_one c).mpr hc
        have hc1 : c 1 = 0 := CovectorVolume.mixedWeights_smallVectors_coord_one_eq_zero hk hc_mem
        have hc0_sq : ((c 0 : ℝ) * CovectorVolume.mixedWeights k 0) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, ← sq_abs (c 0 : ℝ), ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _)
            (CovectorVolume.mixedWeights_pos k 0).le) (hc 0) 2
        have hsq_le : ‖∑ j : Fin 2, (c j : ℝ) • mixedDiagBasis k j‖ ^ 2 ≤ 1 ^ 2 := by
          rw [hnorm_sq, Fin.sum_univ_two, hc1, Int.cast_zero, zero_mul]
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq_le
    rw [hfin_eq, CovectorVolume.weightedSmallVectors_card, ← CovectorVolume.weightedLogCard_def]

/-- Sharpness 3 (Exponential Norm-Distortion Shift). -/
theorem sharpness_exponential_distortion_shift (d : ℕ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) *
        CovectorVolume.weightedArithChi
          (CovectorVolume.distortedBallFinsetSimplexWeight β d k) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β)) ∧
      Filter.Tendsto (fun k ↦ ((d + 1).factorial : ℝ) *
        Real.log ((CovectorVolume.distortedBallFinset
          (CovectorVolume.distortedBallFinsetSimplexWeight β d k)
          (CovectorVolume.l2LatticeNormExpScaled (α * (k : ℝ))
            (CovectorVolume.distortedBallFinsetSimplexWeight β d k))
          (Real.exp (α * (k : ℝ))) 1).card : ℝ) / (k : ℝ) ^ (d + 1))
        Filter.atTop (nhds (((d + 1 : ℕ) : ℝ) * β - ((d + 1 : ℕ) : ℝ) * α)) ∧
      ((d + 1 : ℕ) : ℝ) * β - ((d + 1 : ℕ) : ℝ) * α < ((d + 1 : ℕ) : ℝ) * β := by
  obtain ⟨_, hexp, hlt⟩ := CovectorVolume.distortedBallFinset_simplex_exp_strict_shift d hα hαβ
  refine ⟨((CovectorVolume.distortedBallFinset_tendsto_simplex_rank d).mul_const β).congr
    fun k ↦ ?_, hexp, hlt⟩
  have hpt (i : Fin ((k + d).choose d)) :
      Real.log (CovectorVolume.distortedBallFinsetSimplexWeight β d k i) = -(β * (k : ℝ)) := by
    change Real.log (Real.exp (-β * (k : ℝ))) = -(β * (k : ℝ))
    rw [Real.log_exp]
    ring
  rw [CovectorVolume.weightedArithChi_def]
  simp_rw [hpt]
  simp only [Finset.sum_neg_distrib, neg_neg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring
end PolynomiallyShearedTowerAndSharpness
end AlgebraicGeometry.Arakelov
